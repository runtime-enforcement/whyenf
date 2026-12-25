/-
  **What the compiler and the engine guarantee** (`Enforces`).

  If the compiler accepts a policy, then Algorithm 1 of the paper, run with the engine's `react`
  as `μ` and `act` as `ν`, outputs only prefixes of infinite traces that satisfy the policy at every time-point.

  To understand this claim, read:
  * the paper's traces, MFOTL and Algorithm 1: `../lean/Paper/Traces.lean`, `MFOTL.lean` (without
    `subst`, `IsMFOTL` and the abbreviations) and `Enforcer.lean` up to `run`;
  * MFOTL with `until`: `MFOTL.lean`, up to `satTr`;
  * the policy's syntax tree: `Term`, `AggOp`, `Form` and `F` in `../lean-compiler/Efc/Formula.lean`,
    and the length of its intervals: `seconds` and `interval` in `Formula.lean`;
  * this file: the policy in MFOTL (part 1), the engine in Algorithm 1 (part 2), the claim (part 3).
  The verified fragment is what `compile` accepts. Its checks need not be read: if they reject a
  policy there is no program, and if they accept one the theorem holds for it.

  Glue, trusted to match the Rust code, by hand: `create` (`Create.lean`, `Lift.lean`) is
  `enfflash/src/lean_ffi.rs`; `input`, `react`, `act`, `visible` and `enforcer` are what
  `enfflash/src/core_engine.rs` does around the engine. That loop, with `tick()` and the events `tp(i)` and
  `ts(τ)` that it adds, is the subject of `Verified.lean`: here `tp` and `ts` are events of the input
  as the others, and the claim holds whatever they are. Also trusted: the parser (that `f` is what
  the text says) and Aeneas (that the engine's functions here are the Rust ones).

  Limits:
  * no claim that the engine returns (it may fail, as on a timestamp beyond `u64`, or not end), nor
    that it changes no more than needed (transparency);
  * the user's functions are mathematical functions and do not raise (`Behaves`);
  * `Behaves` also says what the host does on function numbers that are not in the program and on
    wrong numbers of arguments (`None`), where the Rust host does something else (it may panic). That
    the engine never makes such calls is not proved here.
-/
import Spec.Create

namespace EnfflashVerified.Named
open Paper Aeneas Aeneas.Std enfflash_core EnfflashCore

/-! ## 1. The policy in MFOTL, by names

An event is its name with its number of arguments; variables and functions are their names. -/

/-- The user's functions and aggregations, as mathematical functions. A comparison is a function
    whose value is `1` where it holds. -/
structure Meaning where
  arity : String → ℕ
  fn : String → List V → V
  agg : Efc.Core.Operator → (n m : ℕ) → Multiset (Fin n → V) → Finset (Fin m → V)

/-- The vocabulary, for a finite set `E` of events. -/
@[reducible] def voc (M : Meaning) (E : Finset (String × ℕ)) : Vocabulary where
  𝔻 := V
  ℰ := {e // e ∈ E}
  ι e := e.1.2
  𝕍 := String
  𝔽 := String
  ιF := M.arity
  fhat f a := M.fn f (List.ofFn a)
  Ω := Efc.Core.Operator × ℕ × ℕ
  ι' ω := ω.2
  ωhat ω := M.agg ω.1 ω.2.1 ω.2.2

variable (M : Meaning) (E : Finset (String × ℕ))

mutual
def term : Efc.Term String → Term (voc M E)
  | .var x => .var x
  | .const d => .const (Efc.EF.domToEf d)
  | .app f ts => .app f (terms ts)
def terms : List (Efc.Term String) → List (Term (voc M E))
  | [] => []
  | t :: ts => term t :: terms ts
end

/-- The event `e` with `n` arguments, if it is in `E`. -/
def event (e : String) (n : ℕ) : Option {e // e ∈ E} := if h : (e, n) ∈ E then some ⟨_, h⟩ else none

variable {M E} in
/-- `φ ∨ ψ = ¬(¬φ ∧ ¬ψ)`. -/
def or (φ ψ : UFormula (voc M E)) : UFormula (voc M E) := .neg (.and (.neg φ) (.neg ψ))

mutual
/-- The formula that the policy `f` stands for (`none`: an interval without a length in seconds, or
    an event not in `E`). -/
def formula : Efc.F String Unit → Option (UFormula (voc M E))
  | .mk f _ => form f

def form : Efc.Form String Unit → Option (UFormula (voc M E))
  | .TT => some .top
  | .FF => some (.neg .top)
  | .eqConst t d => some (.eq (term M E t) (Efc.EF.domToEf d))
  | .pred e ts | .pred' e ts _ => do some (.pred (← event E e ts.length) (terms M E ts))
  | .flet e _ ps φ ψ | .flet' e _ ps φ ψ => do
    some (.letin (← event E e ps.length) (ps.map (·.1)) (← formula φ) (← formula ψ))
  | .agg y op t gs φ => do
    some (.agg [y] (.builtin (Efc.EF.aggOpOf op), 1, 1) [term M E t] gs (← formula φ))
  | .top ys op ts gs φ => do
    some (.agg ys (.python op, ts.length, ys.length) (terms M E ts) gs (← formula φ))
  | .neg φ => do some (.neg (← formula φ))
  | .and _ φs => conj φs
  | .or _ φs => disj φs
  | .imp _ φ ψ => do some (.neg (.and (← formula φ) (.neg (← formula ψ))))
  | .exists x φ => do some (.ex x (← formula φ))
  | .forall x φ => do some (.neg (.ex x (.neg (← formula φ))))
  | .prev i φ => do some (.prev (← interval i) (← formula φ))
  | .next i φ => do some (.next (← interval i) (← formula φ))
  | .once i φ => do some (.since (← interval i) .top (← formula φ))
  | .historically i φ => do some (.neg (.since (← interval i) .top (.neg (← formula φ))))
  | .eventually i φ => do some (.«until» (← interval i) .top (← formula φ))
  | .always i φ => do some (.neg (.«until» (← interval i) .top (.neg (← formula φ))))
  | .since _ i φ ψ => do some (.since (← interval i) (← formula φ) (← formula ψ))
  | .until _ i φ ψ => do some (.«until» (← interval i) (← formula φ) (← formula ψ))
  | .type φ _ | .label _ φ => formula φ

/-- `φ₁ ∧ … ∧ φₙ`. -/
def conj : List (Efc.F String Unit) → Option (UFormula (voc M E))
  | [] => some .top
  | [φ] => formula φ
  | φ :: φs => do some (.and (← formula φ) (← conj φs))

/-- `φ₁ ∨ … ∨ φₙ`. -/
def disj : List (Efc.F String Unit) → Option (UFormula (voc M E))
  | [] => some (.neg .top)
  | [φ] => formula φ
  | φ :: φs => do some (or (← formula φ) (← disj φs))
end

/-! ## 2. The engine as the enforcer of Algorithm 1 -/

variable (H : Host) (sg : Efc.Sig) (l : Efc.Core.Loaded)

/-- The state of the enforcer: the engine runs, or a call did not return, or it had an effect that
    the signature does not allow (which `Enforces` excludes). -/
inductive State where
  | running (prog : engine.Program V) (e : engine.Engine V Row)
  | stopped
  | illegal

/-- The events of the signature with a property of their enforcement type. -/
def allowed (ok : Efc.Enftype → Bool) : Set (voc M E).ℰ :=
  {e | ∃ p, sg.find? e.1.1 = some (.pred p) ∧ ok p.enftype = true}

/-- The program's own events (obligations), which the output leaves out. -/
def hidden (n : String) : Bool := n.startsWith "Cau_" || n.startsWith "Sup_"

/-- `ev` is the event `x` of the engine. -/
def Is (ev : Event (voc M E).toSignature) (x : U32 × List V) : Prop :=
  l.names[x.1.val]? = some ev.e.1.1 ∧ ev.args = x.2

/-- Each event of `C` is hidden or one of `A`. -/
def Legal (A : Set (voc M E).ℰ) (C : Set (U32 × List V)) : Prop :=
  ∀ x ∈ C, (∃ n, l.names[x.1.val]? = some n ∧ hidden n = true) ∨ ∃ ev, Is M E l ev x ∧ ev.e ∈ A

/-- The events of `C` that are not hidden, as events of `A`. -/
def visible (A : Set (voc M E).ℰ) (C : Set (U32 × List V)) : DBOf (voc M E).toSignature A :=
  ⟨{ev | ev.e ∈ A ∧ hidden ev.e.1.1 = false ∧ ∃ x ∈ C, Is M E l ev x}, fun _ h => h.1⟩

/-- The events that the engine gets: those of `evs` that the program knows and, if it reads `_tp`,
    the number `n` of time-points output so far. -/
def input (n : ℕ) (evs : List (Event (voc M E).toSignature)) : Result (alloc.vec.Vec (U32 × Row)) := do
  let rs ← rows H.row (numbered l ⟨0, evs.map fun ev => (ev.e.1.1, ev.args)⟩ ++ outTpEv l n)
  vecOf rs

/-- `react` and `act` of the engine, at time `τ`, after `n` time-points of the output. -/
noncomputable def react (prog : engine.Program V) (e : engine.Engine V Row) (n τ : ℕ) (evs : List (Event (voc M E).toSignature)) :
    Result (engine.Engine V Row) := do
  let now ← u64Of τ
  let D ← input M E H l n evs
  engine.Engine.react H.key H.row H.calls e prog H.funs now D

noncomputable def act (prog : engine.Program V) (e : engine.Engine V Row) (n τ : ℕ) : Result (Bool × engine.Engine V Row) := do
  let now ← u64Of τ
  let D ← input M E H l n []
  engine.Engine.act H.key H.row H.calls e prog H.funs now D

open Classical in
/-- The value that `m` returns, if it returns. -/
noncomputable def value? {α : Type} (m : Result α) : Option α := if h : ∃ a, m = .ok a then some h.choose else none

abbrev Causable := allowed M E sg Efc.Enftype.isCausable
abbrev Suppressable := allowed M E sg Efc.Enftype.isSuppressable

open Classical in
/-- **The engine as an enforcer** `(𝒮, s₀, μ, ν)`: `μ` is `react`, `ν` is `act`. The events of a
    time-point reach the engine in any order (`ord`). -/
noncomputable def enforcer (ord : ℕ → DB (voc M E).toSignature → List (Event (voc M E).toSignature)) :
    Enforcer (voc M E).toSignature (Causable M E sg) (Suppressable M E sg) where
  𝒮 := State
  s₀ := match value? (create H l) with
    | some (prog, e) => .running prog e
    | none => .stopped
  μ s σ τ D :=
    match s with
    | .running prog e =>
      match value? (react M E H l prog e σ.len τ (ord σ.len D)) with
      | some e' =>
        let C := evSet (·.val) e'.caused.val
        let S := evSet (·.val) e'.suppressed.val
        if Legal M E l (Causable M E sg) C ∧ Legal M E l (Suppressable M E sg) S
        then (.running prog e', visible M E l _ C, visible M E l _ S)
        else (.illegal, visible M E l _ ∅, visible M E l _ ∅)
      | none => (.stopped, visible M E l _ ∅, visible M E l _ ∅)
    | s => (s, visible M E l _ ∅, visible M E l _ ∅)
  ν s σ t :=
    match s with
    | .running prog e =>
      match value? (act M E H l prog e σ.len t) with
      | some (true, e') =>
        let C := evSet (·.val) e'.caused.val
        if Legal M E l (Causable M E sg) C then (.running prog e', some (visible M E l _ C)) else (.illegal, none)
      | some (false, e') => (.running prog e', none)
      | none => (.stopped, none)
    | s => (s, none)

/-! ## 3. The statement -/

/-- What the numbers of the engine's functions and operators stand for: the name and the number of
    arguments of each function, and the numbers of columns that each operator takes and gives. -/
structure Numbers where
  fn : ℕ → String × ℕ
  op : ℕ → ℕ × ℕ

/-- `num` is what the program says: the table of functions, with their arities, and the columns
    with which each aggregation uses its operator. (It is free on the numbers that `l` does not use.) -/
structure Numbers.Of (num : Numbers) : Prop where
  fn : ∀ k n, l.calls[k]? = some n → num.fn k = (n, M.arity n)
  op : ∀ p k args groups vars c, Efc.Core.Def.agg p k args groups vars c ∈ l.prog.defs →
    num.op k = (args.length, (Efc.Check.width l.rels p).getD 0 - groups.length)

/-- The functions that the engine calls behave as `M` says. -/
structure Behaves (num : Numbers) : Prop where
  /-- A function gives its value (`None` on a wrong number of arguments). -/
  call : ∀ f (args : Row), H.calls.call H.funs f args =
    .ok (if args.val.length = (num.fn f.val).2 then some (M.fn (num.fn f.val).1 args.val) else none)
  /-- A test holds if its comparison gives `1` on its two arguments. -/
  check : ∀ f (args : Row), ∃ b, H.calls.check H.funs f args = .ok b ∧
    (b = true ↔ ∃ op x y, l.tests[f.val]? = some op ∧ args.val = [x, y] ∧ M.fn (opFn op) [x, y] = .int 1)
  /-- An aggregation, if it returns, gives the rows of its value, in any order. -/
  aggregate : ∀ f (rows : alloc.vec.Vec Row) (X : Multiset (Fin (num.op f.val).1 → V)),
    X.map some = ((rows.val.map fun r => toVec (num.op f.val).1 r.val : List _) : Multiset _) →
    Ret (H.calls.aggregate H.funs f rows) fun out => ∀ r, (∃ r' ∈ out.val, r'.val = r) ↔
      ∃ op, l.operators[f.val]? = some op ∧ ∃ w ∈ M.agg op _ (num.op f.val).2 X, r = List.ofFn w

/-- What the user's functions must satisfy: they have the arities the signature declares, `eq` is
    equality, `geq` orders the natural numbers, and the functions declared strict decrease some
    order in which no value has infinitely many below it. -/
structure Meaning.Ok : Prop where
  arity : ∀ g fn, sg.find? g = some (.func fn) → M.arity g = fn.arity
  eq : ∀ x y, M.fn "eq" [x, y] = .int 1 ↔ x = y
  geq : ∀ a b : ℕ, M.fn "geq" [.int a, .int b] = .int 1 → b ≤ a
  strict : ∃ le : V → V → Prop, (∀ a b c, le a b → le b c → le a c) ∧ (∀ d, {d' | le d' d}.Finite) ∧
    ∀ g fn, sg.find? g = some (.func fn) → fn.strict = true → ∀ args : List V, args.length = fn.arity →
      ∃ a ∈ args, le (M.fn g args) a

/-- **The compiler and the engine enforce the policy.** -/
def Enforces : Prop :=
  ∀ (text sig : String) (py : Option String) (fixSince : Bool) (sg : Efc.Sig) (f : Efc.Formula)
    (t : Efc.Enf.TNFormula) (l : Efc.Core.Loaded),
  -- the texts parse, and the compiler accepts the policy
  Efc.parseSig sig = .ok sg → (Efc.parseFormula text >>= Efc.Formula.init) = .ok f →
  compile fixSince sg f py t = .ok l →
  -- the user's functions; Lean's floats with the same bits are equal (`Float` is opaque in Lean)
  ∀ M : Meaning, M.Ok sg → (∀ a b : Float, a.toBits = b.toBits → a = b) →
  -- the policy is a closed formula `φ`, over events `E` that include the signature's
  ∃ E : Finset (String × ℕ), (∀ n p, sg.find? n = some (.pred p) → (n, p.arity) ∈ E) ∧
  ∃ φ : UFormula (voc M E), formula M E f = some φ ∧ φ.fv = ∅ ∧
  -- the numbers by which the engine calls the user's functions
  ∃ num : Numbers, num.Of M l ∧
  ∀ H : Host, Behaves M H l num →
  ∀ ord : ℕ → DB (voc M E).toSignature → List (Event (voc M E).toSignature),
    (∀ n D, D.Finite → ∀ ev, ev ∈ ord n D ↔ ev ∈ D) →
  -- every infinite input trace of events of the signature
  ∀ ρ : Trace (voc M E).toSignature, ρ.length = ⊤ →
    (∀ i, ∀ ev ∈ ρ.D i, ∃ p, sg.find? ev.e.1.1 = some (.pred p) ∧ p.arity = ev.e.1.2) →
  -- Algorithm 1, as long as the engine's calls return, outputs a prefix of a trace that satisfies `φ`
  -- at every time-point
  ∃ σ' : Trace (voc M E).toSignature, (∀ i, φ.satTr σ' Val.empty i) ∧
    ∀ k, ∃ s σ, (enforcer M E H sg l ord).run ρ k = some (s, σ) ∧ s ≠ .illegal ∧
      (s ≠ .stopped → ∀ i x, σ.seq.get? i = some x → σ'.seq.get? i = some x)

end EnfflashVerified.Named
