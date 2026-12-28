/-
  **The former statement** (`OnLoaded.Enforces`), until 25 Dec 2026 `Enforces` in `trusted/`: the engine
  starts from the compiler's program itself (`Core.Loaded`), copied by hand-written code, and not from its bytes.
  The definitions are those of commit b23dcac7, word for word, except that `Numbers.Of` says one thing more. They
  have their old names, in the namespace `OnLoaded`; the present ones are in `Tool.lean`.
-/
import Spec.Alg
import Spec.Loaded

namespace EnfflashVerified.Gen.OnLoaded
open Draft (DB DBOf Enforcer)
open EnfflashVerified.EfNew (Trace runA)
open Named Aeneas Aeneas.Std enfflash_core EnfflashCore

variable {V : Type} [Vals V]

/-- The new table of a relation (unused if it has no rows). -/
def newTable (H : Host V) : Efc.Core.Rel → Result (table.Table V (Row V))
  | .rows w sparse => do
    let w ← Result.ofOption (usize w) .integerOverflow
    if sparse then table.Table.sparse H.key H.row w core.num.Usize.MAX else table.Table.new H.key H.row w
  | _ => table.Table.new H.key H.row 0#usize

/-- The engine's program and its initial state. -/
def create (H : Host V) (l : Efc.Core.Loaded) : Result (engine.Program V × engine.Engine V (Row V)) := do
  let tables ← l.rels.mapM (newTable H)
  let none' ← newTable H (.check 0)
  let prog ← Result.ofOption (liftProgram l.prog) .integerOverflow
  let rels ← Result.ofOption (liftRels (fun p => tables.getD p none') l.rels >>= vec) .integerOverflow
  let windows ← Result.ofOption (l.windows.mapM liftWindow >>= vec) .integerOverflow
  let e ← engine.Engine.new H.key H.row prog rels windows
  .ok (prog, e)

variable (M : Meaning V) (E : Finset (String × ℕ)) (H : Host V) (sg : Efc.Sig) (l : Efc.Core.Loaded)

/-- `ev` is the event `x` of the engine. -/
def Is (ev : Draft.Event (voc M E).toSignature) (x : U32 × List V) : Prop :=
  l.names[x.1.val]? = some ev.e.1.1 ∧ ev.args = x.2

/-- Each event of `C` is hidden or one of `A`. -/
def Legal (A : Set (voc M E).ℰ) (C : Set (U32 × List V)) : Prop :=
  ∀ x ∈ C, (∃ n, l.names[x.1.val]? = some n ∧ hidden n = true) ∨ ∃ ev, Is M E l ev x ∧ ev.e ∈ A

/-- The events of `C` that are not hidden, as events of `A`. -/
def visible (A : Set (voc M E).ℰ) (C : Set (U32 × List V)) : DBOf (voc M E).toSignature A :=
  ⟨{ev | ev.e ∈ A ∧ hidden ev.e.1.1 = false ∧ ∃ x ∈ C, Is M E l ev x}, fun _ h => h.1⟩

/-- What the engine gets: the events of `evs` that the program knows and, if it reads `_tp`, the
    number `n` of time-points output so far. -/
def input (n : ℕ) (evs : List (Draft.Event (voc M E).toSignature)) : Result (alloc.vec.Vec (U32 × (Row V))) := do
  let xs := evs.filterMap fun ev => (EnfflashVerified.number l ev.e.1.1).map (·, ev.args)
  let rows ← (xs ++ EnfflashVerified.outTpEv l n).mapM fun x : U32 × List V => do
    let row ← vecOf x.2
    .ok (x.1, row)
  vecOf rows

/-- `react` and `act` of the engine, at time `τ`, after `n` time-points of the output. -/
noncomputable def react (prog : engine.Program V) (e : engine.Engine V (Row V)) (n τ : ℕ) (evs : List (Draft.Event (voc M E).toSignature)) :
    Result (engine.Engine V (Row V)) := do
  let now ← u64Of τ
  let D ← input M E l n evs
  engine.Engine.react H.key H.row H.calls e prog H.funs now D

noncomputable def act (prog : engine.Program V) (e : engine.Engine V (Row V)) (n τ : ℕ) : Result (Bool × engine.Engine V (Row V)) := do
  let now ← u64Of τ
  let D ← input M E l n []
  engine.Engine.act H.key H.row H.calls e prog H.funs now D

open Classical in
/-- **The engine as an enforcer** `(𝒮, s₀, μ, ν)`: `μ` is `react`, `ν` is `act`. The events of a
    time-point reach the engine in any order (`ord`). If `act` inserts a time-point without visible
    events, it is in the trace here, but the tool prints the same as if it had inserted none. -/
noncomputable def enforcer (ord : ℕ → DB (voc M E).toSignature → List (Draft.Event (voc M E).toSignature)) :
    Enforcer (voc M E).toSignature (Causable M E sg) (Suppressable M E sg) where
  𝒮 := (State V)
  s₀ := match value? (create H l) with
    | some (prog, e) => .running prog e
    | none => .stopped
  μ s n τ D :=
    match s with
    | .running prog e =>
      match value? (react M E H l prog e n τ (ord n D)) with
      | some e' =>
        let C := events e'.caused.val
        let S := events e'.suppressed.val
        if Legal M E l (Causable M E sg) C ∧ Legal M E l (Suppressable M E sg) S
        then (.running prog e', visible M E l _ C, visible M E l _ S)
        else (.illegal, visible M E l _ ∅, visible M E l _ ∅)
      | none => (.stopped, visible M E l _ ∅, visible M E l _ ∅)
    | s => (s, visible M E l _ ∅, visible M E l _ ∅)
  ν s n t :=
    match s with
    | .running prog e =>
      match value? (act M E H l prog e n t) with
      | some (true, e') =>
        let C := events e'.caused.val
        if Legal M E l (Causable M E sg) C then (.running prog e', some (visible M E l _ C)) else (.illegal, none)
      | some (false, e') => (.running prog e', none)
      | none => (.stopped, none)
    | s => (s, none)

/-- What the numbers of the engine's functions and operators stand for: the name and the number of
    arguments of each function, and the numbers of columns that each operator takes and gives. -/
structure Numbers where
  fn : ℕ → String × ℕ
  op : ℕ → ℕ × ℕ
  /-- The numbers that the program uses. -/
  dom : Dom := {}

/-- `num` is what the program says: the table of functions, with their arities, and the columns
    with which each aggregation uses its operator. (It is free on the numbers that `l` does not use.) -/
structure Numbers.Of (num : Numbers) : Prop where
  fn : ∀ k n, l.calls[k]? = some n → num.fn k = (n, M.arity n)
  op : ∀ p k args groups vars c, Efc.Core.Def.agg p k args groups vars c ∈ l.prog.defs →
    num.op k = (args.length, (Efc.Check.width l.rels p).getD 0 - groups.length)
  /-- Not in the former statement: also for an operator that no aggregation uses. -/
  opOf : ∀ k op, l.operators[k]? = some op → num.op k = Efc.Arity.opOf l op

/-- The functions that the engine calls behave as `M` says, whenever they return. A call that does not return
    (division by zero, an exception in Python) stops the engine. -/
structure Behaves (num : Numbers) : Prop where
  /-- A function gives its value (`None` on a wrong number of arguments). -/
  call : ∀ f (args : Row V) r, H.calls.call H.funs f args = .ok r →
    r = if args.val.length = (num.fn f.val).2 then some (M.fn (num.fn f.val).1 args.val) else none
  /-- A test holds if its comparison gives `1` on its two arguments. -/
  check : ∀ f (args : Row V) b, H.calls.check H.funs f args = .ok b →
    (b = true ↔ ∃ op x y, l.tests[f.val]? = some op ∧ args.val = [x, y] ∧ M.fn (opFn op) [x, y] = Vals.of (.int 1))
  /-- An aggregation gives the rows of its value, in any order. -/
  aggregate : ∀ f (rows : alloc.vec.Vec (Row V)),
    (∀ r ∈ rows.val, r.val.length = (num.op f.val).1) →
    ∀ out, H.calls.aggregate H.funs f rows = .ok out → ∀ r, (∃ r' ∈ out.val, r'.val = r) ↔
      ∃ op, l.operators[f.val]? = some op ∧ r ∈ M.agg op (num.op f.val).1 (num.op f.val).2 (rows.val.map (·.val) : List (List V)) ∧
        r.length = (num.op f.val).2

/-- **What the verified mode runs**, with `extract` for the extraction (which is in `IO`). -/
def compileWith {m : Type → Type} [Monad m] (extract : Efc.Enf.NFormula → m (Except String Efc.Enf.TNFormula))
    (py : Option String) (fs : Bool) (sg : Efc.Sig) (f : Efc.Formula) : m (Except String Efc.Fragment.Out) :=
  match Efc.verifiedFront fs sg f with
  | .error e => pure (.error e)
  | .ok (f0, nf) => do
    match ← extract nf with
    | .error e => pure (.error e)
    | .ok t => pure (Efc.verifiedBuild fs sg f f0 py t)

/-- **The compiler can give the program `l` for the policy `f`**: with some result `t` of the extraction,
    which is not verified (`verifiedBuild` checks `t`). -/
def Compiles (py : Option String) (fs : Bool) (sg : Efc.Sig) (f : Efc.Formula) (l : Efc.Core.Loaded) : Prop :=
  ∃ (t : Except String Efc.Enf.TNFormula) (o : Efc.Fragment.Out),
    compileWith (m := Id) (fun _ => t) py fs sg f = .ok o ∧ o.l = l

variable (V) in
/-- **The compiler and the engine enforce the policy.** -/
def Enforces : Prop :=
  ∀ (py : Option String) (fixSince : Bool) (sg : Efc.Sig) (f : Efc.Formula) (l : Efc.Core.Loaded),
  -- the compiler accepts the policy `f` and gives the program `l`
  Compiles py fixSince sg f l →
  -- the functions; Lean's floats with the same bits are equal (`Float` is opaque in Lean)
  ∀ M : (Meaning V), M.Ok sg → M.Geq → ConstsOk V →
  -- the policy is a closed formula `φ`, over events `E` that include the signature's
  ∃ E : Finset (String × ℕ), (∀ n p, sg.find? n = some (.pred p) → (n, p.arity) ∈ E) ∧
  ∃ φ : UFormula (voc M E), formula M E f = some φ ∧ φ.fv = ∅ ∧
  -- the numbers by which the engine calls the user's functions
  ∃ num : Numbers, num.Of M l ∧
  ∀ H : (Host V), Behaves M H l num →
  ∀ ord : ℕ → DB (voc M E).toSignature → List (Draft.Event (voc M E).toSignature),
    (∀ n D, D.Finite → ∀ ev, ev ∈ ord n D ↔ ev ∈ D) →
  -- every infinite input trace of events that the signature declares, with that number of arguments
  ∀ ρ : Trace (voc M E).toSignature, ρ.length = ⊤ →
    (∀ i, ∀ ev ∈ ρ.D i, ∃ p, sg.find? ev.e.1.1 = some (.pred p) ∧ p.arity = ev.e.1.2) →
  -- Algorithm 1, as long as the engine's calls return, outputs a prefix of a trace that satisfies `φ`
  -- at every time-point
  ∃ σ' : Trace (voc M E).toSignature, (∀ v i, φ.satTr σ' v i) ∧
    ∀ k, ∃ s σ, runA (enforcer M E H sg l ord) ρ k = some (s, σ) ∧ s ≠ .illegal ∧
      (s ≠ .stopped → ∀ i x, σ.seq.get? i = some x → σ'.seq.get? i = some x)

end EnfflashVerified.Gen.OnLoaded
