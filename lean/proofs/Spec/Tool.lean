/-
  **The policy, the tool and its run, for any type `V` of values** (`Vals`). `formula` is the formula that a policy
  stands for. The rest is about the tool: the meaning of the functions, the run on a log, and what holds of all runs. The functions
  that read constants and write values come with the `Host`.
-/
import Spec.Vals
import Spec.Base
import EnfflashCore.Partial

namespace EnfflashVerified.Gen
open Draft (Vocabulary Term DB)
open EnfflashVerified.EfNew (Trace)
open Named Aeneas Aeneas.Std enfflash_core

variable {V : Type} [Vals V]

section

/-- The functions and aggregations, built-in or the user's, as mathematical functions. A comparison is a
    function whose value is `1` where it holds. `Meaning.Ok` says what is assumed of them, which is little. -/
structure Meaning (V : Type) where
  arity : String → ℕ
  fn : String → List V → V
  /-- The rows that an aggregation gives, for `m` results, from a multiset of rows of `n` values. Of the result, only rows
      of `m` values count. -/
  agg : Efc.Core.Operator → (n m : ℕ) → Multiset (List V) → Finset (List V)

/-- The vocabulary (of OneEF), for a finite set `E` of events. A constant is written as its value. -/
@[reducible] def voc (M : Meaning V) (E : Finset (String × ℕ)) : Vocabulary where
  𝔻 := V
  ℰ := {e // e ∈ E}
  ι e := e.1.2
  𝕍 := String
  𝔽 := String
  Ω := Efc.Core.Operator × ℕ × ℕ
  𝕂 := V
  ne𝔻 := ⟨Vals.of (.int 0)⟩
  ιF := M.arity
  ι' ω := ω.2
  fhat := M.fn
  ωhat ω m X := (M.agg ω.1 ω.2.1 m X).filter (·.length = m)
  val c := c

variable (M : Meaning V) (E : Finset (String × ℕ))

mutual
def term : Efc.Term String → Term (voc M E).toNames
  | .var x => .var x
  | .const d => .const (Vals.of (Efc.EF.domToEf d))
  | .app f ts => .app f (terms ts)
def terms : List (Efc.Term String) → List (Term (voc M E).toNames)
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
  | .eqConst t d => some (.eq (term M E t) (Vals.of (Efc.EF.domToEf d)))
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

end

section

abbrev Row (V : Type) := alloc.vec.Vec V

/-- What the engine calls: comparison and hashing of values and rows (any), and the functions. -/
structure Host (V : Type) where
  F : Type
  funs : F
  key : coll.Key V
  rowKey : coll.Key (Row V)
  calls : coll.Functions F V
  /-- How the constants of the program and of the state file are read, and values are written into the state file. -/
  const : load.Constant V
  insp : save.Inspect V

/-- The constants of the program are read as their values. -/
structure ConstOk (C : load.Constant V) : Prop where
  int : ∀ i : I64, C.int i = .ok (Vals.of (.int i.val))
  bool : ∀ b, C.bool b = .ok (Vals.of (.bool b))
  float : ∀ (u : U64) (f : Float), u.val = f.toBits.toNat → C.float u = .ok (some (Vals.of (.float f)))
  str : ∀ (v : alloc.vec.Vec U8) (s : String), v.val = utf8 s → C.str v = .ok (some (Vals.of (.str s)))

/-- `w` is read as the value `v`. -/
def Back (C : load.Constant V) (v : V) : save.View → Prop
  | .Int i => C.int i = .ok v
  | .Bool b => C.bool b = .ok v
  | .Float u => C.float u = .ok (some v)
  | .Str x => C.str x = .ok (some v)

/-- What is written for a value is read as this value. (To write it can fail: today's values have integers of any size.) -/
def InspOk (C : load.Constant V) (I : save.Inspect V) : Prop := ∀ v, EnfflashCore.Ret (I.view v) (Back C v)

/-- What is assumed of the constants and of the state file. -/
structure Host.Ok (H : Host V) : Prop where
  const : ConstOk H.const
  insp : InspOk H.const H.insp

/-- Rows are vectors of values. -/
def Host.row (H : Host V) : coll.Tuple (Row V) V := ⟨H.rowKey, fun v => .ok v.deref, .ok⟩

/-- The engine's program and its initial state, read from the bytes. -/
noncomputable def create (H : Host V) (c : Efc.Core.Compiled) : Result (engine.Program V × engine.Engine V (Row V)) := do
  let v ← vecOf (bytes c.program)
  let r ← load.program H.key H.const H.row v.slice
  Result.ofOption r .panic

/-! ## 2. The loop -/

/-- An entry of the log: a timestamp, and events (name in UTF-8, arguments). -/
structure Entry (V : Type) where
  ts : ℕ
  events : List (List U8 × List V)

/-- The events of the log as the Rust code gets them. -/
def logEvent : enforcer.Event (alloc.vec.Vec U8 × (Row V)) (Row V) := ⟨fun x => .ok x.1.deref, fun x => .ok x.2⟩

/-- The tool while it runs: the enforcer, how many entries it has begun, and the outputs, each with its entry. -/
structure Tool (V : Type) where
  enf : enforcer.Enforcer V (Row V)
  begun : ℕ
  outs : List (ℕ × enforcer.Out (Row V))

variable (H : Host V) (c : Efc.Core.Compiled) (log : Bool)

/-- The enforcer at the start, from the compiler's bytes. `log`: it notes which rules apply, for `--label`. -/
noncomputable def start : Result (enforcer.Enforcer V (Row V)) := do
  let (prog, e) ← create H c
  let v ← vecOf (bytes c.tables)
  let r ← load.tables v.slice
  let t ← Result.ofOption r .panic
  enforcer.Enforcer.new H.key H.const H.row prog e t log

/-- `Enforcer.begin` with the entry `e`. -/
noncomputable def begin (enf : enforcer.Enforcer V (Row V)) (e : Entry V) :
    Result (core.result.Result Unit enforcer.Refusal × enforcer.Enforcer V (Row V)) := do
  let time ← u64Of e.ts
  let evs ← e.events.mapM fun x : List U8 × List V => do
    let n ← vecOf x.1
    let args ← vecOf x.2
    .ok (n, args)
  let evs ← vecOf evs
  enforcer.Enforcer.begin H.key H.const H.row logEvent enf time evs

/-- The tool is stopped and resumed: `save` gives the bytes of the state file, and `restore` reads them into a new
    enforcer, made from the same program. -/
noncomputable def resume (enf : enforcer.Enforcer V (Row V)) : Except Stop (enforcer.Enforcer V (Row V)) :=
  match outcome (do
    let b ← save.save H.key H.const H.insp H.row enf
    match b with
    | none => .ok none
    | some b =>
      let new ← start H c log
      let (r, enf) ← restore.restore H.key H.const H.row new b.slice
      .ok (r.map fun _ => enf)) with
  | .error s => .error s
  | .ok none => .error .state
  | .ok (some enf) => .ok enf

/-- This, `k` times in a row. -/
noncomputable def resumes : ℕ → enforcer.Enforcer V (Row V) → Except Stop (enforcer.Enforcer V (Row V))
  | 0, enf => .ok enf
  | k + 1, enf => resume H c log enf >>= resumes k

/-- **One turn of the loop**: a step, whose output is given out at once, or the next entry if no step is left. Before
    entry `m`, the tool is stopped and resumed `stops m` times. -/
noncomputable def turn (stops : ℕ → ℕ) (inp : ℕ → (Entry V)) (d : Tool V) : Except Stop (Tool V) :=
  match outcome (enforcer.Enforcer.step H.key H.const H.row H.calls d.enf H.funs) with
  | .error s => .error s
  | .ok (.Err r, _) => .error (.refused (d.begun - 1) r)
  | .ok (.Ok (some o), enf) => .ok { d with enf, outs := d.outs ++ [(d.begun - 1, o)] }
  | .ok (.Ok none, enf) =>
    match resumes H c log (stops d.begun) enf >>= fun enf => outcome (begin H enf (inp d.begun)) with
    | .error s => .error s
    | .ok (.Err r, _) => .error (.refused d.begun r)
    | .ok (.Ok _, enf) => .ok { d with enf, begun := d.begun + 1 }

/-- The tool after `n` turns, or why it stopped before. -/
noncomputable def turns (stops : ℕ → ℕ) (inp : ℕ → (Entry V)) : ℕ → Except Stop (Tool V)
  | 0 => match outcome (start H c log) with
    | .error s => .error s
    | .ok enf => .ok ⟨enf, 0, []⟩
  | n + 1 => match turns stops inp n with
    | .error s => .error s
    | .ok d => turn H c log stops inp d

end

variable (M : Meaning V) (E : Finset (String × ℕ)) (H : Host V) (sg : Efc.Sig) (c : Efc.Core.Compiled)

/-- The functions that the engine calls behave as `M` says, whenever they return. A call that does not return
    (division by zero, an exception in Python) stops the engine. -/
structure Behaves (num : Numbers) : Prop where
  /-- A function gives its value (`None` on a wrong number of arguments). -/
  call : ∀ f (args : (Row V)) r, H.calls.call H.funs f args = .ok r →
    r = if args.val.length = (num.fn f.val).2 then some (M.fn (num.fn f.val).1 args.val) else none
  /-- A test holds if its comparison gives `1` on its two arguments. -/
  check : ∀ f (args : (Row V)) b, H.calls.check H.funs f args = .ok b →
    (b = true ↔ ∃ op x y, c.tests[f.val]? = some op ∧ args.val = [x, y] ∧ M.fn (opFn op) [x, y] = Vals.of (.int 1))
  /-- An aggregation gives the rows of its value, in any order. -/
  aggregate : ∀ f (rows : alloc.vec.Vec (Row V)),
    (∀ r ∈ rows.val, r.val.length = (num.op f.val).1) →
    ∀ out, H.calls.aggregate H.funs f rows = .ok out → ∀ r, (∃ r' ∈ out.val, r'.val = r) ↔
      ∃ op, (∃ a, c.operators[f.val]? = some (op, a)) ∧ r ∈ M.agg op (num.op f.val).1 (num.op f.val).2 (rows.val.map (·.val) : List (List V)) ∧
        r.length = (num.op f.val).2

/-- The numbers of functions, tests and operators that a program uses. -/
structure Dom where
  fn : ℕ → Prop := fun _ => True
  test : ℕ → Prop := fun _ => True
  op : ℕ → Prop := fun _ => True

/-- The numbers in the tables of `c`. -/
def Dom.ofC (c : Efc.Core.Compiled) : Dom := ⟨(· < c.calls.length), (· < c.tests.length), (· < c.operators.length)⟩

/-- Each call of a function that the program uses returns, or fails with an error of `errs`; none runs forever. -/
structure Reports (D : Dom) (errs : Set Error) : Prop where
  call : ∀ f a, D.fn f.val → (∃ r, H.calls.call H.funs f a = .ok r) ∨ ∃ e ∈ errs, H.calls.call H.funs f a = .fail e
  check : ∀ f a, D.test f.val → (∃ r, H.calls.check H.funs f a = .ok r) ∨ ∃ e ∈ errs, H.calls.check H.funs f a = .fail e
  aggregate : ∀ f a, D.op f.val → (∃ r, H.calls.aggregate H.funs f a = .ok r) ∨ ∃ e ∈ errs, H.calls.aggregate H.funs f a = .fail e

/-- `geq` orders natural numbers. -/
def Meaning.Geq : Prop := ∀ a b : ℕ, M.fn "geq" [Vals.of (.int a), Vals.of (.int b)] = Vals.of (.int 1) → b ≤ a

/-- What the functions must satisfy, built-in or the user's: they have the arities the signature declares,
    `eq` is equality, and the functions declared strict decrease some order in which no value has infinitely many
    below it. (What is asked of `geq` is `TpOrd`.) -/
structure Meaning.Ok : Prop where
  arity : ∀ g fn, sg.find? g = some (.func fn) → M.arity g = fn.arity
  eq : ∀ x y, M.fn "eq" [x, y] = Vals.of (.int 1) ↔ x = y
  strict : ∃ le : V → V → Prop, (∀ a b c, le a b → le b c → le a c) ∧ (∀ d, {d' | le d' d}.Finite) ∧
    ∀ g fn, sg.find? g = some (.func fn) → fn.strict = true → ∀ args : List V, args.length = fn.arity →
      ∃ a ∈ args, le (M.fn g args) a

/-! ## 2. The log -/

/-- `tick()` alone: the entry only advances time. -/
def Entry.isTick (e : Entry V) : Prop := e.events = [(utf8 "tick", [])]

/-- The time of entry `n`: the largest timestamp so far. -/
def timeAt (inp : ℕ → (Entry V)) (n : ℕ) : ℕ := (Finset.range (n + 1)).sup fun m => (inp m).ts

/-- An entry that the tool must refuse: an event with a wrong number of arguments, or a name that the program uses
    inside. (Other names that are no events are ignored.) -/
def Entry.wrong (e : Entry V) : Prop :=
  ∃ n args, (utf8 n, args) ∈ e.events ∧ ¬ IsEvent sg n args.length ∧
    ((∃ k, IsEvent sg n k) ∨ n ∈ c.names ∨ n = "_tp")

/-- The database of entry `n`: its events, and `tp(n)` and `ts(t)` for its time `t`. -/
def dbAt (inp : ℕ → (Entry V)) (n : ℕ) : DB (voc M E).toSignature :=
  {ev | IsEvent sg ev.e.1.1 ev.e.1.2 ∧
    ((utf8 ev.e.1.1, ev.args) ∈ (inp n).events ∨
      (ev.e.1.1, ev.args) ∈ [("tp", [Vals.of (.int n)]), ("ts", [Vals.of (.int (timeAt inp n))])])}

open Classical in
/-- The outputs that entry `m` must give, as (entry, proactive, time): one proactive step for each time unit since
    the entry before, in order, then the reaction, unless the entry is `tick()` alone. -/
noncomputable def due (inp : ℕ → (Entry V)) (m : ℕ) : List (ℕ × Bool × ℕ) :=
  (if m = 0 then [] else (List.range' (timeAt inp (m - 1)) (timeAt inp m - timeAt inp (m - 1))).map (m, true, ·)) ++
  if (inp m).isTick then [] else [(m, false, timeAt inp m)]

/-! ## 3. The output -/

/-- The events of the signature whose enforcement type satisfies `ok`. -/
def allowed (ok : Efc.Enftype → Bool) : Set (voc M E).ℰ :=
  {e | ∃ p, sg.find? e.1.1 = some (.pred p) ∧ ok p.enftype = true}
abbrev Causable := allowed M E sg Efc.Enftype.isCausable
abbrev Suppressable := allowed M E sg Efc.Enftype.isSuppressable

/-- The events with the number of arguments that the signature declares. -/
def Exact : Set (voc M E).ℰ := {e | ∀ p, sg.find? e.1.1 = some (.pred p) → e.1.2 = p.arity}

/-- `ev` is the event that the number and the arguments `x` stand for. -/
def Is (ev : Draft.Event (voc M E).toSignature) (x : U32 × List V) : Prop :=
  c.names[x.1.val]? = some ev.e.1.1 ∧ ev.args = x.2

/-- The events that a list of commands names. -/
def named (xs : alloc.vec.Vec (U32 × (Row V))) : DB (voc M E).toSignature := {ev | ∃ x ∈ xs.val, Is M E c ev (x.1, x.2.val)}

/-- Each command of the list names one event of `A`. -/
def Commands (A : Set (voc M E).ℰ) (xs : alloc.vec.Vec (U32 × (Row V))) : Prop :=
  ∀ x ∈ xs.val, ∃ ev, Is M E c ev (x.1, x.2.val) ∧ ev.e ∈ A

/-- The output trace. A reaction gives the database of its entry without the suppressed events and with the caused
    ones; a proactive step that inserts a time-point gives the caused events. -/
def points (inp : ℕ → (Entry V)) (outs : List (ℕ × enforcer.Out (Row V))) : List (ℕ × DB (voc M E).toSignature) :=
  (outs.filter fun x => !x.2.proactive || x.2.inserted).map fun x =>
    (x.2.time.val, ((if x.2.proactive then ∅ else dbAt M E sg inp x.1) \ named M E c x.2.suppress) ∪ named M E c x.2.cause)

/-- What an output is for: its entry, whether it is proactive, and its time. -/
def stamp (x : ℕ × enforcer.Out (Row V)) : ℕ × Bool × ℕ := (x.1, x.2.proactive, x.2.time.val)

/-- Every event of `σ'` is one of an entry, or one that the program knows and the signature allows to cause, with the
    declared number of arguments. -/
def Known (inp : ℕ → (Entry V)) (σ' : Trace (voc M E).toSignature) : Prop :=
  ∀ i, ∀ ev ∈ σ'.D i, (∃ j, ev ∈ dbAt M E sg inp j) ∨ (ev.e.1.1 ∈ c.names ∧ ev.e ∈ Causable M E sg ∩ Exact M E sg)

/-- What holds of the tool while it runs. -/
structure Correct (inp : ℕ → (Entry V)) (σ' : Trace (voc M E).toSignature) (d : Tool V) : Prop where
  /-- The output so far is a beginning of `σ'`. -/
  output : ∀ i x, (points M E sg c inp d.outs)[i]? = some x → σ'.seq.get? i = some x
  /-- The signature allows the commands, with these numbers of arguments. -/
  allowed : ∀ x ∈ d.outs, Commands M E c (Causable M E sg ∩ Exact M E sg) x.2.cause ∧
    Commands M E c (Suppressable M E sg ∩ Exact M E sg) x.2.suppress
  /-- The entries begun before the last one gave all outputs due, and there are no others, except that … -/
  complete : (List.range (d.begun - 1)).flatMap (due inp) <+: d.outs.map stamp
  /-- … the last entry gave a beginning of its own. -/
  inOrder : d.outs.map stamp <+: (List.range d.begun).flatMap (due inp)
  /-- No entry begun is wrong. -/
  right : ∀ m < d.begun, ¬ (inp m).wrong sg c

/-- The same outputs. (Only the commands within one output may come in another order; the tool sorts them.) -/
def SameOutputs (xs ys : List (ℕ × enforcer.Out (Row V))) : Prop :=
  List.Forall₂ (fun x y => stamp x = stamp y ∧ x.2.inserted = y.2.inserted ∧
    x.2.cause.val.Perm y.2.cause.val ∧ x.2.suppress.val.Perm y.2.suppress.val) xs ys

/-- **What holds of all runs of the tool** on the log `inp`, whose output is `σ'`: -/
def Runs (D : Dom) (inp : ℕ → (Entry V)) (σ' : Trace (voc M E).toSignature) : Prop :=
  -- with or without `--label` (`log`), for all ways to stop and resume the tool (`stops m` times before entry `m`), and
  -- for all moments `n` of the run
  ∀ (log : Bool) (stops : ℕ → ℕ) n,
    -- while the tool runs, its output is correct
    (∀ d, turns H c log stops inp n = .ok d → Correct M E sg c inp σ' d) ∧
    -- and it is that of the tool without `--label` that is never stopped, while this one runs too
    (∀ d d', turns H c log stops inp n = .ok d → turns H c false (fun _ => 0) inp n = .ok d' →
      d.begun = d'.begun ∧ SameOutputs d.outs d'.outs) ∧
    -- it refuses an entry only if this is wrong, or if its time or the number of time-points so far (at most one for
    -- each time unit and one for each entry) is beyond 63 bits
    (∀ m r, turns H c log stops inp n = .error (.refused m r) → match r with
      | .Pending => False
      | .Overflow => 2 ^ 63 ≤ timeAt inp m + m + 1
      | _ => (inp m).wrong sg c) ∧
    -- it never refuses to save its state, nor the file that it wrote
    turns H c log stops inp n ≠ .error .state ∧
    -- a call fails only with an error of a function, or because a number or a size is beyond 64 bits
    ∀ errs why, Reports H D errs → turns H c log stops inp n = .error (.failed why) →
      ∃ e, why = some e ∧ (e ∈ errs ∨ e = .integerOverflow ∨ e = .maximumSizeExceeded)

end EnfflashVerified.Gen
