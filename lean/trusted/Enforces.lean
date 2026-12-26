/-
  **What the compiler and the tool guarantee** (`Enforces`). If the compiler accepts a policy, then for every log the
  output of the tool is at any moment a beginning of an infinite trace that satisfies the policy at every time-point.
  The tool refuses only wrong entries, and stops only at the limits of 64 bits or if a function reports an error.
  `README.md` says in which order to read this folder, what is trusted outside it, and what is not covered.

  The policies that the theorem covers are those that `Compiles` accepts. Its checks need not be read: if they reject a
  policy there is no program, and if they accept one the theorem holds for it.

  In the paper (§2.3) an enforcer is sound if its output satisfies the formula at the first time-point, for finite and
  infinite inputs; here at every time-point, for infinite inputs.
-/
import trusted.Engine
import Efc.Export

namespace EnfflashVerified

namespace Named
open Paper Aeneas Aeneas.Std enfflash_core

variable (M : Meaning) (E : Finset (String × ℕ)) (H : Host) (sg : Efc.Sig) (c : Efc.Core.Compiled)

/-! ## 1. The functions -/

/-- What the numbers of the engine's functions and operators stand for: the name and the number of
    arguments of each function, and the numbers of columns that each operator takes and gives. -/
structure Numbers where
  fn : ℕ → String × ℕ
  op : ℕ → ℕ × ℕ

/-- `num` is what the program says: the tables of functions and of operators. (It is free on the numbers that `c`
    does not have.) -/
structure Numbers.Of (num : Numbers) : Prop where
  fn : ∀ k x, c.calls[k]? = some x → num.fn k = x
  op : ∀ k x, c.operators[k]? = some x → num.op k = x.2

/-- The functions that the engine calls behave as `M` says, whenever they return. A call that does not return
    (division by zero, an exception in Python) stops the engine. -/
structure Behaves (num : Numbers) : Prop where
  /-- A function gives its value (`None` on a wrong number of arguments). -/
  call : ∀ f (args : Row) r, H.calls.call H.funs f args = .ok r →
    r = if args.val.length = (num.fn f.val).2 then some (M.fn (num.fn f.val).1 args.val) else none
  /-- A test holds if its comparison gives `1` on its two arguments. -/
  check : ∀ f (args : Row) b, H.calls.check H.funs f args = .ok b →
    (b = true ↔ ∃ op x y, c.tests[f.val]? = some op ∧ args.val = [x, y] ∧ M.fn (opFn op) [x, y] = .int 1)
  /-- An aggregation gives the rows of its value, in any order. -/
  aggregate : ∀ f (rows : alloc.vec.Vec Row) (X : Multiset (Fin (num.op f.val).1 → V)),
    X.map some = ((rows.val.map fun r => toVec (num.op f.val).1 r.val : List _) : Multiset _) →
    ∀ out, H.calls.aggregate H.funs f rows = .ok out → ∀ r, (∃ r' ∈ out.val, r'.val = r) ↔
      ∃ op, (∃ a, c.operators[f.val]? = some (op, a)) ∧ ∃ w ∈ M.agg op _ (num.op f.val).2 X, r = List.ofFn w

/-- Each call of a function returns, or fails with an error of `errs`; none runs forever. -/
structure Reports (errs : Set Error) : Prop where
  call : ∀ f a, (∃ r, H.calls.call H.funs f a = .ok r) ∨ ∃ e ∈ errs, H.calls.call H.funs f a = .fail e
  check : ∀ f a, (∃ r, H.calls.check H.funs f a = .ok r) ∨ ∃ e ∈ errs, H.calls.check H.funs f a = .fail e
  aggregate : ∀ f a, (∃ r, H.calls.aggregate H.funs f a = .ok r) ∨ ∃ e ∈ errs, H.calls.aggregate H.funs f a = .fail e

/-- What the functions must satisfy, built-in or the user's: they have the arities the signature declares,
    `eq` is equality, `geq` holds of natural numbers only if the first is not smaller, and the functions declared
    strict decrease some order in which no value has infinitely many below it. -/
structure Meaning.Ok : Prop where
  arity : ∀ g fn, sg.find? g = some (.func fn) → M.arity g = fn.arity
  eq : ∀ x y, M.fn "eq" [x, y] = .int 1 ↔ x = y
  geq : ∀ a b : ℕ, M.fn "geq" [.int a, .int b] = .int 1 → b ≤ a
  strict : ∃ le : V → V → Prop, (∀ a b c, le a b → le b c → le a c) ∧ (∀ d, {d' | le d' d}.Finite) ∧
    ∀ g fn, sg.find? g = some (.func fn) → fn.strict = true → ∀ args : List V, args.length = fn.arity →
      ∃ a ∈ args, le (M.fn g args) a

/-! ## 2. The log -/

/-- `tick()` alone: the entry only advances time. -/
def Entry.isTick (e : Entry) : Prop := e.events = [(utf8 "tick", [])]

/-- The time of entry `n`: the largest timestamp so far. -/
def timeAt (inp : ℕ → Entry) (n : ℕ) : ℕ := (Finset.range (n + 1)).sup fun m => (inp m).ts

/-- `n` with `k` arguments is an event of the log: one that the signature declares, `tp`, `ts` or `tick`. (The names
    left out are those that the signature has for the compiler's use.) -/
def IsEvent (n : String) (k : ℕ) : Prop :=
  (∃ p, sg.find? n = some (.pred p) ∧ p.kind = .Trace ∧ p.argTtts.length = k ∧ n ∉ ["~tp", "_tp", "tp", "ts", "tick"]) ∨
  (n, k) ∈ [("tp", 1), ("ts", 1), ("tick", 0)]

/-- An entry that the tool must refuse: an event with a wrong number of arguments, or a name that the program uses
    inside. (Other names that are no events are ignored.) -/
def Entry.wrong (e : Entry) : Prop :=
  ∃ n args, (utf8 n, args) ∈ e.events ∧ ¬ IsEvent sg n args.length ∧
    ((∃ k, IsEvent sg n k) ∨ n ∈ c.names ∨ n = "_tp")

/-- The database of entry `n`: its events, and `tp(n)` and `ts(t)` for its time `t`. -/
def dbAt (inp : ℕ → Entry) (n : ℕ) : DB (voc M E).toSignature :=
  {ev | IsEvent sg ev.e.1.1 ev.e.1.2 ∧
    ((utf8 ev.e.1.1, ev.args) ∈ (inp n).events ∨
      (ev.e.1.1, ev.args) ∈ [("tp", [.int n]), ("ts", [.int (timeAt inp n)])])}

open Classical in
/-- The outputs that entry `m` must give, as (entry, proactive, time): one proactive step for each time unit since
    the entry before, in order, then the reaction, unless the entry is `tick()` alone. -/
noncomputable def due (inp : ℕ → Entry) (m : ℕ) : List (ℕ × Bool × ℕ) :=
  (if m = 0 then [] else (List.range' (timeAt inp (m - 1)) (timeAt inp m - timeAt inp (m - 1))).map (m, true, ·)) ++
  if (inp m).isTick then [] else [(m, false, timeAt inp m)]

/-! ## 3. The output -/

/-- The events of the signature whose enforcement type satisfies `ok`. -/
def allowed (ok : Efc.Enftype → Bool) : Set (voc M E).ℰ :=
  {e | ∃ p, sg.find? e.1.1 = some (.pred p) ∧ ok p.enftype = true}
abbrev Causable := allowed M E sg Efc.Enftype.isCausable
abbrev Suppressable := allowed M E sg Efc.Enftype.isSuppressable

/-- `ev` is the event that the number and the arguments `x` stand for. -/
def Is (ev : Paper.Event (voc M E).toSignature) (x : U32 × List V) : Prop :=
  c.names[x.1.val]? = some ev.e.1.1 ∧ ev.args = x.2

/-- The events that a list of commands names. -/
def named (xs : alloc.vec.Vec (U32 × Row)) : DB (voc M E).toSignature := {ev | ∃ x ∈ xs.val, Is M E c ev (x.1, x.2.val)}

/-- Each command of the list names one event of `A`. -/
def Commands (A : Set (voc M E).ℰ) (xs : alloc.vec.Vec (U32 × Row)) : Prop :=
  ∀ x ∈ xs.val, ∃ ev, Is M E c ev (x.1, x.2.val) ∧ ev.e ∈ A

/-- The output trace. A reaction gives the database of its entry without the suppressed events and with the caused
    ones; a proactive step that inserts a time-point gives the caused events. -/
def points (inp : ℕ → Entry) (outs : List (ℕ × enforcer.Out Row)) : List (ℕ × DB (voc M E).toSignature) :=
  (outs.filter fun x => !x.2.proactive || x.2.inserted).map fun x =>
    (x.2.time.val, ((if x.2.proactive then ∅ else dbAt M E sg inp x.1) \ named M E c x.2.suppress) ∪ named M E c x.2.cause)

/-- What an output is for: its entry, whether it is proactive, and its time. -/
def stamp (x : ℕ × enforcer.Out Row) : ℕ × Bool × ℕ := (x.1, x.2.proactive, x.2.time.val)

/-- What holds of the tool while it runs. -/
structure Correct (inp : ℕ → Entry) (σ' : Trace (voc M E).toSignature) (d : Tool) : Prop where
  /-- The output so far is a beginning of `σ'`. -/
  output : ∀ i x, (points M E sg c inp d.outs)[i]? = some x → σ'.seq.get? i = some x
  /-- The signature allows the commands. -/
  allowed : ∀ x ∈ d.outs, Commands M E c (Causable M E sg) x.2.cause ∧ Commands M E c (Suppressable M E sg) x.2.suppress
  /-- The entries begun before the last one gave all outputs due, and there are no others, except that … -/
  complete : (List.range (d.begun - 1)).flatMap (due inp) <+: d.outs.map stamp
  /-- … the last entry gave a beginning of its own. -/
  inOrder : d.outs.map stamp <+: (List.range d.begun).flatMap (due inp)
  /-- No entry begun is wrong. -/
  right : ∀ m < d.begun, ¬ (inp m).wrong sg c

/-- The same outputs. (Only the commands within one output may come in another order; the tool sorts them.) -/
def SameOutputs (xs ys : List (ℕ × enforcer.Out Row)) : Prop :=
  List.Forall₂ (fun x y => stamp x = stamp y ∧ x.2.inserted = y.2.inserted ∧
    x.2.cause.val.Perm y.2.cause.val ∧ x.2.suppress.val.Perm y.2.suppress.val) xs ys

/-- **What holds of all runs of the tool** on the log `inp`, whose output is `σ'`: -/
def Runs (inp : ℕ → Entry) (σ' : Trace (voc M E).toSignature) : Prop :=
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
    ∀ errs why, Reports H errs → turns H c log stops inp n = .error (.failed why) →
      ∃ e, why = some e ∧ (e ∈ errs ∨ e = .integerOverflow ∨ e = .maximumSizeExceeded)

/-- **The compiler and the tool enforce the policy.** -/
def Enforces : Prop :=
  ∀ (py : Option String) (fixSince : Bool) (sg : Efc.Sig) (f : Efc.Formula) (c : Efc.Core.Compiled),
  -- the compiler accepts the policy `f` and gives `c`
  Efc.Compiles py fixSince sg f c →
  -- the tool reads from the bytes `c.tables` what `c` says of the numbers in the program
  (∃ v t, vecOf (bytes c.tables) = .ok v ∧ load.tables v.slice = .ok (some t) ∧ Same t c) ∧
  -- the functions; Lean's floats with the same bits are equal (`Float` is opaque in Lean)
  ∀ M : Meaning, M.Ok sg → (∀ a b : Float, a.toBits = b.toBits → a = b) →
  -- the policy is a closed formula `φ`, over events `E` that include those of the log
  ∃ E : Finset (String × ℕ), (∀ n k, IsEvent sg n k → (n, k) ∈ E) ∧
  ∃ φ : UFormula (voc M E), formula M E f = some φ ∧ φ.fv = ∅ ∧
  -- the numbers by which the engine calls the user's functions
  ∃ num : Numbers, num.Of c ∧
  ∀ H : Host, Behaves M H c num →
  -- every infinite log in which time passes every bound at some entry other than `tick()`
  ∀ inp : ℕ → Entry, (∀ t, ∃ n, ¬ (inp n).isTick ∧ t < timeAt inp n) →
  -- one trace that satisfies `φ` at every time-point, and that all runs of the tool give
  ∃ σ' : Trace (voc M E).toSignature, (∀ i, φ.satTr σ' Val.empty i) ∧ Runs M E H sg c inp σ'

end Named

end EnfflashVerified
