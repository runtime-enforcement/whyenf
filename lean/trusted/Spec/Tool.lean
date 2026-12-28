/-
  # What the tool guarantees (policies only)

  `Theorems.lean` states the two theorems of this file in full and proves them. Read first `Mfotl.lean` (formulas) and
  `Semantics.lean` (what they mean), then `Policy.lean` (the signature, as the parser gives it) and `Values.lean` (values,
  events, functions), then this file from top to bottom. (`Enforcement.lean` is for `.ef` programs; nothing here uses it.)

    1  Traces and terms
    2  MFOTL
    3  The tool: functions, log, run
    4  The two theorems

  ## What the theorems leave to trust

  1. **The six names marked IMPORTED** stand for the real compiler and the real Rust functions. If one of them were another
     function, the theorems would be about another tool. What to check is one line each: which function it is.
  2. **The parsers** of policies, signatures and logs make the `φ`, `sg` and `log` of the theorems from the files. The program
     then converts the arguments in the log to the declared types, and stops if it can't. The step from the parsed policy to `φ`
     belongs here too (`desugar` in `Efc/Pol.lean`), with the lengths of the units of time, such as days and months.
  3. **The rest of the Rust program**: it hands the compiler's program to the tool; it feeds the entries to the tool one after
     another, as `run` in section 3, and prints the time-points of an entry when `feed` has given them, and nothing if it
     stops in this entry; it calls Python, and computes the built-in functions; it writes and reads the state file.
  4. **The rows**: the theorems are about the tool whose rows are vectors of values. The program runs the same code with rows
     of its own (`CRow`), which share their memory because this is faster; they must behave like the vectors of their values,
     also when they are compared and hashed.
  5. **The models of the Rust collections** (hash maps, sets) and of shared memory (`Rc`, which behaves like the value it
     shares), `Collections.lean`. They take for granted that the Rust collections use the comparison and the
     hash of the values as documented; that the comparison itself is right is proved (`Proof/New/Order.lean`).
  6. **The tools**: Aeneas and Charon (Rust to Lean), the script that puts `Values.lean` into their output, Lean with
     Mathlib, the compilers, Python.
  7. **The system that is enforced**: it does what the tool commands, and sends `tick()` in time. The tool knows only the
     times in the log, not the clock.

  ## What the theorems do not cover

  - Runs with `--unverified`, and programs given as `.ef` files (see `../Ef/RunsEF.lean`).
  - Which policies the compiler accepts; whether the tool causes, suppresses or inserts more than needed; which entries with
    undeclared names it refuses, and which of these names it ignores.
  - How long the tool takes for an entry (with a function wrongly declared strict, it may be endless in practice), and
    running out of memory: all time-points that it inserts before one entry are kept until the entry has succeeded, which can
    be many after a long gap in the log.
  - Whether a number or a size was really too large when the tool stops for this reason: a tool that always stopped like this
    would satisfy both theorems.
  - What the tool still does after the last entry of a finite log, and the texts that it prints besides its commands.
  - Functions that are not as `Funs.Give` says, for example a Python aggregation whose result depends on the order of the
    rows.
-/
import Mathlib
import Aeneas
import trusted.Spec.Policy
import trusted.Spec.Values
import trusted.Spec.Semantics
import EnfflashCore.Extracted.Funs
import Efc.Pol

namespace EnfflashVerified
open Aeneas Aeneas.Std

/-! # 1. Traces and terms -/

/-- A trace: the time and the events of each time-point. Time never goes back, and passes every bound. -/
structure Trace where
  τ : ℕ → ℕ
  D : ℕ → Set Event
  mono : Monotone τ
  progress : ∀ t, ∃ i, t < τ i

/-- The value of a constant. -/
def Const.value : Const → Value
  | .Int i => .Int ⟨i.toBitVec⟩
  | .Bool b => .Bool b
  | .Float b => .Float ⟨b.toBitVec⟩
  | .Str s => .Str (str s)

/-- What the functions and aggregations mean. An aggregation takes rows, and gives rows of `m` values. -/
structure Meaning where
  fn : Name → List Value → Value
  agg : Name → (m : ℕ) → Multiset (List Value) → Finset (List Value)

/-- **The vocabulary** (`Draft.Vocabulary`): constants, functions and aggregations mean what `M` says. The numbers of
    arguments (`ι`, `ιF`, `ι'`; `0` unless given) are not read by the meaning of formulas; the traces of Algorithm 1 for
    `.ef` files read `ι`. -/
def Meaning.voc (M : Meaning) (ι : String → ℕ := fun _ => 0) (ιF : String → ℕ := fun _ => 0)
    (ι' : String → ℕ × ℕ := fun _ => (0, 0)) : Draft.Vocabulary where
  toNames := ToolNames
  𝔻 := Value
  ι := ι
  ne𝔻 := ⟨.Bool false⟩
  dec𝕍 := inferInstanceAs (DecidableEq String)
  decℰ := inferInstanceAs (DecidableEq String)
  ιF := ιF
  ι' := ι'
  fhat f := M.fn (str f)
  ωhat ω := M.agg (str ω)
  val := Const.value

/-! # 2. MFOTL: Figure 1 of the paper, as `Semantics.lean` has it -/

/-- The trace as formulas read it: `e(args)` holds at `i` if `D i` has the event with the name `e` and these arguments. -/
def Trace.read (M : Meaning) (σ : Trace) : Draft.Str M.voc where
  τ := σ.τ
  D i := {x | ∃ ev ∈ σ.D i, ev.1 = str x.1 ∧ ev.2.val = x.2}

namespace MFOTL

/-- The free variables (`Draft.Formula.fv`). They do not depend on what functions mean (`fv_voc`). -/
def fv (φ : MFOTL) : Set String := Draft.Formula.fv (V := Meaning.voc ⟨fun _ _ => .Bool false, fun _ _ _ => ∅⟩) φ

/-- `v, i ⊨_σ φ` (`Draft.Formula.sat`). -/
def sat (M : Meaning) (φ : MFOTL) (σ : Trace) (v : String → Value) (i : ℕ) : Prop :=
  Draft.Formula.sat (V := M.voc) φ (σ.read M) v i

end MFOTL

/-! # 3. The tool

`Result α` is what a Rust function gives: `.ok a`, an error `.fail e`, or `.div` if it does not end. -/

/-! ## The functions -/

variable {F : Type}

/-- They end, and give what `M` says or an error. So they are deterministic, and an aggregation does not depend on the order
    of the rows it gets. The rows that it gives may come in any order. -/
structure Funs.Give (I : Funs F) (funs : F) (M : Meaning) : Prop where
  ends : (∀ f args, I.call funs f args ≠ .div) ∧ ∀ op m rows, I.aggregate funs op m rows ≠ .div
  call : ∀ f args r, I.call funs f args = .ok r → r = M.fn f args.val
  aggregate : ∀ op m rows out, I.aggregate funs op m rows = .ok out →
    ∀ r, (∃ r' ∈ out.val, r'.val = r) ↔ r ∈ M.agg op m.val (rows.val.map (·.val) : List _)

/-- What is assumed of the meaning of the functions: `eq` is equality, and `geq` is right on natural numbers. -/
structure Meaning.Ok (M : Meaning) : Prop where
  eq : ∀ x y, M.fn (str "eq") [x, y] = .Int 1#i64 ↔ x = y
  geq : ∀ a b : I64, 0 ≤ a.val → 0 ≤ b.val → M.fn (str "geq") [.Int a, .Int b] = .Int 1#i64 → b.val ≤ a.val

/-! ## The log -/

structure Entry where
  ts : ℕ
  events : alloc.vec.Vec Event

/-- `tick()` alone only advances time. -/
def Entry.isTick (e : Entry) : Prop := e.events.val = [(str "tick", alloc.vec.Vec.new Value)]

/-- The time of entry `n`: the largest timestamp so far. -/
def timeAt (log : ℕ → Entry) (n : ℕ) : ℕ := (Finset.range (n + 1)).sup fun m => (log m).ts

/-- The signature declares `e`, with this number of arguments, or `e` is `tp(x)`, `ts(x)` or `tick()`. -/
def Sig.has (sg : Sig) (e : Event) : Prop :=
  (∃ d ∈ sg.events, str d.event = e.1 ∧ d.arity = e.2.val.length) ∨
    (e.1, e.2.val.length) ∈ [(str "tp", 1), (str "ts", 1), (str "tick", 0)]

/-- The events of entry `n` for the policy: those that the signature declares, `tp(n)`, and `ts(t)` for its time `t`.
    (Events `tp(x)` and `ts(x)` that stand in the log itself count as well.) -/
def seen (sg : Sig) (log : ℕ → Entry) (n : ℕ) : Set Event :=
  {e | e ∈ (log n).events.val ∧ sg.has e} ∪
  {e | ∃ x : I64, e.2.val = [.Int x] ∧ (e.1 = str "tp" ∧ x.val = n ∨ e.1 = str "ts" ∧ x.val = timeAt log n)}

/-! ## The compiler and the Rust functions -/

/-- A program for the tool: two blocks of bytes. -/
abbrev Program := alloc.vec.Vec U8 × alloc.vec.Vec U8

/-- IMPORTED (compiler). It accepts the policy `φ`, with the text `py` of the Python file and the option `--fix-since`, and
    writes the program `P`. -/
def CompilesTo (py : Option String) (fixSince : Bool) (sg : Sig) (φ : MFOTL) (P : Program) : Prop :=
  ∃ Q, Efc.Pol.CompilesTo py fixSince sg φ Q ∧
    P.1.val = Q.1.map (fun b => (UScalar.ofNatCore b.toNat b.toNat_lt : U8)) ∧
    P.2.val = Q.2.map (fun b => (UScalar.ofNatCore b.toNat b.toNat_lt : U8))

/-- IMPORTED (Rust). The state of the tool in memory. -/
abbrev Tool : Type := enfflash_core.tool.Tool enfflash_core.value.Row
abbrev Rows := enfflash_core.value.Row.Insts.Enfflash_coreCollTupleValue
/-- IMPORTED (Rust). Start with a program. `label`: with `--label`. -/
def Tool.start (P : Program) (label : Bool) : Result (Option Tool) := enfflash_core.tool.Tool.start Rows P label
/-- IMPORTED (Rust). Take the next entry of the log (`none`: refuse it). It gives the time-points to insert before the entry
    (each with its time and the events to cause), and the events to cause and to suppress in the entry itself. -/
noncomputable def Tool.feed (I : Funs F) (t : Tool) (funs : F) (time : U64) (events : alloc.vec.Vec Event) :
  Result (Option (Tool × alloc.vec.Vec (U64 × alloc.vec.Vec Event) × alloc.vec.Vec Event × alloc.vec.Vec Event)) :=
  enfflash_core.tool.Tool.feed Rows I t funs time events
/-- IMPORTED (Rust). The state as bytes, and back into a tool that has just started (`none`: refused). -/
noncomputable def Tool.save (t : Tool) : Result (Option (alloc.vec.Vec U8)) := enfflash_core.tool.Tool.save Rows t
noncomputable def Tool.restore (t : Tool) (state : alloc.vec.Vec U8) : Result (Option Tool) := enfflash_core.tool.Tool.restore Rows t state

/-! ## The run -/

/-- A number as a machine number, if it has 64 bits. -/
def u64 (n : ℕ) : Result U64 := if h : n < 2 ^ 64 then .ok (UScalar.ofNatCore n h) else .fail .integerOverflow

/-- A time-point of the output: an entry of the log, or one that the tool inserted. -/
structure Point where
  inserted : Bool
  time : ℕ
  log : Set Event
  cause : List Event
  suppress : List Event

/-- Its events: those of the log without the suppressed ones, and the caused ones. -/
def Point.events (p : Point) : Set Event := {e | (e ∈ p.log ∧ e ∉ p.suppress) ∨ e ∈ p.cause}

section
variable (I : Funs F) (funs : F) (sg : Sig) (P : Program) (label : Bool) (stops : ℕ → ℕ) (log : ℕ → Entry)

/-- What `r` gives. A refusal (`none`) counts as an error. -/
def accepted {α : Type} (r : Result (Option α)) : Result α := do
  let a ← r
  Result.ofOption a .panic

/-- The tool is stopped and started again from its saved state, `k` times. -/
noncomputable def restart : ℕ → Tool → Result Tool
  | 0, t => .ok t
  | k + 1, t => do
    let state ← accepted (Tool.save t)
    let new ← accepted (Tool.start P label)
    let t ← accepted (Tool.restore new state)
    restart k t

open Classical in
/-- **The run on the first `n` entries**: the tool and its output (`none`: it has refused an entry). Before it takes entry `n`,
    it is stopped and started again `stops n` times. -/
noncomputable def run : ℕ → Result (Option (Tool × List Point))
  | 0 => do
    let t ← accepted (Tool.start P label)
    .ok (some (t, []))
  | n + 1 => do
    let r ← run n
    match r with
    | none => .ok none
    | some (t, out) =>
      let t ← restart P label (stops n) t
      let time ← u64 (log n).ts
      let r ← Tool.feed I t funs time (log n).events
      .ok (r.map fun (t, inserted, cause, suppress) =>
        -- `tick()` alone gives no time-point
        let p := if (log n).isTick ∧ cause.val = [] ∧ suppress.val = [] then []
          else [⟨false, timeAt log n, seen sg log n, cause.val, suppress.val⟩]
        (t, out ++ inserted.val.map (fun (time, cause) => ⟨true, time.val, ∅, cause.val, []⟩) ++ p))
end

/-! # 4. The two theorems -/

/-- For both: the compiler accepts `φ`, the functions do what `M` says, and time passes every bound in the log. -/
structure Setting (py : Option String) (fixSince : Bool) (sg : Sig) (φ : MFOTL) (P : Program) (M : Meaning)
    (I : Funs F) (funs : F) (log : ℕ → Entry) : Prop where
  compiles : CompilesTo py fixSince sg φ P
  meaning : M.Ok
  functions : I.Give funs M
  progress : ∀ t, ∃ n, ¬ (log n).isTick ∧ t < timeAt log n

/-- **1. The output satisfies the policy.** Some trace `σ` satisfies `φ` at every time-point, and the output of every run is
    a beginning of `σ`: with or without `--label`, however often the tool is stopped and started again. -/
def Enforces : Prop :=
  ∀ py fixSince sg φ P M (F : Type) (I : Funs F) (funs : F) log, Setting py fixSince sg φ P M I funs log →
  φ.fv = ∅ ∧ ∃ σ : Trace, (∀ v i, φ.sat M σ v i) ∧
  ∀ label stops n t out, run I funs sg P label stops log n = .ok (some (t, out)) →
    (∀ i p, out[i]? = some p → σ.τ i = p.time ∧ σ.D i = p.events) ∧
    -- the tool causes and suppresses only what the signature allows
    (∀ p ∈ out, (∀ e ∈ p.cause, ∃ d ∈ sg.events, str d.event = e.1 ∧ d.arity = e.2.val.length ∧ d.causable) ∧
      ∀ e ∈ p.suppress, ∃ d ∈ sg.events, str d.event = e.1 ∧ d.arity = e.2.val.length ∧ d.suppressable) ∧
    -- it inserts at most one time-point for each time unit
    (out.filter (·.inserted)).Pairwise (·.time < ·.time) ∧
    -- it has refused every entry in which an event of the signature has a wrong number of arguments
    ∀ m < n, ∀ e ∈ (log m).events.val, (∃ d ∈ sg.events, str d.event = e.1) → sg.has e

/-- **2. The tool does not stop without a reason.** -/
def KeepsRunning : Prop :=
  ∀ py fixSince sg φ P M (F : Type) (I : Funs F) (funs : F) log, Setting py fixSince sg φ P M I funs log → ∀ label stops,
  let run := run I funs sg P label stops log
  -- it starts
  (∃ s, run 0 = .ok (some s)) ∧
  -- after `n` entries it takes the next one, unless …
  ∀ n t out, run n = .ok (some (t, out)) → (∃ s, run (n + 1) = .ok (some s)) ∨
    -- … it refuses the entry, which has an event that the signature does not declare with this number of arguments,
    (run (n + 1) = .ok none ∧ ∃ e ∈ (log n).events.val, ¬ sg.has e) ∨
    -- it stops (not while it is started again) with an error that some function gives for some arguments,
    ((∃ t', restart P label (stops n) t = .ok t') ∧ ∃ e, run (n + 1) = .fail e ∧
      ((∃ f args, I.call funs f args = .fail e) ∨ ∃ op m rows, I.aggregate funs op m rows = .fail e)) ∨
    -- a time or the number of time-points is beyond 63 bits,
    2 ^ 63 ≤ timeAt log n + n + 1 ∨
    -- or a number or a size is too large for the machine
    run (n + 1) = .fail .integerOverflow ∨ run (n + 1) = .fail .maximumSizeExceeded

end EnfflashVerified
