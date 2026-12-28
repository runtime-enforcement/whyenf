/-
  DRAFT for François (scratch): **what the tool guarantees for `.ef` files**, in the form of `Enforces` and
  `KeepsRunning` (trusted/Spec/Tool.lean), at the engine's values, for the program that the trusted reader gives
  (OneEF §3). The output is that of Algorithm 1 with EF's own enforcer of the program (OneEF §5).
  Algorithm 1 is that of trusted/Spec/Enforcement.lean. Sections: (2) the vocabulary of a file; (3) the setting; (4) the two
  theorems.
-/
import trusted.Ef.Enforcer
import trusted.Spec.Tool
import Efc.ToSource
import Efc.EfLoad

noncomputable section
namespace EnfflashVerified.EfNew
open Aeneas Aeneas.Std

/-! ## 2. The vocabulary of a file -/

/-- The program that the reader gives (OneEF §3): names are strings, constants are those of policies. -/
abbrev Prog := Draft.Program ToolNames

/-- The program's own events, which the log may not contain and the output leaves out. -/
def hidden (n : String) : Bool := n.startsWith "Cau_" || n.startsWith "Sup_"

/-- The number of arguments of an event: as the file declares it; `tp(n)` and `ts(t)` have one, other names none. -/
def evArity (P : Prog) (n : String) : ℕ :=
  match P.evdecls.find? (·.1 = n) with
  | some d => d.2.length
  | none => if n = "tp" ∨ n = "ts" then 1 else 0

/-- What the functions and aggregations mean, as `M` says. Of an aggregation's rows, only rows of `m` values count. -/
def rowsOf (M : Meaning) : Meaning :=
  ⟨M.fn, fun ω m Ms => (M.agg ω m Ms).filter (·.length = m)⟩

/-- The vocabulary of the file: the tool's (`Meaning.voc`), with the numbers of arguments of the file's events, and the
    given ones of functions and aggregations. -/
abbrev vocOf (M : Meaning) (P : Prog) (ιF : String → ℕ) (ι' : String → ℕ × ℕ) : Draft.Vocabulary :=
  (rowsOf M).voc (evArity P) ιF ι'

/-- `n` as a 64-bit integer, `0` from `2^63` on. -/
def intOf (n : ℕ) : Value := Const.value (.Int (if n < 2 ^ 63 then Int64.ofNat n else 0))

/-- The time-point events: `_tp(n)` at time-point `n`.
    DEPARTURE (V4): from `2^63` time-points on, `_tp` has the value `0`, not `n`. No output of the tool depends on it: the
    tool refuses with Overflow before it has `2^63` time-points (`KeepsRunningEF`), so a run that gets that far stops with
    an error. -/
def tpOf (M : Meaning) (P : Prog) (ιF : String → ℕ) (ι' : String → ℕ × ℕ) : ℕ → Set (Draft.REv (vocOf M P ιF ι')) :=
  fun n => {("_tp", [intOf n])}

/-- The signature of the file, for the log and the output: its events that are not its own. -/
def sigOf (P : Prog) : Sig := ⟨(P.evdecls.filter (!hidden ·.1)).map fun (p, ts) => ⟨p, ts.length, true, true⟩, ""⟩

/-- The names that the output may cause and suppress. -/
def cau (P : Prog) : Set String := {n | ∃ d ∈ (sigOf P).events, d.event = n ∧ d.causable}
def sup (P : Prog) : Set String := {n | ∃ d ∈ (sigOf P).events, d.event = n ∧ d.suppressable}

/-- **The enforcer of the file**: EF's (OneEF §5), hiding the program's own events. -/
def enforcerOf (M : Meaning) (P : Prog) (ιF : String → ℕ) (ι' : String → ℕ × ℕ) :
    Draft.Enforcer (vocOf M P ιF ι').toSignature (cau P) (sup P) :=
  Draft.Program.enforcer (V := vocOf M P ιF ι') P (tpOf M P ιF ι')
    {n | hidden n = true} (cau P) (sup P)

/-- The events of a database of the trace, as events of the log. -/
def undb {M : Meaning} {P : Prog} {ιF : String → ℕ} {ι' : String → ℕ × ℕ} (D : Draft.DB (vocOf M P ιF ι').toSignature) : Set Event :=
  {e | ∃ ev ∈ D, e.1 = str ev.e ∧ e.2.val = ev.args}

/-- A function is stable: declared with `sfun`, or one of these built-in ones. -/
def stable (P : Prog) (f : String) : Bool :=
  (P.funs.filterMap (fun (x : String × List (Draft.Col ToolNames) × Draft.Ty × Bool) =>
    if x.2.2.2 then some x.1 else none) ++ ["eq", "neq", "lt", "leq", "gt", "geq", "usub", "ufsub", "not"]).any (· = f)

/-! ## 3. The setting -/

/-- IMPORTED (compiler). The tool loads the program `P` that the reader gives into the bytes `B`: `toSource` and the
    loader's checks accept it. (If they refuse it, the tool does not run it.) -/
def LoadsTo (P : Prog) (B : Program) : Prop :=
  ∃ s c, EfRead.toSource P = some s ∧ Efc.EfLoad.Loads s c ∧
    B.1.val = c.program.map (fun b => (UScalar.ofNatCore b.toNat b.toNat_lt : U8)) ∧
    B.2.val = c.tables.map (fun b => (UScalar.ofNatCore b.toNat b.toNat_lt : U8))

/-- The tool loads the reader's program `P` into the bytes `B`; the functions do what `M` says; time passes every bound
    in the log. -/
structure EfSetting {F : Type} (P : Prog) (B : Program) (M : Meaning) (I : Funs F) (funs : F) (log : ℕ → Entry) : Prop where
  loads : LoadsTo P B
  eq : ∀ x y, M.fn (str "eq") [x, y] = .Int 1#i64 ↔ x = y
  stable : ∃ le : Value → Value → Prop, (∀ a b c, le a b → le b c → le a c) ∧ (∀ d, {d' | le d' d}.Finite) ∧
    ∀ x ∈ P.funs, stable P x.1 = true → ∀ args : List Value, args.length = x.2.1.length →
      ∃ a ∈ args, le (M.fn (str x.1) args) a
  functions : I.Give funs M
  progress : ∀ t, ∃ n, ¬ (log n).isTick ∧ t < timeAt log n

/-! ## 4. The two theorems -/

/-- **1. The output is that of Algorithm 1 with EF's enforcer of the file**, on the log without the entries that are
    `tick()` alone: with or without `--label`, however often the tool is stopped and started again. For all arities
    `ιF`, `ι'` of functions and aggregations: EF does not read them. -/
def RunsEF : Prop :=
  ∀ (P : Prog) (B : Program) (M : Meaning) (F : Type) (I : Funs F) (funs : F) (log : ℕ → Entry)
    (ιF : String → ℕ) (ι' : String → ℕ × ℕ),
  EfSetting P B M I funs log →
  -- `ρ` is the log without the entries that are `tick()` alone, with the events that `seen` gives
  ∃ ρ : Trace (vocOf M P ιF ι').toSignature, (∃ f : ℕ → ℕ, StrictMono f ∧ (∀ n, (∃ j, f j = n) ↔ ¬ (log n).isTick) ∧
    ∀ j, ∃ D, ρ.seq.get? j = some (timeAt log (f j), D) ∧
      (f j < 2 ^ 63 → timeAt log (f j) < 2 ^ 63 → undb D = seen (sigOf P) log (f j))) ∧
  -- `σ'` is the output of Algorithm 1 on `ρ`: it goes on from what each number `k` of iterations gives. None fails.
  ∃ σ' : Trace (vocOf M P ιF ι').toSignature,
    (∀ k, ∃ st l σ, runA (enforcerOf M P ιF ι') ρ k = some (some st, σ) ∧ σ.seq = .fin l ∧
      k ≤ l.length ∧ ∀ i x, l[i]? = some x → σ'.seq.get? i = some x) ∧
  ∀ label stops n t out, run I funs (sigOf P) B label stops log n = .ok (some (t, out)) →
    -- the output of the tool is a beginning of `σ'`
    (∀ i p, out[i]? = some p → ∃ D, σ'.seq.get? i = some (p.time, D) ∧ undb D = p.events) ∧
    -- and as for policies
    (∀ p ∈ out, (∀ e ∈ p.cause, ∃ d ∈ (sigOf P).events, str d.event = e.1 ∧ d.arity = e.2.val.length ∧ d.causable) ∧
      ∀ e ∈ p.suppress, ∃ d ∈ (sigOf P).events, str d.event = e.1 ∧ d.arity = e.2.val.length ∧ d.suppressable) ∧
    (out.filter (·.inserted)).Pairwise (·.time < ·.time) ∧
    ∀ m < n, ∀ e ∈ (log m).events.val, (∃ d ∈ (sigOf P).events, str d.event = e.1) → (sigOf P).has e

/-- **2. The tool does not stop without a reason.** (As `KeepsRunning` for policies.) -/
def KeepsRunningEF : Prop :=
  ∀ (P : Prog) (B : Program) (M : Meaning) (F : Type) (I : Funs F) (funs : F) (log : ℕ → Entry),
  EfSetting P B M I funs log → ∀ label stops,
  let run := run I funs (sigOf P) B label stops log
  (∃ s, run 0 = .ok (some s)) ∧
  ∀ n t out, run n = .ok (some (t, out)) → (∃ s, run (n + 1) = .ok (some s)) ∨
    -- it refuses the entry, which has an event that the file does not declare with this number of arguments,
    (run (n + 1) = .ok none ∧ ∃ e ∈ (log n).events.val, ¬ (sigOf P).has e) ∨
    -- it stops (not while it is started again) with an error that some function gives for some arguments,
    ((∃ t', restart B label (stops n) t = .ok t') ∧ ∃ e, run (n + 1) = .fail e ∧
      ((∃ f args, I.call funs f args = .fail e) ∨ ∃ op m rows, I.aggregate funs op m rows = .fail e)) ∨
    -- a time or the number of time-points is beyond 63 bits,
    2 ^ 63 ≤ timeAt log n + n + 1 ∨
    -- or a number or a size is too large for the machine
    run (n + 1) = .fail .integerOverflow ∨ run (n + 1) = .fail .maximumSizeExceeded

end EnfflashVerified.EfNew
