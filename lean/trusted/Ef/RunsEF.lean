/-
  **What the tool guarantees for `.ef` programs** (`RunsEF`): its output is that of Algorithm 1 of the paper, with the `μ`
  and `ν` of `EF.lean`. `Loads s c`: the tool accepts the program `s` and makes `c` of it. Its checks need not be read: if
  they reject a program, the tool does not run it. The reader, which makes `s` from the text of the file (`ReadEF.lean`),
  is trusted and not part of the statement, like the parsers of policies and signatures.
-/
import trusted.Ef.Runs
import trusted.Ef.EF
import trusted.Ef.Algorithm1
import Efc.EfLoad

namespace EnfflashVerified.Named
open Paper Efc.EF.Src Efc.EfLoad Aeneas Aeneas.Std enfflash_core

/-- The program's own events, which the log may not contain and the output leaves out. -/
def hidden (n : String) : Bool := n.startsWith "Cau_" || n.startsWith "Sup_"

/-- The function `f` is stable: declared with `sfun`, or one of these built-in ones. (What this means: `Meaning.Ok`.) -/
def stable (s : Source) (f : String) : Bool :=
  (s.stable ++ ["eq", "neq", "lt", "leq", "gt", "geq", "usub", "ufsub", "not"]).any (· = f)

/-- The signature of a file: its functions, and the events that the log may contain and rules may cause and suppress. -/
def sigOf (s : Source) : Efc.Sig :=
  let args := List.map fun t => ("", Efc.TTT.const t)
  (s.events.filter (!hidden ·.1)).map (fun (p, ts) => (p, .pred ⟨ts.length, args ts, (.Sup, .Cau), 0, .Trace⟩)) ++
    s.funs.map fun (f, ts, t) => (f, .func ⟨ts.length, args ts, [.const t], .External, stable s f⟩)

variable (M : Meaning) (E : Finset (String × ℕ)) (s : Source)

/-- The facts of `C` that the output may show. -/
def shown (A : Set (voc M E).ℰ) (C : Set Fact) : DBOf (voc M E).toSignature A :=
  ⟨{ev | ev.e ∈ A ∧ (ev.e.1.1, ev.args) ∈ C}, fun _ h => h.1⟩

/-- The enforcer `(𝒮, s₀, μ, ν)` of the program. (The state `none`: a `fixpoint` section did not end. `RunsEF` says that
    this never happens.) -/
noncomputable def efEnforcer : Enforcer (voc M E).toSignature (Causable M E (sigOf s)) (Suppressable M E (sigOf s)) where
  𝒮 := Option (EState M)
  s₀ := some (fun _ => ∅, ∅)
  μ st σ τ D := match st.bind (mu M s.items · σ.len τ ((fun ev => (ev.e.1.1, ev.args)) '' D)) with
    | some (st, C, S) => (some st, shown M E _ C, shown M E _ S)
    | none => (none, shown M E _ ∅, shown M E _ ∅)
  ν st σ τ := match st.bind (nu M s.items · σ.len τ) with
    | some (st, C) => (some st, C.map (shown M E _))
    | none => (none, none)

/-- **The tool runs `.ef` programs as Algorithms 1 and 2 say.** -/
def RunsEF : Prop :=
  ∀ (s : Source) (c : Efc.Core.Compiled), Loads s c →
  -- as in `Enforces`: the bytes, the functions, the events, the numbers, the log
  (∃ v t, vecOf (bytes c.tables) = .ok v ∧ load.tables v.slice = .ok (some t) ∧ Same t c) ∧
  ∀ M : Meaning, M.Ok (sigOf s) → (∀ a b : Float, a.toBits = b.toBits → a = b) →
  ∃ E : Finset (String × ℕ), (∀ n k, IsEvent (sigOf s) n k → (n, k) ∈ E) ∧
  ∃ num : Numbers, num.Of c ∧
  ∀ H : Host, Behaves M H c num →
  ∀ inp : ℕ → Entry, (∀ t, ∃ n, ¬ (inp n).isTick ∧ t < timeAt inp n) →
  -- `ρ` is the log without the entries that are `tick()` alone
  ∃ ρ : Trace (voc M E).toSignature, (∃ f : ℕ → ℕ, StrictMono f ∧ (∀ n, (∃ j, f j = n) ↔ ¬ (inp n).isTick) ∧
    ∀ j, ρ.seq.get? j = some (timeAt inp (f j), dbAt M E (sigOf s) inp (f j))) ∧
  -- `σ'` is the output of Algorithm 1 on `ρ`: it goes on from what each number `k` of iterations gives. None fails.
  ∃ σ' : Trace (voc M E).toSignature, (∀ k, ∃ st l σ, (efEnforcer M E s).run ρ k = some (some st, σ) ∧ σ.seq = .fin l ∧
    k ≤ l.length ∧ ∀ i x, l[i]? = some x → σ'.seq.get? i = some x) ∧
  -- and what holds of all runs of the tool in `Enforces` holds here, for this `σ'`
  Runs M E H (sigOf s) c inp σ'

end EnfflashVerified.Named
