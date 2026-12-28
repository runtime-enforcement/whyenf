/-
  **Where the tool is in Algorithm 1** (`At`): between two entries, or between two of the proactive steps of one. For
  any enforcer that Algorithm 1 can run on the infinite trace `ρ`.
-/
import Proof.AlgRun

namespace EnfflashVerified
open Draft (Signature Enforcer DB Vocabulary Program Item Clause Interpretation Tables REv Eval Interp rows window Col Sign SecKind DKind Term Atom Filter Val EGuard EGuards GArg Label Formula Str
  WorkingSet evalList? Enforcer DB DBOf InDB shown Event repeatUntilUnchanged)
open EnfflashVerified.EfNew (Trace Seq runA proLoop proRange iter)
open Draft.Enforcer

section
variable {Sig : Signature} {Cau Sup : Set Sig.ℰ} (E : Enforcer Sig Cau Sup) (ρ : Trace Sig)

/-- `st` is the state of Algorithm 1 after the reactions of the first `c` time-points of `ρ` and the proactive steps up
    to the time `t`. -/
def At (c t : ℕ) (st : E.𝒮 × Trace Sig) : Prop :=
  (c = 0 ∧ st = (E.s₀, Trace.empty)) ∨ ∃ j, c = j + 1 ∧ ρ.τ j ≤ t ∧
    (mid E ρ j).bind (proLoop E (List.range' (ρ.τ j) (t - ρ.τ j))) = some st

variable {E ρ}

theorem proLoop_one {t : ℕ} {ts : List ℕ} {st st' : E.𝒮 × Trace Sig} (h : proLoop E [t] st = some st') :
    proLoop E (t :: ts) st = proLoop E ts st' := by
  have := proLoop_append (E := E) [t] ts st
  rw [h] at this; exact this

/-- At the time of the next time-point, all steps before its reaction are done. -/
theorem At.run (hρ : ρ.length = ⊤) {c : ℕ} {st} (h : At E ρ c (ρ.τ c) st) : runA E ρ c = some st := by
  rcases h with ⟨rfl, rfl⟩ | ⟨j, rfl, -, h⟩
  · rfl
  · rw [run_succ_eq, proRange_inf hρ]; exact h

/-- What is left of the proactive steps leads to the state before the next reaction. -/
theorem At.rest (hρ : ρ.length = ⊤) {c t : ℕ} {st} (h : At E ρ (c + 1) t st) (ht : t ≤ ρ.τ (c + 1)) :
    runA E ρ (c + 1) = proLoop E (List.range' t (ρ.τ (c + 1) - t)) st := by
  rcases h with ⟨h, -⟩ | ⟨j, hj, h1, h⟩
  · cases h
  · cases hj
    rw [run_succ_eq, proRange_inf hρ, range'_split h1 ht, bind_proLoop_append, h]; rfl

/-- A proactive step. -/
theorem At.pro {c t : ℕ} {st st'} (h : At E ρ (c + 1) t st) (h' : proLoop E [t] st = some st') :
    At E ρ (c + 1) (t + 1) st' := by
  rcases h with ⟨h, -⟩ | ⟨j, hj, h1, h⟩
  · cases h
  · refine .inr ⟨j, hj, by omega, ?_⟩
    rw [range'_split h1 (Nat.le_succ t), bind_proLoop_append, h, show t.succ - t = 1 by omega]
    exact h'

/-- A reaction. -/
theorem At.mu (hρ : ρ.length = ⊤) {c : ℕ} {st st'} (h : At E ρ c (ρ.τ c) st)
    (h' : mu1 E (ρ.τ c) (ρ.D c) st = some st') : At E ρ (c + 1) (ρ.τ c) st' := by
  refine .inr ⟨c, rfl, le_rfl, ?_⟩
  unfold mid
  rw [h.run hρ, Nat.sub_self, List.range'_zero]
  show (mu1 E (ρ.τ c) (ρ.D c) st).bind _ = _
  rw [h']; rfl

theorem At.next (hρ : ρ.length = ⊤) {c : ℕ} {st} (h : At E ρ c (ρ.τ c) st) :
    runA E ρ (c + 1) = (mu1 E (ρ.τ c) (ρ.D c) st).bind (proLoop E (proRange ρ c)) := by
  rw [run_succ_eq]; unfold mid; rw [h.run hρ]; rfl

/-- The trace of the state is a beginning of that of a later state. -/
theorem At.out (hρ : ρ.length = ⊤) {c t : ℕ} {st} (h : At E ρ c t st) (ht : t ≤ ρ.τ c) (hf : ∃ l, st.2.seq = .fin l)
    (hrun : ∀ k, ∃ st, runA E ρ k = some st) : ∃ k st', runA E ρ k = some st' ∧ Prefix st.2 st'.2 := by
  cases c with
  | zero =>
    rcases h with ⟨-, rfl⟩ | ⟨j, h, -⟩
    · exact ⟨0, _, rfl, Prefix.refl _⟩
    · cases h
  | succ c =>
    obtain ⟨st', h'⟩ := hrun (c + 1)
    refine ⟨c + 1, st', h', ?_⟩
    rw [h.rest hρ ht] at h'
    exact (proLoop_spec _ _ _ _ h' hf).1

end

end EnfflashVerified
