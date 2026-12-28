/-
  The time-point at a time: `dlI t` is the time-point that `ν` inserted at the time `t`, if any
  (`dl_eq`). Every time-point that `ν` inserted is at its time (`last_atTime`).
-/
import Proof.RuleSat

namespace EnfflashVerified.Trace
open Draft (Vocabulary Program Item Clause Interpretation Tables REv Eval Interp rows window Col Sign SecKind DKind Term Atom Filter Val EGuard EGuards GArg Label Formula Str
  WorkingSet evalList? Enforcer DB DBOf InDB shown Event repeatUntilUnchanged)
open EnfflashVerified.EfNew (Trace Seq runA proLoop proRange iter)
open EnfflashCore EnfflashCore.Ext

variable {Voc : Vocabulary} (X : XProgram Voc) (Cau Sup : Set Voc.ℰ) {ρ : Trace Voc.toSignature}
  (hρ : ρ.length = ⊤)
  (hall : ∀ k, ∃ st σ, runA (enforcer X Cau Sup) ρ k = some (some st, σ))

theorem W_log_succ (k : ℕ) : ∃ l, (W X Cau Sup hρ hall (k + 1)).1.2.2 = (W X Cau Sup hρ hall k).1.2.2 ++ l :=
  ⟨_, rfl⟩

theorem W_log_mono {k m : ℕ} (h : k ≤ m) :
    ∀ e ∈ (W X Cau Sup hρ hall k).1.2.2, e ∈ (W X Cau Sup hρ hall m).1.2.2 := by
  induction h with
  | refl => exact fun _ h => h
  | step _ ih =>
    intro e he
    obtain ⟨l, hl⟩ := W_log_succ X Cau Sup hρ hall _
    rw [hl]; exact List.mem_append_left _ (ih e he)

/-- **An entry of the log is at its time**, given an input after it. -/
theorem entry_atTime {K t n : ℕ} (hk : t < ρ.τ K) (hn : (t, n) ∈ (W X Cau Sup hρ hall (K + 1)).1.2.2) :
    AtTime X Cau Sup hρ hall n t := by
  obtain ⟨_, _, hL, _, _, _⟩ := (W X Cau Sup hρ hall (K + 1)).2
  obtain ⟨_, _, hbefore, hafter⟩ := hL _ hn
  have hm := tp_start X Cau Sup hρ hall K
  have hmL := W_len_succ X Cau Sup hρ hall K
  have hget : ∀ i (hi : i < (W X Cau Sup hρ hall (K + 1)).1.2.1.length),
      (W X Cau Sup hρ hall (K + 1)).1.2.1[i]? = some (tpAt X Cau Sup hρ hall i) := by
    intro i hi; rw [List.getElem?_eq_getElem hi, W_get X Cau Sup hρ hall hi]
  have hnL : n < (W X Cau Sup hρ hall (K + 1)).1.2.1.length := by
    by_contra hc
    have := hbefore _ _ (hget _ hmL) (by omega)
    unfold τI at hm; omega
  refine ⟨fun i hi => hbefore i _ (hget i (by omega)) hi, fun i hi => ?_⟩
  by_cases hiL : i < (W X Cau Sup hρ hall (K + 1)).1.2.1.length
  · rcases hafter i _ (hget i hiL) hi with h | ⟨rfl, h1, h2⟩
    · exact .inl h
    · exact .inr ⟨rfl, h1, h2⟩
  · left
    have := τI_mono X Cau Sup hρ hall (show (W X Cau Sup hρ hall K).1.2.1.length ≤ i by omega)
    omega

/-- **A time-point that `ν` inserted is at its time.** -/
theorem last_atTime {j : ℕ} (hl : (tpAt X Cau Sup hρ hall j).1.last = true) :
    AtTime X Cau Sup hρ hall j (τI X Cau Sup hρ hall j) := by
  obtain ⟨k0, hk0⟩ := inf_progress hρ (τI X Cau Sup hρ hall j)
  have hk : τI X Cau Sup hρ hall j < ρ.τ (max k0 j) := hk0.trans_le (ρτ_mono hρ (le_max_left _ _))
  obtain ⟨_, _, _, _, _, hLL⟩ := (W X Cau Sup hρ hall (j + 1)).2
  have hjL : j < (W X Cau Sup hρ hall (j + 1)).1.2.1.length :=
    lt_of_lt_of_le (by omega) (W_len X Cau Sup hρ hall _)
  have he := hLL j _ (by rw [List.getElem?_eq_getElem hjL, W_get X Cau Sup hρ hall hjL]) hl
  exact entry_atTime X Cau Sup hρ hall hk (W_log_mono X Cau Sup hρ hall (by omega) _ he)

open Classical in
/-- The time-point that `ν` inserted at the time `t` (junk `0` if none). -/
noncomputable def dlI (t : ℕ) : ℕ :=
  if h : ∃ n, AtTime X Cau Sup hρ hall n t ∧ (tpAt X Cau Sup hρ hall n).1.last = true ∧
      τI X Cau Sup hρ hall n = t then Classical.choose h else 0

theorem dl_eq {n t : ℕ} (h : AtTime X Cau Sup hρ hall n t) (hl : (tpAt X Cau Sup hρ hall n).1.last = true)
    (hτ : τI X Cau Sup hρ hall n = t) : dlI X Cau Sup hρ hall t = n := by
  have hex : ∃ n, AtTime X Cau Sup hρ hall n t ∧ (tpAt X Cau Sup hρ hall n).1.last = true ∧
      τI X Cau Sup hρ hall n = t := ⟨n, h, hl, hτ⟩
  unfold dlI
  rw [dif_pos hex]
  obtain ⟨hm, _, hmτ⟩ := Classical.choose_spec hex
  generalize Classical.choose hex = m at hm hmτ ⊢
  rcases lt_trichotomy m n with hmn | rfl | hmn
  · rcases hm.2 n hmn.le with h' | ⟨h', _, _⟩ <;> omega
  · rfl
  · rcases h.2 m hmn.le with h' | ⟨h', _, _⟩ <;> omega

end EnfflashVerified.Trace
