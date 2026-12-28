/-
  Lemmas about traces (§2.1).
-/
import Paper.Traces

namespace Paper
open Draft (Signature Vocabulary Names Term Formula Interval Str Event DB DBOf Enforcer Val)
open EnfflashVerified.EfNew (Seq Trace runA)

end Paper

namespace EnfflashVerified.EfNew.Seq
open Draft (Signature Vocabulary Names Term Formula Interval Str Event DB DBOf Enforcer Val)
open EnfflashVerified.EfNew (Seq Trace runA)
variable {Voc : Vocabulary}
variable {α : Type}

theorem get?_isSome_iff (s : Seq α) (i : ℕ) : (s.get? i).isSome ↔ (i : ℕ∞) < s.length := by
  cases s with
  | fin l => simp [get?, length]
  | inf f => simp [get?, length]

end EnfflashVerified.EfNew.Seq

namespace Paper
open Draft (Signature Vocabulary Names Term Formula Interval Str Event DB DBOf Enforcer Val)
open EnfflashVerified.EfNew (Seq Trace runA)
variable {Voc : Vocabulary}

end Paper

namespace EnfflashVerified.EfNew.Trace
open Draft (Signature Vocabulary Names Term Formula Interval Str Event DB DBOf Enforcer Val)
open EnfflashVerified.EfNew (Seq Trace runA)
variable {Voc : Vocabulary}
variable {Sig : Signature}

theorem lastTs?_of_fin {σ : Trace Sig} {l} (hs : σ.seq = .fin l) :
    σ.lastTs? = l.getLast?.map Prod.fst := by
  unfold lastTs?; rw [hs]

/-- **There is at most one trace that is `σ` followed by `(τ, D)`**, so `snoc?` has no choice. -/
theorem snoc?_unique {σ σ₁ σ₂ : Trace Sig} {τ : ℕ} {D : DB Sig}
    (h₁ : ∃ l, σ.seq = .fin l ∧ σ₁.seq = .fin (l ++ [(τ, D)]))
    (h₂ : ∃ l, σ.seq = .fin l ∧ σ₂.seq = .fin (l ++ [(τ, D)])) : σ₁ = σ₂ := by
  obtain ⟨l₁, h, h₁⟩ := h₁
  obtain ⟨l₂, h', h₂⟩ := h₂
  obtain rfl : l₁ = l₂ := by rw [h] at h'; injection h'
  rcases σ₁ with ⟨s₁, _, _, _⟩
  rcases σ₂ with ⟨s₂, _, _, _⟩
  obtain rfl : s₁ = _ := h₁
  obtain rfl : s₂ = _ := h₂
  rfl

theorem snoc_seq' {σ : Trace Sig} {τ : ℕ} {D : DB Sig} (h : σ.CanSnoc τ D) :
    ∃ l, σ.seq = .fin l ∧ (σ.snoc τ D h).seq = .fin (l ++ [(τ, D)]) :=
  ⟨_, Classical.choose_spec h.1, rfl⟩

/-- **When there is one**: exactly if `σ` is finite, `D` is finite and `τ` is not before the end of `σ`. -/
theorem snoc?_isSome {σ : Trace Sig} {τ : ℕ} {D : DB Sig} : (σ.snoc? τ D).isSome ↔ σ.CanSnoc τ D := by
  have key : (∃ σ' : Trace Sig, ∃ l, σ.seq = .fin l ∧ σ'.seq = .fin (l ++ [(τ, D)])) ↔ σ.CanSnoc τ D := by
    constructor
    · rintro ⟨σ', l, h, h'⟩
      have hlast : σ'.seq.get? l.length = some (τ, D) := by rw [h']; simp [Seq.get?]
      refine ⟨⟨l, h⟩, σ'.finite _ _ hlast, fun τ' hτ' => ?_⟩
      rw [lastTs?_of_fin h] at hτ'
      simp only [Option.mem_def, Option.map_eq_some_iff, List.getLast?_eq_getElem?] at hτ'
      obtain ⟨p, hp, rfl⟩ := hτ'
      have hlt := (List.getElem?_eq_some_iff.1 hp).1
      refine σ'.mono (l.length - 1) p (τ, D) ?_ ?_
      · rw [h']; simp only [Seq.get?]; rw [List.getElem?_append_left hlt]; exact hp
      · rw [show l.length - 1 + 1 = l.length by omega]; exact hlast
    · exact fun h => ⟨_, snoc_seq' h⟩
  unfold snoc?
  split
  · rename_i h; exact ⟨fun _ => key.1 h, fun _ => rfl⟩
  · rename_i h; exact ⟨fun h' => (by cases h'), fun h' => absurd (key.2 h') h⟩

/-- `snoc?` with the condition and the result written out. -/
theorem snoc?_eq (σ : Trace Sig) (τ : ℕ) (D : DB Sig) :
    σ.snoc? τ D = open Classical in if h : σ.CanSnoc τ D then some (σ.snoc τ D h) else none := by
  split
  · rename_i h
    obtain ⟨σ', hσ⟩ := Option.isSome_iff_exists.1 (snoc?_isSome.2 h)
    rw [hσ]; congr 1
    unfold snoc? at hσ
    split at hσ
    · rename_i hex
      cases hσ
      exact snoc?_unique hex.choose_spec (snoc_seq' h)
    · cases hσ
  · rename_i h
    cases hs : σ.snoc? τ D with
    | none => rfl
    | some σ' => exact absurd (snoc?_isSome.1 (by rw [hs]; rfl)) h

end EnfflashVerified.EfNew.Trace

namespace Paper
open Draft (Signature Vocabulary Names Term Formula Interval Str Event DB DBOf Enforcer Val)
open EnfflashVerified.EfNew (Seq Trace runA)
variable {Voc : Vocabulary}

end Paper
