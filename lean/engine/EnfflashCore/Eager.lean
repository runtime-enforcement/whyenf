/-
  The engine updates a table when it evaluates it, and reads the updated table.
  The semantics of EF computes the value from the table of the previous
  time-point, and updates it at the end.  Both give the same rows.
-/
import EnfflashCore.XSem

namespace EnfflashCore
open Paper

variable {Voc : Vocabulary}

/-- The table after removing `rm`, then observing `ad` at `τ` (as in `updTable`). -/
def updated {α : Type} (s : Set (ℕ × α)) (τ : ℕ) (rm ad : Set α) : Set (ℕ × α) :=
  (s \ {x | x.2 ∈ rm}) ∪ {x | x.1 = τ ∧ x.2 ∈ ad}

theorem window_updated (s : Set (ℕ × List Voc.𝔻)) (τ n : ℕ) (b : ℕ∞) (rm ad : Set (List Voc.𝔻)) :
    window (updated s τ rm ad) τ n b =
      (window s τ n b \ rm) ∪ (if n = 0 then ad else ∅) := by
  ext r
  simp only [window, updated, Set.mem_setOf_eq, Set.mem_union, Set.mem_sdiff]
  constructor
  · rintro ⟨t, ⟨h, hr⟩ | ⟨rfl, hr⟩, h₁, h₂, h₃⟩
    · exact Or.inl ⟨⟨t, h, h₁, h₂, h₃⟩, hr⟩
    · right; rw [if_pos (by omega)]; exact hr
  · rintro (⟨⟨t, h, h₁, h₂, h₃⟩, hr⟩ | h)
    · exact ⟨t, Or.inl ⟨h, hr⟩, h₁, h₂, h₃⟩
    · split_ifs at h with hn
      · exact ⟨τ, Or.inr ⟨rfl, h⟩, le_refl _, by omega, by simp⟩
      · exact h.elim

/-- The value of a table is the window of the updated table. -/
theorem eval_table (P : Program Voc) (D C S : Set (REv Voc)) (T : Tables Voc) (τ : ℕ)
    {i : _} {p : Voc.ℰ} {cols : _} {w : _} {a : Clause Voc} {r : Option (Clause Voc)} :
    Eval (.table i false p cols w a r) (XInterp P ⟨T, τ, D, C, S⟩) T τ =
      window (XupdTable P τ D C S T (.table i false p cols w a r) p) τ
        (w.getD (0, ⊤)).1 (w.getD (0, ⊤)).2 := by
  have key : ∀ (rm : Set (List Voc.𝔻)) (ad : Set (List Voc.𝔻)) (s : Set (ℕ × List Voc.𝔻)),
      s = updated (T p) τ rm ad →
      (window (T p) τ (w.getD (0, ⊤)).1 (w.getD (0, ⊤)).2 \ rm) ∪
        (if (w.getD (0, ⊤)).1 = 0 then ad else ∅) =
      window s τ (w.getD (0, ⊤)).1 (w.getD (0, ⊤)).2 := by
    rintro rm ad _ rfl; exact (window_updated _ _ _ _ _ _).symm
  cases r with
  | none =>
    refine key ∅ _ _ ?_
    simp only [XupdTable, Function.update_self, updated]
    congr 2
    ext x; simp
  | some r =>
    refine key _ _ _ ?_
    simp only [XupdTable, Function.update_self, updated]
    congr 2
    ext x; simp

end EnfflashCore
