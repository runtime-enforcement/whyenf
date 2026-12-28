/-
  The engine updates a table when it evaluates it, and reads the updated table.
  The semantics of EF (`Draft.Eval`) computes the value from the table of the previous
  time-point, and updates it at the end (`Draft.Saturate`).  Both give the same rows.
-/
import EnfflashCore.XSem

namespace EnfflashCore
open Draft (Vocabulary Program Item Clause Interpretation Tables REv Eval Interp rows window)

variable {Voc : Vocabulary}

/-- The table after removing `rm`, then observing `ad` at `τ` (as in `updTable`). -/
def updated {α : Type} (s : Set (ℕ × α)) (τ : ℕ) (rm ad : Set α) : Set (ℕ × α) :=
  (s \ {x | x.2 ∈ rm}) ∪ {x | x.1 = τ ∧ x.2 ∈ ad}

theorem window_updated (s : Set (ℕ × List Voc.𝔻)) (τ : ℕ) (w : Option (ℕ × Option ℕ)) (rm ad : Set (List Voc.𝔻)) :
    window (updated s τ rm ad) τ w = (window s τ w \ rm) ∪ {x | (∀ nb ∈ w, nb.1 = 0) ∧ x ∈ ad} := by
  ext r
  constructor
  · rintro ⟨t, h₁, ⟨h, hr⟩ | ⟨h, hr⟩, h₂⟩
    · exact Or.inl ⟨⟨t, h₁, h, h₂⟩, hr⟩
    · have h : t = τ := h
      subst h
      exact Or.inr ⟨fun nb hn => by have := (h₂ nb hn).1; omega, hr⟩
  · rintro (⟨⟨t, h₁, h, h₂⟩, hr⟩ | ⟨h₀, hr⟩)
    · exact ⟨t, h₁, Or.inl ⟨h, hr⟩, h₂⟩
    · exact ⟨τ, le_rfl, Or.inr ⟨rfl, hr⟩, fun nb hn => ⟨by rw [h₀ nb hn]; exact Nat.zero_le _, fun b _ => by omega⟩⟩

/-! ### The steps of `Draft.Saturate` that update the tables -/

/-- One step of the update of the tables. -/
def updTable (P : Program Voc.toNames) (τ : ℕ) (D C S : Set (REv Voc)) (T : Tables Voc) (d : Item Voc.toNames) : Tables Voc :=
  match d with
  | .table _ false p cols _ a r =>
    let R := Interp P ⟨T, τ, D, C, S⟩
    let xs := cols.map Draft.Col.var
    Function.update T p ((T p \ {e | ∃ c ∈ r, e.2 ∈ rows R c xs}) ∪ {e | e.1 = τ ∧ e.2 ∈ rows R a xs})
  | _ => T

/-- One step of the computation of `T^○`, with the updated tables `T`. -/
def updNext (P : Program Voc.toNames) (τ : ℕ) (D C S : Set (REv Voc)) (T TN : Tables Voc) (d : Item Voc.toNames) : Tables Voc :=
  match d with
  | .table _ true p cols _ c _ =>
    Function.update TN p {e : ℕ × List Voc.𝔻 | e.1 = τ ∧ e.2 ∈ rows (Interp P ⟨T, τ, D, C, S⟩) c (cols.map Draft.Col.var)}
  | _ => TN

/-- One step of `T(pᵢ) ← T^○(pᵢ)`. -/
def putLagged (TN T : Tables Voc) (d : Item Voc.toNames) : Tables Voc :=
  match d with
  | .table _ true p _ _ _ _ => Function.update T p (TN p)
  | _ => T

/-- The value of a table is the window of the updated table. -/
theorem eval_table (P : Program Voc.toNames) (D C S : Set (REv Voc)) (T : Tables Voc) (τ : ℕ)
    {i : _} {p : Voc.ℰ} {cols : _} {w : Option (ℕ × Option ℕ)} {a : Clause Voc.toNames} {r : Option (Clause Voc.toNames)} :
    Eval (.table i false p cols w a r) (Interp P ⟨T, τ, D, C, S⟩) T τ =
      window (updTable P τ D C S T (.table i false p cols w a r) p) τ w := by
  simp only [updTable, Function.update_self]
  exact (window_updated (T p) τ w {x | ∃ c ∈ r, x ∈ rows (Interp P ⟨T, τ, D, C, S⟩) c (cols.map Draft.Col.var)} _).symm

end EnfflashCore
