/-
  **When no step is left** (`Quiet`), the tool is between two entries (`Inv.idle`), and the outputs of the entries begun are
  complete (`Inv.stamps`).
-/
import Proof.Named.Tool.Cut

namespace EnfflashVerified.Gen
open Draft (Vocabulary Signature DB DBOf REv InDB shown Enforcer Str)
open EnfflashVerified.EfNew (Trace Seq runA proLoop proRange iter)
open Named Draft.Enforcer Aeneas Aeneas.Std enfflash_core EnfflashCore Efc
open Classical

variable {V : Type} [Vals V]

section
variable {M : Meaning V} {E : Finset (String × ℕ)} {H : Host V} {sg : Efc.Sig} {c : Efc.Core.Compiled} {log : Bool} {l : Efc.Core.Loaded}
  {G : Setup (Row V) V} {X : Ext.XProgram G.S.voc} {Cau Sup : Set U32} {W : Ext.XState G.S.voc → Prop}
  {ds : List (List U8 × Usize)} {tp ts otp : Option U32} {P : Ext.Place → Prop}
  {inp : ℕ → (Entry V)} {hinp : ∀ t, ∃ n, ¬ (inp n).isTick ∧ t < timeAt inp n}
  {d : Tool V} {xs : Ext.XState G.S.voc} {σ : Trace (voc M E).toSignature} {t₀ τ : ℕ}

theorem Inv.idle (h : Inv M E sg c l X Cau Sup W ds tp ts otp inp hinp d xs σ t₀ τ) (hq : Quiet d.enf) : IdleNow d.enf := by
  intro t ht
  obtain ⟨h1, h2⟩ := hq t ht
  rcases h.phase with ⟨-, h0, -⟩ | ⟨n, t', -, h3, -, -, h4, -⟩
  · rw [h0] at ht; cases ht
  · rw [ht] at h3; cases h3
    exact ⟨UScalar.eq_of_val_eq (by scalar_tac), h2⟩

/-- When the entries begun are done, their outputs are complete. -/
theorem Inv.stamps (h : Inv M E sg c l X Cau Sup W ds tp ts otp inp hinp d xs σ t₀ τ) (hq : Quiet d.enf) :
    d.outs.map stamp = (List.range d.begun).flatMap (due inp) := by
  have hidle := h.idle hq
  rcases h.phase with ⟨h0, -, -, h1', -⟩ | ⟨n, t, h1', h2', h3', -, -, -, -, h4'⟩
  · rw [h0, h1']; rfl
  · rw [h4', h1', List.range_succ, List.flatMap_append, List.flatMap_singleton, due_eq n, (hidle t h2').1, h3', (hidle t h2').2]
    simp

end

end EnfflashVerified.Gen
