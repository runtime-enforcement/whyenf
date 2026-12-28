/-
  Without lets that read the future (`Fs = []`), the logic's structure has the engine's events
  (`nil_agree`), so every formula reads alike (`nil_sat`) and the transfers of `Proof/Future`
  hold (`sigE_nil`, `occMain_nil`, `occLet_nil`, `effAll_nil`, `rel_nil`).
-/
import Proof.Future.Cover

namespace EnfflashVerified.Future
open Draft (Vocabulary Program Item Clause Interpretation Tables REv Eval Interp rows window Col Sign SecKind DKind Term Atom Filter Val EGuard EGuards GArg Label Formula Str
  WorkingSet evalList? Enforcer DB DBOf InDB shown Event repeatUntilUnchanged)
open EnfflashVerified.EfNew (Trace Seq runA proLoop proRange iter)
open Efc Aeneas Aeneas.Std enfflash_core enfflash_core.eval EnfflashCore LoadProof Logic Trace
open EnfflashCore.Ext

variable {V : Type} [Vals V]

variable {Voc : Vocabulary} {σ B : Draft.Str Voc} {Γ : Set (Obl Voc)}

/-- Without lets that read the future, nothing changes. -/
theorem withFut_nil : withFut σ B [] = σ := by
  cases σ with
  | mk τ D => simp only [withFut, futRows, List.not_mem_nil, false_and, exists_false, Set.setOf_false,
      Set.union_empty, IsEmpty.forall_iff, implies_true, and_true, Set.setOf_mem_eq]

theorem nil_agree {i : ℕ} {ev : Draft.REv Voc} :
    ev ∈ (withObl (withFut σ B []) Γ).D i ↔ ev ∈ (withObl σ Γ).D i :=
  withObl_fut_off (by
    rintro (⟨f, hf, -⟩ | ⟨o, -, -, f, hf, -⟩) <;> simp at hf)

theorem nil_sat (φ : UFormula Voc) (v : (Voc.𝕍 → Voc.𝔻)) (i : ℕ) :
    φ.sat (withObl (withFut σ B []) Γ) v i ↔ φ.sat (withObl σ Γ) v i :=
  sat_agree φ (withObl (withFut σ B []) Γ) (withObl σ Γ) Set.univ rfl (fun _ _ _ => nil_agree)
    (fun _ _ => trivial) v i

theorem rel_nil (hfun : ∀ o ∈ Γ, ∀ o' ∈ Γ, o.2.1 = o'.2.1 → o = o') :
    RelP (futPol Γ []) (withObl (withFut σ (withObl σ Γ) []) Γ) (withObl σ Γ) :=
  rel_fut (by simp) (by simp) hfun

theorem signed_nil {α : Sign} {p : Voc.ℰ} {ts : List (Term Voc.toNames)} {w : (Voc.𝕍 → Voc.𝔻)} {n : ℕ}
    (h : Signed α p ts (withObl σ Γ) w n) : Signed α p ts (withObl (withFut σ B []) Γ) w n := by
  cases α
  · exact (nil_sat (.pred p ts) w n).2 h
  · exact fun h' => h ((nil_sat (.pred p ts) w n).1 h')

theorem holds_nil {dl : ℕ → ℕ} {lf : LEff Voc} {w : (Voc.𝕍 → Voc.𝔻)} {i : ℕ}
    (h : lf.Holds (withObl σ Γ) dl w i) : lf.Holds (withObl (withFut σ B []) Γ) dl w i := by
  cases lf with
  | now α e ts => exact signed_nil h
  | ev α b e ts ξ =>
    rcases h with h | ⟨h1, h2, h3⟩
    · exact .inl ((nil_sat ξ w i).2 h)
    · exact .inr ⟨h1, h2, signed_nil h3⟩
  | nexts α n e ts ξ =>
    obtain ⟨h1, h2⟩ := h
    refine ⟨h1, ?_⟩
    rcases h2 with h2 | h2
    · exact .inl ((nil_sat ξ w i).2 h2)
    · exact .inr (signed_nil h2)

variable {R : Type} (S : Sem V) {l : Efc.Core.Loaded} {N : Names Efc.TVar V} {σA : Draft.Str S.voc}
  {Γ : Set (Obl S.voc)}

theorem sigE_nil (tnf : Enf.TNFormula) : SigE S N σA Γ [] tnf := fun _ _ _ _ _ _ _ _ _ _ h => signed_nil h

theorem occMain_nil (tnf : Enf.TNFormula) : OccMain S N σA Γ [] tnf :=
  fun _ _ τ _ w i h => (nil_sat τ w i).1 h

theorem occLet_nil (tnf : Enf.TNFormula) : OccLet S N σA Γ [] tnf :=
  fun _ _ _ _ _ τ _ w i h => (nil_sat τ w i).1 h

theorem effAll_nil (tnf : Enf.TNFormula) {ctx : Enf.Ctx} : EffAll S N σA Γ [] tnf ctx :=
  fun _ _ _ _ _ _ lf _ v j h => (nil_sat lf.xi v j).2 h

end EnfflashVerified.Future
