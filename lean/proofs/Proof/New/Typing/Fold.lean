/-
  **What a LET needs, for the names that it may use** (C11): `Sh A f` gives `NamesIn A f`; `LetOkD` under other capabilities that agree on these names.
-/
import Proof.New.Typing.TypeLet
import Proof.New.Typing.Caps
import Proof.New.Typing.Joined
import Proof.New.Typing.JoinedD
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option autoImplicit false
open Efc Efc.Enf AuxAll AuxRules AtomsOf
namespace GuardKeep

mutual
theorem sh_names {A : String → Prop} : ∀ (f : TF), Shape.Sh A f → NamesIn A f
  | .mk f i, h => by rw [Shape.sh_mk] at h; exact gf_mk.2 (gparts.2 (shF_names f h))
theorem shF_names {A : String → Prop} : ∀ (f : Form TVar Unit), Shape.ShF A f → Pt (fun e _ => A e) f
  | .TT, _ | .FF, _ | .eqConst .., _ => trivial
  | .pred .., h => h.1
  | .neg f, h | .label _ f, h | .once _ f, h | .prev _ f, h | .historically _ f, h | .next _ f, h => sh_names f h
  | .exists _ f, h | .eventually _ f, h => sh_names f h.2
  | .always _ f, h => sh_names f h
  | .until _ _ f g, h => ⟨sh_names f h.2.1, sh_names g h.2.2.1⟩
  | .and _ fs, h | .or _ fs, h => shL_names fs h.2
  | .imp _ f g, h => ⟨sh_names f h.2.1, sh_names g h.2.2⟩
  | .since _ _ f g, h => ⟨sh_names f h.1, sh_names g h.2⟩
theorem shL_names {A : String → Prop} : ∀ (fs : List TF), Shape.ShL A fs → AllA (fun e _ => A e) fs
  | [], _ => fun _ h => nomatch h
  | f :: fs, h => gl_cons.2 ⟨sh_names f h.1, shL_names fs h.2⟩
end

theorem strip_all {A : String → Prop} : ∀ (f : TF), NamesIn A f → ∀ g ∈ (allExists f).2, NamesIn A g
  | .mk form i, h, g, hg => by
    cases form with
    | «exists» x f =>
      have h : NamesIn A f := gparts.1 (gf_mk.1 h)
      simp only [allExists] at hg
      rcases List.mem_cons.1 hg with rfl | hg
      · exact h
      · exact strip_all f h g hg
    | _ => simp [allExists] at hg
theorem strip_in {A : String → Prop} {f : TF} (h : NamesIn A f) : NamesIn A (stripExists f) := by
  unfold stripExists
  cases e : (allExists f).2.getLast? with
  | none => exact h
  | some g => exact strip_all f h g (List.mem_of_getLast? e)

theorem Guards.on {A : String → Prop} {K K' : Caps} (hK : Caps.Le A K K') {p : Bool} {f : TF} (hn : NamesIn A f) (h : Guards K p f) : Guards K' p f :=
  ⟨fun x hx => v_on hK.g f p hn (h.1 x hx), h.2⟩

theorem LetOkD.on {A : String → Prop} {K K' : Caps} (hK : Caps.Le A K K') {cG cC cS : Prop} {args : List TVar} {body : TF} {ΔC ΔS : List DC}
    (sh : ShB A body) (h : LetOkD K cG cC cS args body ΔC ΔS) : LetOkD K' cG cC cS args body ΔC ΔS := by
  unfold ShB at sh
  unfold LetOkD at h ⊢
  split at sh
  · rename_i hf; rw [hf] at h ⊢; exact ⟨h.1.on hK (sh_names _ sh), h.2⟩
  · rename_i hf; rw [hf] at h ⊢; exact ⟨h.1.on hK (sh_names _ sh), h.2⟩
  · rename_i hf; rw [hf] at h ⊢
    exact ⟨h.1.on hK (sh_names _ sh), fun c => let ⟨z, u, D, W, ty⟩ := h.2.1 c; ⟨z, u, D, W, ty.on hK (sh_names _ sh)⟩, h.2.2⟩
  · rename_i hf; rw [hf] at h ⊢; exact ⟨h.1.on hK (sh_names _ sh), h.2⟩
  · rename_i hf; rw [hf] at h ⊢
    obtain ⟨hv, n1, n2, h⟩ := h
    exact ⟨fun x hx => ⟨v_on hK.g _ _ (sh_names _ sh.1) (hv x hx).1, v_on hK.g _ _ (sh_names _ sh.2) (hv x hx).2⟩, n1, n2,
      fun c => let ⟨z, u, D, W, ty⟩ := h.1 c; ⟨z, u, D, W, ty.on hK (sh_names _ sh.2)⟩,
      fun c => let ⟨Δ1, Δ2, e, ⟨D, W, ty⟩, h2, h3⟩ := h.2 c
        ⟨Δ1, Δ2, e, ⟨D, W, ty.on hK (sh_names _ sh.1)⟩, fun z => let ⟨D, W, ty⟩ := h2 z; ⟨D, W, ty.on hK (sh_names _ sh.2)⟩, h3⟩⟩
  · rename_i n1 n2 n3 n4 n5
    have hn := sh_names _ sh
    have key : ((∀ x ∈ fv (stripExists body), x ∉ args → V K.G x true (stripExists body)) ∧ N true (stripExists body) ∧
        (cG ∨ cC ∨ cS → ∀ a ∈ args, V K.G a true (stripExists body)) ∧ (cC → ∃ u D W, TyD K true u body D W ΔC) ∧ (cS → ∃ D W, TyD K false .any body D W ΔS)) →
        ((∀ x ∈ fv (stripExists body), x ∉ args → V K'.G x true (stripExists body)) ∧ N true (stripExists body) ∧
        (cG ∨ cC ∨ cS → ∀ a ∈ args, V K'.G a true (stripExists body)) ∧ (cC → ∃ u D W, TyD K' true u body D W ΔC) ∧ (cS → ∃ D W, TyD K' false .any body D W ΔS)) :=
      fun ⟨h1, h2, h3, h4, h5⟩ => ⟨fun x hx ha => v_on hK.g _ _ (strip_in hn) (h1 x hx ha), h2, fun c a ha => v_on hK.g _ _ (strip_in hn) (h3 c a ha),
        fun c => let ⟨u, D, W, ty⟩ := h4 c; ⟨u, D, W, ty.on hK hn⟩, fun c => let ⟨D, W, ty⟩ := h5 c; ⟨D, W, ty.on hK hn⟩⟩
    cases hf : (stripExists body).form <;> rw [hf] at h <;>
      first | exact (n5 _ _ _ _ hf).elim | exact (n3 _ _ hf).elim | exact (n4 _ _ hf).elim | exact (n1 _ _ _ _ _ hf).elim | exact (n2 _ _ _ _ _ hf).elim | exact key h
end GuardKeep
