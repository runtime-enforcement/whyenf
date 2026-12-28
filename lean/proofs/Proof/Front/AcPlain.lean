/-
  **`acSimplify` on the plain parts keeps the meaning** (`acPlain_sem`): the verified mode's
  `acSimplify` (`Efc.acPlain`) simplifies each maximal plain part (no let, aggregation or instance
  in it) with the proved `acSimplify` (`acs_sound`), and keeps the lets and aggregations where they
  are. A let's body has only parameters free (`F.vsimpOk`), so a body with fewer free variables
  has the same events.
-/
import Proof.Front.CFold
import Proof.Compiler.AcSimp3

namespace EnfflashVerified.Front
open Draft (Vocabulary Term Formula Str Interval)
open Efc

variable {V : Type} {S : EnfflashCore.Sem V}

section Letin
variable {Voc : Vocabulary}

/-- A let whose body means the same, with fewer free variables that are all parameters. -/
theorem cr_letin {E : Voc.ℰ} {xs : List Voc.𝕍} {G G' H H' : UFormula Voc}
    (iG : CR (fun _ => True) G G') (iH : CR (fun _ => True) H H') :
    CR (fun _ => True) (.letin E xs G H) (.letin E xs G' H') := by
  refine ⟨iH.1, fun σ _ v i => ?_⟩
  have heq : σ.extend E xs (fun v' j => G.sat σ v' j) = σ.extend E xs (fun v' j => G'.sat σ v' j) := by
    congr 1; funext v' j; exact propext (iG.2 σ trivial v' j).symm
  change H'.sat (σ.extend E xs fun v' j => G'.sat σ v' j) v i ↔ H.sat (σ.extend E xs fun v' j => G.sat σ v' j) v i
  rw [heq]
  exact iH.2 _ trivial v i
end Letin

section Main
variable {N : Names TVar V}
variable (hid : ∀ x y : TVar, x.1 = y.1 → N.var x = N.var y) (hN : DomOk N)
include hid hN

local notation "CT" => CR (Voc := S.voc) (fun _ => True)

mutual
theorem ap_formula : ∀ (f : G TVar) {φ : UFormula S.voc}, F.vsimpOk f = true → formula N f = some φ →
    ∃ φ', formula N (acPlain f) = some φ' ∧ CT φ φ'
  | .mk f u, φ, hv, hφ => by
    simp only [acPlain]
    split
    · rename_i hp
      obtain ⟨φ', h', ⟨hs, hfv⟩, -⟩ := acs_sound hN (.mk f u) φ hp hφ
      exact ⟨φ', h', hfv, fun σ _ v i => hs σ v i⟩
    · exact ap_form f hv hφ

theorem ap_form : ∀ (f : Form TVar Unit) {φ : UFormula S.voc}, F.vsimpOk (.mk f ()) = true → form N f = some φ →
    ∃ φ', form N (acPlainForm f) = some φ' ∧ CT φ φ'
  | .TT, φ, _, hφ | .FF, φ, _, hφ | .eqConst .., φ, _, hφ | .pred .., φ, _, hφ | .pred' .., φ, _, hφ
  | .flet' .., φ, _, hφ | .agg .., φ, _, hφ | .top .., φ, _, hφ => ⟨φ, by simpa [acPlainForm] using hφ, cr_refl φ⟩
  | .flet r e vs g h, φ, hv, hφ => by
    simp only [form, Option.bind_eq_bind] at hφ
    obtain ⟨G, hG, hφ⟩ := bsome hφ
    obtain ⟨H, hH, hφ⟩ := bsome hφ
    simp only [Option.some.injEq] at hφ; subst hφ
    simp only [F.vsimpOk, Bool.and_eq_true] at hv
    obtain ⟨⟨hsub, hvg⟩, hvh⟩ := hv
    obtain ⟨G', hG', iG⟩ := ap_formula g hvg hG
    obtain ⟨H', hH', iH⟩ := ap_formula h hvh hH
    refine ⟨_, by simp only [acPlainForm, form, hG', hH']; rfl, cr_letin iG iH⟩
  | .neg g, φ, hv, hφ => by
    simp only [form, Option.bind_eq_bind] at hφ
    obtain ⟨G, hG, hφ⟩ := bsome hφ
    simp only [Option.some.injEq] at hφ; subst hφ
    obtain ⟨G', hG', iG⟩ := ap_formula g hv hG
    exact ⟨_, by simp only [acPlainForm, form, hG']; rfl, cr_neg iG⟩
  | .and sd fs, φ, hv, hφ => by
    simp only [form] at hφ
    obtain ⟨φs, hφs, rfl⟩ := conj_some (N := N) (S := S) hφ
    obtain ⟨φs', hφs', iφ⟩ := ap_list fs hv hφs
    exact ⟨_, by simp only [acPlainForm, form]; exact conj_of (N := N) (S := S) hφs', cr_conjU iφ⟩
  | .or sd fs, φ, hv, hφ => by
    simp only [form] at hφ
    obtain ⟨φs, hφs, rfl⟩ := disj_some (N := N) (S := S) hφ
    obtain ⟨φs', hφs', iφ⟩ := ap_list fs hv hφs
    exact ⟨_, by simp only [acPlainForm, form]; exact disj_of (N := N) (S := S) hφs', cr_disjU iφ⟩
  | .imp sd g h, φ, hv, hφ => by
    simp only [form, Option.bind_eq_bind] at hφ
    obtain ⟨G, hG, hφ⟩ := bsome hφ
    obtain ⟨H, hH, hφ⟩ := bsome hφ
    simp only [Option.some.injEq] at hφ; subst hφ
    simp only [F.vsimpOk, Bool.and_eq_true] at hv
    obtain ⟨G', hG', iG⟩ := ap_formula g hv.1 hG
    obtain ⟨H', hH', iH⟩ := ap_formula h hv.2 hH
    exact ⟨_, by simp only [acPlainForm, form, hG', hH']; rfl, cr_neg (cr_and iG (cr_neg iH))⟩
  | .exists x g, φ, hv, hφ => by
    simp only [form, Option.bind_eq_bind] at hφ
    obtain ⟨G, hG, hφ⟩ := bsome hφ
    simp only [Option.some.injEq] at hφ; subst hφ
    obtain ⟨G', hG', iG⟩ := ap_formula g hv hG
    exact ⟨_, by simp only [acPlainForm, form, hG']; rfl, cr_ex _ iG⟩
  | .forall x g, φ, hv, hφ => by
    simp only [form, Option.bind_eq_bind] at hφ
    obtain ⟨G, hG, hφ⟩ := bsome hφ
    simp only [Option.some.injEq] at hφ; subst hφ
    obtain ⟨G', hG', iG⟩ := ap_formula g hv hG
    exact ⟨_, by simp only [acPlainForm, form, hG']; rfl, cr_neg (cr_ex _ (cr_neg iG))⟩
  | .prev itv g, φ, hv, hφ => by
    simp only [form, Option.bind_eq_bind] at hφ
    obtain ⟨I, hI, hφ⟩ := bsome hφ
    obtain ⟨G, hG, hφ⟩ := bsome hφ
    simp only [Option.some.injEq] at hφ; subst hφ
    obtain ⟨G', hG', iG⟩ := ap_formula g hv hG
    exact ⟨_, by simp only [acPlainForm, form, hI, hG']; rfl, cr_prev I iG⟩
  | .next itv g, φ, hv, hφ => by
    simp only [form, Option.bind_eq_bind] at hφ
    obtain ⟨I, hI, hφ⟩ := bsome hφ
    obtain ⟨G, hG, hφ⟩ := bsome hφ
    simp only [Option.some.injEq] at hφ; subst hφ
    obtain ⟨G', hG', iG⟩ := ap_formula g hv hG
    exact ⟨_, by simp only [acPlainForm, form, hI, hG']; rfl, cr_next I iG⟩
  | .once itv g, φ, hv, hφ => by
    simp only [form, Option.bind_eq_bind] at hφ
    obtain ⟨I, hI, hφ⟩ := bsome hφ
    obtain ⟨G, hG, hφ⟩ := bsome hφ
    simp only [Option.some.injEq] at hφ; subst hφ
    obtain ⟨G', hG', iG⟩ := ap_formula g hv hG
    exact ⟨_, by simp only [acPlainForm, form, hI, hG']; rfl, cr_since I (cr_refl _) iG⟩
  | .eventually itv g, φ, hv, hφ => by
    simp only [form, Option.bind_eq_bind] at hφ
    obtain ⟨I, hI, hφ⟩ := bsome hφ
    obtain ⟨G, hG, hφ⟩ := bsome hφ
    simp only [Option.some.injEq] at hφ; subst hφ
    obtain ⟨G', hG', iG⟩ := ap_formula g hv hG
    exact ⟨_, by simp only [acPlainForm, form, hI, hG']; rfl, cr_until I (cr_refl _) iG⟩
  | .historically itv g, φ, hv, hφ => by
    simp only [form, Option.bind_eq_bind] at hφ
    obtain ⟨I, hI, hφ⟩ := bsome hφ
    obtain ⟨G, hG, hφ⟩ := bsome hφ
    simp only [Option.some.injEq] at hφ; subst hφ
    obtain ⟨G', hG', iG⟩ := ap_formula g hv hG
    exact ⟨_, by simp only [acPlainForm, form, hI, hG']; rfl, cr_neg (cr_since I (cr_refl _) (cr_neg iG))⟩
  | .always itv g, φ, hv, hφ => by
    simp only [form, Option.bind_eq_bind] at hφ
    obtain ⟨I, hI, hφ⟩ := bsome hφ
    obtain ⟨G, hG, hφ⟩ := bsome hφ
    simp only [Option.some.injEq] at hφ; subst hφ
    obtain ⟨G', hG', iG⟩ := ap_formula g hv hG
    exact ⟨_, by simp only [acPlainForm, form, hI, hG']; rfl, cr_neg (cr_until I (cr_refl _) (cr_neg iG))⟩
  | .since sd itv g h, φ, hv, hφ => by
    simp only [form, Option.bind_eq_bind] at hφ
    obtain ⟨I, hI, hφ⟩ := bsome hφ
    obtain ⟨G, hG, hφ⟩ := bsome hφ
    obtain ⟨H, hH, hφ⟩ := bsome hφ
    simp only [Option.some.injEq] at hφ; subst hφ
    simp only [F.vsimpOk, Bool.and_eq_true] at hv
    obtain ⟨G', hG', iG⟩ := ap_formula g hv.1 hG
    obtain ⟨H', hH', iH⟩ := ap_formula h hv.2 hH
    exact ⟨_, by simp only [acPlainForm, form, hI, hG', hH']; rfl, cr_since I iG iH⟩
  | .until sd itv g h, φ, hv, hφ => by
    simp only [form, Option.bind_eq_bind] at hφ
    obtain ⟨I, hI, hφ⟩ := bsome hφ
    obtain ⟨G, hG, hφ⟩ := bsome hφ
    obtain ⟨H, hH, hφ⟩ := bsome hφ
    simp only [Option.some.injEq] at hφ; subst hφ
    simp only [F.vsimpOk, Bool.and_eq_true] at hv
    obtain ⟨G', hG', iG⟩ := ap_formula g hv.1 hG
    obtain ⟨H', hH', iH⟩ := ap_formula h hv.2 hH
    exact ⟨_, by simp only [acPlainForm, form, hI, hG', hH']; rfl, cr_until I iG iH⟩
  | .type g ty, φ, hv, hφ => by
    simp only [form] at hφ
    obtain ⟨G', hG', iG⟩ := ap_formula g hv hφ
    exact ⟨G', by simp only [acPlainForm, form]; exact hG', iG⟩
  | .label l g, φ, hv, hφ => by
    simp only [form] at hφ
    obtain ⟨G', hG', iG⟩ := ap_formula g hv hφ
    exact ⟨G', by simp only [acPlainForm, form]; exact hG', iG⟩

theorem ap_list : ∀ (fs : List (G TVar)) {φs : List (UFormula S.voc)}, F.vsimpOkL fs = true →
    List.Forall₂ (fun f φ => formula N f = some φ) fs φs →
    ∃ φs', List.Forall₂ (fun f φ => formula N f = some φ) (acPlainList fs) φs' ∧ List.Forall₂ CT φs φs'
  | [], _, _, h => by cases h; exact ⟨[], .nil, .nil⟩
  | f :: fs, _, hv, h => by
    cases h with
    | cons hf hr =>
      simp only [F.vsimpOkL, Bool.and_eq_true] at hv
      obtain ⟨φ', h1, i1⟩ := ap_formula f hv.1 hf
      obtain ⟨φs', h2, i2⟩ := ap_list fs hv.2 hr
      exact ⟨φ' :: φs', .cons h1 h2, .cons i1 i2⟩
end

/-- **`acPlain` keeps the meaning**, with fewer free variables. -/
theorem acPlain_sem {f : G TVar} {φ : UFormula S.voc} (hv : F.vsimpOk f = true) (hφ : formula N f = some φ) :
    ∃ φ', formula N (acPlain f) = some φ' ∧ φ'.fv ⊆ φ.fv ∧ ∀ σ v i, φ'.sat σ v i ↔ φ.sat σ v i := by
  obtain ⟨φ', h', i⟩ := ap_formula hid hN f hv hφ
  exact ⟨φ', h', i.1, fun σ => i.2 σ trivial⟩
end Main

end EnfflashVerified.Front
