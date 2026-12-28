/-
  **`Clean` for what `lformulaChecked` returns**: the formula in the empty context, and each let's
  body in the context of its parameters (`front_clean`), from the compiler's check `cleanOk`.
-/
import Proof.Front.Chain
import Proof.Front.CleanF

namespace EnfflashVerified.Front
open Draft (Vocabulary Term Formula Str Interval)
open Efc Logic

variable {V : Type} {S : EnfflashCore.Sem V} {N : Names String V}

theorem letsB_clean {Xs : Set String} (hvar : VarInj N Xs) :
    ∀ {lets : List (LetDef TVar)} {L : List (LetB S.voc)},
    (∀ d ∈ lets, (∀ x ∈ F.allVars d.body, x.1 ∈ Xs) ∧ ∀ p ∈ d.args, p.1.1 ∈ Xs) →
    (lets.all fun d => uniqF d.body && apartV (bvF d.body) (d.args.map (·.1))) = true →
    letsB (liftN N) lets = some L → ∀ b ∈ L, Clean b.2.2 {y | y ∈ b.2.1}
  | [], L, _, _, h => by simp [letsB] at h; subst h; simp
  | d :: ds, L, hX, hc, h => by
    have hid : ∀ x y : TVar, VarLike.ident x = VarLike.ident y → (liftN N).var x = (liftN N).var y := by
      intro x y e; show N.var x.1 = N.var y.1; rw [show x.1 = y.1 from e]
    have hdi : ∀ x ∈ {x : TVar | x.1 ∈ Xs}, ∀ y ∈ {x : TVar | x.1 ∈ Xs},
        (liftN N).var x = (liftN N).var y → VarLike.ident x = VarLike.ident y :=
      fun x hx y hy e => hvar _ hx _ hy e
    have hXd := hX d List.mem_cons_self
    simp only [List.all_cons, Bool.and_eq_true] at hc
    obtain ⟨⟨hu, hap⟩, hrest⟩ := hc
    simp only [letsB, List.mapM_cons, letB, Option.bind_eq_bind] at h
    cases hb : formula (S := S) (liftN N) d.body with
    | none => simp [hb] at h
    | some B =>
      cases hr : letsB (S := S) (liftN N) ds with
      | none => simp [letsB] at hr; simp [hb, hr] at h
      | some L1 =>
        simp only [letsB] at hr
        simp [hb, hr, pure] at h; subst h
        intro b hbm
        rcases List.mem_cons.1 hbm with rfl | hbm
        · obtain ⟨u, bv⟩ := formula_uniq hdi hid d.body hXd.1 hu hb
          refine uniq_clean B u fun y hy hm => ?_
          simp only [Set.mem_setOf_eq, List.mem_map] at hm
          obtain ⟨a, ha, rfl⟩ := hm
          exact apart_inV hdi (fun z hz => hXd.1 z (bvF_all _ z hz))
            (fun z hz => by
              obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hz; exact hXd.2 p hp)
            hap (bv _ hy) ⟨a.1, List.mem_map_of_mem ha, rfl⟩
        · exact letsB_clean hvar (fun d' hd' => hX d' (List.mem_cons_of_mem _ hd')) hrest
            (by simpa [letsB] using hr) b hbm

/-- **What `lformulaChecked` returns is `Clean`.** -/
theorem front_clean {used : List String} {fs m : Bool} {f : TyFormula} (hvar : VarInj N {x | x ∈ (frontNamesAt fs m f used).1})
    {lf : LFormula TVar} (h : lformulaChecked fs m f used = .ok lf) {L : List (LetB S.voc)} {φ' : UFormula S.voc}
    (hL : letsB (liftN N) lf.lets = some L) (hφ' : formula (liftN N) lf.formula = some φ') :
    Clean φ' ∅ ∧ ∀ b ∈ L, Clean b.2.2 {y | y ∈ b.2.1} := by
  obtain ⟨-, -, hc, -⟩ := lformulaChecked_eq h
  simp only [cleanOk, Bool.and_eq_true] at hc
  have hid : ∀ x y : TVar, VarLike.ident x = VarLike.ident y → (liftN N).var x = (liftN N).var y := by
    intro x y e; show N.var x.1 = N.var y.1; rw [show x.1 = y.1 from e]
  have hdi : ∀ x ∈ {x : TVar | x.1 ∈ {x | x ∈ (frontNamesAt fs m f used).1}},
      ∀ y ∈ {x : TVar | x.1 ∈ {x | x ∈ (frontNamesAt fs m f used).1}},
      (liftN N).var x = (liftN N).var y → VarLike.ident x = VarLike.ident y :=
    fun x hx y hy e => hvar _ hx _ hy e
  obtain ⟨hfX, hlX, -⟩ := frontNames_lf h
  obtain ⟨u, -⟩ := formula_uniq hdi hid lf.formula hfX hc.1 hφ'
  exact ⟨uniq_clean φ' u fun y _ hm => hm, letsB_clean hvar hlX hc.2 hL⟩

end EnfflashVerified.Front
