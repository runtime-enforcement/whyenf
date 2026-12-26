/-
  **A `.now` let's switch and its body** (C4 for `.now` lets): where the switch is past-only,
  its existential closure (`compileLets`' `lift`) and the let's body have the same models on the
  let's parameters, so `LetMeansFor` on one gives it on the other (`now_switch_body_plus`,
  `now_switch_body_minus`). The valuations are made total (`Val.ext`) where the formulas do not
  depend on it, so that the existentials can be put back (`strip_intro`).
-/
import Proof.Compiler.KeptNow
import Proof.Compiler.Normalize
import Proof.Compiler.FvVars

namespace EnfflashVerified
open Paper Efc EnfflashCore

variable {V : Type} [Vals V]

variable {S : Sem V} {N : Names Efc.TVar V}

theorem ext_some (v : Val S.voc) (d : S.voc.𝔻) (y : S.voc.𝕍) : ((v.ext d) y).isSome := by
  simp only [Val.ext]; cases v y <;> rfl

theorem ext_of_some {v : Val S.voc} (d : S.voc.𝔻) {y : S.voc.𝕍} (h : (v y).isSome) : (v.ext d) y = v y := by
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 h
  simp [Val.ext, hc]

theorem sat_ext {φ : UFormula S.voc} {σ : Str S.voc.toSignature} {v : Val S.voc} {i : ℕ} (d : S.voc.𝔻)
    (hv : ∀ y ∈ φ.fv, (v y).isSome) (h : φ.sat σ v i) : φ.sat σ (v.ext d) i :=
  (Mean.sat_congr φ σ v (v.ext d) i fun y hy => (ext_of_some d (hv y hy)).symm).1 h

/-- **The existentials of a formula put back**: a model of the formula without them, where the
    variables they bind have values, is one of the formula. -/
theorem strip_intro : ∀ (f : Enf.TF) {φ : UFormula S.voc}, formula N f = some φ →
    ∃ φ0, formula N (Enf.stripExists f) = some φ0 ∧ ∀ (σ : Str S.voc.toSignature) v i,
      (∀ y ∈ (Efc.allExists f).1, (v (N.var y)).isSome) → φ0.sat σ v i → φ.sat σ v i
  | .mk (.exists x g) u, φ, h => by
    simp only [formula, form, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨φg, hg, rfl⟩ := h
    obtain ⟨φ0, h0, hs⟩ := strip_intro g hg
    refine ⟨φ0, by rw [stripExists_ex]; exact h0, fun σ v i hv h0s => ?_⟩
    simp only [Efc.allExists, List.mem_cons, forall_eq_or_imp] at hv
    obtain ⟨d, hd⟩ := Option.isSome_iff_exists.1 hv.1
    refine ⟨d, ?_⟩
    have hupd : Val.upd v (N.var x) d = v := by
      funext y; by_cases e : y = N.var x
      · subst e; simp [Val.upd, hd]
      · simp [Val.upd, Function.update, e]
    rw [hupd]
    exact hs σ v i hv.2 h0s
  | .mk (.TT) u, φ, h | .mk .FF u, φ, h | .mk (.eqConst ..) u, φ, h | .mk (.pred ..) u, φ, h
  | .mk (.pred' ..) u, φ, h | .mk (.flet ..) u, φ, h | .mk (.flet' ..) u, φ, h | .mk (.agg ..) u, φ, h
  | .mk (.top ..) u, φ, h | .mk (.neg ..) u, φ, h | .mk (.and ..) u, φ, h | .mk (.or ..) u, φ, h
  | .mk (.imp ..) u, φ, h | .mk (.forall ..) u, φ, h | .mk (.prev ..) u, φ, h | .mk (.next ..) u, φ, h
  | .mk (.once ..) u, φ, h | .mk (.eventually ..) u, φ, h | .mk (.historically ..) u, φ, h
  | .mk (.always ..) u, φ, h | .mk (.since ..) u, φ, h | .mk (.until ..) u, φ, h | .mk (.type ..) u, φ, h
  | .mk (.label ..) u, φ, h => by
    refine ⟨φ, ?_, fun σ v i _ hs => hs⟩
    simp only [Enf.stripExists, Efc.allExists, List.getLast?_nil, Option.getD_none]
    exact h

/-- `strip_sat` on total valuations: the model it gives is total. -/
theorem strip_sat_total : ∀ (f : Enf.TF) {φ : UFormula S.voc}, formula N f = some φ →
    ∃ φ0, formula N (Enf.stripExists f) = some φ0 ∧ ∀ (σ : Str S.voc.toSignature) v i, (∀ y, (v y).isSome) →
      φ.sat σ v i → ∃ v', (∀ y, (v' y).isSome) ∧ (∀ y, y ∉ (Efc.allExists f).1.map N.var → v' y = v y) ∧
        φ0.sat σ v' i
  | .mk (.exists x g) u, φ, h => by
    simp only [formula, form, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨φg, hg, rfl⟩ := h
    obtain ⟨φ0, h0, hs⟩ := strip_sat_total g hg
    refine ⟨φ0, by rw [stripExists_ex]; exact h0, fun σ v i htot ⟨d, hd⟩ => ?_⟩
    have htot' : ∀ y, ((v.upd (N.var x) d) y).isSome := by
      intro y; by_cases e : y = N.var x
      · subst e; simp [Val.upd]
      · simp only [Val.upd, Function.update, e, dite_false]; exact htot y
    obtain ⟨v', ht, hag, hs'⟩ := hs σ _ i htot' hd
    refine ⟨v', ht, fun y hy => ?_, hs'⟩
    simp only [Efc.allExists, List.map_cons, List.mem_cons, not_or] at hy
    rw [hag y hy.2]
    simp [Val.upd, Function.update, hy.1]
  | .mk (.TT) u, φ, h | .mk .FF u, φ, h | .mk (.eqConst ..) u, φ, h | .mk (.pred ..) u, φ, h
  | .mk (.pred' ..) u, φ, h | .mk (.flet ..) u, φ, h | .mk (.flet' ..) u, φ, h | .mk (.agg ..) u, φ, h
  | .mk (.top ..) u, φ, h | .mk (.neg ..) u, φ, h | .mk (.and ..) u, φ, h | .mk (.or ..) u, φ, h
  | .mk (.imp ..) u, φ, h | .mk (.forall ..) u, φ, h | .mk (.prev ..) u, φ, h | .mk (.next ..) u, φ, h
  | .mk (.once ..) u, φ, h | .mk (.eventually ..) u, φ, h | .mk (.historically ..) u, φ, h
  | .mk (.always ..) u, φ, h | .mk (.since ..) u, φ, h | .mk (.until ..) u, φ, h | .mk (.type ..) u, φ, h
  | .mk (.label ..) u, φ, h => by
    refine ⟨φ, ?_, fun σ v i ht hs => ⟨v, ht, fun _ _ => rfl, hs⟩⟩
    simp only [Enf.stripExists, Efc.allExists, List.getLast?_nil, Option.getD_none]
    exact h

theorem args_some {args : List (Efc.TVar × Option Efc.Ty)} {v : Val S.voc} {ds : List S.voc.𝔻}
    (hv : (args.map fun a => N.var a.1).map v = ds.map some) : ∀ a ∈ args, (v (N.var a.1)).isSome := by
  intro a ha
  have : v (N.var a.1) ∈ ds.map some := hv ▸ List.mem_map_of_mem (List.mem_map_of_mem ha)
  obtain ⟨c, -, hc⟩ := List.mem_map.1 this
  rw [← hc]; rfl

variable (hN : DomOk N)
include hN

/-- **Suppressed `.now` lets: from the switch to the body.** The rows of the let are models of the
    closure of its (past-only) switch `tr`; they are models of its body. -/
theorem now_switch_body_minus {f : Enf.TF} {body : UFormula S.voc} (hf : formula N f = some body)
    (hokf : Ok (S := S) N (Enf.stripExists f)) {ctx : Enf.Ctx} {m : Enf.LetMap} {vars : Option (List Efc.TVar)}
    {tr : Enf.Trigger} (hn : Enf.normalizeTrigger ctx m vars (Enf.Trigger.make (Enf.stripExists f)) true = .possible [tr])
    {args : List (Efc.TVar × Option Efc.Ty)} {bsw : UFormula S.voc}
    (hb : formula N (((Efc.fv (tr.toFormula true)).filter (fun x => !(args.map (·.1)).contains x)).foldr
      (fun x f => Efc.Enf.mkF (.exists x f)) (tr.toFormula true)) = some bsw)
    (hdisj : ∀ y ∈ args.map (fun a => N.var a.1),
      y ∉ ((Efc.fv (tr.toFormula true)).filter (fun x => !(args.map (·.1)).contains x)).map N.var)
    (hbinds : EF.switchBinds args tr = true) (hid : IdentVar N) (d : S.voc.𝔻) {σ : Str S.voc.toSignature}
    {e : S.voc.ℰ} (hsw : Logic.LetMeansFor σ .minus e (args.map fun a => N.var a.1) bsw) :
    Logic.LetMeansFor σ .minus e (args.map fun a => N.var a.1) body := by
  have hok0 : TOk (S := S) N (Enf.Trigger.make (Enf.stripExists f)) :=
    ⟨fun l hl => by simp [Enf.Trigger.make] at hl, hokf⟩
  obtain ⟨htok, hiff⟩ := normalize_iff hN hok0 hn
  rintro i ds hev
  obtain ⟨v, hv, hs⟩ := hsw i ds hev
  obtain ⟨β, hβ⟩ := (toF_ok (S := S) hN htok true).1.2
  obtain ⟨ψ, hψ, hsem⟩ := existsFold_sat (S := S) (N := N) _ _ hβ
  rw [hb, Option.some.injEq] at hψ; subst hψ
  obtain ⟨v', hag, hφ'⟩ := (hsem σ i).1 v hs
  have hT : TS N tr σ v' i := (toF_true_iff hN htok σ v' i).1 ⟨β, hβ, hφ'⟩
  have hxs : ∀ a ∈ args, v' (N.var a.1) = v (N.var a.1) :=
    fun a ha => hag _ (hdisj _ (List.mem_map_of_mem ha))
  have hzs := switch_bound hbinds hT
  have hfv : ∀ y ∈ β.fv, (v' y).isSome := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := formula_fvc hid _ hβ y hy
    by_cases hxa : (args.map (·.1)).contains x = true
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 (List.contains_iff_mem.1 hxa)
      rw [hxs a ha]; exact args_some hv a ha
    · exact hzs x (List.mem_filter.2 ⟨hx, by simpa using hxa⟩)
  have hTw : TS N tr σ (v'.ext d) i := (toF_true_iff hN htok σ _ i).1 ⟨β, hβ, sat_ext d hfv hφ'⟩
  obtain ⟨-, φ1, hφ1, hs1⟩ := (hiff σ (v'.ext d) i).1 hTw
  obtain ⟨φ0, hφ0, hint⟩ := strip_intro (S := S) (N := N) f hf
  have hg : formula (S := S) N (Enf.Trigger.make (Enf.stripExists f)).filter = formula N (Enf.stripExists f) := rfl
  rw [hg, hφ0, Option.some.injEq] at hφ1; subst hφ1
  refine ⟨v'.ext d, ?_, hint σ _ i (fun y _ => ext_some _ d _) hs1⟩
  rw [← hv, List.map_map, List.map_map]
  refine List.map_congr_left fun a ha => ?_
  simp only [Function.comp_apply]
  rw [ext_of_some d (by rw [hxs a ha]; exact args_some hv a ha), hxs a ha]

/-- **Caused `.now` lets: from the switch to the body.** The models of the body are models of the
    closure of the let's switch `tr` on the parameters; if those are rows, so are these. -/
theorem now_switch_body_plus {f : Enf.TF} {body : UFormula S.voc} (hf : formula N f = some body)
    (hokf : Ok (S := S) N (Enf.stripExists f)) {ctx : Enf.Ctx} {m : Enf.LetMap} {vars : Option (List Efc.TVar)}
    {tr : Enf.Trigger} (hn : Enf.normalizeTrigger ctx m vars (Enf.Trigger.make (Enf.stripExists f)) true = .possible [tr])
    {args : List (Efc.TVar × Option Efc.Ty)} {bsw : UFormula S.voc}
    (hb : formula N (((Efc.fv (tr.toFormula true)).filter (fun x => !(args.map (·.1)).contains x)).foldr
      (fun x f => Efc.Enf.mkF (.exists x f)) (tr.toFormula true)) = some bsw)
    (hfvb : body.fv ⊆ {x | x ∈ args.map fun a => N.var a.1})
    (hdisjb : ∀ y ∈ args.map (fun a => N.var a.1), y ∉ (Efc.allExists f).1.map N.var)
    (d : S.voc.𝔻) {σ : Str S.voc.toSignature} {e : S.voc.ℰ}
    (hsw : Logic.LetMeansFor σ .plus e (args.map fun a => N.var a.1) bsw) :
    Logic.LetMeansFor σ .plus e (args.map fun a => N.var a.1) body := by
  have hok0 : TOk (S := S) N (Enf.Trigger.make (Enf.stripExists f)) :=
    ⟨fun l hl => by simp [Enf.Trigger.make] at hl, hokf⟩
  obtain ⟨htok, hiff⟩ := normalize_iff hN hok0 hn
  rintro i ds ⟨v, hv, hbs⟩
  have hvs : ∀ y ∈ body.fv, (v y).isSome := by
    intro y hy
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 (hfvb hy)
    exact args_some hv a ha
  obtain ⟨φ0, hφ0, hs⟩ := strip_sat_total (S := S) (N := N) f hf
  obtain ⟨v', htot, hag, hs0⟩ := hs σ (v.ext d) i (ext_some v d) (sat_ext d hvs hbs)
  have hT0 : TS N (Enf.Trigger.make (Enf.stripExists f)) σ v' i := ⟨.inl rfl, φ0, hφ0, hs0⟩
  have hT := (hiff σ v' i).2 hT0
  obtain ⟨β, hβ, hβs⟩ := (toF_true_iff hN htok σ v' i).2 hT
  obtain ⟨ψ, hψ, hsem⟩ := existsFold_sat (S := S) (N := N) _ _ hβ
  rw [hb, Option.some.injEq] at hψ; subst hψ
  refine hsw i ds ⟨v', ?_, (hsem σ i).2 v' (fun z _ => htot _) hβs⟩
  rw [← hv, List.map_map, List.map_map]
  refine List.map_congr_left fun a ha => ?_
  simp only [Function.comp_apply]
  rw [hag _ (hdisjb _ (List.mem_map_of_mem ha)), ext_of_some d (args_some hv a ha)]

/-- `now_switch_body_minus` for any trigger with the models of the body (`hni`). -/
theorem now_switch_body_minus_of {f : Enf.TF} {body : UFormula S.voc} (hf : formula N f = some body)
    {tr : Enf.Trigger} (hni : TOk (S := S) N tr ∧ ∀ (σ : Str S.voc.toSignature) w i,
      TS (S := S) N tr σ w i ↔ TS N (Enf.Trigger.make (Enf.stripExists f)) σ w i)
    {args : List (Efc.TVar × Option Efc.Ty)} {bsw : UFormula S.voc}
    (hb : formula N (((Efc.fv (tr.toFormula true)).filter (fun x => !(args.map (·.1)).contains x)).foldr
      (fun x f => Efc.Enf.mkF (.exists x f)) (tr.toFormula true)) = some bsw)
    (hdisj : ∀ y ∈ args.map (fun a => N.var a.1),
      y ∉ ((Efc.fv (tr.toFormula true)).filter (fun x => !(args.map (·.1)).contains x)).map N.var)
    (hbinds : EF.switchBinds args tr = true) (hid : IdentVar N) (d : S.voc.𝔻) {σ : Str S.voc.toSignature}
    {e : S.voc.ℰ} (hsw : Logic.LetMeansFor σ .minus e (args.map fun a => N.var a.1) bsw) :
    Logic.LetMeansFor σ .minus e (args.map fun a => N.var a.1) body := by
  obtain ⟨htok, hiff⟩ := hni
  rintro i ds hev
  obtain ⟨v, hv, hs⟩ := hsw i ds hev
  obtain ⟨β, hβ⟩ := (toF_ok (S := S) hN htok true).1.2
  obtain ⟨ψ, hψ, hsem⟩ := existsFold_sat (S := S) (N := N) _ _ hβ
  rw [hb, Option.some.injEq] at hψ; subst hψ
  obtain ⟨v', hag, hφ'⟩ := (hsem σ i).1 v hs
  have hT : TS N tr σ v' i := (toF_true_iff hN htok σ v' i).1 ⟨β, hβ, hφ'⟩
  have hxs : ∀ a ∈ args, v' (N.var a.1) = v (N.var a.1) :=
    fun a ha => hag _ (hdisj _ (List.mem_map_of_mem ha))
  have hzs := switch_bound hbinds hT
  have hfv : ∀ y ∈ β.fv, (v' y).isSome := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := formula_fvc hid _ hβ y hy
    by_cases hxa : (args.map (·.1)).contains x = true
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 (List.contains_iff_mem.1 hxa)
      rw [hxs a ha]; exact args_some hv a ha
    · exact hzs x (List.mem_filter.2 ⟨hx, by simpa using hxa⟩)
  have hTw : TS N tr σ (v'.ext d) i := (toF_true_iff hN htok σ _ i).1 ⟨β, hβ, sat_ext d hfv hφ'⟩
  obtain ⟨-, φ1, hφ1, hs1⟩ := (hiff σ (v'.ext d) i).1 hTw
  obtain ⟨φ0, hφ0, hint⟩ := strip_intro (S := S) (N := N) f hf
  have hg : formula (S := S) N (Enf.Trigger.make (Enf.stripExists f)).filter = formula N (Enf.stripExists f) := rfl
  rw [hg, hφ0, Option.some.injEq] at hφ1; subst hφ1
  refine ⟨v'.ext d, ?_, hint σ _ i (fun y _ => ext_some _ d _) hs1⟩
  rw [← hv, List.map_map, List.map_map]
  refine List.map_congr_left fun a ha => ?_
  simp only [Function.comp_apply]
  rw [ext_of_some d (by rw [hxs a ha]; exact args_some hv a ha), hxs a ha]

/-- `now_switch_body_plus` for any trigger with the models of the body (`hni`). -/
theorem now_switch_body_plus_of {f : Enf.TF} {body : UFormula S.voc} (hf : formula N f = some body)
    {tr : Enf.Trigger} (hni : TOk (S := S) N tr ∧ ∀ (σ : Str S.voc.toSignature) w i,
      TS (S := S) N tr σ w i ↔ TS N (Enf.Trigger.make (Enf.stripExists f)) σ w i)
    {args : List (Efc.TVar × Option Efc.Ty)} {bsw : UFormula S.voc}
    (hb : formula N (((Efc.fv (tr.toFormula true)).filter (fun x => !(args.map (·.1)).contains x)).foldr
      (fun x f => Efc.Enf.mkF (.exists x f)) (tr.toFormula true)) = some bsw)
    (hfvb : body.fv ⊆ {x | x ∈ args.map fun a => N.var a.1})
    (hdisjb : ∀ y ∈ args.map (fun a => N.var a.1), y ∉ (Efc.allExists f).1.map N.var)
    (d : S.voc.𝔻) {σ : Str S.voc.toSignature} {e : S.voc.ℰ}
    (hsw : Logic.LetMeansFor σ .plus e (args.map fun a => N.var a.1) bsw) :
    Logic.LetMeansFor σ .plus e (args.map fun a => N.var a.1) body := by
  obtain ⟨htok, hiff⟩ := hni
  rintro i ds ⟨v, hv, hbs⟩
  have hvs : ∀ y ∈ body.fv, (v y).isSome := by
    intro y hy
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 (hfvb hy)
    exact args_some hv a ha
  obtain ⟨φ0, hφ0, hs⟩ := strip_sat_total (S := S) (N := N) f hf
  obtain ⟨v', htot, hag, hs0⟩ := hs σ (v.ext d) i (ext_some v d) (sat_ext d hvs hbs)
  have hT0 : TS N (Enf.Trigger.make (Enf.stripExists f)) σ v' i := ⟨.inl rfl, φ0, hφ0, hs0⟩
  have hT := (hiff σ v' i).2 hT0
  obtain ⟨β, hβ, hβs⟩ := (toF_true_iff hN htok σ v' i).2 hT
  obtain ⟨ψ, hψ, hsem⟩ := existsFold_sat (S := S) (N := N) _ _ hβ
  rw [hb, Option.some.injEq] at hψ; subst hψ
  refine hsw i ds ⟨v', ?_, (hsem σ i).2 v' (fun z _ => htot _) hβs⟩
  rw [← hv, List.map_map, List.map_map]
  refine List.map_congr_left fun a ha => ?_
  simp only [Function.comp_apply]
  rw [hag _ (hdisjb _ (List.mem_map_of_mem ha)), ext_of_some d (args_some hv a ha)]

end EnfflashVerified
