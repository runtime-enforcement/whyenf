/-
  **C4 for `since` tables**: the switch `(lt → …) S_I rt` (`lt` the left side normalized with
  `p = false`, `rt` the right side with `p = true`) and the body `∃x̄. f S_I g` have the same
  models on the parameters, in the direction of the table's obligation
  (`since_switch_body_plus`/`since_switch_body_minus`).
-/
import Proof.Compiler.TableReplay
import Proof.Compiler.NormNeg

namespace EnfflashVerified
open Paper Efc EnfflashCore

variable {V : Type} [Vals V]

theorem rebuildTable_since {sg : Efc.Sig} {reps : List Enf.NowReplay} {obl : Bool} {tl tl' : Enf.TLet}
    (h : EF.rebuildTable sg reps obl tl = .ok tl') {i0 : Efc.Interval} {l0 r0 : Enf.Trigger}
    (hs : tl.switchPos = some (.since i0 l0 r0)) :
    (∃ b allowTable held m vs body sd i f g tf tg a c, AMap.find reps tl.name = some ((b, allowTable, held), m, vs, body) ∧
      (Enf.stripExists body).form = .since sd i f g ∧
      Enf.normalizeTrigger { sg, b, allowTable, held } m none (Enf.Trigger.make f) false = .possible [tf] ∧
      Enf.normalizeTrigger { sg, b, allowTable, held } m none (Enf.Trigger.make g) true = .possible [tg] ∧
      (obl = true → Enf.isPast tf.filter = true ∧ Enf.isPast tg.filter = true) ∧
      Enf.makePastOnly true tf.filter = .ok a ∧ Enf.makePastOnly true tg.filter = .ok c ∧
      tl' = { tl with switchPos := some (.since i { tf with filter := a } { tg with filter := c }) }) ∨
    (AMap.find reps tl.name = none ∧ obl = false ∧ tl' = tl) := by
  unfold EF.rebuildTable at h
  rw [hs] at h
  simp only at h
  split at h
  · rename_i b allowTable held m vs body hf
    split at h
    · rename_i sd i f g hform
      split at h
      · rename_i tf tg htf htg
        split at h
        · simp [throw, throwThe, MonadExceptOf.throw] at h
        rename_i hc
        obtain ⟨a, ha, h⟩ := bind_ok' h
        obtain ⟨c, hc', h⟩ := bind_ok' h
        simp only [pure, Except.pure, Except.ok.injEq] at h
        refine .inl ⟨b, allowTable, held, m, vs, body, sd, i, f, g, tf, tg, a, c, hf, hform, htf, htg, ?_, ha, hc', h.symm⟩
        intro ho; simpa [ho] using hc
      all_goals simp [throw, throwThe, MonadExceptOf.throw] at h
    all_goals simp [throw, throwThe, MonadExceptOf.throw] at h
  · rename_i hf
    split at h
    · simp [throw, throwThe, MonadExceptOf.throw] at h
    · rename_i ho
      simp only [pure, Except.pure, Except.ok.injEq] at h
      exact .inr ⟨hf, by simpa using ho, h.symm⟩

variable {S : Sem V} {N : Names Efc.TVar V}

/-- The translation of a body whose stripped form is `f S_I g`. -/
theorem strip_since {fb : Enf.TF} {s : Side} {i : Efc.Interval} {f g : Enf.TF}
    (hst : (Enf.stripExists fb).form = .since s i f g)
    {φ0 : UFormula S.voc} (h : formula N (Enf.stripExists fb) = some φ0) :
    ∃ I φf φg, interval i = some I ∧ formula N f = some φf ∧ formula N g = some φg ∧
      φ0 = .since I φf φg := by
  cases hs : Enf.stripExists fb with
  | mk g0 u =>
    rw [hs] at hst h
    change g0 = _ at hst
    subst hst
    simp only [formula, form, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨I, hI, φf, hφf, φg, hφg, rfl⟩ := h
    exact ⟨I, φf, φg, hI, hφf, hφg, rfl⟩

variable (hN : DomOk N)
include hN

omit hN in
theorem since_switch_formula {i : Efc.Interval} {I : Paper.Interval} (hI : interval i = some I)
    {lt rt : Enf.Trigger} {α β : UFormula S.voc} (hα : formula N (lt.toFormula false) = some α)
    (hβ : formula N (rt.toFormula true) = some β) :
    formula (S := S) N ((Enf.Switch.since i lt rt).toFormula true) = some (.since I α β) := by
  simp [Enf.Switch.toFormula, Efc.Enf.mkF, formula, form, hI, hα, hβ]

/-- **Caused `since` tables: from the switch to the body.** -/
theorem since_switch_body_plus {fb : Enf.TF} {body : UFormula S.voc} (hf : formula N fb = some body)
    {s : Side} {i : Efc.Interval} {f g : Enf.TF} (hst : (Enf.stripExists fb).form = .since s i f g)
    (hokf : Ok (S := S) N f) (hokg : Ok (S := S) N g) {ctx : Enf.Ctx} {m : Enf.LetMap}
    {lt rt : Enf.Trigger} (hnl : Enf.normalizeTrigger ctx m none (Enf.Trigger.make f) false = .possible [lt])
    (hnr : Enf.normalizeTrigger ctx m none (Enf.Trigger.make g) true = .possible [rt])
    {args : List (Efc.TVar × Option Efc.Ty)} {zs : List Efc.TVar} {bsw : UFormula S.voc}
    (hb : formula N (zs.foldr (fun x f => Efc.Enf.mkF (.exists x f)) ((Enf.Switch.since i lt rt).toFormula true)) = some bsw)
    (hfvb : body.fv ⊆ {x | x ∈ args.map fun a => N.var a.1})
    (hdisjb : ∀ y ∈ args.map (fun a => N.var a.1), y ∉ (Efc.allExists fb).1.map N.var)
    (d : S.voc.𝔻) {σ : Str S.voc.toSignature} {e : S.voc.ℰ}
    (hsw : Logic.LetMeansFor σ .plus e (args.map fun a => N.var a.1) bsw) :
    Logic.LetMeansFor σ .plus e (args.map fun a => N.var a.1) body := by
  have hokf0 : TOk (S := S) N (Enf.Trigger.make f) := ⟨fun l hl => by simp [Enf.Trigger.make] at hl, hokf⟩
  have hokg0 : TOk (S := S) N (Enf.Trigger.make g) := ⟨fun l hl => by simp [Enf.Trigger.make] at hl, hokg⟩
  obtain ⟨hltok, hliff⟩ := normalize_iff_false hN hokf0 hnl
  obtain ⟨hrtok, hriff⟩ := normalize_iff hN hokg0 hnr
  rintro k ds ⟨v, hv, hbs⟩
  have hvs : ∀ y ∈ body.fv, (v y).isSome := by
    intro y hy
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 (hfvb hy)
    exact args_some hv a ha
  obtain ⟨φ0, hφ0, hs⟩ := strip_sat_total (S := S) (N := N) fb hf
  obtain ⟨v', htot, hag, hs0⟩ := hs σ (v.ext d) k (ext_some v d) (sat_ext d hvs hbs)
  obtain ⟨I, φf, φg, hI, hφf, hφg, rfl⟩ := strip_since hst hφ0
  obtain ⟨j, hjk, hτ, hgj, hfl⟩ := hs0
  obtain ⟨α, hα⟩ := (toF_ok (S := S) hN hltok false).1.2
  obtain ⟨β, hβ⟩ := (toF_ok (S := S) hN hrtok true).1.2
  have hβj : β.sat σ v' j := by
    obtain ⟨β', hβ', hs'⟩ := (toF_true_iff hN hrtok σ v' j).2 ((hriff σ v' j).2 ⟨.inl rfl, φg, hφg, hgj⟩)
    rw [hβ, Option.some.injEq] at hβ'; subst hβ'; exact hs'
  have hαl : ∀ l, j < l → l ≤ k → α.sat σ v' l := by
    intro l h1 h2
    have hnf : NF (S := S) N (Enf.Trigger.make f) σ v' l := fun _ => ⟨φf, hφf, hfl l h1 h2⟩
    obtain ⟨α', hα', hs'⟩ := (toF_false_iff hN hltok σ v' l).2 ((hliff σ v' l).2 hnf)
    rw [hα, Option.some.injEq] at hα'; subst hα'; exact hs'
  obtain ⟨ψ, hψ, hsem⟩ := existsFold_sat (S := S) (N := N) zs _ (since_switch_formula hI hα hβ)
  rw [hb, Option.some.injEq] at hψ; subst hψ
  refine hsw k ds ⟨v', ?_, (hsem σ k).2 v' (fun z _ => htot _) ⟨j, hjk, hτ, hβj, hαl⟩⟩
  rw [← hv, List.map_map, List.map_map]
  refine List.map_congr_left fun a ha => ?_
  simp only [Function.comp_apply]
  rw [hag _ (hdisjb _ (List.mem_map_of_mem ha)), ext_of_some d (args_some hv a ha)]

/-- **Suppressed `since` tables: from the switch to the body.** -/
theorem since_switch_body_minus {fb : Enf.TF} {body : UFormula S.voc} (hf : formula N fb = some body)
    {s : Side} {i : Efc.Interval} {f g : Enf.TF} (hst : (Enf.stripExists fb).form = .since s i f g)
    (hokf : Ok (S := S) N f) (hokg : Ok (S := S) N g) {ctx : Enf.Ctx} {m : Enf.LetMap}
    {lt rt : Enf.Trigger} (hnl : Enf.normalizeTrigger ctx m none (Enf.Trigger.make f) false = .possible [lt])
    (hnr : Enf.normalizeTrigger ctx m none (Enf.Trigger.make g) true = .possible [rt])
    {args : List (Efc.TVar × Option Efc.Ty)} {zs : List Efc.TVar} {bsw : UFormula S.voc}
    (hb : formula N (zs.foldr (fun x f => Efc.Enf.mkF (.exists x f)) ((Enf.Switch.since i lt rt).toFormula true)) = some bsw)
    (hdisj : ∀ y ∈ args.map (fun a => N.var a.1), y ∉ zs.map N.var)
    (hbinds : EF.switchBinds args rt = true)
    (hlv : ∀ α : UFormula S.voc, formula N (lt.toFormula false) = some α → ∀ y ∈ α.fv, y ∈ args.map fun a => N.var a.1)
    (hid : IdentVar N) (d : S.voc.𝔻) {σ : Str S.voc.toSignature}
    {e : S.voc.ℰ} (hsw : Logic.LetMeansFor σ .minus e (args.map fun a => N.var a.1) bsw) :
    Logic.LetMeansFor σ .minus e (args.map fun a => N.var a.1) body := by
  have hokf0 : TOk (S := S) N (Enf.Trigger.make f) := ⟨fun l hl => by simp [Enf.Trigger.make] at hl, hokf⟩
  have hokg0 : TOk (S := S) N (Enf.Trigger.make g) := ⟨fun l hl => by simp [Enf.Trigger.make] at hl, hokg⟩
  obtain ⟨hltok, hliff⟩ := normalize_iff_false hN hokf0 hnl
  obtain ⟨hrtok, hriff⟩ := normalize_iff hN hokg0 hnr
  rintro k ds hev
  obtain ⟨v, hv, hs⟩ := hsw k ds hev
  obtain ⟨α, hα⟩ := (toF_ok (S := S) hN hltok false).1.2
  obtain ⟨β, hβ⟩ := (toF_ok (S := S) hN hrtok true).1.2
  obtain ⟨φ0, hφ0, hint⟩ := strip_intro (S := S) (N := N) fb hf
  obtain ⟨I, φf, φg, hI, hφf, hφg, rfl⟩ := strip_since hst hφ0
  obtain ⟨ψ, hψ, hsem⟩ := existsFold_sat (S := S) (N := N) zs _ (since_switch_formula hI hα hβ)
  rw [hb, Option.some.injEq] at hψ; subst hψ
  obtain ⟨v', hag, j, hjk, hτ, hβj, hαl⟩ := (hsem σ k).1 v hs
  have hxs : ∀ a ∈ args, v' (N.var a.1) = v (N.var a.1) :=
    fun a ha => hag _ (hdisj _ (List.mem_map_of_mem ha))
  have hargs : ∀ y ∈ args.map (fun a => N.var a.1), (v' y).isSome := by
    intro y hy
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hy
    rw [hxs a ha]; exact args_some hv a ha
  have hT : TS N rt σ v' j := (toF_true_iff hN hrtok σ v' j).1 ⟨β, hβ, hβj⟩
  have hzs := switch_bound hbinds hT
  have hfvβ : ∀ y ∈ β.fv, (v' y).isSome := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := formula_fvc hid _ hβ y hy
    by_cases hxa : (args.map (·.1)).contains x = true
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 (List.contains_iff_mem.1 hxa)
      exact hargs _ (List.mem_map_of_mem ha)
    · exact hzs x (List.mem_filter.2 ⟨hx, by simpa using hxa⟩)
  have hgj : φg.sat σ (v'.ext d) j := by
    have hTw : TS N rt σ (v'.ext d) j := (toF_true_iff hN hrtok σ _ j).1 ⟨β, hβ, sat_ext d hfvβ hβj⟩
    obtain ⟨-, φ1, hφ1, hs1⟩ := (hriff σ (v'.ext d) j).1 hTw
    have hg' : formula (S := S) N (Enf.Trigger.make g).filter = formula N g := rfl
    rw [hg', hφg, Option.some.injEq] at hφ1; subst hφ1; exact hs1
  have hfl : ∀ l, j < l → l ≤ k → φf.sat σ (v'.ext d) l := by
    intro l h1 h2
    have hαw : α.sat σ (v'.ext d) l := sat_ext d (fun y hy => hargs y (hlv α hα y hy)) (hαl l h1 h2)
    have hnf := (hliff σ (v'.ext d) l).1 ((toF_false_iff hN hltok σ _ l).1 ⟨α, hα, hαw⟩)
    obtain ⟨φ1, hφ1, hs1⟩ := hnf (.inl rfl)
    have hf' : formula (S := S) N (Enf.Trigger.make f).filter = formula N f := rfl
    rw [hf', hφf, Option.some.injEq] at hφ1; subst hφ1; exact hs1
  refine ⟨v'.ext d, ?_, hint σ _ k (fun y _ => ext_some _ d _) ⟨j, hjk, hτ, hgj, hfl⟩⟩
  rw [← hv, List.map_map, List.map_map]
  refine List.map_congr_left fun a ha => ?_
  simp only [Function.comp_apply]
  rw [ext_of_some d (by rw [hxs a ha]; exact args_some hv a ha), hxs a ha]

end EnfflashVerified
