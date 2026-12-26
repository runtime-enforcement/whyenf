/-
  **The switch of a `prev` table is its normalized body** (`rebuildTable_prev`), as
  `revalidate` makes it again (`EF.rebuildTable`), and the switch-to-body steps for both
  directions, as for `prev` tables (`TableReplay.lean`).
-/
import Proof.Compiler.TableReplay

namespace EnfflashVerified
open Efc

theorem rebuildTable_prev {sg : Efc.Sig} {reps : List Enf.NowReplay} {obl : Bool} {tl tl' : Enf.TLet}
    (h : EF.rebuildTable sg reps obl tl = .ok tl') {i0 : Efc.Interval} {t0 : Enf.Trigger}
    (hs : tl.switchPos = some (.prev i0 t0)) :
    (∃ b allowTable held m vs body i f tr f', AMap.find reps tl.name = some ((b, allowTable, held), m, vs, body) ∧
      (Enf.stripExists body).form = .prev i f ∧
      Enf.normalizeTrigger { sg, b, allowTable, held } m none (Enf.Trigger.make f) true = .possible [tr] ∧
      (obl = true → Enf.isPast tr.filter = true) ∧ Enf.makePastOnly true tr.filter = .ok f' ∧
      tl' = { tl with switchPos := some (.prev i { tr with filter := f' }) }) ∨
    (AMap.find reps tl.name = none ∧ obl = false ∧ tl' = tl) := by
  unfold EF.rebuildTable at h
  rw [hs] at h
  simp only at h
  split at h
  · rename_i b allowTable held m vs body hf
    split at h
    · rename_i i f hform
      split at h
      · rename_i tr htr
        split at h
        · simp [throw, throwThe, MonadExceptOf.throw] at h
        rename_i hc
        obtain ⟨f', hf', h⟩ := bind_ok' h
        simp only [pure, Except.pure, Except.ok.injEq] at h
        refine .inl ⟨b, allowTable, held, m, vs, body, i, f, tr, f', hf, hform, htr, ?_, hf', h.symm⟩
        intro ho; simpa [ho] using hc
      all_goals simp [throw, throwThe, MonadExceptOf.throw] at h
    all_goals simp [throw, throwThe, MonadExceptOf.throw] at h
  · rename_i hf
    split at h
    · simp [throw, throwThe, MonadExceptOf.throw] at h
    · rename_i ho
      simp only [pure, Except.pure, Except.ok.injEq] at h
      exact .inr ⟨hf, by simpa using ho, h.symm⟩

end EnfflashVerified

namespace EnfflashVerified
open Paper Efc EnfflashCore

variable {V : Type} [Vals V]

variable {S : Sem V} {N : Names Efc.TVar V}

/-- The translation of a body whose stripped form is `PREV[i] f`. -/
theorem strip_prev {fb : Enf.TF} {i : Efc.Interval} {f : Enf.TF} (hst : (Enf.stripExists fb).form = .prev i f)
    {φ0 : UFormula S.voc} (h : formula N (Enf.stripExists fb) = some φ0) :
    ∃ I φf, interval i = some I ∧ formula N f = some φf ∧ φ0 = UFormula.prev I φf := by
  cases hs : Enf.stripExists fb with
  | mk g u =>
    rw [hs] at hst h
    change g = _ at hst
    subst hst
    simp only [formula, form, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨I, hI, φf, hφf, rfl⟩ := h
    exact ⟨I, φf, hI, hφf, rfl⟩

variable (hN : DomOk N)
include hN

/-- **Caused `prev` tables: from the switch to the body.** The models of the body `∃x̄. ●_I f`
    are models of the closure of the table's switch `●_I tr` (`tr` the normalized `f`). -/
theorem prev_switch_body_plus {fb : Enf.TF} {body : UFormula S.voc} (hf : formula N fb = some body)
    {i : Efc.Interval} {f : Enf.TF} (hst : (Enf.stripExists fb).form = .prev i f)
    (hokf : Ok (S := S) N f) {ctx : Enf.Ctx} {m : Enf.LetMap}
    {tr : Enf.Trigger} (hn : Enf.normalizeTrigger ctx m none (Enf.Trigger.make f) true = .possible [tr])
    {args : List (Efc.TVar × Option Efc.Ty)} {zs : List Efc.TVar} {bsw : UFormula S.voc}
    (hb : formula N (zs.foldr (fun x f => Efc.Enf.mkF (.exists x f)) ((Enf.Switch.prev i tr).toFormula true)) = some bsw)
    (hfvb : body.fv ⊆ {x | x ∈ args.map fun a => N.var a.1})
    (hdisjb : ∀ y ∈ args.map (fun a => N.var a.1), y ∉ (Efc.allExists fb).1.map N.var)
    (d : S.voc.𝔻) {σ : Str S.voc.toSignature} {e : S.voc.ℰ}
    (hsw : Logic.LetMeansFor σ .plus e (args.map fun a => N.var a.1) bsw) :
    Logic.LetMeansFor σ .plus e (args.map fun a => N.var a.1) body := by
  have hok0 : TOk (S := S) N (Enf.Trigger.make f) :=
    ⟨fun l hl => by simp [Enf.Trigger.make] at hl, hokf⟩
  obtain ⟨htok, hiff⟩ := normalize_iff hN hok0 hn
  rintro k ds ⟨v, hv, hbs⟩
  have hvs : ∀ y ∈ body.fv, (v y).isSome := by
    intro y hy
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 (hfvb hy)
    exact args_some hv a ha
  obtain ⟨φ0, hφ0, hs⟩ := strip_sat_total (S := S) (N := N) fb hf
  obtain ⟨v', htot, hag, hs0⟩ := hs σ (v.ext d) k (ext_some v d) (sat_ext d hvs hbs)
  obtain ⟨I, φf, hI, hφf, rfl⟩ := strip_prev hst hφ0
  obtain ⟨hk0, hj, hτ⟩ := hs0
  have hT0 : TS N (Enf.Trigger.make f) σ v' (k - 1) := ⟨.inl rfl, φf, hφf, hj⟩
  obtain ⟨β, hβ, hβs⟩ := (toF_true_iff hN htok σ v' (k - 1)).2 ((hiff σ v' (k - 1)).2 hT0)
  have hsw' : formula (S := S) N ((Enf.Switch.prev i tr).toFormula true) = some (UFormula.prev I β) := by
    simp [Enf.Switch.toFormula, Efc.Enf.mkF, formula, form, hI, hβ]
  obtain ⟨ψ, hψ, hsem⟩ := existsFold_sat (S := S) (N := N) zs _ hsw'
  rw [hb, Option.some.injEq] at hψ; subst hψ
  refine hsw k ds ⟨v', ?_, (hsem σ k).2 v' (fun z _ => htot _) ⟨hk0, hβs, hτ⟩⟩
  rw [← hv, List.map_map, List.map_map]
  refine List.map_congr_left fun a ha => ?_
  simp only [Function.comp_apply]
  rw [hag _ (hdisjb _ (List.mem_map_of_mem ha)), ext_of_some d (args_some hv a ha)]

/-- **Suppressed `prev` tables: from the switch to the body.** The rows of the table are models
    of the closure of its switch `●_I tr`; they are models of the body `∃x̄. ●_I f`. -/
theorem prev_switch_body_minus {fb : Enf.TF} {body : UFormula S.voc} (hf : formula N fb = some body)
    {i : Efc.Interval} {f : Enf.TF} (hst : (Enf.stripExists fb).form = .prev i f)
    (hokf : Ok (S := S) N f) {ctx : Enf.Ctx} {m : Enf.LetMap}
    {tr : Enf.Trigger} (hn : Enf.normalizeTrigger ctx m none (Enf.Trigger.make f) true = .possible [tr])
    {args : List (Efc.TVar × Option Efc.Ty)} {zs : List Efc.TVar} {bsw : UFormula S.voc}
    (hb : formula N (zs.foldr (fun x f => Efc.Enf.mkF (.exists x f)) ((Enf.Switch.prev i tr).toFormula true)) = some bsw)
    (hdisj : ∀ y ∈ args.map (fun a => N.var a.1), y ∉ zs.map N.var)
    (hbinds : EF.switchBinds args tr = true) (hid : IdentVar N) (d : S.voc.𝔻) {σ : Str S.voc.toSignature}
    {e : S.voc.ℰ} (hsw : Logic.LetMeansFor σ .minus e (args.map fun a => N.var a.1) bsw) :
    Logic.LetMeansFor σ .minus e (args.map fun a => N.var a.1) body := by
  have hok0 : TOk (S := S) N (Enf.Trigger.make f) :=
    ⟨fun l hl => by simp [Enf.Trigger.make] at hl, hokf⟩
  obtain ⟨htok, hiff⟩ := normalize_iff hN hok0 hn
  rintro k ds hev
  obtain ⟨v, hv, hs⟩ := hsw k ds hev
  obtain ⟨β, hβ⟩ := (toF_ok (S := S) hN htok true).1.2
  obtain ⟨φ0', hφ0', -⟩ := strip_intro (S := S) (N := N) fb hf
  obtain ⟨I, -, hI, -⟩ := strip_prev hst hφ0'
  have hsw' : formula (S := S) N ((Enf.Switch.prev i tr).toFormula true) = some (UFormula.prev I β) := by
    simp [Enf.Switch.toFormula, Efc.Enf.mkF, formula, form, hI, hβ]
  obtain ⟨ψ, hψ, hsem⟩ := existsFold_sat (S := S) (N := N) zs _ hsw'
  rw [hb, Option.some.injEq] at hψ; subst hψ
  obtain ⟨v', hag, hk0, hβj, hτ⟩ := (hsem σ k).1 v hs
  have hT : TS N tr σ v' (k - 1) := (toF_true_iff hN htok σ v' (k - 1)).1 ⟨β, hβ, hβj⟩
  have hzs := switch_bound hbinds hT
  have hxs : ∀ a ∈ args, v' (N.var a.1) = v (N.var a.1) :=
    fun a ha => hag _ (hdisj _ (List.mem_map_of_mem ha))
  have hfv : ∀ y ∈ β.fv, (v' y).isSome := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := formula_fvc hid _ hβ y hy
    by_cases hxa : (args.map (·.1)).contains x = true
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 (List.contains_iff_mem.1 hxa)
      rw [hxs a ha]; exact args_some hv a ha
    · exact hzs x (List.mem_filter.2 ⟨hx, by simpa using hxa⟩)
  have hTw : TS N tr σ (v'.ext d) (k - 1) := (toF_true_iff hN htok σ _ (k - 1)).1 ⟨β, hβ, sat_ext d hfv hβj⟩
  obtain ⟨-, φ1, hφ1, hs1⟩ := (hiff σ (v'.ext d) (k - 1)).1 hTw
  obtain ⟨φ0, hφ0, hint⟩ := strip_intro (S := S) (N := N) fb hf
  obtain ⟨I', φf, hI', hφf, rfl⟩ := strip_prev hst hφ0
  rw [hI] at hI'; cases hI'
  have hg : formula (S := S) N (Enf.Trigger.make f).filter = formula N f := rfl
  rw [hg, hφf, Option.some.injEq] at hφ1; subst hφ1
  refine ⟨v'.ext d, ?_, hint σ _ k (fun y _ => ext_some _ d _) ⟨hk0, hs1, hτ⟩⟩
  rw [← hv, List.map_map, List.map_map]
  refine List.map_congr_left fun a ha => ?_
  simp only [Function.comp_apply]
  rw [ext_of_some d (by rw [hxs a ha]; exact args_some hv a ha), hxs a ha]

end EnfflashVerified
