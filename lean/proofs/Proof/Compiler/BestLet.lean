/-
  **Lets with only a best-effort trigger** (filter lets whose body does not normalize). When
  such a let occurs, `rebuildNow` makes its trigger again from its replayed body
  (`normalizeTriggerBestChecked`: the guards pulled where they can be, refusing quantified
  triggers), so the trigger has the models of the body (`bestChecked_iff`); the let is compiled
  to a filter whose clause is the trigger's (`stages_let_none`), so where the trigger holds the
  engine has a row (`kept_ftrigger_switch_plus`), and if the let occurs positively its clause is
  exact and its rows are models of the trigger (`kept_ftrigger_switch_minus`).
-/
import Proof.Compiler.Counter
import Proof.Compiler.Normalize

namespace EnfflashVerified
open Draft (Vocabulary Program Item Clause Interpretation Tables REv Eval Interp rows window Col Sign SecKind DKind Term Atom Filter Val EGuard EGuards GArg Label Formula Str
  WorkingSet evalList? Enforcer DB DBOf InDB shown Event repeatUntilUnchanged)
open EnfflashVerified.EfNew (Trace Seq runA proLoop proRange iter)
open Efc

section norm
variable {V : Type} {S : EnfflashCore.Sem V} {N : Names Efc.TVar V}

/-- **`normalizeTriggerBestChecked` keeps the meaning of the trigger.** -/
theorem bestChecked_fold (hN : DomOk N) (ctx : Enf.Ctx) (m : Enf.LetMap) {t : Enf.Trigger} (h : TOk (S := S) N t) :
    ∀ (xs : List Efc.TVar) {t' : Enf.Trigger},
      xs.foldr (fun x o => o.bind fun t =>
        if Enf.hasQuant t.filter || t.guards.any (·.any Enf.hasQuant) then none
        else some ((Enf.pullGuard ctx m x true t).getD t)) (some t) = some t' →
      TOk (S := S) N t' ∧ ∀ (σ : Draft.Str S.voc) w i, TS (S := S) N t' σ w i ↔ TS N t σ w i
  | [], t', hf => by
    simp only [List.foldr_nil, Option.some.injEq] at hf
    subst hf; exact ⟨h, fun _ _ _ => Iff.rfl⟩
  | x :: xs, t', hf => by
    simp only [List.foldr_cons] at hf
    generalize hr : xs.foldr _ (some t) = r at hf
    cases r with
    | none => cases hf
    | some t1 =>
      obtain ⟨hok1, hiff1⟩ := bestChecked_fold hN ctx m h xs hr
      simp only [Option.bind_some] at hf
      by_cases hq : (Enf.hasQuant t1.filter || t1.guards.any (·.any Enf.hasQuant)) = true
      · rw [if_pos hq] at hf; cases hf
      · rw [if_neg hq, Option.some.injEq] at hf
        have hq1 : Enf.hasQuant t1.filter = false := by
          simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hq; exact hq.1
        cases hp : Enf.pullGuard ctx m x true t1 with
        | none => rw [hp] at hf; simp only [Option.getD_none] at hf; subst hf; exact ⟨hok1, hiff1⟩
        | some t2 =>
          rw [hp] at hf; simp only [Option.getD_some] at hf; subst hf
          have k := pullGuard_ok hN hok1 hq1 hp
          exact ⟨k.1, fun σ w i => ⟨fun hs => (hiff1 σ w i).1 (pullGuard_rev hN hok1 hq1 hp σ w i hs),
            fun hs => k.2.2 σ w i ((hiff1 σ w i).2 hs)⟩⟩

theorem bestChecked_iff (hN : DomOk N) {ctx : Enf.Ctx} {m : Enf.LetMap} {vars : Option (List Efc.TVar)}
    {t t' : Enf.Trigger} (h : TOk (S := S) N t) (hn : Enf.normalizeTriggerBestChecked ctx m vars t = some t') :
    TOk (S := S) N t' ∧ ∀ (σ : Draft.Str S.voc) w i, TS (S := S) N t' σ w i ↔ TS N t σ w i :=
  bestChecked_fold hN ctx m h _ hn

end norm

/-- **A let without a switch after `rebuildNow`, when it occurs**: its trigger is made again
    from its replayed body, and it is exact if the let occurs positively. -/
theorem rebuildNow_none {sg : Efc.Sig} {reps : List Enf.NowReplay} {caused suppressed need needMinus needPlus : String → Bool}
    {tl tl' : Enf.TLet} (h : EF.rebuildNow sg reps caused suppressed tl true need needMinus needPlus = .ok tl')
    (hneed : need tl.name = true) (hs : tl.switchPos = none) :
    tl'.name = tl.name ∧ tl'.args = tl.args ∧ tl'.switchPos = none ∧
    caused tl.name = false ∧ suppressed tl.name = false ∧
    ∃ b allowTable held m vars body ft, AMap.find reps tl.name = some ((b, allowTable, held), m, vars, body) ∧
      Enf.normalizeTriggerBestChecked { sg, b, allowTable, held } m vars
        (Enf.Trigger.make (Enf.stripExists body)) = some ft ∧ tl'.filterTrigger = some ft ∧
      (needMinus tl.name = true → EF.filterWeaker false ft.filter = true ∧
        ft.guards.all (·.all EF.exactGuard) = true ∧ EF.switchBinds tl.args ft = true) := by
  unfold EF.rebuildNow at h
  rw [hs] at h
  simp only [hneed, if_true] at h
  cases hc : caused tl.name <;> cases hsu : suppressed tl.name <;>
    simp only [hc, hsu, Bool.or_true, Bool.true_or, if_true, Bool.false_or, Bool.or_false,
      Bool.false_eq_true, if_false] at h
  all_goals try (simp [throw, throwThe, MonadExceptOf.throw] at h; done)
  cases hf : AMap.find reps tl.name with
  | none => rw [hf] at h; simp [throw, throwThe, MonadExceptOf.throw] at h
  | some r =>
    obtain ⟨⟨b, a, hd⟩, m, vars, body⟩ := r
    rw [hf] at h
    simp only at h
    cases hb : Enf.normalizeTriggerBestChecked { sg, b, allowTable := a, held := hd } m vars
        (Enf.Trigger.make (Enf.stripExists body)) with
    | none => rw [hb] at h; simp [throw, throwThe, MonadExceptOf.throw] at h
    | some ft =>
      rw [hb] at h
      simp only at h
      by_cases hx : (needMinus tl.name && !(EF.filterWeaker false ft.filter &&
          ft.guards.all (·.all EF.exactGuard) && EF.switchBinds tl.args ft)) = true
      · rw [if_pos hx] at h; simp [throw, throwThe, MonadExceptOf.throw] at h
      · rw [if_neg hx] at h
        simp only [pure, Except.pure, Except.ok.injEq] at h
        subst h
        refine ⟨rfl, rfl, rfl, rfl, rfl, b, a, hd, m, vars, body, ft, rfl, hb, rfl, fun hm => ?_⟩
        simp only [hm, Bool.true_and, Bool.not_eq_true', Bool.not_eq_false] at hx
        simp only [Bool.and_eq_true, Bool.not_eq_true] at hx
        cases h1 : EF.filterWeaker false ft.filter <;> cases h2 : ft.guards.all (·.all EF.exactGuard) <;>
          cases h3 : EF.switchBinds tl.args ft <;> simp_all

/-- **The item of a let without a switch** in `compileStages`: a filter whose clause is its
    trigger's. -/
theorem stages_let_none {sg : Efc.Sig} {tnf : Efc.Enf.TNFormula} {items : List EF.Item}
    {pc : List (List EF.RuleDef)} {known : List String}
    (hst : EF.compileStages sg tnf = .ok (items, pc, known))
    {x : String} (hmem : x ∈ tnf.letNames) {tl : Enf.TLet} (htl : AMap.find tnf.letMap x = some tl)
    (hname : tl.name = x) (hsw : tl.switchPos = none) :
    ∃ label ft c, tl.filterTrigger = some ft ∧ EF.triggerToClause ft = .ok c ∧
      EF.Item.let_ (EF.LetDef.mk label true (EF.san x)
        (tl.args.map fun (v, t) => (EF.san v.1, t.getD v.2)) c) ∈ items := by
  unfold EF.compileStages at hst
  obtain ⟨lets, hlets, hst⟩ := bind_ok' hst
  obtain ⟨its, hits, hst⟩ := bind_ok' hst
  obtain ⟨_, -, hst⟩ := bind_ok' hst
  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hst
  obtain ⟨rfl, -, -⟩ := hst
  have htlm : tl ∈ lets := mapM_except_mem hlets _ hmem tl (by simp [EF.findLet, htl, pure, Except.pure])
  obtain ⟨c, it, c', hv, hit, -⟩ := compileLets_has_le hits tl htlm
  rw [hsw, hname] at hv
  simp only [EF.compileVariant] at hv
  cases hft : tl.filterTrigger with
  | none => rw [hft] at hv; simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hv
  | some ft =>
    rw [hft] at hv
    simp only [pure, bind, Except.bind, Except.pure] at hv
    cases hc : EF.triggerToClause ft with
    | error e => rw [hc] at hv; cases hv
    | ok cl =>
      rw [hc] at hv
      simp only [Except.pure, Except.ok.injEq, Prod.mk.injEq] at hv
      obtain ⟨rfl, -⟩ := hv
      exact ⟨_, ft, cl, rfl, hc, hit⟩

end EnfflashVerified
