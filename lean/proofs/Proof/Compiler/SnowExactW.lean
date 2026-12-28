/-
  The plus direction of the exact clause of a let (`snowExactTriggerToClause`): where its
  trigger holds, so does its clause, under a valuation that gives the fresh variables the values
  of their terms (`snowExactTriggerToClause_weaker`). Its guards' patterns come from
  `exactPatterns` (`exactPatterns_sem`), the rest from the snow clause of the trigger without
  guards (`snow_nil_weaker`), whose fresh variables come after those of the guards.
-/
import Proof.Compiler.SnowExact
import Proof.Compiler.Snow

namespace EnfflashVerified
open Draft (Vocabulary Program Item Clause Interpretation Tables REv Eval Interp rows window Col Sign SecKind DKind Term Atom Filter Val EGuard EGuards GArg Label Formula Str
  WorkingSet evalList? Enforcer DB DBOf InDB shown Event repeatUntilUnchanged)
open EnfflashVerified.EfNew (Trace Seq runA proLoop proRange iter)
open Efc

variable {V : Type} [Vals V]

variable {S : EnfflashCore.Sem V} {M : EFNames V} {N : Names Efc.TVar V}

/-- The shape of a pattern: an event's arguments (`ArgShape`), or a source variable equal to a
    constant. -/
def GShapeX (lo hi : ℕ) : EF.GP → Prop
  | .event ep => ∀ pa ∈ ep.args, ArgShape lo hi pa
  | .eqConst x _ => ∃ y : Efc.TVar, Apart y ∧ x = EF.san y.1

theorem gshapeX_mono {lo hi lo' hi' : ℕ} (h1 : lo' ≤ lo) (h2 : hi ≤ hi') :
    ∀ {g : EF.GP}, GShapeX lo hi g → GShapeX lo' hi' g
  | .event ep, h => fun pa hpa => by
    have := h pa hpa
    cases pa with
    | var y =>
      rcases this with ⟨x, hx, rfl⟩ | ⟨k, k1, k2, rfl⟩
      · exact .inl ⟨x, hx, rfl⟩
      · exact .inr ⟨k, by omega, by omega, rfl⟩
    | lit _ => trivial
    | wild => exact this.elim
  | .eqConst _ _, h => h

theorem gp_agree (hC : Compat M N) {B : ℕ} (hF : FreshOk M B) {σ : Draft.Str S.voc} {i : ℕ}
    {v w : (S.voc.𝕍 → S.voc.𝔻)} {lo hi lo' hi' : ℕ} (hhi : hi ≤ B) (hhi' : hi' ≤ B)
    (hw : ∀ y, (∀ k, lo' ≤ k → k < hi' → y ≠ M.var (fname k)) → w y = v y) {g : EF.GP}
    (hs : GShapeX lo hi g) (hdis : hi ≤ lo' ∨ hi' ≤ lo) (h : GPHolds M σ v i g) :
    GPHolds M σ w i g := by
  cases g with
  | event ep =>
    obtain ⟨ev, hev, he, hm⟩ := h
    exact ⟨ev, hev, he, forall2_imp_mem (fun pa hpa d h =>
      pamatch_agree hC hF hhi hhi' hw (hs pa hpa) hdis h) hm⟩
  | eqConst x c =>
    obtain ⟨y, hy, rfl⟩ := hs
    simp only [GPHolds] at h ⊢
    rw [hC.var] at h ⊢
    rw [(fresh_agree hC hF hhi' hw).1 y hy]; exact h

theorem guardToPattern_shape {f : Efc.Enf.TF} {q : EF.GP} (h : EF.guardToPattern f = .ok q)
    (hA : ∀ x ∈ Efc.F.allVars f, Apart x) (hnp : ∀ nm args, f.form ≠ .pred nm args) {lo hi : ℕ} :
    GShapeX lo hi q := by
  obtain ⟨g, u⟩ := f
  simp only [EF.guardToPattern] at h
  split at h
  · rename_i nm args hg; exact absurd hg (hnp nm args)
  · rename_i x c hg
    simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
    refine ⟨x, hA x ?_, rfl⟩
    change g = _ at hg; subst hg
    simp [Efc.F.allVars, Efc.Form.allVars, Efc.Term.allVars]
  · cases h

/-- **The patterns of exact guards**: where the guards hold, so do their patterns, under a
    valuation that is `v` but for the fresh variables of `[n, n')`. -/
theorem exactPatterns_sem (hC : Compat M N) {B : ℕ} (hF : FreshOk M B) {σ : Draft.Str S.voc}
    {i : ℕ} :
    ∀ (gs : List Efc.Enf.TF) {v : (S.voc.𝕍 → S.voc.𝔻)} (n n' : ℕ) (gps : List EF.GP) (efs : List EF.FE),
      (EF.exactPatterns gs).run n = .ok ((gps, efs), n') →
      (∀ f ∈ gs, ∃ φ, formula (S := S) N f = some φ ∧ φ.sat σ v i) →
      (∀ f ∈ gs, ∀ x ∈ Efc.F.allVars f, Apart x) → n' ≤ B →
      n ≤ n' ∧ ∃ v' : (S.voc.𝕍 → S.voc.𝔻), (∀ y, (∀ k, n ≤ k → k < n' → y ≠ M.var (fname k)) → v' y = v y) ∧
        (∀ g ∈ gps, GPHolds M σ v' i g ∧ GShapeX n n' g) ∧
        ∀ e ∈ efs, ∃ k t d, e = .cmp (.var (fname k)) .eq (EF.termToEf t) ∧ n ≤ k ∧ k < n' ∧
          Term.eval S.voc v (term (S := S) N t) = d ∧ v' (M.var (fname k)) = d ∧
          ∀ x ∈ Efc.Term.allVars t, Apart x
  | [], v, n, n', gps, efs, h, _, _, _ => by
    simp only [EF.exactPatterns, StateT.run, pure, StateT.pure, Except.pure, Except.ok.injEq,
      Prod.mk.injEq] at h
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
    exact ⟨Nat.le_refl _, v, fun _ _ => rfl, (fun _ h => by cases h), (fun _ h => by cases h)⟩
  | ⟨gf, u⟩ :: gs, v, n, n', gps, efs, h, hgs, hA, hB => by
    have hAt : ∀ f ∈ gs, ∀ x ∈ Efc.F.allVars f, Apart x := fun f hf => hA f (.tail _ hf)
    simp only [EF.exactPatterns, Efc.F.form] at h
    cases gf with
    | pred nm args =>
      obtain ⟨⟨p, ex⟩, n1, h1, h⟩ := cm_bind h
      obtain ⟨⟨ps', exs'⟩, n2, h3, h4⟩ := cm_bind h
      obtain ⟨he4, hn2⟩ := cm_pure h4
      subst n2
      simp only [Prod.mk.injEq] at he4
      obtain ⟨rfl, rfl⟩ := he4
      simp only [EF.predicateToEventPattern] at h1
      obtain ⟨⟨pas, exs⟩, n3, h5, h6⟩ := cm_bind h1
      obtain ⟨he6, hn3⟩ := cm_pure h6
      subst n3
      simp only [Prod.mk.injEq] at he6
      obtain ⟨rfl, rfl⟩ := he6
      obtain ⟨ψ, hψ, hψs⟩ := hgs _ (.head _)
      simp only [formula, form, Option.some.injEq] at hψ; subst hψ
      have hAa : ∀ x ∈ Efc.Term.allVarsL args, Apart x := fun x hx =>
        hA _ (.head _) x (by simpa [Efc.F.allVars, Efc.Form.allVars] using hx)
      obtain ⟨hle2, v1, hv1, hg1, hx1⟩ :=
        exactPatterns_sem hC hF gs n1 n' ps' exs' h3 (fun f hf => hgs f (.tail _ hf)) hAt hB
      have hds1 : (terms (S := S) N args).map (Term.eval S.voc v1) =
          (terms (S := S) N args).map (Term.eval S.voc v) :=
        terms_agree_apart (fresh_agree hC hF hB hv1).1 args hAa
      obtain ⟨hle1, v', hv', hm, hsh, hx⟩ :=
        eventArgs_sem hC hF args n n1 pas exs _ h5 hds1 hAa (by omega)
      have hv'n := fresh_agree hC hF (by omega) hv'
      refine ⟨by omega, v', fun y hy => ?_, fun g hg => ?_, fun e he => ?_⟩
      · rw [hv' y (fun k h1 h2 => hy k h1 (by omega)), hv1 y (fun k h1 h2 => hy k (by omega) h2)]
      · rcases List.mem_cons.1 hg with rfl | hg
        · refine ⟨⟨_, hψs, (hC.rel nm).symm, hm⟩,
            gshapeX_mono (Nat.le_refl _) (by omega) (g := .event _) fun pa hpa => hsh pa hpa⟩
        · obtain ⟨hgh, hgs'⟩ := hg1 g hg
          exact ⟨gp_agree hC hF hB (by omega) hv' hgs' (.inr (Nat.le_refl _)) hgh,
            gshapeX_mono (by omega) (Nat.le_refl _) hgs'⟩
      · rcases List.mem_append.1 he with he | he
        · obtain ⟨k, t, d, rfl, h1, h2, h3, h4, h5⟩ := hx e he
          refine ⟨k, t, d, rfl, h1, by omega, ?_, h4, h5⟩
          rw [← term_agree_apart (fresh_agree hC hF hB hv1).1 t h5]; exact h3
        · obtain ⟨k, t, d, rfl, h1, h2, h3, h4, h5⟩ := hx1 e he
          refine ⟨k, t, d, rfl, by omega, h2, h3, ?_, h5⟩
          rw [hv'n.2 k (by omega) (.inr h1)]; exact h4
    | _ =>
      obtain ⟨q, n0, h5, h6⟩ := cm_bind h
      obtain ⟨hq', rfl⟩ := cm_lift h5
      obtain ⟨y, n1, h7, h8⟩ := cm_bind h6
      obtain ⟨rfl, rfl⟩ := cm_pure h7
      obtain ⟨⟨ps', exs'⟩, n2, h3, h4⟩ := cm_bind h8
      obtain ⟨he4, hn2⟩ := cm_pure h4
      subst n2
      simp only [Prod.mk.injEq] at he4
      obtain ⟨rfl, rfl⟩ := he4
      obtain ⟨hle, v1, hv1, hg1, hx1⟩ :=
        exactPatterns_sem hC hF gs n0 n' ps' exs' h3 (fun f hf => hgs f (.tail _ hf)) hAt hB
      obtain ⟨ψ, hψ, hψs⟩ := hgs _ (.head _)
      have hq := guard_pattern (S := S) (M := M) hC hq' hψ hψs
      have hsq : ∀ lo hi, GShapeX lo hi q := fun lo hi =>
        guardToPattern_shape hq' (hA _ (.head _)) (fun nm args h => by cases h)
      refine ⟨hle, v1, hv1, fun g hg => ?_, fun e he => ?_⟩
      · rcases List.mem_cons.1 hg with rfl | hg
        · exact ⟨gp_agree hC hF (by omega : n0 ≤ B) hB hv1 (hsq n0 n0) (.inl (Nat.le_refl _)) hq, hsq _ _⟩
        · exact hg1 g hg
      · simpa using hx1 e (by simpa using he)

/-- **The snow clause of a trigger without guards**, with the valuation's agreement and the
    patterns' shapes. -/
theorem snow_nil_weaker (hC : Compat M N) {σ : Draft.Str S.voc} (hσ : CmpOk M N σ)
    {B : ℕ} (hF : FreshOk M B) {sg : Efc.Sig} {letMap : Efc.AMap Efc.Enf.TLet} {t : Efc.Enf.Trigger}
    (hg0 : t.guards = [])
    {n n' : ℕ} {c : EF.EClause} (h : (EF.snowTriggerToClause sg letMap t).run n = .ok (c, n'))
    (hB : n' ≤ B) (v : (S.voc.𝕍 → S.voc.𝔻)) (i : ℕ) {φ : UFormula S.voc} (hφ : formula N t.filter = some φ)
    (hsφ : φ.sat σ v i) :
    n ≤ n' ∧ ∃ v' : (S.voc.𝕍 → S.voc.𝔻), (∀ y, (∀ k, n ≤ k → k < n' → y ≠ M.var (fname k)) → v' y = v y) ∧
      (∀ g ∈ c.patterns, ∀ p ∈ g, GPHolds M σ v' i p ∧ GShapeX n n' p) ∧ (feF M c.filter).sat σ v' i := by
  have hcs := flatten_sat t.filter hφ hsφ
  simp only [EF.snowTriggerToClause] at h
  split at h
  · simp [StateT.run, throw, throwThe, MonadExceptOf.throw, bind, StateT.bind, StateT.lift,
      Except.bind] at h
  rename_i hfa
  have hA : ∀ f ∈ t.filter :: t.guards.flatten, ∀ x ∈ Efc.F.allVars f, Apart x := by
    intro f hf x hx
    simp only [Bool.not_eq_true', Bool.not_eq_false, EF.freshApart, List.all_eq_true,
      List.mem_flatMap] at hfa
    exact apart_of_check (by simpa using hfa x ⟨f, hf, hx⟩)
  have hAc : ∀ g ∈ EF.flattenConj t.filter, ∀ x ∈ Efc.F.allVars g, Apart x := fun g hg x hx =>
    hA t.filter (.head _) x (flatten_vars t.filter g hg x hx)
  simp only [StateT.run, bind, StateT.bind, pure, StateT.pure, Except.bind,
    Except.pure] at h
  have hd : EF.decompose t.guards = .ok [] := by rw [hg0]; rfl
  simp only [hd, liftM, monadLift, MonadLift.monadLift, StateT.lift, bind, Except.bind, pure,
    Except.pure] at h
  split at h
  · cases h
  rename_i r hep
  obtain ⟨⟨evps, extraFs⟩, n1⟩ := r
  split at h
  · simp only [throw, throwThe, MonadExceptOf.throw, StateT.bind, StateT.lift, bind, Except.bind] at h
    cases h
  rename_i hw
  simp only [Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  simp only [Bool.not_eq_true', Bool.not_eq_false] at hw
  -- the event conjuncts
  have hevh : ∀ f ∈ EF.flattenConj t.filter, EvHolds (N := N) σ v i f := by
    intro f hf nm args u rfl
    obtain ⟨ψ, hψ, hψs⟩ := hcs _ hf
    simp only [formula, form, Option.some.injEq] at hψ; subst hψ
    exact hψs
  obtain ⟨hle, v', hv', hgps, hext⟩ := eventPatterns_sem hC hF _ n n' evps extraFs hep
    (fun f hf => hevh f (List.mem_filter.1 hf).1) (fun f hf => hAc f (List.mem_filter.1 hf).1) hB
  have hvN := (fresh_agree hC hF hB hv').1
  refine ⟨hle, v', hv', ?_, ?_⟩
  · intro g hg p hp
    have hp' : p ∈ evps := by
      cases evps with
      | nil => simp at hg
      | cons e es =>
        simp only [List.mem_singleton] at hg; subst hg; exact hp
    obtain ⟨h1, h2⟩ := hgps p hp'
    refine ⟨h1, ?_⟩
    cases p with
    | event ep => exact h2
    | eqConst _ _ => exact h2.elim
  · obtain ⟨φr, hφr, hsr⟩ := rebuild_sat (S := S) (N := N) _
      (fun g hg => hcs g (List.mem_filter.1 hg).1)
    have hsr' := (formula_congr_all hφr σ i (fun x hx => by
      obtain ⟨g, hg, hxg⟩ := rebuild_vars _ hx
      exact (hvN x (hAc g (List.mem_filter.1 hg).1 x hxg)).symm)).1 hsr
    have hf0 := filterOf_weaker hC hσ (by simpa using hw) hφr v' i hsr'
    unfold EF.mergeFilters
    refine mergeFilters_sat extraFs _ hf0 fun e he => ?_
    obtain ⟨k, t', d, rfl, _, _, h3, h4, h5⟩ := hext e he
    simp only [feF, teT, teT_term hC]
    rw [hσ.eqT]
    simp only [Term.eval]
    rw [h4, term_agree_apart hvN t' h5, h3]

/-- **A let trigger implies its exact clause**, under a valuation that is the trigger's but for
    the fresh variables of the clause. -/
theorem snowExactTriggerToClause_weaker (hC : Compat M N) {σ : Draft.Str S.voc}
    (hσ : CmpOk M N σ) {B : ℕ} (hF : FreshOk M B) {sg : Efc.Sig} {letMap : Efc.AMap Efc.Enf.TLet}
    {t : Efc.Enf.Trigger} {n n' : ℕ} {c : EF.EClause}
    (h : (EF.snowExactTriggerToClause sg letMap t).run n = .ok (c, n'))
    (hB : n' ≤ B) (v : (S.voc.𝕍 → S.voc.𝔻)) (i : ℕ) (hs : THolds N σ v i t) :
    ∃ v' : (S.voc.𝕍 → S.voc.𝔻), (∀ x, Apart x → v' (N.var x) = v (N.var x)) ∧ EHolds M σ v' i c := by
  obtain ⟨hg, φ, hφ, hsφ⟩ := hs
  unfold EF.snowExactTriggerToClause at h
  split at h
  · rename_i gs hgs
    by_cases hfa : EF.freshApart t = true
    swap
    · simp only [hfa, Bool.not_false, if_true] at h
      simp [StateT.run, throw, throwThe, MonadExceptOf.throw, StateT.lift, StateT.bind, bind,
        Except.bind] at h
    simp only [hfa, Bool.not_true, Bool.false_eq_true, if_false] at h
    obtain ⟨_, n0, h0, h⟩ := cm_bind h
    obtain ⟨-, rfl⟩ := cm_pure h0
    obtain ⟨⟨gps, gex⟩, n1, h1, h⟩ := cm_bind h
    obtain ⟨c0, n2, h2, h⟩ := cm_bind h
    obtain ⟨rfl, rfl⟩ := cm_pure h
    have hA : ∀ f ∈ t.filter :: t.guards.flatten, ∀ x ∈ Efc.F.allVars f, Apart x := by
      intro f hf x hx
      simp only [EF.freshApart, List.all_eq_true, List.mem_flatMap] at hfa
      exact apart_of_check (by simpa using hfa x ⟨f, hf, hx⟩)
    have hAg : ∀ f ∈ gs, ∀ x ∈ Efc.F.allVars f, Apart x := fun f hf =>
      hA f (.tail _ (List.mem_flatten.2 ⟨gs, by rw [hgs]; exact .head _, hf⟩))
    have hAf : ∀ x ∈ Efc.F.allVars t.filter, Apart x := hA t.filter (.head _)
    -- the guards hold
    have hgh : ∀ f ∈ gs, ∃ φ, formula (S := S) N f = some φ ∧ φ.sat σ v i := by
      rcases hg with hg | ⟨g, hg, hall⟩
      · rw [hgs] at hg; cases hg
      · rw [hgs] at hg; simp only [List.mem_singleton] at hg; subst hg; exact hall
    -- the bound on the guards' fresh variables
    obtain ⟨h12, -⟩ := snow_nil_weaker (t := { t with guards := [] }) hC hσ hF rfl h2 hB v i hφ hsφ
    obtain ⟨h01, v1, hv1, hg1, hx1⟩ := exactPatterns_sem hC hF gs n n1 gps gex h1 hgh hAg (by omega)
    have hv1N := (fresh_agree hC hF (by omega) hv1).1
    have hsφ1 : φ.sat σ v1 i :=
      (formula_congr_all hφ σ i (fun x hx => (hv1N x (hAf x hx)).symm)).1 hsφ
    obtain ⟨-, v2, hv2, hp2, hf2⟩ :=
      snow_nil_weaker (t := { t with guards := [] }) hC hσ hF rfl h2 hB v1 i hφ hsφ1
    have hv2n := fresh_agree hC hF hB hv2
    refine ⟨v2, fun x hx => (hv2n.1 x hx).trans (hv1N x hx), .inr ⟨_, .head _, fun q hq => ?_⟩, ?_⟩
    · rcases List.mem_append.1 hq with hq | hq
      · obtain ⟨hh, hs⟩ := hg1 q hq
        exact gp_agree hC hF (by omega) hB hv2 hs (.inl (Nat.le_refl _)) hh
      · obtain ⟨b, hb, hqb⟩ := List.mem_flatten.1 hq
        exact (hp2 b hb q hqb).1
    · unfold EF.mergeFilters
      refine mergeFilters_sat gex _ hf2 fun e he => ?_
      obtain ⟨k, t', d, rfl, k1, k2, h3, h4, h5⟩ := hx1 e he
      simp only [feF, teT, teT_term hC]
      rw [hσ.eqT]
      simp only [Term.eval]
      rw [hv2n.2 k (by omega) (.inl k2), h4, term_agree_apart (fun x hx => (hv2n.1 x hx).trans (hv1N x hx)) t' h5, h3]
  · simp [StateT.run, throw, throwThe, MonadExceptOf.throw, StateT.lift, bind,
      Except.bind] at h

/-- The clause of a `.now` let that is not forced to be a filter: its exact clause or its snow
    clause. -/
def snowC (sg : Efc.Sig) (letMap : Efc.AMap Efc.Enf.TLet) (ex : Bool) (t : Efc.Enf.Trigger) :
    EF.CM EF.EClause :=
  if ex then EF.snowExactTriggerToClause sg letMap t else EF.snowTriggerToClause sg letMap t

/-- **A let trigger implies its clause.** -/
theorem snowC_weaker (hC : Compat M N) {σ : Draft.Str S.voc} (hσ : CmpOk M N σ)
    {B : ℕ} (hF : FreshOk M B) {sg : Efc.Sig} {letMap : Efc.AMap Efc.Enf.TLet} {ex : Bool}
    {t : Efc.Enf.Trigger} {n n' : ℕ} {c : EF.EClause} (h : (snowC sg letMap ex t).run n = .ok (c, n'))
    (hB : n' ≤ B) (v : (S.voc.𝕍 → S.voc.𝔻)) (i : ℕ) (hs : THolds N σ v i t) :
    ∃ v' : (S.voc.𝕍 → S.voc.𝔻), (∀ x, Apart x → v' (N.var x) = v (N.var x)) ∧ EHolds M σ v' i c := by
  cases ex
  · exact snowTriggerToClause_weaker hC hσ hF h hB v i hs
  · exact snowExactTriggerToClause_weaker hC hσ hF h hB v i hs

/-- **A let clause implies its trigger**, if its filter is exact and its guards are or the
    clause is exact. -/
theorem snowC_exact (hC : Compat M N) {σ : Draft.Str S.voc} (hσ : CmpOk M N σ)
    {sg : Efc.Sig} {letMap : Efc.AMap Efc.Enf.TLet} {ex : Bool}
    {t : Efc.Enf.Trigger} {n n' : ℕ} {c : EF.EClause} (h : (snowC sg letMap ex t).run n = .ok (c, n'))
    (hwf : EF.filterWeaker false t.filter = true)
    (hex : t.guards.all (·.all EF.exactGuard) = true ∨ ex = true)
    {φ : UFormula S.voc} (hφ : formula N t.filter = some φ) (w : (S.voc.𝕍 → S.voc.𝔻)) (i : ℕ)
    (hs : EHolds M σ w i c) : THolds N σ w i t := by
  cases ex
  · exact snowTriggerToClause_exact hC hσ h hwf (hex.resolve_right (by simp)) hφ w i hs
  · exact snowExactTriggerToClause_exact hC hσ h hwf hφ hs

end EnfflashVerified
