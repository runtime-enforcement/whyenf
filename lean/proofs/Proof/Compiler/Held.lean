/-
  C2, held tables: their add clause (`exactTriggerToClause`) holds only where their trigger
  does (`exactTriggerToClause_exact`): an argument of a guard that is neither a variable nor a
  constant is a fresh variable that the filter makes equal to it.
-/
import Proof.Compiler.Agg
import Proof.Compiler.LoadProg

namespace EnfflashVerified
open Draft (Vocabulary Program Item Clause Interpretation Tables REv Eval Interp rows window Col Sign SecKind DKind Term Atom Filter Val EGuard EGuards GArg Label Formula Str
  WorkingSet evalList? Enforcer DB DBOf InDB shown Event repeatUntilUnchanged)
open EnfflashVerified.EfNew (Trace Seq runA proLoop proRange iter)
open Efc LoadProof

variable {V : Type} [Vals V]

variable {S : EnfflashCore.Sem V} {M : EFNames V} {N : Names Efc.TVar V}
  {σ : Draft.Str S.voc} {v : (S.voc.𝕍 → S.voc.𝔻)} {i : ℕ}

theorem mergeFilters_rev :
    ∀ (rest : List EF.FE) (f : EF.FE), (feF M (rest.foldl EF.FE.and f)).sat σ v i →
      (feF M f).sat σ v i ∧ ∀ e ∈ rest, (feF M e).sat σ v i
  | [], f, h => ⟨h, fun _ h => by cases h⟩
  | e :: rest, f, h => by
    obtain ⟨⟨hf, he⟩, hr⟩ := mergeFilters_rev rest (.and f e) h
    exact ⟨hf, fun e' h' => by
      rcases List.mem_cons.1 h' with rfl | h'
      · exact he
      · exact hr e' h'⟩

/-- **The fresh variables of event arguments and their equalities give back the terms.** -/
theorem eventArgs_rev (hC : Compat M N) (hσ : CmpOk M N σ) :
    ∀ (args : List Efc.Enf.TT) (n n' : ℕ) (pas : List EF.PA) (exs : List EF.FE) (ds : List V),
      (EF.eventArgs args).run n = .ok ((pas, exs), n') → List.Forall₂ (PAMatch M v) pas ds →
      (∀ e ∈ exs, (feF M e).sat σ v i) → (terms (S := S) N args).map (Term.eval S.voc v) = ds
  | [], n, n', pas, exs, ds, h, hm, _ => by
    simp only [EF.eventArgs, StateT.run, pure, StateT.pure, Except.pure, Except.ok.injEq,
      Prod.mk.injEq] at h
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
    cases hm; rfl
  | t :: ts, n, n', pas, exs, ds, h, hm, hex => by
    cases t with
    | var x =>
      simp only [EF.eventArgs, StateT.run, bind, StateT.bind, pure, StateT.pure, Except.bind,
        Except.pure] at h
      cases hr : EF.eventArgs ts n with
      | error e => rw [hr] at h; cases h
      | ok r =>
        obtain ⟨⟨pas', exs'⟩, n''⟩ := r
        rw [hr] at h
        simp only [Except.ok.injEq, Prod.mk.injEq, List.nil_append] at h
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
        cases hm with
        | cons hd hm' =>
          rename_i d ds'
          simp only [PAMatch, hC.var] at hd
          simp only [terms, List.map_cons, eventArgs_rev hC hσ ts n n'' pas' exs' ds' hr hm' hex,
            term, Term.eval, hd]
    | const c =>
      simp only [EF.eventArgs, StateT.run, bind, StateT.bind, pure, StateT.pure, Except.bind,
        Except.pure] at h
      cases hr : EF.eventArgs ts n with
      | error e => rw [hr] at h; cases h
      | ok r =>
        obtain ⟨⟨pas', exs'⟩, n''⟩ := r
        rw [hr] at h
        simp only [Except.ok.injEq, Prod.mk.injEq, List.nil_append] at h
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
        cases hm with
        | cons hd hm' =>
          rename_i d ds'
          simp only [PAMatch, hC.val] at hd
          simp only [terms, List.map_cons, eventArgs_rev hC hσ ts n n'' pas' exs' ds' hr hm' hex,
            term, Term.eval, hd]; rfl
    | app f us =>
      simp only [EF.eventArgs, EF.freshVar, StateT.run, bind, StateT.bind, pure, StateT.pure,
        Except.bind, Except.pure, get, set, getThe, MonadStateOf.get, StateT.get, MonadStateOf.set,
        StateT.set] at h
      cases hr : EF.eventArgs ts (n + 1) with
      | error e => rw [hr] at h; cases h
      | ok r =>
        obtain ⟨⟨pas', exs'⟩, n''⟩ := r
        rw [hr] at h
        simp only [Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
        cases hm with
        | cons hd hm' =>
          rename_i d ds'
          have he := hex _ (.head _)
          simp only [feF, teT] at he
          have h12 := (hσ.eqT _ _ v i).1 he
          rw [teT_term hC] at h12
          simp only [PAMatch] at hd
          simp only [Term.eval] at h12
          rw [hd] at h12
          simp only [terms, List.map_cons,
            eventArgs_rev hC hσ ts (n + 1) n'' pas' exs' ds' hr hm' (fun e h => hex e (.tail _ h)),
            ← h12]

theorem cm_bind {α β : Type} {m : EF.CM α} {f : α → EF.CM β} {n n' : ℕ} {b : β}
    (h : (m >>= f).run n = .ok (b, n')) : ∃ a n1, m.run n = .ok (a, n1) ∧ (f a).run n1 = .ok (b, n') := by
  simp only [StateT.run, bind, StateT.bind] at h ⊢
  cases hm : m n with
  | error e => rw [hm] at h; cases h
  | ok r => rw [hm] at h; exact ⟨r.1, r.2, rfl, h⟩

theorem cm_pure {α : Type} {a b : α} {n n' : ℕ} (h : (pure a : EF.CM α).run n = .ok (b, n')) :
    a = b ∧ n = n' := by
  simp only [StateT.run, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  exact h

theorem cm_lift {α : Type} {e : Except String α} {a : α} {n n' : ℕ}
    (h : (StateT.lift e : EF.CM α).run n = .ok (a, n')) : e = .ok a ∧ n' = n := by
  simp only [StateT.run, StateT.lift, bind, Except.bind] at h
  cases e with
  | error _ => cases h
  | ok x =>
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    exact ⟨by rw [h.1], h.2.symm⟩

theorem shape_rev {m : EF.CM (EF.GP × List EF.FE)} {gs : List Efc.Enf.TF} {n n' : ℕ}
    {ps : List EF.GP} {exs : List EF.FE}
    (h : (do let y ← m; let d ← EF.exactPatterns gs; pure (y.1 :: d.1, y.2 ++ d.2)).run n =
      .ok ((ps, exs), n')) :
    ∃ p ex n1 ps' exs' n2, m.run n = .ok ((p, ex), n1) ∧
      (EF.exactPatterns gs).run n1 = .ok ((ps', exs'), n2) ∧ ps = p :: ps' ∧ exs = ex ++ exs' := by
  obtain ⟨⟨p, ex⟩, n1, h1, h2⟩ := cm_bind h
  obtain ⟨⟨ps', exs'⟩, n2, h3, h4⟩ := cm_bind h2
  obtain ⟨he4, -⟩ := cm_pure h4
  simp only [Prod.mk.injEq] at he4
  exact ⟨p, ex, n1, ps', exs', n2, h1, h3, he4.1.symm, he4.2.symm⟩

theorem exactPatterns_rev (hC : Compat M N) (hσ : CmpOk M N σ) :
    ∀ (gs : List Efc.Enf.TF) (n n' : ℕ) (ps : List EF.GP) (exs : List EF.FE),
      (EF.exactPatterns gs).run n = .ok ((ps, exs), n') → (∀ p ∈ ps, GPHolds M σ v i p) →
      (∀ e ∈ exs, (feF M e).sat σ v i) →
      ∀ f ∈ gs, ∃ φ, formula (S := S) N f = some φ ∧ φ.sat σ v i
  | [], _, _, _, _, _, _, _, f, hf => by cases hf
  | ⟨gf, u⟩ :: gs, n, n', ps, exs, h, hp, he, f, hf => by
    simp only [EF.exactPatterns, Efc.F.form] at h
    -- the first guard: its pattern and equalities, then the others
    have key : ∃ p ex n1 ps' exs' n2,
        (EF.exactPatterns gs).run n1 = .ok ((ps', exs'), n2) ∧ ps = p :: ps' ∧ exs = ex ++ exs' ∧
        ((∀ q ∈ [p], GPHolds M σ v i q) → (∀ e ∈ ex, (feF M e).sat σ v i) →
          ∃ φ, formula (S := S) N ⟨gf, u⟩ = some φ ∧ φ.sat σ v i) := by
      cases gf with
      | pred nm args =>
        obtain ⟨p, ex, n1, ps', exs', n2, h1, h3, rfl, rfl⟩ := shape_rev h
        refine ⟨p, ex, n1, ps', exs', n2, h3, rfl, rfl, fun hq hex => ?_⟩
        simp only [EF.predicateToEventPattern] at h1
        obtain ⟨⟨pargs, extra⟩, n3, h5, h6⟩ := cm_bind h1
        obtain ⟨he6, -⟩ := cm_pure h6
        simp only [Prod.mk.injEq] at he6
        obtain ⟨rfl, rfl⟩ := he6
        obtain ⟨⟨e, ds⟩, hev, he', hm⟩ := hq _ (.head _)
        simp only at he' hm
        refine ⟨_, rfl, ?_⟩
        show (_, _) ∈ σ.D i
        rw [eventArgs_rev hC hσ args n n3 pargs _ ds h5 hm hex, ← hC.rel nm, ← he']; exact hev
      | _ =>
        simp only at h
        obtain ⟨q, n0, h5, h6⟩ := cm_bind h
        obtain ⟨hq', rfl⟩ := cm_lift h5
        obtain ⟨y, n1, h7, h8⟩ := cm_bind h6
        obtain ⟨rfl, rfl⟩ := cm_pure h7
        obtain ⟨⟨ps', exs'⟩, n2, h3, h4⟩ := cm_bind h8
        obtain ⟨he4, -⟩ := cm_pure h4
        simp only [Prod.mk.injEq] at he4
        obtain ⟨rfl, rfl⟩ := he4
        exact ⟨q, [], n0, ps', exs', n2, h3, rfl, rfl, fun hq _ =>
          pattern_guard hC hq' (by simp [EF.exactGuard, Efc.F.form]) (hq _ (.head _))⟩
    obtain ⟨p, ex, n1, ps', exs', n2, h3, rfl, rfl, hfirst⟩ := key
    rcases List.mem_cons.1 hf with rfl | hf
    · exact hfirst (fun q hq => hp q (by rcases List.mem_singleton.1 hq with rfl; exact .head _))
        (fun e h => he e (List.mem_append.2 (.inl h)))
    · exact exactPatterns_rev hC hσ gs n1 n2 ps' exs' h3 (fun q hq => hp q (.tail _ hq))
        (fun e h => he e (List.mem_append.2 (.inr h))) f hf

/-- **The clause of a held table holds only where its trigger does.** -/
theorem exactTriggerToClause_exact (hC : Compat M N) (hσ : CmpOk M N σ) {t : Efc.Enf.Trigger}
    {c : EF.EClause} {n n' : ℕ} (h : (EF.exactTriggerToClause t).run n = .ok (c, n'))
    (hwf : EF.filterWeaker false t.filter = true) {φ : UFormula S.voc}
    (hφ : formula N t.filter = some φ) (hs : EHolds M σ v i c) : THolds N σ v i t := by
  unfold EF.exactTriggerToClause at h
  by_cases hfa : EF.freshApart t = true
  swap
  · simp only [hfa, Bool.not_false, if_true] at h
    simp [StateT.run, throw, throwThe, MonadExceptOf.throw, StateT.lift, StateT.bind, bind,
      Except.bind] at h
  simp only [hfa, Bool.not_true, Bool.false_eq_true, if_false] at h
  obtain ⟨_, _, h0, h⟩ := cm_bind h
  simp only [StateT.run, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h0
  obtain ⟨-, rfl⟩ := h0
  split at h
  · rename_i gs hg
    cases hw : EF.filterWeaker true t.filter with
    | false =>
      simp only [hw, Bool.not_false, if_true] at h
      simp [StateT.run, throw, throwThe, MonadExceptOf.throw, StateT.lift, StateT.bind, bind, Except.bind] at h
    | true =>
      simp only [hw, Bool.not_true] at h
      obtain ⟨u, n0, h0, h1⟩ := cm_bind h
      obtain ⟨⟨pats, extras⟩, n2, h3, h4⟩ := cm_bind h1
      obtain ⟨rfl, -⟩ := cm_pure h4
      obtain ⟨hpat, hfil⟩ := hs
      obtain ⟨hf, hex⟩ := mergeFilters_rev extras (EF.filterOf t.filter) hfil
      have hu : n0 = n := by
        simp only [StateT.run, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h0
        exact h0.2.symm
      subst hu
      refine ⟨.inr ⟨gs, by rw [hg]; exact .head _, ?_⟩, φ, hφ, filterOf_stronger hC hσ hwf hφ v i hf⟩
      rcases hpat with hnil | ⟨g, hgm, hgh⟩
      · cases hnil
      · rcases List.mem_singleton.1 hgm with rfl
        exact exactPatterns_rev hC hσ gs _ n2 _ extras h3 hgh hex
  · rename_i hg
    cases he : t.guards.all (·.all EF.exactGuard) with
    | false =>
      simp only [he, Bool.not_false, if_true] at h
      simp [StateT.run, throw, throwThe, MonadExceptOf.throw, StateT.lift, StateT.bind, bind, Except.bind] at h
    | true =>
      simp only [he, Bool.not_true] at h
      obtain ⟨u, n0, h0, h1⟩ := cm_bind h
      obtain ⟨hl, -⟩ := cm_lift h1
      exact triggerToClause_exact hC hσ hl hwf he hφ v i hs

/-- **A loaded clause that holds gives its `.ef` clause.** -/
theorem loaded_eholds {σP σC : Draft.Str S.voc} {c : EF.EClause}
    {ec : enfflash_core.eval.Clause V} {fr : Nat} (hL : Loaded M σP σC c ec fr) {w : (S.voc.𝕍 → S.voc.𝔻)} {j : ℕ}
    (hs : (Mean.clauseF (clauseBack S ec)).sat σC w j) : EHolds M σP w j c := by
  obtain ⟨params, reads, rs, s, t', sf, cc, hrun, hok, hle, _, hA, hR, hl, _⟩ := hL
  obtain ⟨_, hg, hf⟩ := clause_is hrun hok hle
  exact guardFilterVariables_stronger M params (eholds_reord_rev hR hg hf (clause_sem_rev hA hg hf hl hs))

theorem addGuard_rev {g : EF.GP} {c : EF.EClause} (h : EHolds M σ v i (EF.addGuard g c)) :
    EHolds M σ v i c := by
  obtain ⟨hp, hf⟩ := h
  refine ⟨?_, hf⟩
  cases hc : c.patterns with
  | nil => exact .inl rfl
  | cons k ks =>
    simp only [EF.addGuard, hc] at hp
    rcases hp with hp | ⟨g', hg', hall⟩
    · cases hp
    · obtain ⟨k', hk', rfl⟩ := List.mem_map.1 hg'
      exact .inr ⟨k', hk', fun q hq => hall q (List.mem_append.2 (.inl hq))⟩

/-- **A row of a held table comes from its trigger**: where the formula of the add clause
    (`letF`, the rows the table adds, `table_meaning`) holds, the trigger held under a
    valuation that agrees on the columns. -/
theorem held_row (hC : Compat M N) {σP σC : Draft.Str S.voc} (hσ : CmpOk M N σP)
    {t : Efc.Enf.Trigger} {c : EF.EClause} {n n' : ℕ}
    (h : (EF.exactTriggerToClause t).run n = .ok (c, n'))
    (hwf : EF.filterWeaker false t.filter = true) {φ : UFormula S.voc}
    (hφ : formula N t.filter = some φ) (marked : Bool)
    {ec : enfflash_core.eval.Clause V} {fr : Nat}
    (hL : Loaded M σP σC (if marked then EF.addGuard (EF.outTp "_held") c else c) ec fr)
    {xs : List Aeneas.Std.U32} {v : (S.voc.𝕍 → S.voc.𝔻)} {j : ℕ} (hs : (Mean.letF (clauseBack S ec) xs).sat σC v j) :
    ∃ w : (S.voc.𝕍 → S.voc.𝔻), (∀ x ∈ xs, w x = v x) ∧ THolds N σP w j t := by
  obtain ⟨w, hw, hc⟩ := Mean.letF_clauseF hs
  have he := loaded_eholds hL hc
  have he' : EHolds M σP w j c := by
    cases marked
    · exact he
    · exact addGuard_rev he
  exact ⟨w, hw, exactTriggerToClause_exact hC hσ h hwf hφ he'⟩

/-- **A filter let compiled from its trigger** (a let without a switch) holds its rows. -/
theorem trigger_filter_row (hC : Compat M N) {σP σC : Draft.Str S.voc} (hσ : CmpOk M N σP)
    {t : Efc.Enf.Trigger} {c : EF.EClause} (ht : EF.triggerToClause t = .ok c)
    {ec : enfflash_core.eval.Clause V} {fr : Nat} (hL : Loaded M σP σC c ec fr)
    {xs : List Aeneas.Std.U32} (hb : Mean.FBinds (clauseBack S ec) xs) (hcols : ∀ y ∈ xs, y.val < fr)
    {v : (S.voc.𝕍 → S.voc.𝔻)} {j : ℕ} (hs : THolds N σP v j t) :
    (Mean.letF (clauseBack S ec) xs).sat σC v j := by
  obtain ⟨params, reads, rs, s, t', sf, cc, hrun, hok, hle, hoksf, hA, hR, hlift, hfr⟩ := hL
  obtain ⟨v', hv', hc⟩ := trigger_loaded hC hσ ht hrun hok hle hoksf hA hR hlift hs
  exact Mean.clauseF_letF_fbinds hb hc fun y hy => hv' y (by rw [hfr]; exact hcols y hy)

/-- **A clause of the loaded program is `Loaded`** against the final state `sf` of the loader. -/
theorem loadedIn_loaded {s0 sf : Load.St} (hs0 : Ok s0) (hsf : Ok sf) (hA : Agree M sf)
    {σP σC : Draft.Str S.voc} (hR : Reord M sf.orders σP σC) {c : EF.EClause}
    {params : List String} {cc : Core.Clause} (h : LoadedIn s0 sf c params cc)
    {ec : enfflash_core.eval.Clause V} (hl : liftClause cc = some ec) :
    ∃ params' reads rs s t', Runs (Load.clause c params' reads) s (cc, rs) t' ∧ Ok s ∧ Le t' sf ∧
      Ok sf ∧ Agree M sf ∧ Reord M s.orders σP σC ∧ liftClause cc = some ec := by
  obtain ⟨reads, rs, s1, t1, hr, h1, h2⟩ := h
  obtain ⟨-, hok1, ho1⟩ := h1 hs0
  obtain ⟨-, hokt, hot⟩ := clause_step hr hok1
  obtain ⟨hle, -, ho2⟩ := h2 hokt
  refine ⟨params, reads, rs, s1, t1, hr, hok1, hle, hsf, hA, ?_, hl⟩
  rw [show s1.orders = sf.orders by rw [ho2, hot]]
  exact hR

theorem loadedIn_Loaded {s0 sf : Load.St} (hs0 : Ok s0) (hsf : Ok sf) (hA : Agree M sf)
    {σP σC : Draft.Str S.voc} (hR : Reord M sf.orders σP σC) {c : EF.EClause}
    {params : List String} {cc : Core.Clause} (h : LoadedIn s0 sf c params cc)
    {ec : enfflash_core.eval.Clause V} (hl : liftClause cc = some ec) : Loaded M σP σC c ec sf.fresh := by
  obtain ⟨params', reads, rs, s, t', hr, hok, hle, hsf', hA', hR', hl'⟩ :=
    loadedIn_loaded hs0 hsf hA hR h hl
  exact ⟨params', reads, rs, s, t', sf, cc, hr, hok, hle, hsf', hA', hR', hl', rfl⟩

end EnfflashVerified
