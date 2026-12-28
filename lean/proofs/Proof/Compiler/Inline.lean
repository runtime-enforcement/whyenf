/-
  Inlining an alias let (`Efc.EF.inlineInClause`, used by `compressAliasLets`): the inlined
  clause holds exactly when the clause holds, the alias meaning its let. First the
  variables of patterns and filters, and renaming.
-/
import Proof.Compiler.Rewrites
import Proof.FormMean

namespace EnfflashVerified
open Draft (Vocabulary Program Item Clause Interpretation Tables REv Eval Interp rows window Col Sign SecKind DKind Term Atom Filter Val EGuard EGuards GArg Label Formula Str
  WorkingSet evalList? Enforcer DB DBOf InDB shown Event repeatUntilUnchanged)
open EnfflashVerified.EfNew (Trace Seq runA proLoop proRange iter)
open Efc

variable {V : Type} {S : EnfflashCore.Sem V} {M : EFNames V}

mutual
theorem teT_vars : ∀ (t : EF.TE) (x : S.voc.𝕍), x ∈ Term.vars S.voc (teT (S := S) M t) →
    ∃ y ∈ EF.teVars t, x = M.var y
  | .var y, x, h => ⟨y, by simp [EF.teVars], by simpa [teT, Term.vars] using h⟩
  | .lit _, x, h => by simp [teT, Term.vars] at h
  | .app _ ts, x, h => by
    simp only [teT, Term.vars, Set.mem_setOf_eq] at h
    obtain ⟨t', ht', h⟩ := h
    obtain ⟨y, hy, rfl⟩ := teTs_vars ts t' ht' x h
    exact ⟨y, by simpa [EF.teVars] using hy, rfl⟩
theorem teTs_vars : ∀ (ts : List EF.TE), ∀ t' ∈ teTs (S := S) M ts, ∀ x ∈ Term.vars S.voc t',
    ∃ y ∈ EF.tesVars ts, x = M.var y
  | [], t', h, _, _ => by simp [teTs] at h
  | t :: ts, t', h, x, hx => by
    simp only [teTs, List.mem_cons] at h
    rcases h with rfl | h
    · obtain ⟨y, hy, rfl⟩ := teT_vars t x hx; exact ⟨y, by simp [EF.tesVars, hy], rfl⟩
    · obtain ⟨y, hy, rfl⟩ := teTs_vars ts t' h x hx; exact ⟨y, by simp [EF.tesVars, hy], rfl⟩
end

theorem feF_vars : ∀ (f : EF.FE) (x : S.voc.𝕍), x ∈ (feF (S := S) M f).fv →
    ∃ y ∈ EF.feVars f, x = M.var y
  | .bool true, x, h => by simp [feF, Draft.Formula.fv] at h
  | .bool false, x, h => by simp [feF, UFormula.bot, Draft.Formula.fv] at h
  | .lookup _ ts, x, h => by
    simp only [feF, Draft.Formula.fv, Set.mem_setOf_eq] at h
    obtain ⟨t', ht', h⟩ := h
    obtain ⟨y, hy, rfl⟩ := teTs_vars ts t' ht' x h
    exact ⟨y, by simpa [EF.feVars] using hy, rfl⟩
  | .cmp l _ r, x, h => by
    simp only [feF, Draft.Formula.fv, Set.mem_setOf_eq, List.mem_cons, List.mem_nil_iff, or_false] at h
    obtain ⟨t', ht', h⟩ := h
    rcases ht' with rfl | rfl
    · obtain ⟨y, hy, rfl⟩ := teT_vars l x h; exact ⟨y, by simp [EF.feVars, hy], rfl⟩
    · obtain ⟨y, hy, rfl⟩ := teT_vars r x h; exact ⟨y, by simp [EF.feVars, hy], rfl⟩
  | .and a b, x, h => by
    simp only [feF, Draft.Formula.fv, Set.mem_union] at h
    rcases h with h | h
    · obtain ⟨y, hy, rfl⟩ := feF_vars a x h; exact ⟨y, by simp [EF.feVars, hy], rfl⟩
    · obtain ⟨y, hy, rfl⟩ := feF_vars b x h; exact ⟨y, by simp [EF.feVars, hy], rfl⟩
  | .or a b, x, h => by
    simp only [feF, UFormula.or, Draft.Formula.fv, Set.mem_union] at h
    rcases h with h | h
    · obtain ⟨y, hy, rfl⟩ := feF_vars a x h; exact ⟨y, by simp [EF.feVars, hy], rfl⟩
    · obtain ⟨y, hy, rfl⟩ := feF_vars b x h; exact ⟨y, by simp [EF.feVars, hy], rfl⟩
  | .not a, x, h => by
    simp only [feF, Draft.Formula.fv] at h
    obtain ⟨y, hy, rfl⟩ := feF_vars a x h; exact ⟨y, by simpa [EF.feVars] using hy, rfl⟩

variable {σ : Draft.Str S.voc} {i : ℕ}

theorem feF_congr {f : EF.FE} {v w : (S.voc.𝕍 → S.voc.𝔻)} (h : ∀ y ∈ EF.feVars f, v (M.var y) = w (M.var y)) :
    (feF M f).sat σ v i ↔ (feF M f).sat σ w i :=
  Mean.sat_congr _ σ v w i fun x hx => by obtain ⟨y, hy, rfl⟩ := feF_vars f x hx; exact h y hy

theorem forall₂_congr' {α β : Type} {R R' : α → β → Prop} :
    ∀ {l : List α} {l' : List β}, (∀ a ∈ l, ∀ b, R a b ↔ R' a b) →
      (List.Forall₂ R l l' ↔ List.Forall₂ R' l l')
  | [], [], _ => by simp
  | [], _ :: _, _ => by simp
  | _ :: _, [], _ => by simp
  | a :: l, b :: l', h => by
    simp only [List.forall₂_cons]
    rw [h a (.head _) b, forall₂_congr' fun a' ha' => h a' (.tail _ ha')]

theorem gp_congr {g : EF.GP} {v w : (S.voc.𝕍 → S.voc.𝔻)} (h : ∀ y ∈ EF.gpVars g, v (M.var y) = w (M.var y)) :
    GPHolds M σ v i g ↔ GPHolds M σ w i g := by
  cases g with
  | event ep =>
    simp only [GPHolds]
    refine exists_congr fun ev => and_congr_right fun _ => and_congr_right fun _ =>
      forall₂_congr' fun pa hpa d => ?_
    cases pa with
    | var x => simp only [PAMatch]; rw [h x (by simp only [EF.gpVars, List.mem_flatMap]; exact ⟨_, hpa, by simp [EF.paVars]⟩)]
    | lit _ => exact Iff.rfl
    | wild => exact Iff.rfl
  | eqConst x c => simp only [GPHolds]; rw [h x (by simp [EF.gpVars])]

/-! Renaming: `w` reads at `y` what `v` reads at the new name of `y`. -/

mutual
theorem eval_rename {m : List (String × String)} {v w : (S.voc.𝕍 → S.voc.𝔻)} :
    ∀ (t : EF.TE), (∀ y ∈ EF.teVars t, w (M.var y) = v (M.var (EF.renameVar m y))) →
      Term.eval S.voc v (teT M (EF.renameTerm m t)) = Term.eval S.voc w (teT M t)
  | .var y, h => by simp only [EF.renameTerm, teT, Term.eval]; exact (h y (by simp [EF.teVars])).symm
  | .lit _, _ => by simp [EF.renameTerm, teT, Term.eval]
  | .app f ts, h => by
    simp only [EF.renameTerm, teT, Term.eval]
    rw [evalList_rename ts fun y hy => h y (by simpa [EF.teVars] using hy)]
theorem evalList_rename {m : List (String × String)} {v w : (S.voc.𝕍 → S.voc.𝔻)} :
    ∀ (ts : List EF.TE), (∀ y ∈ EF.tesVars ts, w (M.var y) = v (M.var (EF.renameVar m y))) →
      (teTs M (EF.renameTerms m ts)).map (Term.eval S.voc v) = (teTs M ts).map (Term.eval S.voc w)
  | [], _ => by simp [EF.renameTerms, teTs]
  | t :: ts, h => by
    simp only [EF.renameTerms, teTs, List.map_cons]
    rw [eval_rename t fun y hy => h y (by simp [EF.tesVars, hy]),
      evalList_rename ts fun y hy => h y (by simp [EF.tesVars, hy])]
end

theorem renameFilter_sat {m : List (String × String)} {v w : (S.voc.𝕍 → S.voc.𝔻)} :
    ∀ (f : EF.FE), (∀ y ∈ EF.feVars f, w (M.var y) = v (M.var (EF.renameVar m y))) →
      ((feF M (EF.renameFilter m f)).sat σ v i ↔ (feF M f).sat σ w i)
  | .bool true, _ => by simp [EF.renameFilter, feF, Draft.Formula.sat]
  | .bool false, _ => by simp [EF.renameFilter, feF, UFormula.bot, Draft.Formula.sat]
  | .lookup n ts, h => by
    simp only [EF.renameFilter, feF, Draft.Formula.sat]
    rw [evalList_rename ts fun y hy => h y (by simpa [EF.feVars] using hy)]
  | .cmp l op r, h => by
    simp only [EF.renameFilter, feF, Draft.Formula.sat, List.map_cons, List.map_nil]
    rw [eval_rename l fun y hy => h y (by simp [EF.feVars, hy]),
      eval_rename r fun y hy => h y (by simp [EF.feVars, hy])]
  | .and a b, h => by
    simp only [EF.renameFilter, feF, Draft.Formula.sat]
    rw [renameFilter_sat a fun y hy => h y (by simp [EF.feVars, hy]),
      renameFilter_sat b fun y hy => h y (by simp [EF.feVars, hy])]
  | .or a b, h => by
    simp only [EF.renameFilter, feF, UFormula.or, Draft.Formula.sat]
    rw [renameFilter_sat a fun y hy => h y (by simp [EF.feVars, hy]),
      renameFilter_sat b fun y hy => h y (by simp [EF.feVars, hy])]
  | .not a, h => by
    simp only [EF.renameFilter, feF, Draft.Formula.sat]
    rw [renameFilter_sat a fun y hy => h y (by simpa [EF.feVars] using hy)]

theorem renameGuard_holds {m : List (String × String)} {v w : (S.voc.𝕍 → S.voc.𝔻)} (g : EF.GP)
    (h : ∀ y ∈ EF.gpVars g, w (M.var y) = v (M.var (EF.renameVar m y))) :
    GPHolds M σ v i (EF.renameGuard m g) ↔ GPHolds M σ w i g := by
  cases g with
  | event ep =>
    simp only [EF.renameGuard, GPHolds, List.forall₂_map_left_iff]
    refine exists_congr fun ev => and_congr_right fun _ => and_congr_right fun _ =>
      forall₂_congr' fun pa hpa d => ?_
    cases pa with
    | var x =>
      simp only [PAMatch]
      rw [h x (by simp only [EF.gpVars, List.mem_flatMap]; exact ⟨_, hpa, by simp [EF.paVars]⟩)]
    | lit _ => exact Iff.rfl
    | wild => exact Iff.rfl
  | eqConst x c => simp only [EF.renameGuard, GPHolds]; rw [h x (by simp [EF.gpVars])]

/-! Lists. -/

theorem renameVar_cons_self (p a : String) (m : List (String × String)) :
    EF.renameVar ((p, a) :: m) p = a := by simp [EF.renameVar, List.find?_cons]

theorem renameVar_cons_ne {p q : String} (a : String) (m : List (String × String)) (h : q ≠ p) :
    EF.renameVar ((p, a) :: m) q = EF.renameVar m q := by
  have : (p == q) = false := by simpa using Ne.symm h
  simp [EF.renameVar, List.find?_cons, this]

theorem renameVar_not_mem {q : String} : ∀ {m : List (String × String)}, (∀ x ∈ m, x.1 ≠ q) →
    EF.renameVar m q = q
  | [], _ => by simp [EF.renameVar]
  | (p, a) :: m, h => by
    rw [renameVar_cons_ne a m (fun e => h (p, a) (.head _) e.symm)]
    exact renameVar_not_mem fun x hx => h x (.tail _ hx)

theorem renameVar_zip_not_mem {ps qs : List String} {q : String} (h : q ∉ ps) :
    EF.renameVar (ps.zip qs) q = q :=
  renameVar_not_mem fun x hx e => h (e ▸ (List.of_mem_zip hx).1)

/-- What the parameters read, the arguments read. -/
theorem params_args {β : Type} (f g : String → β) :
    ∀ {ps qs : List String} {ds : List β}, ps.Nodup → ps.length = qs.length →
      List.Forall₂ (fun p d => f p = d) ps ds →
      (∀ p ∈ ps, f p = g (EF.renameVar (ps.zip qs) p)) →
      List.Forall₂ (fun x d => g x = d) qs ds
  | [], [], [], _, _, _, _ => .nil
  | p :: ps, a :: qs, d :: ds, hnd, hl, .cons hd hds, h => by
    have hp := h p (.head _)
    rw [List.zip_cons_cons, renameVar_cons_self] at hp
    refine .cons (hp.symm.trans hd) (params_args f g (List.nodup_cons.1 hnd).2 (by simpa using hl) hds
      fun q hq => ?_)
    have := h q (.tail _ hq)
    rwa [List.zip_cons_cons, renameVar_cons_ne _ _ (fun e => by subst e; exact (List.nodup_cons.1 hnd).1 hq)] at this
  | [], _ :: _, _, _, hl, _, _ => by simp at hl
  | _ :: _, [], _, _, hl, _, _ => by simp at hl

/-- What the arguments read, the parameters read. -/
theorem args_params {β : Type} (f g : String → β) :
    ∀ {ps qs : List String} {ds : List β}, ps.Nodup →
      List.Forall₂ (fun p d => f p = d) ps ds →
      List.Forall₂ (fun x d => g x = d) qs ds →
      ∀ p ∈ ps, f p = g (EF.renameVar (ps.zip qs) p)
  | p :: ps, a :: qs, d :: ds, hnd, .cons hd hds, .cons ha has, q, hq => by
    rw [List.zip_cons_cons]
    by_cases e : q = p
    · subst e; rw [renameVar_cons_self, hd, ha]
    · rw [renameVar_cons_ne _ _ e]
      exact args_params f g (List.nodup_cons.1 hnd).2 hds has q ((List.mem_cons.1 hq).resolve_left e)
  | [], _, _, _, _, _, q, hq => by simp at hq
  | _ :: _, [], _, _, h1, h2, _, _ => by cases h2; cases h1
  | _ :: _, _ :: _, [], _, h1, _, _, _ => by cases h1

theorem exists_forall₂ {α β : Type} (f : α → β) :
    ∀ l : List α, ∃ ds, List.Forall₂ (fun x d => f x = d) l ds
  | [] => ⟨[], .nil⟩
  | x :: l => let ⟨ds, hds⟩ := exists_forall₂ f l; ⟨f x :: ds, .cons rfl hds⟩

theorem conjStep_sat {v : (S.voc.𝕍 → S.voc.𝔻)} (acc f : EF.FE) :
    (feF M (EF.conjStep acc f)).sat σ v i ↔ (feF M acc).sat σ v i ∧ (feF M f).sat σ v i := by
  unfold EF.conjStep
  split <;> simp [feF, Draft.Formula.sat]

theorem foldl_conjStep_sat {v : (S.voc.𝕍 → S.voc.𝔻)} : ∀ (fs : List EF.FE) (acc : EF.FE),
    (feF M (fs.foldl EF.conjStep acc)).sat σ v i ↔
      (feF M acc).sat σ v i ∧ ∀ f ∈ fs, (feF M f).sat σ v i
  | [], acc => by simp
  | f :: fs, acc => by
    rw [List.foldl_cons, foldl_conjStep_sat fs, conjStep_sat]
    simp only [List.mem_cons, forall_eq_or_imp]; tauto

theorem conjFilters_sat {v : (S.voc.𝕍 → S.voc.𝔻)} (fs : List EF.FE) :
    (feF M (EF.conjFilters fs)).sat σ v i ↔ ∀ f ∈ fs, (feF M f).sat σ v i := by
  unfold EF.conjFilters
  rw [foldl_conjStep_sat]; simp [feF, Draft.Formula.sat]

end EnfflashVerified

/-! The inlined clause implies the clause. -/

namespace EnfflashVerified
open Draft (Vocabulary Program Item Clause Interpretation Tables REv Eval Interp rows window Col Sign SecKind DKind Term Atom Filter Val EGuard EGuards GArg Label Formula Str
  WorkingSet evalList? Enforcer DB DBOf InDB shown Event repeatUntilUnchanged)
open EnfflashVerified.EfNew (Trace Seq runA proLoop proRange iter)
open Efc


theorem paArgs_vars (isV : EF.PA → Bool) (get : EF.PA → String)
    (hv : ∀ pa, isV pa = true → pa = .var (get pa)) :
    ∀ args : List EF.PA, args.all isV = true → args = (args.map get).map EF.PA.var
  | [], _ => rfl
  | pa :: args, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    simp only [List.map_cons]
    rw [← hv pa h.1, ← paArgs_vars isV get hv args h.2]

theorem inlineGuard_alias {a : EF.LetDef} {aG : List EF.GP} {ep : EF.EP} {o : List EF.GP}
    {e : List EF.FE} (h : EF.inlineGuard a aG (.event ep) = .ok (o, e)) (hn : ep.name = a.name) :
    ∃ argvars, ep.args = argvars.map EF.PA.var ∧
      (a.params.map (·.1)).length = argvars.length ∧ (a.params.map (·.1)).Nodup ∧
      o = aG.map (EF.renameGuard ((a.params.map (·.1)).zip argvars)) ∧
      e = [EF.renameFilter ((a.params.map (·.1)).zip argvars) a.clause.filter] := by
  simp only [EF.inlineGuard, hn, beq_self_eq_true, if_true] at h
  split at h
  · cases h
  rename_i hall
  split at h
  · cases h
  rename_i hlen
  split at h
  · cases h
  rename_i hnd
  simp only [bind, Except.bind, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  refine ⟨_, paArgs_vars _ _ ?_ ep.args (by simpa using hall), by simpa using hlen,
    by simpa using hnd, h.1.symm, h.2.symm⟩
  intro pa hpa; cases pa <;> simp_all

theorem inlineGuard_other {a : EF.LetDef} {aG : List EF.GP} {g : EF.GP} {o : List EF.GP}
    {e : List EF.FE} (h : EF.inlineGuard a aG g = .ok (o, e))
    (hn : ∀ ep, g = .event ep → ep.name ≠ a.name) : o = [g] ∧ e = [] := by
  cases g with
  | event ep =>
    have : (ep.name == a.name) = false := by simpa using hn ep rfl
    simp only [EF.inlineGuard, this, Bool.false_eq_true, if_false, pure, Except.pure,
      Except.ok.injEq, Prod.mk.injEq] at h
    exact ⟨h.1.symm, h.2.symm⟩
  | eqConst x c =>
    simp only [EF.inlineGuard, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    exact ⟨h.1.symm, h.2.symm⟩

variable {V : Type} {S : EnfflashCore.Sem V} (M : EFNames V) (σ : Draft.Str S.voc) (i : ℕ)

/-- The variables of a let's guards and filter. -/
def letVars (a : EF.LetDef) : List String :=
  (EF.letGuards a).flatMap EF.gpVars ++ EF.feVars a.clause.filter

/-- The names of the variables of `a` are distinct. -/
def VarInj (a : EF.LetDef) : Prop :=
  ∀ x ∈ letVars a, ∀ y ∈ letVars a, M.var x = M.var y → x = y

/-- Every row the let's clause gives is a row of its relation. -/
def RowsIn (a : EF.LetDef) : Prop :=
  ∀ ds, (∃ v', EHolds M σ v' i a.clause ∧
      List.Forall₂ (fun p d => v' (M.var p) = d) (a.params.map (·.1)) ds) →
    ∃ ev ∈ σ.D i, ev.1 = M.rel a.name ∧ ev.2 = ds

variable {M σ i}

/-- **An inlined copy of an alias gives a row of it.** -/
theorem alias_back {a : EF.LetDef}
    (hpat : a.clause.patterns = [] ∨ a.clause.patterns = [EF.letGuards a])
    (hbound : ∀ p ∈ a.params.map (·.1), p ∈ (EF.letGuards a).flatMap EF.gpVars)
    (hinj : VarInj M a) (hrows : RowsIn M σ i a)
    {argvars : List String} (hl : (a.params.map (·.1)).length = argvars.length)
    (hnd : (a.params.map (·.1)).Nodup) {w : (S.voc.𝕍 → S.voc.𝔻)}
    (hg : ∀ g ∈ EF.letGuards a,
      GPHolds M σ w i (EF.renameGuard ((a.params.map (·.1)).zip argvars) g))
    (hf : (feF M (EF.renameFilter ((a.params.map (·.1)).zip argvars) a.clause.filter)).sat σ w i) :
    ∃ ev ∈ σ.D i, ev.1 = M.rel a.name ∧
      List.Forall₂ (fun x d => w (M.var x) = d) argvars ev.2 := by
  classical
  set ps := a.params.map (·.1)
  set m := ps.zip argvars
  have hD : ∀ p ∈ ps, p ∈ letVars a := fun p hp => List.mem_append_left _ (hbound p hp)
  let v' : (S.voc.𝕍 → S.voc.𝔻) := fun y =>
    if h : ∃ p ∈ ps, M.var p = y then w (M.var (EF.renameVar m h.choose)) else w y
  have key : ∀ x ∈ letVars a, v' (M.var x) = w (M.var (EF.renameVar m x)) := by
    intro x hx
    by_cases hp : x ∈ ps
    · have h : ∃ p ∈ ps, M.var p = M.var x := ⟨x, hp, rfl⟩
      simp only [v', dif_pos h]
      rw [hinj _ (hD _ h.choose_spec.1) x hx h.choose_spec.2]
    · have h : ¬ ∃ p ∈ ps, M.var p = M.var x := fun ⟨p, hp', he⟩ =>
        hp (hinj p (hD p hp') x hx he ▸ hp')
      simp only [v', dif_neg h]
      rw [renameVar_zip_not_mem hp]
  have hgs : ∀ g ∈ EF.letGuards a, GPHolds M σ v' i g := fun g hgm =>
    (renameGuard_holds (v := w) (w := v') g fun y hy =>
      key y (List.mem_append_left _ (List.mem_flatMap.2 ⟨g, hgm, hy⟩))).1 (hg g hgm)
  have hfs : (feF M a.clause.filter).sat σ v' i :=
    (renameFilter_sat (v := w) (w := v') _ fun y hy => key y (List.mem_append_right _ hy)).1 hf
  have hE : EHolds M σ v' i a.clause := by
    refine ⟨?_, hfs⟩
    rcases hpat with h | h
    · exact .inl h
    · exact .inr ⟨_, by rw [h]; exact .head _, hgs⟩
  obtain ⟨ds, hds⟩ := exists_forall₂ (fun p => v' (M.var p)) ps
  obtain ⟨ev, hev, he, ha⟩ := hrows ds ⟨v', hE, hds⟩
  refine ⟨ev, hev, he, ha ▸ params_args (fun p => v' (M.var p)) (fun x => w (M.var x)) hnd hl hds
    fun p hp => key p (hD p hp)⟩

section
variable {a : EF.LetDef}
    (hpat : a.clause.patterns = [] ∨ a.clause.patterns = [EF.letGuards a])
    (hbound : ∀ p ∈ a.params.map (·.1), p ∈ (EF.letGuards a).flatMap EF.gpVars)
    (hinj : VarInj M a) (hrows : RowsIn M σ i a)
include hpat hbound hinj hrows

/-- A guard holds if what it inlines to does. -/
theorem inlineGuard_back {g : EF.GP} {o : List EF.GP} {e : List EF.FE}
    (h : EF.inlineGuard a (EF.letGuards a) g = .ok (o, e)) {w : (S.voc.𝕍 → S.voc.𝔻)}
    (ho : ∀ p ∈ o, GPHolds M σ w i p) (he : ∀ f ∈ e, (feF M f).sat σ w i) : GPHolds M σ w i g := by
  by_cases hn : ∃ ep, g = .event ep ∧ ep.name = a.name
  · obtain ⟨ep, rfl, hn⟩ := hn
    obtain ⟨argvars, hargs, hl, hnd, rfl, rfl⟩ := inlineGuard_alias h hn
    obtain ⟨ev, hev, hee, ha⟩ := alias_back hpat hbound hinj hrows hl hnd
      (fun g hg => ho _ (List.mem_map.2 ⟨g, hg, rfl⟩)) (he _ (.head _))
    refine ⟨ev, hev, by rw [hee, hn], ?_⟩
    rw [hargs, List.forall₂_map_left_iff]
    exact ha.imp fun x d hx => hx
  · obtain ⟨rfl, -⟩ := inlineGuard_other h fun ep hg hn' => hn ⟨ep, hg, hn'⟩
    exact ho g (.head _)

theorem inlineConj_back : ∀ {d o : List EF.GP} {e : List EF.FE},
    EF.inlineConj a (EF.letGuards a) d = .ok (o, e) → ∀ {w : (S.voc.𝕍 → S.voc.𝔻)},
    (∀ p ∈ o, GPHolds M σ w i p) → (∀ f ∈ e, (feF M f).sat σ w i) → ∀ g ∈ d, GPHolds M σ w i g
  | [], _, _, _, _, _, _, g, hg => by simp at hg
  | g0 :: d, o, e, h, w, ho, he, g, hg => by
    simp only [EF.inlineConj] at h
    obtain ⟨⟨o1, e1⟩, h1, h⟩ := bind_ok' h
    obtain ⟨⟨os, es⟩, h2, h⟩ := bind_ok' h
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rcases List.mem_cons.1 hg with rfl | hg
    · exact inlineGuard_back hpat hbound hinj hrows h1 (fun p hp => ho p (List.mem_append_left _ hp))
        fun f hf => he f (List.mem_append_left _ hf)
    · exact inlineConj_back h2 (fun p hp => ho p (List.mem_append_right _ hp))
        (fun f hf => he f (List.mem_append_right _ hf)) g hg

end

theorem letPats {a : EF.LetDef} (h : a.clause.patterns.length ≤ 1) :
    a.clause.patterns = [] ∨ a.clause.patterns = [EF.letGuards a] := by
  unfold EF.letGuards
  match hp : a.clause.patterns, h with
  | [], _ => exact .inl rfl
  | [g], _ => exact .inr rfl
  | _ :: _ :: _, h => simp at h

/-- **Inlining: the inlined clause implies the clause.** -/
theorem inline_back {a : EF.LetDef} {cl cl' : EF.EClause} (h : EF.inlineInClause a cl = .ok cl')
    (hinj : VarInj M a) (hrows : RowsIn M σ i a) {w : (S.voc.𝕍 → S.voc.𝔻)} (hw : EHolds M σ w i cl') :
    EHolds M σ w i cl := by
  simp only [EF.inlineInClause] at h
  split at h
  · simp only [pure, Except.pure, Except.ok.injEq] at h; subst h; exact hw
  split at h
  · cases h
  split at h
  · cases h
  rename_i hlen
  split at h
  · cases h
  rename_i hb
  simp only [bind, Except.bind, pure, Except.pure] at h
  split at h
  · cases h
  rename_i r hr
  simp only [Except.ok.injEq] at h; subst h
  simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_lt] at hlen
  have hpat := letPats hlen.2
  have hbound : ∀ p ∈ a.params.map (·.1), p ∈ (EF.letGuards a).flatMap EF.gpVars := by
    simp only [Bool.not_eq_true', Bool.not_eq_false] at hb
    rw [List.all_eq_true] at hb
    intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
    simpa using hb q hq
  obtain ⟨hwp, hwf⟩ := hw
  rw [conjFilters_sat] at hwf
  refine ⟨?_, hwf _ (.head _)⟩
  match hcp : cl.patterns, hlen.1 with
  | [], _ => exact .inl rfl
  | [d], _ =>
    rw [hcp] at hr
    simp only [EF.inlinePats] at hr
    obtain ⟨⟨o, e⟩, h1, hr⟩ := bind_ok' hr
    obtain ⟨⟨os, es⟩, h2, hr⟩ := bind_ok' hr
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h2
    obtain ⟨rfl, rfl⟩ := h2
    simp only [pure, Except.pure, Except.ok.injEq] at hr
    subst hr
    refine .inr ⟨d, .head _, inlineConj_back hpat hbound hinj hrows h1 ?_ ?_⟩
    · rcases hwp with hwp | ⟨g, hg, hall⟩
      · simp at hwp
      · simp only [List.mem_singleton] at hg; subst hg; exact hall
    · intro f hf; exact hwf f (List.mem_cons_of_mem _ (by simpa using hf))
  | _ :: _ :: _, hl => simp at hl

end EnfflashVerified

/-! The clause implies the inlined clause. -/

namespace EnfflashVerified
open Draft (Vocabulary Program Item Clause Interpretation Tables REv Eval Interp rows window Col Sign SecKind DKind Term Atom Filter Val EGuard EGuards GArg Label Formula Str
  WorkingSet evalList? Enforcer DB DBOf InDB shown Event repeatUntilUnchanged)
open EnfflashVerified.EfNew (Trace Seq runA proLoop proRange iter)
open Efc


variable {V : Type} {S : EnfflashCore.Sem V} {M : EFNames V} {σ : Draft.Str S.voc} {i : ℕ}

/-- The variables of a clause. -/
def hostVars (cl : EF.EClause) : List String :=
  cl.patterns.flatten.flatMap EF.gpVars ++ EF.feVars cl.filter

/-- Every row of the let's relation comes from its clause. -/
def RowsOut (M : EFNames V) (σ : Draft.Str S.voc) (i : ℕ) (a : EF.LetDef) : Prop :=
  ∀ ev ∈ σ.D i, ev.1 = M.rel a.name → ∃ v', EHolds M σ v' i a.clause ∧
      List.Forall₂ (fun p d => v' (M.var p) = d) (a.params.map (·.1)) ev.2

theorem filter_le_one {α : Type} {q : α → Bool} {l : List α} (h : (l.filter q).length ≤ 1)
    {x y : α} (hx : x ∈ l) (hy : y ∈ l) (qx : q x = true) (qy : q y = true) : x = y := by
  have hx' : x ∈ l.filter q := List.mem_filter.2 ⟨hx, qx⟩
  have hy' : y ∈ l.filter q := List.mem_filter.2 ⟨hy, qy⟩
  match hf : l.filter q, h with
  | [], _ => rw [hf] at hx'; simp at hx'
  | [z], _ => rw [hf] at hx' hy'; simp at hx' hy'; rw [hx', hy']
  | _ :: _ :: _, h => simp at h

theorem inlineConj_fwd {a : EF.LetDef} {aG : List EF.GP} {w : (S.voc.𝕍 → S.voc.𝔻)} :
    ∀ {d o : List EF.GP} {e : List EF.FE}, EF.inlineConj a aG d = .ok (o, e) →
    (∀ g ∈ d, ∀ o1 e1, EF.inlineGuard a aG g = .ok (o1, e1) →
      (∀ p ∈ o1, GPHolds M σ w i p) ∧ ∀ f ∈ e1, (feF M f).sat σ w i) →
    (∀ p ∈ o, GPHolds M σ w i p) ∧ ∀ f ∈ e, (feF M f).sat σ w i
  | [], o, e, h, _ => by
    simp only [EF.inlineConj, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h; simp
  | g :: d, o, e, h, hg => by
    simp only [EF.inlineConj] at h
    obtain ⟨⟨o1, e1⟩, h1, h⟩ := bind_ok' h
    obtain ⟨⟨os, es⟩, h2, h⟩ := bind_ok' h
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨ho1, he1⟩ := hg g (.head _) o1 e1 h1
    obtain ⟨hos, hes⟩ := inlineConj_fwd h2 fun g' hg' => hg g' (.tail _ hg')
    exact ⟨fun p hp => (List.mem_append.1 hp).elim (ho1 p) (hos p),
      fun f hf => (List.mem_append.1 hf).elim (he1 f) (hes f)⟩

theorem renameVar_zip_mem : ∀ {ps qs : List String} {x : String}, x ∈ ps → ps.length = qs.length →
    EF.renameVar (ps.zip qs) x ∈ qs
  | p :: ps, q :: qs, x, hx, hl => by
    rw [List.zip_cons_cons]
    by_cases e : x = p
    · subst e; rw [renameVar_cons_self]; exact .head _
    · rw [renameVar_cons_ne _ _ e]
      exact .tail _ (renameVar_zip_mem ((List.mem_cons.1 hx).resolve_left e) (by simpa using hl))
  | [], _, _, hx, _ => by simp at hx
  | _ :: _, [], _, _, hl => by simp at hl

theorem letGuards_hold {a : EF.LetDef}
    (hpat : a.clause.patterns = [] ∨ a.clause.patterns = [EF.letGuards a]) {v' : (S.voc.𝕍 → S.voc.𝔻)}
    (hE : EHolds M σ v' i a.clause) : ∀ g ∈ EF.letGuards a, GPHolds M σ v' i g := by
  rcases hpat with h | h
  · intro g hg; simp [EF.letGuards, h] at hg
  · rcases hE.1 with h' | ⟨g', hg', hall⟩
    · rw [h] at h'; cases h'
    · rw [h] at hg'; simp only [List.mem_singleton] at hg'; subst hg'; exact hall

theorem innerVars_mem {a : EF.LetDef} {x : String} :
    x ∈ EF.innerVars a ↔ x ∈ letVars a ∧ x ∉ a.params.map (·.1) := by
  simp only [EF.innerVars, letVars, List.mem_filter, List.mem_append]
  rw [Bool.not_eq_true', List.contains_eq_any_beq, List.any_eq_false]
  simp only [beq_iff_eq]
  exact and_congr_right fun _ => ⟨fun h hm => h x hm rfl, fun h y hy e => h (e ▸ hy)⟩

/-- **Inlining: the clause implies the inlined clause**, for values of the variables of the
    alias that are not its parameters. -/
theorem inline_fwd {a : EF.LetDef} {cl cl' : EF.EClause} (h : EF.inlineInClause a cl = .ok cl')
    (hinj : ∀ x ∈ hostVars cl ++ letVars a, ∀ y ∈ hostVars cl ++ letVars a,
      M.var x = M.var y → x = y)
    (hrows : RowsOut M σ i a) {v : (S.voc.𝕍 → S.voc.𝔻)} (hv : EHolds M σ v i cl) :
    ∃ w : (S.voc.𝕍 → S.voc.𝔻), (∀ y ∈ hostVars cl, w (M.var y) = v (M.var y)) ∧
      (∀ y, (∀ x ∈ EF.innerVars a, M.var x ≠ y) → w y = v y) ∧ EHolds M σ w i cl' := by
  classical
  simp only [EF.inlineInClause] at h
  split at h
  · simp only [pure, Except.pure, Except.ok.injEq] at h; subst h; exact ⟨v, fun _ _ => rfl, fun _ _ => rfl, hv⟩
  split at h
  · cases h
  rename_i hsafe
  split at h
  · cases h
  rename_i hlen
  split at h
  · cases h
  rename_i hb
  simp only [bind, Except.bind, pure, Except.pure] at h
  split at h
  · cases h
  rename_i r hr
  simp only [Except.ok.injEq] at h; subst h
  simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_lt] at hlen
  have hpat := letPats hlen.2
  have hbound : ∀ p ∈ a.params.map (·.1), p ∈ (EF.letGuards a).flatMap EF.gpVars := by
    simp only [Bool.not_eq_true', Bool.not_eq_false] at hb
    rw [List.all_eq_true] at hb
    intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
    simpa using hb q hq
  simp only [EF.inlineSafe, Bool.not_eq_true', Bool.not_eq_false, Bool.or_eq_true, Bool.and_eq_true,
    Bool.not_eq_true, List.any_eq_false, List.all_eq_true, List.isEmpty_iff,
    decide_eq_true_eq] at hsafe
  obtain ⟨hvp, hvf⟩ := hv
  match hcp : cl.patterns, hlen.1 with
  | [], _ =>
    rw [hcp] at hr
    simp only [EF.inlinePats, pure, Except.pure, Except.ok.injEq] at hr; subst hr
    refine ⟨v, fun _ _ => rfl, fun _ _ => rfl, .inl rfl, ?_⟩
    rw [conjFilters_sat]; simpa using hvf
  | [d], _ =>
    rw [hcp] at hr hsafe hvp
    simp only [EF.inlinePats] at hr
    obtain ⟨⟨o, e⟩, h1, hr⟩ := bind_ok' hr
    obtain ⟨⟨os, es⟩, h2, hr⟩ := bind_ok' hr
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h2
    obtain ⟨rfl, rfl⟩ := h2
    simp only [pure, Except.pure, Except.ok.injEq] at hr
    subst hr
    have hd : ∀ p ∈ d, GPHolds M σ v i p := by
      rcases hvp with hvp | ⟨g, hg, hall⟩
      · cases hvp
      · simp only [List.mem_singleton] at hg; subst hg; exact hall
    have hhost : ∀ g ∈ d, ∀ y ∈ EF.gpVars g, y ∈ hostVars cl := fun g hg y hy => by
      simp only [hostVars, hcp, List.flatten_singleton]
      exact List.mem_append_left _ (List.mem_flatMap.2 ⟨g, hg, hy⟩)
    let P : EF.EP → Prop := fun ep => ep.name = a.name ∧ EF.GP.event ep ∈ d
    have ex : ∀ ep, P ep → ∃ v' : (S.voc.𝕍 → S.voc.𝔻), EHolds M σ v' i a.clause ∧ ∃ ds,
        List.Forall₂ (fun p d => v' (M.var p) = d) (a.params.map (·.1)) ds ∧
        List.Forall₂ (PAMatch M v) ep.args ds := by
      intro ep ⟨hn, hm⟩
      obtain ⟨ev, hev, hee, hargs⟩ := hd _ hm
      obtain ⟨v', hE, hps⟩ := hrows ev hev (by rw [hee, hn])
      exact ⟨v', hE, ev.2, hps, hargs⟩
    let vOf : EF.EP → (S.voc.𝕍 → S.voc.𝔻) := fun ep => if hp : P ep then (ex ep hp).choose else v
    let w : (S.voc.𝕍 → S.voc.𝔻) := fun y =>
      if hy : (∃ x ∈ EF.innerVars a, M.var x = y) ∧ ∃ ep, P ep then vOf hy.2.choose y else v y
    -- facts from the safety check, once an alias occurs
    have hdisj : (∃ ep, P ep) → ∀ x ∈ EF.innerVars a, x ∉ hostVars cl := by
      rintro ⟨ep, hn, hm⟩ x hx hxh
      rcases hsafe with hno | ⟨hdj, -⟩
      · have := hno _ (by simpa using hm); simp [hn] at this
      · have := hdj x hx
        have hxh' : x ∈ List.flatMap EF.gpVars cl.patterns.flatten ++ EF.feVars cl.filter := hxh
        rw [List.contains_eq_any_beq] at this
        rw [hcp] at hxh'
        simp only [List.any_eq_false, beq_iff_eq] at this
        exact this x hxh' rfl
    have huniq : ∀ ep ep', P ep → P ep' → EF.innerVars a ≠ [] → ep = ep' := by
      rintro ep ep' ⟨hn, hm⟩ ⟨hn', hm'⟩ hne
      rcases hsafe with hno | ⟨-, hu⟩
      · have := hno _ (by simpa using hm); simp [hn] at this
      · rcases hu with hu | hu
        · exact absurd hu hne
        · have := filter_le_one (hu d (.head _)) hm hm' (by simp [hn]) (by simp [hn'])
          cases this; rfl
    have hagree : ∀ y ∈ hostVars cl, w (M.var y) = v (M.var y) := by
      intro y hy
      simp only [w]
      rw [dif_neg]
      rintro ⟨⟨x, hx, he⟩, hex⟩
      have hxl := (innerVars_mem.1 hx).1
      have := hinj x (List.mem_append_right _ hxl) y (List.mem_append_left _ hy) he
      subst this
      exact hdisj hex x hx hy
    have hoff : ∀ y, (∀ x ∈ EF.innerVars a, M.var x ≠ y) → w y = v y := by
      intro y hy
      simp only [w]
      rw [dif_neg]
      rintro ⟨⟨x, hx, he⟩, -⟩
      exact hy x hx he
    refine ⟨w, hagree, hoff, .inr ⟨o, .head _, ?_⟩, ?_⟩ <;>
    · have hall := inlineConj_fwd (M := M) (σ := σ) (i := i) (w := w) h1 fun g hg o1 e1 hge => by
        by_cases hn : ∃ ep, g = .event ep ∧ ep.name = a.name
        · obtain ⟨ep, rfl, hn⟩ := hn
          obtain ⟨argvars, hargs, hl, hnd, rfl, rfl⟩ := inlineGuard_alias hge hn
          have hP : P ep := ⟨hn, hg⟩
          have hv' : vOf ep = (ex ep hP).choose := by simp only [vOf, dif_pos hP]
          obtain ⟨hE, ds, hps, hpa⟩ := (ex ep hP).choose_spec
          rw [← hv'] at hE hps
          rw [hargs, List.forall₂_map_left_iff] at hpa
          have hpa' : List.Forall₂ (fun x d => v (M.var x) = d) argvars ds := hpa.imp fun _ _ h => h
          have harg_host : ∀ x ∈ argvars, x ∈ hostVars cl := fun x hx =>
            hhost _ hg x (by
              simp only [EF.gpVars, hargs, List.mem_flatMap, List.mem_map]
              exact ⟨_, ⟨x, hx, rfl⟩, by simp [EF.paVars]⟩)
          have key : ∀ x ∈ letVars a, w (M.var (EF.renameVar ((a.params.map (·.1)).zip argvars) x)) =
              vOf ep (M.var x) := by
            intro x hx
            by_cases hp : x ∈ a.params.map (·.1)
            · rw [args_params (fun p => vOf ep (M.var p)) (fun x => v (M.var x)) hnd hps hpa' x hp]
              exact hagree _ (harg_host _ (renameVar_zip_mem hp hl))
            · rw [renameVar_zip_not_mem hp]
              have hxi : x ∈ EF.innerVars a := innerVars_mem.2 ⟨hx, hp⟩
              have hc : (∃ x' ∈ EF.innerVars a, M.var x' = M.var x) ∧ ∃ ep, P ep :=
                ⟨⟨x, hxi, rfl⟩, ep, hP⟩
              simp only [w, dif_pos hc]
              rw [huniq _ _ hc.2.choose_spec hP (List.ne_nil_of_mem hxi)]
          refine ⟨fun p hp => ?_, fun f hf => ?_⟩
          · obtain ⟨g', hg', rfl⟩ := List.mem_map.1 hp
            exact (renameGuard_holds (v := w) (w := vOf ep) g' fun y hy =>
              (key y (List.mem_append_left _ (List.mem_flatMap.2 ⟨g', hg', hy⟩))).symm).2
              (letGuards_hold hpat hE g' hg')
          · simp only [List.mem_singleton] at hf; subst hf
            exact (renameFilter_sat (v := w) (w := vOf ep) _ fun y hy =>
              (key y (List.mem_append_right _ hy)).symm).2 hE.2
        · obtain ⟨rfl, rfl⟩ := inlineGuard_other hge fun ep hg' hn' => hn ⟨ep, hg', hn'⟩
          refine ⟨fun p hp => ?_, fun f hf => by simp at hf⟩
          simp only [List.mem_singleton] at hp; subst hp
          exact (gp_congr fun y hy => hagree y (hhost _ hg y hy)).2 (hd _ hg)
      first
        | exact hall.1
        | rw [conjFilters_sat]
          intro f hf
          rcases List.mem_cons.1 hf with rfl | hf
          · exact (feF_congr fun y hy => hagree y (by
              simp only [hostVars]; exact List.mem_append_right _ hy)).2 hvf
          · exact hall.2 f (by simpa using hf)
  | _ :: _ :: _, hl => simp at hl
end EnfflashVerified
