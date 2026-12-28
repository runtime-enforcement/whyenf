/-
  The free variables of an aggregation's trigger are the variables its guards bind
  (`aggBodyVars`, which the compiler checks and records as `bodyVars`): `aggVars_fv`.
-/
import Proof.Compiler.NamesM
import Proof.Compiler.AllVars

namespace EnfflashVerified
open Draft (Vocabulary Program Item Clause Interpretation Tables REv Eval Interp rows window Col Sign SecKind DKind Term Atom Filter Val EGuard EGuards GArg Label Formula Str
  WorkingSet evalList? Enforcer DB DBOf InDB shown Event repeatUntilUnchanged)
open EnfflashVerified.EfNew (Trace Seq runA proLoop proRange iter)
open Efc

variable {V : Type} [Vals V]

variable {S : EnfflashCore.Sem V} {M : EFNames V} {N : Names Efc.TVar V}

theorem mem_sortedStrings {l : List String} {s : String} : s ∈ Enf.sortedStrings l ↔ s ∈ l := by
  simp [Enf.sortedStrings, List.mem_eraseDups, List.mem_mergeSort]

/-- The free variables of `φ` are the numbers of the names `l`. -/
def FvIs (M : EFNames V) (φ : UFormula S.voc) (l : List String) : Prop :=
  ∀ y, y ∈ φ.fv ↔ ∃ s ∈ l, y = M.var s

variable (hC : Compat M N)
include hC

omit hC in
theorem varsList_cons (t : Term S.voc.toNames) (ts : List (Term S.voc.toNames)) :
    Term.varsList (t :: ts) = t.vars S.voc ∪ Term.varsList (Voc := S.voc) ts := by
  ext y; simp [Term.varsList]

theorem args_fv : ∀ (args : List (Efc.Term Efc.TVar)),
    (args.all fun | .var _ | .const _ => true | _ => false) = true →
    ∀ y, y ∈ Term.varsList (terms (S := S) N args) ↔
      ∃ s ∈ args.filterMap (fun | .var x => some (EF.san x.1) | _ => none), y = M.var s
  | [], _, y => by simp [terms, Term.varsList]
  | .var x :: rest, h, y => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    simp only [terms, varsList_cons, Set.mem_union, args_fv rest h.2 y, term, Term.vars,
      Set.mem_singleton_iff, List.filterMap_cons, List.mem_cons, exists_eq_or_imp, hC.var]
  | .const c :: rest, h, y => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    simp only [terms, varsList_cons, Set.mem_union, args_fv rest h.2 y, term, Term.vars,
      Set.mem_empty_iff_false, false_or, List.filterMap_cons]
  | .app f ts :: rest, h, y => by simp at h

omit hC in
theorem gvn_pred (e : String) (args : List (Efc.Term Efc.TVar)) (u : Unit) :
    EF.guardVarNames ⟨.pred e args, u⟩ =
      if (args.all fun | .var _ | .const _ => true | _ => false) = true
      then some (args.filterMap fun | .var x => some (EF.san x.1) | _ => none) else none := rfl

theorem guard_fv {g : Efc.Enf.TF} {l : List String} (hg : EF.guardVarNames g = some l)
    {φ : UFormula S.voc} (h : formula N g = some φ) : FvIs M φ l := by
  obtain ⟨f, u⟩ := g
  simp only [formula] at h
  cases f with
  | pred e args =>
    rw [gvn_pred] at hg
    split at hg
    · rename_i hall
      simp only [Option.some.injEq] at hg; subst hg
      simp only [form, Option.some.injEq] at h; subst h
      exact args_fv hC args hall
    · cases hg
  | eqConst t c =>
    cases t with
    | var x =>
      have : EF.guardVarNames ⟨.eqConst (.var x) c, u⟩ = some [EF.san x.1] := rfl
      rw [this, Option.some.injEq] at hg; subst hg
      simp only [form, Option.some.injEq] at h; subst h
      intro y; simp [Draft.Formula.fv, term, Term.vars, hC.var]
    | const d =>
      have : EF.guardVarNames ⟨.eqConst (.const d) c, u⟩ = none := rfl
      rw [this] at hg; cases hg
    | app f ts =>
      have : EF.guardVarNames ⟨.eqConst (.app f ts) c, u⟩ = none := rfl
      rw [this] at hg; cases hg
  | _ => cases hg

theorem aconj_fv : ∀ (c : List Efc.Enf.TF) {ls : List (List String)}, c.mapM EF.guardVarNames = some ls →
    ∀ {φ : UFormula S.voc}, conj N c = some φ → FvIs M φ ls.flatten
  | [], ls, hm, φ, h => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at hm; subst hm
    simp only [conj, Option.some.injEq] at h; subst h
    intro y; simp [Draft.Formula.fv]
  | [g], ls, hm, φ, h => by
    simp only [List.mapM_cons, List.mapM_nil, Option.bind_eq_bind, Option.pure_def] at hm
    obtain ⟨l, hl, hm⟩ := Option.bind_eq_some_iff.1 hm
    simp only [Option.bind_some, Option.some.injEq] at hm; subst hm
    simp only [conj] at h
    simpa using guard_fv hC hl h
  | g :: g' :: gs, ls, hm, φ, h => by
    rw [List.mapM_cons] at hm
    simp only [Option.bind_eq_bind, Option.pure_def] at hm
    obtain ⟨l, hl, hm⟩ := Option.bind_eq_some_iff.1 hm
    obtain ⟨ls', hls', hm⟩ := Option.bind_eq_some_iff.1 hm
    simp only [Option.some.injEq] at hm; subst hm
    simp only [conj, Option.bind_eq_bind] at h
    obtain ⟨φ1, h1, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨φ2, h2, h⟩ := Option.bind_eq_some_iff.1 h
    simp only [Option.some.injEq] at h; subst h
    intro y
    simp only [Draft.Formula.fv, Set.mem_union, guard_fv hC hl h1 y, aconj_fv (g' :: gs) hls' h2 y,
      List.flatten_cons, List.mem_append]
    constructor
    · rintro (⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩)
      · exact ⟨s, .inl hs, rfl⟩
      · exact ⟨s, .inr hs, rfl⟩
    · rintro ⟨s, hs | hs, rfl⟩
      · exact .inl ⟨s, hs, rfl⟩
      · exact .inr ⟨s, hs, rfl⟩

theorem conjVar_fv {c : List Efc.Enf.TF} {vs : List String} (hc : EF.conjVarNames c = some vs)
    {φ : UFormula S.voc} (h : formula N (Enf.mkF (.and .N c)) = some φ) : FvIs M φ vs := by
  simp only [EF.conjVarNames, Option.bind_eq_bind, Option.pure_def] at hc
  obtain ⟨ls, hls, hc⟩ := Option.bind_eq_some_iff.1 hc
  simp only [Option.some.injEq] at hc; subst hc
  simp only [Enf.mkF, formula, form] at h
  intro y
  rw [aconj_fv hC c hls h y]
  simp only [mem_sortedStrings]

theorem adisj_fv {vs : List String} : ∀ (cs : List (List Efc.Enf.TF)), cs ≠ [] →
    (∀ c ∈ cs, EF.conjVarNames c = some vs) →
    ∀ {φ : UFormula S.voc}, disj N (cs.map fun fs => Enf.mkF (.and .N fs)) = some φ → FvIs M φ vs
  | [], hne, _, _, _ => absurd rfl hne
  | [c], _, hc, φ, h => by
    simp only [List.map_cons, List.map_nil, disj] at h
    exact conjVar_fv hC (hc c List.mem_cons_self) h
  | c :: c' :: cs, _, hc, φ, h => by
    simp only [List.map_cons, disj, Option.bind_eq_bind] at h
    obtain ⟨φ1, h1, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨φ2, h2, h⟩ := Option.bind_eq_some_iff.1 h
    simp only [Option.some.injEq] at h; subst h
    have e1 := conjVar_fv hC (hc c List.mem_cons_self) h1
    have e2 := adisj_fv (c' :: cs) (List.cons_ne_nil _ _) (fun c'' h'' => hc c'' (List.mem_cons_of_mem _ h''))
      (by simpa using h2)
    intro y
    simp only [UFormula.or, Draft.Formula.fv, Set.mem_union, e1 y, e2 y, or_self]

/-- **The free variables of an aggregation's trigger are the variables its guards bind.** -/
theorem aggVars_fv {t : Efc.Enf.Trigger} {vs : List String} (ht : EF.aggBodyVars t = some vs)
    {φ : UFormula S.voc} (h : formula N (EF.triggerFormula t) = some φ) : FvIs M φ vs := by
  unfold EF.aggBodyVars at ht
  split at ht
  · cases ht
  rename_i c cs hg
  simp only [Option.bind_eq_bind] at ht
  obtain ⟨vs0, h0, ht⟩ := Option.bind_eq_some_iff.1 ht
  split at ht
  · cases ht
  rename_i hall
  split at ht
  · cases ht
  rename_i hfil
  simp only [Option.pure_def, Option.bind_some, Option.some.injEq] at ht; subst ht
  simp only [Bool.not_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, Bool.not_eq_false] at hall hfil
  have hcs : ∀ c' ∈ c :: cs, EF.conjVarNames c' = some vs0 := by
    intro c' hc'
    rcases List.mem_cons.1 hc' with rfl | hc'
    · exact h0
    · have := List.all_eq_true.1 hall c' hc'; simpa using this
  simp only [EF.triggerFormula, hg, Enf.mkF, formula, form, conj, Option.bind_eq_bind] at h
  obtain ⟨φ1, h1, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨φ2, h2, h⟩ := Option.bind_eq_some_iff.1 h
  simp only [Option.some.injEq] at h; subst h
  have e1 := adisj_fv hC (c :: cs) (List.cons_ne_nil _ _) hcs (φ := φ1) (by simpa [Enf.mkF] using h1)
  intro y
  simp only [Draft.Formula.fv, Set.mem_union, e1 y]
  constructor
  · rintro (h | h)
    · exact h
    · obtain ⟨x, hx, rfl⟩ := formula_all t.filter h2 y h
      have := List.all_eq_true.1 hfil x hx
      exact ⟨EF.san x.1, by simpa using this, (hC.var x).symm⟩
  · exact .inl

end EnfflashVerified
