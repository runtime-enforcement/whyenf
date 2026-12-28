/-
  Termination of `fixpoint` sections, part 3: the conditions of `section_ends` hold for the
  program read back, when the compiler's program passes `Efc.Check.flowOk`.

  The levels are those that the check computes (`Efc.Check.levels`) for the section, the
  relations of rows are the names `N`, the functions declared strict are `stab`.
-/
import Proof.Ends
import Proof.ReadRules
import Spec.Env
import Paper.Proof.Bound

namespace EnfflashVerified
open Aeneas Aeneas.Std enfflash_core enfflash_core.eval enfflash_core.engine EnfflashCore

variable {V : Type} [Vals V]

variable (S : Sem V)

/-! ### Terms -/

mutual
theorem stable_funs (stable : ℕ → Bool) : ∀ {t : Efc.Core.Term} {t' : eval.Term V}, liftTerm t = some t' →
    Efc.Check.stableTerm stable t = true → ∀ f ∈ (Term.abs S t').funs, stable f.val = true
  | .var y, t', h, _, f, hf => by
    simp only [liftTerm, Option.map_eq_map, Option.map_eq_some_iff] at h
    obtain ⟨y', _, rfl⟩ := h
    simp [Term.abs, Draft.Term.funs] at hf
  | .const v, t', h, _, f, hf => by
    simp only [liftTerm, Option.some.injEq] at h; subst h
    simp [Term.abs, Draft.Term.funs] at hf
  | .app g ts, t', h, hs, f, hf => by
    simp only [liftTerm, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨g', hg, ts', hts, rfl⟩ := h
    simp only [Efc.Check.stableTerm, Bool.and_eq_true] at hs
    simp only [Term.abs, Draft.Term.funs, Set.mem_union, Set.mem_singleton_iff] at hf
    rcases hf with rfl | hf
    · rw [(u32_some hg).1]; exact hs.1
    · exact stables_funs stable hts hs.2 f hf
theorem stables_funs (stable : ℕ → Bool) : ∀ {ts : List Efc.Core.Term} {ts' : eval.Terms V},
    liftTerms ts = some ts' → Efc.Check.stableTerms stable ts = true →
      ∀ f ∈ Draft.Term.funsList (Terms.abs S ts'), stable f.val = true
  | [], ts', h, _, f, hf => by
    simp only [liftTerms, Option.some.injEq] at h; subst h
    simp [Terms.abs, Draft.Term.funsList] at hf
  | t :: ts, ts', h, hs, f, hf => by
    simp only [liftTerms, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨t', ht, ts', hts, rfl⟩ := h
    simp only [Efc.Check.stableTerms, Bool.and_eq_true] at hs
    simp only [Terms.abs, Draft.Term.funsList, Set.mem_union] at hf
    rcases hf with hf | hf
    · exact stable_funs stable ht hs.1 f hf
    · exact stables_funs stable hts hs.2 f hf
end

theorem terms_get : ∀ {ts : List Efc.Core.Term} {ts' : eval.Terms V}, liftTerms ts = some ts' →
    ∀ (j : ℕ) (t : Draft.Term S.voc.toNames), (Terms.abs S ts')[j]? = some t →
      ∃ t₀ t', ts[j]? = some t₀ ∧ liftTerm t₀ = some t' ∧ t = Term.abs S t'
  | [], ts', h, j, t, ht => by
    simp only [liftTerms, Option.some.injEq] at h; subst h
    simp [Terms.abs] at ht
  | t₀ :: ts, ts', h, j, t, ht => by
    simp only [liftTerms, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨t', ht', ts', hts, rfl⟩ := h
    cases j with
    | zero =>
      simp only [Terms.abs, List.getElem?_cons_zero, Option.some.injEq] at ht
      exact ⟨t₀, t', rfl, ht', ht.symm⟩
    | succ j =>
      simp only [Terms.abs, List.getElem?_cons_succ] at ht
      obtain ⟨a, b, h1, h2, h3⟩ := terms_get hts j t ht
      exact ⟨a, b, by simpa using h1, h2, h3⟩

theorem terms_mem {ts : List Efc.Core.Term} {ts' : eval.Terms V} (h : liftTerms ts = some ts')
    {t : Draft.Term S.voc.toNames} (ht : t ∈ Terms.abs S ts') :
    ∃ t₀ t', t₀ ∈ ts ∧ liftTerm t₀ = some t' ∧ t = Term.abs S t' := by
  obtain ⟨j, hj⟩ := List.getElem?_of_mem ht
  obtain ⟨t₀, t', h1, h2, h3⟩ := terms_get S h j t hj
  exact ⟨t₀, t', List.mem_of_getElem? h1, h2, h3⟩

/-! ### Guards -/

/-- `x` at `(q, i)` of a guard read back from `k₀` is at a position of `guardPos`. -/
theorem at_guardPos {c₀ : Efc.Core.Clause} {k₀ : List Efc.Core.Atom} (hk₀ : k₀ ∈ c₀.guards)
    {k' : alloc.vec.Vec (eval.Atom V)} (hk : liftList liftAtom k₀ = some k')
    {κ : Draft.EGuard S.voc.toNames} (hκ : κ.toList = k'.val.map (Atom.abs S)) {x q : U32} {i : ℕ}
    (hat : Fin.At κ x q i) : ∃ n, u32 n = some x ∧ (q.val, i) ∈ Efc.Check.guardPos c₀ n := by
  obtain ⟨args, hmem, hai⟩ := hat
  rw [hκ, List.mem_map] at hmem
  obtain ⟨a', ha', hab⟩ := hmem
  obtain ⟨a₀, ha₀, hl⟩ := forall₂_mem_right (liftList_some hk) ha'
  cases a₀ with
  | eq y v =>
    simp only [liftAtom, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hl
    obtain ⟨y', _, rfl⟩ := hl
    simp [Atom.abs] at hab
  | pred q₀ args₀ =>
    simp only [liftAtom, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hl
    obtain ⟨q', hq, args', hargs, rfl⟩ := hl
    simp only [Atom.abs, Draft.Atom.pred.injEq] at hab
    obtain ⟨rfl, rfl⟩ := hab
    rw [List.getElem?_map] at hai
    obtain ⟨g, hg, hgx⟩ := Option.map_eq_some_iff.1 hai
    rcases forall₂_getElem? (liftList_some hargs) i with ⟨_, h2⟩ | ⟨g₀, g', h1, h2, h3⟩
    · rw [h2] at hg; cases hg
    rw [h2] at hg; cases hg
    cases g₀ with
    | val v =>
      simp only [liftArg, Option.some.injEq] at h3; subst h3
      simp [Arg.abs] at hgx
    | var n =>
      simp only [liftArg, Option.map_eq_map, Option.map_eq_some_iff] at h3
      obtain ⟨n', hn, rfl⟩ := h3
      simp only [Arg.abs, Draft.GArg.var.injEq] at hgx
      subst hgx
      refine ⟨n, hn, ?_⟩
      simp only [Efc.Check.guardPos, List.mem_flatMap, List.mem_flatten]
      refine ⟨.pred q₀ args₀, ⟨k₀, hk₀, ha₀⟩, ?_⟩
      simp only [List.mem_filterMap]
      refine ⟨(.var n, i), List.mk_mem_zipIdx_iff_getElem?.2 h1, ?_⟩
      simp [(u32_some hq).1]

/-- The guards of a clause read back come from those of the compiler's clause. -/
theorem guard_src {c₀ : Efc.Core.Clause} {c' : eval.Clause V} (hc : liftClause c₀ = some c')
    (hconj : ConjOk c') {π : Draft.EGuards S.voc.toNames} {φ : Option (Draft.Filter S.voc.toNames)}
    (he : clauseBack S c' = .guarded π φ) {κ : Draft.EGuard S.voc.toNames} (hκ : κ ∈ π.toList) :
    ∃ k₀ ∈ c₀.guards, ∃ k', liftList liftAtom k₀ = some k' ∧ κ.toList = k'.val.map (Atom.abs S) := by
  rcases clauseBack_eq S hconj with ⟨_, he'⟩ | ⟨π', he', hπ⟩
  · rw [he'] at he; cases he
  rw [he'] at he
  cases he
  have : κ.toList ∈ c'.guards.val.map fun κ => κ.val.map (Atom.abs S) := by
    rw [← hπ]; exact List.mem_map_of_mem hκ
  obtain ⟨k', hk', hkk⟩ := List.mem_map.1 this
  obtain ⟨k₀, hk₀, hl⟩ := forall₂_mem_right (liftClause_some hc).1 hk'
  exact ⟨k₀, hk₀, k', hl, hkk.symm⟩

/-- The filter of a clause read back reads only variables of each conjunction of guards, if it is bound. -/
theorem filter_bound {c' : eval.Clause V} (hconj : ConjOk c') (hb : Bound S ∅ c') {π : Draft.EGuards S.voc.toNames}
    {φ : Option (Draft.Filter S.voc.toNames)} (he : clauseBack S c' = .guarded π φ) {κ : Draft.EGuard S.voc.toNames}
    (hκ : κ ∈ π.toList) : ∀ f ∈ φ, f.fv ⊆ Fin.guardVars κ := by
  rcases clauseBack_eq S hconj with ⟨_, he'⟩ | ⟨π', he', hπ⟩
  · rw [he'] at he; cases he
  rw [he'] at he
  cases he
  have : κ.toList ∈ c'.guards.val.map fun κ => κ.val.map (Atom.abs S) := by
    rw [← hπ]; exact List.mem_map_of_mem hκ
  obtain ⟨k', hk', hkk⟩ := List.mem_map.1 this
  intro f hf x hx
  cases hf
  rcases hb.2 k' hk' hx with h | ⟨γ, hγ, h⟩
  · cases h
  refine ⟨Atom.abs S γ, by rw [← hkk]; exact List.mem_map_of_mem hγ, ?_⟩
  cases γ with
  | Pred q args => exact ⟨.var x, List.mem_map.2 ⟨_, h, rfl⟩, by simp [Draft.GArg.term, Draft.Term.vars]⟩
  | Eq y v => exact h

mutual
/-- A term that the engine may evaluate gives its functions their numbers of arguments. -/
theorem termOk_arity : ∀ (t : eval.Term V), TermOk S t → (Term.abs S t).ArityOK S.voc
  | .Var _, _ => by simp [Term.abs, Draft.Term.ArityOK]
  | .Const _, _ => by simp [Term.abs, Draft.Term.ArityOK]
  | .App f ts, h => by
    rw [TermOk] at h
    simp only [Term.abs, Draft.Term.ArityOK]
    exact ⟨h.2.1, fun t ht => termsOk_arity ts h.2.2 t ht⟩
theorem termsOk_arity : ∀ (ts : eval.Terms V), TermsOk S ts → ∀ t ∈ Terms.abs S ts, t.ArityOK S.voc
  | .Nil, _, t, ht => by simp [Terms.abs] at ht
  | .Cons u ts, h, t, ht => by
    rw [TermsOk] at h
    simp only [Terms.abs, List.mem_cons] at ht
    rcases ht with rfl | ht
    · exact termOk_arity u h.1
    · exact termsOk_arity ts h.2 t ht
end

theorem rule_terms {l : Efc.Core.Loaded} {r : Efc.Core.Rule} (hr : r ∈ Efc.Check.rules l.prog) {t : Efc.Core.Term}
    (ht : t ∈ r.args) : t ∈ Efc.RunCheck.allTerms l := by
  unfold Efc.RunCheck.allTerms
  exact List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨r, hr, List.mem_append_left _ ht⟩))

/-! ### Levels -/

/-- The levels that the check computes, on positions of the paper. -/
def lvlOf (lv : List ((ℕ × ℕ) × ℕ)) (q : U32 × ℕ) : ℕ := Efc.Check.levelOf lv (q.1.val, q.2)

theorem levelsOk_mem {fs : List Efc.Check.Flow} {lv : List ((ℕ × ℕ) × ℕ)}
    (h : Efc.Check.levelsOk fs lv = true) {f : Efc.Check.Flow} (hf : f ∈ fs) :
    Efc.Check.levelOf lv f.src + (if f.fresh then 1 else 0) ≤ Efc.Check.levelOf lv f.dst := by
  simp only [Efc.Check.levelsOk, List.all_eq_true, decide_eq_true_eq] at h
  exact h f hf

/-- **A term whose flows the check verified flows with the levels.** -/
theorem flowOk_term (stable : ℕ → Bool) {fs : List Efc.Check.Flow} {lv : List ((ℕ × ℕ) × ℕ)}
    (hlv : Efc.Check.levelsOk fs lv = true) {c₀ : Efc.Core.Clause} {k₀ : List Efc.Core.Atom}
    (hk₀ : k₀ ∈ c₀.guards) {k' : alloc.vec.Vec (eval.Atom V)} (hk : liftList liftAtom k₀ = some k')
    {κ : Draft.EGuard S.voc.toNames} (hκ : κ.toList = k'.val.map (Atom.abs S)) {t₀ : Efc.Core.Term}
    {t' : eval.Term V} (ht : liftTerm t₀ = some t') (p : U32) (j : ℕ)
    (hfs : Efc.Check.termFlows stable c₀ (p.val, j) t₀ ⊆ fs) :
    Fin.FlowOk (stabOf stable) (lvlOf lv) κ (Term.abs S t') p j := by
  intro x hx q i hat
  obtain ⟨n, hn, h⟩ := term_vars S ht x hx
  obtain ⟨n', hn', hpos⟩ := at_guardPos S hk₀ hk hκ hat
  have : n' = n := by rw [← (u32_some hn').1, (u32_some h).1]
  subst this
  have hmem : (⟨(q.val, i), (p.val, j), !Efc.Check.stableTerm stable t₀⟩ : Efc.Check.Flow) ∈ fs := by
    apply hfs
    simp only [Efc.Check.termFlows, List.mem_flatMap, List.mem_map]
    exact ⟨n', hn, (q.val, i), hpos, rfl⟩
  have hle := levelsOk_mem hlv hmem
  simp only [lvlOf]
  split
  · simp only at hle; split at hle <;> omega
  · rename_i hns
    have hst : Efc.Check.stableTerm stable t₀ = false := by
      by_contra hc
      exact hns fun f hf => stable_funs S stable ht (by simpa using hc) f hf
    simpa [hst] using hle

/-! ### What `flowOk` says -/

open Efc.Core Efc.Check in
structure FlowPasses (l : Loaded) (stable : ℕ → Bool) : Prop where
  secLevels : ∀ s ∈ l.prog.sections,
    levelsOk (sectionFlows stable l s) (Efc.Check.levels (sectionFlows stable l s)) = true
  defLevels : levelsOk (sectionFlows stable l ⟨false, []⟩)
    (Efc.Check.levels (sectionFlows stable l ⟨false, []⟩)) = true
  ruleRows : ∀ s ∈ l.prog.sections, ∀ r ∈ s.rules, guardsRows l.rels r.trigger = true
  defRows : ∀ d ∈ l.prog.defs, ∀ c, defClause d = some c → guardsRows l.rels c = true
  ruleBare : ∀ s ∈ l.prog.sections, ∀ r ∈ s.rules, r.trigger.guards = [] →
    termsVars r.args = [] ∧ filterVars r.trigger.filter = []
  letBare : ∀ p cols c, Def.let_ p cols c ∈ l.prog.defs → c.guards = [] → cols = []
  tableBare : ∀ p cols c r, Def.table p cols c r ∈ l.prog.defs → c.guards = [] → cols = []
  laggedBare : ∀ p cols a b c, Def.lagged p cols a b c ∈ l.prog.defs → c.guards = [] → cols = []
  laggedRows : ∀ p cols a b c, Def.lagged p cols a b c ∈ l.prog.defs → guardsRows l.rels c = true
  aggGuards : ∀ p f args groups vars c, Def.agg p f args groups vars c ∈ l.prog.defs → c.guards ≠ []

open Efc.Core Efc.Check in
theorem flowPasses {l : Loaded} {stable : ℕ → Bool} (h : flowOk l stable = true) : FlowPasses l stable := by
  simp only [flowOk, flowConds, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at h
  obtain ⟨h1, h0, ⟨h2, h3⟩, ⟨h4, h5⟩, h7, h6⟩ := h
  simp only [List.all_eq_true] at h1 h2 h3 h4 h5 h6 h7
  refine ⟨fun s hs => h1 s hs, h0, fun s hs r hr => h2 s hs r hr,
    fun d hd c hc => ?_, fun s hs r hr hg => ?_, fun p cols c hd hg => ?_,
    fun p cols c r hd hg => ?_, fun p cols a b c hd hg => ?_, fun p cols a b c hd => ?_,
    fun p f args groups vars c hd hg => ?_⟩
  · have := h3 d hd; rw [hc] at this; simpa using this
  · have := h4 s hs r hr
    simp only [hg, List.isEmpty_nil, Bool.not_true, Bool.false_or, Bool.and_eq_true,
      List.isEmpty_iff] at this
    exact this
  · have := h5 _ hd; simpa [hg] using this
  · have := h5 _ hd; simpa [hg] using this
  · have := h5 _ hd; simpa [hg] using this
  · exact h7 _ hd
  · have := h6 _ hd; simp [hg] at this

/-! ### Rules -/

/-- The relations of rows. -/
def rowNames (l : Efc.Core.Loaded) : Set U32 := {q | (Efc.Check.width l.rels q.val).isSome = true}

theorem guardIn_back {l : Efc.Core.Loaded} {c₀ : Efc.Core.Clause}
    (hrows : Efc.Check.guardsRows l.rels c₀ = true) {k₀ : List Efc.Core.Atom} (hk₀ : k₀ ∈ c₀.guards)
    {k' : alloc.vec.Vec (eval.Atom V)} (hk : liftList liftAtom k₀ = some k')
    {κ : Draft.EGuard S.voc.toNames} (hκ : κ.toList = k'.val.map (Atom.abs S)) : Fin.GuardIn (rowNames l) κ := by
  intro γ hγ q args hq
  subst hq
  rw [hκ, List.mem_map] at hγ
  obtain ⟨a', ha', hab⟩ := hγ
  obtain ⟨a₀, ha₀, hl⟩ := forall₂_mem_right (liftList_some hk) ha'
  cases a₀ with
  | eq y v =>
    simp only [liftAtom, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hl
    obtain ⟨y', _, rfl⟩ := hl
    simp [Atom.abs] at hab
  | pred q₀ args₀ =>
    simp only [liftAtom, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hl
    obtain ⟨q', hq, args', _, rfl⟩ := hl
    simp only [Atom.abs, Draft.Atom.pred.injEq] at hab
    obtain ⟨rfl, -⟩ := hab
    simp only [Efc.Check.guardsRows, List.all_eq_true, List.mem_flatten] at hrows
    have := hrows _ ⟨k₀, hk₀, ha₀⟩
    simp only at this
    show (Efc.Check.width l.rels q'.val).isSome = true
    rw [(u32_some hq).1]; exact this

mutual
theorem termVars_sub : ∀ {ts : List Efc.Core.Term} {t : Efc.Core.Term}, t ∈ ts →
    ∀ n ∈ Efc.Check.termVars t, n ∈ Efc.Check.termsVars ts
  | [], _, h, _, _ => by cases h
  | u :: ts, t, h, n, hn => by
    simp only [Efc.Check.termsVars, List.mem_append]
    rcases List.mem_cons.1 h with rfl | h
    · exact .inl hn
    · exact .inr (termVars_sub h n hn)
end

theorem guards_nil {c₀ : Efc.Core.Clause} {c' : eval.Clause V} (hc : liftClause c₀ = some c')
    (h : c'.guards.val = []) : c₀.guards = [] := by
  have hg := (liftClause_some hc).1
  rw [h] at hg
  exact List.forall₂_nil_right_iff.1 hg

theorem liftRule_some {r₀ : Efc.Core.Rule} {r' : engine.Rule V} (h : liftRule r₀ = some r') :
    u32 r₀.event = some r'.event ∧ liftTerms r₀.args = some r'.args ∧
      liftClause r₀.trigger = some r'.trigger := by
  simp only [liftRule, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at h
  obtain ⟨_, h1, _, h2, _, _, _, h3, rfl⟩ := h
  exact ⟨h1, h2, h3⟩

section
variable {l : Efc.Core.Loaded} (stable : ℕ → Bool) (hF : FlowPasses l stable) (hP : Efc.Check.ok l = true) (hA : AggArity S l)
  {s₀ : Efc.Core.Section} (hs₀ : s₀ ∈ l.prog.sections) (hfix : s₀.fixpoint = true)

/-- The levels of the section `s₀`. -/
def secLevels (l : Efc.Core.Loaded) (s₀ : Efc.Core.Section) : List ((ℕ × ℕ) × ℕ) :=
  Efc.Check.levels (Efc.Check.sectionFlows stable l s₀)

include hF hP hA hs₀ in
/-- **A rule of a section, read back, flows with the levels of its section.** -/
theorem ruleFlows_back {r₀ : Efc.Core.Rule} (hr₀ : r₀ ∈ s₀.rules) {r' : engine.Rule V}
    (hl : liftRule r₀ = some r') (k : ℕ) (B₀ : Set V) (tms : List (Draft.Term S.voc.toNames))
    (htms : ∀ t ∈ Terms.abs S r'.args, t ∈ tms ∧ t.consts ⊆ B₀)
    (hcc : Fin.ConstsIn B₀ (clauseBack S r'.trigger)) :
    Fin.RuleFlows (rowNames l) (stabOf stable) (lvlOf (secLevels stable l s₀)) B₀ tms (ruleBack S k r') := by
  obtain ⟨he, ha, hc⟩ := liftRule_some hl
  have hPs := EnfflashVerified.passes hP
  have hconj : ConjOk r'.trigger := conjOk_lift hc (hPs.conjRules r₀ (by
    simp only [Efc.Check.rules, List.mem_flatMap]; exact ⟨s₀, hs₀, hr₀⟩))
  have hlv := hF.secLevels s₀ hs₀
  have hr₀' : r₀ ∈ Efc.Check.rules l.prog := by
    simp only [Efc.Check.rules, List.mem_flatMap]; exact ⟨s₀, hs₀, hr₀⟩
  have hbd := bound_filter S hc (hA.2.2.binds.rules r₀ hr₀')
  have hto : TermsOk S r'.args := termsOk_lift ha fun t ht => hA.2.2.fns t (rule_terms hr₀' ht)
  refine ⟨?_, hcc, fun t ht => ⟨(htms t ht).1, (htms t ht).2, termsOk_arity S _ hto t ht⟩, ?_⟩
  · unfold Fin.ClauseFlows
    split
    · rename_i π φ hπ
      intro κ hκ
      obtain ⟨k₀, hk₀, k', hk, hκe⟩ := guard_src S hc hconj hπ hκ
      refine ⟨guardIn_back S (hF.ruleRows s₀ hs₀ r₀ hr₀) hk₀ hk hκe, fun j t ht => ?_, filter_bound S hconj hbd hπ hκ⟩
      obtain ⟨t₀, t', hj, ht', rfl⟩ := terms_get S ha j t ht
      refine flowOk_term S stable hlv hk₀ hk hκe ht' r'.event j ?_
      intro f hf
      simp only [Efc.Check.sectionFlows, List.mem_append, List.mem_flatMap]
      refine .inl ⟨r₀, hr₀, ?_⟩
      simp only [Efc.Check.ruleFlows, List.mem_flatMap]
      refine ⟨(t₀, j), List.mk_mem_zipIdx_iff_getElem?.2 hj, ?_⟩
      rwa [← (u32_some he).1]
    · rename_i φ hφ
      rcases clauseBack_eq S hconj with ⟨hn, _⟩ | ⟨π, he', _⟩
      · have hbare := hF.ruleBare s₀ hs₀ r₀ hr₀ (guards_nil hc hn)
        intro t ht
        obtain ⟨t₀, t', ht₀, ht', rfl⟩ := terms_mem S ha ht
        ext x
        simp only [Set.mem_empty_iff_false, iff_false]
        intro hx
        obtain ⟨n, hn, _⟩ := term_vars S ht' x hx
        have := termVars_sub ht₀ n hn
        rw [hbare.1] at this; cases this
      · rw [he'] at hφ; cases hφ
  · intro φ hφ
    rcases clauseBack_eq S hconj with ⟨hn, he'⟩ | ⟨π, he', _⟩
    · have hbare := hF.ruleBare s₀ hs₀ r₀ hr₀ (guards_nil hc hn)
      rw [he'] at hφ
      cases hφ
      ext x
      simp only [Set.mem_empty_iff_false, iff_false]
      intro hx
      obtain ⟨n, hn, _⟩ := filter_vars S (liftClause_some hc).2 x hx
      rw [hbare.2] at hn; cases hn
    · rw [he'] at hφ; cases hφ

end

/-! ### Definitions -/

theorem termFlows_var (s s' : ℕ → Bool) (c : Efc.Core.Clause) (dst : ℕ × ℕ) (n : ℕ) :
    Efc.Check.termFlows s c dst (.var n) = Efc.Check.termFlows s' c dst (.var n) := by
  simp [Efc.Check.termFlows, Efc.Check.stableTerm]

theorem colTerms_get {xs : List U32} {j : ℕ} {t : Draft.Term S.voc.toNames}
    (h : (Fin.colTerms (colsBack S xs))[j]? = some t) : ∃ x, xs[j]? = some x ∧ t = .var x := by
  simp only [Fin.colTerms, colsBack, List.map_map, List.getElem?_map, Option.map_eq_some_iff,
    Function.comp] at h
  obtain ⟨x, hx, rfl⟩ := h
  exact ⟨x, hx, rfl⟩

/-- **The columns of a let or a table, read back, flow with the levels.** -/
theorem colFlows_back {l : Efc.Core.Loaded} (stable : ℕ → Bool) {fs : List Efc.Check.Flow}
    {lv : List ((ℕ × ℕ) × ℕ)} (hlv : Efc.Check.levelsOk fs lv = true) {c₀ : Efc.Core.Clause}
    {c' : eval.Clause V} (hc : liftClause c₀ = some c') (hconj : ConjOk c') {p₀ : ℕ} {p' : U32}
    (hp : u32 p₀ = some p') {cols : List ℕ} {xs : alloc.vec.Vec U32} (hxs : liftList u32 cols = some xs)
    (hrows : Efc.Check.guardsRows l.rels c₀ = true) (hbare : c₀.guards = [] → cols = [])
    (hbd : Bound S ∅ c')
    (hsub : ∀ f ∈ cols.zipIdx.flatMap (fun (x, j) => Efc.Check.termFlows (fun _ => false) c₀ (p₀, j) (.var x)),
      f ∈ fs) :
    Fin.ClauseFlows (rowNames l) (stabOf stable) (lvlOf lv) (clauseBack S c') p'
      (Fin.colTerms (colsBack S xs.val)) := by
  have hf := liftList_some hxs
  unfold Fin.ClauseFlows
  split
  · rename_i π φ hπ
    intro κ hκ
    obtain ⟨k₀, hk₀, k', hk, hκe⟩ := guard_src S hc hconj hπ hκ
    refine ⟨guardIn_back S hrows hk₀ hk hκe, fun j t ht => ?_, filter_bound S hconj hbd hπ hκ⟩
    obtain ⟨x, hx, rfl⟩ := colTerms_get S ht
    rcases forall₂_getElem? hf j with ⟨_, h2⟩ | ⟨n, x', h1, h2, h3⟩
    · rw [h2] at hx; cases hx
    rw [h2] at hx; cases hx
    have hlt : liftTerm (.var n) = some (eval.Term.Var x : eval.Term V) := by simp [liftTerm, h3]
    refine flowOk_term S stable hlv hk₀ hk hκe hlt p' j ?_
    intro f hfm
    apply hsub
    simp only [List.mem_flatMap]
    refine ⟨(n, j), List.mk_mem_zipIdx_iff_getElem?.2 h1, ?_⟩
    rw [termFlows_var _ stable, ← (u32_some hp).1]; exact hfm
  · rename_i φ hφ
    rcases clauseBack_eq S hconj with ⟨hn, _⟩ | ⟨π, he', _⟩
    · have := hbare (guards_nil hc hn)
      subst this
      have : xs.val = [] := List.forall₂_nil_left_iff.1 hf
      intro t ht
      rw [this] at ht
      simp [Fin.colTerms, colsBack] at ht
    · rw [he'] at hφ; cases hφ

theorem guardPos_all {c : Efc.Core.Clause} {n : ℕ} {s : ℕ × ℕ} (h : s ∈ Efc.Check.guardPos c n) :
    s ∈ Efc.Check.allGuardPos c := by
  simp only [Efc.Check.guardPos, List.mem_flatMap] at h
  obtain ⟨a, ha, hs⟩ := h
  simp only [Efc.Check.allGuardPos, List.mem_flatMap]
  refine ⟨a, ha, ?_⟩
  cases a with
  | eq => cases hs
  | pred q args =>
    simp only [List.mem_filterMap] at hs
    obtain ⟨⟨g, i⟩, hgi, he⟩ := hs
    refine List.mem_filterMap.2 ⟨(g, i), hgi, ?_⟩
    cases g with
    | val => cases he
    | var y =>
      simp only at he
      split at he
      · exact he
      · cases he

/-- **The columns of an aggregation, read back**: those of its results have levels above those of its guards, those of the
    variables that it groups by levels not below those of these variables in the guards. -/
theorem aggFlows_back {l : Efc.Core.Loaded} {fs : List Efc.Check.Flow}
    {lv : List ((ℕ × ℕ) × ℕ)} (hlv : Efc.Check.levelsOk fs lv = true) {c₀ : Efc.Core.Clause}
    {c' : eval.Clause V} (hc : liftClause c₀ = some c') (hconj : ConjOk c') {p₀ : ℕ} {p' : U32}
    (hp : u32 p₀ = some p') (hrows : Efc.Check.guardsRows l.rels c₀ = true) (hg : c₀.guards ≠ [])
    (hbd : Bound S ∅ c') {groups : List ℕ} {gs : alloc.vec.Vec U32} (hgs : liftList u32 groups = some gs)
    (hsub : ∀ j < (Efc.Check.width l.rels p₀).getD 0, groups.length ≤ j → ∀ s ∈ Efc.Check.allGuardPos c₀,
      (⟨s, (p₀, j), true⟩ : Efc.Check.Flow) ∈ fs)
    (hsubg : ∀ f ∈ groups.zipIdx.flatMap (fun (x, j) => Efc.Check.termFlows (fun _ => false) c₀ (p₀, j) (.var x)), f ∈ fs)
    (n : ℕ) (hn : n ≤ (Efc.Check.width l.rels p₀).getD 0) :
    Fin.AggFlows (rowNames l) (lvlOf lv) (clauseBack S c') p' gs.val n := by
  unfold Fin.AggFlows
  split
  · rename_i π φ hπ
    intro κ hκ
    obtain ⟨k₀, hk₀, k', hk, hκe⟩ := guard_src S hc hconj hπ hκ
    refine ⟨guardIn_back S hrows hk₀ hk hκe, fun x q i hat j hj hjg => ?_, fun x q i hat j hj => ?_, filter_bound S hconj hbd hπ hκ⟩
    · obtain ⟨m, _, hpos⟩ := at_guardPos S hk₀ hk hκe hat
      rw [← (liftList_some hgs).length_eq] at hjg
      have := levelsOk_mem hlv (hsub j (by omega) hjg _ (guardPos_all hpos))
      simp only [lvlOf, if_true] at this ⊢
      rwa [(u32_some hp).1]
    · obtain ⟨m, hm, hpos⟩ := at_guardPos S hk₀ hk hκe hat
      rcases forall₂_getElem? (liftList_some hgs) j with ⟨_, h2⟩ | ⟨m', x', h1, h2, h3⟩
      · rw [h2] at hj; cases hj
      rw [h2] at hj; cases hj
      obtain rfl : m = m' := (u32_inj hm h3).1 rfl
      have := levelsOk_mem hlv (hsubg ⟨(q.val, i), (p₀, j), false⟩ (List.mem_flatMap.2
        ⟨(m, j), List.mk_mem_zipIdx_iff_getElem?.2 h1, by
          simp only [Efc.Check.termFlows, Efc.Check.termVars, Efc.Check.stableTerm, List.flatMap_cons, List.flatMap_nil,
            List.append_nil, Bool.not_true]
          exact List.mem_map.2 ⟨_, hpos, rfl⟩⟩))
      simp only [lvlOf, Bool.false_eq_true, if_false, Nat.add_zero] at this ⊢
      rwa [(u32_some hp).1]
  · rename_i φ hφ
    rcases clauseBack_eq S hconj with ⟨hn', _⟩ | ⟨π, he', _⟩
    · exact hg (guards_nil hc hn')
    · rw [he'] at hφ; cases hφ

/-- The parts of `DefFlows` that are not about flows: constants, terms, aggregations. -/
def DefExtras (B₀ : Set V) (tms : List (Draft.Term S.voc.toNames)) (ags : List (U32 × ℕ × List (Draft.Term S.voc.toNames)))
    (doms : List (Set U32)) : Draft.Item S.voc.toNames → Prop
  | .let_ _ false _ cols c => Fin.ConstsIn B₀ c ∧ ∀ t ∈ Fin.colTerms cols, t ∈ tms
  | .table _ false _ cols _ a _ => Fin.ConstsIn B₀ a ∧ ∀ t ∈ Fin.colTerms cols, t ∈ tms
  | .agg _ _ _ g ss _ ys c => Fin.ConstsIn B₀ c ∧ (g, ys.length, ss) ∈ ags ∧
      ∀ π φs, c = .guarded π φs → ∀ κ ∈ π.toList, Fin.guardVars κ ∈ doms
  | _ => True

theorem defFlows_sub {l : Efc.Core.Loaded} (stable : ℕ → Bool) {s₀ : Efc.Core.Section}
    {d₀ : Efc.Core.Def} (hd₀ : d₀ ∈ l.prog.defs) :
    ∀ f ∈ Efc.Check.defFlows l.rels d₀, f ∈ Efc.Check.sectionFlows stable l s₀ := by
  intro f hf
  simp only [Efc.Check.sectionFlows, List.mem_append, List.mem_flatMap]
  exact .inr ⟨d₀, hd₀, hf⟩

section
variable {R : Type} {l : Efc.Core.Loaded} (stable : ℕ → Bool) (hF : FlowPasses l stable)
  (hP : Efc.Check.ok l = true) (hA : AggArity S l)
  {s₀ : Efc.Core.Section} (hs₀ : s₀ ∈ l.prog.sections) (hfix : s₀.fixpoint = true)

include hF hP hA in
/-- **A definition, read back, flows with the levels of a section** (or of the definitions
    alone, `⟨false, []⟩`), whose levels the check verified. -/
theorem defFlows_back
    (hlv : Efc.Check.levelsOk (Efc.Check.sectionFlows stable l s₀) (secLevels stable l s₀) = true)
    {d₀ : Efc.Core.Def} (hd₀ : d₀ ∈ l.prog.defs) {d' : engine.Def V}
    (hl : liftDef d₀ = some d') (win : U32 → Option (ℕ × Option ℕ)) (B₀ : Set V) (tms : List (Draft.Term S.voc.toNames))
    (ags : List (U32 × ℕ × List (Draft.Term S.voc.toNames))) (doms : List (Set U32))
    (hx : DefExtras S B₀ tms ags doms (defBack S win d')) :
    Fin.DefFlows (rowNames l) (stabOf stable) (lvlOf (secLevels stable l s₀)) B₀ tms ags doms
      (defBack S win d') := by
  have hPs := EnfflashVerified.passes hP
  have hsub := defFlows_sub stable (s₀ := s₀) hd₀
  cases defLift hl with
  | @table p cols a r p' cols' a' r' hp hcols ha _ =>
    have hconj := conjOk_lift ha (hPs.conjDefs _ hd₀ a (by cases r <;> simp [Efc.Check.defClauses]))
    refine ⟨colFlows_back S stable hlv ha hconj hp hcols (hF.defRows _ hd₀ a rfl)
      (hF.tableBare p cols a r hd₀)
      (bound_filter S ha (hA.2.2.binds.defs _ hd₀ a (by cases r <;> simp [Efc.Check.defClauses]))) (fun f hf => hsub f ?_), hx.1, hx.2⟩
    simpa [Efc.Check.defFlows] using hf
  | lagged => trivial
  | @let_ p cols c p' cols' c' hp hcols hc =>
    have hconj := conjOk_lift hc (hPs.conjDefs _ hd₀ c (by simp [Efc.Check.defClauses]))
    refine ⟨colFlows_back S stable hlv hc hconj hp hcols (hF.defRows _ hd₀ c rfl)
      (hF.letBare p cols c hd₀)
      (bound_filter S hc (hA.2.2.binds.defs _ hd₀ c (by simp [Efc.Check.defClauses]))) (fun f hf => hsub f ?_), hx.1, hx.2⟩
    simpa [Efc.Check.defFlows] using hf
  | @agg p f args groups vars c p' f' args' groups' vars' c' hp hf hargs hgroups _ hc =>
    have hconj := conjOk_lift hc (hPs.conjDefs _ hd₀ c (by simp [Efc.Check.defClauses]))
    have hdef := hPs.defOk _ hd₀
    simp only [Efc.Check.defOk] at hdef
    have hglen : groups'.val.length = groups.length := (liftList_some hgroups).length_eq.symm
    have har := hA.1 p f args groups vars c hd₀ f' hf
    refine ⟨⟨aggFlows_back S hlv hc hconj hp (hF.defRows _ hd₀ c rfl) (hF.aggGuards _ _ _ _ _ _ hd₀)
      (bound_filter S hc (hA.2.2.binds.defs _ hd₀ c (by simp [Efc.Check.defClauses])))
      hgroups (fun j hj hjg s hs => hsub _ ?_) (fun f hf => hsub f (List.mem_append_left _ hf)) _ ?_, ?_⟩, hx⟩
    · refine List.mem_append_right _ (List.mem_flatMap.2 ⟨j, ?_, List.mem_map.2 ⟨s, hs, rfl⟩⟩)
      refine List.mem_of_getElem? (i := j - groups.length) ?_
      rw [List.getElem?_drop, Nat.add_sub_cancel' hjg, List.getElem?_range hj]
    · have h1 : (freshVars groups'.val (S.ι' f').2).length ≤ (S.ι' f').2 := List.length_take_le _ _
      have h2 : (colsBack S (groups'.val ++ freshVars groups'.val (S.ι' f').2)).length =
          groups'.val.length + (freshVars groups'.val (S.ι' f').2).length := by simp [colsBack]
      rw [h2]
      refine (Nat.add_le_add_left h1 _).trans ?_
      rw [har, hglen]
      split at hdef
      · rename_i w hw
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hdef
        simp only [hw, Option.getD_some]
        omega
      · simp at hdef
    · simp [colsBack, List.map_map, Function.comp_def]

end

/-! ### The program read back -/

section
variable {R : Type} (table : ℕ → table.Table V R) {l : Efc.Core.Loaded} {prog : engine.Program V}
  {kinds : List (eval.Relation V R)} {ws : List (U32 × U64 × Option U64)} {tpv : Ext.Place → V}
  (hok : Efc.Check.ok l = true) (hA : AggArity S l) (hp : liftProgram l.prog = some prog)
  (hk : liftRels table l.rels = some kinds)

include hok hA hp hk in
/-- The sections of the program read back are those of the engine, rule by rule. -/
theorem sections_back : ∀ s' ∈ (Draft.sections (readback S l prog kinds ws tpv).prog.items none), ∃ s ∈ prog.sections.val,
    s'.1 = (if s.fixpoint then .fixpoint else .once) ∧ ∀ it ∈ s'.2, ∃ r ∈ s.rules.val, ∃ k, it = ruleBack S k r := by
  have hsec : (Draft.sections (readback S l prog kinds ws tpv).prog.items none) =
      Draft.sections (secItems S 0 prog.sections.val) none := by
    show Draft.sections (_ ++ _) none = _
    refine sectionsAux_nonsec _ _ fun it hit => ?_
    obtain ⟨p, _, hi⟩ := List.mem_filterMap.1 hit
    rcases itemOf_cases S hi with ⟨d, _, _, rfl⟩ | ⟨t, _, _, rfl⟩
    · cases d <;> exact ⟨rfl, fun _ h => by cases h⟩
    · exact ⟨rfl, fun _ h => by cases h⟩
  rw [hsec]
  have key : ∀ (ss : List (engine.Section V)) (k : ℕ), ∀ s' ∈ Draft.sections (secItems S k ss) none,
      ∃ s ∈ ss, s'.1 = (if s.fixpoint then .fixpoint else .once) ∧
        ∀ it ∈ s'.2, ∃ r ∈ s.rules.val, ∃ k, it = ruleBack S k r := by
    intro ss
    induction ss with
    | nil => intro k s' hs'; simp [secItems, Draft.sections] at hs'
    | cons s ss ih =>
      intro k s' hs'
      rw [sectionsAux_secItems] at hs'
      rcases List.mem_cons.1 hs' with rfl | hs'
      · refine ⟨s, List.mem_cons_self, rfl, fun it hit => ?_⟩
        obtain ⟨⟨r, i⟩, hri, rfl⟩ := List.mem_map.1 hit
        have := List.mk_mem_zipIdx_iff_le_and_getElem?_sub.1 hri
        exact ⟨r, List.mem_of_getElem? this.2, i, rfl⟩
      · obtain ⟨s'', hs'', h⟩ := ih _ s' hs'
        exact ⟨s'', List.mem_cons_of_mem _ hs'', h⟩
  exact key _ 0

include hok hA hp hk in
/-- The definitions of the program read back. -/
theorem defs_back : ∀ d ∈ (defsOf (readback S l prog kinds ws tpv).prog),
    (∃ d₀ ∈ l.prog.defs, ∃ d', liftDef d₀ = some d' ∧ d.2 = defBack S (winOf ws) d') ∨
      ∃ t ∈ testsOf kinds, d.2 = testBack S t := by
  intro d hd
  obtain ⟨hdefs, _, _⟩ := liftProgram_some hp
  simp only [defsOf, readback, List.mem_filterMap, List.mem_append,
    Option.map_eq_some_iff] at hd
  obtain ⟨it, hit, q, hq, rfl⟩ := hd
  rcases hit with hit | hit
  · obtain ⟨p, _, hi⟩ := hit
    rcases itemOf_cases S hi with ⟨d', hd', _, rfl⟩ | ⟨t, ht, _, rfl⟩
    · obtain ⟨d₀, hd₀, hl⟩ := forall₂_mem_right hdefs hd'
      exact .inl ⟨d₀, hd₀, d', hl, rfl⟩
    · exact .inr ⟨t, ht, rfl⟩
  · rw [secItems_defName S _ _ it hit] at hq; cases hq

include hk in
theorem test_notRow {t : TestDef V} (ht : t ∈ testsOf kinds) : t.1 ∉ rowNames l := by
  obtain ⟨a', _, hka⟩ := testsOf_name ht
  rcases liftRels_get hk t.1.val with ⟨_, h2⟩ | ⟨r, k, h1, h2, h3⟩
  · rw [h2] at hka; cases hka
  rw [h2] at hka; cases hka
  obtain ⟨args, c₀, rfl, _⟩ := liftRel_test h3
  simp [rowNames, Efc.Check.width, h1]

end

/-- The parts of `RuleFlows` that are not about flows. -/
def RuleExtras (B₀ : Set V) (tms : List (Draft.Term S.voc.toNames)) : Draft.Item S.voc.toNames → Prop
  | .rule _ _ _ ts _ _ c _ => Fin.ConstsIn B₀ c ∧ ∀ t ∈ ts, t ∈ tms ∧ t.consts ⊆ B₀
  | _ => True

theorem levelOf_le (lv : List ((ℕ × ℕ) × ℕ)) (q : ℕ × ℕ) :
    Efc.Check.levelOf lv q ≤ (lv.map (·.2)).sum := by
  unfold Efc.Check.levelOf
  cases h : lv.find? (·.1 == q) with
  | none => simp
  | some e =>
    simp only [Option.map_some, Option.getD_some]
    exact List.le_sum_of_mem (List.mem_map_of_mem (List.mem_of_find?_eq_some h))

section
variable {R : Type} (table : ℕ → table.Table V R) {l : Efc.Core.Loaded} {prog : engine.Program V}
  {kinds : List (eval.Relation V R)} {ws : List (U32 × U64 × Option U64)} {tpv : Ext.Place → V}
  (hok : Efc.Check.ok l = true) (hA : AggArity S l) (hp : liftProgram l.prog = some prog)
  (hk : liftRels table l.rels = some kinds)

include hok hA hp hk in
/-- **The `fixpoint` sections of the program read back end**, for a program that passes
    `Efc.Check.flowOk` with the functions `stable`, if these are stable and the base values
    `B₀` are finite and hold the constants of the program, the values of the events given
    (of relations of rows), of the tables and of what was caused or suppressed before. -/
theorem readback_sections_end (stable : ℕ → Bool) (hflow : Efc.Check.flowOk l stable = true)
    (O : Paper.StabOrder S.voc) (hstab : ∀ f ∈ stabOf stable, Paper.Stable O f)
    (B₀ : Set V) (hB : B₀.Finite) (tms : List (Draft.Term S.voc.toNames))
    (ags : List (U32 × ℕ × List (Draft.Term S.voc.toNames))) (doms : List (Set U32)) (hdoms : ∀ F ∈ doms, F.Finite)
    (hx : ∀ d ∈ (defsOf (readback S l prog kinds ws tpv).prog), DefExtras S B₀ tms ags doms d.2)
    (hrx : ∀ s' ∈ (Draft.sections (readback S l prog kinds ws tpv).prog.items none), ∀ it ∈ s'.2, RuleExtras S B₀ tms it)
    {s' : Draft.SecKind × List (Draft.Item S.voc.toNames)} (hs' : s' ∈ (Draft.sections (readback S l prog kinds ws tpv).prog.items none))
    (hfix : s'.1 = .fixpoint) (last : Bool) (len : ℕ) (T : Draft.Tables S.voc) (τ : ℕ)
    (D : Set (Draft.REv S.voc)) (hD : ∀ e ∈ D, e.1 ∈ rowNames l → ∀ d ∈ e.2, d ∈ B₀)
    (hT : ∀ q t row, (t, row) ∈ T q → ∀ d ∈ row, d ∈ B₀) (x : Ext.Acts S.voc)
    (hx0 : ∀ e ∈ x.2.1 ∪ x.2.2, ∀ d ∈ e.2, d ∈ B₀) :
    (Draft.repeatUntilUnchanged (Ext.pass (readback S l prog kinds ws tpv) last len s'.2 T τ D) x).isSome := by
  have hF := flowPasses hflow
  obtain ⟨_, hsecs, _⟩ := liftProgram_some hp
  obtain ⟨s, hs, hkind, hits⟩ := sections_back S table hok hA hp hk s' hs'
  obtain ⟨s₀, hs₀, hl⟩ := forall₂_mem_right hsecs hs
  simp only [liftSection, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at hl
  obtain ⟨rs', hrs', rfl⟩ := hl
  have hfix₀ : s₀.fixpoint = true := by
    rw [hfix] at hkind; by_contra h; simp [h] at hkind
  have hrules := liftList_some hrs'
  set lv := secLevels stable l s₀
  refine Fin.section_ends (P := readback S l prog kinds ws tpv) (O := O) (stab := stabOf stable)
    (hstab := hstab) (tms := tms) (ags := ags) (doms := doms) (B₀ := B₀) (N := rowNames l)
    (lvl := lvlOf lv) (rs := s'.2) (M := (lv.map (·.2)).sum) (last := last) (len := len) (T := T)
    (τ := τ) (D := D) (hD := hD) (hT := hT) (hdefs := ?_) (hrs := ?_) hB hdoms x ?_
  · intro d hd
    rcases defs_back S table hok hA hp hk d hd with ⟨d₀, hd₀, d', hl, he⟩ | ⟨t, ht, he⟩
    · rw [he]
      have := hx d hd
      rw [he] at this
      exact defFlows_back S stable hF hok hA (hF.secLevels s₀ hs₀) hd₀ hl _ B₀ tms ags doms this
    · rw [he]
      exact test_notRow table hk ht
  · intro it hit
    obtain ⟨r, hr, k, rfl⟩ := hits it hit
    obtain ⟨r₀, hr₀, hlr⟩ := forall₂_mem_right hrules hr
    have hre := hrx s' hs' _ hit
    refine ⟨ruleFlows_back S stable hF hok hA hs₀ hr₀ hlr k B₀ tms hre.2 hre.1, ?_⟩
    intro c _ π φs _ κ _ y q i _
    exact levelOf_le lv _
  · intro e he j d hd
    exact Fin.base_W O tms ags doms B₀ _ (hx0 e he d (List.mem_of_getElem? hd))

end

/-! ### Terms, aggregations and constants of a program -/

def itemTerms : Draft.Item S.voc.toNames → List (Draft.Term S.voc.toNames)
  | .rule _ _ _ ts _ _ _ _ => ts
  | .let_ _ false _ cols _ => Fin.colTerms cols
  | .table _ false _ cols _ _ _ => Fin.colTerms cols
  | _ => []

def itemClauses : Draft.Item S.voc.toNames → List (Draft.Clause S.voc.toNames)
  | .rule _ _ _ _ _ _ c _ | .let_ _ _ _ _ c | .table _ _ _ _ _ c _ | .agg _ _ _ _ _ _ _ c => [c]
  | _ => []

def clauseConsts : Draft.Clause S.voc.toNames → Set V
  | .guarded π _ => {d | ∃ κ ∈ π.toList, d ∈ Fin.guardConsts κ}
  | .filter _ => ∅

def itemAgs : Draft.Item S.voc.toNames → List (U32 × ℕ × List (Draft.Term S.voc.toNames))
  | .agg _ _ _ g ss _ ys _ => [(g, ys.length, ss)]
  | _ => []

def itemDoms : Draft.Item S.voc.toNames → List (Set U32)
  | .agg _ _ _ _ _ _ _ (.guarded π _) => π.toList.map Fin.guardVars
  | _ => []

def tmsOf (P : Ext.XProgram S.voc) : List (Draft.Term S.voc.toNames) := P.prog.items.flatMap (itemTerms S)
def agsOf (P : Ext.XProgram S.voc) : List (U32 × ℕ × List (Draft.Term S.voc.toNames)) := P.prog.items.flatMap (itemAgs S)
def domsOf (P : Ext.XProgram S.voc) : List (Set U32) := P.prog.items.flatMap (itemDoms S)

/-- The constants of a program: of its guards and of the terms of its effects. -/
def constsOf (P : Ext.XProgram S.voc) : Set V :=
  {d | ∃ it ∈ P.prog.items, (∃ c ∈ itemClauses S it, d ∈ clauseConsts S c) ∨ ∃ t ∈ itemTerms S it, d ∈ t.consts}

theorem guardConsts_finite (κ : Draft.EGuard S.voc.toNames) : (Fin.guardConsts κ).Finite := by
  have h1 : ∀ γ : Draft.Atom S.voc.toNames, ({a | (∃ q args, ∃ c : V, γ = .pred q args ∧ Draft.GArg.val c ∈ args ∧ a = S.voc.val c) ∨
      ∃ x, ∃ c : V, γ = .eq x c ∧ a = S.voc.val c} : Set S.voc.𝔻).Finite := by
    intro γ
    cases γ with
    | pred q args =>
      refine ((List.finite_toSet args).biUnion (t := fun g => {a | ∃ c, g = Draft.GArg.val c ∧ a = S.voc.val c}) fun g _ =>
        Set.Subsingleton.finite ?_).subset ?_
      · rintro a ⟨c, h, rfl⟩ b ⟨c', h', rfl⟩
        rw [h] at h'; cases h'; rfl
      · rintro a (⟨q', args', c, he, hc, rfl⟩ | ⟨x, c, he, _⟩)
        · cases he; exact Set.mem_biUnion hc ⟨_, rfl, rfl⟩
        · cases he
    | eq y c =>
      refine (Set.finite_singleton (S.voc.val c)).subset ?_
      rintro a (⟨q', args', c', he, _⟩ | ⟨x, c', he, rfl⟩)
      · cases he
      · cases he; rfl
  refine ((List.finite_toSet κ.toList).biUnion fun γ _ => h1 γ).subset ?_
  rintro a ⟨γ, hγ, h⟩
  exact Set.mem_biUnion hγ h

theorem clauseConsts_finite (c : Draft.Clause S.voc.toNames) : (clauseConsts S c).Finite := by
  cases c with
  | guarded π φ =>
    exact ((List.finite_toSet π.toList).biUnion fun κ _ => guardConsts_finite S κ).subset
      fun d ⟨κ, hκ, hd⟩ => Set.mem_biUnion hκ hd
  | filter φ => exact Set.finite_empty

theorem constsOf_finite (P : Ext.XProgram S.voc) : (constsOf S P).Finite := by
  refine ((List.finite_toSet P.prog.items).biUnion (t := fun it =>
      (⋃ c ∈ {c | c ∈ itemClauses S it}, clauseConsts S c) ∪ ⋃ t ∈ {t | t ∈ itemTerms S it}, t.consts)
    fun it _ => (((List.finite_toSet (itemClauses S it)).biUnion fun c _ => clauseConsts_finite S c).union
      ((List.finite_toSet (itemTerms S it)).biUnion fun t _ => Draft.Term.consts_finite t))).subset ?_
  rintro d ⟨it, hit, (⟨c, hc, hd⟩ | ⟨t, ht, hd⟩)⟩
  · exact Set.mem_biUnion hit (Or.inl (Set.mem_biUnion hc hd))
  · exact Set.mem_biUnion hit (Or.inr (Set.mem_biUnion ht hd))

theorem domsOf_finite (P : Ext.XProgram S.voc) : ∀ F ∈ domsOf S P, F.Finite := by
  intro F hF
  simp only [domsOf, List.mem_flatMap] at hF
  obtain ⟨it, _, hF⟩ := hF
  unfold itemDoms at hF
  split at hF
  · obtain ⟨κ, _, rfl⟩ := List.mem_map.1 hF
    exact Fin.guardVars_finite κ
  · cases hF

theorem constsIn_of {P : Ext.XProgram S.voc} {B₀ : Set V} (hB : constsOf S P ⊆ B₀) {it : Draft.Item S.voc.toNames}
    (hit : it ∈ P.prog.items) {c : Draft.Clause S.voc.toNames} (hc : c ∈ itemClauses S it) : Fin.ConstsIn B₀ c := by
  cases c with
  | guarded π φ => exact fun κ hκ d hd => hB ⟨it, hit, .inl ⟨_, hc, κ, hκ, hd⟩⟩
  | filter φ => trivial

theorem defExtras_of {P : Ext.XProgram S.voc} {B₀ : Set V} (hB : constsOf S P ⊆ B₀) :
    ∀ d ∈ (defsOf P.prog), DefExtras S B₀ (tmsOf S P) (agsOf S P) (domsOf S P) d.2 := by
  intro d hd
  simp only [defsOf, List.mem_filterMap, Option.map_eq_some_iff] at hd
  obtain ⟨it, hit, q, _, rfl⟩ := hd
  have hterm : ∀ t ∈ itemTerms S it, t ∈ tmsOf S P := fun t ht =>
    List.mem_flatMap.2 ⟨it, hit, ht⟩
  cases it with
  | let_ ℓ filt p cols c =>
    cases filt with
    | false => exact ⟨constsIn_of S hB hit (by simp [itemClauses]), hterm⟩
    | true => trivial
  | table ℓ lag p cols w a r =>
    cases lag with
    | false => exact ⟨constsIn_of S hB hit (by simp [itemClauses]), hterm⟩
    | true => trivial
  | agg ℓ p cols g ss gs ys c =>
    refine ⟨constsIn_of S hB hit (by simp [itemClauses]), List.mem_flatMap.2 ⟨_, hit, by simp [itemAgs]⟩, ?_⟩
    rintro π φs rfl κ hκ
    exact List.mem_flatMap.2 ⟨_, hit, by simp only [itemDoms]; exact List.mem_map_of_mem hκ⟩
  | _ => trivial

theorem ruleExtras_of {P : Ext.XProgram S.voc} {B₀ : Set V} (hB : constsOf S P ⊆ B₀) :
    ∀ s' ∈ (Draft.sections P.prog.items none), ∀ it ∈ s'.2, RuleExtras S B₀ (tmsOf S P) it := by
  intro s' hs' it hit
  have hit' : it ∈ P.prog.items := by
    rcases Ext.sectionsAux_mem _ none s' hs' it hit with h | ⟨_, h, _⟩
    · exact h
    · cases h
  cases it with
  | rule ℓ α p ts dl nx c vf =>
    exact ⟨constsIn_of S hB hit' (by simp [itemClauses]), fun t ht =>
      ⟨List.mem_flatMap.2 ⟨_, hit', ht⟩, fun d hd => hB ⟨_, hit', .inr ⟨t, ht, hd⟩⟩⟩⟩
  | _ => trivial

section
variable {R : Type} (table : ℕ → table.Table V R) {l : Efc.Core.Loaded} {prog : engine.Program V}
  {kinds : List (eval.Relation V R)} {ws : List (U32 × U64 × Option U64)} {tpv : Ext.Place → V}
  (hok : Efc.Check.ok l = true) (hA : AggArity S l) (hp : liftProgram l.prog = some prog)
  (hk : liftRels table l.rels = some kinds)

include hok hA hp hk in
/-- **The `fixpoint` sections of the program read back end**, whenever the values given are
    among finitely many (`B₀`, which holds the program's constants). -/
theorem readback_fixpoints_end (stable : ℕ → Bool) (hflow : Efc.Check.flowOk l stable = true)
    (O : Paper.StabOrder S.voc) (hstab : ∀ f ∈ stabOf stable, Paper.Stable O f)
    (B₀ : Set V) (hB : B₀.Finite) (hc : constsOf S (readback S l prog kinds ws tpv) ⊆ B₀)
    {s' : Draft.SecKind × List (Draft.Item S.voc.toNames)} (hs' : s' ∈ (Draft.sections (readback S l prog kinds ws tpv).prog.items none))
    (hfix : s'.1 = .fixpoint) (last : Bool) (len : ℕ) (T : Draft.Tables S.voc) (τ : ℕ)
    (D : Set (Draft.REv S.voc)) (hD : ∀ e ∈ D, e.1 ∈ rowNames l → ∀ d ∈ e.2, d ∈ B₀)
    (hT : ∀ q t row, (t, row) ∈ T q → ∀ d ∈ row, d ∈ B₀) (x : Ext.Acts S.voc)
    (hx0 : ∀ e ∈ x.2.1 ∪ x.2.2, ∀ d ∈ e.2, d ∈ B₀) :
    (Draft.repeatUntilUnchanged (Ext.pass (readback S l prog kinds ws tpv) last len s'.2 T τ D) x).isSome :=
  readback_sections_end S table hok hA hp hk stable hflow O hstab B₀ hB _ _ _
    (domsOf_finite S _) (defExtras_of S hc) (ruleExtras_of S hc) hs' hfix last len T τ D hD hT x hx0

end

/-! ### One section, from finitely many values -/

section
variable {R : Type} (table : ℕ → table.Table V R) {l : Efc.Core.Loaded} {prog : engine.Program V}
  {kinds : List (eval.Relation V R)} {ws : List (U32 × U64 × Option U64)} {tpv : Ext.Place → V}
  (hok : Efc.Check.ok l = true) (hA : AggArity S l) (hp : liftProgram l.prog = some prog)
  (hk : liftRels table l.rels = some kinds)

include hok hA hp hk in
/-- The flow conditions of a section of the program read back, with the levels of the check. -/
theorem section_flows (stable : ℕ → Bool) (hflow : Efc.Check.flowOk l stable = true) (B₀ : Set V)
    (hc : constsOf S (readback S l prog kinds ws tpv) ⊆ B₀)
    {s' : Draft.SecKind × List (Draft.Item S.voc.toNames)} (hs' : s' ∈ (Draft.sections (readback S l prog kinds ws tpv).prog.items none)) :
    ∃ lv : List ((ℕ × ℕ) × ℕ),
      (∀ d ∈ (defsOf (readback S l prog kinds ws tpv).prog), Fin.DefFlows (rowNames l) (stabOf stable) (lvlOf lv)
        B₀ (tmsOf S (readback S l prog kinds ws tpv)) (agsOf S (readback S l prog kinds ws tpv))
        (domsOf S (readback S l prog kinds ws tpv)) d.2) ∧
      ∀ it ∈ s'.2, Fin.RuleFlows (rowNames l) (stabOf stable) (lvlOf lv) B₀ (tmsOf S (readback S l prog kinds ws tpv)) it ∧
        Fin.GuardsBelow (lvlOf lv) (lv.map (·.2)).sum it := by
  have hF := flowPasses hflow
  obtain ⟨_, hsecs, _⟩ := liftProgram_some hp
  obtain ⟨s, hs, _, hits⟩ := sections_back S table hok hA hp hk s' hs'
  obtain ⟨s₀, hs₀, hl⟩ := forall₂_mem_right hsecs hs
  simp only [liftSection, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at hl
  obtain ⟨rs', hrs', rfl⟩ := hl
  have hrules := liftList_some hrs'
  refine ⟨secLevels stable l s₀, fun d hd => ?_, fun it hit => ?_⟩
  · rcases defs_back S table hok hA hp hk d hd with ⟨d₀, hd₀, d', hl, he⟩ | ⟨t, ht, he⟩
    · rw [he]
      have := defExtras_of S hc d hd
      rw [he] at this
      exact defFlows_back S stable hF hok hA (hF.secLevels s₀ hs₀) hd₀ hl _ B₀ _ _ _ this
    · rw [he]
      exact test_notRow table hk ht
  · obtain ⟨r, hr, k, rfl⟩ := hits it hit
    obtain ⟨r₀, hr₀, hlr⟩ := forall₂_mem_right hrules hr
    have hre := ruleExtras_of S hc s' hs' _ hit
    refine ⟨ruleFlows_back S stable hF hok hA hs₀ hr₀ hlr k B₀ _ hre.2 hre.1, ?_⟩
    intro c _ π φs _ κ _ y q i _
    exact levelOf_le _ _

include hok hA hp hk in
/-- **A section runs to its end, from finitely many values, and makes finitely many**: the
    values of what it causes or suppresses lie in a finite `B'` (which contains `B₀`), and it
    adds finitely many duties. -/
theorem section_step (stable : ℕ → Bool) (hflow : Efc.Check.flowOk l stable = true)
    (O : Paper.StabOrder S.voc) (hstab : ∀ f ∈ stabOf stable, Paper.Stable O f)
    (B₀ : Set V) (hB : B₀.Finite) (hc : constsOf S (readback S l prog kinds ws tpv) ⊆ B₀)
    {s' : Draft.SecKind × List (Draft.Item S.voc.toNames)} (hs' : s' ∈ (Draft.sections (readback S l prog kinds ws tpv).prog.items none))
    (last : Bool) (len : ℕ) (T : Draft.Tables S.voc) (τ : ℕ)
    (D : Set (Draft.REv S.voc)) (hD : ∀ e ∈ D, e.1 ∈ rowNames l → ∀ d ∈ e.2, d ∈ B₀)
    (hT : ∀ q t row, (t, row) ∈ T q → ∀ d ∈ row, d ∈ B₀) (x : Ext.Acts S.voc)
    (hx0 : ∀ e ∈ x.2.1 ∪ x.2.2, ∀ d ∈ e.2, d ∈ B₀) :
    ∃ y, Ext.runSection (readback S l prog kinds ws tpv) last len s' T τ D x = some y ∧
      ∃ B' : Set V, B₀ ⊆ B' ∧ B'.Finite ∧ (∀ e ∈ y.2.1 ∪ y.2.2, ∀ d ∈ e.2, d ∈ B') ∧
        ∃ U : Ext.Duties S.voc, U.Finite ∧ y.1 ⊆ x.1 ∪ U := by
  set P := readback S l prog kinds ws tpv
  obtain ⟨lv, hdefs, hrs⟩ := section_flows S table hok hA hp hk stable hflow B₀ hc hs'
  set M := (lv.map (·.2)).sum
  set tms := tmsOf S P
  set ags := agsOf S P
  set doms := domsOf S P
  have hdoms := domsOf_finite S P
  have hW : (Fin.W O tms ags doms B₀ M).Finite :=
    Paper.Wb_finite O _ _ (hB.union (Fin.Φ_finite tms ags doms hdoms hB))
      (fun X hX => Fin.Φ_finite tms ags doms hdoms hX) M
  set U := Fin.Uev s'.2 (Fin.W O tms ags doms B₀ M)
  set Ud := Fin.Udut P s'.2 (Fin.W O tms ags doms B₀ M) len τ
  have hinv : Fin.Inv O tms ags doms B₀ (lvlOf lv) x := fun e he j d hd =>
    Fin.base_W O tms ags doms B₀ _ (hx0 e he d (List.mem_of_getElem? hd))
  have hstep : ∀ z, Fin.Inv O tms ags doms B₀ (lvlOf lv) z ∧ Fin.Adds U Ud x z →
      Fin.Inv O tms ags doms B₀ (lvlOf lv) (Ext.pass P last len s'.2 T τ D z) ∧
        Fin.Adds U Ud x (Ext.pass P last len s'.2 T τ D z) := by
    rintro z ⟨hz, hzA⟩
    obtain ⟨h1, h2⟩ := Fin.pass_ok (P := P) (O := O) (stab := stabOf stable) (hstab := hstab)
      (tms := tms) (ags := ags) (doms := doms) (B₀ := B₀) (N := rowNames l) (lvl := lvlOf lv)
      (rs := s'.2) (M := M) (last := last) (len := len) (T := T) (τ := τ) (D := D) (hD := hD)
      (hT := hT) (hdefs := hdefs) (hrs := hrs) s'.2 (fun r h => h) z hz
    exact ⟨h1, hzA.trans h2⟩
  have hout : ∀ y, Fin.Inv O tms ags doms B₀ (lvlOf lv) y ∧ Fin.Adds U Ud x y →
      ∃ B' : Set V, B₀ ⊆ B' ∧ B'.Finite ∧ (∀ e ∈ y.2.1 ∪ y.2.2, ∀ d ∈ e.2, d ∈ B') ∧
        ∃ U' : Ext.Duties S.voc, U'.Finite ∧ y.1 ⊆ x.1 ∪ U' := by
    rintro y ⟨hy, hyA⟩
    refine ⟨B₀ ∪ Fin.W O tms ags doms B₀ M, Set.subset_union_left, hB.union hW, fun e he d hd => ?_,
      Ud, Fin.Udut_finite P s'.2 _ len τ hW, hyA.2.2⟩
    obtain ⟨j, hj⟩ := List.getElem?_of_mem hd
    exact Or.inr (Paper.Wb_mono O _ _ (levelOf_le lv _) (hy e he j d hj))
  unfold Ext.runSection
  split
  · exact ⟨_, rfl, hout _ (hstep x ⟨hinv, Fin.Adds.refl _ _ x⟩)⟩
  · rename_i hk'
    have hsome := Fin.section_ends (P := P) (O := O) (stab := stabOf stable) (hstab := hstab)
      (tms := tms) (ags := ags) (doms := doms) (B₀ := B₀) (N := rowNames l) (lvl := lvlOf lv)
      (rs := s'.2) (M := M) (last := last) (len := len) (T := T) (τ := τ) (D := D) (hD := hD)
      (hT := hT) (hdefs := hdefs) (hrs := hrs) hB hdoms x hinv
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 hsome
    exact ⟨y, hy, hout y (Ext.repeat_inv _ hstep ⟨hinv, Fin.Adds.refl _ _ x⟩ hy)⟩

end

section
variable {R : Type} (table : ℕ → table.Table V R) {l : Efc.Core.Loaded} {prog : engine.Program V}
  {kinds : List (eval.Relation V R)} {ws : List (U32 × U64 × Option U64)} {tpv : Ext.Place → V}
  (hok : Efc.Check.ok l = true) (hA : AggArity S l) (hp : liftProgram l.prog = some prog)
  (hk : liftRels table l.rels = some kinds)

include hok hA hp hk in
/-- **The sections run to their end, from finitely many values, and make finitely many.** -/
theorem sections_step (stable : ℕ → Bool) (hflow : Efc.Check.flowOk l stable = true)
    (O : Paper.StabOrder S.voc) (hstab : ∀ f ∈ stabOf stable, Paper.Stable O f)
    (last : Bool) (len : ℕ) (T : Draft.Tables S.voc) (τ : ℕ) (D : Set (Draft.REv S.voc)) :
    ∀ (ss : List (Draft.SecKind × List (Draft.Item S.voc.toNames))),
      (∀ s' ∈ ss, s' ∈ (Draft.sections (readback S l prog kinds ws tpv).prog.items none)) →
    ∀ (B₀ : Set V), B₀.Finite → constsOf S (readback S l prog kinds ws tpv) ⊆ B₀ →
      (∀ e ∈ D, e.1 ∈ rowNames l → ∀ d ∈ e.2, d ∈ B₀) →
      (∀ q t row, (t, row) ∈ T q → ∀ d ∈ row, d ∈ B₀) →
    ∀ (x : Ext.Acts S.voc), (∀ e ∈ x.2.1 ∪ x.2.2, ∀ d ∈ e.2, d ∈ B₀) →
    ∃ y, Ext.runSections (readback S l prog kinds ws tpv) last len T τ D ss x = some y ∧
      ∃ B' : Set V, B₀ ⊆ B' ∧ B'.Finite ∧ (∀ e ∈ y.2.1 ∪ y.2.2, ∀ d ∈ e.2, d ∈ B') ∧
        ∃ U : Ext.Duties S.voc, U.Finite ∧ y.1 ⊆ x.1 ∪ U
  | [], _, B₀, hB, _, _, _, x, hx0 =>
    ⟨x, rfl, B₀, le_rfl, hB, hx0, ∅, Set.finite_empty, Set.subset_union_left⟩
  | s' :: ss, hss, B₀, hB, hc, hD, hT, x, hx0 => by
    obtain ⟨y₁, hy₁, B₁, h01, hB₁, hv₁, U₁, hU₁, hd₁⟩ := section_step S table hok hA hp hk stable hflow
      O hstab B₀ hB hc (hss s' List.mem_cons_self) last len T τ D hD hT x hx0
    obtain ⟨y, hy, B₂, h12, hB₂, hv₂, U₂, hU₂, hd₂⟩ := sections_step stable hflow O hstab last len T τ D ss
      (fun s h => hss s (List.mem_cons_of_mem _ h)) B₁ hB₁ (hc.trans h01)
      (fun e he hn d hd => h01 (hD e he hn d hd)) (fun q t row h d hd => h01 (hT q t row h d hd)) y₁ hv₁
    refine ⟨y, by simp only [Ext.runSections, hy₁, Option.bind_some, hy], B₂, h01.trans h12, hB₂, hv₂,
      U₁ ∪ U₂, hU₁.union hU₂, fun o ho => ?_⟩
    rcases hd₂ ho with ho | ho
    · rcases hd₁ ho with ho | ho
      · exact Or.inl ho
      · exact Or.inr (Or.inl ho)
    · exact Or.inr (Or.inr ho)

end

end EnfflashVerified
