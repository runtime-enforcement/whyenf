/-
  Termination of `fixpoint` sections, part 3: the conditions of `section_ends` hold for the
  program read back, when the compiler's program passes `Efc.Check.flowOk`.

  The levels are those that the check computes (`Efc.Check.levels`) for the section, the
  relations of rows are the names `N`, the functions declared strict are `stab`.
-/
import Proof.Ends
import Proof.ReadRules

namespace EnfflashVerified
open Aeneas Aeneas.Std enfflash_core enfflash_core.eval enfflash_core.engine EnfflashCore

variable (S : Sem V)

/-! ### Terms -/

mutual
theorem stable_funs (stable : ℕ → Bool) : ∀ {t : Efc.Core.Term} {t' : eval.Term V}, liftTerm t = some t' →
    Efc.Check.stableTerm stable t = true → ∀ f ∈ (Term.abs S t').funs, stable f.val = true
  | .var y, t', h, _, f, hf => by
    simp only [liftTerm, Option.map_eq_map, Option.map_eq_some_iff] at h
    obtain ⟨y', _, rfl⟩ := h
    simp [Term.abs, Paper.Term.funs] at hf
  | .const v, t', h, _, f, hf => by
    simp only [liftTerm, Option.some.injEq] at h; subst h
    simp [Term.abs, Paper.Term.funs] at hf
  | .app g ts, t', h, hs, f, hf => by
    simp only [liftTerm, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨g', hg, ts', hts, rfl⟩ := h
    simp only [Efc.Check.stableTerm, Bool.and_eq_true] at hs
    simp only [Term.abs, Paper.Term.funs, Set.mem_union, Set.mem_singleton_iff] at hf
    rcases hf with rfl | hf
    · rw [(u32_some hg).1]; exact hs.1
    · exact stables_funs stable hts hs.2 f hf
theorem stables_funs (stable : ℕ → Bool) : ∀ {ts : List Efc.Core.Term} {ts' : eval.Terms V},
    liftTerms ts = some ts' → Efc.Check.stableTerms stable ts = true →
      ∀ f ∈ Paper.Term.funsList (Terms.abs S ts'), stable f.val = true
  | [], ts', h, _, f, hf => by
    simp only [liftTerms, Option.some.injEq] at h; subst h
    simp [Terms.abs, Paper.Term.funsList] at hf
  | t :: ts, ts', h, hs, f, hf => by
    simp only [liftTerms, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨t', ht, ts', hts, rfl⟩ := h
    simp only [Efc.Check.stableTerms, Bool.and_eq_true] at hs
    simp only [Terms.abs, Paper.Term.funsList, Set.mem_union] at hf
    rcases hf with hf | hf
    · exact stable_funs stable ht hs.1 f hf
    · exact stables_funs stable hts hs.2 f hf
end

theorem terms_get : ∀ {ts : List Efc.Core.Term} {ts' : eval.Terms V}, liftTerms ts = some ts' →
    ∀ (j : ℕ) (t : Paper.Term S.voc), (Terms.abs S ts')[j]? = some t →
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
    {t : Paper.Term S.voc} (ht : t ∈ Terms.abs S ts') :
    ∃ t₀ t', t₀ ∈ ts ∧ liftTerm t₀ = some t' ∧ t = Term.abs S t' := by
  obtain ⟨j, hj⟩ := List.getElem?_of_mem ht
  obtain ⟨t₀, t', h1, h2, h3⟩ := terms_get S h j t hj
  exact ⟨t₀, t', List.mem_of_getElem? h1, h2, h3⟩

/-! ### Guards -/

/-- `x` at `(q, i)` of a guard read back from `k₀` is at a position of `guardPos`. -/
theorem at_guardPos {c₀ : Efc.Core.Clause} {k₀ : List Efc.Core.Atom} (hk₀ : k₀ ∈ c₀.guards)
    {k' : alloc.vec.Vec (eval.Atom V)} (hk : liftList liftAtom k₀ = some k')
    {κ : Paper.EGuard S.voc} (hκ : κ.toList = k'.val.map (Atom.abs S)) {x q : U32} {i : ℕ}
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
    simp only [Atom.abs, Paper.Atom.pred.injEq] at hab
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
      simp only [Arg.abs, Paper.GArg.var.injEq] at hgx
      subst hgx
      refine ⟨n, hn, ?_⟩
      simp only [Efc.Check.guardPos, List.mem_flatMap, List.mem_flatten]
      refine ⟨.pred q₀ args₀, ⟨k₀, hk₀, ha₀⟩, ?_⟩
      simp only [List.mem_filterMap]
      refine ⟨(.var n, i), List.mk_mem_zipIdx_iff_getElem?.2 h1, ?_⟩
      simp [(u32_some hq).1]

/-- The guards of a clause read back come from those of the compiler's clause. -/
theorem guard_src {c₀ : Efc.Core.Clause} {c' : eval.Clause V} (hc : liftClause c₀ = some c')
    (hconj : ConjOk c') {π : Paper.EGuards S.voc} {φ : Option (Paper.Filter S.voc)}
    (he : clauseBack S c' = .guarded π φ) {κ : Paper.EGuard S.voc} (hκ : κ ∈ π.toList) :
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

/-! ### Levels -/

/-- The levels that the check computes, on positions of the paper. -/
def lvlOf (lv : List ((ℕ × ℕ) × ℕ)) (q : U32 × ℕ) : ℕ := Efc.Check.levelOf lv (q.1.val, q.2)

def stabOf (stable : ℕ → Bool) : Set U32 := {f | stable f.val = true}

theorem levelsOk_mem {fs : List Efc.Check.Flow} {lv : List ((ℕ × ℕ) × ℕ)}
    (h : Efc.Check.levelsOk fs lv = true) {f : Efc.Check.Flow} (hf : f ∈ fs) :
    Efc.Check.levelOf lv f.src + (if f.fresh then 1 else 0) ≤ Efc.Check.levelOf lv f.dst := by
  simp only [Efc.Check.levelsOk, List.all_eq_true, decide_eq_true_eq] at h
  exact h f hf

/-- **A term whose flows the check verified flows with the levels.** -/
theorem flowOk_term (stable : ℕ → Bool) {fs : List Efc.Check.Flow} {lv : List ((ℕ × ℕ) × ℕ)}
    (hlv : Efc.Check.levelsOk fs lv = true) {c₀ : Efc.Core.Clause} {k₀ : List Efc.Core.Atom}
    (hk₀ : k₀ ∈ c₀.guards) {k' : alloc.vec.Vec (eval.Atom V)} (hk : liftList liftAtom k₀ = some k')
    {κ : Paper.EGuard S.voc} (hκ : κ.toList = k'.val.map (Atom.abs S)) {t₀ : Efc.Core.Term}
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
  levels : ∀ s ∈ l.prog.sections, s.fixpoint = true →
    levelsOk (sectionFlows stable l s) (levels (sectionFlows stable l s)) = true
  ruleRows : ∀ s ∈ l.prog.sections, s.fixpoint = true → ∀ r ∈ s.rules, guardsRows l.rels r.trigger = true
  defRows : ∀ d ∈ l.prog.defs, ∀ c, defClause d = some c → guardsRows l.rels c = true
  ruleBare : ∀ s ∈ l.prog.sections, s.fixpoint = true → ∀ r ∈ s.rules, r.trigger.guards = [] →
    termsVars r.args = [] ∧ filterVars r.trigger.filter = []
  letBare : ∀ p cols c, Def.let_ p cols c ∈ l.prog.defs → c.guards = [] → cols = []
  tableBare : ∀ p cols c r, Def.table p cols c r ∈ l.prog.defs → c.guards = [] → cols = []
  aggGuards : ∀ p f args groups vars c, Def.agg p f args groups vars c ∈ l.prog.defs → c.guards ≠ []

open Efc.Core Efc.Check in
theorem flowPasses {l : Loaded} {stable : ℕ → Bool} (h : flowOk l stable = true) : FlowPasses l stable := by
  simp only [flowOk, flowConds, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at h
  obtain ⟨h1, ⟨h2, h3⟩, ⟨h4, h5⟩, h6⟩ := h
  simp only [List.all_eq_true, List.mem_filter] at h1 h2 h3 h4 h5 h6
  refine ⟨fun s hs hf => h1 s ⟨hs, hf⟩, fun s hs hf r hr => h2 s ⟨hs, hf⟩ r hr,
    fun d hd c hc => ?_, fun s hs hf r hr hg => ?_, fun p cols c hd hg => ?_,
    fun p cols c r hd hg => ?_, fun p f args groups vars c hd hg => ?_⟩
  · have := h3 d hd; rw [hc] at this; simpa using this
  · have := h4 s ⟨hs, hf⟩ r hr
    simp only [hg, List.isEmpty_nil, Bool.not_true, Bool.false_or, Bool.and_eq_true,
      List.isEmpty_iff] at this
    exact this
  · have := h5 _ hd; simpa [hg] using this
  · have := h5 _ hd; simpa [hg] using this
  · have := h6 _ hd; simp [hg] at this

/-! ### Rules -/

/-- The relations of rows. -/
def rowNames (l : Efc.Core.Loaded) : Set U32 := {q | (Efc.Check.width l.rels q.val).isSome = true}

theorem guardIn_back {l : Efc.Core.Loaded} {c₀ : Efc.Core.Clause}
    (hrows : Efc.Check.guardsRows l.rels c₀ = true) {k₀ : List Efc.Core.Atom} (hk₀ : k₀ ∈ c₀.guards)
    {k' : alloc.vec.Vec (eval.Atom V)} (hk : liftList liftAtom k₀ = some k')
    {κ : Paper.EGuard S.voc} (hκ : κ.toList = k'.val.map (Atom.abs S)) : Fin.GuardIn (rowNames l) κ := by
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
    simp only [Atom.abs, Paper.Atom.pred.injEq] at hab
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
variable {l : Efc.Core.Loaded} (stable : ℕ → Bool) (hF : FlowPasses l stable) (hP : Efc.Check.ok l = true)
  {s₀ : Efc.Core.Section} (hs₀ : s₀ ∈ l.prog.sections) (hfix : s₀.fixpoint = true)

/-- The levels of the section `s₀`. -/
def secLevels (l : Efc.Core.Loaded) (s₀ : Efc.Core.Section) : List ((ℕ × ℕ) × ℕ) :=
  Efc.Check.levels (Efc.Check.sectionFlows stable l s₀)

include hF hP hs₀ hfix in
/-- **A rule of a `fixpoint` section, read back, flows with the levels of its section.** -/
theorem ruleFlows_back {r₀ : Efc.Core.Rule} (hr₀ : r₀ ∈ s₀.rules) {r' : engine.Rule V}
    (hl : liftRule r₀ = some r') (k : ℕ) (B₀ : Set V) (tms : List (Paper.Term S.voc))
    (htms : ∀ t ∈ Terms.abs S r'.args, t ∈ tms ∧ t.consts ⊆ B₀)
    (hcc : Fin.ConstsIn B₀ (clauseBack S r'.trigger)) :
    Fin.RuleFlows (rowNames l) (stabOf stable) (lvlOf (secLevels stable l s₀)) B₀ tms (ruleBack S k r') := by
  obtain ⟨he, ha, hc⟩ := liftRule_some hl
  have hPs := EnfflashVerified.passes hP
  have hconj : ConjOk r'.trigger := conjOk_lift hc (hPs.conjRules r₀ (by
    simp only [Efc.Check.rules, List.mem_flatMap]; exact ⟨s₀, hs₀, hr₀⟩))
  have hlv := hF.levels s₀ hs₀ hfix
  refine ⟨?_, hcc, htms, ?_⟩
  · unfold Fin.ClauseFlows
    split
    · rename_i π φ hπ
      intro κ hκ
      obtain ⟨k₀, hk₀, k', hk, hκe⟩ := guard_src S hc hconj hπ hκ
      refine ⟨guardIn_back S (hF.ruleRows s₀ hs₀ hfix r₀ hr₀) hk₀ hk hκe, fun j t ht => ?_⟩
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
      · have hbare := hF.ruleBare s₀ hs₀ hfix r₀ hr₀ (guards_nil hc hn)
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
    · have hbare := hF.ruleBare s₀ hs₀ hfix r₀ hr₀ (guards_nil hc hn)
      rw [he'] at hφ
      cases hφ
      ext x
      simp only [Set.mem_empty_iff_false, iff_false]
      intro hx
      obtain ⟨n, hn, _⟩ := filter_vars S (liftClause_some hc).2 x hx
      rw [hbare.2] at hn; cases hn
    · rw [he'] at hφ; cases hφ

end

end EnfflashVerified
