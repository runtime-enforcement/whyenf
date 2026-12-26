/-
  A program that passes the check (`Efc.Check.ok`) is, once lifted, well formed for the
  engine (`Good`): what the proof of the engine assumes of the program holds.
-/
import Proof.Passes

namespace EnfflashVerified
open Aeneas Aeneas.Std enfflash_core enfflash_core.eval enfflash_core.engine EnfflashCore
open Efc.Core (Loaded)

variable {V : Type} [Vals V]

variable {R : Type}

/-! ### Definitions and relations -/

/-- How a definition lifts. -/
inductive DefLift : Efc.Core.Def → engine.Def V → Prop
  | table {p cols a r p' cols' a' r'} : u32 p = some p' → liftList u32 cols = some cols' →
      liftClause a = some a' → liftOpt liftClause r = some r' →
      DefLift (.table p cols a r) (.Table p' cols' a' r')
  | lagged {p cols a b c p' cols' a' b' c'} : u32 p = some p' → liftList u32 cols = some cols' →
      u64? a = some a' → liftOpt u64? b = some b' → liftClause c = some c' →
      DefLift (.lagged p cols a b c) (.Lagged p' cols' a' b' c')
  | let_ {p cols c p' cols' c'} : u32 p = some p' → liftList u32 cols = some cols' →
      liftClause c = some c' → DefLift (.let_ p cols c) (.Let p' cols' c')
  | agg {p f args groups vars c p' f' args' groups' vars' c'} : u32 p = some p' → u32 f = some f' →
      liftTerms args = some args' → liftList u32 groups = some groups' → liftList u32 vars = some vars' →
      liftClause c = some c' → DefLift (.agg p f args groups vars c) (.Agg p' f' args' groups' vars' c')

theorem defLift {d : Efc.Core.Def} {d' : engine.Def V} (h : liftDef d = some d') : DefLift d d' := by
  cases d <;>
    simp only [liftDef, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
  · obtain ⟨_, h1, _, h2, _, h3, _, h4, rfl⟩ := h; exact .table h1 h2 h3 h4
  · obtain ⟨_, h1, _, h2, _, h3, _, h4, _, h5, rfl⟩ := h; exact .lagged h1 h2 h3 h4 h5
  · obtain ⟨_, h1, _, h2, _, h3, rfl⟩ := h; exact .let_ h1 h2 h3
  · obtain ⟨_, h1, _, h2, _, h3, _, h4, _, h5, _, h6, rfl⟩ := h; exact .agg h1 h2 h3 h4 h5 h6

theorem DefLift.name {d : Efc.Core.Def} {d' : engine.Def V} (h : DefLift d d') :
    u32 (Efc.Check.defName d) = some (defName d') := by
  cases h <;> assumption

theorem DefLift.lagged_iff {d : Efc.Core.Def} {d' : engine.Def V} (h : DefLift d d') :
    isLagged d' ↔ Efc.Check.isLagged d = true := by
  cases h <;> simp [isLagged, Efc.Check.isLagged]

theorem DefLift.reads {d : Efc.Core.Def} {d' : engine.Def V} (h : DefLift d d') :
    ∀ q ∈ defReads d', ∃ n ∈ Efc.Check.defReads d, u32 n = some q := by
  intro q hq
  cases h with
  | @table p cols a r p' cols' a' r' _ _ ha hr =>
    simp only [defReads, Set.mem_union, Set.mem_setOf_eq] at hq
    rcases hq with hq | ⟨c', hc', hq⟩
    · obtain ⟨n, hn, h⟩ := clause_reads ha q hq
      exact ⟨n, by cases r <;> simp [Efc.Check.defReads, hn], h⟩
    · cases r with
      | none => simp [liftOpt] at hr; subst hr; cases hc'
      | some r =>
        simp only [liftOpt, Option.map_eq_map, Option.map_eq_some_iff] at hr
        obtain ⟨c'', hc'', rfl⟩ := hr
        cases hc'
        obtain ⟨n, hn, h⟩ := clause_reads hc'' q hq
        exact ⟨n, by simp [Efc.Check.defReads, hn], h⟩
  | lagged _ _ _ _ hc | let_ _ _ hc =>
    obtain ⟨n, hn, h⟩ := clause_reads hc q hq
    exact ⟨n, by simpa [Efc.Check.defReads] using hn, h⟩
  | agg _ _ _ _ _ hc =>
    obtain ⟨n, hn, h⟩ := clause_reads hc q hq
    exact ⟨n, by simpa [Efc.Check.defReads] using hn, h⟩

theorem liftRel_test {table : ℕ → table.Table V R} {i : ℕ} {r : Efc.Core.Rel}
    {a : alloc.vec.Vec (eval.Arg V)} {c : eval.Clause V} (h : liftRel table i r = some (.Test a c)) :
    ∃ args c₀, r = .test args c₀ ∧ liftClause c₀ = some c := by
  cases r with
  | rows => simp [liftRel] at h
  | test args c₀ =>
    simp only [liftRel, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨_, _, _, hc, he⟩ := h
    cases he; exact ⟨args, c₀, rfl, hc⟩
  | check f =>
    simp only [liftRel, Option.map_eq_map, Option.map_eq_some_iff] at h
    obtain ⟨_, _, he⟩ := h; cases he

theorem liftRels_get {table : ℕ → table.Table V R} {rels : List Efc.Core.Rel}
    {kinds : List (eval.Relation V R)} (h : liftRels table rels = some kinds) (i : ℕ) :
    (rels[i]? = none ∧ kinds[i]? = none) ∨
      ∃ r k, rels[i]? = some r ∧ kinds[i]? = some k ∧ liftRel table i r = some k := by
  rcases forall₂_getElem? (mapM_some h) i with ⟨h1, h2⟩ | ⟨⟨r, p⟩, k, h1, h2, h3⟩
  · refine .inl ⟨?_, h2⟩
    rw [List.getElem?_eq_none_iff] at h1 ⊢
    simpa using h1
  · rw [List.getElem?_zip_eq_some] at h1
    obtain ⟨h1, h4⟩ := h1
    have hi : i < rels.length := (List.getElem?_eq_some_iff.1 h1).1
    rw [List.getElem?_range hi] at h4
    cases h4; exact .inr ⟨r, k, h1, h2, h3⟩

theorem liftRels_length {table : ℕ → table.Table V R} {rels : List Efc.Core.Rel}
    {kinds : List (eval.Relation V R)} (h : liftRels table rels = some kinds) :
    kinds.length = rels.length := by
  have := (mapM_some h).length_eq
  simpa using this.symm

theorem liftProgram_excuses {pg : Efc.Core.Program} {prog : engine.Program V} (h : liftProgram pg = some prog) :
    List.Forall₂ (fun cs cs' => liftList liftClause cs = some cs') pg.excuses prog.excuses.val := by
  simp only [liftProgram, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at h
  obtain ⟨_, _, _, _, _, _, _, h4, rfl⟩ := h
  exact liftList_some h4

theorem liftProgram_some {pg : Efc.Core.Program} {prog : engine.Program V} (h : liftProgram pg = some prog) :
    List.Forall₂ (fun d d' => liftDef d = some d') pg.defs prog.defs.val ∧
    List.Forall₂ (fun s s' => liftSection s = some s') pg.sections prog.sections.val ∧
    List.Forall₂ (fun rs rs' => liftList usize rs = some rs') pg.readers prog.readers.val := by
  simp only [liftProgram, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at h
  obtain ⟨_, h1, _, h2, _, h3, _, _, rfl⟩ := h
  exact ⟨liftList_some h1, liftList_some h2, liftList_some h3⟩

/-! ### Filter lets -/

theorem testsOf_mem {kinds : List (eval.Relation V R)} {q : U32} {a : List (eval.Arg V)}
    {c : eval.Clause V} : (q, a, c) ∈ testsOf kinds ↔
      ∃ a', a = a'.val ∧ kinds[q.val]? = some (.Test a' c) := by
  unfold testsOf
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨i, _, h⟩
    split at h
    · rename_i a' c' q' hk hq
      cases h
      rw [(u32_some hq).1]
      exact ⟨a', rfl, hk⟩
    · cases h
  · rintro ⟨a', rfl, hk⟩
    refine ⟨q.val, List.mem_range.2 (List.getElem?_eq_some_iff.1 hk).1, ?_⟩
    rw [hk, u32_val]

theorem testsOf_name {kinds : List (eval.Relation V R)} {t : TestDef V} (ht : t ∈ testsOf kinds) :
    ∃ a', t.2.1 = a'.val ∧ kinds[t.1.val]? = some (.Test a' t.2.2) := by
  obtain ⟨q, a, c⟩ := t
  exact testsOf_mem.1 ht

theorem testsOf_pairwise (kinds : List (eval.Relation V R)) :
    (testsOf kinds).Pairwise fun t t' => t.1.val < t'.1.val := by
  unfold testsOf
  refine List.Pairwise.filterMap _ ?_ (List.pairwise_lt_range (n := kinds.length))
  intro i j hij t ht t' ht'
  split at ht
  · rename_i hq; cases ht
    split at ht'
    · rename_i hq'; cases ht'
      rw [(u32_some hq).1, (u32_some hq').1]; exact hij
    · cases ht'
  · cases ht

/-- Definitions in increasing order of their names, each reading smaller names only. -/
theorem ordered_lt (S : Sem V) : ∀ {ds : List (Defn S.voc)},
    ds.Pairwise (fun d d' => d.name.val < d'.name.val) →
    (∀ d ∈ ds, ∀ p ∈ d.reads, p.val < d.name.val) → Ordered ds
  | [], _, _ => trivial
  | d :: ds, hp, hr => by
    rw [List.pairwise_cons] at hp
    refine ⟨fun h => lt_irrefl _ (hr d (List.mem_cons_self ..) _ h), fun d' hd' => ⟨?_, ?_⟩,
      ordered_lt S hp.2 (fun d' hd' => hr d' (List.mem_cons_of_mem _ hd'))⟩
    · intro he; have := hp.1 d' hd'; rw [he] at this; exact lt_irrefl _ this
    · intro h; have := hr d (List.mem_cons_self ..) _ h; have := hp.1 d' hd'; omega

/-! ### Variables of guards -/

theorem args_vars {args : List Efc.Core.Arg} {args' : alloc.vec.Vec (eval.Arg V)}
    (h : liftList liftArg args = some args') (x : U32) :
    eval.Arg.Var x ∈ args'.val ↔ ∃ n ∈ Efc.Check.argVars args, u32 n = some x := by
  have hf := liftList_some h
  generalize args'.val = L at hf ⊢
  clear h
  induction hf with
  | nil => simp [Efc.Check.argVars]
  | @cons a b l₁ l₂ hab _ ih =>
    cases a with
    | var y =>
      simp only [liftArg, Option.map_eq_map, Option.map_eq_some_iff] at hab
      obtain ⟨y', hy, rfl⟩ := hab
      simp only [List.mem_cons, eval.Arg.Var.injEq, ih, Efc.Check.argVars]
      constructor
      · rintro (rfl | ⟨n, hn, h⟩)
        · exact ⟨y, by simp, hy⟩
        · exact ⟨n, by simp [hn], h⟩
      · rintro ⟨n, hn, h⟩
        rcases hn with rfl | hn
        · rw [hy] at h; cases h; exact .inl rfl
        · exact .inr ⟨n, hn, h⟩
    | val v =>
      simp only [liftArg, Option.some.injEq] at hab; subst hab
      simp [ih, Efc.Check.argVars]

theorem guard_vars {κ : List Efc.Core.Atom} {κ' : alloc.vec.Vec (eval.Atom V)}
    (h : liftList liftAtom κ = some κ') (x : U32) :
    x ∈ guardVars κ'.val ↔ ∃ n ∈ κ.flatMap Efc.Check.atomVars, u32 n = some x := by
  have hf := liftList_some h
  simp only [guardVars, Set.mem_setOf_eq]
  generalize κ'.val = L at hf ⊢
  clear h
  induction hf with
  | nil => simp
  | @cons a b l₁ l₂ hab _ ih =>
    simp only [List.mem_cons, exists_eq_or_imp, ih, List.flatMap_cons, List.mem_append, or_and_right,
      exists_or]
    apply or_congr_left
    cases a with
    | pred p args =>
      simp only [liftAtom, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at hab
      obtain ⟨p', _, args', hargs, rfl⟩ := hab
      simp only [exists_eq_left, Efc.Check.atomVars]
      exact args_vars hargs x
    | eq y v =>
      simp only [liftAtom, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at hab
      obtain ⟨y', hy, rfl⟩ := hab
      simp only [exists_eq_left, Efc.Check.atomVars, List.mem_singleton]
      constructor
      · rintro rfl; exact hy
      · intro h; rw [hy] at h; cases h; rfl

theorem u32s_mem {ns : List ℕ} {xs : alloc.vec.Vec U32} (h : liftList u32 ns = some xs) (x : U32) :
    x ∈ xs.val ↔ ∃ n ∈ ns, u32 n = some x := by
  have hf := liftList_some h
  constructor
  · intro hx; exact forall₂_mem_right hf hx
  · rintro ⟨n, hn, hx⟩
    obtain ⟨y, hy, hny⟩ := forall₂_mem_left hf hn
    rw [hx] at hny; cases hny; exact hy

theorem u32s_nodup {ns : List ℕ} {xs : alloc.vec.Vec U32} (h : liftList u32 ns = some xs)
    (hn : ns.Nodup) : xs.val.Nodup := by
  have hf := liftList_some h
  generalize xs.val = L at hf ⊢
  clear h
  induction hf with
  | nil => exact .nil
  | @cons a b l₁ l₂ hab _ ih =>
    rw [List.nodup_cons] at hn ⊢
    refine ⟨fun hb => hn.1 ?_, ih hn.2⟩
    obtain ⟨a', ha', h'⟩ := forall₂_mem_right ‹List.Forall₂ _ l₁ l₂› hb
    rw [← (u32_inj hab h').1 rfl] at ha'
    exact ha'

theorem bodyOk_lift (S : Sem V) {vars : List ℕ} {c : Efc.Core.Clause} {vars' : alloc.vec.Vec U32}
    {c' : eval.Clause V} (hv : liftList u32 vars = some vars') (hc : liftClause c = some c')
    (hb : Efc.Check.bindsExactly vars c = true) (hn : vars.Nodup) : BodyOk S vars'.val c' := by
  refine ⟨u32s_nodup hv hn, fun RI v hv' x => ?_⟩
  obtain ⟨hg, _⟩ := liftClause_some hc
  simp only [Efc.Check.bindsExactly, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
    List.all_eq_true, List.contains_iff_mem] at hb
  obtain ⟨hne, hall⟩ := hb
  have hne' : c'.guards.val ≠ [] := by
    intro h0; rw [h0] at hg; exact hne (List.forall₂_nil_right_iff.1 hg)
  unfold clauseSem at hv'
  rw [if_neg hne'] at hv'
  obtain ⟨⟨κ', hκ', hj⟩, _⟩ := hv'
  rw [joinAll_dom RI κ'.val v hj x]
  obtain ⟨κ, hκ, hkk⟩ := forall₂_mem_right hg hκ'
  rw [guard_vars hkk x, u32s_mem hv x]
  obtain ⟨h1, h2⟩ := hall κ hκ
  constructor
  · rintro ⟨n, hn, h⟩; exact ⟨n, h1 n hn, h⟩
  · rintro ⟨n, hn, h⟩; exact ⟨n, h2 n hn, h⟩

/-! ### What clauses read -/

/-- A relation of rows of the compiler is one of the engine. -/
theorem isRows_lift {table : ℕ → table.Table V R} {rels : List Efc.Core.Rel} {kinds : List (eval.Relation V R)}
    (hk : liftRels table rels = some kinds) {p : U32} (h : (Efc.Check.width rels p.val).isSome = true) :
    IsRows kinds p := by
  simp only [Efc.Check.width] at h
  rcases liftRels_get hk p.val with ⟨h1, _⟩ | ⟨r, k, h1, h2, h3⟩
  · rw [h1] at h; cases h
  · rw [h1] at h
    cases r with
    | rows w sp => simp only [liftRel, Option.some.injEq] at h3; subst h3; exact ⟨_, h2⟩
    | test => cases h
    | check => cases h

/-- The numbers of functions in `ts` are of those that `S` allows. -/
def FnsIn (S : Sem V) (ts : List Efc.Core.Term) : Prop :=
  ∀ t ∈ ts, ∀ q ∈ Efc.Arity.termApps t, ∀ f, u32 q.1 = some f → S.fdom f

mutual
theorem termOk_lift {S : Sem V} : ∀ (t : Efc.Core.Term), (∀ q ∈ Efc.Arity.termApps t, ∀ f, u32 q.1 = some f → S.fdom f) →
    ∀ {et : eval.Term V}, liftTerm t = some et → TermOk S et
  | .var x, _, et, h => by
    simp only [liftTerm, Option.map_eq_map, Option.map_eq_some_iff] at h
    obtain ⟨_, -, rfl⟩ := h; rw [TermOk]; trivial
  | .const c, _, et, h => by simp only [liftTerm, Option.some.injEq] at h; subst h; rw [TermOk]; trivial
  | .app f ts, hs, et, h => by
    simp only [liftTerm, Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨f', hf', ets, hets, rfl⟩ := h
    rw [TermOk]
    exact ⟨hs (f, ts.length) (by simp [Efc.Arity.termApps]) f' hf',
      termsOk_lift' ts (fun q hq => hs q (by simp [Efc.Arity.termApps, hq])) hets⟩
theorem termsOk_lift' {S : Sem V} : ∀ (ts : List Efc.Core.Term), (∀ q ∈ Efc.Arity.termsApps ts, ∀ f, u32 q.1 = some f → S.fdom f) →
    ∀ {ets : eval.Terms V}, liftTerms ts = some ets → TermsOk S ets
  | [], _, ets, h => by simp only [liftTerms, Option.some.injEq] at h; subst h; rw [TermsOk]; trivial
  | t :: ts, hs, ets, h => by
    simp only [liftTerms, Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨et, het, ets', hets', rfl⟩ := h
    rw [TermsOk]
    exact ⟨termOk_lift t (fun q hq => hs q (by simp [Efc.Arity.termsApps, hq])) het,
      termsOk_lift' ts (fun q hq => hs q (by simp [Efc.Arity.termsApps, hq])) hets'⟩
end

theorem mem_termsApps {q : ℕ × ℕ} : ∀ {ts : List Efc.Core.Term}, q ∈ Efc.Arity.termsApps ts → ∃ t ∈ ts, q ∈ Efc.Arity.termApps t
  | [], h => by simp [Efc.Arity.termsApps] at h
  | t :: ts, h => by
    simp only [Efc.Arity.termsApps, List.mem_append] at h
    rcases h with h | h
    · exact ⟨t, .head _, h⟩
    · obtain ⟨t', h1, h2⟩ := mem_termsApps h; exact ⟨t', .tail _ h1, h2⟩

theorem termsOk_lift {S : Sem V} {ts : List Efc.Core.Term} {ets : eval.Terms V} (h : liftTerms ts = some ets)
    (hs : FnsIn S ts) : TermsOk S ets :=
  termsOk_lift' ts (fun q hq => by obtain ⟨t, ht, hq⟩ := mem_termsApps hq; exact hs t ht q hq) h

theorem filterOk_lift {S : Sem V} : ∀ {f : Efc.Core.Filter} {f' : eval.Filter V}, liftFilter f = some f' →
    FnsIn S (Efc.RunCheck.filterTerms f) → FilterOk S f'
  | .tt, f', h, _ => by simp only [liftFilter, Option.some.injEq] at h; subst h; trivial
  | .ff, f', h, _ => by simp only [liftFilter, Option.some.injEq] at h; subst h; trivial
  | .pred p ts, f', h, hs => by
    simp only [liftFilter, Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨_, -, ets, hets, rfl⟩ := h
    exact termsOk_lift hets hs
  | .and a b, f', h, hs => by
    simp only [liftFilter, Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨_, ha, _, hb, rfl⟩ := h
    exact ⟨filterOk_lift ha fun t ht => hs t (List.mem_append_left _ ht), filterOk_lift hb fun t ht => hs t (List.mem_append_right _ ht)⟩
  | .or a b, f', h, hs => by
    simp only [liftFilter, Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨_, ha, _, hb, rfl⟩ := h
    exact ⟨filterOk_lift ha fun t ht => hs t (List.mem_append_left _ ht), filterOk_lift hb fun t ht => hs t (List.mem_append_right _ ht)⟩
  | .not a, f', h, hs => by
    simp only [liftFilter, Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨_, ha, rfl⟩ := h
    have := filterOk_lift (f := a) ha hs
    rw [FilterOk]; exact this

/-- What the checks say of what a clause reads, for the clause of the engine. -/
theorem readsOk_lift {S : Sem V} {table : ℕ → table.Table V R} {rels : List Efc.Core.Rel} {kinds : List (eval.Relation V R)}
    (hk : liftRels table rels = some kinds) {c : Efc.Core.Clause} {c' : eval.Clause V} (hc : liftClause c = some c')
    (hg : Efc.Check.guardsRows rels c = true) {n : ℕ} (hn : ∀ p ∈ Efc.Check.clauseReads c, p < n)
    (hs : FnsIn S (Efc.RunCheck.filterTerms c.filter)) :
    ReadsOk S kinds n c' := by
  refine ⟨fun κ hκ p args ha => ?_, fun p hp => ?_, filterOk_lift (liftClause_some hc).2 hs⟩
  · obtain ⟨k, hkm, hkk⟩ := forall₂_mem_right (liftClause_some hc).1 hκ
    obtain ⟨a, ha', haa⟩ := forall₂_mem_right (liftList_some hkk) ha
    cases a with
    | pred q args0 =>
      simp only [liftAtom, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at haa
      obtain ⟨q', hq, _, _, he⟩ := haa
      cases he
      simp only [Efc.Check.guardsRows, List.all_eq_true] at hg
      have := hg _ (List.mem_flatten.2 ⟨k, hkm, ha'⟩)
      refine isRows_lift hk ?_
      rw [(u32_some hq).1]; exact this
    | eq x v =>
      simp only [liftAtom, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at haa
      obtain ⟨_, _, he⟩ := haa; cases he
  · obtain ⟨m, hm, hu⟩ := clause_reads hc p (.inr hp)
    rw [(u32_some hu).1]; exact hn m hm

/-- The clauses of a definition, lifted. -/
theorem DefLift.clauses {d : Efc.Core.Def} {d' : engine.Def V} (h : DefLift d d') :
    ∀ c' ∈ defClauses d', ∃ c ∈ Efc.Check.defClauses d, liftClause c = some c' ∧
      (∀ p ∈ Efc.Check.clauseReads c, p ∈ Efc.Check.defReads d) ∧
      ∀ t ∈ Efc.RunCheck.filterTerms c.filter, t ∈ Efc.RunCheck.defTerms d := by
  intro c' hc'
  cases h with
  | @table p cols a r p' cols' a' r' _ _ ha hr =>
    cases r with
    | none =>
      simp only [liftOpt, Option.some.injEq] at hr; subst hr
      simp only [defClauses, List.mem_singleton] at hc'; subst hc'
      exact ⟨a, by simp [Efc.Check.defClauses], ha, fun p hp => by simp [Efc.Check.defReads, hp],
        fun t ht => by simp [Efc.RunCheck.defTerms, ht]⟩
    | some r =>
      simp only [liftOpt, Option.map_eq_map, Option.map_eq_some_iff] at hr
      obtain ⟨c'', hc'', rfl⟩ := hr
      simp only [defClauses, List.mem_cons, List.not_mem_nil, or_false] at hc'
      rcases hc' with rfl | rfl
      · exact ⟨a, by simp [Efc.Check.defClauses], ha, fun p hp => by simp [Efc.Check.defReads, hp],
        fun t ht => by simp [Efc.RunCheck.defTerms, ht]⟩
      · exact ⟨r, by simp [Efc.Check.defClauses], hc'', fun p hp => by simp [Efc.Check.defReads, hp],
        fun t ht => by simp [Efc.RunCheck.defTerms, ht]⟩
  | lagged _ _ _ _ hc | let_ _ _ hc | agg _ _ _ _ _ hc =>
    simp only [defClauses, List.mem_singleton] at hc'; subst hc'
    exact ⟨_, by simp only [Efc.Check.defClauses, List.mem_singleton], hc, fun p hp => by
      simpa [Efc.Check.defReads] using hp, fun t ht => by simp [Efc.RunCheck.defTerms, ht]⟩

theorem evalList_len {S : Sem V} {v : Val V} : ∀ {ts : List (Paper.Term S.voc)} {ds : List V},
    Paper.Term.evalList (Voc := S.voc) v ts = some ds → ds.length = ts.length
  | [], ds, h => by simp [Paper.Term.evalList] at h; subst h; rfl
  | t :: ts, ds, h => by
    simp only [Paper.Term.evalList, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨d, _, ds', h', rfl⟩ := h
    simp [evalList_len h']

mutual
/-- Terms whose variables have values, and whose functions are used with their arities, have values. -/
theorem eval_def {S : Sem V} (v : Val V) : ∀ t : Paper.Term S.voc, TermArity t →
    (∀ x ∈ t.vars, v x ≠ none) → Paper.Term.eval (Voc := S.voc) v t ≠ none
  | .var x, _, h => by simpa [Paper.Term.eval] using h x (by simp [Paper.Term.vars])
  | .const _, _, _ => by simp [Paper.Term.eval]
  | .app f ts, ha, h => by
    obtain ⟨ds, hds⟩ := Option.ne_none_iff_exists'.1 (evalList_def v ts ha.2 (by simpa [Paper.Term.vars] using h))
    have hl : ds.length = S.voc.ιF f := (evalList_len hds).trans ha.1
    simp [Paper.Term.eval, hds, Paper.toVec, hl]
theorem evalList_def {S : Sem V} (v : Val V) : ∀ ts : List (Paper.Term S.voc), TermsArity ts →
    (∀ x ∈ Paper.Term.varsList ts, v x ≠ none) → Paper.Term.evalList (Voc := S.voc) v ts ≠ none
  | [], _, _ => by simp [Paper.Term.evalList]
  | t :: ts, ha, h => by
    obtain ⟨d, hd⟩ := Option.ne_none_iff_exists'.1 (eval_def v t ha.1 fun x hx => h x (by simp [Paper.Term.varsList, hx]))
    obtain ⟨ds, hds⟩ := Option.ne_none_iff_exists'.1
      (evalList_def v ts ha.2 fun x hx => h x (by simp [Paper.Term.varsList, hx]))
    simp [Paper.Term.evalList, hd, hds]
end

/-- The groups and arguments of an aggregation, lifted, have values where its variables have. -/
theorem aggOk_lift {S : Sem V} {args : List Efc.Core.Term} {args' : eval.Terms V} {groups vars : List ℕ}
    {groups' vars' : alloc.vec.Vec U32} (hargs : liftTerms args = some args') (hg : liftList u32 groups = some groups')
    (hv : liftList u32 vars = some vars') (har : TermsArity (Terms.abs S args')) (h₁ : ∀ x ∈ groups, x ∈ vars)
    (h₂ : ∀ x ∈ Efc.Check.termsVars args, x ∈ vars) (hs : FnsIn S args) : AggOk S vars'.val groups'.val args' := by
  refine ⟨fun v h => ⟨fun x hx => h x ?_, evalList_def v _ har fun x hx => h x ?_⟩, termsOk_lift hargs hs⟩
  · obtain ⟨n, hn, hu⟩ := (u32s_mem hg x).1 hx
    exact (u32s_mem hv x).2 ⟨n, h₁ n hn, hu⟩
  · obtain ⟨n, hn, hu⟩ := terms_vars S hargs x hx
    exact (u32s_mem hv x).2 ⟨n, h₂ n hn, hu⟩

/-! ### The theorem -/

variable (S : Sem V) (cells : R → List V) (table : ℕ → table.Table V R) {l : Loaded}
  {prog : engine.Program V} {kinds : List (eval.Relation V R)}

theorem nodup_index {α β : Type} {f : α → β} {l : List α} (h : (l.map f).Nodup) {i j : ℕ} {a b : α}
    (hi : l[i]? = some a) (hj : l[j]? = some b) (he : f a = f b) : i = j := by
  have hi' : (l.map f)[i]? = some (f a) := by simp [hi]
  have hj' : (l.map f)[j]? = some (f b) := by simp [hj]
  rw [← he] at hj'
  have hlj := (List.getElem?_eq_some_iff.1 hj').1
  have hli := (List.getElem?_eq_some_iff.1 hi').1
  rw [List.nodup_iff_getElem?_ne_getElem?] at h
  rcases lt_trichotomy i j with hij | hij | hij
  · exact absurd (hi'.trans hj'.symm) (h i j hij hlj)
  · exact hij
  · exact absurd (hj'.trans hi'.symm) (h j i hij hli)

theorem good (hok : Efc.Check.ok l = true) (hA : AggArity S l)
    (hp : liftProgram l.prog = some prog) (hk : liftRels table l.rels = some kinds)
    (ws : List (U32 × U64 × Option U64)) :
    Good (setupOf S cells l prog kinds ws) := by
  have P := passes hok
  obtain ⟨hdefs, _, hreaders⟩ := liftProgram_some hp
  have hlen := liftRels_length hk
  -- the definition of the engine, from the compiler's
  have hdef : ∀ d ∈ prog.defs.val, ∃ d₀ ∈ l.prog.defs, DefLift d₀ d := fun d hd => by
    obtain ⟨d₀, h₀, h⟩ := forall₂_mem_right hdefs hd; exact ⟨d₀, h₀, defLift h⟩
  have hdefi : ∀ i d, prog.defs.val[i]? = some d → ∃ d₀, l.prog.defs[i]? = some d₀ ∧ DefLift d₀ d :=
    fun i d hd => by obtain ⟨d₀, h₀, h⟩ := forall₂_some_right hdefs hd; exact ⟨d₀, h₀, defLift h⟩
  -- the readers of the engine, from the compiler's
  have hrd : ∀ (p : ℕ) rs, prog.readers.val[p]? = some rs →
      ∀ j : Usize, j ∈ rs.val ↔ j.val ∈ Efc.Check.readersOf l.prog p := by
    intro p rs hrs j
    obtain ⟨rs₀, h₀, h⟩ := forall₂_some_right hreaders hrs
    have hf := liftList_some h
    simp only [Efc.Check.readersOf, h₀, Option.getD_some]
    constructor
    · intro hj; obtain ⟨n, hn, h⟩ := forall₂_mem_right hf hj; rw [usize_some h]; exact hn
    · intro hj; obtain ⟨j', hj', h⟩ := forall₂_mem_left hf hj
      have : j' = j := UScalar.eq_of_val_eq (usize_some h)
      rw [← this]; exact hj'
  -- a filter let of the engine, from the compiler's
  have htest : ∀ t ∈ testsOf kinds, ∃ args c₀, l.rels[t.1.val]? = some (.test args c₀) ∧
      liftClause c₀ = some t.2.2 := by
    intro t ht
    obtain ⟨a', _, hka⟩ := testsOf_name ht
    rcases liftRels_get hk t.1.val with ⟨_, h2⟩ | ⟨r, k, h1, h2, h3⟩
    · rw [h2] at hka; cases hka
    · rw [h2] at hka; cases hka
      obtain ⟨args, c₀, rfl, hc⟩ := liftRel_test h3
      exact ⟨args, c₀, h1, hc⟩
  -- the terms
  have hDefT : ∀ d ∈ l.prog.defs, FnsIn S (Efc.RunCheck.defTerms d) := fun d hd t ht =>
    hA.2.2.fns t (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.2 ⟨d, hd, ht⟩))))
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- small
    show kinds.length ≤ 2 ^ 32; rw [hlen]; exact P.small.le
  · -- tests
    intro q a c; exact testsOf_mem
  · -- ordered
    show Ordered ((testsOf kinds).map (testDefn S))
    refine ordered_lt S ?_ ?_
    · rw [List.pairwise_map]
      exact testsOf_pairwise kinds
    · intro d hd p hp
      obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hd
      obtain ⟨args, c₀, h1, hc⟩ := htest t ht
      obtain ⟨n, hn, hu⟩ := clause_reads hc p hp
      rw [← (u32_some hu).1] at hn
      exact P.ordered _ _ _ h1 _ hn
  · -- names
    intro d hd
    obtain ⟨d₀, h₀, hl⟩ := hdef d hd
    have hw := P.names d₀ h₀
    rw [← (u32_some hl.name).1] at hw
    exact isRows_lift hk hw
  · -- testReads
    intro p a c hp
    obtain ⟨args, c₀, h1, hc⟩ := htest (p, a.val, c) (testsOf_mem.2 ⟨a, rfl, hp⟩)
    exact readsOk_lift hk hc (P.guardsTests _ _ _ h1) (P.ordered _ _ _ h1) fun t ht =>
      hA.2.2.fns t (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
        (List.mem_flatMap.2 ⟨_, List.mem_of_getElem? h1, ht⟩))))
  · -- defReads
    intro d hd c hc
    obtain ⟨d₀, h₀, hl⟩ := hdef d hd
    obtain ⟨c₀, hc₀, hcl, hr, ht⟩ := hl.clauses c hc
    show ReadsOk S kinds kinds.length c
    rw [hlen]
    exact readsOk_lift hk hcl (P.guardsDefs d₀ h₀ c₀ hc₀) (fun p hp => P.readsDefs d₀ h₀ p (hr p hp)) fun t h => hDefT d₀ h₀ t (ht t h)
  · -- excReads
    intro cs hcs c hc
    obtain ⟨cs₀, h₀, hl⟩ := forall₂_mem_right (liftProgram_excuses hp) hcs
    obtain ⟨c₀, hc₀, hcl⟩ := forall₂_mem_right (liftList_some hl) hc
    show ReadsOk S kinds kinds.length c
    rw [hlen]
    refine readsOk_lift hk hcl (P.guardsExcuses cs₀ h₀ c₀ hc₀) (fun p hp => ?_) fun t ht =>
      hA.2.2.fns t (List.mem_append_right _ (List.mem_flatMap.2 ⟨cs₀, h₀, List.mem_flatMap.2 ⟨c₀, hc₀, ht⟩⟩))
    rcases P.excuseReads cs₀ h₀ c₀ hc₀ p hp with h | ⟨d, hd, _, rfl⟩
    · by_contra hlt
      simp [Efc.Check.isCheck, List.getElem?_eq_none (not_lt.1 hlt)] at h
    · by_contra hlt
      have := P.names d hd
      simp [Efc.Check.width, List.getElem?_eq_none (not_lt.1 hlt)] at this
  · -- readersOk
    intro rs hrs j hj
    obtain ⟨rs₀, h₀, hl⟩ := forall₂_mem_right hreaders hrs
    obtain ⟨n, hn, h⟩ := forall₂_mem_right (liftList_some hl) hj
    show j.val < prog.defs.val.length
    rw [usize_some h, ← hdefs.length_eq]; exact P.readersOk rs₀ h₀ n hn
  · -- readersLen
    show prog.readers.val.length = kinds.length
    rw [← hreaders.length_eq, P.readersLen, hlen]
  · -- nodup
    intro i j d d' hi hj he
    obtain ⟨d₀, hi₀, hl⟩ := hdefi i d hi
    obtain ⟨d₀', hj₀, hl'⟩ := hdefi j d' hj
    exact nodup_index P.nodup hi₀ hj₀ ((u32_inj hl.name hl'.name).1 he)
  · -- defOk
    intro d hd
    obtain ⟨d₀, h₀, hl⟩ := hdef d hd
    have hok := P.defOk d₀ h₀
    show DefOk S ((Efc.Check.width l.rels (defName d).val).getD 0) d
    rw [(u32_some hl.name).1]
    cases hl with
    | @table p cols a r p' cols' a' r' _ hc ha hr =>
      have hlc := (liftList_some hc).length_eq
      cases r with
      | none =>
        simp only [liftOpt, Option.some.injEq] at hr; subst hr
        simp only [Efc.Check.defOk, Bool.and_eq_true, beq_iff_eq] at hok
        refine ⟨by simp [Efc.Check.defName, hok.1, hlc], clauseOk_lift S ha hok.2, by simp⟩
      | some r =>
        simp only [liftOpt, Option.map_eq_map, Option.map_eq_some_iff] at hr
        obtain ⟨r'', hr'', rfl⟩ := hr
        simp only [Efc.Check.defOk, Bool.and_eq_true, beq_iff_eq] at hok
        refine ⟨by simp [Efc.Check.defName, hok.1.1, hlc], clauseOk_lift S ha hok.1.2, ?_⟩
        intro c hc'; cases hc'; exact clauseOk_lift S hr'' hok.2
    | lagged _ hc _ _ hcl =>
      simp only [Efc.Check.defOk, Bool.and_eq_true, beq_iff_eq] at hok
      exact ⟨by simp [Efc.Check.defName, hok.1, (liftList_some hc).length_eq], clauseOk_lift S hcl hok.2⟩
    | let_ _ hc hcl =>
      simp only [Efc.Check.defOk, Bool.and_eq_true, beq_iff_eq] at hok
      exact ⟨by simp [Efc.Check.defName, hok.1, (liftList_some hc).length_eq], clauseOk_lift S hcl hok.2⟩
    | @agg p f args groups vars c p' f' args' groups' vars' c' _ hf hargs hg hv hcl =>
      simp only [Efc.Check.defOk, Bool.and_eq_true, decide_eq_true_eq] at hok
      obtain ⟨⟨⟨hw, hc⟩, hb⟩, hn⟩ := hok
      have har := hA.1 p f args groups vars c h₀ f' hf
      refine ⟨?_, clauseOk_lift S hcl hc, bodyOk_lift S hv hcl hb hn, ⟨by rw [terms_length S hargs, har], hA.2.2.ops p f args groups vars c h₀ f' hf⟩,
        aggOk_lift hargs hg hv (hA.2.1 p f args groups vars c h₀ args' hargs) (P.aggVars p f args groups vars c h₀).1
          (P.aggVars p f args groups vars c h₀).2 fun t ht => hDefT _ h₀ t (by simp [Efc.RunCheck.defTerms, ht])⟩
      rw [har, ← (liftList_some hg).length_eq]
      simp only [Efc.Check.defName]
      split at hw
      · rename_i w hw'; rw [hw']; simp at hw ⊢; omega
      · cases hw
  · -- readers
    intro i d q p rs hi hq hdep hrs
    obtain ⟨d₀, hi₀, hl⟩ := hdefi i d hi
    obtain ⟨n, hn, hu⟩ := hl.reads q hq
    have h0 : i ∈ Efc.Check.readersOf l.prog q.val := by
      have := P.readDefs i d₀ hi₀ n hn; rwa [← (u32_some hu).1] at this
    have key : ∀ q p, Dep (testsOf kinds) q p → i ∈ Efc.Check.readersOf l.prog q.val →
        i ∈ Efc.Check.readersOf l.prog p.val := by
      intro q p hd
      induction hd with
      | refl => exact id
      | @step q r p params c ht hr _ ih =>
        intro hiq
        obtain ⟨args, c₀, h1, hc⟩ := htest _ ht
        obtain ⟨m, hm, hu⟩ := clause_reads hc r hr
        apply ih
        rw [(u32_some hu).1]
        exact P.readTests _ _ _ h1 m hm i hiq
    have hp := key q p hdep h0
    obtain ⟨rs₀, h₀, hrr⟩ := forall₂_some_right hreaders hrs
    have hf := liftList_some hrr
    simp only [Efc.Check.readersOf, h₀, Option.getD_some] at hp
    obtain ⟨j, hj, hji⟩ := forall₂_mem_left hf hp
    exact ⟨j, hj, usize_some hji⟩
  · -- later
    intro i d rs hi hnl hrs j hj d' hj' hnl'
    obtain ⟨d₀, hi₀, hl⟩ := hdefi i d hi
    obtain ⟨d₀', hj₀, hl'⟩ := hdefi _ d' hj'
    have hjr := (hrd _ rs hrs j).1 hj
    rw [(u32_some hl.name).1] at hjr
    exact P.later i d₀ hi₀ (by simpa [hl.lagged_iff] using hnl) j.val hjr d₀' hj₀
      (by simpa [hl'.lagged_iff] using hnl')
  · -- checks
    intro p f hp
    replace hp : kinds[p.val]? = some (.Check f) := hp
    rcases liftRels_get hk p.val with ⟨_, h2⟩ | ⟨r, k, h1, h2, h3⟩
    · rw [h2] at hp; cases hp
    · rw [h2] at hp; cases hp
      cases r with
      | rows => simp only [liftRel, Option.some.injEq] at h3; cases h3
      | test => simp only [liftRel, Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h3
                obtain ⟨_, _, _, _, h3⟩ := h3; cases h3
      | check n =>
        simp only [liftRel, Option.map_eq_map, Option.map_eq_some_iff, eval.Relation.Check.injEq] at h3
        obtain ⟨f', hf, rfl⟩ := h3
        exact hA.2.2.tests p.val n h1 _ hf

end EnfflashVerified
