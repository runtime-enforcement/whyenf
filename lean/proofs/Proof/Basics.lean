/-
  What the lift keeps: numbers, lists element by element, what clauses read and which
  variables they have.
-/
import Spec.Lift

namespace EnfflashVerified
open Aeneas Aeneas.Std enfflash_core enfflash_core.eval enfflash_core.engine EnfflashCore

variable {V : Type} [Vals V]

variable {α β : Type}

/-! ### Numbers -/

theorem u32_some {n : ℕ} {x : U32} (h : u32 n = some x) : x.val = n ∧ n < 2 ^ 32 := by
  unfold u32 at h
  split at h
  · cases h; exact ⟨UScalar.ofNatCore_val_eq _, by assumption⟩
  · cases h

theorem u32_val (x : U32) : u32 x.val = some x := by
  have hx : x.val < 2 ^ 32 := x.bv.isLt
  unfold u32; rw [dif_pos hx]; congr 1

theorem u32_inj {n m : ℕ} {x y : U32} (hn : u32 n = some x) (hm : u32 m = some y) : x = y ↔ n = m := by
  constructor
  · rintro rfl; rw [← (u32_some hn).1, ← (u32_some hm).1]
  · rintro rfl; rw [hn] at hm; cases hm; rfl

theorem usize_some {n : ℕ} {x : Usize} (h : usize n = some x) : x.val = n := by
  unfold usize at h
  split at h
  · cases h; exact UScalar.ofNatCore_val_eq _
  · cases h

theorem u64_some {n : ℕ} {x : U64} (h : u64? n = some x) : x.val = n := by
  unfold u64? at h
  split at h
  · cases h; exact UScalar.ofNatCore_val_eq _
  · cases h

/-! ### Lists -/

theorem vec_some {l : List α} {v : alloc.vec.Vec α} (h : vec l = some v) : v.val = l := by
  unfold vec at h
  split at h
  · cases h; simp
  · cases h

theorem mapM_some {f : α → Option β} : ∀ {l : List α} {l' : List β},
    l.mapM f = some l' → List.Forall₂ (fun a b => f a = some b) l l'
  | [], l', h => by simp at h; subst h; exact .nil
  | a :: l, l', h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨b, hb, bs, hbs, rfl⟩ := h
    exact .cons hb (mapM_some hbs)

theorem liftList_some {f : α → Option β} {l : List α} {v : alloc.vec.Vec β} (h : liftList f l = some v) :
    List.Forall₂ (fun a b => f a = some b) l v.val := by
  unfold liftList at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨l', h1, h2⟩ := h
  rw [vec_some h2]; exact mapM_some h1

theorem forall₂_getElem? {R : α → β → Prop} : ∀ {l : List α} {l' : List β}, List.Forall₂ R l l' →
    ∀ i : ℕ, (l[i]? = none ∧ l'[i]? = none) ∨ ∃ a b, l[i]? = some a ∧ l'[i]? = some b ∧ R a b
  | [], [], .nil, _ => .inl ⟨rfl, rfl⟩
  | _ :: _, _ :: _, .cons h hs, 0 => .inr ⟨_, _, rfl, rfl, h⟩
  | _ :: _, _ :: _, .cons _ hs, i + 1 => by simpa using forall₂_getElem? hs i

theorem forall₂_some_right {R : α → β → Prop} {l : List α} {l' : List β} (h : List.Forall₂ R l l')
    {i : ℕ} {b : β} (hb : l'[i]? = some b) : ∃ a, l[i]? = some a ∧ R a b := by
  rcases forall₂_getElem? h i with ⟨_, h2⟩ | ⟨a, b', h1, h2, h3⟩
  · rw [h2] at hb; cases hb
  · rw [h2] at hb; cases hb; exact ⟨a, h1, h3⟩

theorem forall₂_some_left {R : α → β → Prop} {l : List α} {l' : List β} (h : List.Forall₂ R l l')
    {i : ℕ} {a : α} (ha : l[i]? = some a) : ∃ b, l'[i]? = some b ∧ R a b := by
  rcases forall₂_getElem? h i with ⟨h1, _⟩ | ⟨a', b, h1, h2, h3⟩
  · rw [h1] at ha; cases ha
  · rw [h1] at ha; cases ha; exact ⟨b, h2, h3⟩

theorem forall₂_mem_right {R : α → β → Prop} {l : List α} {l' : List β} (h : List.Forall₂ R l l')
    {b : β} (hb : b ∈ l') : ∃ a ∈ l, R a b := by
  induction h with
  | nil => cases hb
  | cons hab _ ih =>
    rcases List.mem_cons.1 hb with rfl | hb
    · exact ⟨_, List.mem_cons_self .., hab⟩
    · obtain ⟨a, ha, h⟩ := ih hb; exact ⟨a, List.mem_cons_of_mem _ ha, h⟩

theorem forall₂_mem_left {R : α → β → Prop} {l : List α} {l' : List β} (h : List.Forall₂ R l l')
    {a : α} (ha : a ∈ l) : ∃ b ∈ l', R a b := by
  induction h with
  | nil => cases ha
  | cons hab _ ih =>
    rcases List.mem_cons.1 ha with rfl | ha
    · exact ⟨_, List.mem_cons_self .., hab⟩
    · obtain ⟨b, hb, h⟩ := ih ha; exact ⟨b, List.mem_cons_of_mem _ hb, h⟩

/-! ### Terms, filters, clauses -/

variable (S : Sem V)

mutual
theorem term_vars : ∀ {t : Efc.Core.Term} {t' : eval.Term V}, liftTerm t = some t' →
    ∀ x ∈ (Term.abs S t').vars S.voc, ∃ n ∈ Efc.Check.termVars t, u32 n = some x
  | .var y, t', h, x, hx => by
    simp only [liftTerm, Option.map_eq_map, Option.map_eq_some_iff] at h
    obtain ⟨y', hy, rfl⟩ := h
    simp only [Term.abs, Draft.Term.vars, Set.mem_singleton_iff] at hx; subst hx
    exact ⟨y, by simp [Efc.Check.termVars], hy⟩
  | .const v, t', h, x, hx => by
    simp only [liftTerm, Option.some.injEq] at h; subst h
    simp [Term.abs, Draft.Term.vars] at hx
  | .app f ts, t', h, x, hx => by
    simp only [liftTerm, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨f', _, ts', hts, rfl⟩ := h
    simp only [Term.abs, Draft.Term.vars] at hx
    obtain ⟨n, hn, h⟩ := terms_vars hts x (by simpa using hx)
    exact ⟨n, by simpa [Efc.Check.termVars] using hn, h⟩
theorem terms_vars : ∀ {ts : List Efc.Core.Term} {ts' : eval.Terms V}, liftTerms ts = some ts' →
    ∀ x, (∃ t ∈ Terms.abs S ts', x ∈ t.vars S.voc) → ∃ n ∈ Efc.Check.termsVars ts, u32 n = some x
  | [], ts', h, x, hx => by
    simp only [liftTerms, Option.some.injEq] at h; subst h
    simp [Terms.abs] at hx
  | t :: ts, ts', h, x, hx => by
    simp only [liftTerms, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨t', ht, ts', hts, rfl⟩ := h
    simp only [Terms.abs, List.mem_cons, exists_eq_or_imp] at hx
    rcases hx with hx | hx
    · obtain ⟨n, hn, h⟩ := term_vars ht x hx
      exact ⟨n, by simp [Efc.Check.termsVars, hn], h⟩
    · obtain ⟨n, hn, h⟩ := terms_vars hts x hx
      exact ⟨n, by simp [Efc.Check.termsVars, hn], h⟩
end

theorem terms_length : ∀ {ts : List Efc.Core.Term} {ts' : eval.Terms V}, liftTerms ts = some ts' →
    (Terms.abs S ts').length = ts.length
  | [], ts', h => by
    simp only [liftTerms, Option.some.injEq] at h; subst h; rfl
  | t :: ts, ts', h => by
    simp only [liftTerms, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨t', _, ts', hts, rfl⟩ := h
    simp [Terms.abs, terms_length hts]

theorem filter_vars : ∀ {f : Efc.Core.Filter} {f' : eval.Filter V}, liftFilter f = some f' →
    ∀ x ∈ (Filter.abs S f').fv, ∃ n ∈ Efc.Check.filterVars f, u32 n = some x
  | .tt, f', h, x, hx => by
    simp only [liftFilter, Option.some.injEq] at h; subst h; simp [Filter.abs, Draft.Filter.fv] at hx
  | .ff, f', h, x, hx => by
    simp only [liftFilter, Option.some.injEq] at h; subst h; simp [Filter.abs, Draft.Filter.fv] at hx
  | .pred p ts, f', h, x, hx => by
    simp only [liftFilter, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨p', _, ts', hts, rfl⟩ := h
    simp only [Filter.abs, Draft.Filter.fv] at hx
    exact terms_vars S hts x (by simpa using hx)
  | .and a b, f', h, x, hx | .or a b, f', h, x, hx => by
    simp only [liftFilter, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨a', ha, b', hb, rfl⟩ := h
    simp only [Filter.abs, Draft.Filter.fv, Set.mem_union] at hx
    rcases hx with hx | hx
    · obtain ⟨n, hn, h⟩ := filter_vars ha x hx; exact ⟨n, by simp [Efc.Check.filterVars, hn], h⟩
    · obtain ⟨n, hn, h⟩ := filter_vars hb x hx; exact ⟨n, by simp [Efc.Check.filterVars, hn], h⟩
  | .not a, f', h, x, hx => by
    simp only [liftFilter, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨a', ha, rfl⟩ := h
    simp only [Filter.abs, Draft.Filter.fv] at hx
    obtain ⟨n, hn, h⟩ := filter_vars ha x hx; exact ⟨n, by simpa [Efc.Check.filterVars] using hn, h⟩

theorem filter_reads : ∀ {f : Efc.Core.Filter} {f' : eval.Filter V}, liftFilter f = some f' →
    ∀ p ∈ freads f', ∃ n ∈ Efc.Check.filterReads f, u32 n = some p
  | .tt, f', h, p, hp => by
    simp only [liftFilter, Option.some.injEq] at h; subst h; cases hp
  | .ff, f', h, p, hp => by
    simp only [liftFilter, Option.some.injEq] at h; subst h; cases hp
  | .pred q ts, f', h, p, hp => by
    simp only [liftFilter, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨q', hq, ts', _, rfl⟩ := h
    simp only [freads, Set.mem_singleton_iff] at hp; subst hp
    exact ⟨q, by simp [Efc.Check.filterReads], hq⟩
  | .and a b, f', h, p, hp | .or a b, f', h, p, hp => by
    simp only [liftFilter, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨a', ha, b', hb, rfl⟩ := h
    simp only [freads, Set.mem_union] at hp
    rcases hp with hp | hp
    · obtain ⟨n, hn, h⟩ := filter_reads ha p hp; exact ⟨n, by simp [Efc.Check.filterReads, hn], h⟩
    · obtain ⟨n, hn, h⟩ := filter_reads hb p hp; exact ⟨n, by simp [Efc.Check.filterReads, hn], h⟩
  | .not a, f', h, p, hp => by
    simp only [liftFilter, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨a', ha, rfl⟩ := h
    simp only [freads] at hp
    obtain ⟨n, hn, h⟩ := filter_reads ha p hp; exact ⟨n, by simpa [Efc.Check.filterReads] using hn, h⟩

theorem liftClause_some {c : Efc.Core.Clause} {c' : eval.Clause V} (h : liftClause c = some c') :
    List.Forall₂ (fun k k' => liftList liftAtom k = some k') c.guards c'.guards.val ∧
      liftFilter c.filter = some c'.filter := by
  simp only [liftClause, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at h
  obtain ⟨g, hg, f, hf, rfl⟩ := h
  exact ⟨liftList_some hg, hf⟩

theorem clause_reads {c : Efc.Core.Clause} {c' : eval.Clause V} (h : liftClause c = some c') :
    ∀ p ∈ creads c', ∃ n ∈ Efc.Check.clauseReads c, u32 n = some p := by
  obtain ⟨hg, hf⟩ := liftClause_some h
  rintro p (⟨κ, hκ, args, ha⟩ | hp)
  · obtain ⟨k, hk, hkk⟩ := forall₂_mem_right hg hκ
    obtain ⟨a, ha', haa⟩ := forall₂_mem_right (liftList_some hkk) ha
    cases a with
    | pred q args0 =>
      simp only [liftAtom, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at haa
      obtain ⟨q', hq, _, _, he⟩ := haa
      cases he
      exact ⟨q, by
        simp only [Efc.Check.clauseReads, List.mem_append, List.mem_flatMap]
        exact .inl ⟨k, hk, _, ha', by simp [Efc.Check.atomReads]⟩, hq⟩
    | eq x v =>
      simp only [liftAtom, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at haa
      obtain ⟨_, _, he⟩ := haa; cases he
  · obtain ⟨n, hn, h⟩ := filter_reads hf p hp
    exact ⟨n, by simp [Efc.Check.clauseReads, hn], h⟩

theorem clauseOk_lift {c : Efc.Core.Clause} {c' : eval.Clause V} (h : liftClause c = some c')
    (hok : Efc.Check.clauseOk c = true) : ClauseOk S c' := by
  obtain ⟨hg, hf⟩ := liftClause_some h
  intro hnil
  rw [hnil] at hg
  have hc : c.guards = [] := List.forall₂_nil_right_iff.1 hg
  simp only [Efc.Check.clauseOk, hc, List.isEmpty_nil, Bool.not_true, Bool.false_or,
    List.isEmpty_iff] at hok
  ext x
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hx
  obtain ⟨n, hn, _⟩ := filter_vars S hf x hx
  rw [hok] at hn; cases hn

end EnfflashVerified
