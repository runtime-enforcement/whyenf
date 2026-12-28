/-
  The program read back keeps its rules: the conditions of `saturate_keeps_pn` hold when the
  compiler's program passes `Efc.Check.ruleOk`. Part 1: the polarities of the program read
  back are within those that the check computes (`clausePN_back`, `itemPN_back`).
-/
import Proof.KeepPN
import Proof.ReadMean
import Proof.Exclude

namespace EnfflashVerified
open Aeneas Aeneas.Std enfflash_core enfflash_core.eval enfflash_core.engine EnfflashCore Mono

variable {V : Type} [Vals V]

variable (S : Sem V)

/-- The names of a list of numbers. -/
def up (L : List ℕ) : Set U32 := {x | x.val ∈ L}

theorem up_append (A B : List ℕ) : up (A ++ B) = up A ∪ up B := by
  ext x; simp [up]

theorem filterPN_back : ∀ {f : Efc.Core.Filter} {f' : eval.Filter V}, liftFilter f = some f' →
    (filterPN (Filter.abs S f')).1 ⊆ up (Efc.Check.filterPN f).1 ∧
      (filterPN (Filter.abs S f')).2 ⊆ up (Efc.Check.filterPN f).2
  | .tt, f', h => by
    simp only [liftFilter, Option.some.injEq] at h; subst h
    exact ⟨by simp [Filter.abs, filterPN], by simp [Filter.abs, filterPN]⟩
  | .ff, f', h => by
    simp only [liftFilter, Option.some.injEq] at h; subst h
    exact ⟨by simp [Filter.abs, filterPN], by simp [Filter.abs, filterPN]⟩
  | .pred p ts, f', h => by
    simp only [liftFilter, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨p', hp, ts', _, rfl⟩ := h
    refine ⟨?_, by simp [Filter.abs, filterPN]⟩
    simp only [Filter.abs, filterPN, Efc.Check.filterPN, Set.singleton_subset_iff, up,
      Set.mem_setOf_eq, List.mem_singleton]
    exact (u32_some hp).1
  | .and a b, f', h | .or a b, f', h => by
    simp only [liftFilter, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨a', ha, b', hb, rfl⟩ := h
    have h1 := filterPN_back ha
    have h2 := filterPN_back hb
    simp only [Filter.abs, filterPN, Efc.Check.filterPN, up_append]
    exact ⟨Set.union_subset_union h1.1 h2.1, Set.union_subset_union h1.2 h2.2⟩
  | .not a, f', h => by
    simp only [liftFilter, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨a', ha, rfl⟩ := h
    have h1 := filterPN_back ha
    simp only [Filter.abs, filterPN, Efc.Check.filterPN]
    exact ⟨h1.2, h1.1⟩

theorem atomReads_back {a₀ : Efc.Core.Atom} {a' : eval.Atom V} (h : liftAtom a₀ = some a') :
    atomReads (Atom.abs S a') ⊆ up (Efc.Check.atomReads a₀) := by
  cases a₀ with
  | pred p args =>
    simp only [liftAtom, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨p', hp, _, _, rfl⟩ := h
    simp only [Atom.abs, atomReads, Efc.Check.atomReads, Set.singleton_subset_iff, up,
      Set.mem_setOf_eq, List.mem_singleton]
    exact (u32_some hp).1
  | eq y v =>
    simp only [liftAtom, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨_, _, rfl⟩ := h
    simp [Atom.abs, atomReads]

theorem clausePN_back {c₀ : Efc.Core.Clause} {c' : eval.Clause V} (hc : liftClause c₀ = some c')
    (hconj : ConjOk c') :
    (clausePN (clauseBack S c')).1 ⊆ up (Efc.Check.clausePN c₀).1 ∧
      (clausePN (clauseBack S c')).2 ⊆ up (Efc.Check.clausePN c₀).2 := by
  have hf := filterPN_back S (liftClause_some hc).2
  rcases clauseBack_eq S hconj with ⟨hg, he⟩ | ⟨π, he, _⟩
  · rw [he]
    simp only [clausePN, Efc.Check.clausePN, guards_nil hc hg, List.flatMap_nil, List.nil_append]
    exact hf
  · rw [he]
    simp only [clausePN, optPN, Efc.Check.clausePN, up_append]
    refine ⟨Set.union_subset ?_ (hf.1.trans Set.subset_union_right), hf.2⟩
    rintro p ⟨κ, hκ, γ, hγ, hp⟩
    obtain ⟨k₀, hk₀, k', hk', hκ'⟩ := guard_src S hc hconj he hκ
    rw [hκ', List.mem_map] at hγ
    obtain ⟨a', ha', rfl⟩ := hγ
    obtain ⟨a₀, ha₀, hl⟩ := forall₂_mem_right (liftList_some hk') ha'
    have := atomReads_back S hl hp
    simp only [up, Set.mem_setOf_eq, List.mem_flatMap] at this ⊢
    exact .inl ⟨k₀, hk₀, a₀, ha₀, this⟩


theorem optPN_back {r₀ : Option Efc.Core.Clause} {r' : Option (eval.Clause V)}
    (h : liftOpt liftClause r₀ = some r') (hconj : ∀ c ∈ r', ConjOk c) :
    (optClausePN (r'.map (clauseBack S))).1 ⊆ up (match r₀ with | some r => (Efc.Check.clausePN r).1 | none => []) ∧
      (optClausePN (r'.map (clauseBack S))).2 ⊆ up (match r₀ with | some r => (Efc.Check.clausePN r).2 | none => []) := by
  cases r₀ with
  | none => simp [liftOpt] at h; subst h; simp [optClausePN]
  | some r₀ =>
    simp only [liftOpt, Option.map_eq_map, Option.map_eq_some_iff] at h
    obtain ⟨r'', hr'', rfl⟩ := h
    exact clausePN_back S hr'' (hconj r'' rfl)

/-- The polarities of a definition read back are within those of the check. -/
theorem defPN_back {d₀ : Efc.Core.Def} {d' : engine.Def V} (win : U32 → Option (ℕ × Option ℕ)) (h : DefLift d₀ d')
    (hconj : ∀ c ∈ Efc.Check.defClauses d₀, Efc.Check.conjOk c = true) :
    (itemPN (defBack S win d')).1 ⊆ up (Efc.Check.defPN d₀).1 ∧
      (itemPN (defBack S win d')).2 ⊆ up (Efc.Check.defPN d₀).2 := by
  cases h with
  | @table p₀ cols a r p' cols' a' r' h1 h2 h3 h4 =>
    have ha := clausePN_back S h3 (conjOk_lift h3 (hconj a (by cases r <;> simp [Efc.Check.defClauses])))
    have hr := optPN_back S h4 (fun c hc => by
      cases r with
      | none => simp [liftOpt] at h4; subst h4; cases hc
      | some r₀ =>
        simp only [liftOpt, Option.map_eq_map, Option.map_eq_some_iff] at h4
        obtain ⟨r'', hr'', rfl⟩ := h4
        cases hc
        exact conjOk_lift hr'' (hconj r₀ (by simp [Efc.Check.defClauses])))
    cases r with
    | none =>
      simp only [defBack, itemPN, Efc.Check.defPN] at hr ⊢
      simp only [up, Set.subset_def, Set.mem_setOf_eq] at hr
      exact ⟨Set.union_subset ha.1 fun x hx => absurd (hr.2 x hx) (by simp),
        Set.union_subset ha.2 fun x hx => absurd (hr.1 x hx) (by simp)⟩
    | some r₀ =>
      simp only [defBack, itemPN, Efc.Check.defPN, up_append] at hr ⊢
      exact ⟨Set.union_subset_union ha.1 hr.2, Set.union_subset_union ha.2 hr.1⟩
  | lagged => simp [defBack, itemPN]
  | @let_ p₀ cols c p' cols' c' h1 h2 h3 =>
    simpa [defBack, itemPN, Efc.Check.defPN] using
      clausePN_back S h3 (conjOk_lift h3 (hconj c (by simp [Efc.Check.defClauses])))
  | @agg p₀ f args groups vars c p' f' args' groups' vars' c' h1 h2 h3 h4 h5 h6 =>
    have hc := clausePN_back S h6 (conjOk_lift h6 (hconj c (by simp [Efc.Check.defClauses])))
    simp only [defBack, itemPN, Efc.Check.defPN, up_append]
    exact ⟨Set.union_subset_union hc.1 hc.2, Set.union_subset_union hc.1 hc.2⟩

section
variable {R : Type} (table : ℕ → table.Table V R) {l : Efc.Core.Loaded} {prog : engine.Program V}
  {kinds : List (eval.Relation V R)} {ws : List (U32 × U64 × Option U64)} {tpv : Ext.Place → V}
  (hok : Efc.Check.ok l = true) (hA : AggArity S l) (hp : liftProgram l.prog = some prog)
  (hk : liftRels table l.rels = some kinds)

include hok hA hp hk in
/-- Each definition read back has an item of the check, with its name and wider polarities. -/
theorem itemsPN_back : ∀ x ∈ (defsOf (readback S l prog kinds ws tpv).prog), ∃ e ∈ Efc.Check.itemsPN l,
    x.1.val = e.1 ∧ (itemPN x.2).1 ⊆ up e.2.1 ∧ (itemPN x.2).2 ⊆ up e.2.2 := by
  have P := passes hok
  rintro ⟨q, it⟩ hx
  have hq := (EnfflashCore.mem_defs.1 hx).2
  rcases defs_back S table hok hA hp hk _ hx with ⟨d₀, hd₀, d', hl, he⟩ | ⟨t, ht, he⟩
  · simp only at he
    subst he
    have hL := defLift hl
    have hn := hL.name
    have hq' : q = defName d' := by
      cases d' <;> simp only [defBack, Draft.Item.defName?, Option.some.injEq] at hq <;>
        exact hq.symm
    subst hq'
    refine ⟨(Efc.Check.defName d₀, Efc.Check.defPN d₀), ?_, (u32_some hn).1, ?_⟩
    · simp only [Efc.Check.itemsPN, List.mem_append, List.mem_map]
      exact .inl ⟨d₀, hd₀, rfl⟩
    · exact defPN_back S _ hL (P.conjDefs d₀ hd₀)
  · simp only at he
    subst he
    obtain ⟨args, c₀, a', h1, hc, ha, hta⟩ := test_core hk ht
    simp only [testBack, Draft.Item.defName?, Option.some.injEq] at hq
    subst hq
    refine ⟨(t.1.val, Efc.Check.clausePN c₀), ?_, rfl, ?_⟩
    · simp only [Efc.Check.itemsPN, List.mem_append, List.mem_filterMap, List.mem_range]
      refine .inr ⟨t.1.val, (List.getElem?_eq_some_iff.1 h1).1, ?_⟩
      rw [h1]
    · simpa [testBack, itemPN] using clausePN_back S hc (conjOk_lift hc (P.conjTests _ _ _ h1))

theorem closedPN_spec {its : List (ℕ × List ℕ × List ℕ)} {E : List ℕ × List ℕ}
    (h : Efc.Check.closedPN its E = true) : ∀ e ∈ its,
      (e.1 ∈ E.1 → (∀ x ∈ e.2.1, x ∈ E.1) ∧ ∀ x ∈ e.2.2, x ∈ E.2) ∧
      (e.1 ∈ E.2 → (∀ x ∈ e.2.2, x ∈ E.1) ∧ ∀ x ∈ e.2.1, x ∈ E.2) := by
  simp only [Efc.Check.closedPN, Efc.Check.stepPN, Bool.and_eq_true, List.all_eq_true,
    List.contains_iff_mem, List.mem_flatMap, List.mem_append] at h
  intro e he
  refine ⟨fun h1 => ⟨fun x hx => h.1 x ⟨e, he, .inl ?_⟩, fun x hx => h.2 x ⟨e, he, .inl ?_⟩⟩,
    fun h1 => ⟨fun x hx => h.1 x ⟨e, he, .inr ?_⟩, fun x hx => h.2 x ⟨e, he, .inr ?_⟩⟩⟩ <;>
    simpa [List.contains_iff_mem, h1] using hx

include hok hA hp hk in
/-- Closed polarities of the check are closed for the definitions read back. -/
theorem pclosed_back {E : List ℕ × List ℕ} (h : Efc.Check.closedPN (Efc.Check.itemsPN l) E = true) :
    PClosed (defsOf (readback S l prog kinds ws tpv).prog) (up E.1) (up E.2) := by
  intro x hx
  obtain ⟨e, he, hn, h1, h2⟩ := itemsPN_back S table hok hA hp hk x hx
  have hc := closedPN_spec h e he
  refine ⟨fun hp => ?_, fun hp => ?_⟩
  · have hp' : e.1 ∈ E.1 := by rw [← hn]; exact hp
    exact ⟨h1.trans fun y hy => (hc.1 hp').1 _ hy, h2.trans fun y hy => (hc.1 hp').2 _ hy⟩
  · have hp' : e.1 ∈ E.2 := by rw [← hn]; exact hp
    exact ⟨h1.trans fun y hy => (hc.2 hp').2 _ hy, h2.trans fun y hy => (hc.2 hp').1 _ hy⟩

/-- The polarities that the check computes for a rule. -/
def Epn (l : Efc.Core.Loaded) (r : Efc.Core.Rule) : Set U32 × Set U32 :=
  (up (Efc.Check.readsPN l r.trigger).1, up (Efc.Check.readsPN l r.trigger).2)

include hok hA hp hk in
theorem depPN_back {r₀ : Efc.Core.Rule} {r' : engine.Rule V} (hl : liftRule r₀ = some r')
    (hr : r₀ ∈ Efc.Check.rules l.prog) (hro : Efc.Check.ruleReadsOk l r₀ = true) (k : ℕ) :
    Keep.DepPN (readback S l prog kinds ws tpv) (Epn l r₀) (ruleBack S k r') := by
  have P := passes hok
  simp only [Efc.Check.ruleReadsOk, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at hro
  refine ⟨pclosed_back S table hok hA hp hk hro.1.1, fun c hc => ?_⟩
  simp only [ruleBack, Keep.trigger, Option.some.injEq] at hc
  subst hc
  simp only [liftRule, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at hl
  obtain ⟨_, _, _, _, _, _, c', hc', rfl⟩ := hl
  have hb := clausePN_back S hc' (conjOk_lift hc' (P.conjRules r₀ hr))
  exact ⟨hb.1.trans fun x hx => hro.1.2 _ hx, hb.2.trans fun x hx => hro.2 _ hx⟩

/-- A rule read back does nothing against polarities that the rule doesn't touch (`ruleAllowedPN`). -/
theorem not_touches_pn {E : List ℕ × List ℕ} {r₁ : Efc.Core.Rule} {r' : engine.Rule V} (hl : liftRule r₁ = some r')
    (h : Efc.Check.ruleAllowedPN E r₁ = true) (last : Bool) (k : ℕ) :
    ¬ Keep.TouchesPN last (up E.1, up E.2) (ruleBack S k r') := by
  simp only [liftRule, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at hl
  obtain ⟨p, hp, _, _, w, hw, _, _, rfl⟩ := hl
  rintro ⟨hi, q, hq, hs⟩
  simp only [ruleBack, Keep.writes, Option.some.injEq] at hq
  subst hq
  have himm : Efc.Check.immediate r₁ = true := by
    cases h1 : r₁.when with
    | now => simp [Efc.Check.immediate, h1]
    | delay n e =>
      rw [h1] at hw
      simp only [liftWhen, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at hw
      obtain ⟨n', hn', _, _, rfl⟩ := hw
      simp only [ruleBack, whenBack, Keep.Imm] at hi
      simp only [Efc.Check.immediate, h1, beq_iff_eq]
      rw [← u64_some hn']; exact hi.2
    | next n e =>
      rw [h1] at hw
      simp only [liftWhen, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at hw
      obtain ⟨n', hn', _, _, rfl⟩ := hw
      simp [ruleBack, whenBack, Keep.Imm] at hi
  simp only [Efc.Check.ruleAllowedPN, himm, Bool.not_true, Bool.false_or,
    Bool.not_eq_eq_eq_not, Bool.not_true] at h
  have hv := (u32_some hp).1
  rcases hs with ⟨hs, hq⟩ | ⟨hs, hq⟩
  · have hc : r₁.cause = true := by
      cases hc : r₁.cause <;> simp_all [ruleBack, Keep.sign, signOf]
    simp only [hc, if_true] at h
    have : E.1.contains r₁.event = true := by
      rw [List.contains_iff_mem, ← hv]; exact hq
    rw [this] at h; cases h
  · have hc : r₁.cause = false := by
      cases hc : r₁.cause <;> simp_all [ruleBack, Keep.sign, signOf]
    simp only [hc] at h
    have : E.2.contains r₁.event = true := by
      rw [List.contains_iff_mem, ← hv]; exact hq
    simp only [Bool.false_eq_true, if_false] at h
    rw [this] at h; cases h

theorem not_touches_back {r₀ r₁ : Efc.Core.Rule} {r' : engine.Rule V} (hl : liftRule r₁ = some r')
    (h : Efc.Check.ruleAllowed l r₀ r₁ = true) (last : Bool) (k : ℕ) :
    ¬ Keep.TouchesPN last (Epn l r₀) (ruleBack S k r') := by
  exact not_touches_pn S hl h last k



open Classical in
/-- The polarities of an item of the program read back: those of its rule in the compiler's
    program, for a rule read back; everything, otherwise. -/
noncomputable def Erule (l : Efc.Core.Loaded) (it : Draft.Item S.voc.toNames) : Set U32 × Set U32 :=
  match it with
  | .rule (some lb) .. => match (Efc.Check.rules l.prog)[lb.id.length]? with
    | some r₀ => if ∃ r', liftRule r₀ = some r' ∧ it = ruleBack S lb.id.length r' then Epn l r₀
      else (Set.univ, Set.univ)
    | none => (Set.univ, Set.univ)
  | _ => (Set.univ, Set.univ)

theorem erule_eq {r₀ : Efc.Core.Rule} {r' : engine.Rule V} {k : ℕ}
    (hk : (Efc.Check.rules l.prog)[k]? = some r₀) (hl : liftRule r₀ = some r') :
    Erule S l (ruleBack S k r') = Epn l r₀ := by
  simp only [Erule, ruleBack, label_length, hk]
  rw [if_pos]
  exact ⟨r', hl, by simp [ruleBack, label_length]⟩

theorem erule_cases (it : Draft.Item S.voc.toNames) : Erule S l it = (Set.univ, Set.univ) ∨
    ∃ k r₀ r', (Efc.Check.rules l.prog)[k]? = some r₀ ∧ liftRule r₀ = some r' ∧
      it = ruleBack S k r' ∧ Erule S l it = Epn l r₀ := by
  unfold Erule
  split
  · rename_i lb _ _ _ _ _ _
    split
    · rename_i r₀ hr₀
      split
      · rename_i h
        obtain ⟨r', hl, he⟩ := h
        exact .inr ⟨_, r₀, r', hr₀, hl, he, rfl⟩
      · exact .inl rfl
    · exact .inl rfl
  · exact .inl rfl

theorem readsOk_of_ordered : ∀ {ss : List Efc.Core.Section}, Efc.Check.sectionsOrdered l ss = true →
    ∀ r ∈ ss.flatMap (·.rules), Efc.Check.ruleReadsOk l r = true
  | [], _, r, hr => by cases hr
  | s :: ss, h, r, hr => by
    simp only [Efc.Check.sectionsOrdered, Bool.and_eq_true, List.all_eq_true] at h
    simp only [List.flatMap_cons, List.mem_append] at hr
    rcases hr with hr | hr
    · exact (h.1.2 r hr).1
    · exact readsOk_of_ordered h.2 r hr

include hok hA hp hk in
theorem depPN_all (ho : Efc.Check.sectionsOrdered l l.prog.sections = true) (it : Draft.Item S.voc.toNames) :
    Keep.DepPN (readback S l prog kinds ws tpv) (Erule S l it) it := by
  rcases erule_cases S it with h | ⟨k, r₀, r', hk', hl, rfl, h⟩
  · rw [h]
    exact ⟨fun _ _ => ⟨fun _ => ⟨Set.subset_univ _, Set.subset_univ _⟩,
      fun _ => ⟨Set.subset_univ _, Set.subset_univ _⟩⟩,
      fun _ _ => ⟨Set.subset_univ _, Set.subset_univ _⟩⟩
  · rw [h]
    have hr : r₀ ∈ Efc.Check.rules l.prog := List.mem_of_getElem? hk'
    exact depPN_back S table hok hA hp hk hl hr (readsOk_of_ordered ho r₀ hr) k

/-- A rule of the compiler's program and the rule read back from it. -/
def RuleCorr (l : Efc.Core.Loaded) (r₀ : Efc.Core.Rule) (it : Draft.Item S.voc.toNames) : Prop :=
  ∃ k r', liftRule r₀ = some r' ∧ it = ruleBack S k r' ∧ Erule S l it = Epn l r₀ ∧
    (Efc.Check.rules l.prog)[k]? = some r₀

def SecCorr (l : Efc.Core.Loaded) (s₀ : Efc.Core.Section) (s' : Draft.SecKind × List (Draft.Item S.voc.toNames)) :
    Prop :=
  s'.1 = (if s₀.fixpoint then .fixpoint else .once) ∧ List.Forall₂ (RuleCorr S l) s₀.rules s'.2

theorem not_touches_corr {r₀ r₁ : Efc.Core.Rule} {it it' : Draft.Item S.voc.toNames} (hc : RuleCorr S l r₀ it)
    (hc' : RuleCorr S l r₁ it') (h : Efc.Check.ruleAllowed l r₀ r₁ = true) (last : Bool) :
    ¬ Keep.TouchesPN last (Erule S l it) it' := by
  obtain ⟨_, _, _, _, he, -⟩ := hc
  obtain ⟨k, r', hl, rfl, _⟩ := hc'
  rw [he]
  exact not_touches_back S hl h last k

theorem once_back {last : Bool} {rs₀ : List Efc.Core.Rule} {its : List (Draft.Item S.voc.toNames)}
    (hcs : List.Forall₂ (RuleCorr S l) rs₀ its) : Efc.Check.onceRules l rs₀ = true →
      Keep.OnceOkPN last (Erule S l) its := by
  induction hcs with
  | nil => intro _; trivial
  | @cons r₀ it rs₀ its hc hcs ih =>
    intro h
    simp only [Efc.Check.onceRules, Bool.and_eq_true, List.all_eq_true] at h
    refine ⟨fun it' hit' => ?_, ih h.2⟩
    obtain ⟨r₁, hr₁, hc'⟩ := forall₂_mem_right (List.Forall₂.cons hc hcs) hit'
    exact not_touches_corr S hc hc' (h.1 r₁ hr₁) last

theorem order_back {last : Bool} {ss₀ : List Efc.Core.Section}
    {ss : List (Draft.SecKind × List (Draft.Item S.voc.toNames))}
    (hcs : List.Forall₂ (SecCorr S l) ss₀ ss) : Efc.Check.sectionsOrdered l ss₀ = true →
      Keep.OrderOkPN last (Erule S l) ss := by
  induction hcs with
  | nil => intro _; trivial
  | @cons s₀ s ss₀ ss hc hcs ih =>
    intro h
    simp only [Efc.Check.sectionsOrdered, Bool.and_eq_true, List.all_eq_true] at h
    refine ⟨fun it hit s' hs' it' hit' => ?_, fun hk => ?_, ih h.2⟩
    · obtain ⟨r₀, hr₀, hc₀⟩ := forall₂_mem_right hc.2 hit
      obtain ⟨s₀', hs₀', hcs'⟩ := forall₂_mem_right hcs hs'
      obtain ⟨r₁, hr₁, hc₁⟩ := forall₂_mem_right hcs'.2 hit'
      exact not_touches_corr S hc₀ hc₁ ((h.1.2 r₀ hr₀).2 r₁ (List.mem_flatMap.2 ⟨s₀', hs₀', hr₁⟩)) last
    · have hf : s₀.fixpoint = false := by
        cases hfx : s₀.fixpoint
        · rfl
        · rw [hc.1, hfx] at hk; cases hk
      have := h.1.1
      rw [hf, Bool.false_or] at this
      exact once_back S hc.2 this


theorem rules_corr : ∀ {rs₀ : List Efc.Core.Rule} {rs : List (engine.Rule V)} (k : ℕ),
    List.Forall₂ (fun r₀ r => liftRule r₀ = some r) rs₀ rs →
    (∀ j r₀, rs₀[j]? = some r₀ → (Efc.Check.rules l.prog)[k + j]? = some r₀) →
    List.Forall₂ (RuleCorr S l) rs₀ ((rs.zipIdx k).map fun (r, i) => ruleBack S i r)
  | [], [], _, .nil, _ => .nil
  | r₀ :: rs₀, r :: rs, k, .cons h hs, hidx => by
    rw [List.zipIdx_cons, List.map_cons]
    refine .cons ⟨k, r, h, rfl, erule_eq S (by simpa using hidx 0 r₀ rfl) h, by simpa using hidx 0 r₀ rfl⟩
      (rules_corr (k + 1) hs fun j r₁ hj => ?_)
    have := hidx (j + 1) r₁ (by simpa using hj)
    rwa [show k + (j + 1) = k + 1 + j by omega] at this

theorem secs_corr : ∀ {ss₀ : List Efc.Core.Section} {ss : List (engine.Section V)} (k : ℕ),
    List.Forall₂ (fun s₀ s => liftSection s₀ = some s) ss₀ ss →
    (∀ j r₀, (ss₀.flatMap (·.rules))[j]? = some r₀ → (Efc.Check.rules l.prog)[k + j]? = some r₀) →
    List.Forall₂ (SecCorr S l) ss₀ (Draft.sections (secItems S k ss) none)
  | [], [], _, .nil, _ => by cases (rfl : ([] : List (engine.Section V)) = []); exact .nil
  | s₀ :: ss₀, s :: ss, k, .cons h hs, hidx => by
    rw [sectionsAux_secItems]
    simp only [liftSection, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨rs, hrs, rfl⟩ := h
    have hf := liftList_some hrs
    refine .cons ⟨rfl, rules_corr S k hf fun j r₀ hj => hidx j r₀ ?_⟩
      (secs_corr (k + rs.val.length) hs fun j r₀ hj => ?_)
    · rw [List.flatMap_cons, List.getElem?_append_left (List.getElem?_eq_some_iff.1 hj).1]; exact hj
    · have hlen : s₀.rules.length = rs.val.length := hf.length_eq
      have := hidx (s₀.rules.length + j) r₀ (by
        rw [List.flatMap_cons, List.getElem?_append_right (by omega)]; simpa using hj)
      rwa [hlen, show k + (rs.val.length + j) = k + rs.val.length + j by omega] at this

include hp in
theorem sections_corr :
    List.Forall₂ (SecCorr S l) l.prog.sections (Draft.sections (readback S l prog kinds ws tpv).prog.items none) := by
  obtain ⟨_, hsecs, _⟩ := liftProgram_some hp
  have hsec : (Draft.sections (readback S l prog kinds ws tpv).prog.items none) =
      Draft.sections (secItems S 0 prog.sections.val) none := by
    show Draft.sections (_ ++ _) none = _
    refine sectionsAux_nonsec _ _ fun it hit => ?_
    obtain ⟨p, _, hi⟩ := List.mem_filterMap.1 hit
    rcases itemOf_cases S hi with ⟨d, _, _, rfl⟩ | ⟨t, _, _, rfl⟩
    · cases d <;> exact ⟨rfl, fun _ h => by cases h⟩
    · exact ⟨rfl, fun _ h => by cases h⟩
  rw [hsec]
  exact secs_corr S 0 hsecs fun j r₀ hj => by simpa [Efc.Check.rules] using hj


/-- What `Efc.Check.ruleOk` says. -/
structure RulePasses (l : Efc.Core.Loaded) : Prop where
  noConflict : ∀ r ∈ Efc.Check.rules l.prog, ∀ r' ∈ Efc.Check.rules l.prog,
    (!r.cause || r'.cause || r.event != r'.event || Efc.Check.apart l r r') = true
  ordered : Efc.Check.sectionsOrdered l l.prog.sections = true
  nextPos : ∀ r ∈ Efc.Check.rules l.prog, ∀ n e, r.when = .next n e → 1 ≤ n
  binds : ∀ r ∈ Efc.Check.rules l.prog, Efc.Check.ruleBinds r = true
  notTp : ∀ r ∈ Efc.Check.rules l.prog, l.names[r.event]? ≠ some "_tp"
  notDef : ∀ r ∈ Efc.Check.rules l.prog, ∀ d ∈ l.prog.defs, Efc.Check.defName d ≠ r.event
  rows : ∀ r ∈ Efc.Check.rules l.prog, ∃ w sp, l.rels[r.event]? = some (.rows w sp)

theorem rulePasses (h : Efc.Check.ruleOk l = true) : RulePasses l := by
  simp only [Efc.Check.ruleOk, Efc.Check.ruleConds, List.all_cons, List.all_nil, Bool.and_true,
    Bool.and_eq_true, List.all_eq_true] at h
  refine ⟨h.2.2.2.1, h.2.2.2.2.1, fun r hr n e hw => ?_, h.1, fun r hr => by simpa using h.2.1 r hr,
    fun r hr d hd => by simpa using (h.2.2.1 r hr).1 d hd, fun r hr => ?_⟩
  · have := h.2.2.2.2.2 r hr
    rw [hw] at this
    simpa using this
  have := (h.2.2.1 r hr).2
  split at this
  · rename_i w sp hrel; exact ⟨w, sp, hrel⟩
  · cases this

theorem secItems_writes : ∀ (k : ℕ) (ss : List (engine.Section V)) (it : Draft.Item S.voc.toNames),
    it ∈ secItems S k ss → Keep.writes it ≠ none →
      ∃ s ∈ ss, ∃ r ∈ s.rules.val, ∃ i, it = ruleBack S i r
  | _, [], _, h, _ => by cases h
  | k, s :: ss, it, h, hw => by
    simp only [secItems, List.cons_append, List.mem_cons, List.mem_append, List.mem_map] at h
    rcases h with rfl | ⟨⟨r, i⟩, hri, rfl⟩ | h
    · exact absurd rfl hw
    · exact ⟨s, List.mem_cons_self, r,
        List.mem_of_getElem? (List.mk_mem_zipIdx_iff_le_and_getElem?_sub.1 hri).2, i, rfl⟩
    · obtain ⟨s', hs', r, hr, i, he⟩ := secItems_writes _ ss it h hw
      exact ⟨s', List.mem_cons_of_mem _ hs', r, hr, i, he⟩

include hp in
/-- An item of the program read back that writes is a rule read back. -/
theorem writes_back {it : Draft.Item S.voc.toNames} (hit : it ∈ (readback S l prog kinds ws tpv).prog.items)
    (hw : Keep.writes it ≠ none) :
    ∃ r₀ ∈ Efc.Check.rules l.prog, ∃ r', liftRule r₀ = some r' ∧ ∃ i, it = ruleBack S i r' := by
  obtain ⟨_, hsecs, _⟩ := liftProgram_some hp
  have hi : (readback S l prog kinds ws tpv).prog.items = (Efc.Check.evalOrder l).filterMap
      (itemOf S prog kinds (winOf ws)) ++ secItems S 0 prog.sections.val := rfl
  rw [hi, List.mem_append] at hit
  rcases hit with hit | hit
  · obtain ⟨p, _, hip⟩ := List.mem_filterMap.1 hit
    rcases itemOf_cases S hip with ⟨d, _, _, rfl⟩ | ⟨t, _, _, rfl⟩
    · cases d <;> exact absurd rfl hw
    · exact absurd rfl hw
  · obtain ⟨s, hs, r, hr, i, rfl⟩ := secItems_writes S 0 _ it hit hw
    obtain ⟨s₀, hs₀, hl⟩ := forall₂_mem_right hsecs hs
    simp only [liftSection, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hl
    obtain ⟨rs, hrs, rfl⟩ := hl
    obtain ⟨r₀, hr₀, hl⟩ := forall₂_mem_right (liftList_some hrs) hr
    exact ⟨r₀, List.mem_flatMap.2 ⟨s₀, hs₀, hr₀⟩, r, hl, i, rfl⟩

theorem effect_cval {r₀ : Efc.Core.Rule} {r' : engine.Rule V} (hl : liftRule r₀ = some r') {k : ℕ} {e : Draft.REv S.voc}
    (h : Keep.Effect (ruleBack S k r') e) : u32 r₀.event = some e.1 ∧ ∃ v, r₀.args.mapM (Excl.cval S v) = some e.2 := by
  simp only [liftRule, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hl
  obtain ⟨p, hp, ts, hts, _, _, _, _, rfl⟩ := hl
  obtain ⟨h1, v, hv⟩ := h
  exact ⟨h1 ▸ hp, v, by rw [← Excl.evalList_cval S hts]; exact hv⟩

theorem now_back {r₀ : Efc.Core.Rule} {r' : engine.Rule V} (hl : liftRule r₀ = some r') (k : ℕ)
    (h : Efc.Check.isNow r₀ = true) : Keep.Now (ruleBack S k r') := by
  simp only [liftRule, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hl
  obtain ⟨_, _, _, _, w, hw, _, _, rfl⟩ := hl
  cases hw0 : r₀.when <;> simp only [Efc.Check.isNow, hw0, Bool.false_eq_true] at h
  rw [hw0] at hw
  simp only [liftWhen, Option.some.injEq] at hw
  subst hw; trivial

theorem fromEvent_split {e : ℕ} : ∀ {ss : List Efc.Core.Section} {pre s post}, ss = pre ++ s :: post →
    s.rules.any (·.event == e) = true → ∀ s' ∈ s :: post, s' ∈ Efc.Check.fromEvent e ss
  | _, [], s, post, rfl, h, s', hs' => by simp only [List.nil_append, Efc.Check.fromEvent, h, if_true]; exact hs'
  | _, t :: pre, s, post, rfl, h, s', hs' => by
    simp only [List.cons_append, Efc.Check.fromEvent]
    split
    · exact List.mem_cons_of_mem _ (List.mem_append_right _ hs')
    · exact fromEvent_split rfl h s' hs'

theorem forall₂_split {α β : Type} {R : α → β → Prop} : ∀ {l : List α} {pre : List β} {s : β} {post : List β},
    List.Forall₂ R l (pre ++ s :: post) → ∃ pre₀ s₀ post₀, l = pre₀ ++ s₀ :: post₀ ∧ R s₀ s ∧ List.Forall₂ R post₀ post
  | _, [], _, _, .cons h hs => ⟨[], _, _, rfl, h, hs⟩
  | _, _ :: pre, _, _, .cons _ hs => by
    obtain ⟨p, s₀, q, rfl, h1, h2⟩ := forall₂_split (pre := pre) hs
    exact ⟨_ :: p, s₀, q, rfl, h1, h2⟩

include hp in
/-- What the check finds settled is settled in the program read back. -/
theorem settled_back {e p : ℕ} {q : U32} (hq : u32 e = some q) (h : Efc.Check.settled l e p = true) (last : Bool) :
    Keep.Settled (readback S l prog kinds ws tpv) last (up (Efc.Check.readsBoth l p).1, up (Efc.Check.readsBoth l p).2) q := by
  simp only [Efc.Check.settled, Bool.and_eq_true, List.all_eq_true] at h
  intro pre s post hs ⟨it, hit, hw⟩ s' hs' it' hit'
  obtain ⟨pre₀, s₀, post₀, hs₀, hc, hcs⟩ := forall₂_split (hs ▸ sections_corr S hp)
  obtain ⟨s₁, hs₁, hc₁⟩ := forall₂_mem_right (List.Forall₂.cons hc hcs) hs'
  obtain ⟨r₀, hr₀, k, r', hl, rfl, _⟩ := forall₂_mem_right hc.2 hit
  obtain ⟨r₁, hr₁, k₁, r₁', hl₁, rfl, _⟩ := forall₂_mem_right hc₁.2 hit'
  have he : s₀.rules.any (·.event == e) = true := by
    simp only [liftRule, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hl
    obtain ⟨p', hp', _, _, _, _, _, _, rfl⟩ := hl
    simp only [ruleBack, Keep.writes, Option.some.injEq] at hw
    subst hw
    exact List.any_eq_true.2 ⟨r₀, hr₀, by rw [beq_iff_eq, ← (u32_some hp').1, ← (u32_some hq).1]⟩
  exact not_touches_pn S hl₁ (h.2 s₁ (fromEvent_split hs₀ he s₁ hs₁) r₁ hr₁) last k₁

include hok hA hp hk in
/-- Rules that the check finds apart never do the same event. -/
theorem apart_back {r₀ r₁ : Efc.Core.Rule} {r r' : engine.Rule V} {k k' : ℕ} (hr₀ : r₀ ∈ Efc.Check.rules l.prog)
    (hr₁ : r₁ ∈ Efc.Check.rules l.prog) (hl : liftRule r₀ = some r) (hl' : liftRule r₁ = some r')
    (h : (r₀.event != r₁.event || Efc.Check.apart l r₀ r₁) = true) :
    Keep.Apart (readback S l prog kinds ws tpv) (ruleBack S k r) (ruleBack S k' r') := by
  simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, Efc.Check.apart, Bool.and_eq_true] at h
  rcases h with h | h | ⟨⟨hn, hn'⟩, h⟩
  · refine .inl fun e he he' => h ?_
    rw [← (u32_some (effect_cval S hl he).1).1, ← (u32_some (effect_cval S hl' he').1).1]
  · refine .inl fun e he he' => ?_
    obtain ⟨_, v, hv⟩ := effect_cval S hl he
    obtain ⟨_, v', hv'⟩ := effect_cval S hl' he'
    rw [Excl.constsApart_cval S hv hv'] at h; cases h
  refine .inr ⟨now_back S hl k hn, now_back S hl' k' hn', fun last T τ D x x' y e hm he he' => ?_⟩
  have hev := (effect_cval S hl (Keep.effects_effect _ T τ D x _ e he)).1
  have P := passes hok
  simp only [liftRule, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hl hl'
  obtain ⟨_, _, ts, hts, _, _, c, hc, rfl⟩ := hl
  obtain ⟨_, _, ts', hts', _, _, c', hc', rfl⟩ := hl'
  obtain ⟨v, hv, a, ha, rfl⟩ := he
  obtain ⟨v', hv', a', ha', he⟩ := he'
  obtain ⟨-, rfl⟩ := Prod.mk.inj he
  obtain ⟨κ, hκ, hL⟩ := Excl.clause_lits S hc (conjOk_lift hc (P.conjRules r₀ hr₀)) hv
  obtain ⟨κ', hκ', hL'⟩ := Excl.clause_lits S hc' (conjOk_lift hc' (P.conjRules r₁ hr₁)) hv'
  simp only [Efc.Check.excluded, List.all_eq_true, List.any_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at h
  obtain ⟨A, hA', B, hB, ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h κ hκ κ' hκ'
  obtain ⟨p, hp', h6⟩ := hL A hA'
  obtain ⟨p', hp'', h7⟩ := hL' B hB
  have : p = p' := by rw [h1, hp''] at hp'; exact (Option.some.inj hp').symm
  subst this
  have hargs : A.2.1.mapM (Excl.cval S v) = B.2.1.mapM (Excl.cval S v') := Excl.mapM_congr h3 fun x hx =>
    Excl.sameIf_cval S (by rw [← Excl.evalList_cval S hts]; exact ha) (by rw [← Excl.evalList_cval S hts']; exact ha') (h4 x hx)
  -- the relation `p` is the same for both
  obtain ⟨m, m'⟩ := hm _ (settled_back S hp hev h5 last)
  simp only [Efc.Check.settled, Bool.and_eq_true, List.contains_iff_mem] at h5
  have hcl := pclosed_back (ws := ws) (tpv := tpv) S table hok hA hp hk h5.1.1.1
  have hin : p ∈ up (Efc.Check.readsBoth l A.1).1 ∧ p ∈ up (Efc.Check.readsBoth l A.1).2 := by
    simp only [up, Set.mem_setOf_eq, (u32_some hp').1]; exact ⟨h5.1.1.2, h5.1.2⟩
  have e1 := interp_mono T τ _ hcl _ _ m p
  have e2 := interp_mono T τ _ hcl _ _ m' p
  have hR : Draft.Interp (readback S l prog kinds ws tpv).prog (Keep.ws T τ D x) p =
      Draft.Interp (readback S l prog kinds ws tpv).prog (Keep.ws T τ D x') p := by
    unfold Keep.ws; rw [Ord.interp_fold, Ord.interp_fold]
    exact Set.Subset.antisymm ((e1.2 hin.2).trans (e2.1 hin.1)) ((e2.2 hin.2).trans (e1.1 hin.1))
  rw [hargs, hR, h7] at h6
  exact h2 (Bool.eq_iff_iff.2 h6).symm

include hok hA hp hk in
theorem noConflict_back (hr : RulePasses l) : Keep.NoConflict (readback S l prog kinds ws tpv) := by
  intro it hit it' hit' hs hs'
  have wr : ∀ {α} (it : Draft.Item S.voc.toNames), Keep.sign it = α → (∃ ℓ β p ts d n c f, it = .rule ℓ β p ts d n c f) ∨ Keep.writes it = none := by
    intro α it _; cases it <;> first | exact .inr rfl | exact .inl ⟨_, _, _, _, _, _, _, _, rfl⟩
  have none_apart : ∀ {it it' : Draft.Item S.voc.toNames}, Keep.writes it = none ∨ Keep.writes it' = none →
      Keep.Apart (readback S l prog kinds ws tpv) it it' := by
    intro it it' h
    refine .inl fun e he he' => ?_
    rcases h with h | h
    · cases it <;> first | exact he | cases h
    · cases it' <;> first | exact he' | cases h
  by_cases h0 : Keep.writes it = none
  · exact none_apart (.inl h0)
  by_cases h1 : Keep.writes it' = none
  · exact none_apart (.inr h1)
  obtain ⟨r₀, hr₀, r, hl, i, rfl⟩ := writes_back S hp hit h0
  obtain ⟨r₁, hr₁, r', hl', i', rfl⟩ := writes_back S hp hit' h1
  refine apart_back S table hok hA hp hk hr₀ hr₁ hl hl' ?_
  have h := hr.noConflict r₀ hr₀ r₁ hr₁
  simp only [liftRule, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hl hl'
  obtain ⟨_, _, _, _, _, _, _, _, rfl⟩ := hl
  obtain ⟨_, _, _, _, _, _, _, _, rfl⟩ := hl'
  simp only [ruleBack, Keep.sign] at hs hs'
  cases c0 : r₀.cause <;> cases c1 : r₁.cause <;> simp_all [signOf]


include hp in
/-- The rules read back defer by `next N` only with `N ≥ 1`. -/
theorem nextPos_back (hr : RulePasses l) {it : Draft.Item S.voc.toNames}
    (hit : it ∈ (readback S l prog kinds ws tpv).prog.items) :
    ∀ ℓ α p ts dl N c f, it = .rule ℓ α p ts dl (some N) c f → 1 ≤ N := by
  intro ℓ α p ts dl N c f he
  obtain ⟨r₀, hr₀, r', hl, i, he'⟩ := writes_back S hp hit (by rw [he]; simp [Keep.writes])
  rw [he'] at he
  simp only [liftRule, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at hl
  obtain ⟨_, _, _, _, w, hw, _, _, rfl⟩ := hl
  simp only [ruleBack, Draft.Item.rule.injEq] at he
  obtain ⟨_, _, _, _, _, hN, _⟩ := he
  cases hw0 : r₀.when with
  | now => rw [hw0] at hw; simp [liftWhen] at hw; subst hw; simp [whenBack] at hN
  | delay n e =>
    rw [hw0] at hw
    simp only [liftWhen, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hw
    obtain ⟨_, _, _, _, rfl⟩ := hw; simp [whenBack] at hN
  | next n e =>
    rw [hw0] at hw
    simp only [liftWhen, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hw
    obtain ⟨n', hn', _, _, rfl⟩ := hw
    simp only [whenBack, Option.some.injEq] at hN
    rw [← hN, u64_some hn']
    exact hr.nextPos r₀ hr₀ n e hw0


include hok hA hp hk in
/-- **One step of the enforcer keeps the rules of the program read back**, for a program that
    passes `Efc.Check.ruleOk`: if `Saturate` succeeds, every rule that takes effect at once
    has done its effects, no suppressed event is caused, and the duties of the new state
    come from rules of the right sign. -/
theorem readback_keeps (hr : Efc.Check.ruleOk l = true) (last : Bool) (len : ℕ)
    (T : Draft.Tables S.voc) (Ω : Ext.Duties S.voc) (τ : ℕ) (D : Set (Draft.REv S.voc))
    (O : Set (Ext.Duty S.voc)) (hO : O ⊆ {o | ∃ k, (o, k) ∈ Ω})
    (hΩ : ∀ o ∈ Ω, Keep.Due (readback S l prog kinds ws tpv) o.1.sign o.1.event)
    {s' : Ext.XState S.voc} {C N : Set (Draft.REv S.voc)}
    (h : Ext.Saturate (readback S l prog kinds ws tpv) last len T Ω τ D O = some (s', C, N)) :
    (∀ r ∈ (readback S l prog kinds ws tpv).prog.items,
      (∃ sec ∈ (Draft.sections (readback S l prog kinds ws tpv).prog.items none), r ∈ sec.2) →
        Keep.Holds (readback S l prog kinds ws tpv) last T τ D (s'.Ω, C, N) r) ∧
      (∀ e ∈ N, e ∉ C) ∧ Keep.StateOk (readback S l prog kinds ws tpv) s' := by
  have R := rulePasses hr
  exact Keep.saturate_keeps_pn _ last len T Ω τ D O hO hΩ (noConflict_back S table hok hA hp hk R) (Erule S l)
    (depPN_all S table hok hA hp hk R.ordered) (order_back S (sections_corr S hp) R.ordered) h

end

end EnfflashVerified
