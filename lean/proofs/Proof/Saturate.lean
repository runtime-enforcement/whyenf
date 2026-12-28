/-
  Finitely many values across time-points, part 2: for a compiled program that passes the
  check, `Saturate` succeeds from finitely many values and leaves finitely many.
-/
import Proof.Flows
import Proof.Commit

namespace EnfflashVerified
open Aeneas Aeneas.Std enfflash_core enfflash_core.eval enfflash_core.engine EnfflashCore

variable {V : Type} [Vals V]

variable (S : Sem V)

section
variable {R : Type} (table : ℕ → table.Table V R) {l : Efc.Core.Loaded} {prog : engine.Program V}
  {kinds : List (eval.Relation V R)} {ws : List (U32 × U64 × Option U64)} {tpv : Ext.Place → V}
  (hok : Efc.Check.ok l = true) (hA : AggArity S l) (hp : liftProgram l.prog = some prog)
  (hk : liftRels table l.rels = some kinds)

include hp in
/-- The items of the program read back: definitions read back, filter lets, sections, rules. -/
theorem items_back {it : Draft.Item S.voc.toNames} (hit : it ∈ (readback S l prog kinds ws tpv).prog.items) :
    (∃ d₀ ∈ l.prog.defs, ∃ d', liftDef d₀ = some d' ∧ it = defBack S (winOf ws) d') ∨
      (∃ t ∈ testsOf kinds, it = testBack S t) ∨ it ∈ secItems S 0 prog.sections.val := by
  obtain ⟨hdefs, _, _⟩ := liftProgram_some hp
  rcases List.mem_append.1 hit with hit | hit
  · obtain ⟨p, _, hi⟩ := List.mem_filterMap.1 hit
    rcases itemOf_cases S hi with ⟨d', hd', _, rfl⟩ | ⟨t, ht, _, rfl⟩
    · obtain ⟨d₀, hd₀, hl⟩ := forall₂_mem_right hdefs hd'
      exact .inl ⟨d₀, hd₀, d', hl, rfl⟩
    · exact .inr (.inl ⟨t, ht, rfl⟩)
  · exact .inr (.inr hit)

theorem secItems_rule : ∀ (k : ℕ) (ss : List (engine.Section V)), ∀ it ∈ secItems S k ss,
    (∃ sk, it = .sec sk) ∨ ∃ i r, it = ruleBack S i r
  | _, [] => by simp [secItems]
  | k, s :: ss => by
    intro it hit
    simp only [secItems, List.mem_cons, List.mem_append, List.mem_map] at hit
    rcases hit with (rfl | ⟨⟨r, i⟩, _, rfl⟩) | hit
    · exact .inl ⟨_, rfl⟩
    · exact .inr ⟨i, r, rfl⟩
    · exact secItems_rule _ ss it hit

include hok hA hp hk in
/-- **The lagged tables read back read relations of rows.** -/
theorem lag_back (stable : ℕ → Bool) (hflow : Efc.Check.flowOk l stable = true) (B : Set V)
    (hc : constsOf S (readback S l prog kinds ws tpv) ⊆ B) :
    ∀ ℓ p cols w c r, Draft.Item.table ℓ true p cols w c r ∈ (readback S l prog kinds ws tpv).prog.items →
      Fin.LagOk (rowNames l) B c cols := by
  intro ℓ p cols w c r hit
  have hF := flowPasses hflow
  have hPs := EnfflashVerified.passes hok
  have hcc := constsIn_of S hc hit (c := c) (by simp [itemClauses])
  rcases items_back S hp hit with ⟨d₀, hd₀, d', hl, he⟩ | ⟨t, _, he⟩ | hs
  · cases defLift hl with
    | @lagged p₀ cols₀ a₀ b₀ c₀ p' cols' a' b' c' _ hcols _ _ hc' =>
      simp only [defBack, Draft.Item.table.injEq] at he
      obtain ⟨-, -, -, rfl, -, rfl, -⟩ := he
      have hconj := conjOk_lift hc' (hPs.conjDefs _ hd₀ c₀ (by simp [Efc.Check.defClauses]))
      unfold Fin.LagOk
      split
      · rename_i π φ hπ
        intro κ hκ
        obtain ⟨k₀, hk₀, k', hk', hκe⟩ := guard_src S hc' hconj hπ hκ
        rw [hπ] at hcc
        exact ⟨guardIn_back S (hF.laggedRows _ _ _ _ _ hd₀) hk₀ hk' hκe, hcc κ hκ,
          filter_bound S hconj (bound_filter S hc' (hA.2.2.binds.defs _ hd₀ c₀ (by simp [Efc.Check.defClauses]))) hπ hκ⟩
      · rename_i φ hφ
        rcases clauseBack_eq S hconj with ⟨hn, _⟩ | ⟨π, he', _⟩
        · have := hF.laggedBare _ _ _ _ _ hd₀ (guards_nil hc' hn)
          subst this
          have : cols'.val = [] := List.forall₂_nil_left_iff.1 (liftList_some hcols)
          simp [colsBack, this]
        · rw [he'] at hφ; cases hφ
    | table => simp [defBack] at he
    | let_ => simp [defBack] at he
    | agg => simp [defBack] at he
  · simp [testBack] at he
  · rcases secItems_rule S 0 _ _ hs with ⟨_, he⟩ | ⟨_, _, he⟩
    · cases he
    · simp [ruleBack] at he

include hok hA hp hk in
/-- **`Saturate` succeeds from finitely many values, and leaves finitely many**: in the
    tables, in what is caused or suppressed, and (if there were finitely many) in the duties. -/
theorem saturate_step (stable : ℕ → Bool) (hflow : Efc.Check.flowOk l stable = true)
    (O : Paper.StabOrder S.voc) (hstab : ∀ f ∈ stabOf stable, Paper.Stable O f)
    (last : Bool) (len : ℕ) (T : Draft.Tables S.voc) (Ω : Ext.Duties S.voc) (τ : ℕ)
    (D : Set (Draft.REv S.voc)) (O' : Set (Ext.Duty S.voc))
    (B₀ : Set V) (hB : B₀.Finite) (hc : constsOf S (readback S l prog kinds ws tpv) ⊆ B₀)
    (hD : ∀ e ∈ D, e.1 ∈ rowNames l → ∀ d ∈ e.2, d ∈ B₀) (hT : Fin.tvals T ⊆ B₀)
    (hO : ∀ o ∈ O', ∀ d ∈ o.event.2, d ∈ B₀) (hΩ : Ω.Finite) :
    ∃ r, Ext.Saturate (readback S l prog kinds ws tpv) last len T Ω τ D O' = some r ∧
      ∃ B', B₀ ⊆ B' ∧ B'.Finite ∧ Fin.tvals r.1.T ⊆ B' ∧ (∀ e ∈ r.2.1 ∪ r.2.2, ∀ d ∈ e.2, d ∈ B') ∧
        r.1.Ω.Finite := by
  set P := readback S l prog kinds ws tpv
  have hF := flowPasses hflow
  obtain ⟨y, hy, B₁, h01, hB₁, hv₁, U, hU, hdU⟩ := sections_step S table hok hA hp hk stable hflow O hstab
    last len T τ D (Draft.sections P.prog.items none) (fun _ h => h) B₀ hB hc hD (fun q t row h d hd => hT ⟨q, t, row, h, hd⟩)
    (Ω, {e | ∃ o ∈ O', o.sign = .plus ∧ o.event = e}, {e | ∃ o ∈ O', o.sign = .minus ∧ o.event = e})
    (by rintro e (⟨o, ho, _, rfl⟩ | ⟨o, ho, _, rfl⟩) d hd <;> exact hO o ho d hd)
  set lv := secLevels stable l ⟨false, []⟩
  have hdefs : ∀ B, B₀ ⊆ B → ∀ d ∈ (defsOf P.prog), Fin.DefFlows (rowNames l) (stabOf stable) (lvlOf lv) B
      (tmsOf S P) (agsOf S P) (domsOf S P) d.2 := by
    intro B hB0 d hd
    rcases defs_back S table hok hA hp hk d hd with ⟨d₀, hd₀, d', hl, he⟩ | ⟨t, ht, he⟩
    · rw [he]
      have := defExtras_of S (hc.trans hB0) d hd
      rw [he] at this
      exact defFlows_back S stable hF hok hA hF.defLevels hd₀ hl _ B _ _ _ this
    · rw [he]
      exact test_notRow table hk ht
  have hM : ∀ q, lvlOf lv q ≤ (lv.map (fun x => x.2)).sum := fun q => levelOf_le lv _
  obtain ⟨B₂, h12, hB₂, hT₂⟩ := Fin.commit_vals P O (stabOf stable) hstab (tmsOf S P) (agsOf S P) (domsOf S P)
    (domsOf_finite S P) (rowNames l) (lvlOf lv) _ hM B₀ hdefs
    (fun B hB0 => lag_back S table hok hA hp hk stable hflow B (hc.trans hB0)) τ D y.2.1 y.2.2 B₁ hB₁ h01 T
    (hT.trans h01) (fun e he hn d hd => h01 (hD e he hn d hd)) (fun e he d hd => hv₁ e (Or.inl he) d hd)
  refine ⟨(⟨Ext.commit P T τ D y.2.1 y.2.2, y.1⟩, y.2), by unfold Ext.Saturate; rw [hy]; rfl,
    B₂, h01.trans h12, hB₂, hT₂,
    fun e he d hd => h12 (hv₁ e he d hd), (hΩ.union hU).subset hdU⟩

end

/-! ### The run never fails -/

/-- Finitely many values in the tables, and finitely many duties. -/
def FinSt (s : Ext.XState S.voc) : Prop := (Fin.tvals s.T).Finite ∧ s.Ω.Finite

def dutyVals (Ω : Ext.Duties S.voc) : Set V := {d | ∃ o ∈ Ω, d ∈ o.1.event.2}

theorem dutyVals_finite {Ω : Ext.Duties S.voc} (h : Ω.Finite) : (dutyVals S Ω).Finite :=
  (h.biUnion fun o _ => List.finite_toSet o.1.event.2).subset fun d ⟨o, ho, hd⟩ => Set.mem_biUnion ho hd

section
variable {R : Type} (table : ℕ → table.Table V R) {l : Efc.Core.Loaded} {prog : engine.Program V}
  {kinds : List (eval.Relation V R)} {ws : List (U32 × U64 × Option U64)} {tpv : Ext.Place → V}
  (hok : Efc.Check.ok l = true) (hA : AggArity S l) (hp : liftProgram l.prog = some prog)
  (hk : liftRels table l.rels = some kinds)

include hok hA hp hk in
/-- **`μ` succeeds from a state with finitely many values, and leaves one.** -/
theorem mu_step (stable : ℕ → Bool) (hflow : Efc.Check.flowOk l stable = true)
    (O : Paper.StabOrder S.voc) (hstab : ∀ f ∈ stabOf stable, Paper.Stable O f)
    (s : Ext.XState S.voc) (hs : FinSt S s) (len τ : ℕ) (D : Set (Draft.REv S.voc))
    (hD : ∃ B : Set V, B.Finite ∧ ∀ e ∈ D, e.1 ∈ rowNames l → ∀ d ∈ e.2, d ∈ B) :
    ∃ r, Ext.mu (readback S l prog kinds ws tpv) s len τ D = some r ∧ FinSt S r.1 := by
  obtain ⟨BD, hBD, hD⟩ := hD
  set B₀ := constsOf S (readback S l prog kinds ws tpv) ∪ BD ∪ Fin.tvals s.T ∪ dutyVals S s.Ω
  obtain ⟨r, hr, B', _, hB', hT', _, hΩ'⟩ := saturate_step S table hok hA hp hk stable hflow O hstab false len
    s.T s.Ω τ D (Ext.required (readback S l prog kinds ws tpv) s τ (.tp, len)) B₀ ((((constsOf_finite S _).union hBD).union hs.1).union (dutyVals_finite S hs.2))
    (fun d h => Or.inl (Or.inl (Or.inl h))) (fun e he hn d hd => Or.inl (Or.inl (Or.inr (hD e he hn d hd))))
    (fun d h => Or.inl (Or.inr h)) (fun o ho d hd => Or.inr ⟨(o, _), ho.1, hd⟩) hs.2
  exact ⟨r, by unfold Ext.mu; exact hr, hB'.subset hT', hΩ'⟩

include hok hA hp hk in
/-- **`ν` succeeds from a state with finitely many values, and leaves one.** -/
theorem nu_step (stable : ℕ → Bool) (hflow : Efc.Check.flowOk l stable = true)
    (O : Paper.StabOrder S.voc) (hstab : ∀ f ∈ stabOf stable, Paper.Stable O f)
    (s : Ext.XState S.voc) (hs : FinSt S s) (len τ : ℕ) (D : Set (Draft.REv S.voc))
    (hD : ∃ B : Set V, B.Finite ∧ ∀ e ∈ D, e.1 ∈ rowNames l → ∀ d ∈ e.2, d ∈ B) :
    ∃ r, Ext.nu (readback S l prog kinds ws tpv) s len τ D = some r ∧ FinSt S r.1 := by
  obtain ⟨BD, hBD, hD⟩ := hD
  unfold Ext.nu
  split
  · exact ⟨_, rfl, hs⟩
  · set B₀ := constsOf S (readback S l prog kinds ws tpv) ∪ BD ∪ Fin.tvals s.T ∪ dutyVals S s.Ω
    obtain ⟨r, hr, B', _, hB', hT', _, hΩ'⟩ := saturate_step S table hok hA hp hk stable hflow O hstab true len
      s.T s.Ω τ D (Ext.required (readback S l prog kinds ws tpv) s τ (.ts, τ) ∪
        Ext.required (readback S l prog kinds ws tpv) s τ (.tp, len)) B₀ ((((constsOf_finite S _).union hBD).union hs.1).union (dutyVals_finite S hs.2))
      (fun d h => Or.inl (Or.inl (Or.inl h))) (fun e he hn d hd => Or.inl (Or.inl (Or.inr (hD e he hn d hd))))
      (fun d h => Or.inl (Or.inr h))
      (by rintro o (ho | ho) d hd <;> exact Or.inr ⟨(o, _), ho.1, hd⟩) hs.2
    exact ⟨(r.1, some r.2), by rw [hr]; rfl, hB'.subset hT', hΩ'⟩

include hk in
/-- The events given have finitely many values at relations of rows (the others are
    comparisons, which are not stored). -/
theorem input_fin (cells : R → List V) (events : alloc.vec.Vec (U32 × R)) :
    ∃ B : Set V, B.Finite ∧ ∀ e ∈ inputOf (setupOf S cells l prog kinds ws) events,
      e.1 ∈ rowNames l → ∀ d ∈ e.2, d ∈ B := by
  refine ⟨{d | ∃ y ∈ events.val, d ∈ cells y.2},
    ((List.finite_toSet events.val).biUnion fun y _ => List.finite_toSet (cells y.2)).subset
      fun d ⟨y, hy, hd⟩ => Set.mem_biUnion hy hd, ?_⟩
  rintro e (⟨y, hy, rfl⟩ | ⟨f, hf, _⟩) hn d hd
  · exact ⟨y, hy, hd⟩
  · exfalso
    simp only [setupOf] at hf
    rcases liftRels_get hk e.1.val with ⟨_, h2⟩ | ⟨r, k, h1, h2, h3⟩
    · rw [h2] at hf; cases hf
    rw [h2] at hf; cases hf
    cases r with
    | rows => simp [liftRel] at h3
    | test a c =>
      simp only [liftRel, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at h3
      obtain ⟨_, _, _, _, h⟩ := h3; cases h
    | check g => simp [rowNames, Efc.Check.width, h1] at hn

include hok hA hp hk in
/-- **The semantics never fails on a compiled program that passes the check**, if the
    functions declared strict are stable: every `fixpoint` section reaches its fixpoint, at
    every time-point, whatever the events given. -/
theorem runSpec_some (cells : R → List V) (stable : ℕ → Bool) (hflow : Efc.Check.flowOk l stable = true)
    (O : Paper.StabOrder S.voc) (hstab : ∀ f ∈ stabOf stable, Paper.Stable O f) :
    ∀ (steps : List (Step R)) (s : Ext.XState S.voc) (len : ℕ), FinSt S s →
      (runSpec (setupOf S cells l prog kinds ws) (readback S l prog kinds ws tpv) s len steps).isSome
  | [], _, _, _ => rfl
  | .react now events :: steps, s, len, hs => by
    obtain ⟨r, hr, hr'⟩ := mu_step S table (ws := ws) (tpv := tpv) hok hA hp hk stable hflow O hstab s hs len now.val _
      (input_fin S table (prog := prog) (ws := ws) hk cells events)
    obtain ⟨out, hout⟩ := Option.isSome_iff_exists.1 (runSpec_some cells stable hflow O hstab steps r.1 (len + 1) hr')
    simp only [runSpec]
    erw [hr]
    show (Option.map _ (runSpec (setupOf S cells l prog kinds ws) (readback S l prog kinds ws tpv) r.1 (len + 1) steps)).isSome = true
    erw [hout]; rfl
  | .act now events :: steps, s, len, hs => by
    obtain ⟨r, hr, hr'⟩ := nu_step S table (ws := ws) (tpv := tpv) hok hA hp hk stable hflow O hstab s hs len now.val _
      (input_fin S table (prog := prog) (ws := ws) hk cells events)
    obtain ⟨out, hout⟩ := Option.isSome_iff_exists.1
      (runSpec_some cells stable hflow O hstab steps r.1 (if r.2.isSome then len + 1 else len) hr')
    simp only [runSpec]
    erw [hr]
    show (Option.map _ (runSpec (setupOf S cells l prog kinds ws) (readback S l prog kinds ws tpv) r.1 (if r.2.isSome then len + 1 else len) steps)).isSome = true
    erw [hout]; rfl

theorem finSt_init : FinSt S (⟨fun _ => ∅, ∅⟩ : Ext.XState S.voc) :=
  ⟨Set.finite_empty.subset (by rintro d ⟨q, t, row, h, _⟩; cases h), Set.finite_empty⟩

end

end EnfflashVerified
