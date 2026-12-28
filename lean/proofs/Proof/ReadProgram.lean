/-
  The EF program that the engine runs (`readback`) has the definitions and filter lets of
  the engine (`DefsAre`).
-/
import Proof.ReadDefs

namespace EnfflashVerified
open Aeneas Aeneas.Std enfflash_core enfflash_core.eval enfflash_core.engine EnfflashCore
open Efc.Core (Loaded)

variable {V : Type} [Vals V]

variable {R : Type} (S : Sem V) (cells : R → List V) (table : ℕ → table.Table V R) {l : Loaded}
  {prog : engine.Program V} {kinds : List (eval.Relation V R)}

theorem secItems_defName : ∀ (k : ℕ) (ss : List (engine.Section V)), ∀ it ∈ secItems S k ss,
    it.defName? = none
  | _, [] => by simp [secItems]
  | k, s :: ss => by
    intro it hit
    simp only [secItems, List.mem_cons, List.mem_append, List.mem_map] at hit
    rcases hit with (rfl | ⟨⟨r, i⟩, _, rfl⟩) | hit
    · rfl
    · rfl
    · exact secItems_defName _ ss it hit

theorem itemOf_cases {win : U32 → Option (ℕ × Option ℕ)} {p : ℕ} {it : Draft.Item S.voc.toNames}
    (h : itemOf S prog kinds win p = some it) :
    (∃ d ∈ prog.defs.val, (defName d).val = p ∧ it = defBack S win d) ∨
    (∃ t ∈ testsOf kinds, t.1.val = p ∧ it = testBack S t) := by
  unfold itemOf at h
  split at h
  · rename_i d hd
    cases h
    exact .inl ⟨d, List.mem_of_find?_eq_some hd, by simpa using List.find?_some hd, rfl⟩
  · obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.1 h
    exact .inr ⟨t, List.mem_of_find?_eq_some ht, by simpa using List.find?_some ht, rfl⟩

section
variable {ws : List (U32 × U64 × Option U64)} {tpv : Ext.Place → V} (hok : Efc.Check.ok l = true) (hA : AggArity S l)
  (hp : liftProgram l.prog = some prog) (hk : liftRels table l.rels = some kinds)
include hok hA hp hk

theorem itemOf_def (win : U32 → Option (ℕ × Option ℕ)) {d : engine.Def V} (hd : d ∈ prog.defs.val) :
    itemOf S prog kinds win (defName d).val = some (defBack S win d) := by
  have hG := good S (fun _ : R => ([] : List V)) table hok hA hp hk []
  unfold itemOf
  split
  · rename_i d' hd'
    have hm := List.mem_of_find?_eq_some hd'
    have he : defName d' = defName d := UScalar.eq_of_val_eq (by simpa using List.find?_some hd')
    obtain ⟨i, hi⟩ := List.getElem?_of_mem hm
    obtain ⟨j, hj⟩ := List.getElem?_of_mem hd
    have := hG.nodup i j d' d hi hj he
    subst this; rw [hi] at hj; cases hj; rfl
  · rename_i hn
    exact absurd (by simp) (List.find?_eq_none.1 hn d hd)

theorem itemOf_test (win : U32 → Option (ℕ × Option ℕ)) {t : TestDef V} (ht : t ∈ testsOf kinds) :
    itemOf S prog kinds win t.1.val = some (testBack S t) := by
  have hG := good S (fun _ : R => ([] : List V)) table hok hA hp hk []
  obtain ⟨a', ha, hka⟩ := testsOf_name ht
  unfold itemOf
  split
  · rename_i d hd
    exfalso
    have he : (defName d).val = t.1.val := by simpa using List.find?_some hd
    obtain ⟨t', ht'⟩ := hG.names d (List.mem_of_find?_eq_some hd)
    have ht' : kinds[(defName d).val]? = some (.Rows t') := ht'
    rw [he, hka] at ht'; cases ht'
  · rename_i hnone
    cases ht'' : (testsOf kinds).find? (fun x => x.1.val == t.1.val) with
    | some t'' =>
      simp only [Option.map_some, Option.some.injEq]
      have hm := List.mem_of_find?_eq_some ht''
      have he : t''.1 = t.1 := UScalar.eq_of_val_eq (by simpa using List.find?_some ht'')
      obtain ⟨a'', ha'', hka''⟩ := testsOf_name hm
      rw [he, hka] at hka''
      simp only [Option.some.injEq, eval.Relation.Test.injEq] at hka''
      have : t'' = t := Prod.ext he (Prod.ext (by rw [ha'', ← hka''.1, ha]) hka''.2.symm)
      rw [this]
    | none =>
      exact absurd (by simp) (List.find?_eq_none.1 ht'' t ht)

/-- The item named `p` comes from the item of the check with that name, and reads no more. -/
theorem itemOf_entry (win : U32 → Option (ℕ × Option ℕ)) {p : ℕ} {it : Draft.Item S.voc.toNames}
    (h : itemOf S prog kinds win p = some it) :
    (∃ q : U32, q.val = p ∧ it.defName? = some q) ∧
    ∃ e ∈ Efc.Check.items l, e.1 = p ∧ ∀ q ∈ itemReads it, ∃ n ∈ e.2, u32 n = some q := by
  have P := passes hok
  obtain ⟨hdefs, _, _⟩ := liftProgram_some hp
  rcases itemOf_cases S h with ⟨d, hd, hn, rfl⟩ | ⟨t, ht, hn, rfl⟩
  · refine ⟨⟨_, hn, defName_back S win d⟩, ?_⟩
    obtain ⟨d₀, hd₀, hl⟩ := forall₂_mem_right hdefs hd
    have hl := defLift hl
    refine ⟨_, items_def hd₀, by rw [← hn, (u32_some hl.name).1], ?_⟩
    exact itemReads_back S win hl (P.conjDefs d₀ hd₀)
  · refine ⟨⟨_, hn, testName_back S t⟩, ?_⟩
    obtain ⟨args, c₀, a', h1, hc, _, _⟩ := test_core hk ht
    refine ⟨_, items_test h1, hn, fun q hq => ?_⟩
    have hq : q ∈ clauseReads (clauseBack S t.2.2) := hq
    exact clause_reads hc q (clauseReads_back S (conjOk_lift hc (P.conjTests _ _ _ h1)) hq)

/-- The positions of the definitions of the program read back are those of the order. -/
theorem readback_defs_getElem (i : ℕ) :
    (defsOf (readback S l prog kinds ws tpv).prog)[i]? = ((Efc.Check.evalOrder l)[i]?).bind fun p =>
      (itemOf S prog kinds (winOf ws) p).bind fun it => it.defName?.map (·, it) := by
  have P := passes hok
  have O := orderOk_of P.order
  obtain ⟨hdefs, _, _⟩ := liftProgram_some hp
  have hd : (defsOf (readback S l prog kinds ws tpv).prog) = ((Efc.Check.evalOrder l).filterMap
      (itemOf S prog kinds (winOf ws)) ++ secItems S 0 prog.sections.val).filterMap
        (fun d => d.defName?.map (·, d)) := rfl
  have hB : (secItems S 0 prog.sections.val).filterMap (fun d => d.defName?.map (·, d)) = [] :=
    List.filterMap_eq_nil_iff.2 (fun it hit => by rw [secItems_defName S _ _ it hit]; rfl)
  rw [hd, List.filterMap_append, hB, List.append_nil, List.filterMap_filterMap]
  refine filterMap_getElem? _ _ (fun p hpo => ?_) i
  obtain ⟨e, he, rfl⟩ := O.items p hpo
  rcases items_cases he with ⟨d₀, hd₀, rfl⟩ | ⟨q, a, c, hq, rfl⟩
  · obtain ⟨d, hd, hl⟩ := forall₂_mem_left hdefs hd₀
    have hl := defLift hl
    simp only
    rw [← (u32_some hl.name).1, itemOf_def S table hok hA hp hk _ hd]
    simp [defName_back]
  · rcases liftRels_get hk q with ⟨h1, _⟩ | ⟨r, k, h1, h2, h3⟩
    · rw [h1] at hq; cases hq
    · rw [h1] at hq; cases hq
      obtain ⟨a', c', rfl⟩ : ∃ a' c', k = .Test a' c' := by
        simp only [liftRel, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
          Option.some.injEq] at h3
        obtain ⟨a', _, c', _, rfl⟩ := h3; exact ⟨a', c', rfl⟩
      have hq32 : q < 2 ^ 32 := by
        have := (List.getElem?_eq_some_iff.1 h1).1; have := P.small; omega
      obtain ⟨q', hu⟩ : ∃ q', u32 q = some q' :=
        Option.isSome_iff_exists.1 (by unfold u32; rw [dif_pos hq32]; rfl)
      have ht : (q', a'.val, c') ∈ testsOf kinds :=
        testsOf_mem.2 ⟨a', rfl, by rw [(u32_some hu).1]; exact h2⟩
      simp only
      have := itemOf_test S table hok hA hp hk (winOf ws) ht
      simp only at this
      rw [(u32_some hu).1] at this
      rw [this]; simp [testName_back]

theorem defsAre : DefsAre (setupOf S cells l prog kinds ws) (readback S l prog kinds ws tpv).prog := by
  have P := passes hok
  have O := orderOk_of P.order
  obtain ⟨hdefs, _, _⟩ := liftProgram_some hp
  have hmem : ∀ q it, (q, it) ∈ (defsOf (readback S l prog kinds ws tpv).prog) ↔
      ∃ p ∈ Efc.Check.evalOrder l, itemOf S prog kinds (winOf ws) p = some it ∧ it.defName? = some q := by
    intro q it
    rw [mem_defs]
    have hi : (readback S l prog kinds ws tpv).prog.items = (Efc.Check.evalOrder l).filterMap
        (itemOf S prog kinds (winOf ws)) ++ secItems S 0 prog.sections.val := rfl
    rw [hi, List.mem_append, List.mem_filterMap]
    constructor
    · rintro ⟨hA | hB, hn⟩
      · obtain ⟨p, hp, hi⟩ := hA; exact ⟨p, hp, hi, hn⟩
      · rw [secItems_defName S _ _ it hB] at hn; cases hn
    · rintro ⟨p, hp, hi, hn⟩; exact ⟨.inl ⟨p, hp, hi⟩, hn⟩
  have htestIs : ∀ t ∈ testsOf kinds, TestIs S t (testBack S t) := by
    intro t ht
    obtain ⟨args, c₀, a', h1, hc, ha, hta⟩ := test_core hk ht
    refine testIs_back S (fun a haa => ?_) (conjOk_lift hc (P.conjTests _ _ _ h1))
      (bound_lift S hc (hA.2.2.binds.rels _ (List.mem_of_getElem? h1)) fun n hn x hu => by
        show eval.Arg.Var x ∈ t.2.1
        rw [hta]; exact (args_vars ha x).2 ⟨n, hn, hu⟩)
    rw [hta] at haa
    obtain ⟨a₀, ha₀, hla⟩ := forall₂_mem_right (liftList_some ha) haa
    obtain ⟨x, rfl⟩ := P.testVars _ _ _ h1 a₀ ha₀
    simp only [liftArg, Option.map_eq_map, Option.map_eq_some_iff] at hla
    obtain ⟨x', _, rfl⟩ := hla
    exact ⟨x', rfl⟩
  have hitem : ∀ d ∈ prog.defs.val, ItemIs S (winOf ws (defName d)) d (defBack S (winOf ws) d) := by
    intro d hd
    obtain ⟨d₀, hd₀, hl⟩ := forall₂_mem_right hdefs hd
    refine itemIs_back S _ (defLift hl) (P.conjDefs d₀ hd₀) (hA.2.2.binds.defs _ hd₀) ?_
    rintro p f args groups vars c rfl
    cases d₀ with
    | agg p₀ f₀ args₀ groups₀ vars₀ c₀ =>
      cases defLift hl with
      | agg _ hf _ hg _ _ =>
        have har := hA.1 _ _ _ _ _ _ hd₀ f hf
        have hdo := P.defOk _ hd₀
        simp only [Efc.Check.defOk, Bool.and_eq_true] at hdo
        have hw := hdo.1.1.1
        refine ⟨?_, hA.2.2.width f (hA.2.2.ops _ _ _ _ _ _ hd₀ f hf)⟩
        rw [har, ← (liftList_some hg).length_eq]
        split at hw
        · rename_i w hw'; rw [hw']; simp at hw ⊢; omega
        · cases hw
    | _ => cases defLift hl
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- sound
    rintro ⟨q, it⟩ hx
    obtain ⟨p, _, hi, hn⟩ := (hmem q it).1 hx
    rcases itemOf_cases S hi with ⟨d, hd, _, rfl⟩ | ⟨t, ht, _, rfl⟩
    · rw [defName_back] at hn; cases hn; exact .inl ⟨d, hd, rfl, hitem d hd⟩
    · rw [testName_back] at hn; cases hn; exact .inr ⟨t, ht, rfl, htestIs t ht⟩
  · -- defs
    intro d hd
    obtain ⟨d₀, hd₀, hl⟩ := forall₂_mem_right hdefs hd
    have hl := defLift hl
    refine ⟨defBack S (winOf ws) d, (hmem _ _).2 ⟨(defName d).val, ?_,
      itemOf_def S table hok hA hp hk _ hd, defName_back S _ d⟩, hitem d hd⟩
    have := O.all _ (items_def hd₀)
    rw [(u32_some hl.name).1]; exact this
  · -- tests
    intro t ht
    obtain ⟨args, c₀, a', h1, _, _, _⟩ := test_core hk ht
    exact ⟨testBack S t, (hmem _ _).2 ⟨t.1.val, O.all _ (items_test h1),
      itemOf_test S table hok hA hp hk _ ht, testName_back S t⟩, htestIs t ht⟩
  · -- ordered
    intro T τ
    have hget : ∀ (i : ℕ) (D : Defn S.voc), ((defsOf (readback S l prog kinds ws tpv).prog).map
        fun d => itemDefn T τ d.1 d.2)[i]? = some D → ∃ p it q, (Efc.Check.evalOrder l)[i]? = some p ∧
          itemOf S prog kinds (winOf ws) p = some it ∧ q.val = p ∧ D.name = q ∧ D.reads = itemReads it ∧
          it.defName? = some q := by
      intro i D hD
      rw [List.getElem?_map, readback_defs_getElem S table hok hA hp hk] at hD
      rcases hpo : (Efc.Check.evalOrder l)[i]? with _ | p
      · rw [hpo] at hD; cases hD
      rw [hpo] at hD; simp only [Option.bind_some] at hD
      rcases hit : itemOf S prog kinds (winOf ws) p with _ | it
      · rw [hit] at hD; cases hD
      rw [hit] at hD; simp only [Option.bind_some] at hD
      rcases hn : it.defName? with _ | q
      · rw [hn] at hD; cases hD
      rw [hn, Option.map_some] at hD
      have hD := Option.some.inj hD
      subst hD
      obtain ⟨⟨q', hq', hn'⟩, _⟩ := itemOf_entry S table hok hA hp hk _ hit
      rw [hn] at hn'; cases hn'
      exact ⟨p, it, q, rfl, hit, hq', rfl, rfl, hn⟩
    refine ordered_getElem _ (fun i j D D' hij hD hD' he => ?_) (fun i j D D' hij hD hD' hr => ?_)
    · obtain ⟨p, _, q, hpo, _, hq, hDn, _⟩ := hget i D hD
      obtain ⟨p', _, q', hpo', _, hq', hDn', _⟩ := hget j D' hD'
      rw [hDn, hDn'] at he; subst he
      have : i = j := nodup_index (f := id) (by simpa using O.nodup) hpo hpo' (by rw [← hq, ← hq'])
      omega
    · obtain ⟨p, it, q, hpo, hit, _, _, hDr, _⟩ := hget i D hD
      obtain ⟨p', _, q', hpo', _, hq', hDn', _⟩ := hget j D' hD'
      rw [hDr, hDn'] at hr
      obtain ⟨_, e, he, he1, hreads⟩ := itemOf_entry S table hok hA hp hk _ hit
      obtain ⟨n, hn, hu⟩ := hreads q' hr
      apply O.before i p hpo e he he1 n hn j hij
      rw [hpo', ← hq', (u32_some hu).1]

/-- **A definition of the loaded program is an item of the program read back.** -/
theorem def_in_readback {d₀ : Efc.Core.Def} (hd₀ : d₀ ∈ l.prog.defs) :
    ∃ d, liftDef d₀ = some d ∧ d ∈ prog.defs.val ∧
      defBack S (winOf ws) d ∈ (readback S l prog kinds ws tpv).prog.items := by
  have O := orderOk_of (passes hok).order
  obtain ⟨hdefs, _, _⟩ := liftProgram_some hp
  obtain ⟨d, hd, hl⟩ := forall₂_mem_left hdefs hd₀
  refine ⟨d, hl, hd, ?_⟩
  have hi : (readback S l prog kinds ws tpv).prog.items = (Efc.Check.evalOrder l).filterMap
      (itemOf S prog kinds (winOf ws)) ++ secItems S 0 prog.sections.val := rfl
  rw [hi]
  refine List.mem_append_left _ (List.mem_filterMap.2 ⟨(defName d).val, ?_, itemOf_def S table hok hA hp hk _ hd⟩)
  have := O.all _ (items_def hd₀)
  rw [(u32_some (defLift hl).name).1]; exact this

end

end EnfflashVerified
