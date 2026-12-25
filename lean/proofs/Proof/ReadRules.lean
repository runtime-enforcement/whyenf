/-
  The EF program that the engine runs (`readback`) has the excuses and the sections of
  rules of the engine; hence the engine's program is it (`ProgramIs`).
-/
import Proof.ReadProgram

namespace EnfflashVerified
open Aeneas Aeneas.Std enfflash_core enfflash_core.eval enfflash_core.engine EnfflashCore
open Efc.Core (Loaded)

variable {R : Type} (S : Sem V) (cells : R → List V) (table : ℕ → table.Table V R) {l : Loaded}
  {prog : engine.Program V} {kinds : List (eval.Relation V R)}

theorem liftProgram_excuses {pg : Efc.Core.Program} {prog : engine.Program V} (h : liftProgram pg = some prog) :
    List.Forall₂ (fun cs cs' => liftList liftClause cs = some cs') pg.excuses prog.excuses.val := by
  simp only [liftProgram, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at h
  obtain ⟨_, _, _, _, _, _, _, h4, rfl⟩ := h
  exact liftList_some h4

/-! ### Sections -/

theorem sectionsAux_nonsec {Voc : Paper.Vocabulary} : ∀ (A rest : List (Paper.Item Voc)),
    (∀ it ∈ A, it.isRule = false ∧ ∀ k, it ≠ .sec k) →
    Paper.sectionsAux (A ++ rest) none = Paper.sectionsAux rest none
  | [], _, _ => rfl
  | it :: A, rest, h => by
    obtain ⟨hr, hs⟩ := h it (List.mem_cons_self ..)
    have ih := sectionsAux_nonsec A rest (fun it' h' => h it' (List.mem_cons_of_mem _ h'))
    cases it with
    | sec k => exact absurd rfl (hs k)
    | rule => cases hr
    | _ => simpa [Paper.sectionsAux, Paper.Item.isRule] using ih

theorem sectionsAux_rules {Voc : Paper.Vocabulary} : ∀ (Rs rest : List (Paper.Item Voc)) (k : Paper.SecKind)
    (acc : List (Paper.Item Voc)), (∀ it ∈ Rs, it.isRule = true) →
    Paper.sectionsAux (Rs ++ rest) (some (k, acc)) = Paper.sectionsAux rest (some (k, acc ++ Rs))
  | [], _, _, _, _ => by simp
  | it :: Rs, rest, k, acc, h => by
    have hr := h it (List.mem_cons_self ..)
    cases it with
    | rule ℓ α p ts d n c =>
      have := sectionsAux_rules Rs rest k (acc ++ [.rule ℓ α p ts d n c])
        (fun it' h' => h it' (List.mem_cons_of_mem _ h'))
      simp only [List.cons_append, Paper.sectionsAux, Paper.Item.isRule, if_true, Option.map_some]
      rw [this]; simp
    | _ => simp [Paper.Item.isRule] at hr

theorem sectionsAux_sec_none {Voc : Paper.Vocabulary} (k : Paper.SecKind) (r : List (Paper.Item Voc)) :
    Paper.sectionsAux (.sec k :: r) none = Paper.sectionsAux r (some (k, [])) := by
  rw [Paper.sectionsAux]

theorem sectionsAux_sec_some {Voc : Paper.Vocabulary} (k : Paper.SecKind) (r : List (Paper.Item Voc))
    (g : Paper.SecKind × List (Paper.Item Voc)) :
    Paper.sectionsAux (.sec k :: r) (some g) = g :: Paper.sectionsAux r (some (k, [])) := by
  rw [Paper.sectionsAux]

theorem sectionsAux_secItems_some (g : Paper.SecKind × List (Paper.Item S.voc)) (k : ℕ)
    (ss : List (engine.Section V)) :
    Paper.sectionsAux (secItems S k ss) (some g) = g :: Paper.sectionsAux (secItems S k ss) none := by
  cases ss with
  | nil => rfl
  | cons s ss => simp only [secItems, List.cons_append]; rw [sectionsAux_sec_some, sectionsAux_sec_none]

/-- The sections, the first of whose rules has the number `k`. -/
theorem sectionsAux_secItems (k : ℕ) (s : engine.Section V) (ss : List (engine.Section V)) :
    Paper.sectionsAux (secItems S k (s :: ss)) none =
      ((if s.fixpoint then .fixpoint else .once), (s.rules.val.zipIdx k).map fun (r, i) => ruleBack S i r) ::
        Paper.sectionsAux (secItems S (k + s.rules.val.length) ss) none := by
  simp only [secItems, List.cons_append]
  rw [sectionsAux_sec_none, sectionsAux_rules _ _ _ _ (by
    intro it hit
    obtain ⟨⟨r, i⟩, _, rfl⟩ := List.mem_map.1 hit
    rfl), sectionsAux_secItems_some, List.nil_append]

theorem forall₂_zipIdx {α β : Type} {Rel : α → β → Prop} (f : α × ℕ → β) : ∀ (l : List α) (k : ℕ),
    (∀ (j : ℕ) a, l[j]? = some a → Rel a (f (a, k + j))) → List.Forall₂ Rel l ((l.zipIdx k).map f)
  | [], _, _ => .nil
  | a :: l, k, h => by
    rw [List.zipIdx_cons, List.map_cons]
    exact .cons (by simpa using h 0 a rfl) (forall₂_zipIdx f l (k + 1) fun j b hb => by
      have := h (j + 1) b hb; rwa [show k + (j + 1) = k + 1 + j by omega] at this)

theorem label_length (k : ℕ) : (label k).id.length = k := by
  simp [label]

section
variable {ws : List (U32 × U64 × Option U64)} {tpv : ℕ → V} (hok : Efc.Check.ok l = true) (hA : AggArity S l)
  (hp : liftProgram l.prog = some prog) (hk : liftRels table l.rels = some kinds)
include hok hp hk

theorem excusesAre : ExcusesAre (setupOf S cells l prog kinds ws) (readback S l prog kinds ws tpv) := by
  have P := passes hok
  obtain ⟨hdefs, _, _⟩ := liftProgram_some hp
  have hex := liftProgram_excuses hp
  refine ⟨fun i cs hcs RI E => ?_, fun cs hcs c hc p hpc => ?_, fun p => ?_⟩
  · have hcs : prog.excuses.val[i]? = some cs := hcs
    show (∃ c ∈ ((prog.excuses.val[i]?).map (·.val)).getD [], Sat RI E c) ↔ _
    rw [hcs]; rfl
  · obtain ⟨cs₀, hcs₀, hl⟩ := forall₂_mem_right hex hcs
    obtain ⟨c₀, hc₀, hlc⟩ := forall₂_mem_right (liftList_some hl) hc
    obtain ⟨n, hn, hu⟩ := clause_reads hlc p hpc
    rcases P.excuseReads cs₀ hcs₀ c₀ hc₀ n hn with hch | ⟨d₀, hd₀, ht, hname⟩
    · right
      simp only [Efc.Check.isCheck] at hch
      rcases liftRels_get hk n with ⟨h1, _⟩ | ⟨r, k, h1, h2, h3⟩
      · rw [h1] at hch; cases hch
      · rw [h1] at hch
        cases r with
        | check f₀ =>
          simp only [liftRel, Option.map_eq_map, Option.map_eq_some_iff] at h3
          obtain ⟨f, _, rfl⟩ := h3
          refine ⟨f, ?_⟩
          show kinds[p.val]? = _
          rw [(u32_some hu).1]; exact h2
        | rows => cases hch
        | test => cases hch
    · left
      obtain ⟨d, hd, hdd⟩ := forall₂_mem_left hdefs hd₀
      cases defLift hdd with
      | table h1 h2 h3 h4 =>
        simp only [Efc.Check.defName] at hname
        subst hname
        rw [hu] at h1; cases h1
        exact ⟨_, _, _, hd⟩
      | lagged => cases ht
      | let_ => cases ht
      | agg => cases ht
  · unfold fixedRows
    simp only [readback, setupOf]
    cases h : kinds[p.val]? with
    | none => rfl
    | some r => cases r <;> rfl

theorem sectionsIs :
    List.Forall₂ (SectionIs S (readback S l prog kinds ws tpv)) prog.sections.val
      (readback S l prog kinds ws tpv).prog.sections := by
  have P := passes hok
  obtain ⟨_, hsecs, _⟩ := liftProgram_some hp
  -- the triggers of the rules have no empty conjunction
  have hconj : ∀ s ∈ prog.sections.val, ∀ r ∈ s.rules.val, ConjOk r.trigger := by
    intro s hs r hr
    obtain ⟨s₀, hs₀, hss⟩ := forall₂_mem_right hsecs hs
    simp only [liftSection, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hss
    obtain ⟨rs, hrs, rfl⟩ := hss
    obtain ⟨r₀, hr₀, hrr⟩ := forall₂_mem_right (liftList_some hrs) hr
    simp only [liftRule, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hrr
    obtain ⟨_, _, _, _, _, _, c, hc, rfl⟩ := hrr
    exact conjOk_lift hc (P.conjRules r₀ (by
      simp only [Efc.Check.rules, List.mem_flatMap]; exact ⟨s₀, hs₀, hr₀⟩))
  have hsec : (readback S l prog kinds ws tpv).prog.sections =
      Paper.sectionsAux (secItems S 0 prog.sections.val) none := by
    show Paper.sectionsAux (_ ++ _) none = _
    refine sectionsAux_nonsec _ _ fun it hit => ?_
    obtain ⟨p, _, hi⟩ := List.mem_filterMap.1 hit
    rcases itemOf_cases S hi with ⟨d, _, _, rfl⟩ | ⟨t, _, _, rfl⟩
    · cases d <;> exact ⟨rfl, fun _ h => by cases h⟩
    · exact ⟨rfl, fun _ h => by cases h⟩
  rw [hsec]
  -- by induction on the sections, with the number of their first rule
  have key : ∀ (ss : List (engine.Section V)) (k : ℕ), (∀ s ∈ ss, s ∈ prog.sections.val) →
      (∀ (j : ℕ) r, (ss.flatMap (·.rules.val))[j]? = some r → (allRules prog)[k + j]? = some r) →
      List.Forall₂ (SectionIs S (readback S l prog kinds ws tpv)) ss
        (Paper.sectionsAux (secItems S k ss) none) := by
    intro ss
    induction ss with
    | nil => intro _ _ _; exact .nil
    | cons s ss ih =>
      intro k hin hk'
      rw [sectionsAux_secItems]
      refine .cons ⟨rfl, ?_⟩ (ih _ (fun s' hs' => hin s' (List.mem_cons_of_mem _ hs')) fun j r hj => ?_)
      · refine forall₂_zipIdx _ _ _ fun j r hj => ?_
        have hall : (allRules prog)[k + j]? = some r := hk' j r (by
          rw [List.flatMap_cons, List.getElem?_append_left (List.getElem?_eq_some_iff.1 hj).1]; exact hj)
        refine ⟨rfl, rfl, rfl, ?_, clauseIs_back S (hconj s (hin s (List.mem_cons_self ..)) r
          (List.mem_of_getElem? hj))⟩
        show WhenIs r.when (whenBack r.when).1 (whenBack r.when).2
          ((((allRules prog)[(label (k + j)).id.length]?).map (whenExcuse ·.when)).getD 0)
        rw [label_length, hall]
        cases hw : r.when <;> simp [WhenIs, whenBack, whenExcuse, hw]
      · have := hk' (s.rules.val.length + j) r (by
          rw [List.flatMap_cons, List.getElem?_append_right (by omega)]; simpa using hj)
        rwa [show k + s.rules.val.length + j = k + (s.rules.val.length + j) by omega]
  exact key _ 0 (fun s hs => hs) fun j r hj => by simpa [allRules] using hj
end

theorem programIs {ws : List (U32 × U64 × Option U64)} {tpv : ℕ → V} (hok : Efc.Check.ok l = true) (hA : AggArity S l)
    (hp : liftProgram l.prog = some prog) (hk : liftRels table l.rels = some kinds) :
    ProgramIs (setupOf S cells l prog kinds ws) (readback S l prog kinds ws tpv) :=
  ⟨defsAre S cells table hok hA hp hk, excusesAre S cells table hok hp hk, sectionsIs S table hok hp hk,
    ruleOk S cells table hok hp hk ws⟩

end EnfflashVerified
