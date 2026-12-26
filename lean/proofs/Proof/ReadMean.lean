/-
  The meaning of the program read back: on the output trace of any run (the structure
  `outStr` of the time-points it commits), each definition of `readback` has the rows of
  its formula (`readback_means`), when the compiler's program passes the check.
-/
import Proof.Binds
import Proof.FormMean
import Proof.ReadProgram

namespace EnfflashVerified.Mean
open Paper

/-- What the definition `it` means on `σ` at `i`, if it has the rows `rows`. -/
def DefMeans {Voc : Vocabulary} (σ : Str Voc.toSignature) (i : ℕ) (rows : Set (List Voc.𝔻)) :
    Item Voc → Prop
  | .let_ _ _ _ cols c => rows = rowsOf σ i (cols.map Col.name) (letF c (cols.map Col.name))
  | .table _ false _ cols w a r => rows = rowsOf σ i (cols.map Col.name)
      (winF (w.getD (0, ⊤)).1 (w.getD (0, ⊤)).2 fun I =>
        .since I (.neg (rmF (cols.map Col.name) r)) (letF a (cols.map Col.name)))
  | .table _ true _ cols w c _ => rows = rowsOf σ i (cols.map Col.name)
      (winF (w.getD (0, ⊤)).1 (w.getD (0, ⊤)).2 fun I => .prev I (letF c (cols.map Col.name)))
  | .agg _ _ _ g ss gs c => ∀ ys : List Voc.𝕍, ys.Nodup → (∀ y ∈ ys, y ∉ gs) →
      ys.length = (Voc.ι' g).2 → rows = rowsOf σ i (gs ++ ys) (.agg ys g ss gs (clauseF c))
  | _ => True

end EnfflashVerified.Mean

namespace EnfflashVerified
open Aeneas Aeneas.Std enfflash_core enfflash_core.eval enfflash_core.engine EnfflashCore
open Efc.Core (Loaded)

variable {V : Type} [Vals V]

structure MeaningPasses (l : Loaded) : Prop where
  defs : ∀ d ∈ l.prog.defs, Efc.Check.defBinds d = true
  rels : ∀ r ∈ l.rels, Efc.Check.relBinds r = true

theorem meaningPasses {l : Loaded} (h : Efc.Check.meaningOk l = true) : MeaningPasses l := by
  simp only [Efc.Check.meaningOk, Efc.Check.meaningConds, List.all_cons, List.all_nil, Bool.and_true,
    Bool.and_eq_true, List.all_eq_true] at h
  exact ⟨h.1, h.2⟩

variable {R : Type} (S : Sem V) (cells : R → List V) (table : ℕ → table.Table V R) {l : Loaded}
  {prog : engine.Program V} {kinds : List (eval.Relation V R)} {ws : List (U32 × U64 × Option U64)} {tpv : Ext.Place → V}
  (hok : Efc.Check.ok l = true) (hA : AggArity S l)
  (hp : liftProgram l.prog = some prog) (hk : liftRels table l.rels = some kinds)
include hok hA hp hk

/-- **Each definition of the program read back means its formula, on the output trace.** -/
theorem readback_means (stable : ℕ → Bool) (hflow : Efc.Check.flowOk l stable = true)
    (hm : Efc.Check.meaningOk l = true) (τ : ℕ → ℕ) (hτ : Monotone τ)
    (Ds Cs Ss : ℕ → Set (Paper.REv S.voc))
    (hAr : Mean.Arity (readback S l prog kinds ws tpv) τ Ds Cs Ss) :
    ∀ x ∈ (readback S l prog kinds ws tpv).prog.defs, ∀ i,
      Mean.DefMeans (Mean.outStr (readback S l prog kinds ws tpv) τ Ds Cs Ss) i
        (Mean.RI (readback S l prog kinds ws tpv) τ Ds Cs Ss i x.1) x.2 := by
  have P := passes hok
  have M := meaningPasses hm
  have F := flowPasses hflow
  have hO : Ord.Ordered (readback S l prog kinds ws tpv).prog.defs :=
    Ord.ordered_of_defns (fun _ => ∅) 0 _
      ((defsAre S (fun _ : R => ([] : List V)) table (ws := ws) hok hA hp hk).ordered _ _)
  obtain ⟨hdefs, _, _⟩ := liftProgram_some hp
  rintro ⟨q, it⟩ hx i
  obtain ⟨hit, hq⟩ := mem_defs.1 hx
  have hit' := hit
  have hi : (readback S l prog kinds ws tpv).prog.items = (Efc.Check.evalOrder l).filterMap
      (itemOf S prog kinds (winOf ws)) ++ secItems S 0 prog.sections.val := rfl
  rw [hi, List.mem_append] at hit'
  rcases hit' with hit' | hB
  swap
  · rw [secItems_defName S _ _ it hB] at hq; cases hq
  obtain ⟨p, _, hip⟩ := List.mem_filterMap.1 hit'
  rcases itemOf_cases S hip with ⟨d, hd, _, rfl⟩ | ⟨t, ht, _, rfl⟩
  · obtain ⟨d₀, hd₀, hl⟩ := forall₂_mem_right hdefs hd
    have hl := defLift hl
    have hdb := M.defs d₀ hd₀
    have hcj := P.conjDefs d₀ hd₀
    cases hl with
    | @table p₀ cols a r p' cols' a' r' h1 h2 h3 h4 =>
      simp only [defBack, Paper.Item.defName?, Option.some.injEq] at hq
      subst hq
      have ha := binds_back S h3 (conjOk_lift h3 (hcj a (by cases r <;> simp [Efc.Check.defClauses])))
        h2 (by cases r <;> simp_all [Efc.Check.defBinds])
      rw [← names_colsBack S cols'.val] at ha
      refine Mean.table_meaning hO hAr hτ hit ha (fun c hc => ?_) i
      cases r with
      | none => simp [liftOpt] at h4; subst h4; cases hc
      | some r₀ =>
        simp only [liftOpt, Option.map_eq_map, Option.map_eq_some_iff] at h4
        obtain ⟨r'', hr'', rfl⟩ := h4
        simp only [Option.map_some, Option.mem_def, Option.some.injEq] at hc
        subst hc
        have := binds_back S hr'' (conjOk_lift hr'' (hcj r₀ (by simp [Efc.Check.defClauses])))
          h2 (by simp_all [Efc.Check.defBinds])
        rwa [← names_colsBack S cols'.val] at this
    | @lagged p₀ cols a b c p' cols' a' b' c' h1 h2 h3 h4 h5 =>
      simp only [defBack, Paper.Item.defName?, Option.some.injEq] at hq
      subst hq
      have hc := binds_back S h5 (conjOk_lift h5 (hcj c (by simp [Efc.Check.defClauses]))) h2
        (by simpa [Efc.Check.defBinds] using hdb)
      rw [← names_colsBack S cols'.val] at hc
      exact Mean.lagged_meaning hO hAr hτ hit hc i
    | @let_ p₀ cols c p' cols' c' h1 h2 h3 =>
      simp only [defBack, Paper.Item.defName?, Option.some.injEq] at hq
      subst hq
      have hc := binds_back S h3 (conjOk_lift h3 (hcj c (by simp [Efc.Check.defClauses]))) h2
        (by simpa [Efc.Check.defBinds] using hdb)
      rw [← names_colsBack S cols'.val] at hc
      exact Mean.let_meaning hO hAr hit hc i
    | @agg p₀ f args groups vars c p' f' args' groups' vars' c' h1 h2 h3 h4 h5 h6 =>
      simp only [defBack, Paper.Item.defName?, Option.some.injEq] at hq
      subst hq
      have hdo := P.defOk _ hd₀
      simp only [Efc.Check.defOk, Bool.and_eq_true] at hdo
      have hb := abinds_back S h6 (conjOk_lift h6 (hcj c (by simp [Efc.Check.defClauses])))
        (F.aggGuards _ _ _ _ _ _ hd₀) hdo.1.2 (by simpa [Efc.Check.defBinds] using hdb)
      intro ys hyn hdis hlen
      exact Mean.agg_meaning hO hAr hit _ hb ys hyn hdis hlen i
  · obtain ⟨args, c₀, a', h1, hc, ha, hta⟩ := test_core hk ht
    simp only [testBack, Paper.Item.defName?, Option.some.injEq] at hq
    subst hq
    have hrb := M.rels _ (List.mem_of_getElem? h1)
    simp only [Efc.Check.relBinds] at hrb
    have hb := fbinds_back S ha hc (conjOk_lift hc (P.conjTests _ _ _ h1)) hrb
    rw [← hta] at hb
    exact Mean.filter_meaning hO hAr hit hb i

end EnfflashVerified
