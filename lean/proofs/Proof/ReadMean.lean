/-
  The meaning of the program read back: on the output trace of any run (the structure
  `outStr` of the time-points it commits), each definition of `readback` has the rows of
  its formula (`readback_means`), when the compiler's program passes the check.
-/
import Proof.Binds
import Proof.FormMean
import Proof.ReadProgram

namespace EnfflashVerified.Mean
open Draft (Vocabulary Program Item Clause Interpretation Tables REv Eval Interp rows window Col Sign SecKind DKind Term Atom Filter Val EGuard EGuards GArg Label Formula Str
  WorkingSet evalList? Enforcer DB DBOf InDB shown Event repeatUntilUnchanged)
open EnfflashVerified.EfNew (Trace Seq runA proLoop proRange iter)
open EnfflashCore EnfflashCore.Ext


/-- What the definition `it` means on `σ` at `i`, if it has the rows `rows`. -/
def DefMeans {Voc : Vocabulary} (σ : Str Voc) (i : ℕ) (rows : Set (List Voc.𝔻)) :
    Item Voc.toNames → Prop
  | .let_ _ _ _ cols c => rows = rowsOf σ i (cols.map Col.var) (letF c (cols.map Col.var))
  | .table _ false _ cols w a r => rows = rowsOf σ i (cols.map Col.var)
      (.since (winI w) (.neg (rmF (cols.map Col.var) r)) (letF a (cols.map Col.var)))
  | .table _ true _ cols w c _ => rows = rowsOf σ i (cols.map Col.var)
      (.prev (winI w) (letF c (cols.map Col.var)))
  | .agg _ _ _ g ss gs _ c => ∀ ys : List Voc.𝕍, ys.Nodup → (∀ y ∈ ys, y ∉ gs) →
      ys.length = (Voc.ι' g).2 → rows = rowsOf σ i (gs ++ ys) (.agg ys g ss gs (clauseF c))
  | _ => True

/-- The rows of an aggregation, without the names of its results. -/
theorem eval_agg_iff {Voc : Vocabulary} (R : Interpretation Voc) (T : Tables Voc) (τ : ℕ) {ℓ : Option Label} {p : Voc.ℰ}
    {cols : List (Col Voc.toNames)} {g : Voc.Ω} {ss : List (Term Voc.toNames)} {gs ys : List Voc.𝕍}
    {c : Clause Voc.toNames} (hcols : cols.map Col.var = gs ++ ys) (hyn : ys.Nodup) (hdis : ∀ y ∈ ys, y ∉ gs)
    (hlen : ∀ M, ∀ w ∈ Voc.ωhat g ys.length M, w.length = ys.length) (row : List Voc.𝔻) :
    row ∈ Eval (.agg ℓ p cols g ss gs ys c) R T τ ↔
      ∃ u ∈ c.sem R ∅, ∃ fin : {v ∈ c.sem R ∅ | gs.map v = gs.map u}.Finite, ∃ M : Multiset (List Voc.𝔻),
        M.map some = fin.toFinset.val.map (evalList? · ss) ∧ ∃ w ∈ Voc.ωhat g ys.length M,
          gs.map u ++ w.map some = row.map some := by
  simp only [Eval, hcols, Set.mem_setOf_eq]
  refine exists_congr fun u => and_congr_right fun _ => exists_congr fun _ => exists_congr fun M =>
    and_congr_right fun _ => exists_congr fun w => and_congr_right fun hw => ?_
  rw [Paper.mapM_eq_some, List.map_append]
  have h1 : gs.map (fun x => if x ∈ gs then u x else (ys.zip w).lookup x) = gs.map u :=
    List.map_congr_left fun x hx => if_pos hx
  have h2 : ys.map (fun x => if x ∈ gs then u x else (ys.zip w).lookup x) = w.map some := by
    rw [← Paper.lookup_zip hyn (hlen M w hw)]
    exact List.map_congr_left fun y hy => if_neg (hdis y hy)
  rw [h1, h2]

/-- **An aggregation means its formula**, whatever names its results get in the formula. -/
theorem agg_meaning_vars {Voc : Vocabulary} {P : XProgram Voc} {τ : ℕ → ℕ} {D C S : ℕ → Set (REv Voc)}
    (hO : Ord.Ordered (defsOf P.prog)) {ℓ : Option Label} {p : Voc.ℰ}
    {cols : List (Col Voc.toNames)} {g : Voc.Ω} {ss : List (Term Voc.toNames)} {gs ys : List Voc.𝕍} {c : Clause Voc.toNames}
    (hit : Item.agg ℓ p cols g ss gs ys c ∈ P.prog.items) (V : Set Voc.𝕍) (hb : ABinds c V)
    (hcols : cols.map Col.var = gs ++ ys) (hyn : ys.Nodup) (hdis : ∀ y ∈ ys, y ∉ gs)
    (hlen : ∀ M, ∀ w ∈ Voc.ωhat g ys.length M, w.length = ys.length)
    {ys' : List Voc.𝕍} (hyn' : ys'.Nodup) (hdis' : ∀ y ∈ ys', y ∉ gs) (hl : ys'.length = ys.length) (i : ℕ) :
    RI P τ D C S i p = rowsOf (outStr P τ D C S) i (gs ++ ys') (.agg ys' g ss gs (clauseF c)) := by
  have hcols' : ((gs ++ ys').map fun x => (⟨x, .int⟩ : Col Voc.toNames)).map Col.var = gs ++ ys' := by
    rw [List.map_map]; exact List.map_id _
  have hlen' : ∀ M, ∀ w ∈ Voc.ωhat g ys'.length M, w.length = ys'.length := by rw [hl]; exact hlen
  rw [Mean.interp_def τ D C S hO (Fin.defs_mem hit rfl) i]
  ext r
  rw [eval_agg_iff _ _ _ hcols hyn hdis hlen, ← hl, ← eval_agg_iff (ℓ := ℓ) (p := p) _ (fun _ => ∅) 0 hcols' hyn' hdis' hlen']
  exact agg_rows (rowsAt_out i) V hb hcols' hyn' hdis' hlen' _ _ r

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
    (Ds Cs Ss : ℕ → Set (Draft.REv S.voc)) :
    ∀ x ∈ (defsOf (readback S l prog kinds ws tpv).prog), ∀ i,
      Mean.DefMeans (Mean.outStr (readback S l prog kinds ws tpv) τ Ds Cs Ss) i
        (Mean.RI (readback S l prog kinds ws tpv) τ Ds Cs Ss i x.1) x.2 := by
  have P := passes hok
  have M := meaningPasses hm
  have F := flowPasses hflow
  have hO : Ord.Ordered (defsOf (readback S l prog kinds ws tpv).prog) :=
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
      simp only [defBack, Draft.Item.defName?, Option.some.injEq] at hq
      subst hq
      have ha := binds_back S h3 (conjOk_lift h3 (hcj a (by cases r <;> simp [Efc.Check.defClauses])))
        h2 (by cases r <;> simp_all [Efc.Check.defBinds])
      rw [← names_colsBack S cols'.val] at ha
      refine Mean.table_meaning hO hτ hit ha (fun c hc => ?_) i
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
      simp only [defBack, Draft.Item.defName?, Option.some.injEq] at hq
      subst hq
      have hc := binds_back S h5 (conjOk_lift h5 (hcj c (by simp [Efc.Check.defClauses]))) h2
        (by simpa [Efc.Check.defBinds] using hdb)
      rw [← names_colsBack S cols'.val] at hc
      exact Mean.lagged_meaning hO hτ hit hc i
    | @let_ p₀ cols c p' cols' c' h1 h2 h3 =>
      simp only [defBack, Draft.Item.defName?, Option.some.injEq] at hq
      subst hq
      have hc := binds_back S h3 (conjOk_lift h3 (hcj c (by simp [Efc.Check.defClauses]))) h2
        (by simpa [Efc.Check.defBinds] using hdb)
      rw [← names_colsBack S cols'.val] at hc
      exact Mean.let_meaning hO hit hc i
    | @agg p₀ f args groups vars c p' f' args' groups' vars' c' h1 h2 h3 h4 h5 h6 =>
      simp only [defBack, Draft.Item.defName?, Option.some.injEq] at hq
      subst hq
      have hdo := P.defOk _ hd₀
      simp only [Efc.Check.defOk, Bool.and_eq_true] at hdo
      have hb := abinds_back S h6 (conjOk_lift h6 (hcj c (by simp [Efc.Check.defClauses])))
        (F.aggGuards _ _ _ _ _ _ hd₀) hdo.1.2 (by simpa [Efc.Check.defBinds] using hdb)
      intro ys hyn hdis hlen
      have har := hA.1 _ _ _ _ _ _ hd₀ f' h2
      have hw := hdo.1.1.1
      have h32 : groups'.val.length + (S.ι' f').2 ≤ 2 ^ 32 := by
        rw [har, ← (liftList_some h4).length_eq]
        split at hw
        · rename_i w hw'; rw [hw']; simp at hw ⊢; omega
        · cases hw
      obtain ⟨f1, f2, f3⟩ := freshVars_ok _ _ h32
      have hwd := hA.2.2.width f' (hA.2.2.ops _ _ _ _ _ _ hd₀ f' h2)
      refine Mean.agg_meaning_vars hO hit _ hb (names_colsBack S _) f1 f2 ?_ hyn hdis (hlen.trans f3.symm) i
      rw [f3]; exact hwd
  · obtain ⟨args, c₀, a', h1, hc, ha, hta⟩ := test_core hk ht
    simp only [testBack, Draft.Item.defName?, Option.some.injEq] at hq
    subst hq
    have hrb := M.rels _ (List.mem_of_getElem? h1)
    simp only [Efc.Check.relBinds] at hrb
    have hb := fbinds_back S ha hc (conjOk_lift hc (P.conjTests _ _ _ h1)) hrb
    rw [← hta] at hb
    exact Mean.filter_meaning hO hit hb i

end EnfflashVerified
