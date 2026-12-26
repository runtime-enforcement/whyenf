/-
  The rows of a lagged table of the engine on the output trace (`engine_lagged_rows`): the models
  of `●_I` its clause's formula, by `readback_means`, as `engine_table_rows` for tables.
-/
import Proof.EngineLet

namespace EnfflashVerified
open Aeneas Aeneas.Std enfflash_core enfflash_core.eval enfflash_core.engine EnfflashCore
open Efc.Core (Loaded)
open Trace

variable {V : Type} [Vals V]

variable {R : Type} (S : Sem V) (table : ℕ → table.Table V R) {l : Loaded}
  {prog : engine.Program V} {kinds : List (eval.Relation V R)} {ws : List (U32 × U64 × Option U64)} {tpv : Ext.Place → V}
  (hok : Efc.Check.ok l = true) (hA : AggArity S l)
  (hp : liftProgram l.prog = some prog) (hk : liftRels table l.rels = some kinds)
include hok hA hp hk

/-- The window of a lagged definition. -/
def lagWin (a : U64) (b : Option U64) : ℕ × ℕ∞ := (a.val, match b with | none => ⊤ | some b => (b.val : ℕ∞))

/-- **A lagged definition of the loaded program reads back as a lagged table of its engine
    definition.** -/
theorem lagged_in_readback {p : ℕ} {cols : List ℕ} {a : ℕ} {b : Option ℕ} {add : Efc.Core.Clause}
    (hd : Efc.Core.Def.lagged p cols a b add ∈ l.prog.defs) :
    ∃ p' xs a' b' ea, u32 p = some p' ∧ liftList u32 cols = some xs ∧ u64? a = some a' ∧
      liftOpt u64? b = some b' ∧ liftClause add = some ea ∧
      (p', Paper.Item.table none true p' (colsBack S xs.val) (some (lagWin a' b')) (clauseBack S ea) none) ∈
        (readback S l prog kinds ws tpv).prog.defs := by
  have P := passes hok
  have O := orderOk_of P.order
  obtain ⟨hdefs, _, _⟩ := liftProgram_some hp
  obtain ⟨d', hd', hl⟩ := forall₂_mem_left hdefs hd
  cases defLift hl with
  | lagged h1 h2 h3 h4 h5 =>
    rename_i p' xs a' b' ea
    refine ⟨p', xs, a', b', ea, h1, h2, h3, h4, h5, ?_⟩
    rw [mem_defs]
    have hi : (readback S l prog kinds ws tpv).prog.items = (Efc.Check.evalOrder l).filterMap
        (itemOf S prog kinds (winOf ws)) ++ secItems S 0 prog.sections.val := rfl
    rw [hi]
    have hin := O.all _ (items_def hd)
    have hit := itemOf_def S table hok hA hp hk (winOf ws) hd'
    simp only [defName] at hit
    rw [← (u32_some h1).1] at hin
    refine ⟨List.mem_append_left _ (List.mem_filterMap.2 ⟨_, hin, ?_⟩), rfl⟩
    simp only [Efc.Check.defName]; rw [hit]; rfl

/-- **The rows of a lagged table on the output trace are the models of its formula**: `●_I a`
    in its window. -/
theorem engine_lagged_rows (stable : ℕ → Bool) (hflow : Efc.Check.flowOk l stable = true)
    (hm : Efc.Check.meaningOk l = true) {Cau Sup : Set S.voc.ℰ} {ρ : Paper.Trace S.voc.toSignature}
    (hρ : ρ.length = ⊤)
    (hall : ∀ k, ∃ st σ, (enforcer (readback S l prog kinds ws tpv) Cau Sup).run ρ k = some (some st, σ))
    (hAr : Mean.Arity (readback S l prog kinds ws tpv) (τI _ Cau Sup hρ hall) (DI _ Cau Sup hρ hall)
      (CI _ Cau Sup hρ hall) (NI _ Cau Sup hρ hall))
    {p : ℕ} {cols : List ℕ} {a : ℕ} {b : Option ℕ} {add : Efc.Core.Clause}
    (hd : Efc.Core.Def.lagged p cols a b add ∈ l.prog.defs) :
    ∃ p' xs a' b' ea, u32 p = some p' ∧ liftList u32 cols = some xs ∧ u64? a = some a' ∧
      liftOpt u64? b = some b' ∧ liftClause add = some ea ∧ Mean.Binds (clauseBack S ea) xs.val ∧
      ∀ i (r : List S.voc.𝔻),
        (∃ ev ∈ (OS (readback S l prog kinds ws tpv) Cau Sup hρ hall).D i, ev.e = p' ∧ ev.args = r) ↔
        ∃ v : Paper.Val S.voc, xs.val.map v = r.map some ∧
          (Mean.winF (lagWin a' b').1 (lagWin a' b').2 fun I =>
            UFormula.prev I (Mean.letF (clauseBack S ea) xs.val)).sat (OS (readback S l prog kinds ws tpv) Cau Sup hρ hall) v i := by
  obtain ⟨p', xs, a', b', ea, h1, h2, h3, h4, h5, hmem⟩ :=
    lagged_in_readback S table hok hA hp hk (ws := ws) (tpv := tpv) hd
  have hdb := (meaningPasses hm).defs _ hd
  have hcj := (passes hok).conjDefs _ hd
  have hb : Mean.Binds (clauseBack S ea) xs.val :=
    binds_back S h5 (conjOk_lift h5 (hcj add (by simp [Efc.Check.defClauses]))) h2
      (by simpa [Efc.Check.defBinds] using hdb)
  refine ⟨p', xs, a', b', ea, h1, h2, h3, h4, h5, hb, fun i r => ?_⟩
  have hdm := readback_means S table hok hA hp hk stable hflow hm (τI _ Cau Sup hρ hall)
    (τI_mono _ Cau Sup hρ hall) _ _ _ hAr _ hmem i
  simp only [Mean.DefMeans, colsBack, List.map_map, Option.getD_some] at hdm
  constructor
  · rintro ⟨ev, hev, he, ha⟩
    have hr : ev.args ∈ Mean.RI (readback S l prog kinds ws tpv) (τI _ Cau Sup hρ hall) (DI _ Cau Sup hρ hall)
        (CI _ Cau Sup hρ hall) (NI _ Cau Sup hρ hall) i p' := he ▸ hev
    rw [hdm] at hr
    obtain ⟨v, hv, hs⟩ := hr
    exact ⟨v, by rw [← ha]; simpa [Function.comp_def] using hv, by simpa [Function.comp_def] using hs⟩
  · rintro ⟨v, hv, hs⟩
    have hr : r ∈ Mean.RI (readback S l prog kinds ws tpv) (τI _ Cau Sup hρ hall) (DI _ Cau Sup hρ hall)
        (CI _ Cau Sup hρ hall) (NI _ Cau Sup hρ hall) i p' := by
      rw [hdm]; exact ⟨v, by simpa [Function.comp_def] using hv, by simpa [Function.comp_def] using hs⟩
    exact ⟨⟨p', r, hAr i p' r hr⟩, hr, rfl, rfl⟩

end EnfflashVerified
