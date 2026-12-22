/-
  The rows of a let of the engine on the output trace (`engine_let_row`): every model of its
  clause's formula is a row, by `readback_means`.
-/
import Proof.ReadMean
import Proof.Bridge

namespace EnfflashVerified
open Aeneas Aeneas.Std enfflash_core enfflash_core.eval enfflash_core.engine EnfflashCore
open Efc.Core (Loaded)
open Trace

variable {R : Type} (S : Sem V) (table : ℕ → table.Table V R) {l : Loaded}
  {prog : engine.Program V} {kinds : List (eval.Relation V R)} {ws : List (U32 × U64 × Option U64)} {tpv : ℕ → V}
  (hok : Efc.Check.ok l = true) (hA : AggArity S l)
  (hp : liftProgram l.prog = some prog) (hk : liftRels table l.rels = some kinds)
include hok hA hp hk

/-- **A let definition of the loaded program reads back as a let of its engine definition.** -/
theorem let_in_readback {p : ℕ} {cols : List ℕ} {body : Efc.Core.Clause}
    (hd : Efc.Core.Def.let_ p cols body ∈ l.prog.defs) :
    ∃ p' xs ec, u32 p = some p' ∧ liftList u32 cols = some xs ∧ liftClause body = some ec ∧
      (p', Paper.Item.let_ none false p' (colsBack S xs.val) (clauseBack S ec)) ∈
        (readback S l prog kinds ws tpv).prog.defs := by
  have P := passes hok
  have O := orderOk_of P.order
  obtain ⟨hdefs, _, _⟩ := liftProgram_some hp
  obtain ⟨d', hd', hl⟩ := forall₂_mem_left hdefs hd
  cases defLift hl with
  | let_ h1 h2 h3 =>
    rename_i p' xs ec
    refine ⟨p', xs, ec, h1, h2, h3, ?_⟩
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

/-- **Every model of a let definition's formula is a row of it on the output trace.** -/
theorem engine_let_row (stable : ℕ → Bool) (hflow : Efc.Check.flowOk l stable = true)
    (hm : Efc.Check.meaningOk l = true) {Cau Sup : Set S.voc.ℰ} {ρ : Paper.Trace S.voc.toSignature}
    (hρ : ρ.length = ⊤)
    (hall : ∀ k, ∃ st σ, (enforcer (readback S l prog kinds ws tpv) Cau Sup).run ρ k = some (some st, σ))
    (hAr : Mean.Arity (readback S l prog kinds ws tpv) (τI _ Cau Sup hρ hall) (DI _ Cau Sup hρ hall)
      (CI _ Cau Sup hρ hall) (NI _ Cau Sup hρ hall))
    {p : ℕ} {cols : List ℕ} {body : Efc.Core.Clause} (hd : Efc.Core.Def.let_ p cols body ∈ l.prog.defs) :
    ∃ p' xs ec, u32 p = some p' ∧ liftList u32 cols = some xs ∧ liftClause body = some ec ∧
      Mean.Binds (clauseBack S ec) xs.val ∧
      ∀ i (v : Paper.Val S.voc) (r : List S.voc.𝔻), (xs.val.map v) = r.map some →
        (Mean.letF (clauseBack S ec) xs.val).sat (OS (readback S l prog kinds ws tpv) Cau Sup hρ hall) v i →
        ∃ ev ∈ (OS (readback S l prog kinds ws tpv) Cau Sup hρ hall).D i, ev.e = p' ∧ ev.args = r := by
  obtain ⟨p', xs, ec, h1, h2, h3, hmem⟩ := let_in_readback S table hok hA hp hk (ws := ws) (tpv := tpv) hd
  have hdb := (meaningPasses hm).defs _ hd
  have hcj := (passes hok).conjDefs _ hd
  have hb := binds_back S h3 (conjOk_lift h3 (hcj body (by simp [Efc.Check.defClauses]))) h2
    (by simpa [Efc.Check.defBinds] using hdb)
  refine ⟨p', xs, ec, h1, h2, h3, hb, fun i v r hv hs => ?_⟩
  have hdm := readback_means S table hok hA hp hk stable hflow hm (τI _ Cau Sup hρ hall)
    (τI_mono _ Cau Sup hρ hall) _ _ _ hAr _ hmem i
  simp only [Mean.DefMeans, colsBack, List.map_map] at hdm
  have hr : r ∈ Mean.RI (readback S l prog kinds ws tpv) (τI _ Cau Sup hρ hall) (DI _ Cau Sup hρ hall)
      (CI _ Cau Sup hρ hall) (NI _ Cau Sup hρ hall) i p' := by
    rw [hdm]; exact ⟨v, by simpa [Function.comp_def] using hv, by simpa [Function.comp_def] using hs⟩
  exact ⟨⟨p', r, hAr i p' r hr⟩, hr, rfl, rfl⟩

end EnfflashVerified
