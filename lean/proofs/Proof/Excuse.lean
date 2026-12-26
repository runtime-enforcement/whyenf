/-
  Excuses read back: where the excuse of a duty applies at a time (`X.applies`, the engine's
  `Sat` of its clauses on the tables then), one of its clauses, read back, holds on the structure
  with one time-point whose events are the rows of that interpretation (`ptStr`), under a
  valuation that extends the duty's (`applies_sat`).
-/
import Proof.SatFrom
import Proof.ReadRules
import Proof.Clauses
import Proof.Passes

namespace EnfflashVerified
open Aeneas Aeneas.Std enfflash_core enfflash_core.eval enfflash_core.engine EnfflashCore

variable {V : Type} [Vals V]

/-- The structure with one time-point, at time `0`, whose events are the rows of `R` (of the
    right arity). -/
def ptStr {Voc : Paper.Vocabulary} (R : Paper.Interpretation Voc) : Paper.Str Voc.toSignature :=
  ⟨fun _ => 0, fun _ => {ev | ev.args ∈ R ev.e}⟩

theorem rowsAt_ptStr {Voc : Paper.Vocabulary} {R : Paper.Interpretation Voc}
    (har : ∀ p r, r ∈ R p → r.length = Voc.ι p) (i : ℕ) (p : Voc.ℰ) : R p = Mean.rowsAt (ptStr R) i p := by
  ext r
  simp only [Mean.rowsAt, ptStr, Set.mem_setOf_eq]
  constructor
  · intro h; exact ⟨⟨p, r, har p r h⟩, h, rfl, rfl⟩
  · rintro ⟨ev, hev, rfl, rfl⟩; exact hev

theorem f2_getElem_right {α β : Type} {Rl : α → β → Prop} :
    ∀ {l1 : List α} {l2 : List β}, List.Forall₂ Rl l1 l2 → ∀ {e : ℕ} {b : β}, l2[e]? = some b →
      ∃ a, l1[e]? = some a ∧ Rl a b
  | _, _, .nil, _, _, h => by simp at h
  | a :: _, _ :: _, .cons hr _, 0, _, h => by simp at h; subst h; exact ⟨a, rfl, hr⟩
  | _ :: _, _ :: _, .cons _ ht, e + 1, _, h => by simpa using f2_getElem_right ht (by simpa using h)

section
variable {R : Type} (S : Sem V) {l : Efc.Core.Loaded} {prog : engine.Program V}
  {kinds : List (eval.Relation V R)} {ws : List (U32 × U64 × Option U64)} {tpv : Ext.Place → V}
  (hok : Efc.Check.ok l = true) (hp : liftProgram l.prog = some prog)
include hok hp

/-- **Where an excuse applies, one of its clauses holds** on the one-point structure of the
    interpretation, under a valuation that extends the duty's. -/
theorem applies_sat {e : ℕ} {RI : Paper.Interpretation S.voc} {E : Paper.Val S.voc}
    (har : ∀ p r, r ∈ RI p → r.length = S.voc.ι p)
    (h : (readback S l prog kinds ws tpv).applies e RI E) :
    ∃ cs, l.prog.excuses[e]? = some cs ∧ ∃ c ∈ cs, ∃ ec, liftClause c = some ec ∧
      ∃ u : Paper.Val S.voc, (∀ x a, E x = some a → u x = some a) ∧
        (Mean.clauseF (clauseBack S ec)).sat (ptStr RI) u 0 := by
  obtain ⟨ec, hec, hsat⟩ := h
  have hf2 := liftProgram_excuses hp
  cases hx : prog.excuses.val[e]? with
  | none => rw [hx] at hec; simp at hec
  | some ecs =>
    rw [hx] at hec
    simp only [Option.map_some, Option.getD_some] at hec
    obtain ⟨cs, hcs, hl⟩ := f2_getElem_right hf2 hx
    refine ⟨cs, hcs, ?_⟩
    have hf := liftList_some hl
    obtain ⟨c, hc, hlc⟩ := forall₂_mem_right hf hec
    refine ⟨c, hc, ec, hlc, ?_⟩
    have hconj := conjOk_lift hlc ((passes hok).conjExcuses cs (List.mem_of_getElem? hcs) c hc)
    have hs := (satIs_back S hconj RI E).2 hsat
    exact Mean.satFrom_sat (rowsAt_ptStr har 0) hs

end

/-- **The excuse `0` (of rules without one) never applies.** -/
theorem applies_zero {R : Type} (S : Sem V) {l : Efc.Core.Loaded} {prog : engine.Program V}
    {kinds : List (eval.Relation V R)} {ws : List (U32 × U64 × Option U64)} {tpv : Ext.Place → V}
    (hp : liftProgram l.prog = some prog) (h0 : l.prog.excuses[0]? = some [])
    {RI : Paper.Interpretation S.voc} {E : Paper.Val S.voc} :
    ¬ (readback S l prog kinds ws tpv).applies 0 RI E := by
  rintro ⟨c, hc, -⟩
  rcases forall₂_getElem? (liftProgram_excuses hp) 0 with ⟨h1, -⟩ | ⟨cs, cs', h1, h2, h3⟩
  · rw [h0] at h1; cases h1
  · rw [h0] at h1; cases h1
    have hf := liftList_some h3
    rw [List.forall₂_nil_left_iff] at hf
    simp only [h2, Option.map_some, Option.getD_some, hf] at hc
    cases hc

end EnfflashVerified
