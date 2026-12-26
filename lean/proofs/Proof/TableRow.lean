/-
  A row of a table of the loaded program, read at the time `t` of a deadline before the
  time-point `n` (`tablesAt`, as `ν` and the excuses read it): it was added at a time-point
  `j < n` in the table's window of `t`, where the formula of the add clause held on the
  structure of the run (`readback_table_row`).
-/
import Proof.ReadMean
import Proof.NeverFails
import Proof.HeldRow
import Proof.Bridge

namespace EnfflashVerified
open Aeneas Aeneas.Std enfflash_core enfflash_core.eval enfflash_core.engine EnfflashCore

variable {V : Type} [Vals V]

section
variable {R : Type} (S : Sem V) (table : ℕ → table.Table V R) {l : Efc.Core.Loaded} {prog : engine.Program V}
  {kinds : List (eval.Relation V R)} {ws : List (U32 × U64 × Option U64)} {tpv : Ext.Place → V}
  (hok : Efc.Check.ok l = true) (hA : AggArity S l) (hp : liftProgram l.prog = some prog)
  (hk : liftRels table l.rels = some kinds) (hm : Efc.Check.meaningOk l = true)
include hok hA hp hk hm

theorem readback_table_row {Cau Sup : Set S.voc.ℰ} {ρ : Paper.Trace S.voc.toSignature} {hρ : ρ.length = ⊤}
    {hall : ∀ k, ∃ st σ, (enforcer (readback S l prog kinds ws tpv) Cau Sup).run ρ k = some (some st, σ)}
    (hAr : Mean.Arity (readback S l prog kinds ws tpv) (Trace.τI _ Cau Sup hρ hall) (Trace.DI _ Cau Sup hρ hall)
      (Trace.CI _ Cau Sup hρ hall) (Trace.NI _ Cau Sup hρ hall))
    {p : U32} {xs : alloc.vec.Vec U32} {a : eval.Clause V} {r : Option (eval.Clause V)}
    (hd : engine.Def.Table p xs a r ∈ prog.defs.val) {n t : ℕ} {row : List V}
    (hrow : row ∈ Ext.tablesAt (readback S l prog kinds ws tpv) (Trace.TI _ Cau Sup hρ hall n) t p) :
    ∃ j < n, Trace.τI _ Cau Sup hρ hall j ≤ t ∧ (winOf ws p).1 ≤ t - Trace.τI _ Cau Sup hρ hall j ∧
      ((t - Trace.τI _ Cau Sup hρ hall j : ℕ) : ℕ∞) ≤ (winOf ws p).2 ∧
      ∃ v : Paper.Val S.voc, xs.val.map v = row.map some ∧
        (Mean.letF (clauseBack S a) xs.val).sat (Trace.OS _ Cau Sup hρ hall) v j := by
  have P := passes hok
  have Mp := meaningPasses hm
  have hO : Ord.Ordered (readback S l prog kinds ws tpv).prog.defs :=
    Ord.ordered_of_defns (fun _ => ∅) 0 _
      ((defsAre S (fun _ : R => ([] : List V)) table (ws := ws) hok hA hp hk).ordered _ _)
  obtain ⟨hdefs, _, _⟩ := liftProgram_some hp
  obtain ⟨d₀, hd₀, hl⟩ := forall₂_mem_right hdefs hd
  obtain ⟨d', hl', _, hit⟩ := def_in_readback S table hok hA hp hk (ws := ws) (tpv := tpv) (kinds := kinds) hd₀
  rw [hl] at hl'; cases hl'
  have hdl := defLift hl
  cases hdl with
  | @table p₀ cols a₀ r₀ _ _ _ _ h1 h2 h3 h4 =>
  have hcj := P.conjDefs _ hd₀
  have hb := binds_back S h3 (conjOk_lift h3 (hcj a₀ (by cases r₀ <;> simp [Efc.Check.defClauses])))
    h2 (by have := Mp.defs _ hd₀; cases r₀ <;> simp_all [Efc.Check.defBinds])
  rw [← names_colsBack S xs.val] at hb
  simp only [defBack] at hit
  have huniq : ∀ ℓ' cols' w' a' r', Paper.Item.table ℓ' false p cols' w' a' r' ∈
      (readback S l prog kinds ws tpv).prog.items → w' = some (winOf ws p) := by
    intro ℓ' cols' w' a' r' h'
    have e := Ord.ordered_unique hO (Fin.defs_mem h' rfl) (Fin.defs_mem hit rfl)
    cases e; rfl
  have hfix : (readback S l prog kinds ws tpv).fixed p = ∅ := by
    ext r'
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hr'
    apply fixed_not_row S table hk (e := (p, r')) hr'
    have hw : Efc.Check.width l.rels p₀ = some cols.length := by
      have := P.defOk _ hd₀
      cases r₀ <;> simp only [Efc.Check.defOk, Bool.and_eq_true, beq_iff_eq] at this
      · exact this.1
      · exact this.1.1
    simp only [rowNames, Set.mem_setOf_eq, (u32_some h1).1, hw, Option.isSome_some]
  obtain ⟨j, hj, hle, hlo, hhi, v, hv, hs⟩ := Trace.table_row_at hO hAr hit huniq hfix hb hrow
  rw [names_colsBack] at hv hs
  exact ⟨j, hj, hle, by simpa using hlo, by simpa using hhi, v, hv, hs⟩

end

end EnfflashVerified
