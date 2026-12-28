/-
  `exDelay`, part A: where the excuse of a deferred duty (the filter of a held let, loaded)
  applies at the deadline `t` (before the time-point `n`), the held table has a row then, of the
  values of the excuse's arguments (and `_held`); that row was added at a time-point `j' < n`
  in the table's window of `t`, where the table's add clause held on the run (`excuse_row`).
-/
import Proof.Excuse
import Proof.TableRow
import Proof.Compiler.ExcuseEf

namespace EnfflashVerified
open Aeneas Aeneas.Std enfflash_core enfflash_core.eval enfflash_core.engine EnfflashCore
open Draft (Vocabulary Program Item Clause Interpretation Tables REv Eval Interp rows window Col Sign SecKind DKind Term Atom Filter Val EGuard EGuards GArg Label Formula Str
  WorkingSet evalList? Enforcer DB DBOf InDB shown Event repeatUntilUnchanged)
open EnfflashVerified.EfNew (Trace Seq runA proLoop proRange iter)
open Efc LoadProof

variable {V : Type} [Vals V]

section
variable {R : Type} (S : Sem V) (table : ℕ → table.Table V R) {l : Efc.Core.Loaded} {prog : engine.Program V}
  {kinds : List (eval.Relation V R)} {ws : List (U32 × U64 × Option U64)} {tpv : Ext.Place → V}
  (hok : Efc.Check.ok l = true) (hA : AggArity S l) (hp : liftProgram l.prog = some prog)
  (hk : liftRels table l.rels = some kinds) (hm : Efc.Check.meaningOk l = true)
include hok hA hp hk hm

theorem excuse_row {M : EFNames V} {Cau Sup : Set S.voc.ℰ} {ρ : Trace S.voc.toSignature} {hρ : ρ.length = ⊤}
    {hall : ∀ k, ∃ st σ, runA (enforcer (readback S l prog kinds ws tpv) Cau Sup) ρ k = some (some st, σ)}
    {n t : ℕ}
    {s0 sf : Load.St} (hok0 : Ok s0) (hoksf : Ok sf) (hAg : Agree M sf) (hso : sf.orders = s0.orders)
    (hrel : ∀ n, ordE sf (M.rel n) = sf.orders.find n) (hcmp : ∀ op, ordE sf (M.cmp op) = none)
    {e : ℕ} {env used : List String} {h : Enf.Held}
    (hexc : ∀ cs, l.prog.excuses[e]? = some cs → ExcusesIn s0 sf env used (.not (if h.marker then
      .and (.lookup (EF.san h.name) (h.args.map EF.termToEf ++ [.var "_held"])) (.cmp (.var "_held") .ge (.var "_start"))
      else .lookup (EF.san h.name) (h.args.map EF.termToEf))) cs)
    (hord : sf.orders.find (EF.san h.name) = none)
    {xs : alloc.vec.Vec U32} {a : eval.Clause V} {r : Option (eval.Clause V)}
    (hd : engine.Def.Table (M.rel (EF.san h.name)) xs a r ∈ prog.defs.val)
    {E : Draft.Val S.voc}
    (hb : ∀ cs, l.prog.excuses[e]? = some cs → ∀ c ∈ cs, ∀ ec, liftClause c = some ec → Bound S {x | E x ≠ none} ec)
    (happ : (readback S l prog kinds ws tpv).applies e (Ext.tablesAt (readback S l prog kinds ws tpv) (Trace.TI _ Cau Sup hρ hall n) t) E) :
    ∃ u : S.voc.𝕍 → S.voc.𝔻, (∀ x d, E x = some d → u x = d) ∧
      (h.marker = true → (Draft.Formula.pred (M.cmp .ge) [teT M (.var "_held"), teT M (.var "_start")]).sat
        (unord (S := S) (ordE sf) (ptStr (Ext.tablesAt (readback S l prog kinds ws tpv) (Trace.TI _ Cau Sup hρ hall n) t))) u 0) ∧
      ∃ j < n, Trace.τI _ Cau Sup hρ hall j ≤ t ∧
        (∀ nb ∈ winOf ws (M.rel (EF.san h.name)), nb.1 ≤ t - Trace.τI _ Cau Sup hρ hall j ∧
          ∀ b ∈ nb.2, t - Trace.τI _ Cau Sup hρ hall j ≤ b) ∧
        ∃ v : S.voc.𝕍 → S.voc.𝔻, xs.val.map v =
            (teTs M (h.args.map EF.termToEf ++ (if h.marker then [.var "_held"] else []))).map (Draft.Term.eval S.voc u) ∧
          (Mean.letF (clauseBack S a) xs.val).sat (Trace.OS _ Cau Sup hρ hall) v j := by
  obtain ⟨cs, hcs, c, hc, ec, hlc, u, hu, hsat⟩ := applies_sat S hok hp hb happ
  have hR : Reord M s0.orders (unord (S := S) (ordE sf) (ptStr (Ext.tablesAt (readback S l prog kinds ws tpv) (Trace.TI _ Cau Sup hρ hall n) t)))
      (ptStr (Ext.tablesAt (readback S l prog kinds ws tpv) (Trace.TI _ Cau Sup hρ hall n) t)) := by
    rw [← hso]; exact unord_reord (fun n => hrel n) hcmp _
  have hg := excuse_eholds hok0 hoksf hAg hR (hexc cs hcs) hc hlc hsat
  have ho : ordE sf (M.rel (EF.san h.name)) = none := by rw [hrel]; exact hord
  obtain ⟨hrow, hge⟩ := held_excuse_row ho hg
  rw [← rowsAt_ptStr] at hrow
  obtain ⟨j, hj, hle, hw, v, hv, hs⟩ := readback_table_row S table hok hA hp hk hm hd hrow
  exact ⟨u, hu, hge, j, hj, hle, hw, v, hv, hs⟩

end

end EnfflashVerified
