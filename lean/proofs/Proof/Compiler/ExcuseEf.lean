/-
  The excuse of a rule, loaded: where its clause holds, its `.ef` filter holds
  (`excuse_eholds`).
-/
import Proof.Compiler.LoadRules
import Proof.Compiler.Assembly
import Proof.Compiler.Held
import Proof.Compiler.Unord

namespace EnfflashVerified
open Draft (Vocabulary Program Item Clause Interpretation Tables REv Eval Interp rows window Col Sign SecKind DKind Term Atom Filter Val EGuard EGuards GArg Label Formula Str
  WorkingSet evalList? Enforcer DB DBOf InDB shown Event repeatUntilUnchanged)
open EnfflashVerified.EfNew (Trace Seq runA proLoop proRange iter)
open Efc LoadProof Aeneas.Std

variable {V : Type} [Vals V]

theorem excusesIn_not {s0 sf : Load.St} {env used : List String} {g : EF.FE} {cs : List Core.Clause}
    (h : ExcusesIn s0 sf env used (.not g) cs) :
    ∃ cc, cs = [cc] ∧ LoadedIn s0 sf { patterns := Load.excuseGuards env used g, filter := g } env cc := by
  obtain ⟨s1, t1, hr, h01, h1f⟩ := h
  simp only [Load.excuses] at hr
  obtain ⟨⟨cc, rs⟩, t2, h1, h2⟩ := runs_bind hr
  obtain ⟨rfl, rfl⟩ := runs_pure h2
  exact ⟨cc, rfl, [], rs, s1, t2, h1, h01, h1f⟩

variable {S : EnfflashCore.Sem V} {M : EFNames V}

/-- **Where the loaded clause of an excuse `¬ g` holds, `g` holds.** -/
theorem excuse_eholds {σP σC : Draft.Str S.voc} {s0 sf : Load.St} (hok0 : Ok s0) (hoksf : Ok sf)
    (hAg : Agree M sf) (hR : Reord M s0.orders σP σC) {env used : List String} {g : EF.FE}
    {cs : List Core.Clause} (hin : ExcusesIn s0 sf env used (.not g) cs) {c : Core.Clause} (hc : c ∈ cs)
    {ec : enfflash_core.eval.Clause V} (hl : liftClause c = some ec) {u : (S.voc.𝕍 → S.voc.𝔻)} {i : ℕ}
    (hs : (Mean.clauseF (clauseBack S ec)).sat σC u i) : (feF M g).sat σP u i := by
  obtain ⟨cc, rfl, hin'⟩ := excusesIn_not hin
  rw [List.mem_singleton] at hc; subst hc
  exact (loaded_eholds (loaded_of_in hok0 hoksf hAg hR hin' hl) hs).2

/-- A predicate on `unord` of a relation in engine order is a row of the engine's structure. -/
theorem pred_unord_none {oE : S.voc.ℰ → Option (List Nat)} {σ : Draft.Str S.voc} {e : S.voc.ℰ}
    (ho : oE e = none) {ts : List (Term S.voc.toNames)} {u : (S.voc.𝕍 → S.voc.𝔻)} {i : ℕ}
    (h : (Draft.Formula.pred e ts).sat (unord (S := S) oE σ) u i) :
    ts.map (Term.eval S.voc u) ∈ Mean.rowsAt σ i e := by
  have h' : (e, ordFn (oE e) (ts.map (Term.eval S.voc u))) ∈ σ.D i := h
  rw [ho] at h'; exact h'

/-- **The filter of the excuse of a held let, unpacked**: the row of its arguments (and of
    `_held`, if marked) is in the held table, and (if marked) `_held ≥ _start`. -/
theorem held_excuse_row {oE : S.voc.ℰ → Option (List Nat)} {σ : Draft.Str S.voc} {h : Enf.Held}
    (ho : oE (M.rel (EF.san h.name)) = none) {u : (S.voc.𝕍 → S.voc.𝔻)} {i : ℕ}
    (hs : (feF M (if h.marker then .and (.lookup (EF.san h.name) (h.args.map EF.termToEf ++ [.var "_held"]))
        (.cmp (.var "_held") .ge (.var "_start")) else .lookup (EF.san h.name) (h.args.map EF.termToEf))).sat
        (unord (S := S) oE σ) u i) :
    (teTs M (h.args.map EF.termToEf ++ (if h.marker then [.var "_held"] else []))).map (Term.eval S.voc u) ∈ Mean.rowsAt σ i (M.rel (EF.san h.name)) ∧
      (h.marker = true → (Draft.Formula.pred (M.cmp .ge) [teT M (.var "_held"), teT M (.var "_start")]).sat
        (unord (S := S) oE σ) u i) := by
  cases hm : h.marker <;> simp only [hm, Bool.false_eq_true, ite_false, ite_true, List.append_nil, feF, Draft.Formula.sat] at hs ⊢
  · exact ⟨pred_unord_none ho hs, fun h => nomatch h⟩
  · exact ⟨pred_unord_none ho hs.1, fun _ => hs.2⟩

end EnfflashVerified
