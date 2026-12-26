/-
  The excuse of a rule, loaded: where its clause holds, its `.ef` filter holds
  (`excuse_eholds`).
-/
import Proof.Compiler.LoadRules
import Proof.Compiler.Assembly
import Proof.Compiler.Held
import Proof.Compiler.Unord

namespace EnfflashVerified
open Paper Efc LoadProof Aeneas.Std

variable {V : Type} [Vals V]

theorem excusesIn_not {s0 sf : Load.St} {env : List String} {g : EF.FE} {cs : List Core.Clause}
    (h : ExcusesIn s0 sf env (.not g) cs) :
    ∃ cc, cs = [cc] ∧ LoadedIn s0 sf { patterns := [], filter := g } env cc := by
  obtain ⟨s1, t1, hr, h01, h1f⟩ := h
  simp only [Load.excuses] at hr
  obtain ⟨⟨cc, rs⟩, t2, h1, h2⟩ := runs_bind hr
  obtain ⟨rfl, rfl⟩ := runs_pure h2
  exact ⟨cc, rfl, [], rs, s1, t2, h1, h01, h1f⟩

variable {S : EnfflashCore.Sem V} {M : EFNames V}

/-- **Where the loaded clause of an excuse `¬ g` holds, `g` holds.** -/
theorem excuse_eholds {σP σC : Str S.voc.toSignature} {s0 sf : Load.St} (hok0 : Ok s0) (hoksf : Ok sf)
    (hAg : Agree M sf) (hR : Reord M s0.orders σP σC) {env : List String} {g : EF.FE}
    {cs : List Core.Clause} (hin : ExcusesIn s0 sf env (.not g) cs) {c : Core.Clause} (hc : c ∈ cs)
    {ec : enfflash_core.eval.Clause V} (hl : liftClause c = some ec) {u : Val S.voc} {i : ℕ}
    (hs : (Mean.clauseF (clauseBack S ec)).sat σC u i) : (feF M g).sat σP u i := by
  obtain ⟨cc, rfl, hin'⟩ := excusesIn_not hin
  rw [List.mem_singleton] at hc; subst hc
  exact (loaded_eholds (loaded_of_in hok0 hoksf hAg hR hin' hl) hs).2

/-- A predicate on `unord` of a relation in engine order is a row of the engine's structure. -/
theorem pred_unord_none {oE : S.voc.ℰ → Option (List Nat)} {σ : Str S.voc.toSignature} {e : S.voc.ℰ}
    (ho : oE e = none) {ts : List (Term S.voc)} {u : Val S.voc} {i : ℕ}
    (h : (UFormula.pred e ts).sat (unord (S := S) oE σ) u i) :
    ∃ ds, Term.evalList u ts = some ds ∧ ds ∈ Mean.rowsAt σ i e := by
  obtain ⟨ds, hds, ev, ⟨ev', hev', he, ha⟩, hee, hea⟩ := h
  rw [hee, ho] at ha
  exact ⟨ds, hds, ev', hev', he.trans hee, ha.trans hea⟩

/-- **The filter of the excuse of a held let, unpacked**: the row of its arguments (and of
    `_held`, if marked) is in the held table, and (if marked) `_held ≥ _start`. -/
theorem held_excuse_row {oE : S.voc.ℰ → Option (List Nat)} {σ : Str S.voc.toSignature} {h : Enf.Held}
    (ho : oE (M.rel (EF.san h.name)) = none) {u : Val S.voc} {i : ℕ}
    (hs : (feF M (if h.marker then .and (.lookup (EF.san h.name) (h.args.map EF.termToEf ++ [.var "_held"]))
        (.cmp (.var "_held") .ge (.var "_start")) else .lookup (EF.san h.name) (h.args.map EF.termToEf))).sat
        (unord (S := S) oE σ) u i) :
    ∃ ds, Term.evalList u (teTs M (h.args.map EF.termToEf ++ (if h.marker then [.var "_held"] else []))) = some ds ∧
      ds ∈ Mean.rowsAt σ i (M.rel (EF.san h.name)) ∧
      (h.marker = true → (UFormula.pred (M.cmp .ge) [teT M (.var "_held"), teT M (.var "_start")]).sat
        (unord (S := S) oE σ) u i) := by
  cases hm : h.marker <;> simp only [hm, Bool.false_eq_true, ite_false, ite_true, List.append_nil, feF, UFormula.sat] at hs ⊢
  · obtain ⟨ds, h1, h2⟩ := pred_unord_none ho hs
    exact ⟨ds, h1, h2, fun h => nomatch h⟩
  · obtain ⟨ds, h1, h2⟩ := pred_unord_none ho hs.1
    exact ⟨ds, h1, h2, fun _ => hs.2⟩

end EnfflashVerified
