/-
  The excuse of a rule, loaded: where its clause holds, its `.ef` filter holds
  (`excuse_eholds`).
-/
import Proof.Compiler.LoadRules
import Proof.Compiler.Assembly
import Proof.Compiler.Held

namespace EnfflashVerified
open Paper Efc LoadProof Aeneas.Std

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

end EnfflashVerified
