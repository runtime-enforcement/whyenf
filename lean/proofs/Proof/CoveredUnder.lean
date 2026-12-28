/-
  `Covered` under a guard `Θ` (`CoveredUnder`), for the clauses of a let: their rules fire where
  the let's obligation is asked, which their triggers read. The clauses then hold on `S'` under
  `Θ` (`satrel_under`), as the main ones do in `readback_sound`.
-/
import Proof.Final

namespace EnfflashVerified
open Draft (Vocabulary Program Item Clause Interpretation Tables REv Eval Interp rows window Col Sign SecKind DKind Term Atom Filter Val EGuard EGuards GArg Label Formula Str
  WorkingSet evalList? Enforcer DB DBOf InDB shown Event repeatUntilUnchanged)
open EnfflashVerified.EfNew (Trace Seq runA proLoop proRange iter)
open Aeneas Aeneas.Std enfflash_core enfflash_core.eval EnfflashCore Logic Trace
open EnfflashCore.Ext

variable {V : Type} [Vals V]

section
variable {R : Type} (S : Sem V) {l : Efc.Core.Loaded}
  {prog : engine.Program V} {kinds : List (eval.Relation V R)} {ws : List (U32 × U64 × Option U64)} {tpv : Ext.Place → V}

/-- `Covered`, where the clauses' triggers need only hold where `Θ` does. -/
def CoveredUnder (X : Ext.XProgram S.voc) (Cau Sup : Set S.voc.ℰ) {ρ : Trace S.voc.toSignature}
    (hρ : ρ.length = ⊤) (hall : ∀ k, ∃ st σ, runA (enforcer X Cau Sup) ρ k = some (some st, σ))
    (S' : Draft.Str S.voc) (C : Set (LClause S.voc)) (Θ : ℕ → (S.voc.𝕍 → S.voc.𝔻) → Prop) : Prop :=
  ∀ c ∈ C, ∃ (ℓ : Option Draft.Label) (α : Draft.Sign) (p : S.voc.ℰ) (ts : List (Draft.Term S.voc.toNames))
    (dl nx : Option ℕ) (cl : Draft.Clause S.voc.toNames) (vf : Draft.Filter S.voc.toNames) (V' : Set S.voc.𝕍) (ξ : UFormula S.voc),
    Draft.Item.rule ℓ α p ts dl nx cl vf ∈ X.prog.items ∧
    (∃ sec ∈ (Draft.sections X.prog.items none), Draft.Item.rule ℓ α p ts dl nx cl vf ∈ sec.2) ∧ p ∈ plainEvents X ∧
    RuleOk X Cau Sup hρ hall (.rule ℓ α p ts dl nx cl vf) α p ts dl nx cl V' ξ S' ∧
    (∀ m w, Signed α p ts (OS X Cau Sup hρ hall) w m → Signed α p ts S' w m) ∧
    ∀ w i, Θ i w → c.trig.sat S' w i →
      c.eff.Holds S' (dlI X Cau Sup hρ hall) w i ∨ ∃ w' : (S.voc.𝕍 → S.voc.𝔻),
        ((ruleClause α p ts dl nx cl ξ).eff.Holds S' (dlI X Cau Sup hρ hall) w' i →
          c.eff.Holds S' (dlI X Cau Sup hρ hall) w i) ∧
        (Mean.clauseF cl).sat (OS X Cau Sup hρ hall) w' i

theorem covered_under {X : Ext.XProgram S.voc} {Cau Sup : Set S.voc.ℰ} {ρ : Trace S.voc.toSignature}
    {hρ : ρ.length = ⊤} {hall : ∀ k, ∃ st σ, runA (enforcer X Cau Sup) ρ k = some (some st, σ)}
    {S' : Draft.Str S.voc} {C : Set (LClause S.voc)} (h : Covered S X Cau Sup hρ hall S' C)
    (Θ : ℕ → (S.voc.𝕍 → S.voc.𝔻) → Prop) : CoveredUnder S X Cau Sup hρ hall S' C Θ := by
  intro c hc
  obtain ⟨ℓ, α, p, ts, dl, nx, cl, vf, V', ξ, h1, h2, h3, h4, h5, h6⟩ := h c hc
  exact ⟨ℓ, α, p, ts, dl, nx, cl, vf, V', ξ, h1, h2, h3, h4, h5, fun w i _ ht => h6 w i ht⟩

variable (table : ℕ → table.Table V R) (hok : Efc.Check.ok l = true) (hA : AggArity S l)
  (hp : liftProgram l.prog = some prog) (hk : liftRels table l.rels = some kinds)
include hok hA hp hk

/-- **Clauses covered under `Θ` hold on `S'` under `Θ`.** -/
theorem satrel_under (hr : Efc.Check.ruleOk l = true) {Cau Sup : Set U32} {ρ : Trace S.voc.toSignature}
    (hρ : ρ.length = ⊤)
    (hall : ∀ k, ∃ st σ, runA (enforcer (readback S l prog kinds ws tpv) Cau Sup) ρ k = some (some st, σ))
    {S' : Draft.Str S.voc} (hτ : S'.τ = (OS (readback S l prog kinds ws tpv) Cau Sup hρ hall).τ)
    {C : Set (LClause S.voc)} {Θ : ℕ → (S.voc.𝕍 → S.voc.𝔻) → Prop}
    (hcov : CoveredUnder S (readback S l prog kinds ws tpv) Cau Sup hρ hall S' C Θ) :
    ∀ i, ∀ c ∈ C, SatRel S' (dlI _ Cau Sup hρ hall) (Θ i) c i := by
  intro i c hc
  obtain ⟨ℓ, α, p, ts, dl, nx, cl, vf, V', ξ, hr1, hsec, -, hrok, hsig, htrig⟩ := hcov c hc
  have hb := bridge_rule
    (fun j => (readback_enf_keeps S table hok hA hp hk hr Cau Sup hρ hall j).2) hrok hτ hsig
    (fun j => readback_rule_sat S table hok hA hp hk hr Cau Sup hρ hall j _ hr1 hsec) (fun _ => True) i
  intro w hΘ ht
  rcases htrig w i hΘ ht with hd | ⟨w', htr, hs'⟩
  · exact hd
  exact htr (hb w' trivial hs')

end

end EnfflashVerified
