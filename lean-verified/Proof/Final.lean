/-
  The skeleton of the end-to-end theorem: the program read back is a sound enforcer of `φ`
  (`SoundEnforcer`, `Spec/Enforce.lean`) if, on every run, the rules of its sections cover the
  clauses of an alternative that `Rw` derives for `φ` (`Covered`), the obligations of its
  lets mean what they ask (`OblSem`), and the rows have the arities of their relations.
  Algorithm 1 never fails (`readback_never_fails`), its output exists (`out_some`, the limit
  of the paper's proofs), the rules hold across time-points (`readback_rule_sat`), so their
  clauses are satisfied (`bridge_rule`), hence the clauses they cover, hence `□φ` on the
  structure of the run (`enforced_always`), hence on the output (`os_sat_out`).
-/
import Proof.ReadSat
import Proof.NeverFails
import Proof.OutAgree

namespace EnfflashVerified
open Aeneas Aeneas.Std enfflash_core enfflash_core.eval enfflash_core.engine EnfflashCore Trace Logic

section out
variable {Voc : Paper.Vocabulary} (X : Ext.XProgram Voc) (Cau Sup : Set Voc.ℰ)

/-- **The output of a run that never fails exists.** -/
theorem out_some {ρ : Paper.Trace Voc.toSignature} (hρ : ρ.length = ⊤)
    (hall : ∀ k, ∃ st σ, (enforcer X Cau Sup).run ρ k = some (some st, σ)) :
    ∃ σ', (enforcer X Cau Sup).out ρ = some σ' ∧ σ'.length = ⊤ := by
  have hall' : ∀ k, ((enforcer X Cau Sup).run ρ k).isSome := fun k => by
    obtain ⟨st, σ, h⟩ := hall k; rw [h]; rfl
  obtain ⟨s, hs⟩ : ∃ s, ρ.seq = .inf s := by
    unfold Paper.Trace.length at hρ
    cases h : ρ.seq with
    | fin l => rw [h] at hρ; simp [Paper.Seq.length] at hρ
    | inf s => exact ⟨s, rfl⟩
  have hex : ∃ σ : Paper.Trace Voc.toSignature,
      σ.seq = .inf ((enforcer X Cau Sup).limitElem ρ hall') :=
    ⟨(enforcer X Cau Sup).limit ρ hρ hall', (enforcer X Cau Sup).limit_seq ρ hρ hall'⟩
  refine ⟨hex.choose, ?_, ?_⟩
  · unfold Paper.Enforcer.out
    rw [hs]
    simp only [dif_pos hall', dif_pos hex]
  · unfold Paper.Trace.length; rw [hex.choose_spec]; rfl
end out

section main
variable {R : Type} (S : Sem V) (table : ℕ → table.Table V R) {l : Efc.Core.Loaded}
  {prog : engine.Program V} {kinds : List (eval.Relation V R)} {ws : List (U32 × U64 × Option U64)} {tpv : ℕ → V}

/-- The rules of the sections of `X` cover the clauses `C` on a run: for each clause, a rule
    of a section whose clause its trigger implies on the structure of the run, with its effect,
    for which `RuleOk` holds. -/
def Covered (X : Ext.XProgram S.voc) (Cau Sup : Set S.voc.ℰ) {ρ : Paper.Trace S.voc.toSignature}
    (hρ : ρ.length = ⊤) (hall : ∀ k, ∃ st σ, (enforcer X Cau Sup).run ρ k = some (some st, σ))
    (C : Set (LClause S.voc)) : Prop :=
  ∀ c ∈ C, ∃ (ℓ : Option Paper.Label) (α : Paper.Sign) (p : S.voc.ℰ) (ts : List (Paper.Term S.voc))
    (dl nx : Option ℕ) (cl : Paper.Clause S.voc) (V' : Set S.voc.𝕍) (ξ : UFormula S.voc),
    Paper.Item.rule ℓ α p ts dl nx cl ∈ X.prog.items ∧
    (∃ sec ∈ X.prog.sections, Paper.Item.rule ℓ α p ts dl nx cl ∈ sec.2) ∧
    RuleOk X Cau Sup hρ hall (.rule ℓ α p ts dl nx cl) α p ts dl nx cl V' ξ ∧
    (ruleClause α p ts dl nx cl ξ).eff = c.eff ∧ (ruleClause α p ts dl nx cl ξ).vars ⊆ c.vars ∧
    ∀ w i, c.trig.sat (OS X Cau Sup hρ hall) w i → (Mean.clauseF cl).sat (OS X Cau Sup hρ hall) w i

variable (hok : Efc.Check.ok l = true) (hA : AggArity S l)
  (hp : liftProgram l.prog = some prog) (hk : liftRels table l.rels = some kinds)
  (stable : ℕ → Bool) (hflow : Efc.Check.flowOk l stable = true)
  (O : Paper.StabOrder S.voc) (hstab : ∀ f ∈ stabOf stable, Paper.Stable O f)
  (hι : Typed S l) {Cau Sup : Set U32} (hcs : CauSup l Cau Sup)
include hok hA hp hk hflow hstab hι hcs

/-- **The program read back is a sound enforcer of `φ`**, if on every run the rules cover an
    alternative that `Rw` derives for `φ`, the lets' obligations mean what they ask, and rows
    have the arities of their relations. -/
theorem readback_sound (hr : Efc.Check.ruleOk l = true) (Adm : Paper.Trace S.voc.toSignature → Prop)
    (φ : UFormula S.voc) (hcl : Clean φ ∅)
    (hn : φ.names ⊆ plainEvents (readback S l prog kinds ws tpv))
    (hAr : ∀ {ρ : Paper.Trace S.voc.toSignature} (hρ : ρ.length = ⊤)
      (hall : ∀ k, ∃ st σ, (enforcer (readback S l prog kinds ws tpv) Cau Sup).run ρ k = some (some st, σ)),
      Mean.Arity (readback S l prog kinds ws tpv) (τI _ Cau Sup hρ hall) (DI _ Cau Sup hρ hall)
        (CI _ Cau Sup hρ hall) (NI _ Cau Sup hρ hall))
    (hder : ∀ {ρ : Paper.Trace S.voc.toSignature} (hρ : ρ.length = ⊤)
      (hall : ∀ k, ∃ st σ, (enforcer (readback S l prog kinds ws tpv) Cau Sup).run ρ k = some (some st, σ)),
      ∃ (Γ : Set (Obl S.voc)) (P : Paper.Str S.voc.toSignature → Prop) (𝒞 : CSet S.voc) (C : Set (LClause S.voc)),
        OblSem (OS _ Cau Sup hρ hall) Γ ∧ P (OS _ Cau Sup hρ hall) ∧ Rw Γ P .C φ 𝒞 ∧ C ∈ 𝒞 ∧
        Covered S _ Cau Sup hρ hall C) :
    SoundEnforcer (readback S l prog kinds ws tpv) Cau Sup Adm φ := by
  intro hfv ρ hρ _
  have hall := readback_never_fails S table hok hA hp hk stable hflow O hstab hι hcs (tpv := tpv) (ws := ws) hρ
  refine ⟨fun k st h => ?_, ?_⟩
  · obtain ⟨st', σ, h'⟩ := hall k
    rw [h'] at h; cases h; rfl
  obtain ⟨σ', hout, hlen⟩ := out_some _ Cau Sup hρ hall
  refine ⟨σ', hout, hlen, ?_⟩
  obtain ⟨Γ, P, 𝒞, C, hOS, hP, hRw, hC, hcov⟩ := hder hρ hall
  have hsat : ∀ i, ∀ c ∈ C, SatRel (OS _ Cau Sup hρ hall) (dlI _ Cau Sup hρ hall) (fun _ => True) c i := by
    intro i c hc
    obtain ⟨ℓ, α, p, ts, dl, nx, cl, V', ξ, hr1, hsec, hrok, heff, hvars, htrig⟩ := hcov c hc
    have hb := bridge_rule (hAr hρ hall)
      (fun j => (readback_enf_keeps S table hok hA hp hk hr Cau Sup hρ hall j).2) hrok
      (fun j => readback_rule_sat S table hok hA hp hk hr Cau Sup hρ hall j _ hr1 hsec) (fun _ => True) i
    intro w hw hΘ ht
    rw [← heff]
    exact hb w (fun y hy => hw y (hvars hy)) hΘ (htrig w i ht)
  have h0 := (rw_sound _ _ hOS hP hRw C hC ∅ (fun _ => True) (fun _ _ _ => Iff.rfl) hcl 0 Paper.Val.empty
    (fun y hy => by simp [hfv] at hy) trivial (hsat 0)).1 rfl
  exact (os_sat_out hout φ hn Paper.Val.empty 0).1 h0

end main

end EnfflashVerified
