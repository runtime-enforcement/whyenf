/-
  **The end theorem with the front end**: `readback_sound_chain` with its normal-form premise
  discharged by `front_sound`. The formula enforced is the typed formula given to
  `lformulaChecked` (variables numbered by name); the run's derivation is asked for the formula
  and the lets that `lformulaChecked` returns.
-/
import Proof.Final
import Proof.Front.CleanLets

namespace EnfflashVerified
open Aeneas Aeneas.Std enfflash_core enfflash_core.eval enfflash_core.engine EnfflashCore Trace Logic Front

section main
variable {R : Type} (S : Sem V) (table : ℕ → table.Table V R) {l : Efc.Core.Loaded}
  {prog : engine.Program V} {kinds : List (eval.Relation V R)} {ws : List (U32 × U64 × Option U64)} {tpv : ℕ → V}

variable (hok : Efc.Check.ok l = true) (hA : AggArity S l)
  (hp : liftProgram l.prog = some prog) (hk : liftRels table l.rels = some kinds)
  (stable : ℕ → Bool) (hflow : Efc.Check.flowOk l stable = true)
  (O : Paper.StabOrder S.voc) (hstab : ∀ f ∈ stabOf stable, Paper.Stable O f)
  (hι : Typed S l) {Cau Sup : Set U32} (hcs : CauSup l Cau Sup)
include hok hA hp hk hflow hstab hι hcs

/-- **The program read back is a sound enforcer of the formula given to `lformulaChecked`**, if
    on every run the rules cover an alternative that `Rw` derives for the formula `φ'` it returns,
    the lets `L` it returns satisfy `ChainOk` with polarities `Pl` under which `φ'` occurs
    positively, and their names are kept out of the input (`LN`). `Clean` comes from the compiler's
    check (`front_clean`). -/
theorem readback_sound_front (hr : Efc.Check.ruleOk l = true) (Adm : Paper.Trace S.voc.toSignature → Prop)
    {N : Names String V} (hvar : Function.Injective N.var) (hev : Function.Injective N.ev) {m : Bool}
    {f : Efc.TyFormula} {lf : Efc.LFormula Efc.TVar} (hlf : Efc.lformulaChecked false m f = .ok lf)
    {φ : UFormula S.voc} (hφ : formula (liftN N) f = some φ)
    (harl : ∀ d ∈ lf.lets, d.enftype = none → S.voc.ι (N.ev d.name) = d.args.length)
    (LN : Set S.voc.ℰ)
    (hn : ∀ e ∈ φ.names, e ∉ LN → e ∈ plainEvents (readback S l prog kinds ws tpv))
    (hLN : ∀ e ∈ LN, e ∉ Cau)
    (hAdm : ∀ ρ, Adm ρ → ∀ k, ∀ ev ∈ ρ.D k, ev.e ∉ LN)
    (hAr : ∀ {ρ : Paper.Trace S.voc.toSignature} (hρ : ρ.length = ⊤)
      (hall : ∀ k, ∃ st σ, (enforcer (readback S l prog kinds ws tpv) Cau Sup).run ρ k = some (some st, σ)),
      Mean.Arity (readback S l prog kinds ws tpv) (τI _ Cau Sup hρ hall) (DI _ Cau Sup hρ hall)
        (CI _ Cau Sup hρ hall) (NI _ Cau Sup hρ hall))
    (hder : ∀ (L : List (LetB S.voc)) (φ' : UFormula S.voc), letsB (liftN N) lf.lets = some L →
      formula (liftN N) lf.formula = some φ' →
      ∀ {ρ : Paper.Trace S.voc.toSignature} (hρ : ρ.length = ⊤)
      (hall : ∀ k, ∃ st σ, (enforcer (readback S l prog kinds ws tpv) Cau Sup).run ρ k = some (some st, σ)),
      ∃ (S' : Paper.Str S.voc.toSignature) (E : Set S.voc.ℰ) (Γ : Set (Obl S.voc))
        (P : Paper.Str S.voc.toSignature → Prop) (𝒞 : CSet S.voc) (C : Set (LClause S.voc))
        (Pl : S.voc.ℰ → Pol),
        AgreesOS S _ Cau Sup hρ hall S' E ∧ (∀ e ∈ φ.names, e ∉ LN → e ∈ E) ∧ OblSem S' Γ ∧ P S' ∧
        Rw Γ P .C φ' 𝒞 ∧ C ∈ 𝒞 ∧ Covered S _ Cau Sup hρ hall S' C ∧
        ChainOk S' Pl L ∧ OccP Pl true φ' ∧ (∀ x ∈ L.map (·.1), x ∈ LN) ∧
        (∀ e ∈ LN, e ∉ L.map (·.1) → Pl e = .absent)) :
    SoundEnforcer (readback S l prog kinds ws tpv) Cau Sup Adm φ := by
  obtain ⟨L, φ', hL, hφ', hfv', hnf⟩ := front_sound hvar hev hlf hφ harl
  refine readback_sound_chain S table hok hA hp hk stable hflow O hstab hι hcs hr Adm φ LN hn hLN hAdm hAr ?_
  intro ρ hρ hall
  have hcl := (front_clean hvar hlf hL hφ').1
  obtain ⟨S', E, Γ, P, 𝒞, C, Pl, hOS, hnE, hob, hP, hRw, hC, hcov, hch, hocc, hLL, hPl⟩ :=
    hder L φ' hL hφ' hρ hall
  refine ⟨φ', S', E, Γ, P, 𝒞, C, Pl, L, hcl, hfv', hOS, hnE, hob, hP, hRw, hC, hcov, hch, hocc, hLL, hPl,
    fun σ0 hno hall' => hnf σ0 (fun j ev hev he => hno j ev hev (hLL _ ?_)) hall'⟩
  simpa [lnames] using he

end main

end EnfflashVerified
