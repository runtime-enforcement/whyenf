/-
  **The end theorem with the front end**: `readback_sound_chain` with its normal-form premise
  discharged by `front_sound`. The formula enforced is the typed formula given to
  `lformulaChecked` (variables numbered by name); the run's derivation is asked for the formula
  and the lets that `lformulaChecked` returns.
-/
import Proof.Final
import Proof.Front.CleanLets
import Proof.Front.Pols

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
    {N : Names String V} {m : Bool} {f : Efc.TyFormula}
    (hvar : VarInj N {x | x ∈ (Efc.frontNames false m f).1}) (hfl : ∀ a b : Float, a.toBits = b.toBits → a = b) (hev : EvInj N {e | e ∈ (Efc.frontNames false m f).2}) {lf : Efc.LFormula Efc.TVar} (hlf : Efc.lformulaChecked false m f = .ok lf)
    {φ : UFormula S.voc} (hφ : formula (liftN N) f = some φ)
    (harl : ∀ d ∈ lf.lets, d.enftype = none → S.voc.ι (N.ev d.name) = d.args.length)
    (LN : Set S.voc.ℰ)
    (hn : ∀ e ∈ φ.names, e ∉ LN → e ∈ plainEvents (readback S l prog kinds ws tpv))
    (hLN : ∀ e ∈ LN, e ∉ Cau)
    (hAdm : ∀ ρ, Adm ρ → ∀ k, ∀ ev ∈ ρ.D k, ev.e ∉ LN)
    (hAr : ∀ {ρ : Paper.Trace S.voc.toSignature} (hρ : ρ.length = ⊤) (hadm : Adm ρ)
      (hall : ∀ k, ∃ st σ, (enforcer (readback S l prog kinds ws tpv) Cau Sup).run ρ k = some (some st, σ)),
      Mean.Arity (readback S l prog kinds ws tpv) (τI _ Cau Sup hρ hall) (DI _ Cau Sup hρ hall)
        (CI _ Cau Sup hρ hall) (NI _ Cau Sup hρ hall))
    (hder : ∀ (L : List (LetB S.voc)) (φ' : UFormula S.voc), letsB (liftN N) lf.lets = some L →
      formula (liftN N) lf.formula = some φ' →
      ∀ {ρ : Paper.Trace S.voc.toSignature} (hρ : ρ.length = ⊤) (hadm : Adm ρ)
      (hall : ∀ k, ∃ st σ, (enforcer (readback S l prog kinds ws tpv) Cau Sup).run ρ k = some (some st, σ)),
      ∃ (S' : Paper.Str S.voc.toSignature) (E : Set S.voc.ℰ) (Γ : Set (Obl S.voc))
        (P : Paper.Str S.voc.toSignature → Prop) (𝒞 : CSet S.voc) (C : Set (LClause S.voc))
        (Pl : S.voc.ℰ → Pol),
        AgreesOS S _ Cau Sup hρ hall S' E ∧ (∀ e ∈ φ.names, e ∉ LN → e ∈ E) ∧ OblSem S' Γ ∧ P S' ∧
        Rw Γ P .C φ' 𝒞 ∧ C ∈ 𝒞 ∧ Covered S _ Cau Sup hρ hall S' C ∧
        ChainOk S' Pl L ∧ OccP Pl true φ' ∧ (∀ x ∈ L.map (·.1), x ∈ LN) ∧
        (∀ e ∈ LN, e ∉ L.map (·.1) → Pl e = .absent)) :
    SoundEnforcer (readback S l prog kinds ws tpv) Cau Sup Adm φ := by
  obtain ⟨L, φ', hL, hφ', hfv', hnf⟩ := front_sound hvar hfl hev hlf hφ harl
  refine readback_sound_chain S table hok hA hp hk stable hflow O hstab hι hcs hr Adm φ LN hn hLN hAdm hAr ?_
  intro ρ hρ hadm hall
  have hcl := (front_clean hvar hlf hL hφ').1
  obtain ⟨S', E, Γ, P, 𝒞, C, Pl, hOS, hnE, hob, hP, hRw, hC, hcov, hch, hocc, hLL, hPl⟩ :=
    hder L φ' hL hφ' hρ hadm hall
  refine ⟨φ', S', E, Γ, P, 𝒞, C, Pl, L, hcl, hfv', hOS, hnE, hob, hP, hRw, hC, hcov, hch, hocc, hLL, hPl,
    fun σ0 hno hall' => hnf σ0 (fun j ev hev he => hno j ev hev (hLL _ ?_)) hall'⟩
  simpa [lnames] using he

/-- **The program read back is a sound enforcer of the formula given to `lformulaChecked`**, when
    `compileFront` accepted the enforcement result `tnf` of its output `lf`, the lets' names are
    kept out of the input, and on every run the rules cover an alternative that `Rw` derives for
    `lf`'s formula and each let means what its polarities in `letPols` ask. -/
theorem readback_sound_compiled (hr : Efc.Check.ruleOk l = true) (Adm : Paper.Trace S.voc.toSignature → Prop)
    {N : Names String V} {m : Bool} {f : Efc.TyFormula} {tnf : Efc.Enf.TNFormula}
    (hvar : VarInj N {x | x ∈ (Efc.frontNames false m f).1}) (hfl : ∀ a b : Float, a.toBits = b.toBits → a = b)
    (hev : EvInj N {e | e ∈ (Efc.frontNames false m f).2 ∨ e ∈ (Efc.EF.letPols tnf).map (·.1)})
    {lf : Efc.LFormula Efc.TVar} (hlf : Efc.lformulaChecked false m f = .ok lf)
    {sg : Efc.Sig} {py : Option String} {pg : Efc.EF.Program}
    (hcf : Efc.EF.compileFront sg py lf tnf = .ok pg)
    {φ : UFormula S.voc} (hφ : formula (liftN N) f = some φ)
    (harl : ∀ d ∈ lf.lets, d.enftype = none → S.voc.ι (N.ev d.name) = d.args.length)
    (hn : ∀ e ∈ φ.names, (∀ d ∈ lf.lets, N.ev d.name ≠ e) → e ∈ plainEvents (readback S l prog kinds ws tpv))
    (hLN : ∀ d ∈ lf.lets, N.ev d.name ∉ Cau)
    (hAdm : ∀ ρ, Adm ρ → ∀ k, ∀ ev ∈ ρ.D k, ∀ d ∈ lf.lets, ev.e ≠ N.ev d.name)
    (hAr : ∀ {ρ : Paper.Trace S.voc.toSignature} (hρ : ρ.length = ⊤) (hadm : Adm ρ)
      (hall : ∀ k, ∃ st σ, (enforcer (readback S l prog kinds ws tpv) Cau Sup).run ρ k = some (some st, σ)),
      Mean.Arity (readback S l prog kinds ws tpv) (τI _ Cau Sup hρ hall) (DI _ Cau Sup hρ hall)
        (CI _ Cau Sup hρ hall) (NI _ Cau Sup hρ hall))
    (hder : ∀ (φ' : UFormula S.voc), formula (liftN N) lf.formula = some φ' →
      ∀ {ρ : Paper.Trace S.voc.toSignature} (hρ : ρ.length = ⊤) (hadm : Adm ρ)
      (hall : ∀ k, ∃ st σ, (enforcer (readback S l prog kinds ws tpv) Cau Sup).run ρ k = some (some st, σ)),
      ∃ (S' : Paper.Str S.voc.toSignature) (E : Set S.voc.ℰ) (Γ : Set (Obl S.voc))
        (P : Paper.Str S.voc.toSignature → Prop) (𝒞 : CSet S.voc) (C : Set (LClause S.voc)),
        AgreesOS S _ Cau Sup hρ hall S' E ∧ (∀ e ∈ φ.names, (∀ d ∈ lf.lets, N.ev d.name ≠ e) → e ∈ E) ∧
        OblSem S' Γ ∧ P S' ∧ Rw Γ P .C φ' 𝒞 ∧ C ∈ 𝒞 ∧ Covered S _ Cau Sup hρ hall S' C ∧
        ∀ d ∈ lf.lets, ∀ B, formula (liftN N) d.body = some B →
          ((d.name, true) ∈ Efc.EF.letPols tnf →
            LetMeansFor S' .minus (N.ev d.name) (d.args.map ((liftN N).var ·.1)) B) ∧
          ((d.name, false) ∈ Efc.EF.letPols tnf →
            LetMeansFor S' .plus (N.ev d.name) (d.args.map ((liftN N).var ·.1)) B)) :
    SoundEnforcer (readback S l prog kinds ws tpv) Cau Sup Adm φ := by
  obtain ⟨-, -, -, hout⟩ := lformulaChecked_eq hlf
  obtain ⟨-, hpf, -, -⟩ := compileFront_spec hcf
  simp only [Efc.frontOutOk, Bool.and_eq_true] at hout
  obtain ⟨⟨⟨⟨-, hpl⟩, hbp⟩, -⟩, hfv⟩ := hout
  simp only [Efc.EF.polsFrontOk, Bool.and_eq_true, decide_eq_true_eq] at hpf
  obtain ⟨⟨⟨hmain, hsc⟩, hnd⟩, hcl⟩ := hpf
  set LN : Set S.voc.ℰ := {e | ∃ d ∈ lf.lets, N.ev d.name = e}
  refine readback_sound_front S table hok hA hp hk stable hflow O hstab hι hcs hr Adm hvar hfl
    (hev.mono fun e he => .inl he) hlf hφ harl LN
    (fun e he hne => hn e he fun d hd hde => hne ⟨d, hd, hde⟩)
    (fun e ⟨d, hd, hde⟩ => hde ▸ hLN d hd)
    (fun ρ hρ k ev hev' ⟨d, hd, hde⟩ => hAdm ρ hρ k ev hev' d hd hde.symm) hAr ?_
  intro L φ' hL hφ' ρ hρ hadm hall
  obtain ⟨S', E, Γ, P, 𝒞, C, hOS, hnE, hob, hP, hRw, hC, hcov, hmean⟩ := hder φ' hφ' hρ hadm hall
  refine ⟨S', E, Γ, P, 𝒞, C, polOf N (Efc.EF.letPols tnf), hOS,
    fun e he hne => hnE e he fun d hd hde => hne ⟨d, hd, hde⟩, hob, hP, hRw, hC, hcov,
    chain_of hev (fun p hp => .inr (List.mem_map_of_mem hp)) S'
      (fun d hd => .inl ((frontNames_lf hlf).2.2 d hd)) hL hsc hnd (fun d hd => by simpa using List.all_eq_true.1 hbp d hd)
      (fun d hd => List.all_eq_true.1 hfv d hd) (fun d hd => List.all_eq_true.1 hcl d hd) hmean,
    occ_main hmain hpl hφ', fun x hx => ?_, fun e ⟨d, hd, hde⟩ hne => absurd ?_ hne⟩
  · rw [letsB_names hL, List.mem_map] at hx
    obtain ⟨d, hd, rfl⟩ := hx
    exact ⟨d, hd, rfl⟩
  · rw [letsB_names hL, List.mem_map]
    exact ⟨d, hd, hde⟩

end main

end EnfflashVerified
