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

/-- The free variables of the excuse of an effect. -/
def Logic.LEff.xfv {Voc : Paper.Vocabulary} : LEff Voc → Set Voc.𝕍
  | .now .. => ∅
  | .ev _ _ _ _ ξ | .nexts _ _ _ _ ξ => ξ.fv

/-- An effect holds alike under valuations that agree on its arguments and its excuse. -/
theorem holds_congr {Voc : Paper.Vocabulary} (S : Paper.Str Voc.toSignature) (dl : ℕ → ℕ) {w w' : Paper.Val Voc}
    (i : ℕ) (e : LEff Voc) (h : ∀ y, y ∈ Paper.Term.varsList e.args ∨ y ∈ e.xfv → w y = w' y) :
    e.Holds S dl w i ↔ e.Holds S dl w' i := by
  have hp : ∀ α p ts j, Paper.Term.varsList ts = Paper.Term.varsList e.args →
      (Signed α p ts S w j ↔ Signed α p ts S w' j) := by
    intro α p ts j hts
    have := Mean.sat_congr (.pred p ts) S w w' j fun y hy => h y (.inl (by
      simpa [UFormula.fv, hts] using hy))
    cases α
    · exact this
    · exact not_congr this
  have hx : ∀ (ξ : UFormula Voc) j, ξ.fv = e.xfv → (ξ.sat S w j ↔ ξ.sat S w' j) := fun ξ j hξ =>
    Mean.sat_congr ξ S w w' j fun y hy => h y (.inr (hξ ▸ hy))
  cases e with
  | now α p ts => exact hp α p ts i rfl
  | ev α b p ts ξ =>
    simp only [LEff.Holds]
    rw [hx ξ i rfl, hp α p ts _ rfl]
  | nexts α n p ts ξ =>
    simp only [LEff.Holds]
    rw [hx ξ i rfl, hp α p ts _ rfl]

section main
variable {R : Type} (S : Sem V) (table : ℕ → table.Table V R) {l : Efc.Core.Loaded}
  {prog : engine.Program V} {kinds : List (eval.Relation V R)} {ws : List (U32 × U64 × Option U64)} {tpv : ℕ → V}

/-- The structure `S'` agrees with the structure of the run on its times and on the events `E`. -/
def AgreesOS (X : Ext.XProgram S.voc) (Cau Sup : Set S.voc.ℰ) {ρ : Paper.Trace S.voc.toSignature}
    (hρ : ρ.length = ⊤) (hall : ∀ k, ∃ st σ, (enforcer X Cau Sup).run ρ k = some (some st, σ))
    (S' : Paper.Str S.voc.toSignature) (E : Set S.voc.ℰ) : Prop :=
  S'.τ = (OS X Cau Sup hρ hall).τ ∧
    ∀ i (ev : Paper.Event S.voc.toSignature), ev.e ∈ E → (ev ∈ S'.D i ↔ ev ∈ (OS X Cau Sup hρ hall).D i)

/-- The rules of the sections of `X` cover the clauses `C` on a run, read on `S'`: for each
    clause, a rule of a section on a plain event, whose clause the clause's trigger on `S'`
    implies on the structure of the run (unless the clause's effect holds already: the rule that
    causes an obligation does not fire if its let holds), whose effect, with an excuse read on
    `S'` for which `RuleOk` holds, gives the clause's effect, and what it does on the run holds
    on `S'`. -/
def Covered (X : Ext.XProgram S.voc) (Cau Sup : Set S.voc.ℰ) {ρ : Paper.Trace S.voc.toSignature}
    (hρ : ρ.length = ⊤) (hall : ∀ k, ∃ st σ, (enforcer X Cau Sup).run ρ k = some (some st, σ))
    (S' : Paper.Str S.voc.toSignature) (C : Set (LClause S.voc)) : Prop :=
  ∀ c ∈ C, ∃ (ℓ : Option Paper.Label) (α : Paper.Sign) (p : S.voc.ℰ) (ts : List (Paper.Term S.voc))
    (dl nx : Option ℕ) (cl : Paper.Clause S.voc) (V' : Set S.voc.𝕍) (ξ : UFormula S.voc),
    Paper.Item.rule ℓ α p ts dl nx cl ∈ X.prog.items ∧
    (∃ sec ∈ X.prog.sections, Paper.Item.rule ℓ α p ts dl nx cl ∈ sec.2) ∧ p ∈ plainEvents X ∧
    RuleOk X Cau Sup hρ hall (.rule ℓ α p ts dl nx cl) α p ts dl nx cl V' ξ S' ∧
    (∀ m w, Signed α p ts (OS X Cau Sup hρ hall) w m → Signed α p ts S' w m) ∧
    ∀ w i, w.Covers c.vars → c.trig.sat S' w i →
      c.eff.Holds S' (dlI X Cau Sup hρ hall) w i ∨ ∃ w' : Paper.Val S.voc,
        ((ruleClause α p ts dl nx cl ξ).eff.Holds S' (dlI X Cau Sup hρ hall) w' i →
          c.eff.Holds S' (dlI X Cau Sup hρ hall) w i) ∧
        w'.Covers V' ∧ (Mean.clauseF cl).sat (OS X Cau Sup hρ hall) w' i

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
      ∃ (S' : Paper.Str S.voc.toSignature) (E : Set S.voc.ℰ) (Γ : Set (Obl S.voc))
        (P : Paper.Str S.voc.toSignature → Prop) (𝒞 : CSet S.voc) (C : Set (LClause S.voc)),
        AgreesOS S _ Cau Sup hρ hall S' E ∧ φ.names ⊆ E ∧ OblSem S' Γ ∧ P S' ∧ Rw Γ P .C φ 𝒞 ∧ C ∈ 𝒞 ∧
        Covered S _ Cau Sup hρ hall S' C) :
    SoundEnforcer (readback S l prog kinds ws tpv) Cau Sup Adm φ := by
  intro hfv ρ hρ _
  have hall := readback_never_fails S table hok hA hp hk stable hflow O hstab hι hcs (tpv := tpv) (ws := ws) hρ
  refine ⟨fun k st h => ?_, ?_⟩
  · obtain ⟨st', σ, h'⟩ := hall k
    rw [h'] at h; cases h; rfl
  obtain ⟨σ', hout, hlen⟩ := out_some _ Cau Sup hρ hall
  refine ⟨σ', hout, hlen, ?_⟩
  obtain ⟨S', E, Γ, P, 𝒞, C, ⟨hτ, hD⟩, hnE, hOS, hP, hRw, hC, hcov⟩ := hder hρ hall
  have hsat : ∀ i, ∀ c ∈ C, SatRel S' (dlI _ Cau Sup hρ hall) (fun _ => True) c i := by
    intro i c hc
    obtain ⟨ℓ, α, p, ts, dl, nx, cl, V', ξ, hr1, hsec, -, hrok, hsig, htrig⟩ := hcov c hc
    have hb := bridge_rule (hAr hρ hall)
      (fun j => (readback_enf_keeps S table hok hA hp hk hr Cau Sup hρ hall j).2) hrok hτ hsig
      (fun j => readback_rule_sat S table hok hA hp hk hr Cau Sup hρ hall j _ hr1 hsec) (fun _ => True) i
    intro w hw hΘ ht
    rcases htrig w i hw ht with hd | ⟨w', htr, hcw', hs'⟩
    · exact hd
    exact htr (hb w' hcw' trivial hs')
  have h0 := (rw_sound _ _ hOS hP hRw C hC ∅ (fun _ => True) (fun _ _ _ => Iff.rfl) hcl 0 Paper.Val.empty
    (fun y hy => by simp [hfv] at hy) trivial (hsat 0)).1 rfl
  have h1 := (sat_agree φ S' (OS _ Cau Sup hρ hall) E hτ hD hnE Paper.Val.empty 0).1 h0
  exact (os_sat_out hout φ hn Paper.Val.empty 0).1 h1

/-- **`readback_sound` with let atoms**: the derivation may be for a closed formula `φ'` (the
    main formula, whose let atoms the structure `S'` reads), enforced at every time-point, if `φ'`
    at every time-point of `S'` gives `φ` at `0` (C4: the lets' meanings, the normal forms, and the
    `□` that `lformula` takes off the formula). -/
theorem readback_sound_lets (hr : Efc.Check.ruleOk l = true) (Adm : Paper.Trace S.voc.toSignature → Prop)
    (φ : UFormula S.voc)
    (hn : φ.names ⊆ plainEvents (readback S l prog kinds ws tpv))
    (hAr : ∀ {ρ : Paper.Trace S.voc.toSignature} (hρ : ρ.length = ⊤)
      (hall : ∀ k, ∃ st σ, (enforcer (readback S l prog kinds ws tpv) Cau Sup).run ρ k = some (some st, σ)),
      Mean.Arity (readback S l prog kinds ws tpv) (τI _ Cau Sup hρ hall) (DI _ Cau Sup hρ hall)
        (CI _ Cau Sup hρ hall) (NI _ Cau Sup hρ hall))
    (hder : ∀ {ρ : Paper.Trace S.voc.toSignature} (hρ : ρ.length = ⊤)
      (hall : ∀ k, ∃ st σ, (enforcer (readback S l prog kinds ws tpv) Cau Sup).run ρ k = some (some st, σ)),
      ∃ (φ' : UFormula S.voc) (S' : Paper.Str S.voc.toSignature) (E : Set S.voc.ℰ) (Γ : Set (Obl S.voc))
        (P : Paper.Str S.voc.toSignature → Prop) (𝒞 : CSet S.voc) (C : Set (LClause S.voc)),
        Clean φ' ∅ ∧ φ'.fv = ∅ ∧ ((∀ i, φ'.sat S' Paper.Val.empty i) → φ.sat S' Paper.Val.empty 0) ∧
        AgreesOS S _ Cau Sup hρ hall S' E ∧ φ.names ⊆ E ∧ OblSem S' Γ ∧ P S' ∧ Rw Γ P .C φ' 𝒞 ∧ C ∈ 𝒞 ∧
        Covered S _ Cau Sup hρ hall S' C) :
    SoundEnforcer (readback S l prog kinds ws tpv) Cau Sup Adm φ := by
  intro hfv ρ hρ _
  have hall := readback_never_fails S table hok hA hp hk stable hflow O hstab hι hcs (tpv := tpv) (ws := ws) hρ
  refine ⟨fun k st h => ?_, ?_⟩
  · obtain ⟨st', σ, h'⟩ := hall k
    rw [h'] at h; cases h; rfl
  obtain ⟨σ', hout, hlen⟩ := out_some _ Cau Sup hρ hall
  refine ⟨σ', hout, hlen, ?_⟩
  obtain ⟨φ', S', E, Γ, P, 𝒞, C, hcl', hfv', htr, ⟨hτ, hD⟩, hnE, hOS, hP, hRw, hC, hcov⟩ := hder hρ hall
  have hsat : ∀ i, ∀ c ∈ C, SatRel S' (dlI _ Cau Sup hρ hall) (fun _ => True) c i := by
    intro i c hc
    obtain ⟨ℓ, α, p, ts, dl, nx, cl, V', ξ, hr1, hsec, -, hrok, hsig, htrig⟩ := hcov c hc
    have hb := bridge_rule (hAr hρ hall)
      (fun j => (readback_enf_keeps S table hok hA hp hk hr Cau Sup hρ hall j).2) hrok hτ hsig
      (fun j => readback_rule_sat S table hok hA hp hk hr Cau Sup hρ hall j _ hr1 hsec) (fun _ => True) i
    intro w hw hΘ ht
    rcases htrig w i hw ht with hd | ⟨w', htr, hcw', hs'⟩
    · exact hd
    exact htr (hb w' hcw' trivial hs')
  have h0 : ∀ i, φ'.sat S' Paper.Val.empty i := fun i =>
    (rw_sound _ _ hOS hP hRw C hC ∅ (fun _ => True) (fun _ _ _ => Iff.rfl) hcl' i Paper.Val.empty
      (fun y hy => by simp [hfv'] at hy) trivial (hsat i)).1 rfl
  have h1 := (sat_agree φ S' (OS _ Cau Sup hρ hall) E hτ hD hnE Paper.Val.empty 0).1 (htr h0)
  exact (os_sat_out hout φ hn Paper.Val.empty 0).1 h1

end main

end EnfflashVerified
