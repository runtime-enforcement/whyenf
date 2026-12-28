/-
  The structure of the run and the output trace agree on the events that are neither lets nor
  fixed relations (`os_agree`), so formulas over such names hold on one iff on the other
  (`os_sat_out`, from `sat_agree`, Proof/Logic/Agree).
-/
import Proof.Bridge
import Proof.OutSat
import Proof.Logic.Agree

namespace EnfflashVerified.Trace
open Draft (Vocabulary Program Item Clause Interpretation Tables REv Eval Interp Col Sign DKind Term Val Label Formula Str
  WorkingSet evalList? Enforcer DB DBOf)
open EnfflashVerified.EfNew (Trace Seq runA proLoop proRange iter)
open EnfflashCore EnfflashCore.Ext

variable {Voc : Vocabulary} {X : XProgram Voc} {Cau Sup : Set Voc.ℰ} {ρ : Trace Voc.toSignature} {hρ : ρ.length = ⊤}
  {hall : ∀ k, ∃ st σ, runA (enforcer X Cau Sup) ρ k = some (some st, σ)}

/-- The events that are neither lets, fixed relations nor `_tp`. -/
def plainEvents (X : XProgram Voc) : Set Voc.ℰ :=
  {p | (∀ d ∈ defsOf X.prog, d.1 ≠ p) ∧ X.fixed p = ∅ ∧ ∀ n a, (p, a) ∉ X.outTp n}

/-- **The structure of the run has the events of the output trace.** -/
theorem os_agree {σ' : Trace Voc.toSignature} (h : (enforcer X Cau Sup).out ρ = some σ') (i : ℕ)
    (ev : Voc.ℰ × List Voc.𝔻) (he : ev.1 ∈ plainEvents X) :
    ev ∈ (OS X Cau Sup hρ hall).D i ↔ ev ∈ σ'.toStr.D i := by
  obtain ⟨⟨Din, -, hD, hout, hC⟩, _⟩ := out_at X Cau Sup hρ hall i
  obtain ⟨p, a⟩ := ev
  change a ∈ Mean.RI X _ _ _ _ i p ↔ ∃ ev ∈ σ'.D i, (p, a) = (ev.e, ev.args)
  unfold Mean.RI
  rw [xinterp_event X.prog _ he.1, out_D X Cau Sup hρ hall h i, hout]
  change (p, a) ∈ (DI X Cau Sup hρ hall i \ NI X Cau Sup hρ hall i) ∪ CI X Cau Sup hρ hall i ↔ _
  have hDI : DI X Cau Sup hρ hall i = raw '' Din ∪ fixedEvents X _ := hD
  have hfix : ∀ n, (p, a) ∉ fixedEvents X n := by
    rintro n (hf | hf)
    · have : a ∈ X.fixed p := hf; rw [he.2.1] at this; exact this
    · exact he.2.2 n _ hf
  rw [hDI]
  constructor
  · rintro (⟨⟨ev, hev, he'⟩ | h1, h2⟩ | h3)
    · refine ⟨ev, .inl ⟨hev, fun hn => h2 ?_⟩, he'.symm⟩
      rw [← he']; exact hn
    · exact absurd h1 (hfix _)
    · exact ⟨⟨p, a, (hC _ h3 (by simp)).2⟩, .inr h3, rfl⟩
  · rintro ⟨ev, hev, he'⟩
    rw [he']
    rcases hev with ⟨h1, h2⟩ | h3
    · exact .inl ⟨.inl ⟨ev, h1, rfl⟩, h2⟩
    · exact .inr h3

/-- **Formulas over plain events hold on the structure of the run iff on the output trace.** -/
theorem os_sat_out {σ' : Trace Voc.toSignature} (h : (enforcer X Cau Sup).out ρ = some σ')
    (φ : UFormula Voc) (hn : φ.names ⊆ plainEvents X) (v : Voc.𝕍 → Voc.𝔻) (i : ℕ) :
    φ.sat (OS X Cau Sup hρ hall) v i ↔ φ.sat σ'.toStr v i :=
  sat_agree φ _ _ (plainEvents X) (funext fun j => (out_τ X Cau Sup hρ hall h j).symm)
    (fun j ev he => os_agree h j ev he) hn v i

end EnfflashVerified.Trace
