/-
  The events done at a time-point are those of the output trace: an event caused at `j` is in
  the output database `j`, one suppressed is not (`done_sat`). The output trace has the times
  of the time-points (`out_τ`).
-/
import Proof.RuleSat

namespace EnfflashVerified.Trace
open Paper EnfflashCore EnfflashCore.Ext

variable {Voc : Vocabulary} (X : XProgram Voc) (Cau Sup : Set Voc.ℰ) {ρ : Trace Voc.toSignature}
  (hρ : ρ.length = ⊤)
  (hall : ∀ k, ∃ st σ, (enforcer X Cau Sup).run ρ k = some (some st, σ))

theorem out_D {σ' : Trace Voc.toSignature} (h : (enforcer X Cau Sup).out ρ = some σ') (j : ℕ) :
    σ'.D j = (tpAt X Cau Sup hρ hall j).2 := by
  simp [Trace.D, out_at_get X Cau Sup hρ hall h j]

theorem out_τ {σ' : Trace Voc.toSignature} (h : (enforcer X Cau Sup).out ρ = some σ') (j : ℕ) :
    σ'.τ j = τI X Cau Sup hρ hall j := by
  simp [Trace.τ, out_at_get X Cau Sup hρ hall h j, τI]

include hρ hall in
/-- **A name that is not in the input and not causable has no event in the output.** -/
theorem out_free {σ' : Trace Voc.toSignature} (h : (enforcer X Cau Sup).out ρ = some σ') {e : Voc.ℰ}
    (hin : ∀ k, ∀ ev ∈ ρ.D k, ev.e ≠ e) (hcau : e ∉ Cau) (j : ℕ) :
    ∀ ev ∈ σ'.D j, ev.e ≠ e := by
  intro ev hev he
  obtain ⟨⟨Din, hDin, -, hout, hC⟩, _⟩ := out_at X Cau Sup hρ hall j
  rw [out_D X Cau Sup hρ hall h j, hout] at hev
  rcases hev with ⟨hev, -⟩ | hev
  · obtain ⟨k, hk⟩ := hDin hev
    exact hin k ev hk he
  · exact hcau (he ▸ (hC _ hev).1)

/-- **The events done are those of the output trace**: caused, the event is in the output
    database; suppressed, it is not, if nothing is both caused and suppressed. -/
theorem done_sat {σ' : Trace Voc.toSignature} (h : (enforcer X Cau Sup).out ρ = some σ') (j : ℕ)
    (hcons : ∀ e ∈ NI X Cau Sup hρ hall j, e ∉ CI X Cau Sup hρ hall j)
    {α : Sign} {p : Voc.ℰ} {a : List Voc.𝔻} (hd : (p, a) ∈ doneAt X Cau Sup hρ hall j α)
    (har : α = .plus → a.length = Voc.ι p) {v : Val Voc} {ts : List (Term Voc)}
    (hts : Term.evalList v ts = some a) :
    (α = .plus → (UFormula.pred p ts).sat σ'.toStr v j) ∧
      (α = .minus → ¬ (UFormula.pred p ts).sat σ'.toStr v j) := by
  obtain ⟨⟨Din, -, _, hout, -⟩, _⟩ := out_at X Cau Sup hρ hall j
  have hD := out_D X Cau Sup hρ hall h j
  refine ⟨fun hα => ?_, fun hα => ?_⟩
  · subst hα
    refine ⟨a, hts, ⟨p, a, har rfl⟩, ?_, rfl, rfl⟩
    show _ ∈ σ'.D j
    rw [hD, hout]
    exact .inr hd
  · subst hα
    rintro ⟨ds, hds, ev, hev, he, ha⟩
    rw [hts] at hds; cases hds
    change ev ∈ σ'.D j at hev
    rw [hD, hout] at hev
    have hN : (ev.e, ev.args) ∈ NI X Cau Sup hρ hall j := by rw [he, ha]; exact hd
    rcases hev with ⟨_, hn⟩ | hc
    · exact hn hN
    · exact hcons _ hN hc

end EnfflashVerified.Trace
