/-
  Duties across time-points. The duties only grow along a run (`duties_mono`). A duty due at
  the time-point `m` (`next`) that a later time-point has is done at `m`, unless its excuse
  applies there (`tp_duty_done`).
-/
import Proof.EnfLimit

namespace EnfflashVerified.Trace
open Paper EnfflashCore EnfflashCore.Ext

variable {Voc : Vocabulary} (X : XProgram Voc) (Cau Sup : Set Voc.ℰ) {ρ : Trace Voc.toSignature}
  (hρ : ρ.length = ⊤)
  (hall : ∀ k, ∃ st σ, (enforcer X Cau Sup).run ρ k = some (some st, σ))

theorem saturate_Ω {last : Bool} {len : ℕ} {T : Tables Voc} {Ω : Duties Voc} {τ : ℕ} {D : Set (REv Voc)}
    {O : Set (Duty Voc)} {s' : XState Voc} {C N : Set (REv Voc)}
    (h : Ext.Saturate X last len T Ω τ D O = some (s', C, N)) : Ω ⊆ s'.Ω := by
  unfold Ext.Saturate at h
  simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
  obtain ⟨y, hy, hs', _⟩ := h
  rw [← hs']
  exact (Keep.runSections_grows X last len T τ D _ _ y hy).1

theorem Ω_grows (j : ℕ) : (tpAt X Cau Sup hρ hall j).1.Ω ⊆ (tpAt X Cau Sup hρ hall j).1.Ω' :=
  saturate_Ω X (sat_at X Cau Sup hρ hall j).1

/-- **The duties only grow along a run.** -/
theorem duties_mono {j m : ℕ} (h : j < m) :
    (tpAt X Cau Sup hρ hall j).1.Ω' ⊆ (tpAt X Cau Sup hρ hall m).1.Ω := by
  induction h with
  | refl => rw [duties_at X Cau Sup hρ hall j]
  | step _ ih =>
    rename_i m' _
    rw [duties_at X Cau Sup hρ hall m']
    exact ih.trans (Ω_grows X Cau Sup hρ hall m')

/-- **A duty due at the time-point `m` is done there**, unless its excuse applies. -/
theorem tp_duty_done {j m : ℕ} {o : Duty Voc} {k : DKind × ℕ} (ho : (o, k) ∈ (tpAt X Cau Sup hρ hall j).1.Ω')
    (hk : k = (.tp, m)) (hjm : j < m) :
    X.applies o.excuse (tablesAt X (tpAt X Cau Sup hρ hall m).1.T (tpAt X Cau Sup hρ hall m).1.τ) o.val ∨
      o.event ∈ Keep.done o.sign ((tpAt X Cau Sup hρ hall m).1.Ω', (tpAt X Cau Sup hρ hall m).1.C,
        (tpAt X Cau Sup hρ hall m).1.N) := by
  subst hk
  by_cases hx : X.applies o.excuse (tablesAt X (tpAt X Cau Sup hρ hall m).1.T (tpAt X Cau Sup hρ hall m).1.τ) o.val
  · exact .inl hx
  · right
    have hm := duties_mono X Cau Sup hρ hall hjm ho
    have hlen := (tabs_at X Cau Sup hρ hall m).2
    have hreq : o ∈ required X ⟨(tpAt X Cau Sup hρ hall m).1.T, (tpAt X Cau Sup hρ hall m).1.Ω⟩
        (tpAt X Cau Sup hρ hall m).1.τ (.tp, (tpAt X Cau Sup hρ hall m).1.len) := by
      rw [hlen]; exact ⟨hm, hx⟩
    have hO := (out_at X Cau Sup hρ hall m).2.1 hreq
    exact Keep.saturate_duties X _ _ _ _ _ _ _ (sat_at X Cau Sup hρ hall m).1 o hO

end EnfflashVerified.Trace
