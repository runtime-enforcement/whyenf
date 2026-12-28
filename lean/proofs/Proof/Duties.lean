/-
  Duties across time-points. The duties only grow along a run (`duties_mono`). A duty due at
  the time-point `m` (`next`) that a later time-point has is done at `m`, unless its excuse
  applies there (`tp_duty_done`). A duty due at the time `t` (`delay`) is excused at `t`, or
  done at a time-point at `t` that comes right after all those before `t` (`ts_duty_done`).
-/
import Proof.EnfLimit

namespace EnfflashVerified.Trace
open Draft (Vocabulary Program Item Clause Interpretation Tables REv Eval Interp rows window Col Sign SecKind DKind Term Atom Filter Val EGuard EGuards GArg Label Formula Str
  WorkingSet evalList? Enforcer DB DBOf InDB shown Event repeatUntilUnchanged)
open EnfflashVerified.EfNew (Trace Seq runA proLoop proRange iter)
open EnfflashCore EnfflashCore.Ext

variable {Voc : Vocabulary} (X : XProgram Voc) (Cau Sup : Set Voc.ℰ) {ρ : Trace Voc.toSignature}
  (hρ : ρ.length = ⊤)
  (hall : ∀ k, ∃ st σ, runA (enforcer X Cau Sup) ρ k = some (some st, σ))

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

include hρ in
theorem inf_progress (t : ℕ) : ∃ k, t < ρ.τ k := by
  obtain ⟨i, p, hp, ht⟩ := ρ.progress hρ t
  exact ⟨i, by simpa [Trace.τ, hp] using ht⟩

include hρ in
theorem ρτ_mono : Monotone ρ.τ := monotone_nat_of_le_succ (inf_mono hρ)

theorem W_len_succ (k : ℕ) :
    (W X Cau Sup hρ hall k).1.2.1.length < (W X Cau Sup hρ hall (k + 1)).1.2.1.length := by
  obtain ⟨x, ext, h, -⟩ := W_succ X Cau Sup hρ hall k
  rw [h]; simp

/-- The time-point that the input `k` starts is at its time. -/
theorem tp_start (k : ℕ) : τI X Cau Sup hρ hall (W X Cau Sup hρ hall k).1.2.1.length = ρ.τ k := by
  obtain ⟨x, ext, h, hx, -⟩ := W_succ X Cau Sup hρ hall k
  have hl := W_len_succ X Cau Sup hρ hall k
  have h2 : (W X Cau Sup hρ hall (k + 1)).1.2.1[(W X Cau Sup hρ hall k).1.2.1.length]? = some x := by
    rw [h]; simp
  rw [List.getElem?_eq_getElem hl, W_get X Cau Sup hρ hall hl] at h2
  unfold τI; rw [Option.some.inj h2, hx]

theorem τI_zero : τI X Cau Sup hρ hall 0 = ρ.τ 0 := by
  have := tp_start X Cau Sup hρ hall 0
  have h0 : (W X Cau Sup hρ hall 0).1.2.1.length = 0 := rfl
  rwa [h0] at this

/-- **A duty due at the time `t` is excused at `t`, or done at a time-point at `t`**: the
    time-point `n` comes after all time-points before `t` and before all after it. -/
theorem ts_duty_done {j t : ℕ} {o : Duty Voc} (ho : (o, (.ts, t)) ∈ (tpAt X Cau Sup hρ hall j).1.Ω')
    (hjt : τI X Cau Sup hρ hall j ≤ t) (hlast : τI X Cau Sup hρ hall j = t → (tpAt X Cau Sup hρ hall j).1.last = false) :
    ∃ n, j < n ∧ (∀ i < n, τI X Cau Sup hρ hall i ≤ t) ∧
      (∀ i, n ≤ i → t < τI X Cau Sup hρ hall i ∨
        (i = n ∧ (tpAt X Cau Sup hρ hall n).1.last = true ∧ τI X Cau Sup hρ hall n = t)) ∧
      (X.applies o.excuse (tablesAt X (tpAt X Cau Sup hρ hall n).1.T t) o.val ∨
        ((tpAt X Cau Sup hρ hall n).1.last = true ∧ τI X Cau Sup hρ hall n = t ∧
          o.event ∈ Keep.done o.sign ((tpAt X Cau Sup hρ hall n).1.Ω', (tpAt X Cau Sup hρ hall n).1.C,
            (tpAt X Cau Sup hρ hall n).1.N))) := by
  obtain ⟨k0, hk0⟩ := inf_progress hρ t
  have hk : t < ρ.τ (max k0 j) := hk0.trans_le (ρτ_mono hρ (le_max_left _ _))
  obtain ⟨_, _, hL, hcov, _⟩ := (W X Cau Sup hρ hall (max k0 j + 1)).2
  have h0 : ρ.τ 0 ≤ t := by
    have := τI_mono X Cau Sup hρ hall (Nat.zero_le j)
    rw [τI_zero] at this; omega
  obtain ⟨n, hn⟩ := hcov t h0 (hk.trans_le (inf_mono hρ _))
  obtain ⟨_, hcase, hbefore, hafter⟩ := hL _ hn
  have hm := tp_start X Cau Sup hρ hall (max k0 j)
  have hmL := W_len_succ X Cau Sup hρ hall (max k0 j)
  have hget : ∀ i (hi : i < (W X Cau Sup hρ hall (max k0 j + 1)).1.2.1.length),
      (W X Cau Sup hρ hall (max k0 j + 1)).1.2.1[i]? = some (tpAt X Cau Sup hρ hall i) := by
    intro i hi; rw [List.getElem?_eq_getElem hi, W_get X Cau Sup hρ hall hi]
  have hnL : n < (W X Cau Sup hρ hall (max k0 j + 1)).1.2.1.length := by
    by_contra hc
    have := hbefore _ _ (hget _ hmL) (by omega)
    unfold τI at hm; omega
  have hjL : j < (W X Cau Sup hρ hall (max k0 j + 1)).1.2.1.length :=
    lt_of_lt_of_le (by omega) (W_len X Cau Sup hρ hall _)
  have hjn : j < n := by
    by_contra hc
    rcases hafter j _ (hget j hjL) (by omega) with h | ⟨_, hl, h⟩
    · unfold τI at hjt; simp only at h; omega
    · have := hlast (by unfold τI; simpa using h)
      rw [this] at hl; cases hl
  refine ⟨n, hjn, fun i hi => hbefore i _ (hget i (by omega)) hi, fun i hi => ?_, ?_⟩
  · by_cases hiL : i < (W X Cau Sup hρ hall (max k0 j + 1)).1.2.1.length
    · rcases hafter i _ (hget i hiL) hi with h | ⟨rfl, h1, h2⟩
      · exact .inl h
      · exact .inr ⟨rfl, h1, h2⟩
    · left
      have := τI_mono X Cau Sup hρ hall
        (show (W X Cau Sup hρ hall (max k0 j)).1.2.1.length ≤ i by omega)
      omega
  · have hΩ := duties_mono X Cau Sup hρ hall hjn ho
    by_cases hx : X.applies o.excuse (tablesAt X (tpAt X Cau Sup hρ hall n).1.T t) o.val
    · exact .inl hx
    · right
      rcases hcase with ⟨p, hp, hl, hτ⟩ | hr
      · rw [hget n hnL] at hp
        cases hp
        refine ⟨hl, hτ, ?_⟩
        have hreq : o ∈ required X ⟨(tpAt X Cau Sup hρ hall n).1.T, (tpAt X Cau Sup hρ hall n).1.Ω⟩
            (tpAt X Cau Sup hρ hall n).1.τ (.ts, (tpAt X Cau Sup hρ hall n).1.τ) := by
          rw [hτ]; exact ⟨hΩ, hx⟩
        exact Keep.saturate_duties X _ _ _ _ _ _ _ (sat_at X Cau Sup hρ hall n).1 o
          ((out_at X Cau Sup hρ hall n).2.2 hl hreq)
      · simp only [stateAt, hget n hnL] at hr
        have : o ∈ required X ⟨(tpAt X Cau Sup hρ hall n).1.T, (tpAt X Cau Sup hρ hall n).1.Ω⟩ t (.ts, t) :=
          ⟨hΩ, hx⟩
        rw [hr.1] at this
        exact absurd this (by simp)

/-- **A duty due at the next time-point makes it come at most one time unit later**: `ν`
    inserts a time-point if one is due. -/
theorem tp_gap {j : ℕ} {o : Duty Voc} (ho : (o, (.tp, j + 1)) ∈ (tpAt X Cau Sup hρ hall j).1.Ω') :
    τI X Cau Sup hρ hall (j + 1) ≤ τI X Cau Sup hρ hall j + 1 := by
  by_contra hc
  push_neg at hc
  obtain ⟨k0, hk0⟩ := inf_progress hρ (τI X Cau Sup hρ hall j + 1)
  have hk : τI X Cau Sup hρ hall j + 1 < ρ.τ (max k0 (j + 1)) :=
    hk0.trans_le (ρτ_mono hρ (le_max_left _ _))
  obtain ⟨_, _, hL, hcov, _⟩ := (W X Cau Sup hρ hall (max k0 (j + 1) + 1)).2
  have h0 : ρ.τ 0 ≤ τI X Cau Sup hρ hall j + 1 := by
    have := τI_mono X Cau Sup hρ hall (Nat.zero_le j)
    rw [τI_zero] at this; omega
  obtain ⟨n, hn⟩ := hcov _ h0 (hk.trans_le (inf_mono hρ _))
  obtain ⟨_, hcase, hbefore, hafter⟩ := hL _ hn
  have hget : ∀ i (hi : i < (W X Cau Sup hρ hall (max k0 (j + 1) + 1)).1.2.1.length),
      (W X Cau Sup hρ hall (max k0 (j + 1) + 1)).1.2.1[i]? = some (tpAt X Cau Sup hρ hall i) := by
    intro i hi; rw [List.getElem?_eq_getElem hi, W_get X Cau Sup hρ hall hi]
  have hjL : j + 1 < (W X Cau Sup hρ hall (max k0 (j + 1) + 1)).1.2.1.length :=
    lt_of_lt_of_le (by omega) (W_len X Cau Sup hρ hall _)
  have hjn : j < n := by
    by_contra h'
    rcases hafter j _ (hget j (by omega)) (by omega) with h | ⟨_, _, h⟩
    · simp only [τI] at h hc hk ⊢; omega
    · simp only [τI] at h hc hk ⊢; omega
  have hn1 : n = j + 1 := by
    by_contra h'
    have := hbefore (j + 1) _ (hget _ hjL) (by omega)
    simp only [τI] at this hc hk ⊢; omega
  subst hn1
  rcases hcase with ⟨p, hp, _, hτ⟩ | hr
  · rw [hget _ hjL] at hp; cases hp
    simp only [τI] at hτ hc hk ⊢; omega
  · simp only [stateAt, hget _ hjL] at hr
    have : o ∈ {o | (o, (DKind.tp, j + 1)) ∈ (tpAt X Cau Sup hρ hall (j + 1)).1.Ω} := by
      show _ ∈ _; rw [duties_at X Cau Sup hρ hall j]; exact ho
    rw [hr.2] at this
    exact this

end EnfflashVerified.Trace
