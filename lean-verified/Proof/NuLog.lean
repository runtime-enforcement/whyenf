/-
  The calls of `ν`. Algorithm 1 calls `ν` once for every time from that of the first input
  on, and it inserts a time-point only if some duty is due. A log of these calls, with the
  number of time-points before each (`NuLog`): before a call at `t` all time-points are at
  most at `t`, after it all are after `t` but the one it may insert, at `t`; and either it
  inserts one, or no duty due at `t` is required (all are excused) in the state it sees
  (`stateAt`).
-/
import Proof.EnfChain

namespace EnfflashVerified.Trace
open Paper EnfflashCore EnfflashCore.Ext

variable {Voc : Vocabulary} (X : XProgram Voc)

/-- The state before the time-point `n` of the chain `tps` that ends with `st`. -/
def stateAt (tps : List (TP Voc × DB Voc.toSignature)) (st : XState Voc) (n : ℕ) : XState Voc :=
  match tps[n]? with
  | some p => ⟨p.1.T, p.1.Ω⟩
  | none => st

/-- The log of the calls of `ν`: their time, and the number of time-points before them. -/
def NuLog (tps : List (TP Voc × DB Voc.toSignature)) (st : XState Voc) (nus : List (ℕ × ℕ)) : Prop :=
  ∀ e ∈ nus, e.2 ≤ tps.length ∧
    ((∃ p, tps[e.2]? = some p ∧ p.1.last = true ∧ p.1.τ = e.1) ∨
      required X (stateAt tps st e.2) e.1 (.ts, e.1) = ∅) ∧
    (∀ i p, tps[i]? = some p → i < e.2 → p.1.τ ≤ e.1) ∧
    (∀ i p, tps[i]? = some p → e.2 ≤ i → e.1 < p.1.τ ∨ (i = e.2 ∧ p.1.last = true ∧ p.1.τ = e.1))

theorem stateAt_snoc_end (tps : List (TP Voc × DB Voc.toSignature)) (st st' : XState Voc)
    (p : TP Voc × DB Voc.toSignature) (hT : p.1.T = st.T) (hΩ : p.1.Ω = st.Ω) :
    stateAt (tps ++ [p]) st' tps.length = stateAt tps st tps.length := by
  simp only [stateAt, List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero,
    List.getElem?_eq_none le_rfl, hT, hΩ]

theorem stateAt_snoc_lt (tps : List (TP Voc × DB Voc.toSignature)) (st st' : XState Voc)
    (p : TP Voc × DB Voc.toSignature) {n : ℕ} (hn : n < tps.length) :
    stateAt (tps ++ [p]) st' n = stateAt tps st n := by
  simp only [stateAt, List.getElem?_append_left hn, List.getElem?_eq_getElem hn]

theorem nulog_snoc {tps : List (TP Voc × DB Voc.toSignature)} {st st' : XState Voc} {nus : List (ℕ × ℕ)}
    (h : NuLog X tps st nus) (p : TP Voc × DB Voc.toSignature) (hlt : ∀ e ∈ nus, e.1 < p.1.τ)
    (hT : p.1.T = st.T) (hΩ : p.1.Ω = st.Ω) : NuLog X (tps ++ [p]) st' nus := by
  intro e he
  obtain ⟨h1, h2, h3, h4⟩ := h e he
  refine ⟨by simp; omega, ?_, ?_, ?_⟩
  · rcases h2 with ⟨q, hq, hl, ht⟩ | hr
    · exact .inl ⟨q, by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 hq).1]; exact hq, hl, ht⟩
    · right
      rcases Nat.lt_or_eq_of_le h1 with hlt' | heq
      · rw [stateAt_snoc_lt tps st st' p hlt']; exact hr
      · rw [heq, stateAt_snoc_end tps st st' p hT hΩ]; rw [heq] at hr; exact hr
  · intro i q hq hi
    have hi' : i < tps.length := by omega
    rw [List.getElem?_append_left hi'] at hq
    exact h3 i q hq hi
  · intro i q hq hi
    by_cases hi' : i < tps.length
    · rw [List.getElem?_append_left hi'] at hq
      exact h4 i q hq hi
    · rw [List.getElem?_append_right (by omega)] at hq
      have : i - tps.length = 0 := by
        have := (List.getElem?_eq_some_iff.1 hq).1; simp at this; omega
      rw [this] at hq
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hq
      subst hq
      exact .inl (hlt e he)

theorem nulog_none {tps : List (TP Voc × DB Voc.toSignature)} {st : XState Voc} {nus : List (ℕ × ℕ)}
    (h : NuLog X tps st nus) {t : ℕ} (hle : ∀ p ∈ tps, p.1.τ ≤ t) (hr : required X st t (.ts, t) = ∅) :
    NuLog X tps st (nus ++ [(t, tps.length)]) := by
  intro e he
  rcases List.mem_append.1 he with he | he
  · exact h e he
  · simp only [List.mem_singleton] at he; subst he
    refine ⟨le_rfl, .inr ?_, fun i p hp _ => hle p (List.mem_of_getElem? hp), fun i p hp hi => ?_⟩
    · simp only [stateAt, List.getElem?_eq_none le_rfl]; exact hr
    · have := (List.getElem?_eq_some_iff.1 hp).1; simp at hi; omega

theorem nulog_ins {tps : List (TP Voc × DB Voc.toSignature)} {st st' : XState Voc} {nus : List (ℕ × ℕ)}
    (h : NuLog X tps st nus) {t : ℕ} (hle : ∀ p ∈ tps, p.1.τ ≤ t) (hlt : ∀ e ∈ nus, e.1 < t)
    (p : TP Voc × DB Voc.toSignature) (hl : p.1.last = true) (hτ : p.1.τ = t)
    (hT : p.1.T = st.T) (hΩ : p.1.Ω = st.Ω) :
    NuLog X (tps ++ [p]) st' (nus ++ [(t, tps.length)]) := by
  intro e he
  rcases List.mem_append.1 he with he | he
  · exact nulog_snoc X h p (fun e he => hτ ▸ hlt e he) hT hΩ e he
  · simp only [List.mem_singleton] at he; subst he
    refine ⟨by simp, .inl ⟨p, by simp, hl, hτ⟩, fun i q hq hi => ?_, fun i q hq hi => ?_⟩
    · rw [List.getElem?_append_left hi] at hq
      exact hle q (List.mem_of_getElem? hq)
    · rw [List.getElem?_append_right hi] at hq
      have : i - tps.length = 0 := by
        have := (List.getElem?_eq_some_iff.1 hq).1; simp at this; omega
      rw [this] at hq
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hq
      subst hq
      exact .inr ⟨by omega, hl, hτ⟩

/-- The time-points of a chain are at most at its end. -/
theorem ends_le : ∀ {T : Tables Voc} {Ω : Duties Voc} {t₀ n : ℕ} {ts : List (TP Voc)} {T' Ω' t₁},
    Ends X T Ω t₀ n ts T' Ω' t₁ → t₀ ≤ t₁ ∧ ∀ t ∈ ts, t.τ ≤ t₁
  | _, _, _, _, [], _, _, _, ⟨_, _, e3⟩ => ⟨e3.ge, fun _ h => by cases h⟩
  | _, _, _, _, u :: us, _, _, _, ⟨⟨_, _, _, h4, _⟩, hr⟩ => by
    obtain ⟨g1, g2⟩ := ends_le hr
    refine ⟨h4.trans g1, fun t ht => ?_⟩
    rcases List.mem_cons.1 ht with rfl | ht
    · exact g1
    · exact g2 t ht

end EnfflashVerified.Trace
