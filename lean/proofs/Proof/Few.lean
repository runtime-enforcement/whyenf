/-
  **How many time-points there are up to a time `T`** (`few_of`): if Algorithm 1 has done the reactions of the inputs up
  to `T` and the proactive steps before `T`, and its output has `N` time-points, then at most one more time-point comes at `T`,
  so the numbers of the time-points up to `T` are at most `N`.
-/
import Proof.Duties
import Proof.AlgRun

namespace EnfflashVerified.Trace
open Draft (Vocabulary Program Item Clause Interpretation Tables REv Eval Interp rows window Col Sign SecKind DKind Term Signature Atom Filter Val EGuard EGuards GArg Label Formula Str
  WorkingSet evalList? Enforcer DB DBOf InDB shown Event repeatUntilUnchanged)
open EnfflashVerified.EfNew (Trace Seq runA proLoop proRange iter)
open Draft.Enforcer (flen flen_of_fin snoc?_spec)
open EnfflashCore EnfflashCore.Ext

section
variable {Sig : Signature} {Cau Sup : Set Sig.ℰ} (E : Enforcer Sig Cau Sup)

/-- The inner loop adds time-points at the times of its steps. -/
theorem proLoop_ext : ∀ (ts : List ℕ) (st st' : E.𝒮 × Trace Sig), proLoop E ts st = some st' → ∀ L, st.2.seq = .fin L →
    ∃ L', st'.2.seq = .fin (L ++ L') ∧ ∀ x ∈ L', x.1 ∈ ts
  | [], st, st', h, L, hL => by cases h; exact ⟨[], by simpa using hL, by simp⟩
  | t :: ts, (s, σ), st', h, L, hL => by
    simp only [proLoop] at h
    split at h
    · obtain ⟨L', h1, h2⟩ := proLoop_ext ts _ _ h L hL
      exact ⟨L', h1, fun x hx => List.mem_cons_of_mem _ (h2 x hx)⟩
    · obtain ⟨σ', hσ, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨L', h1, h2⟩ := proLoop_ext ts _ _ h _ (snoc_seq hL hσ)
      refine ⟨_ :: L', by rw [h1, List.append_assoc]; rfl, fun x hx => ?_⟩
      rcases List.mem_cons.1 hx with rfl | hx
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (h2 x hx)

end

variable {Voc : Vocabulary} (X : XProgram Voc) (Cau Sup : Set Voc.ℰ) {ρ : Trace Voc.toSignature}

theorem few_of (hρ : ρ.length = ⊤) (hall : ∀ k, ∃ st σ, runA (enforcer X Cau Sup) ρ k = some (some st, σ)) {j T : ℕ}
    (hj : ρ.τ j ≤ T) (hlater : T < ρ.τ (j + 1)) {st : (enforcer X Cau Sup).𝒮 × Trace Voc.toSignature}
    (hst : (mid (enforcer X Cau Sup) ρ j).bind (proLoop (enforcer X Cau Sup) (List.range' (ρ.τ j) (T - ρ.τ j))) = some st)
    {b : ℕ} (hb : τI X Cau Sup hρ hall b ≤ T) : b ≤ st.2.len := by
  by_contra hlt
  rw [not_le] at hlt
  -- the output after `j` iterations, now, and after `j + 1` iterations
  have hWj := (W X Cau Sup hρ hall j).2.1.2.1
  have hWj1 := (W X Cau Sup hρ hall (j + 1)).2.1.2.1
  obtain ⟨st1, hm, hl⟩ := Option.bind_eq_some_iff.1 hst
  obtain ⟨L0, hL0, hlen0⟩ : ∃ L0, st1.2.seq = .fin L0 ∧ L0.length = (W X Cau Sup hρ hall j).1.2.1.length + 1 := by
    unfold mid at hm
    rw [run_K X Cau Sup hall j] at hm
    obtain ⟨σ', hs, e⟩ := Option.map_eq_some_iff.1 (show Option.map _ _ = some st1 from hm)
    subst e
    exact ⟨_, snoc_seq hWj hs, by simp⟩
  obtain ⟨L1, hL1, -⟩ := proLoop_ext _ _ _ _ hl _ hL0
  have hN : st.2.len = L0.length + L1.length := by
    rw [len_eq_flen hL1, flen_of_fin hL1, List.length_append]
  have hrun : proLoop (enforcer X Cau Sup) (List.range' T (ρ.τ (j + 1) - T)) st =
      some (some (stK X Cau Sup hall (j + 1)), σK X Cau Sup hall (j + 1)) := by
    have h := run_K X Cau Sup hall (j + 1)
    rw [run_succ_eq, proRange_inf hρ, range'_split hj hlater.le] at h
    rw [← h]
    have : ∀ o : Option ((enforcer X Cau Sup).𝒮 × Trace Voc.toSignature), o.bind (proLoop (enforcer X Cau Sup)
        (List.range' (ρ.τ j) (T - ρ.τ j) ++ List.range' T (ρ.τ (j + 1) - T))) =
        (o.bind (proLoop (enforcer X Cau Sup) (List.range' (ρ.τ j) (T - ρ.τ j)))).bind
          (proLoop (enforcer X Cau Sup) (List.range' T (ρ.τ (j + 1) - T))) := by
      intro o; cases o with
      | none => rfl
      | some x => exact proLoop_append _ _ _ x
    rw [this, hst]; rfl
  obtain ⟨L2, hL2, hT⟩ := proLoop_ext _ _ _ _ hrun _ hL1
  -- `b` is a time-point of iteration `j`
  have hbW : b < (W X Cau Sup hρ hall (j + 1)).1.2.1.length := by
    by_contra h
    rw [not_lt] at h
    have h1 := τI_mono X Cau Sup hρ hall h
    rw [tp_start X Cau Sup hρ hall (j + 1)] at h1
    omega
  have hget : ∀ i, i < (W X Cau Sup hρ hall (j + 1)).1.2.1.length →
      (W X Cau Sup hρ hall (j + 1)).1.2.1[i]? = some (tpAt X Cau Sup hρ hall i) := by
    intro i hi
    rw [List.getElem?_eq_getElem hi, W_get X Cau Sup hρ hall hi]
  have hgN := hget st.2.len (hlt.trans hbW)
  -- the time-point `N` is at `T`
  have hNT : T ≤ τI X Cau Sup hρ hall st.2.len := by
    have e : (W X Cau Sup hρ hall (j + 1)).1.2.1.map (fun p => (p.1.τ, p.2)) = L0 ++ L1 ++ L2 := by
      have := hWj1.symm.trans hL2
      injection this
    have h1 : (L0 ++ L1 ++ L2)[st.2.len]? = some ((tpAt X Cau Sup hρ hall st.2.len).1.τ, (tpAt X Cau Sup hρ hall st.2.len).2) := by
      rw [← e, List.getElem?_map, hgN]; rfl
    rw [List.getElem?_append_right (by rw [hN, List.length_append])] at h1
    have h2 := hT _ (List.mem_of_getElem? h1)
    exact (List.mem_range'_1.1 h2).1
  have hNT' : τI X Cau Sup hρ hall st.2.len = T := le_antisymm ((τI_mono X Cau Sup hρ hall hlt.le).trans hb) hNT
  -- it is inserted
  have hla : (tpAt X Cau Sup hρ hall st.2.len).1.last = true := by
    by_contra hne
    rw [Bool.not_eq_true] at hne
    obtain ⟨m, hm, hi, -⟩ := of_input X Cau Sup hρ hall _ _ _ hgN hne
    have := (W_prefix X Cau Sup hρ hall (Nat.lt_succ_iff.1 hm)).length_le
    omega
  obtain ⟨-, -, hL, -, -, hLL⟩ := (W X Cau Sup hρ hall (j + 1)).2
  rcases (hL _ (hLL _ _ hgN hla)).2.2.2 b _ (hget b hbW) hlt.le with h | ⟨h, -⟩
  · have h' : τI X Cau Sup hρ hall st.2.len < τI X Cau Sup hρ hall b := h
    omega
  · exact absurd h (by simp only; omega)

/-- After an inserted time-point time goes on. -/
theorem last_lt (hρ : ρ.length = ⊤) (hall : ∀ k, ∃ st σ, runA (enforcer X Cau Sup) ρ k = some (some st, σ)) {a b : ℕ}
    (hla : (tpAt X Cau Sup hρ hall a).1.last = true) (hab : a < b) : τI X Cau Sup hρ hall a < τI X Cau Sup hρ hall b := by
  have hget : ∀ j, j < b + 1 → (W X Cau Sup hρ hall (b + 1)).1.2.1[j]? = some (tpAt X Cau Sup hρ hall j) := by
    intro j hj
    have hl : j < (W X Cau Sup hρ hall (b + 1)).1.2.1.length := lt_of_lt_of_le hj (W_len X Cau Sup hρ hall _)
    rw [List.getElem?_eq_getElem hl, W_get X Cau Sup hρ hall hl]
  obtain ⟨-, -, hL, -, -, hLL⟩ := (W X Cau Sup hρ hall (b + 1)).2
  rcases (hL _ (hLL a _ (hget a (by omega)) hla)).2.2.2 b _ (hget b (by omega)) hab.le with h | ⟨h, -⟩
  · exact h
  · exact absurd h (by simp only; omega)

/-- **Up to a time `T` there are at most as many time-points as inputs up to `T` and time units.** -/
theorem few_count (hρ : ρ.length = ⊤) (hall : ∀ k, ∃ st σ, runA (enforcer X Cau Sup) ρ k = some (some st, σ)) {T C : ℕ}
    (hC : ∀ m, C ≤ m → T < ρ.τ m) {b : ℕ} (hb : τI X Cau Sup hρ hall b ≤ T) : b ≤ T + C := by
  classical
  have hin : ∀ i, (tpAt X Cau Sup hρ hall i).1.last = false →
      ∃ m, i = (W X Cau Sup hρ hall m).1.2.1.length ∧ τI X Cau Sup hρ hall i = ρ.τ m := by
    intro i hl
    have h : i < (W X Cau Sup hρ hall (i + 1)).1.2.1.length := W_len X Cau Sup hρ hall _
    obtain ⟨m, -, h1, h2⟩ := of_input X Cau Sup hρ hall (i + 1) i _
      (by rw [List.getElem?_eq_getElem h, W_get X Cau Sup hρ hall h]) hl
    exact ⟨m, h1, h2⟩
  let f : ℕ → ℕ ⊕ ℕ := fun i => if h : (tpAt X Cau Sup hρ hall i).1.last = false then .inr (hin i h).choose
    else .inl (τI X Cau Sup hρ hall i)
  have hcard := Finset.card_le_card_of_injOn (s := Finset.range (b + 1))
    (t := (Finset.range (T + 1)).disjSum (Finset.range C)) f (fun i hi => ?_) (fun i _ j _ hij => ?_)
  · rw [Finset.card_disjSum, Finset.card_range, Finset.card_range, Finset.card_range] at hcard
    omega
  · have hi : i < b + 1 := Finset.mem_range.1 hi
    have hτ : τI X Cau Sup hρ hall i ≤ T := (τI_mono X Cau Sup hρ hall (Nat.lt_succ_iff.1 hi)).trans hb
    rw [Finset.mem_coe]
    by_cases h : (tpAt X Cau Sup hρ hall i).1.last = false
    · simp only [f, dif_pos h, Finset.mem_coe, Finset.inr_mem_disjSum, Finset.mem_range]
      by_contra hge
      have := hC _ (not_lt.1 hge)
      rw [← (hin i h).choose_spec.2] at this
      omega
    · simp only [f, dif_neg h, Finset.mem_coe, Finset.inl_mem_disjSum, Finset.mem_range]; omega
  · by_cases h : (tpAt X Cau Sup hρ hall i).1.last = false <;> by_cases h' : (tpAt X Cau Sup hρ hall j).1.last = false
    · simp only [f, dif_pos h, dif_pos h', Sum.inr.injEq] at hij
      rw [(hin i h).choose_spec.1, (hin j h').choose_spec.1, hij]
    · simp only [f, dif_pos h, dif_neg h', reduceCtorEq] at hij
    · simp only [f, dif_neg h, dif_pos h', reduceCtorEq] at hij
    · simp only [f, dif_neg h, dif_neg h', Sum.inl.injEq] at hij
      rcases lt_trichotomy i j with hl | hl | hl
      · have := last_lt X Cau Sup hρ hall (by simpa using h) hl; omega
      · exact hl
      · have := last_lt X Cau Sup hρ hall (by simpa using h') hl; omega

end EnfflashVerified.Trace
