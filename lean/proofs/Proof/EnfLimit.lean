/-
  The infinite chain of a run of Algorithm 1 that never fails: one sequence of committed
  time-points `tpAt` whose prefixes are the chains of the iterations (`W`). Its tables are
  `Mean.tabs` (`tabs_at`), its times do not decrease, and the output trace has at `j` the
  time and the events of the time-point `j` (`out_at`).
-/
import Proof.NuLog

namespace EnfflashVerified.Trace
open Draft (Vocabulary Program Item Clause Interpretation Tables REv Eval Interp rows window Col Sign SecKind DKind Term Atom Filter Val EGuard EGuards GArg Label Formula Str
  WorkingSet evalList? Enforcer DB DBOf InDB shown Event repeatUntilUnchanged)
open EnfflashVerified.EfNew (Trace Seq runA proLoop proRange iter)
open EnfflashCore EnfflashCore.Ext

variable {Voc : Vocabulary} (X : XProgram Voc) (Cau Sup : Set Voc.ℰ) {ρ : Trace Voc.toSignature}
  (hρ : ρ.length = ⊤)
  (hall : ∀ k, ∃ st σ, runA (enforcer X Cau Sup) ρ k = some (some st, σ))

/-- The state after `k` iterations. -/
noncomputable def stK (k : ℕ) : XState Voc := Classical.choose (hall k)
noncomputable def σK (k : ℕ) : Trace Voc.toSignature := Classical.choose (Classical.choose_spec (hall k))

theorem run_K (k : ℕ) : runA (enforcer X Cau Sup) ρ k = some (some (stK X Cau Sup hall k), σK X Cau Sup hall k) :=
  Classical.choose_spec (Classical.choose_spec (hall k))

theorem iter_K (k : ℕ) : iter (enforcer X Cau Sup) ρ k (some (stK X Cau Sup hall k), σK X Cau Sup hall k) =
    some (some (stK X Cau Sup hall (k + 1)), σK X Cau Sup hall (k + 1)) := by
  have h := run_K X Cau Sup hall (k + 1)
  simp only [runA, run_K X Cau Sup hall k, Option.bind_some] at h
  exact h

theorem init_K : InvW X Cau (inputs ρ) (σK X Cau Sup hall 0) (stK X Cau Sup hall 0) 0 [] := by
  have h := run_K X Cau Sup hall 0
  simp only [runA] at h
  injection h with h; injection h with h1 h2
  have h1 : some ⟨fun _ => ∅, ∅⟩ = some (stK X Cau Sup hall 0) := h1
  injection h1 with h1
  rw [← h1, ← h2]
  exact ⟨⟨rfl, rfl, rfl⟩, rfl, by simp⟩

/-- What the chain after `k` iterations has: the invariant, its end, the log of the calls of
    `ν`, one for each time from that of the first input to that of the input `k`. -/
def WOk (k : ℕ) (w : ℕ × List (TP Voc × DB Voc.toSignature) × List (ℕ × ℕ)) : Prop :=
  InvW X Cau (inputs ρ) (σK X Cau Sup hall k) (stK X Cau Sup hall k) w.1 w.2.1 ∧ w.1 ≤ ρ.τ k ∧
    NuLog X w.2.1 (stK X Cau Sup hall k) w.2.2 ∧
    (∀ t, ρ.τ 0 ≤ t → t < ρ.τ k → ∃ n, (t, n) ∈ w.2.2) ∧ (∀ e ∈ w.2.2, e.1 < ρ.τ k) ∧
    LastLog w.2.1 w.2.2

include hρ in
theorem step_K (k : ℕ) {w : ℕ × List (TP Voc × DB Voc.toSignature) × List (ℕ × ℕ)}
    (hw : WOk X Cau Sup hall k w) :
    ∃ q : ℕ × (TP Voc × DB Voc.toSignature) × List (TP Voc × DB Voc.toSignature) × List (ℕ × ℕ),
      WOk X Cau Sup hall (k + 1) (q.1, w.2.1 ++ q.2.1 :: q.2.2.1, w.2.2 ++ q.2.2.2) ∧
        q.2.1.1.τ = ρ.τ k ∧ q.2.1.1.last = false ∧ ∀ p ∈ q.2.2.1, p.1.last = true := by
  obtain ⟨hI, ht, hL, hcov, hb, hLL⟩ := hw
  obtain ⟨t₁', x, ext, nus', h1, h2, hLL', h3, h4, h5, h6, hx, hla⟩ :=
    iter_log X Cau Sup hρ k hI hL hLL hb ht (fun k _ h => ⟨k, h⟩) (iter_K X Cau Sup hall k)
  refine ⟨(t₁', x, ext, nus'), ⟨h1, h3, h2, fun t ht0 htk => ?_, fun e he => ?_, hLL'⟩, h4, hx, hla⟩
  · by_cases htk' : t < ρ.τ k
    · obtain ⟨n, hn⟩ := hcov t ht0 htk'
      exact ⟨n, List.mem_append_left _ hn⟩
    · obtain ⟨n, hn⟩ := h5 t (by omega) htk
      exact ⟨n, List.mem_append_right _ hn⟩
  · rcases List.mem_append.1 he with he | he
    · exact (hb e he).trans_le (inf_mono hρ k)
    · exact (h6 e he).2

theorem W0 : WOk X Cau Sup hall 0 (0, [], []) :=
  ⟨init_K X Cau Sup hall, Nat.zero_le _, (by intro e he; cases he), (by intro t h1 h2; omega),
    (by intro e he; cases he), (by intro i p hp; simp at hp)⟩

/-- The chains of the iterations, each extending the one before, with the logs of `ν`. -/
noncomputable def W : (k : ℕ) → {w : ℕ × List (TP Voc × DB Voc.toSignature) × List (ℕ × ℕ) //
    WOk X Cau Sup hall k w}
  | 0 => ⟨(0, [], []), W0 X Cau Sup hall⟩
  | k + 1 =>
    let w := W k
    let h := step_K X Cau Sup hρ hall k w.2
    ⟨((Classical.choose h).1, w.1.2.1 ++ (Classical.choose h).2.1 :: (Classical.choose h).2.2.1,
      w.1.2.2 ++ (Classical.choose h).2.2.2), (Classical.choose_spec h).1⟩

theorem W_succ (k : ℕ) : ∃ x ext, (W X Cau Sup hρ hall (k + 1)).1.2.1 = (W X Cau Sup hρ hall k).1.2.1 ++ x :: ext ∧
    x.1.τ = ρ.τ k ∧ x.1.last = false ∧ ∀ p ∈ ext, p.1.last = true :=
  ⟨_, _, rfl, (Classical.choose_spec (step_K X Cau Sup hρ hall k (W X Cau Sup hρ hall k).2)).2⟩

theorem W_len : ∀ k, k ≤ (W X Cau Sup hρ hall k).1.2.1.length
  | 0 => Nat.zero_le _
  | k + 1 => by
    obtain ⟨x, ext, h, -⟩ := W_succ X Cau Sup hρ hall k
    rw [h]; simp; have := W_len k; omega

theorem W_prefix {k m : ℕ} (h : k ≤ m) : (W X Cau Sup hρ hall k).1.2.1 <+: (W X Cau Sup hρ hall m).1.2.1 := by
  induction h with
  | refl => exact List.prefix_refl _
  | step _ ih =>
    obtain ⟨x, ext, h, -⟩ := W_succ X Cau Sup hρ hall _
    rw [h]; exact ih.trans (List.prefix_append _ _)

/-- The time-point `j` of the run. -/
noncomputable def tpAt (j : ℕ) : TP Voc × DB Voc.toSignature :=
  (W X Cau Sup hρ hall (j + 1)).1.2.1[j]'(by have := W_len X Cau Sup hρ hall (j + 1); omega)

theorem W_get {k j : ℕ} (hj : j < (W X Cau Sup hρ hall k).1.2.1.length) :
    (W X Cau Sup hρ hall k).1.2.1[j] = tpAt X Cau Sup hρ hall j := by
  unfold tpAt
  rcases le_total k (j + 1) with h | h
  · exact (List.IsPrefix.getElem (W_prefix X Cau Sup hρ hall h) hj)
  · exact (List.IsPrefix.getElem (W_prefix X Cau Sup hρ hall h) _).symm

theorem chain_W (k : ℕ) : Chain X (fun _ => ∅) ∅ 0 0 ((W X Cau Sup hρ hall k).1.2.1.map (·.1)) :=
  ends_chain X (W X Cau Sup hρ hall k).2.1.1

theorem get_W (k j : ℕ) (hj : j < k) :
    ((W X Cau Sup hρ hall k).1.2.1.map (·.1))[j]? = some (tpAt X Cau Sup hρ hall j).1 := by
  have hl : j < (W X Cau Sup hρ hall k).1.2.1.length := lt_of_lt_of_le hj (W_len X Cau Sup hρ hall k)
  rw [List.getElem?_map, List.getElem?_eq_getElem hl, W_get X Cau Sup hρ hall hl]; rfl

/-- The times, events, caused and suppressed events of the run, as sequences. -/
noncomputable def τI (j : ℕ) : ℕ := (tpAt X Cau Sup hρ hall j).1.τ
/-- The place of the time-point `j`. -/
noncomputable def plI (j : ℕ) : Place := (tpAt X Cau Sup hρ hall j).1.at
noncomputable def DI (j : ℕ) : Set (REv Voc) := (tpAt X Cau Sup hρ hall j).1.D
noncomputable def CI (j : ℕ) : Set (REv Voc) := (tpAt X Cau Sup hρ hall j).1.C
noncomputable def NI (j : ℕ) : Set (REv Voc) := (tpAt X Cau Sup hρ hall j).1.N

/-- **The tables before the time-point `j` are `tabs`**, and `j` time-points come before it. -/
theorem tabs_at : ∀ j, (tpAt X Cau Sup hρ hall j).1.T =
    Mean.tabs X (τI X Cau Sup hρ hall) (DI X Cau Sup hρ hall) (CI X Cau Sup hρ hall) (NI X Cau Sup hρ hall) j ∧
      (tpAt X Cau Sup hρ hall j).1.len = j
  | 0 => by
    obtain ⟨h1, _, h3⟩ := chain_head X (chain_W X Cau Sup hρ hall 1) (get_W X Cau Sup hρ hall 1 0 (by omega))
    exact ⟨h1, h3⟩
  | j + 1 => by
    obtain ⟨n1, _, _, n4⟩ := chain_next X (chain_W X Cau Sup hρ hall (j + 2)) j _ _
      (get_W X Cau Sup hρ hall (j + 2) j (by omega)) (get_W X Cau Sup hρ hall (j + 2) (j + 1) (by omega))
    obtain ⟨e1, e2⟩ := tabs_at j
    refine ⟨?_, by rw [n4, e2]⟩
    rw [n1, e1]; rfl

theorem duties_at (j : ℕ) : (tpAt X Cau Sup hρ hall (j + 1)).1.Ω = (tpAt X Cau Sup hρ hall j).1.Ω' :=
  (chain_next X (chain_W X Cau Sup hρ hall (j + 2)) j _ _
    (get_W X Cau Sup hρ hall (j + 2) j (by omega)) (get_W X Cau Sup hρ hall (j + 2) (j + 1) (by omega))).2.1

theorem duties_zero : (tpAt X Cau Sup hρ hall 0).1.Ω = ∅ :=
  (chain_head X (chain_W X Cau Sup hρ hall 1) (get_W X Cau Sup hρ hall 1 0 (by omega))).2.1

theorem τI_mono : Monotone (τI X Cau Sup hρ hall) := by
  intro i j hij
  exact chain_le X (chain_W X Cau Sup hρ hall (j + 1)) i j hij _ _
    (get_W X Cau Sup hρ hall (j + 1) i (by omega)) (get_W X Cau Sup hρ hall (j + 1) j (by omega))

theorem sat_at (j : ℕ) :
    let t := (tpAt X Cau Sup hρ hall j).1
    Ext.Saturate X t.last t.len t.T t.Ω t.τ t.D t.O =
        some (⟨commit X t.T t.τ t.D t.C t.N, t.Ω'⟩, t.C, t.N) ∧ t.O ⊆ {o | ∃ k, (o, k) ∈ t.Ω} :=
  chain_mem X (chain_W X Cau Sup hρ hall (j + 1)) _
    (List.mem_of_getElem? (get_W X Cau Sup hρ hall (j + 1) j (by omega)))

theorem out_at (j : ℕ) : Out X Cau (inputs ρ) (tpAt X Cau Sup hρ hall j) := by
  have hl : j < (W X Cau Sup hρ hall (j + 1)).1.2.1.length := by
    have := W_len X Cau Sup hρ hall (j + 1); omega
  have := (W X Cau Sup hρ hall (j + 1)).2.1.2.2 _ (List.getElem_mem hl)
  rwa [W_get X Cau Sup hρ hall hl] at this

/-- The element `j` of the trace after `k > j` iterations is the time-point `j`. -/
theorem σK_get {k j : ℕ} (hj : j < k) :
    (σK X Cau Sup hall k).seq.get? j = some ((tpAt X Cau Sup hρ hall j).1.τ, (tpAt X Cau Sup hρ hall j).2) := by
  have hl : j < (W X Cau Sup hρ hall k).1.2.1.length := lt_of_lt_of_le hj (W_len X Cau Sup hρ hall k)
  rw [(W X Cau Sup hρ hall k).2.1.2.1]
  simp only [Seq.get?, List.getElem?_map, List.getElem?_eq_getElem hl, W_get X Cau Sup hρ hall hl,
    Option.map_some]

/-- **The output trace has at `j` the time and the events of the time-point `j`.** -/
theorem out_at_get {σ' : Trace Voc.toSignature} (h : (enforcer X Cau Sup).out ρ = some σ') (j : ℕ) :
    σ'.seq.get? j = some ((tpAt X Cau Sup hρ hall j).1.τ, (tpAt X Cau Sup hρ hall j).2) := by
  have hall' : ∀ k, (runA (enforcer X Cau Sup) ρ k).isSome := fun k => by
    rw [run_K X Cau Sup hall k]; rfl
  unfold Enforcer.out at h
  split at h
  · rename_i l hl; simp [Trace.length, hl, Seq.length] at hρ
  · rw [dif_pos hall'] at h
    split_ifs at h with hex
    injection h with h
    subst h
    rw [Classical.choose_spec hex]
    have key : ∀ (o : Option ((enforcer X Cau Sup).𝒮 × Trace Voc.toSignature)) (ho : o.isSome),
        o = some (some (stK X Cau Sup hall (j + 1)), σK X Cau Sup hall (j + 1)) →
          (o.get ho).2 = σK X Cau Sup hall (j + 1) := by
      rintro o ho rfl; rfl
    have hr := key _ (hall' (j + 1)) (run_K X Cau Sup hall (j + 1))
    show some (Enforcer.limitElem _ ρ hall' j) = _
    unfold Enforcer.limitElem
    rw [hr, σK_get X Cau Sup hρ hall (by omega : j < j + 1)]
    rfl

/-- A time-point of an input is the first one of its iteration. -/
theorem of_input : ∀ (k i : ℕ) (p : TP Voc × DB Voc.toSignature),
    (W X Cau Sup hρ hall k).1.2.1[i]? = some p → p.1.last = false →
    ∃ m < k, i = (W X Cau Sup hρ hall m).1.2.1.length ∧ p.1.τ = ρ.τ m
  | 0, i, p, h, _ => by
    have : (W X Cau Sup hρ hall 0).1.2.1 = [] := rfl
    rw [this] at h; simp at h
  | k + 1, i, p, h, hl => by
    obtain ⟨x, ext, hW, hx, -, hla⟩ := W_succ X Cau Sup hρ hall k
    rw [hW] at h
    by_cases hi : i < (W X Cau Sup hρ hall k).1.2.1.length
    · rw [List.getElem?_append_left hi] at h
      obtain ⟨m, hm, h1, h2⟩ := of_input k i p h hl
      exact ⟨m, by omega, h1, h2⟩
    · rw [List.getElem?_append_right (by omega)] at h
      rcases hj : i - (W X Cau Sup hρ hall k).1.2.1.length with _ | j
      · rw [hj] at h
        simp only [List.getElem?_cons_zero, Option.some.injEq] at h
        exact ⟨k, by omega, by omega, h ▸ hx⟩
      · rw [hj, List.getElem?_cons_succ] at h
        have := hla p (List.mem_of_getElem? h)
        rw [hl] at this; cases this

/-- **Of two time-points with the same time `t`, at which there is at most one input, the first
    is the input's and the second is inserted.** -/
theorem same_time {t : ℕ} (hone : ∀ k m, ρ.τ k = t → ρ.τ m = t → k = m) {a b : ℕ} (hab : a < b)
    (ha : τI X Cau Sup hρ hall a = t) (hb : τI X Cau Sup hρ hall b = t) :
    (plI X Cau Sup hρ hall a).1 = false ∧ (plI X Cau Sup hρ hall b).1 = true := by
  have hget : ∀ j, j < b + 1 → (W X Cau Sup hρ hall (b + 1)).1.2.1[j]? = some (tpAt X Cau Sup hρ hall j) := by
    intro j hj
    have hl : j < (W X Cau Sup hρ hall (b + 1)).1.2.1.length := lt_of_lt_of_le hj (W_len X Cau Sup hρ hall _)
    rw [List.getElem?_eq_getElem hl, W_get X Cau Sup hρ hall hl]
  have hga := hget a (by omega)
  have hgb := hget b (by omega)
  have h1 : (plI X Cau Sup hρ hall a).1 = false := by
    by_contra hne
    have hla : (tpAt X Cau Sup hρ hall a).1.last = true := by
      rw [Bool.not_eq_false] at hne; exact hne
    obtain ⟨-, -, hL, -, -, hLL⟩ := (W X Cau Sup hρ hall (b + 1)).2
    have hm := hLL a _ hga hla
    rcases (hL _ hm).2.2.2 b _ hgb hab.le with h | ⟨h, -⟩
    · have h' : τI X Cau Sup hρ hall a < τI X Cau Sup hρ hall b := h
      omega
    · exact absurd h (by simp only; omega)
  refine ⟨h1, ?_⟩
  by_contra hne
  rw [Bool.not_eq_true] at hne
  obtain ⟨m, -, hm, hm'⟩ := of_input X Cau Sup hρ hall _ _ _ hga h1
  obtain ⟨n, -, hn, hn'⟩ := of_input X Cau Sup hρ hall _ _ _ hgb hne
  have := hone m n (hm'.symm.trans ha) (hn'.symm.trans hb)
  subst this; omega

end EnfflashVerified.Trace
