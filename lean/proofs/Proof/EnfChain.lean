/-
  A run of Algorithm 1 with the enforcer of a program (`Spec/Enforce.lean`) as its chain of
  committed time-points: after `k` iterations, if the state is defined, the output trace has
  one element per committed time-point, its time and its events (the input events not
  suppressed, and those caused), and the state has the tables and duties at the end of the
  chain (`run_inv`).
-/
import Proof.ExtEnforcer
import Proof.Trace
import Proof.FinEvents

namespace EnfflashVerified.Trace
open Draft (Vocabulary Program Item Clause Interpretation Tables REv Eval Interp rows window Col Sign SecKind DKind Term Atom Filter Val EGuard EGuards GArg Label Formula Str
  WorkingSet evalList? Enforcer DB DBOf InDB shown Event repeatUntilUnchanged)
open EnfflashVerified.EfNew (Trace Seq runA proLoop proRange iter)
open EnfflashCore EnfflashCore.Ext

variable {Voc : Vocabulary} (X : XProgram Voc) (Cau Sup : Set Voc.ℰ)

variable {In : Set (Draft.Event Voc.toSignature)}

/-- The events of the input trace. -/
def inputs (ρ : Trace Voc.toSignature) : Set (Draft.Event Voc.toSignature) := {ev | ∃ k, ev ∈ ρ.D k}

/-- A committed time-point and its element of the output trace: its events are some input
    events with the fixed events, and the output has the input events not suppressed and
    those caused. -/
def Out (Cau : Set Voc.ℰ) (In : Set (Draft.Event Voc.toSignature)) (p : TP Voc × DB Voc.toSignature) : Prop :=
  (∃ Din : DB Voc.toSignature, Din ⊆ In ∧ p.1.D = raw '' Din ∪ fixedEvents X p.1.at ∧
    p.2 = (Din \ toDB p.1.N) ∪ toDB p.1.C ∧ InDB ∅ Cau p.1.C) ∧
  required X ⟨p.1.T, p.1.Ω⟩ p.1.τ (.tp, p.1.len) ⊆ p.1.O ∧
  (p.1.last = true → required X ⟨p.1.T, p.1.Ω⟩ p.1.τ (.ts, p.1.τ) ⊆ p.1.O)

/-- The output trace `σ` and the state `st` after the chain `tps` that ends at `t₁`. -/
def InvW (Cau : Set Voc.ℰ) (In : Set (Draft.Event Voc.toSignature)) (σ : Trace Voc.toSignature) (st : XState Voc) (t₁ : ℕ) (tps : List (TP Voc × DB Voc.toSignature)) :
    Prop :=
  Ends X (fun _ => ∅) ∅ 0 0 (tps.map (·.1)) st.T st.Ω t₁ ∧
    σ.seq = .fin (tps.map fun p => (p.1.τ, p.2)) ∧ ∀ p ∈ tps, Out X Cau In p

def Inv (Cau : Set Voc.ℰ) (In : Set (Draft.Event Voc.toSignature)) (σ : Trace Voc.toSignature) (st : XState Voc) (t₁ : ℕ) : Prop := ∃ tps, InvW X Cau In σ st t₁ tps

theorem snoc?_seq {σ σ' : Trace Voc.toSignature} {l : List (ℕ × DB Voc.toSignature)} {τ : ℕ}
    {D : DB Voc.toSignature} (hl : σ.seq = .fin l) (h : σ.snoc? τ D = some σ') :
    σ'.seq = .fin (l ++ [(τ, D)]) := by
  rw [Trace.snoc?_eq] at h
  split_ifs at h with hc
  cases h
  have hs := Classical.choose_spec hc.1
  have he : Classical.choose hc.1 = l := by
    have := hl.symm.trans hs
    injection this with h; exact h.symm
  show Seq.fin (Classical.choose hc.1 ++ [(τ, D)]) = _
  rw [he]

theorem len_fin {σ : Trace Voc.toSignature} {l : List (ℕ × DB Voc.toSignature)} (hl : σ.seq = .fin l) :
    σ.len = l.length := by
  simp [Trace.len, Trace.length, hl, Seq.length]

theorem proLoop_none (ts : List ℕ) (σ : Trace Voc.toSignature) {s : Option (XState Voc)}
    {σ' : Trace Voc.toSignature} (h : proLoop (enforcer X Cau Sup) ts (none, σ) = some (s, σ')) : s = none := by
  induction ts generalizing σ with
  | nil =>
    simp only [proLoop] at h
    injection h with h; injection h with h1; exact h1.symm
  | cons t ts ih =>
    simp only [proLoop] at h
    exact ih σ h

theorem nu_none {st st' : XState Voc} {len τ : ℕ} {D : Set (REv Voc)}
    (h : Ext.nu X st len τ D = some (st', none)) : st' = st := by
  unfold Ext.nu at h
  split at h
  · injection h with h; injection h with h; exact h.symm
  · simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨_, _, _, h⟩ := h; cases h

theorem nu_some {st st' : XState Voc} {len τ : ℕ} {D : Set (REv Voc)} {C N : Set (REv Voc)}
    (h : Ext.nu X st len τ D = some (st', some (C, N))) :
    Ext.Saturate X true len st.T st.Ω τ D
      (required X st τ (.ts, τ) ∪ required X st τ (.tp, len)) = some (st', C, N) := by
  unfold Ext.nu at h
  split at h
  · injection h with h; injection h with _ h; cases h
  · simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨⟨s, C', N'⟩, hs, rfl, h⟩ := h
    cases h; exact hs

/-- A `ν` step that inserts a time-point extends the chain by it. -/
theorem nu_inv {σ : Trace Voc.toSignature} {st : XState Voc} {t₁ : ℕ} {tps : List (TP Voc × DB Voc.toSignature)}
    (hI : InvW X Cau In σ st t₁ tps) {t : ℕ} (ht : t₁ ≤ t) {st' : XState Voc} {C N : Set (REv Voc)}
    {σ₁ : Trace Voc.toSignature} (hn : Ext.nu X st σ.len t (fixedEvents X (true, σ.len, t)) = some (st', some (C, N)))
    (hσ₁ : σ.snoc? t (toDB C) = some σ₁) (hC : InDB ∅ Cau C) :
    InvW X Cau In σ₁ st' t (tps ++ [(⟨st.T, st.Ω, true, σ.len, t, fixedEvents X (true, σ.len, t),
      required X st t (.ts, t) ∪ required X st t (.tp, σ.len), st'.Ω, C, N⟩, toDB C)]) := by
  have hsat := nu_some X hn
  have hst := saturate_state X hsat
  obtain ⟨he, hseq, hout⟩ := hI
  have hlen : σ.len = (tps.map (·.1)).length := by rw [len_fin hseq]; simp
  refine ⟨?_, ?_, ?_⟩
  · rw [List.map_append, hst]
    refine ends_snoc X _ he rfl rfl (by simp [hlen]) ht
      (Set.union_subset (required_sub X _ _ _) (required_sub X _ _ _)) ?_
    rw [Nat.zero_add, ← hlen, ← hst]; exact hsat
  · rw [snoc?_seq hseq hσ₁]; simp
  · intro p hp
    rcases List.mem_append.1 hp with hp | hp
    · exact hout p hp
    · simp only [List.mem_singleton] at hp; subst hp
      exact ⟨⟨∅, Set.empty_subset _, by simp [TP.at], by simp, hC⟩, Set.subset_union_right, fun _ => Set.subset_union_left⟩

/-- A `μ` step extends the chain by the time-point of the input. -/
theorem mu_inv {σ0 : Trace Voc.toSignature} {st0 : XState Voc} {t₁ : ℕ} {tps : List (TP Voc × DB Voc.toSignature)}
    (hI : InvW X Cau In σ0 st0 t₁ tps) {τ : ℕ} (ht : t₁ ≤ τ) {Din : DB Voc.toSignature} {st' : XState Voc}
    {C N : Set (REv Voc)} {σ1 : Trace Voc.toSignature}
    (hm : Ext.mu X st0 σ0.len τ (raw '' Din ∪ fixedEvents X (false, σ0.len, τ)) = some (st', C, N))
    (hσ1 : σ0.snoc? τ ((Din \ toDB N) ∪ toDB C) = some σ1) (hIn : Din ⊆ In)
    (hC : InDB ∅ Cau C) :
    InvW X Cau In σ1 st' τ (tps ++ [(⟨st0.T, st0.Ω, false, σ0.len, τ, raw '' Din ∪ fixedEvents X (false, σ0.len, τ),
      required X st0 τ (.tp, σ0.len), st'.Ω, C, N⟩, (Din \ toDB N) ∪ toDB C)]) := by
  have hsat : Ext.Saturate X false σ0.len st0.T st0.Ω τ (raw '' Din ∪ fixedEvents X (false, σ0.len, τ))
      (required X st0 τ (.tp, σ0.len)) = some (st', C, N) := hm
  have hst := saturate_state X hsat
  obtain ⟨he, hseq, hout⟩ := hI
  have hlen : σ0.len = (tps.map (·.1)).length := by rw [len_fin hseq]; simp
  refine ⟨?_, ?_, ?_⟩
  · rw [List.map_append, hst]
    refine ends_snoc X _ he rfl rfl (by simp [hlen]) ht (required_sub X _ _ _) ?_
    rw [Nat.zero_add, ← hlen, ← hst]; exact hsat
  · rw [snoc?_seq hseq hσ1]; simp
  · intro p hp
    rcases List.mem_append.1 hp with hp | hp
    · exact hout p hp
    · simp only [List.mem_singleton] at hp; subst hp
      exact ⟨⟨Din, hIn, rfl, rfl, hC⟩, subset_rfl, fun h => by cases h⟩

theorem proLoop_cons (t : ℕ) (ts : List ℕ) (x : (enforcer X Cau Sup).𝒮 × Trace Voc.toSignature) :
    proLoop (enforcer X Cau Sup) (t :: ts) x =
      (proLoop (enforcer X Cau Sup) [t] x).bind (proLoop (enforcer X Cau Sup) ts) := by
  obtain ⟨s, σ⟩ := x
  simp only [proLoop]
  split
  · rfl
  · rw [Option.bind_assoc]; rfl

theorem proLoop_inv : ∀ (ts : List ℕ) {σ : Trace Voc.toSignature} {st : XState Voc} {t₁ : ℕ}
    {tps : List (TP Voc × DB Voc.toSignature)} {σ' : Trace Voc.toSignature} {st' : XState Voc},
    ts.Pairwise (· ≤ ·) → (∀ t ∈ ts, t₁ ≤ t) →
    InvW X Cau In σ st t₁ tps → proLoop (enforcer X Cau Sup) ts (some st, σ) = some (some st', σ') →
    ∃ t₁' ext, InvW X Cau In σ' st' t₁' (tps ++ ext) ∧ (t₁' = t₁ ∨ t₁' ∈ ts)
  | [], _, _, _, _, _, _, _, _, hI, h => by
    simp only [proLoop] at h
    injection h with h; injection h with h1 h2; injection h1 with h1
    subst h1 h2; exact ⟨_, [], by simpa using hI, .inl rfl⟩
  | t :: ts, σ, st, t₁, tps, σ', st', hp, hle, hI, h => by
    have hp' := List.pairwise_cons.1 hp
    simp only [proLoop] at h
    cases hn : Ext.nu X st σ.len t (fixedEvents X (true, σ.len, t)) with
    | none =>
      simp only [enforcer, hn] at h
      exact absurd (proLoop_none X Cau Sup ts σ h) (by simp)
    | some x =>
      obtain ⟨st'', o⟩ := x
      cases o with
      | none =>
        simp only [enforcer, hn] at h
        rw [nu_none X hn] at h
        obtain ⟨t₁', ext, hI', ht⟩ := proLoop_inv ts hp'.2 (fun t' ht' => hle t' (List.mem_cons_of_mem _ ht')) hI h
        exact ⟨t₁', ext, hI', ht.imp_right (List.mem_cons_of_mem _)⟩
      | some CN =>
        obtain ⟨C, N⟩ := CN
        simp only [enforcer, hn] at h
        split_ifs at h with hC
        · simp only [shown_empty] at h
          obtain ⟨σ₁, hσ₁, h⟩ := Option.bind_eq_some_iff.1 h
          have hsat := nu_some X hn
          have hst := saturate_state X hsat
          obtain ⟨he, hseq, hout⟩ := hI
          have hlen : σ.len = (tps.map (·.1)).length := by rw [len_fin hseq]; simp
          let tp : TP Voc := ⟨st.T, st.Ω, true, σ.len, t, fixedEvents X (true, σ.len, t),
            required X st t (.ts, t) ∪ required X st t (.tp, σ.len), st''.Ω, C, N⟩
          have hI₁ : InvW X Cau In σ₁ st'' t (tps ++ [(tp, toDB C)]) := by
            refine ⟨?_, ?_, ?_⟩
            · rw [List.map_append, hst]
              refine ends_snoc X tp he rfl rfl (by simp [tp, hlen]) (hle t List.mem_cons_self)
                (Set.union_subset (required_sub X _ _ _) (required_sub X _ _ _)) ?_
              rw [Nat.zero_add, ← hlen, ← hst]; exact hsat
            · rw [snoc?_seq hseq hσ₁]; simp [tp]
            · intro p hp
              rcases List.mem_append.1 hp with hp | hp
              · exact hout p hp
              · simp only [List.mem_singleton] at hp; subst hp
                exact ⟨⟨∅, Set.empty_subset _, by simp [tp, TP.at], by simp [tp], hC⟩, Set.subset_union_right, fun _ => Set.subset_union_left⟩
          obtain ⟨t₁', ext, hI', ht⟩ := proLoop_inv ts hp'.2 (fun t' ht' => hp'.1 t' ht') hI₁ h
          refine ⟨t₁', _ :: ext, by simpa using hI', ?_⟩
          exact ht.elim (fun e => .inr (e ▸ List.mem_cons_self)) (fun h => .inr (List.mem_cons_of_mem _ h))
        · exact absurd (proLoop_none X Cau Sup ts σ h) (by simp)

theorem inf_mono {ρ : Trace Voc.toSignature} (hρ : ρ.length = ⊤) (i : ℕ) : ρ.τ i ≤ ρ.τ (i + 1) := by
  cases hs : ρ.seq with
  | fin l => simp [Trace.length, hs, Seq.length] at hρ
  | inf f =>
    have := ρ.mono i (f i) (f (i + 1)) (by simp [hs, Seq.get?]) (by simp [hs, Seq.get?])
    simpa [Trace.τ, hs, Seq.get?] using this

theorem proRange_spec {ρ : Trace Voc.toSignature} (hρ : ρ.length = ⊤) (i : ℕ) :
    (proRange ρ i).Pairwise (· ≤ ·) ∧
      ∀ t ∈ proRange ρ i, ρ.τ i ≤ t ∧ t < ρ.τ (i + 1) := by
  have hc : ((i + 1 : ℕ) : ℕ∞) < ρ.length := by rw [hρ]; exact ENat.coe_lt_top _
  have hm := inf_mono hρ i
  simp only [proRange, hc, if_true]
  refine ⟨(List.pairwise_lt_range' (s := ρ.τ i) (n := ρ.τ (i + 1) - ρ.τ i)).imp le_of_lt, fun t ht => ?_⟩
  rw [List.mem_range'_1] at ht
  omega

/-- One iteration of the outer loop extends the chain by at least the time-point of the input. -/
theorem iter_inv {ρ : Trace Voc.toSignature} (hρ : ρ.length = ⊤) (k : ℕ) {σ0 : Trace Voc.toSignature}
    {st0 : XState Voc} {t₁ : ℕ} {tps : List (TP Voc × DB Voc.toSignature)} (hI : InvW X Cau In σ0 st0 t₁ tps)
    (ht₁ : t₁ ≤ ρ.τ k) (hIn : ∀ k, ρ.D k ⊆ In) {σ : Trace Voc.toSignature} {st : XState Voc}
    (h : iter (enforcer X Cau Sup) ρ k (some st0, σ0) = some (some st, σ)) :
    ∃ t₁' x ext, InvW X Cau In σ st t₁' (tps ++ x :: ext) ∧ t₁' ≤ ρ.τ (k + 1) := by
  simp only [iter, enforcer, raw_eq] at h
  cases hm : Ext.mu X st0 σ0.len (ρ.τ k) (raw '' ρ.D k ∪ fixedEvents X (false, σ0.len, (ρ.τ k))) with
  | none =>
    simp only [hm] at h
    obtain ⟨σ1, _, h⟩ := Option.bind_eq_some_iff.1 h
    exact absurd (proLoop_none X Cau Sup _ _ h) (by simp)
  | some x =>
    obtain ⟨st', C, N⟩ := x
    simp only [hm] at h
    split_ifs at h with hCN
    · obtain ⟨σ1, hσ1, h⟩ := Option.bind_eq_some_iff.1 h
      have hsat : Ext.Saturate X false σ0.len st0.T st0.Ω (ρ.τ k) (raw '' ρ.D k ∪ fixedEvents X (false, σ0.len, ρ.τ k))
          (required X st0 (ρ.τ k) (.tp, σ0.len)) = some (st', C, N) := hm
      have hst := saturate_state X hsat
      obtain ⟨he, hseq, hout⟩ := hI
      have hlen : σ0.len = (tps.map (·.1)).length := by rw [len_fin hseq]; simp
      let tp : TP Voc := ⟨st0.T, st0.Ω, false, σ0.len, ρ.τ k, raw '' ρ.D k ∪ fixedEvents X (false, σ0.len, ρ.τ k),
        required X st0 (ρ.τ k) (.tp, σ0.len), st'.Ω, C, N⟩
      have hI₁ : InvW X Cau In σ1 st' (ρ.τ k) (tps ++ [(tp, (ρ.D k \ toDB N) ∪ toDB C)]) := by
        refine ⟨?_, ?_, ?_⟩
        · rw [List.map_append, hst]
          refine ends_snoc X tp he rfl rfl (by simp [tp, hlen]) ht₁ (required_sub X _ _ _) ?_
          rw [Nat.zero_add, ← hlen, ← hst]; exact hsat
        · rw [snoc?_seq hseq hσ1]; simp [tp, shown_empty]
        · intro p hp
          rcases List.mem_append.1 hp with hp | hp
          · exact hout p hp
          · simp only [List.mem_singleton] at hp; subst hp
            exact ⟨⟨ρ.D k, hIn k, rfl, rfl, hCN.1⟩, subset_rfl, fun h => by cases h⟩
      obtain ⟨hpw, hr⟩ := proRange_spec hρ k
      obtain ⟨t₁', ext, hI', ht⟩ := proLoop_inv X Cau Sup _ hpw (fun t ht => (hr t ht).1) hI₁ h
      refine ⟨t₁', _, ext, by simpa using hI', ?_⟩
      rcases ht with rfl | ht
      · exact inf_mono hρ k
      · exact (hr t₁' ht).2.le
    · obtain ⟨σ1, _, h⟩ := Option.bind_eq_some_iff.1 h
      exact absurd (proLoop_none X Cau Sup _ _ h) (by simp)

theorem iter_none (ρ : Trace Voc.toSignature) (k : ℕ) (σ0 : Trace Voc.toSignature) {s : Option (XState Voc)}
    {σ : Trace Voc.toSignature} (h : iter (enforcer X Cau Sup) ρ k (none, σ0) = some (s, σ)) : s = none := by
  simp only [iter, enforcer, raw_eq] at h
  obtain ⟨σ1, _, h⟩ := Option.bind_eq_some_iff.1 h
  exact proLoop_none X Cau Sup _ _ h

theorem run_inv {ρ : Trace Voc.toSignature} (hρ : ρ.length = ⊤) : ∀ (k : ℕ) {σ : Trace Voc.toSignature}
    {st : XState Voc}, runA (enforcer X Cau Sup) ρ k = some (some st, σ) → ∃ t₁, Inv X Cau (inputs ρ) σ st t₁ ∧ t₁ ≤ ρ.τ k
  | 0, σ, st, h => by
    simp only [runA] at h
    injection h with h; injection h with h1 h2
    have h1 : some ⟨fun _ => ∅, ∅⟩ = some st := h1
    injection h1 with h1
    subst h1 h2
    exact ⟨0, ⟨[], ⟨rfl, rfl, rfl⟩, rfl, by simp⟩, Nat.zero_le _⟩
  | k + 1, σ, st, h => by
    simp only [runA] at h
    obtain ⟨⟨s0, σ0⟩, h0, h⟩ := Option.bind_eq_some_iff.1 h
    cases s0 with
    | none => exact absurd (iter_none X Cau Sup ρ k σ0 h) (by simp)
    | some st0 =>
      obtain ⟨t₁, ⟨tps, hI⟩, ht₁⟩ := run_inv hρ k h0
      obtain ⟨t₁', _, _, hI', ht⟩ := iter_inv X Cau Sup hρ k hI ht₁ (fun k _ h => ⟨k, h⟩) h
      exact ⟨t₁', ⟨_, hI'⟩, ht⟩

/-- **A finite database can be appended to the output after a chain, at a time not before its end.** -/
theorem snoc_ok {σ : Trace Voc.toSignature} {st : XState Voc} {t₁ : ℕ} {tps : List (TP Voc × DB Voc.toSignature)}
    (hI : InvW X Cau In σ st t₁ tps) {τ : ℕ} (ht : t₁ ≤ τ) {D : DB Voc.toSignature} (hD : D.Finite) :
    ∃ σ', σ.snoc? τ D = some σ' := by
  obtain ⟨he, hseq, _⟩ := hI
  have hc : σ.CanSnoc τ D := by
    refine ⟨⟨_, hseq⟩, hD, fun τ' hτ' => ?_⟩
    simp only [Trace.lastTs?, hseq, Option.mem_def, Option.map_eq_some_iff] at hτ'
    obtain ⟨⟨τ'', D'⟩, hl, rfl⟩ := hτ'
    have hl' : (tps.map (·.1)).getLast? = (tps.getLast?).map (·.1) := by simp [List.getLast?_map]
    have hl2 : (tps.map fun p => (p.1.τ, p.2)).getLast? = (tps.getLast?).map fun p => (p.1.τ, p.2) := by
      simp [List.getLast?_map]
    rw [hl2, Option.map_eq_some_iff] at hl
    obtain ⟨q, hq, hq'⟩ := hl
    have := ends_last X he q.1 (by rw [hl', hq]; rfl)
    simp only [Prod.mk.injEq] at hq'
    rw [← hq'.1, this]; exact ht
  exact ⟨_, by rw [Trace.snoc?_eq, dif_pos hc]⟩

theorem D_fin (ρ : Trace Voc.toSignature) (k : ℕ) : (ρ.D k).Finite := by
  unfold Trace.D
  cases h : ρ.seq.get? k with
  | none => exact Set.finite_empty
  | some p => exact ρ.finite k p h

end EnfflashVerified.Trace
