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
open Draft (Vocabulary Program Item Clause Interpretation Tables REv Eval Interp rows window Col Sign SecKind DKind Term Atom Filter Val EGuard EGuards GArg Label Formula Str
  WorkingSet evalList? Enforcer DB DBOf InDB shown Event repeatUntilUnchanged)
open EnfflashVerified.EfNew (Trace Seq runA proLoop proRange iter)
open EnfflashCore EnfflashCore.Ext

variable {Voc : Vocabulary} (X : XProgram Voc)
variable {In : Set (Draft.Event Voc.toSignature)}

/-- The state before the time-point `n` of the chain `tps` that ends with `st`. -/
def stateAt (tps : List (TP Voc × DB Voc.toSignature)) (st : XState Voc) (n : ℕ) : XState Voc :=
  match tps[n]? with
  | some p => ⟨p.1.T, p.1.Ω⟩
  | none => st

/-- The log of the calls of `ν`: their time, and the number of time-points before them. -/
def NuLog (tps : List (TP Voc × DB Voc.toSignature)) (st : XState Voc) (nus : List (ℕ × ℕ)) : Prop :=
  ∀ e ∈ nus, e.2 ≤ tps.length ∧
    ((∃ p, tps[e.2]? = some p ∧ p.1.last = true ∧ p.1.τ = e.1) ∨
      (required X (stateAt tps st e.2) e.1 (.ts, e.1) = ∅ ∧
        {o | (o, (DKind.tp, e.2)) ∈ (stateAt tps st e.2).Ω} = ∅)) ∧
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
    (h : NuLog X tps st nus) {t : ℕ} (hle : ∀ p ∈ tps, p.1.τ ≤ t)
    (hr : required X st t (.ts, t) = ∅ ∧ {o | (o, (DKind.tp, tps.length)) ∈ st.Ω} = ∅) :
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

/-- Every time-point that `ν` inserted is in the log, with its time and number. -/
def LastLog (tps : List (TP Voc × DB Voc.toSignature)) (nus : List (ℕ × ℕ)) : Prop :=
  ∀ i p, tps[i]? = some p → p.1.last = true → (p.1.τ, i) ∈ nus

theorem lastlog_snoc {tps : List (TP Voc × DB Voc.toSignature)} {nus : List (ℕ × ℕ)}
    (h : LastLog tps nus) (p : TP Voc × DB Voc.toSignature) (hp : p.1.last = false) :
    LastLog (tps ++ [p]) nus := by
  intro i q hq hl
  by_cases hi : i < tps.length
  · rw [List.getElem?_append_left hi] at hq; exact h i q hq hl
  · rw [List.getElem?_append_right (by omega)] at hq
    have : i - tps.length = 0 := by
      have := (List.getElem?_eq_some_iff.1 hq).1; simp at this; omega
    rw [this] at hq
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hq
    subst hq; rw [hp] at hl; cases hl

theorem lastlog_app {tps : List (TP Voc × DB Voc.toSignature)} {nus : List (ℕ × ℕ)}
    (h : LastLog tps nus) (nus' : List (ℕ × ℕ)) : LastLog tps (nus ++ nus') :=
  fun i p hp hl => List.mem_append_left _ (h i p hp hl)

theorem lastlog_ins {tps : List (TP Voc × DB Voc.toSignature)} {nus : List (ℕ × ℕ)}
    (h : LastLog tps nus) (p : TP Voc × DB Voc.toSignature) {t : ℕ} (hτ : p.1.τ = t) :
    LastLog (tps ++ [p]) (nus ++ [(t, tps.length)]) := by
  intro i q hq hl
  by_cases hi : i < tps.length
  · rw [List.getElem?_append_left hi] at hq; exact List.mem_append_left _ (h i q hq hl)
  · rw [List.getElem?_append_right (by omega)] at hq
    have h0 : i - tps.length = 0 := by
      have := (List.getElem?_eq_some_iff.1 hq).1; simp at this; omega
    rw [h0] at hq
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hq
    subst hq
    have : i = tps.length := by omega
    subst this; rw [hτ]; simp

theorem nu_none_req {st st' : XState Voc} {len τ : ℕ} {D : Set (REv Voc)}
    (h : Ext.nu X st len τ D = some (st', none)) :
    required X st τ (.ts, τ) = ∅ ∧ {o | (o, (DKind.tp, len)) ∈ st.Ω} = ∅ := by
  unfold Ext.nu at h
  split at h
  · next hc => exact hc
  · simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨_, _, _, h⟩ := h; cases h

variable (Cau Sup : Set Voc.ℰ)

/-- **The inner loop logs its calls of `ν`.** -/
theorem proLoop_log : ∀ (ts : List ℕ) {σ : Trace Voc.toSignature} {st : XState Voc} {t₁ : ℕ}
    {tps : List (TP Voc × DB Voc.toSignature)} {nus : List (ℕ × ℕ)}
    {σ' : Trace Voc.toSignature} {st' : XState Voc},
    ts.Pairwise (· < ·) → (∀ t ∈ ts, t₁ ≤ t) → (∀ e ∈ nus, ∀ t ∈ ts, e.1 < t) →
    InvW X Cau In σ st t₁ tps → NuLog X tps st nus → LastLog tps nus →
    proLoop (enforcer X Cau Sup) ts (some st, σ) = some (some st', σ') →
    ∃ t₁' ext nus', InvW X Cau In σ' st' t₁' (tps ++ ext) ∧ NuLog X (tps ++ ext) st' (nus ++ nus') ∧
      LastLog (tps ++ ext) (nus ++ nus') ∧
      (∀ t ∈ ts, ∃ n, (t, n) ∈ nus') ∧ (∀ e ∈ nus', e.1 ∈ ts) ∧ (t₁' = t₁ ∨ t₁' ∈ ts) ∧
      ∀ p ∈ ext, p.1.last = true
  | [], _, _, _, _, _, _, _, _, _, _, hI, hL, hLL, h => by
    simp only [proLoop] at h
    injection h with h; injection h with h1 h2; injection h1 with h1
    subst h1 h2
    exact ⟨_, [], [], by simpa using hI, by simpa using hL, by simpa using hLL, by simp, by simp, .inl rfl, by simp⟩
  | t :: ts, σ, st, t₁, tps, nus, σ', st', hp, hle, hnus, hI, hL, hLL, h => by
    have hp' := List.pairwise_cons.1 hp
    have hle' : ∀ q ∈ tps, q.1.τ ≤ t := fun q hq =>
      ((ends_le X hI.1).2 q.1 (List.mem_map_of_mem hq)).trans (hle t List.mem_cons_self)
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
        have hlen : σ.len = tps.length := by rw [len_fin hI.2.1]; simp
        have hreq := nu_none_req X hn
        rw [hlen] at hreq
        have he := nu_none X hn
        subst he
        have hL₁ := nulog_none X hL hle' hreq
        obtain ⟨t₁', ext, nus', hI', hL', hLL', hcov, hin, ht, hla⟩ := proLoop_log ts hp'.2
          (fun t' ht' => hle t' (List.mem_cons_of_mem _ ht'))
          (fun e he t' ht' => by
            rcases List.mem_append.1 he with he | he
            · exact hnus e he t' (List.mem_cons_of_mem _ ht')
            · simp only [List.mem_singleton] at he; subst he; exact hp'.1 t' ht')
          hI hL₁ (lastlog_app hLL _) h
        refine ⟨t₁', ext, (t, tps.length) :: nus', by simpa using hI', by simpa using hL',
          by simpa using hLL', ?_, ?_,
          ht.imp_right (List.mem_cons_of_mem _), hla⟩
        · intro t' ht'
          rcases List.mem_cons.1 ht' with rfl | ht'
          · exact ⟨_, List.mem_cons_self⟩
          · obtain ⟨n, hn'⟩ := hcov t' ht'; exact ⟨n, List.mem_cons_of_mem _ hn'⟩
        · intro e he
          rcases List.mem_cons.1 he with rfl | he
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (hin e he)
      | some CN =>
        obtain ⟨C, N⟩ := CN
        simp only [enforcer, hn] at h
        split_ifs at h with hC
        · simp only [shown_empty] at h
          obtain ⟨σ₁, hσ₁, h⟩ := Option.bind_eq_some_iff.1 h
          have hI₁ := nu_inv X Cau hI (hle t List.mem_cons_self) hn hσ₁ hC
          have hlen : σ.len = tps.length := by rw [len_fin hI.2.1]; simp
          have hL₁ := nulog_ins X (st' := st'') hL hle' (fun e he => hnus e he t List.mem_cons_self)
            (⟨st.T, st.Ω, true, σ.len, t, fixedEvents X (true, σ.len, t),
              required X st t (.ts, t) ∪ required X st t (.tp, σ.len), st''.Ω, C, N⟩, toDB C)
            rfl rfl rfl rfl
          have hLL₁ := lastlog_ins hLL
            (⟨st.T, st.Ω, true, σ.len, t, fixedEvents X (true, σ.len, t),
              required X st t (.ts, t) ∪ required X st t (.tp, σ.len), st''.Ω, C, N⟩, toDB C)
            (t := t) rfl
          obtain ⟨t₁', ext, nus', hI', hL', hLL', hcov, hin, ht, hla⟩ := proLoop_log ts hp'.2
            (fun t' ht' => (hp'.1 t' ht').le)
            (fun e he t' ht' => by
              rcases List.mem_append.1 he with he | he
              · exact hnus e he t' (List.mem_cons_of_mem _ ht')
              · simp only [List.mem_singleton] at he; subst he; exact hp'.1 t' ht')
            hI₁ hL₁ hLL₁ h
          refine ⟨t₁', _ :: ext, (t, tps.length) :: nus', by simpa using hI', by simpa using hL',
            by simpa using hLL', ?_, ?_, ?_, List.forall_mem_cons.2 ⟨rfl, hla⟩⟩
          · intro t' ht'
            rcases List.mem_cons.1 ht' with rfl | ht'
            · exact ⟨_, List.mem_cons_self⟩
            · obtain ⟨n, hn'⟩ := hcov t' ht'; exact ⟨n, List.mem_cons_of_mem _ hn'⟩
          · intro e he
            rcases List.mem_cons.1 he with rfl | he
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (hin e he)
          · exact ht.elim (fun e => .inr (e ▸ List.mem_cons_self)) (fun h => .inr (List.mem_cons_of_mem _ h))
        · exact absurd (proLoop_none X Cau Sup ts σ h) (by simp)

/-- **One iteration logs its calls of `ν`**: one for each time from that of its input to that of
    the next; its first time-point is that of its input. -/
theorem iter_log {ρ : Trace Voc.toSignature} (hρ : ρ.length = ⊤) (k : ℕ) {σ0 : Trace Voc.toSignature}
    {st0 : XState Voc} {t₁ : ℕ} {tps : List (TP Voc × DB Voc.toSignature)} {nus : List (ℕ × ℕ)}
    (hI : InvW X Cau In σ0 st0 t₁ tps) (hL : NuLog X tps st0 nus) (hLL : LastLog tps nus)
    (hnus : ∀ e ∈ nus, e.1 < ρ.τ k)
    (ht₁ : t₁ ≤ ρ.τ k) (hIn : ∀ k, ρ.D k ⊆ In) {σ : Trace Voc.toSignature} {st : XState Voc}
    (h : iter (enforcer X Cau Sup) ρ k (some st0, σ0) = some (some st, σ)) :
    ∃ t₁' x ext nus', InvW X Cau In σ st t₁' (tps ++ x :: ext) ∧ NuLog X (tps ++ x :: ext) st (nus ++ nus') ∧
      LastLog (tps ++ x :: ext) (nus ++ nus') ∧ t₁' ≤ ρ.τ (k + 1) ∧ x.1.τ = ρ.τ k ∧
      (∀ t, ρ.τ k ≤ t → t < ρ.τ (k + 1) → ∃ n, (t, n) ∈ nus') ∧
      (∀ e ∈ nus', ρ.τ k ≤ e.1 ∧ e.1 < ρ.τ (k + 1)) ∧
      x.1.last = false ∧ ∀ p ∈ ext, p.1.last = true := by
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
      simp only [shown_empty] at hσ1
      have hI₁ := mu_inv X Cau hI ht₁ hm hσ1 (hIn k) hCN.1
      have hL₁ := nulog_snoc X (st' := st') hL
        (⟨st0.T, st0.Ω, false, σ0.len, ρ.τ k, raw '' ρ.D k ∪ fixedEvents X (false, σ0.len, ρ.τ k),
          required X st0 (ρ.τ k) (.tp, σ0.len), st'.Ω, C, N⟩, (ρ.D k \ toDB N) ∪ toDB C)
        hnus rfl rfl
      have hm' := inf_mono hρ k
      have hpw : (proRange ρ k).Pairwise (· < ·) := by
        have hc : ((k + 1 : ℕ) : ℕ∞) < ρ.length := by rw [hρ]; exact ENat.coe_lt_top _
        simp only [proRange, hc, if_true]
        exact List.pairwise_lt_range'
      obtain ⟨_, hr⟩ := proRange_spec hρ k
      have hLL₁ := lastlog_snoc hLL
        (⟨st0.T, st0.Ω, false, σ0.len, ρ.τ k, raw '' ρ.D k ∪ fixedEvents X (false, σ0.len, ρ.τ k),
          required X st0 (ρ.τ k) (.tp, σ0.len), st'.Ω, C, N⟩, (ρ.D k \ toDB N) ∪ toDB C) rfl
      obtain ⟨t₁', ext, nus', hI', hL', hLL', hcov, hin, ht, hla⟩ := proLoop_log X Cau Sup _ hpw
        (fun t ht => (hr t ht).1) (fun e he t ht => (hnus e he).trans_le (hr t ht).1) hI₁ hL₁ hLL₁ h
      refine ⟨t₁', _, ext, nus', by simpa using hI', by simpa using hL', by simpa using hLL', ?_, rfl,
        ?_, ?_, rfl, hla⟩
      · rcases ht with rfl | ht
        · exact hm'
        · exact (hr t₁' ht).2.le
      · intro t h1 h2
        apply hcov
        have hc : ((k + 1 : ℕ) : ℕ∞) < ρ.length := by rw [hρ]; exact ENat.coe_lt_top _
        simp only [proRange, hc, if_true, List.mem_range'_1]
        omega
      · intro e he
        exact hr e.1 (hin e he)
    · obtain ⟨σ1, _, h⟩ := Option.bind_eq_some_iff.1 h
      exact absurd (proLoop_none X Cau Sup _ _ h) (by simp)

end EnfflashVerified.Trace
