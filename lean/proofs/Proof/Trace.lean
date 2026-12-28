/-
  A run of the semantics (`runSpec`) as its sequence of committed time-points. Each step
  that inserts a time-point saturates (`Ext.Saturate`) from the tables and duties left by
  the previous one, and commits (`Chain`); the times do not decrease, and the outputs are
  the events caused and suppressed at these time-points (`runSpec_chain`). From new
  tables, the tables before the time-point `i` are `Mean.tabs` (`chain_tabs`).
-/
import Proof.RunMean
import EnfflashCore.EngineRun

namespace EnfflashVerified.Trace
open Draft (Vocabulary Program Item Clause Interpretation Tables REv Eval Interp rows window Col Sign SecKind DKind Term Atom Filter Val EGuard EGuards GArg Label Formula Str
  WorkingSet evalList? Enforcer DB DBOf InDB shown Event repeatUntilUnchanged)
open EnfflashVerified.EfNew (Trace Seq runA proLoop proRange iter)
open EnfflashCore EnfflashCore.Ext

variable {Voc : Vocabulary}

/-- A committed time-point: the tables and duties before, whether it ends its time, the
    number of time-points before it, its time and events, the duties required, and the duties
    after and the events caused and suppressed. -/
structure TP (Voc : Vocabulary) where
  T : Tables Voc
  Ω : Duties Voc
  last : Bool
  len : ℕ
  τ : ℕ
  D : Set (REv Voc)
  O : Set (Duty Voc)
  Ω' : Duties Voc
  C : Set (REv Voc)
  N : Set (REv Voc)

/-- Its place in the output. -/
def TP.at (p : TP Voc) : Place := (p.last, p.len, p.τ)

variable (X : XProgram Voc)

/-- The time-points follow one another from the tables `T` and duties `Ω`, after the time
    `t₀` and the `n` time-points before. -/
def Chain : Tables Voc → Duties Voc → ℕ → ℕ → List (TP Voc) → Prop
  | _, _, _, _, [] => True
  | T, Ω, t₀, n, t :: ts => t.T = T ∧ t.Ω = Ω ∧ t.len = n ∧ t₀ ≤ t.τ ∧
      t.O ⊆ {o | ∃ k, (o, k) ∈ Ω} ∧
      Ext.Saturate X t.last n T Ω t.τ t.D t.O = some (⟨commit X T t.τ t.D t.C t.N, t.Ω'⟩, t.C, t.N) ∧
      Chain (commit X T t.τ t.D t.C t.N) t.Ω' t.τ (n + 1) ts

theorem chain_weaken {T : Tables Voc} {Ω : Duties Voc} {t₀ t₁ n : ℕ} (h : t₀ ≤ t₁) :
    ∀ {tps : List (TP Voc)}, Chain X T Ω t₁ n tps → Chain X T Ω t₀ n tps
  | [], _ => trivial
  | _ :: _, ⟨h1, h2, h3, h4, h5⟩ => ⟨h1, h2, h3, h.trans h4, h5⟩

theorem saturate_state {last : Bool} {len : ℕ} {T : Tables Voc} {Ω : Duties Voc} {τ : ℕ}
    {D : Set (REv Voc)} {O : Set (Duty Voc)} {s' : XState Voc} {C N : Set (REv Voc)}
    (h : Ext.Saturate X last len T Ω τ D O = some (s', C, N)) : s' = ⟨commit X T τ D C N, s'.Ω⟩ := by
  unfold Ext.Saturate at h
  simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
  obtain ⟨x, _, h1, h2⟩ := h
  subst h1; rw [h2]

theorem required_sub (s : XState Voc) (τ : ℕ) (k : DKind × ℕ) :
    required X s τ k ⊆ {o | ∃ k, (o, k) ∈ s.Ω} := fun _ h => ⟨k, h.1⟩

theorem chain_mem : ∀ {T : Tables Voc} {Ω : Duties Voc} {t₀ n : ℕ} {ts : List (TP Voc)},
    Chain X T Ω t₀ n ts → ∀ t ∈ ts,
      Ext.Saturate X t.last t.len t.T t.Ω t.τ t.D t.O =
        some (⟨commit X t.T t.τ t.D t.C t.N, t.Ω'⟩, t.C, t.N) ∧ t.O ⊆ {o | ∃ k, (o, k) ∈ t.Ω}
  | _, _, _, _, [], _, _, h => by cases h
  | _, _, _, _, t :: ts, ⟨h1, h2, h3, _, h5, h6, h7⟩, t', ht' => by
    rcases List.mem_cons.1 ht' with rfl | ht'
    · rw [h1, h2, h3]; exact ⟨h6, h5⟩
    · exact chain_mem h7 t' ht'

theorem chain_next : ∀ {T : Tables Voc} {Ω : Duties Voc} {t₀ n : ℕ} {ts : List (TP Voc)},
    Chain X T Ω t₀ n ts → ∀ i t t', ts[i]? = some t → ts[i + 1]? = some t' →
      t'.T = commit X t.T t.τ t.D t.C t.N ∧ t'.Ω = t.Ω' ∧ t.τ ≤ t'.τ ∧ t'.len = t.len + 1
  | _, _, _, _, [], _, _, _, _, h, _ => by cases h
  | _, _, _, _, t :: ts, ⟨h1, h2, h3, _, _, _, h7⟩, 0, t₁, t', h, h' => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h; subst h
    simp only [List.getElem?_cons_succ] at h'
    cases ts with
    | nil => cases h'
    | cons u us =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h'; subst h'
      obtain ⟨g1, g2, g3, g4, _⟩ := h7
      rw [g1, g2, g3, h1, h3]; exact ⟨rfl, rfl, g4, rfl⟩
  | _, _, _, _, t :: ts, ⟨_, _, _, _, _, _, h7⟩, i + 1, t₁, t', h, h' => by
    simp only [List.getElem?_cons_succ] at h h'
    exact chain_next h7 i t₁ t' h h'

theorem chain_head {T : Tables Voc} {Ω : Duties Voc} {t₀ n : ℕ} {ts : List (TP Voc)}
    (h : Chain X T Ω t₀ n ts) {t : TP Voc} (ht : ts[0]? = some t) : t.T = T ∧ t.Ω = Ω ∧ t.len = n := by
  cases ts with
  | nil => cases ht
  | cons u us =>
    simp only [List.getElem?_cons_zero, Option.some.injEq] at ht; subst ht
    exact ⟨h.1, h.2.1, h.2.2.1⟩

/-- The times, events, caused and suppressed events of the time-points, as sequences. -/
def τs (ts : List (TP Voc)) (i : ℕ) : ℕ := (ts[i]?.map (·.τ)).getD (ts.map (·.τ)).sum
def Ds (ts : List (TP Voc)) (i : ℕ) : Set (REv Voc) := (ts[i]?.map (·.D)).getD ∅
def Cs (ts : List (TP Voc)) (i : ℕ) : Set (REv Voc) := (ts[i]?.map (·.C)).getD ∅
def Ns (ts : List (TP Voc)) (i : ℕ) : Set (REv Voc) := (ts[i]?.map (·.N)).getD ∅

theorem seqs_of {ts : List (TP Voc)} {i : ℕ} {t : TP Voc} (h : ts[i]? = some t) :
    τs ts i = t.τ ∧ Ds ts i = t.D ∧ Cs ts i = t.C ∧ Ns ts i = t.N := by
  simp [τs, Ds, Cs, Ns, h]

/-- **From new tables, the tables before the time-point `i` are `tabs`.** -/
theorem chain_tabs {Ω : Duties Voc} {t₀ : ℕ} {ts : List (TP Voc)} (h : Chain X (fun _ => ∅) Ω t₀ 0 ts) :
    ∀ i t, ts[i]? = some t → t.T = Mean.tabs X (τs ts) (Ds ts) (Cs ts) (Ns ts) i ∧ t.len = i
  | 0, t, ht => by
    obtain ⟨h1, _, h3⟩ := chain_head X h ht
    exact ⟨h1, h3⟩
  | i + 1, t', ht' => by
    obtain ⟨t, ht⟩ : ∃ t, ts[i]? = some t := by
      have hi : i < ts.length := by have := (List.getElem?_eq_some_iff.1 ht').1; omega
      exact ⟨ts[i], List.getElem?_eq_getElem hi⟩
    obtain ⟨e1, e2⟩ := chain_tabs h i t ht
    obtain ⟨n1, _, _, n4⟩ := chain_next X h i t t' ht ht'
    refine ⟨?_, by rw [n4, e2]⟩
    rw [n1, e1]
    simp only [Mean.tabs, τs, Ds, Cs, Ns, ht, Option.map_some, Option.getD_some]

theorem chain_le {T : Tables Voc} {Ω : Duties Voc} {t₀ n : ℕ} {ts : List (TP Voc)}
    (h : Chain X T Ω t₀ n ts) : ∀ i j : ℕ, i ≤ j → ∀ t t' : TP Voc, ts[i]? = some t → ts[j]? = some t' →
      t.τ ≤ t'.τ := by
  intro i j hij
  induction hij with
  | refl => intro t t' h1 h2; rw [h1] at h2; cases h2; exact le_rfl
  | @step j hij ih =>
    intro t t' h1 h2
    have hj : j < ts.length := by have := (List.getElem?_eq_some_iff.1 h2).1; omega
    obtain ⟨u, hu⟩ : ∃ u, ts[j]? = some u := ⟨ts[j], List.getElem?_eq_getElem hj⟩
    exact (ih t u h1 hu).trans (chain_next X h j u t' hu h2).2.2.1

theorem τs_mono {T : Tables Voc} {Ω : Duties Voc} {t₀ n : ℕ} {ts : List (TP Voc)}
    (h : Chain X T Ω t₀ n ts) : Monotone (τs ts) := by
  intro i j hij
  have hsum : ∀ k (t : TP Voc), ts[k]? = some t → t.τ ≤ (ts.map (·.τ)).sum := fun k t hk =>
    List.le_sum_of_mem (List.mem_map_of_mem (List.mem_of_getElem? hk))
  simp only [τs]
  cases hi : ts[i]? with
  | none =>
    have : ts[j]? = none := List.getElem?_eq_none (by
      have := List.getElem?_eq_none_iff.1 hi; omega)
    simp [this]
  | some t =>
    cases hj : ts[j]? with
    | none => simpa using hsum i t hi
    | some t' => simpa using chain_le X h i j hij t t' hi hj

/-- If each saturation from signed duties gives `Q` and signed duties, every time-point of a
    chain from signed duties has `Q`. -/
theorem chain_keeps (Q : Bool → ℕ → Tables Voc → ℕ → Set (REv Voc) → Ext.Acts Voc → Prop)
    (hstep : ∀ last len T Ω τ D O (s' : XState Voc) C N, O ⊆ {o | ∃ k, (o, k) ∈ Ω} →
      (∀ o ∈ Ω, Keep.Due X o.1.sign o.1.event) →
      Ext.Saturate X last len T Ω τ D O = some (s', C, N) → Q last len T τ D (s'.Ω, C, N) ∧ Keep.StateOk X s') :
    ∀ {T : Tables Voc} {Ω : Duties Voc} {t₀ n : ℕ} {ts : List (TP Voc)}, Chain X T Ω t₀ n ts →
      (∀ o ∈ Ω, Keep.Due X o.1.sign o.1.event) → ∀ t ∈ ts, Q t.last t.len t.T t.τ t.D (t.Ω', t.C, t.N)
  | _, _, _, _, [], _, _, _, h => by cases h
  | _, _, _, _, t :: ts, ⟨h1, h2, h3, _, h5, h6, h7⟩, hΩ, t', ht' => by
    obtain ⟨hq, hs⟩ := hstep _ _ _ _ _ _ _ _ _ _ h5 hΩ h6
    rcases List.mem_cons.1 ht' with rfl | ht'
    · rw [h1, h3]; exact hq
    · exact chain_keeps Q hstep h7 hs t' ht'

/-- A chain from `T`, `Ω`, after `t₀` and `n` time-points, that ends with the tables `T'` and
    duties `Ω'`, its last time-point at `t₁`. -/
def Ends : Tables Voc → Duties Voc → ℕ → ℕ → List (TP Voc) → Tables Voc → Duties Voc → ℕ → Prop
  | T, Ω, t₀, _, [], T', Ω', t₁ => T' = T ∧ Ω' = Ω ∧ t₁ = t₀
  | T, Ω, t₀, n, t :: ts, T', Ω', t₁ => (t.T = T ∧ t.Ω = Ω ∧ t.len = n ∧ t₀ ≤ t.τ ∧
      t.O ⊆ {o | ∃ k, (o, k) ∈ Ω} ∧
      Ext.Saturate X t.last n T Ω t.τ t.D t.O = some (⟨commit X T t.τ t.D t.C t.N, t.Ω'⟩, t.C, t.N)) ∧
      Ends (commit X T t.τ t.D t.C t.N) t.Ω' t.τ (n + 1) ts T' Ω' t₁

theorem ends_chain : ∀ {T : Tables Voc} {Ω : Duties Voc} {t₀ n : ℕ} {ts : List (TP Voc)} {T' Ω' t₁},
    Ends X T Ω t₀ n ts T' Ω' t₁ → Chain X T Ω t₀ n ts
  | _, _, _, _, [], _, _, _, _ => trivial
  | _, _, _, _, _ :: _, _, _, _, ⟨⟨h1, h2, h3, h4, h5, h6⟩, h7⟩ => ⟨h1, h2, h3, h4, h5, h6, ends_chain h7⟩

theorem ends_snoc : ∀ {T : Tables Voc} {Ω : Duties Voc} {t₀ n : ℕ} {ts : List (TP Voc)} {T' Ω' t₁}
    (t : TP Voc), Ends X T Ω t₀ n ts T' Ω' t₁ →
    t.T = T' → t.Ω = Ω' → t.len = n + ts.length → t₁ ≤ t.τ → t.O ⊆ {o | ∃ k, (o, k) ∈ Ω'} →
    Ext.Saturate X t.last (n + ts.length) T' Ω' t.τ t.D t.O =
      some (⟨commit X T' t.τ t.D t.C t.N, t.Ω'⟩, t.C, t.N) →
    Ends X T Ω t₀ n (ts ++ [t]) (commit X T' t.τ t.D t.C t.N) t.Ω' t.τ
  | _, _, _, n, [], _, _, _, t, ⟨e1, e2, e3⟩, h1, h2, h3, h4, h5, h6 => by
    subst e1 e2 e3
    exact ⟨⟨h1, h2, by simpa using h3, h4, h5, by simpa using h6⟩, rfl, rfl, rfl⟩
  | _, _, _, n, u :: us, _, _, _, t, ⟨hu, hr⟩, h1, h2, h3, h4, h5, h6 =>
    ⟨hu, ends_snoc t hr h1 h2 (by simp at h3 ⊢; omega) h4 h5
      (by simpa [Nat.add_assoc, Nat.add_comm 1] using h6)⟩

variable {R V : Type} (G : Setup R V) (Y : XProgram G.S.voc)

/-- **A run of the semantics is a chain of committed time-points**, whose outputs are the
    events caused and suppressed. -/
theorem runSpec_chain : ∀ (l : List (Step R)) (t₀ len : ℕ) (s : XState G.S.voc) (out : Output V),
    StepsOk G t₀ l → runSpec G Y s len l = some out →
    ∃ tps, Chain Y s.T s.Ω t₀ len tps ∧ out.filterMap id = tps.map fun t => (t.C, t.N)
  | [], _, _, _, _, _, h => by
    cases h; exact ⟨[], trivial, rfl⟩
  | .react now events :: l, t₀, len, s, out, ⟨ht, _, hl⟩, h => by
    simp only [runSpec, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨⟨s', C, N⟩, hmu, out', hr, rfl⟩ := h
    have hs' := saturate_state Y hmu
    obtain ⟨tps, hc, ho⟩ := runSpec_chain l now.val (len + 1) s' out' hl hr
    refine ⟨⟨s.T, s.Ω, false, len, now.val, inputOf G events, required Y s now.val (.tp, len),
      s'.Ω, C, N⟩ :: tps, ⟨rfl, rfl, rfl, ht, required_sub Y _ _ _, ?_, ?_⟩, ?_⟩
    · rw [← hs']; exact hmu
    · rw [hs'] at hc; exact hc
    · simpa using ho
  | .act now events :: l, t₀, len, s, out, ⟨ht, _, hl⟩, h => by
    simp only [runSpec, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨⟨s', o⟩, hnu, out', hr, rfl⟩ := h
    unfold Ext.nu at hnu
    split at hnu
    · simp only [Option.some.injEq, Prod.mk.injEq] at hnu
      obtain ⟨rfl, rfl⟩ := hnu
      obtain ⟨tps, hc, ho⟩ := runSpec_chain l (now.val + 1) len s out' hl hr
      exact ⟨tps, chain_weaken Y (by omega) hc, by simpa using ho⟩
    · simp only [Option.map_eq_some_iff, Prod.mk.injEq] at hnu
      obtain ⟨⟨s'', C, N⟩, hsat, rfl, rfl⟩ := hnu
      have hs' := saturate_state Y hsat
      obtain ⟨tps, hc, ho⟩ := runSpec_chain l (now.val + 1) (len + 1) s'' out' hl (by simpa using hr)
      refine ⟨⟨s.T, s.Ω, true, len, now.val, inputOf G events,
        required Y s now.val (.ts, now.val) ∪ required Y s now.val (.tp, len), s''.Ω, C, N⟩ :: tps,
        ⟨rfl, rfl, rfl, ht, Set.union_subset (required_sub Y _ _ _) (required_sub Y _ _ _), ?_, ?_⟩, ?_⟩
      · rw [← hs']; exact hsat
      · rw [hs'] at hc; exact chain_weaken Y (show now.val ≤ now.val + 1 by omega) hc
      · simpa using ho

end EnfflashVerified.Trace
