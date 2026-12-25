/-
  The invariant that relates the state of a window to the observations made, and
  the effect of each operation on it.
-/
import EnfflashCore.Spec
import EnfflashCore.Model

namespace EnfflashCore
open Aeneas Aeneas.Std Model
open Classical

variable {R : Type}

/-- The number of observations that `Counts` records for a row. -/
def cnt (o : Option U64) : ℕ := (o.map (·.val)).getD 0

@[simp] theorem cnt_none : cnt none = 0 := rfl
@[simp] theorem cnt_some (n : U64) : cnt (some n) = n.val := rfl

/-- An observation made at `t` enters the window at `k`. -/
def EntersAt (a k t : ℕ) : Prop := t + a = k
/-- An observation made at `t` is out of the window from `k` on. -/
def LeavesAt (b : Option ℕ) (k t : ℕ) : Prop := ∃ b' ∈ b, t + b' + 1 = k

/-- The state of a window at `now`, after the observations `T`. -/
structure WInv (a : ℕ) (b : Option ℕ) (now : ℕ) (T : Obs R) (act : Counts R)
    (ent lea : Schedule R) (latest : Set R) : Prop where
  le : ∀ b' ∈ b, a ≤ b'
  past : ∀ x ∈ T, x.1 ≤ now
  h_act : ∀ r, cnt (act r) = num T (InWin a b now) r
  nz : ∀ r n, act r = some n → n.val ≠ 0
  h_ent : ∀ k : U64, (ent k : Multiset R) = rowsAt T fun t => EntersAt a k.val t ∧ now < k.val
  h_lea : ∀ k : U64, (lea k : Multiset R) = rowsAt T fun t => LeavesAt b k.val t ∧ now < k.val
  h_latest : ∀ r ∈ latest, (now, r) ∈ T

theorem cnt_eq_zero {act : Counts R} (nz : ∀ r n, act r = some n → n.val ≠ 0) (r : R) :
    cnt (act r) = 0 ↔ act r = none := by
  cases h : act r with
  | none => simp
  | some n => simpa using nz r n h

theorem rowsAt_cons_iff (T : Obs R) (p : ℕ → Prop) (t : ℕ) (r : R) {q : Prop} [Decidable q]
    (h : p t ↔ q) : rowsAt ((t, r) ::ₘ T) p = if q then r ::ₘ rowsAt T p else rowsAt T p := by
  rw [rowsAt_cons]
  by_cases hq : q
  · rw [if_pos hq, if_pos (h.2 hq)]
  · rw [if_neg hq, if_neg (fun hp => hq (h.1 hp))]

namespace WInv
variable {a : ℕ} {b : Option ℕ} {now : ℕ} {T : Obs R} {act : Counts R} {ent lea : Schedule R}
  {latest : Set R} {act₀ : Counts R}

/-- The rows with a count are the active ones. -/
theorem active (h : WInv a b now T act ent lea latest) (r : R) :
    act r ≠ none ↔ num T (InWin a b now) r ≠ 0 := by
  rw [← h.h_act, Ne, Ne, cnt_eq_zero h.nz]

theorem empty (a : ℕ) (b : Option ℕ) (hab : ∀ b' ∈ b, a ≤ b') (now : ℕ) :
    WInv a b now (0 : Obs R) (fun _ => none) (fun _ => []) (fun _ => []) ∅ where
  le := hab
  past := by simp
  h_act := by simp [num]
  nz := by simp
  h_ent := by simp [rowsAt]
  h_lea := by simp [rowsAt]
  h_latest := by simp

theorem cnt_le (h : WInv a b now T act ent lea latest) (r : R) : cnt (act r) ≤ T.card := by
  rw [h.h_act]; exact num_le_card _ _ _

/-! ### Observing a row -/

theorem add (h : WInv a b now T act ent lea latest) (r : R) {act' : Counts R}
    {ent' lea' : Schedule R}
    (hact : ∀ r', cnt (act' r') = cnt (act r') + if r = r' ∧ a = 0 then 1 else 0)
    (hnz : ∀ r n, act' r = some n → n.val ≠ 0)
    (hent : ∀ k : U64, (ent' k : Multiset R) = if now + a = k.val ∧ a ≠ 0 then r ::ₘ ↑(ent k) else ↑(ent k))
    (hlea : ∀ k : U64, (lea' k : Multiset R) =
      if LeavesAt b k.val now then r ::ₘ ↑(lea k) else ↑(lea k)) :
    WInv a b now ((now, r) ::ₘ T) act' ent' lea' (insert r latest) where
  le := h.le
  past := by
    intro x hx
    rcases Multiset.mem_cons.1 hx with rfl | hx
    · exact le_refl _
    · exact h.past x hx
  h_act := by
    intro r'
    rw [hact, h.h_act, num_cons]
    congr 1
    refine if_congr (and_congr_right fun _ => ?_) rfl rfl
    unfold InWin
    constructor
    · rintro rfl; exact ⟨by omega, fun b' _ => by omega⟩
    · rintro ⟨h, _⟩; omega
  nz := hnz
  h_ent := by
    intro k
    rw [hent, h.h_ent, rowsAt_cons_iff _ _ _ _ (q := now + a = k.val ∧ a ≠ 0)]
    unfold EntersAt; omega
  h_lea := by
    intro k
    rw [hlea, h.h_lea, rowsAt_cons_iff _ _ _ _ (q := LeavesAt b k.val now)]
    constructor
    · exact fun h => h.1
    · rintro ⟨b', hb, e⟩; exact ⟨⟨b', hb, e⟩, by omega⟩
  h_latest := by
    intro r' hr
    rcases Set.mem_insert_iff.1 hr with rfl | hr
    · exact Multiset.mem_cons_self _ _
    · exact Multiset.mem_cons_of_mem (h.h_latest r' hr)

/-- The converse of `add`, for undoing it. -/
theorem of_add {r : R} {act' : Counts R} {ent' lea' : Schedule R}
    (h : WInv a b now ((now, r) ::ₘ T) act' ent' lea' (insert r latest))
    (hlat : ∀ r' ∈ latest, (now, r') ∈ T)
    (hact : ∀ r', cnt (act' r') = cnt (act r') + if r = r' ∧ a = 0 then 1 else 0)
    (hnz : ∀ r n, act r = some n → n.val ≠ 0)
    (hent : ∀ k : U64, (ent' k : Multiset R) = if now + a = k.val ∧ a ≠ 0 then r ::ₘ ↑(ent k) else ↑(ent k))
    (hlea : ∀ k : U64, (lea' k : Multiset R) =
      if LeavesAt b k.val now then r ::ₘ ↑(lea k) else ↑(lea k)) :
    WInv a b now T act ent lea latest where
  le := h.le
  past := fun x hx => h.past x (Multiset.mem_cons_of_mem hx)
  h_act := by
    intro r'
    have h₁ := hact r'
    rw [h.h_act, num_cons] at h₁
    have : (r = r' ∧ InWin a b now now) ↔ (r = r' ∧ a = 0) := by
      refine and_congr_right fun _ => ?_
      unfold InWin
      constructor
      · rintro ⟨h, _⟩; omega
      · rintro rfl; exact ⟨by omega, fun b' _ => by omega⟩
    rw [if_congr this rfl rfl] at h₁
    omega
  nz := hnz
  h_ent := by
    intro k
    have h₁ := hent k
    have : (EntersAt a k.val now ∧ now < k.val) ↔ (now + a = k.val ∧ a ≠ 0) := by
      unfold EntersAt; omega
    rw [h.h_ent, rowsAt_cons_iff _ _ _ _ this] at h₁
    split_ifs at h₁
    · exact ((Multiset.cons_inj_right _).1 h₁).symm
    · exact h₁.symm
  h_lea := by
    intro k
    have h₁ := hlea k
    have : (LeavesAt b k.val now ∧ now < k.val) ↔ LeavesAt b k.val now := by
      constructor
      · exact fun h => h.1
      · rintro ⟨b', hb, e⟩; exact ⟨⟨b', hb, e⟩, by omega⟩
    rw [h.h_lea, rowsAt_cons_iff _ _ _ _ this] at h₁
    split_ifs at h₁
    · exact ((Multiset.cons_inj_right _).1 h₁).symm
    · exact h₁.symm
  h_latest := hlat

/-! ### Forgetting a row -/

theorem remove (h : WInv a b now T act ent lea latest) (r : R) :
    WInv a b now (forget T r) (Function.update act r none) (ent.purge r).2 (lea.purge r).2
      (latest \ {r}) where
  le := h.le
  past := fun x hx => h.past x (mem_forget.1 hx).1
  h_act := by
    intro r'
    rw [num_forget, ← h.h_act]
    by_cases e : r' = r
    · subst e; simp
    · rw [Function.update_of_ne e, if_neg e]
  nz := by
    intro r' n
    by_cases e : r' = r
    · subst e; simp
    · rw [Function.update_of_ne e]; exact h.nz r' n
  h_ent := by
    intro k
    rw [rowsAt_forget, ← h.h_ent]
    simp [Schedule.purge]
  h_lea := by
    intro k
    rw [rowsAt_forget, ← h.h_lea]
    simp [Schedule.purge]
  h_latest := by
    rintro r' ⟨hr, hne⟩
    exact mem_forget.2 ⟨h.h_latest r' hr, hne⟩

theorem filter_add_replicate (s : Multiset R) (r : R) :
    s.filter (· ≠ r) + Multiset.replicate (s.count r) r = s := by
  ext r'
  rw [Multiset.count_add, Multiset.count_filter, Multiset.count_replicate]
  by_cases e : r' = r
  · subst e; simp
  · rw [if_pos e, if_neg (fun h => e h.symm), add_zero]

/-- The converse of `remove`, for undoing it. -/
theorem of_remove {r : R} {act' : Counts R} {ent' lea' : Schedule R} {latest' : Set R}
    {before : Option U64} {pe pl : Purged}
    (h : WInv a b now (forget T r) act' ent' lea' latest')
    (past : ∀ x ∈ T, x.1 ≤ now)
    (hlat : ∀ r' ∈ latest, (now, r') ∈ T)
    (hb : cnt before = num T (InWin a b now) r) (hbz : ∀ n, before = some n → n.val ≠ 0)
    (hpe : ∀ k : U64, pe k = num T (fun t => EntersAt a k.val t ∧ now < k.val) r)
    (hpl : ∀ k : U64, pl k = num T (fun t => LeavesAt b k.val t ∧ now < k.val) r) :
    WInv a b now T (Function.update act' r before) (ent'.restore r pe) (lea'.restore r pl)
      latest where
  le := h.le
  past := past
  h_act := by
    intro r'
    by_cases e : r' = r
    · subst e; simpa using hb
    · rw [Function.update_of_ne e, h.h_act, num_forget, if_neg e]
  nz := by
    intro r' n
    by_cases e : r' = r
    · subst e; simpa using hbz n
    · rw [Function.update_of_ne e]; exact h.nz r' n
  h_ent := by
    intro k
    have : ((ent'.restore r pe) k : Multiset R) = ↑(ent' k) + Multiset.replicate (pe k) r := by
      simp [Schedule.restore, ← Multiset.coe_add, ← Multiset.coe_replicate]
    rw [this, h.h_ent, rowsAt_forget, hpe, ← count_rowsAt, filter_add_replicate]
  h_lea := by
    intro k
    have : ((lea'.restore r pl) k : Multiset R) = ↑(lea' k) + Multiset.replicate (pl k) r := by
      simp [Schedule.restore, ← Multiset.coe_add, ← Multiset.coe_replicate]
    rw [this, h.h_lea, rowsAt_forget, hpl, ← count_rowsAt, filter_add_replicate]
  h_latest := hlat

/-! ### Moving to a later time

`now₀` is the old time, `now` the new one.  The rows that enter by `now` are taken
out of `ent₀`, one time of `P` after the other; then, in the same way, the rows
that leave are taken out of `lea₀`. -/

/-- What remains of a schedule after taking out the times in `P`. -/
noncomputable def without (s : Schedule R) (P : Set U64) : Schedule R := fun k => if k ∈ P then [] else s k

structure Entering (a : ℕ) (b : Option ℕ) (now₀ now : ℕ) (T : Obs R) (P : Set U64)
    (act : Counts R) : Prop where
  h_act : ∀ r, cnt (act r) = num T (fun t => (t + a ≤ now ∧ ∀ b' ∈ b, now₀ ≤ t + b') ∧
    (now₀ < t + a → ∃ k ∈ P, k.val = t + a)) r
  nz : ∀ r n, act r = some n → n.val ≠ 0
  le : ∀ k ∈ P, k.val ≤ now

structure Leaving (a : ℕ) (b : Option ℕ) (now₀ now : ℕ) (T : Obs R) (P : Set U64)
    (act : Counts R) : Prop where
  h_act : ∀ r, cnt (act r) = num T (fun t => (t + a ≤ now ∧ ∀ b' ∈ b, now₀ ≤ t + b') ∧
    ∀ b' ∈ b, t + b' < now → ¬ ∃ k ∈ P, k.val = t + b' + 1) r
  nz : ∀ r n, act r = some n → n.val ≠ 0
  le : ∀ k ∈ P, k.val ≤ now

variable {now₀ : ℕ} {P : Set U64}

theorem entering_start (h : WInv a b now₀ T act ent lea latest) (hn : now₀ ≤ now) :
    Entering a b now₀ now T ∅ act where
  h_act := by
    intro r
    rw [h.h_act]
    refine num_congr (fun x _ => ?_) r
    unfold InWin
    constructor
    · rintro ⟨h₁, h₂⟩; exact ⟨⟨by omega, h₂⟩, fun _ => by omega⟩
    · rintro ⟨⟨_, h₂⟩, h₃⟩
      refine ⟨?_, h₂⟩
      by_contra hc
      obtain ⟨k, hk, _⟩ := h₃ (by omega)
      exact hk
  nz := h.nz
  le := by simp

/-- Taking out the rows of `k`. -/
theorem entering_num (h : WInv a b now₀ T act₀ ent lea latest)
    (hE : Entering a b now₀ now T P act) {k : U64} (hk : k.val ≤ now) (hP : k ∉ P) (r : R) :
    cnt (act r) + (ent k).count r = num T (fun t => (t + a ≤ now ∧ ∀ b' ∈ b, now₀ ≤ t + b') ∧
      (now₀ < t + a → ∃ k' ∈ insert k P, k'.val = t + a)) r := by
    rw [hE.h_act, ← Multiset.coe_count, h.h_ent, count_rowsAt]
    symm
    refine num_split (fun x _ => ?_) (fun t => ?_) r
    · unfold EntersAt
      constructor
      · rintro ⟨h₁, h₂⟩
        by_cases hc : now₀ < x.1 + a
        · obtain ⟨k', hk', e⟩ := h₂ hc
          rcases Set.mem_insert_iff.1 hk' with rfl | hk'
          · exact Or.inr ⟨e.symm, by omega⟩
          · exact Or.inl ⟨h₁, fun _ => ⟨k', hk', e⟩⟩
        · exact Or.inl ⟨h₁, fun h => absurd h hc⟩
      · rintro (⟨h₁, h₂⟩ | ⟨h₁, h₂⟩)
        · exact ⟨h₁, fun hc => let ⟨k', hk', e⟩ := h₂ hc; ⟨k', Set.mem_insert_of_mem _ hk', e⟩⟩
        · exact ⟨⟨by omega, fun b' hb => by have := h.le b' hb; omega⟩,
            fun _ => ⟨k, Set.mem_insert _ _, h₁.symm⟩⟩
    · rintro ⟨_, h₂⟩ ⟨h₃, h₄⟩
      unfold EntersAt at h₃
      obtain ⟨k', hk', e⟩ := h₂ (by omega)
      exact hP (by rwa [UScalar.eq_of_val_eq (e.trans h₃)] at hk')

theorem entering_step (h : WInv a b now₀ T act₀ ent lea latest)
    (hE : Entering a b now₀ now T P act) {k : U64} (hk : k.val ≤ now) (hP : k ∉ P)
    {act' : Counts R}
    (hact : ∀ r, cnt (act' r) = cnt (act r) + (ent k).count r)
    (hnz : ∀ r n, act' r = some n → n.val ≠ 0) :
    Entering a b now₀ now T (insert k P) act' where
  h_act := fun r => by rw [hact, h.entering_num hE hk hP]
  nz := hnz
  le := by
    intro k' hk'
    rcases Set.mem_insert_iff.1 hk' with rfl | hk'
    · exact hk
    · exact hE.le k' hk'

/-- All rows due have entered. -/
theorem leaving_start (h : WInv a b now₀ T act₀ ent lea latest)
    (hE : Entering a b now₀ now T P act) (hmax : now ≤ U64.max)
    (hdone : ∀ k : U64, k.val ≤ now → without ent P k = []) :
    Leaving a b now₀ now T ∅ act where
  h_act := by
    intro r
    rw [hE.h_act]
    refine num_congr (fun x hx => ?_) r
    constructor
    · rintro ⟨h₁, _⟩; exact ⟨h₁, by rintro _ _ _ ⟨k, hk, _⟩; exact hk⟩
    · rintro ⟨h₁, _⟩
      refine ⟨h₁, fun hc => ?_⟩
      have hlt : x.1 + a < 2 ^ UScalarTy.U64.numBits := by
        have := U64.max_eq; simp; omega
      let k := U64.ofNatCore (x.1 + a) hlt
      have hkv : k.val = x.1 + a := U64.ofNatCore_val_eq hlt
      refine ⟨k, ?_, hkv⟩
      by_contra hkP
      have h₂ := hdone k (by omega)
      rw [without, if_neg hkP] at h₂
      have h₃ := h.h_ent k
      rw [h₂] at h₃
      have : num T (fun t => EntersAt a k.val t ∧ now₀ < k.val) x.2 ≠ 0 :=
        num_pos.2 ⟨x.1, hx, by unfold EntersAt; omega, by omega⟩
      rw [← count_rowsAt, ← h₃] at this
      simp at this
  nz := hE.nz
  le := by simp

theorem leaving_step (h : WInv a b now₀ T act₀ ent lea latest)
    (hL : Leaving a b now₀ now T P act) {k : U64} (hk : k.val ≤ now) (hP : k ∉ P)
    {act' : Counts R}
    (hact : ∀ r, cnt (act' r) + (lea k).count r = cnt (act r))
    (hnz : ∀ r n, act' r = some n → n.val ≠ 0) :
    Leaving a b now₀ now T (insert k P) act' where
  h_act := by
    intro r
    have h₁ := hact r
    rw [hL.h_act, ← Multiset.coe_count, h.h_lea, count_rowsAt] at h₁
    have h₀ := num_split (T := T) (r := r)
      (p := fun t => (t + a ≤ now ∧ ∀ b' ∈ b, now₀ ≤ t + b') ∧
        ∀ b' ∈ b, t + b' < now → ¬ ∃ k' ∈ P, k'.val = t + b' + 1)
      (q := fun t => (t + a ≤ now ∧ ∀ b' ∈ b, now₀ ≤ t + b') ∧
      ∀ b' ∈ b, t + b' < now → ¬ ∃ k' ∈ insert k P, k'.val = t + b' + 1)
      (s := fun t => LeavesAt b k.val t ∧ now₀ < k.val) ?_ ?_
    · omega
    · intro x _
      constructor
      · rintro ⟨h₂, h₃⟩
        by_cases hc : LeavesAt b k.val x.1
        · obtain ⟨b', hb, e⟩ := hc
          have := h₂.2 b' hb
          exact Or.inr ⟨⟨b', hb, e⟩, by omega⟩
        · refine Or.inl ⟨h₂, ?_⟩
          rintro b' hb hlt ⟨k', hk', e⟩
          rcases Set.mem_insert_iff.1 hk' with rfl | hk'
          · exact hc ⟨b', hb, e.symm⟩
          · exact h₃ b' hb hlt ⟨k', hk', e⟩
      · rintro (⟨h₂, h₃⟩ | ⟨⟨b', hb, e⟩, h₃⟩)
        · exact ⟨h₂, fun b' hb hlt ⟨k', hk', e⟩ =>
            h₃ b' hb hlt ⟨k', Set.mem_insert_of_mem _ hk', e⟩⟩
        · have := h.le b' hb
          refine ⟨⟨by omega, fun b'' hb' => ?_⟩, ?_⟩
          · cases Option.mem_unique hb hb'; omega
          · rintro b'' hb' _ ⟨k', hk', e'⟩
            cases Option.mem_unique hb hb'
            exact hP (by rwa [UScalar.eq_of_val_eq (e'.trans e)] at hk')
    · rintro t ⟨_, h₂⟩ ⟨⟨b', hb, e⟩, _⟩
      exact h₂ b' hb (by omega) ⟨k, Set.mem_insert _ _, e.symm⟩
  nz := hnz
  le := by
    intro k' hk'
    rcases Set.mem_insert_iff.1 hk' with rfl | hk'
    · exact hk
    · exact hL.le k' hk'

/-- Every row that leaves is active, as often as it leaves. -/
theorem leaving_count_le (h : WInv a b now₀ T act₀ ent lea latest)
    (hL : Leaving a b now₀ now T P act) {k : U64} (hk : k.val ≤ now) (hP : k ∉ P) (r : R) :
    (lea k).count r ≤ cnt (act r) := by
  rw [hL.h_act, ← Multiset.coe_count, h.h_lea, count_rowsAt]
  refine num_mono (fun t => ?_) r
  rintro ⟨⟨b', hb, e'⟩, h₃⟩
  have := h.le b' hb
  refine ⟨⟨by omega, fun b'' hb' => ?_⟩, ?_⟩
  · cases Option.mem_unique hb hb'; omega
  · rintro b'' hb' _ ⟨k', hk', e''⟩
    cases Option.mem_unique hb hb'
    exact hP (by rwa [UScalar.eq_of_val_eq (e''.trans e')] at hk')

/-- All rows due have left: the invariant holds at the new time. -/
theorem advance (h : WInv a b now₀ T act₀ ent lea latest) (hn : now₀ ≤ now)
    (hmax : now ≤ U64.max) {Pe Pl : Set U64}
    (hPe : ∀ k ∈ Pe, k.val ≤ now) (hL : Leaving a b now₀ now T Pl act)
    (hde : ∀ k : U64, k.val ≤ now → without ent Pe k = [])
    (hdl : ∀ k : U64, k.val ≤ now → without lea Pl k = []) :
    WInv a b now T act (without ent Pe) (without lea Pl) ∅ where
  le := h.le
  past := fun x hx => (h.past x hx).trans hn
  h_act := by
    intro r
    rw [hL.h_act]
    refine num_congr (fun x hx => ?_) r
    unfold InWin
    constructor
    · rintro ⟨⟨h₁, h₂⟩, h₃⟩
      refine ⟨h₁, fun b' hb => ?_⟩
      by_contra hc
      have hlt : x.1 + b' + 1 < 2 ^ UScalarTy.U64.numBits := by
        have := U64.max_eq; simp; omega
      let k := U64.ofNatCore (x.1 + b' + 1) hlt
      have hkv : k.val = x.1 + b' + 1 := U64.ofNatCore_val_eq hlt
      refine h₃ b' hb (by omega) ⟨k, ?_, hkv⟩
      by_contra hkP
      have h₄ := hdl k (by omega)
      rw [without, if_neg hkP] at h₄
      have h₅ := h.h_lea k
      rw [h₄] at h₅
      have h₆ := h₂ b' hb
      have : num T (fun t => LeavesAt b k.val t ∧ now₀ < k.val) x.2 ≠ 0 :=
        num_pos.2 ⟨x.1, hx, ⟨b', hb, hkv.symm⟩, by omega⟩
      rw [← count_rowsAt, ← h₅] at this
      simp at this
    · rintro ⟨h₁, h₂⟩
      refine ⟨⟨h₁, fun b' hb => hn.trans (h₂ b' hb)⟩, ?_⟩
      rintro b' hb hlt _
      have := h₂ b' hb; omega
  nz := hL.nz
  h_ent := by
    intro k
    by_cases hk : k.val ≤ now
    · rw [hde k hk]
      simp [rowsAt, Nat.not_lt.2 hk]
    · rw [without, if_neg (fun hp => hk (hPe k hp)), h.h_ent]
      exact rowsAt_congr fun x _ => and_congr_right fun _ => by omega
  h_lea := by
    intro k
    by_cases hk : k.val ≤ now
    · rw [hdl k hk]
      simp [rowsAt, Nat.not_lt.2 hk]
    · rw [without, if_neg (fun hp => hk (hL.le k hp)), h.h_lea]
      exact rowsAt_congr fun x _ => and_congr_right fun _ => by omega
  h_latest := by simp

end WInv
end EnfflashCore
