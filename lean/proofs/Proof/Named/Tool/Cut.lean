/-
  **Runs of the tool up to an entry** (`real_upto`): what the tool with the ideal host does for the first `C` entries, the one
  with the real host does, until a function goes wrong. And two facts about the enforcer alone: no step is left only if
  it has done the entry (`idle_of_none`), and it takes no entry with a time beyond 63 bits (`begin_time`).
-/
import Proof.Named.Tool.Real

namespace EnfflashVerified.Gen
open Draft (Vocabulary Signature DB DBOf REv InDB shown Enforcer Str)
open EnfflashVerified.EfNew (Trace Seq runA proLoop proRange iter)
open Named Aeneas Aeneas.Std enfflash_core EnfflashCore
open Classical

variable {V : Type} [Vals V]

/-- No step is left. -/
def Quiet {W R : Type} (enf : enforcer.Enforcer W R) : Prop := ∀ t, enf.now = some t → ¬ enf.next < t ∧ enf.react = false

/-- What `outcome` says of a result. -/
theorem outcome_ok_iff {α : Type} {m : Result α} {a : α} : outcome m = .ok a ↔ m = .ok a := by
  refine ⟨fun h => ?_, outcome_ok⟩
  rcases HostMono.res_cases m with ⟨b, hb⟩ | ⟨e, he⟩ | hd
  · rw [outcome_ok hb] at h; cases h; exact hb
  · rw [outcome_fail he] at h; cases h
  · rw [outcome_div hd] at h; cases h

section
variable {F W R E : Type} (K : coll.Key W) (C : load.Constant W) (I : coll.Tuple R W)

theorem idle_of_none (J : coll.Functions F W) (self : enforcer.Enforcer W R) (funs : F) {e : enforcer.Enforcer W R}
    (h : enforcer.Enforcer.step K C I J self funs = .ok (.Ok none, e)) :
    ∀ t, self.now = some t → ¬ self.next < t ∧ self.react = false := by
  refine May.eq_ok (p := fun r => r.1 = .Ok none → ∀ t, self.now = some t → ¬ self.next < t ∧ self.react = false) ?_ h rfl
  unfold enforcer.Enforcer.step
  cases hn : self.now with
  | none => exact may_ok.2 fun _ t ht => by cases ht
  | some t =>
    dsimp only
    refine may_if (fun _ => ?_) fun hlt => may_if (fun _ => may_if (fun _ => may_ok.2 fun h => by cases h) fun _ => ?_) fun hr => ?_
    · refine (may_true _).bind fun ⟨r, s⟩ _ => ?_
      cases r with
      | Ok o => exact (may_true _).bind fun _ _ => may_ok.2 fun h => by cases h
      | Err r => exact may_ok.2 fun h => by cases h
    · exact (may_true _).bind fun _ _ => (may_true _).bind fun _ _ => (may_true _).bind fun _ _ => (may_true _).bind fun _ _ =>
        (may_true _).bind fun ⟨_, _⟩ _ => may_ok.2 fun h => by cases h
    · refine may_ok.2 fun _ t' ht' => ?_
      cases ht'
      exact ⟨hlt, by simpa using hr⟩

theorem step_quiet (J : coll.Functions F W) {funs : F} (self : enforcer.Enforcer W R) (h : Quiet self) :
    enforcer.Enforcer.step K C I J self funs = .ok (.Ok none, self) := by
  unfold enforcer.Enforcer.step
  cases hn : self.now with
  | none => rfl
  | some t => obtain ⟨h₁, h₂⟩ := h t hn; dsimp only; rw [if_neg h₁, h₂]; rfl

theorem begin_time (J : enforcer.Event E R) (self : enforcer.Enforcer W R) (ts : U64) (evs : alloc.vec.Vec E)
    {e : enforcer.Enforcer W R} (h : enforcer.Enforcer.begin K C I J self ts evs = .ok (.Ok (), e)) : ts.val < 2 ^ 63 := by
  refine May.eq_ok (p := fun r => r.1 = .Ok () → ts.val < 2 ^ 63) ?_ h rfl
  unfold enforcer.Enforcer.begin
  refine (may_true _).bind fun b _ => may_if (fun _ => ?_) fun _ => may_ok.2 fun h => by cases h
  refine (may_true _).bind fun r _ => ?_
  cases r with
  | Err r => exact may_ok.2 fun h => by cases h
  | Ok e =>
    dsimp only
    refine May.bind (p := fun x => ts.val ≤ x.2.val) ?_ fun ⟨o, now⟩ hnow => ?_
    · cases self.now with
      | none => exact may_ok.2 le_rfl
      | some t =>
        refine May.bind (p := fun i => ts.val ≤ i.val) (may_if (fun _ => may_ok.2 le_rfl) fun h => may_ok.2 ?_) fun i hi => may_ok.2 hi
        scalar_tac
    · refine may_if (fun _ => may_ok.2 fun h => by cases h) fun hmax => may_of_eq_ok fun _ _ _ => ?_
      have : ts.val ≤ now.val := hnow
      unfold enforcer.MAX at hmax
      scalar_tac

end

section
variable {H : Host V} {c : Efc.Core.Compiled} {log : Bool} {stops : ℕ → ℕ} {inp : ℕ → Entry V}

theorem turn_begun {d d' : Tool V} (h : turn H c log stops inp d = .ok d') :
    d'.begun = d.begun ∨ (d'.begun = d.begun + 1 ∧ Quiet d.enf) := by
  unfold turn at h
  split at h
  · cases h
  · cases h
  · cases h; exact .inl rfl
  · rename_i hs
    split at h
    · cases h
    · cases h
    · cases h
      exact .inr ⟨rfl, idle_of_none _ _ _ _ _ _ (outcome_ok_iff.1 hs)⟩

/-- Before a run that goes on, there are runs that go on, with no more entries. -/
theorem turns_before : ∀ {n : ℕ} {d : Tool V}, turns H c log stops inp n = .ok d → ∀ m ≤ n,
    ∃ d', turns H c log stops inp m = .ok d' ∧ d'.begun ≤ d.begun
  | 0, d, h, m, hm => ⟨d, by rw [Nat.le_zero.1 hm]; exact h, le_rfl⟩
  | n + 1, d, h, m, hm => by
    rcases Nat.lt_or_eq_of_le hm with hm | rfl
    · unfold turns at h
      split at h
      · cases h
      · rename_i d1 h1
        obtain ⟨d', h2, h3⟩ := turns_before h1 m (by omega)
        refine ⟨d', h2, h3.trans ?_⟩
        rcases turn_begun h with h | ⟨h, -⟩ <;> omega
    · exact ⟨d, h, le_rfl⟩

theorem turns_error : ∀ {n : ℕ} {s : Stop}, turns H c log stops inp n = .error s → ∀ m, n ≤ m → turns H c log stops inp m = .error s
  | n, s, h, m, hm => by
    induction m, hm using Nat.le_induction with
    | base => exact h
    | succ m _ ih => rw [turns, ih]

/-- A run that has begun more than `C` entries had done `C` of them. -/
theorem turns_past {C : ℕ} : ∀ {n : ℕ} {d : Tool V}, turns H c log stops inp n = .ok d → C < d.begun →
    ∃ m < n, ∃ d', turns H c log stops inp m = .ok d' ∧ Quiet d'.enf ∧ d'.begun = C
  | 0, d, h, hC => by
    unfold turns at h
    split at h
    · cases h
    · cases h; exact absurd hC (Nat.not_lt_zero _)
  | n + 1, d, h, hC => by
    have h0 := h
    unfold turns at h
    split at h
    · cases h
    · rename_i d1 h1
      by_cases hd : C < d1.begun
      · obtain ⟨m, hm, h2⟩ := turns_past h1 hd
        exact ⟨m, by omega, h2⟩
      · rcases turn_begun h with h | ⟨h, hi⟩
        · omega
        · exact ⟨n, by omega, d1, h1, hi, by omega⟩

end

section
variable {M : Meaning V} {H : Host V} {sg : Efc.Sig} {c : Efc.Core.Compiled} {log : Bool} {l : Efc.Core.Loaded} {num : OnLoaded.Numbers}
  {stops : ℕ → ℕ} {inp : ℕ → Entry V}

/-- **The tool with the real host does the same as with the ideal one up to entry `C`, until a function goes wrong**, if the ideal
    one does not run forever before. -/
theorem real_upto {r : HostMono.Rel} (hr : r.left = false) (h : HostMono.FunsLe r H.calls (OnLoaded.idealHost M H l num).calls H.funs) {C : ℕ}
    (hend : ∀ n, turns (OnLoaded.idealHost M H l num) c log stops inp n = .error (.failed none) →
      ∃ m ≤ n, ∃ d, turns (OnLoaded.idealHost M H l num) c log stops inp m = .ok d ∧ C < d.begun) (n : ℕ) :
    turns H c log stops inp n = turns (OnLoaded.idealHost M H l num) c log stops inp n ∨
      (∃ why, turns H c log stops inp n = .error (.failed why) ∧ ((∃ e ∈ r.errs, why = some e) ∨ (r.forever ∧ why = none))) ∨
      ∃ m < n, ∃ d, turns H c log stops inp m = .ok d ∧ Quiet d.enf ∧ d.begun = C := by
  by_cases hex : ∃ m ≤ n, ∃ d, turns (OnLoaded.idealHost M H l num) c log stops inp m = .ok d ∧ C < d.begun
  · obtain ⟨m, hm, d, hd, hC⟩ := hex
    obtain ⟨m', hm', d', hd', hi, hC'⟩ := turns_past hd hC
    rcases turns_real hr h stops m' (fun k hk hk' => by
        obtain ⟨_, h1, -⟩ := turns_before hd' k hk
        rw [hk'] at h1; cases h1) with h1 | ⟨why, h1, h2⟩
    · exact .inr (.inr ⟨m', by omega, d', h1.trans hd', hi, hC'⟩)
    · exact .inr (.inl ⟨why, turns_error h1 n (by omega), h2⟩)
  · rcases turns_real hr h stops n (fun k hk hk' => by
        obtain ⟨m, hm, h1⟩ := hend k hk'
        exact hex ⟨m, hm.trans hk, h1⟩) with h1 | h1
    · exact .inl h1
    · exact .inr (.inl h1)

end

end EnfflashVerified.Gen
