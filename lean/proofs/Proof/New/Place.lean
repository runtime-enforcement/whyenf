/-
  **The place of a run** (`run_place`): after a run of the statement the loop is between two entries (`AtPlace`), the entries
  that have begun have times below `2 ^ 63`, and the outputs name only events of the tables (`table_of`).
-/
import Proof.New.Run
import Proof.Named.Tool.Cut

namespace EnfflashVerified.New
open Aeneas Aeneas.Std Result ControlFlow enfflash_core EnfflashCore Gen

open Named (utf8 Same bytes outcome)
open value (Value)
open Classical

/-! ## The place of a run -/

section
variable {F : Type} {I : tool.Funs F} {funs : F} {sg : EnfflashVerified.Sig} {P : EnfflashVerified.Program} {c : Efc.Core.Compiled}
  {T : load.Tables} {N : tool.Names} {label : Bool} {stops : ℕ → ℕ} {log : ℕ → EnfflashVerified.Entry}

theorem run_pred {n : ℕ} {s} (h : run I funs sg P label stops log (n + 1) = ok (some s)) : ∃ s', run I funs sg P label stops log n = ok (some s') := by
  rw [run] at h
  rcases HostMono.res_cases (run I funs sg P label stops log n) with ⟨a, ha⟩ | ⟨x, hx⟩ | hx
  · cases a with
    | none => rw [ha, bind_ok] at h; simp at h
    | some a => exact ⟨a, ha⟩
  · rw [hx] at h; simp at h
  · rw [hx] at h; simp at h

theorem run_place (hR : Reads P c T N) : ∀ {n : ℕ} {t out}, run I funs sg P label stops log n = ok (some (t, out)) →
    ∃ m d, AtPlace I funs sg c T N label stops log n t out m d
  | 0, t, out, h => by
    rcases run_start I funs sg (label := label) (stops := stops) (log := log) hR with ⟨t', out', m, d, h1, h2⟩ | ⟨x, h1, -⟩ | ⟨h1, -⟩
    · rw [h] at h1; cases Result.ok_injective h1; exact ⟨m, d, h2⟩
    · rw [h] at h1; simp at h1
    · rw [h] at h1; simp at h1
  | n + 1, t, out, h => by
    obtain ⟨⟨t0, out0⟩, h0⟩ := run_pred h
    obtain ⟨m, d, hp⟩ := run_place hR h0
    rcases run_step I funs sg hR h0 hp with ⟨t', out', m', d', h1, h2⟩ | ⟨h1, -⟩ | ⟨s, -, -, -, -, h1⟩ | ⟨-, x, h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩
    · rw [h] at h1; cases Result.ok_injective h1; exact ⟨m', d', h2⟩
    · rw [h] at h1; simp at h1
    · exact absurd h (h1 _)
    · rw [h] at h1; simp at h1
    · rw [h] at h1; simp at h1
    · exact absurd h (h1 _)

/-- The entries that have begun have times below `2 ^ 63`. -/
theorem turns_ts {H : Host Value} {inp : ℕ → Gen.Entry Value} : ∀ {n : ℕ} {d : Gen.Tool Value}, turns H c label stops inp n = .ok d → ∀ k < d.begun, (inp k).ts < 2 ^ 63
  | 0, d, h, k, hk => by
    unfold turns at h
    split at h
    · cases h
    · cases h; exact absurd hk (Nat.not_lt_zero _)
  | n + 1, d, h, k, hk => by
    unfold turns at h
    split at h
    · cases h
    · rename_i d1 h1
      by_cases hk' : k < d1.begun
      · exact turns_ts h1 k hk'
      unfold turn at h
      split at h
      · cases h
      · cases h
      · cases h; exact absurd hk hk'
      · split at h
        · cases h
        · cases h
        · rename_i e _ _ u e2 h2
          cases h
          have hk : k < d1.begun + 1 := hk
          obtain rfl : k = d1.begun := by omega
          cases hr : Gen.resumes H c label (stops d1.begun) e with
          | error s => rw [hr] at h2; cases h2
          | ok e1 =>
            rw [hr] at h2
            have h2 := outcome_ok_iff.1 h2
            refine May.eq_ok (p := fun r => r.1 = .Ok u → (inp d1.begun).ts < 2 ^ 63) ?_ h2 rfl
            unfold Gen.begin
            refine (ret_u64Of _).may.bind fun time ht => (may_true _).bind fun evs _ => (may_true _).bind fun evs _ => ?_
            exact may_of_eq_ok fun ⟨r, e3⟩ hb hr => by
              rw [← ht]; dsimp only at hr; subst hr; exact begin_time _ _ _ _ _ _ _ hb

end

/-! ## The names of the outputs -/

section
variable {c : Efc.Core.Compiled} {T : load.Tables} {M : Gen.Meaning Value} {E : Finset (String × ℕ)} {sg₀ : Efc.Sig}

theorem table_of (hS : Same T c) {σ' : EfNew.Trace (voc M E).toSignature} {inp : ℕ → Gen.Entry Value} {d : Gen.Tool Value}
    (h : Correct M E sg₀ c inp σ' d) : ∀ x ∈ d.outs, InTable T x.2 := by
  have hl : T.names.val.length = c.names.length := by have := congrArg List.length hS.names; simpa using this
  intro x hx
  obtain ⟨h1, h2⟩ := h.allowed x hx
  constructor
  · intro y hy
    obtain ⟨ev, ⟨h3, -⟩, -⟩ := h1 y hy
    rw [hl]; exact (List.getElem?_eq_some_iff.1 h3).1
  · intro y hy
    obtain ⟨ev, ⟨h3, -⟩, -⟩ := h2 y hy
    rw [hl]; exact (List.getElem?_eq_some_iff.1 h3).1

end

end EnfflashVerified.New
