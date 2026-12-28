/-
  Every rule holds on the run, across time-points (`rule_sat`): for every valuation of its
  trigger at the time-point `j`, its event is caused (or suppressed) at `j`; or, deferred by
  `next N`, at `j + N` unless excused there; or, deferred by `delay N`, at the time-point at
  the time `τⱼ + N`, unless excused at that time.
-/
import Proof.Duties
import Proof.Keep
import Proof.KeepPN

namespace EnfflashVerified.Trace
open Draft (Vocabulary Program Item Clause Interpretation Tables REv Eval Interp rows window Col Sign SecKind DKind Term Atom Filter Val EGuard EGuards GArg Label Formula Str
  WorkingSet evalList? Enforcer DB DBOf InDB shown Event repeatUntilUnchanged)
open EnfflashVerified.EfNew (Trace Seq runA proLoop proRange iter)
open EnfflashCore EnfflashCore.Ext

variable {Voc : Vocabulary} (X : XProgram Voc) (Cau Sup : Set Voc.ℰ) {ρ : Trace Voc.toSignature}
  (hρ : ρ.length = ⊤)
  (hall : ∀ k, ∃ st σ, runA (enforcer X Cau Sup) ρ k = some (some st, σ))

/-- The tables before the time-point `j`. -/
noncomputable abbrev TI (j : ℕ) : Tables Voc :=
  Mean.tabs X (τI X Cau Sup hρ hall) (DI X Cau Sup hρ hall) (CI X Cau Sup hρ hall) (NI X Cau Sup hρ hall) j

/-- The events caused (`+`) or suppressed (`−`) at the time-point `j`. -/
noncomputable def doneAt (j : ℕ) (α : Sign) : Set (REv Voc) :=
  Keep.done α ((tpAt X Cau Sup hρ hall j).1.Ω', CI X Cau Sup hρ hall j, NI X Cau Sup hρ hall j)

/-- The time-point `n` is the one at the time `t`, inserted after those before `t`. -/
def AtTime (n t : ℕ) : Prop :=
  (∀ i < n, τI X Cau Sup hρ hall i ≤ t) ∧
    (∀ i, n ≤ i → t < τI X Cau Sup hρ hall i ∨
      (i = n ∧ (tpAt X Cau Sup hρ hall n).1.last = true ∧ τI X Cau Sup hρ hall n = t))

/-- **The rule `r` holds at the time-point `j`.** -/
def RuleSat (j : ℕ) : Item Voc.toNames → Prop
  | r@(.rule _ α p ts dl nx c _) =>
    ∀ v ∈ c.sem (Interp X.prog ⟨TI X Cau Sup hρ hall j, τI X Cau Sup hρ hall j, DI X Cau Sup hρ hall j,
        CI X Cau Sup hρ hall j, NI X Cau Sup hρ hall j⟩) ∅,
      ∀ a, evalList? v ts = some a →
      let o : Duty Voc := ⟨(p, a), α, X.excuse r, v⟩
      match dl, nx with
      | none, none => (p, a) ∈ doneAt X Cau Sup hρ hall j α
      | none, some N =>
        (N = 1 → τI X Cau Sup hρ hall (j + 1) ≤ τI X Cau Sup hρ hall j + 1) ∧
        (X.applies o.excuse (tablesAt X (TI X Cau Sup hρ hall (j + N)) (τI X Cau Sup hρ hall (j + N))) v ∨
          (p, a) ∈ doneAt X Cau Sup hρ hall (j + N) α)
      | some N, _ =>
        ((tpAt X Cau Sup hρ hall j).1.last = true ∧ N = 0 ∧ (p, a) ∈ doneAt X Cau Sup hρ hall j α) ∨
        ∃ n, j < n ∧ AtTime X Cau Sup hρ hall n (τI X Cau Sup hρ hall j + N) ∧
          (X.applies o.excuse (tablesAt X (TI X Cau Sup hρ hall n) (τI X Cau Sup hρ hall j + N)) v ∨
            ((tpAt X Cau Sup hρ hall n).1.last = true ∧ τI X Cau Sup hρ hall n = τI X Cau Sup hρ hall j + N ∧
              (p, a) ∈ doneAt X Cau Sup hρ hall n α))
  | _ => True

/-- **The rules hold across time-points**, given that at every time-point they hold
    (`Keep.Holds`) and record their duties (`Keep.DHolds`), and `next` defers by at least one. -/
theorem rule_sat (j : ℕ) (r : Item Voc.toNames)
    (hH : Keep.Holds X (tpAt X Cau Sup hρ hall j).1.last (TI X Cau Sup hρ hall j) (τI X Cau Sup hρ hall j)
      (DI X Cau Sup hρ hall j) ((tpAt X Cau Sup hρ hall j).1.Ω', CI X Cau Sup hρ hall j, NI X Cau Sup hρ hall j) r)
    (hD : Keep.DHolds X (tpAt X Cau Sup hρ hall j).1.last j (TI X Cau Sup hρ hall j) (τI X Cau Sup hρ hall j)
      (DI X Cau Sup hρ hall j) ((tpAt X Cau Sup hρ hall j).1.Ω', CI X Cau Sup hρ hall j, NI X Cau Sup hρ hall j) r)
    (hnx : ∀ ℓ α p ts dl N c f, r = .rule ℓ α p ts dl (some N) c f → 1 ≤ N) :
    RuleSat X Cau Sup hρ hall j r := by
  cases r with
  | rule ℓ α p ts dl nx c vf =>
    intro v hv a ha
    have hT : ∀ m, (tpAt X Cau Sup hρ hall m).1.T = TI X Cau Sup hρ hall m :=
      fun m => (tabs_at X Cau Sup hρ hall m).1
    cases dl with
    | none =>
      cases nx with
      | none => exact hH trivial ⟨v, hv, a, ha, rfl⟩
      | some N =>
        have hN := hnx ℓ α p ts none N c vf rfl
        have ho : (⟨(p, a), α, X.excuse (.rule ℓ α p ts none (some N) c vf), v⟩, (DKind.tp, j + N)) ∈
            (tpAt X Cau Sup hρ hall j).1.Ω' := hD (.inr ⟨_, ⟨v, hv, a, ha, rfl⟩, rfl⟩)
        refine ⟨fun h1 => by subst h1; exact tp_gap X Cau Sup hρ hall ho, ?_⟩
        rcases tp_duty_done X Cau Sup hρ hall ho rfl (by omega) with h | h
        · left; rw [← hT]; exact h
        · exact .inr h
    | some N =>
      by_cases hI : (tpAt X Cau Sup hρ hall j).1.last = true ∧ N = 0
      · exact .inl ⟨hI.1, hI.2, hH hI ⟨v, hv, a, ha, rfl⟩⟩
      · right
        have ho : (⟨(p, a), α, X.excuse (.rule ℓ α p ts (some N) nx c vf), v⟩,
            (DKind.ts, τI X Cau Sup hρ hall j + N)) ∈ (tpAt X Cau Sup hρ hall j).1.Ω' := by
          apply hD
          simp only [Ext.Update, if_neg hI]
          exact .inr ⟨_, ⟨v, hv, a, ha, rfl⟩, rfl⟩
        obtain ⟨n, hjn, h1, h2, h3⟩ := ts_duty_done X Cau Sup hρ hall ho (by omega) (fun h => by
          cases hl : (tpAt X Cau Sup hρ hall j).1.last
          · rfl
          · exact absurd ⟨hl, by omega⟩ hI)
        refine ⟨n, hjn, ⟨h1, h2⟩, ?_⟩
        rcases h3 with h | h
        · left; rw [← hT]; exact h
        · exact .inr h
  | _ => trivial

end EnfflashVerified.Trace
