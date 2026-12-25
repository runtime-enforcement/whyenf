/-
  The tables read at a time `t` between time-points (`tablesAt`, where `ν` checks the
  excuses of deadlines): a table holds the rows added at some time-point `j < n` within its
  window of `t`, and not removed since (`virtual_rows`), where `n` is the next time-point.
-/
import Proof.RunMean

namespace EnfflashVerified.Mean
open Paper EnfflashCore EnfflashCore.Ext Ord

variable {Voc : Vocabulary} {P : XProgram Voc} (τ : ℕ → ℕ) (D C S : ℕ → Set (REv Voc))

/-- **The rows of a table read at the time `t`, before the time-point `n`.** -/
theorem virtual_rows (hO : Ordered P.prog.defs) {ℓ : Option Label} {p : Voc.ℰ} {cols : List (Col Voc)}
    {w : Option (ℕ × ℕ∞)} {a : Clause Voc} {r : Option (Clause Voc)}
    (hit : Item.table ℓ false p cols w a r ∈ P.prog.items)
    (huniq : ∀ ℓ' cols' w' a' r', Item.table ℓ' false p cols' w' a' r' ∈ P.prog.items → w' = w)
    (hfix : P.fixed p = ∅) (n t : ℕ) :
    tablesAt P (tabs P τ D C S n) t p =
      {row | ∃ j < n, τ j ≤ t ∧ (w.getD (0, ⊤)).1 ≤ t - τ j ∧ ((t - τ j : ℕ) : ℕ∞) ≤ (w.getD (0, ⊤)).2 ∧
        row ∈ rows (RI P τ D C S j) a (cols.map Col.name) ∧
        ∀ k, j < k → k < n → row ∉ rmSet (RI P τ D C S k) (cols.map Col.name) r} := by
  ext row
  simp only [tablesAt, hfix, Set.mem_empty_iff_false, or_false, Set.mem_setOf_eq]
  rw [tabs_table τ D C S hO hit n, table_inv]
  constructor
  · rintro ⟨ℓ', cols', w', a', r', hit', hw⟩
    rw [huniq ℓ' cols' w' a' r' hit'] at hw
    obtain ⟨t', ⟨j, hj, rfl, ha, hk⟩, hle, hlo, hhi⟩ := hw
    exact ⟨j, hj, hle, hlo, hhi, ha, hk⟩
  · rintro ⟨j, hj, hle, hlo, hhi, ha, hk⟩
    exact ⟨ℓ, cols, w, a, r, hit, τ j, ⟨j, hj, rfl, ha, hk⟩, hle, hlo, hhi⟩

end EnfflashVerified.Mean
