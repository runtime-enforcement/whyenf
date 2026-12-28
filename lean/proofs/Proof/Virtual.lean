/-
  The tables read at a time `t` between time-points (`tablesAt`, where `ν` checks the
  excuses of deadlines): a table holds the rows added at some time-point `j < n` within its
  window of `t`, and not removed since (`virtual_rows`), where `n` is the next time-point.
-/
import Proof.RunMean

namespace EnfflashVerified.Mean
open Draft (Vocabulary Program Item Clause Interpretation Tables REv Eval Interp rows window Col Sign SecKind DKind Term Atom Filter Val EGuard EGuards GArg Label Formula Str
  WorkingSet evalList? Enforcer DB DBOf InDB shown Event repeatUntilUnchanged)
open EnfflashVerified.EfNew (Trace Seq runA proLoop proRange iter)
open EnfflashCore EnfflashCore.Ext Ord

variable {Voc : Vocabulary} {P : XProgram Voc} (τ : ℕ → ℕ) (D C S : ℕ → Set (REv Voc))

/-- **The rows of a table read at the time `t`, before the time-point `n`.** -/
theorem virtual_rows (hO : Ordered (defsOf P.prog)) {ℓ : Option Label} {p : Voc.ℰ} {cols : List (Col Voc.toNames)}
    {w : Option (ℕ × Option ℕ)} {a : Clause Voc.toNames} {r : Option (Clause Voc.toNames)}
    (hit : Item.table ℓ false p cols w a r ∈ P.prog.items)
    (huniq : ∀ ℓ' cols' w' a' r', Item.table ℓ' false p cols' w' a' r' ∈ P.prog.items → w' = w)
    (hfix : P.fixed p = ∅) (n t : ℕ) :
    tablesAt P (tabs P τ D C S n) t p =
      {row | ∃ j < n, τ j ≤ t ∧ (∀ nb ∈ w, nb.1 ≤ t - τ j ∧ ∀ b ∈ nb.2, t - τ j ≤ b) ∧
        row ∈ rows (RI P τ D C S j) a (cols.map Col.var) ∧
        ∀ k, j < k → k < n → row ∉ rmSet (RI P τ D C S k) (cols.map Col.var) r} := by
  ext row
  simp only [tablesAt, hfix, Set.mem_empty_iff_false, or_false, Set.mem_setOf_eq, window]
  rw [tabs_table τ D C S hO hit n, table_inv]
  constructor
  · rintro ⟨ℓ', cols', w', a', r', hit', hw⟩
    rw [huniq ℓ' cols' w' a' r' hit'] at hw
    obtain ⟨t', hle, ⟨j, hj, rfl, ha, hk⟩, hw⟩ := hw
    exact ⟨j, hj, hle, hw, ha, hk⟩
  · rintro ⟨j, hj, hle, hw, ha, hk⟩
    exact ⟨ℓ, cols, w, a, r, hit, τ j, hle, ⟨j, hj, rfl, ha, hk⟩, hw⟩

end EnfflashVerified.Mean
