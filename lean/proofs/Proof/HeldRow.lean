/-
  A row of a table read at the time `t` of a deadline, before the time-point `n` at `t`: it was
  added at a time-point `j < n` in the table's window of `t`, where the formula of the add
  clause held on the structure of the run (`table_row_at`).
-/
import Proof.Virtual
import Proof.RuleSat
import Proof.FormMean

namespace EnfflashVerified.Trace
open Draft (Vocabulary Program Item Clause Interpretation Tables REv Eval Interp rows window Col Sign SecKind DKind Term Atom Filter Val EGuard EGuards GArg Label Formula Str
  WorkingSet evalList? Enforcer DB DBOf InDB shown Event repeatUntilUnchanged)
open EnfflashVerified.EfNew (Trace Seq runA proLoop proRange iter)
open EnfflashCore EnfflashCore.Ext Ord

variable {Voc : Vocabulary} {X : XProgram Voc} {Cau Sup : Set Voc.ℰ} {ρ : Trace Voc.toSignature}
  {hρ : ρ.length = ⊤}
  {hall : ∀ k, ∃ st σ, runA (enforcer X Cau Sup) ρ k = some (some st, σ)}

theorem table_row_at (hO : Ordered (defsOf X.prog))
    {ℓ : Option Label} {p : Voc.ℰ} {cols : List (Col Voc.toNames)} {w : Option (ℕ × Option ℕ)} {a : Clause Voc.toNames}
    {r : Option (Clause Voc.toNames)} (hit : Item.table ℓ false p cols w a r ∈ X.prog.items)
    (huniq : ∀ ℓ' cols' w' a' r', Item.table ℓ' false p cols' w' a' r' ∈ X.prog.items → w' = w)
    (hfix : X.fixed p = ∅) (hb : Mean.Binds a (cols.map Col.var)) {n t : ℕ} {row : List Voc.𝔻}
    (hrow : row ∈ tablesAt X (TI X Cau Sup hρ hall n) t p) :
    ∃ j < n, τI X Cau Sup hρ hall j ≤ t ∧ (∀ nb ∈ w, nb.1 ≤ t - τI X Cau Sup hρ hall j ∧ ∀ b ∈ nb.2, t - τI X Cau Sup hρ hall j ≤ b) ∧
      ∃ v : Voc.𝕍 → Voc.𝔻, (cols.map Col.var).map v = row ∧
        (Mean.letF a (cols.map Col.var)).sat
          (Mean.outStr X (τI X Cau Sup hρ hall) (DI X Cau Sup hρ hall) (CI X Cau Sup hρ hall) (NI X Cau Sup hρ hall)) v j := by
  rw [TI, Mean.virtual_rows _ _ _ _ hO hit huniq hfix n t] at hrow
  obtain ⟨j, hj, hle, hw, ha, -⟩ := hrow
  rw [Mean.let_meaning' j a _ hb] at ha
  exact ⟨j, hj, hle, hw, ha⟩

end EnfflashVerified.Trace
