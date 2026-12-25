/-
  A row of a table read at the time `t` of a deadline, before the time-point `n` at `t`: it was
  added at a time-point `j < n` in the table's window of `t`, where the formula of the add
  clause held on the structure of the run (`table_row_at`).
-/
import Proof.Virtual
import Proof.RuleSat
import Proof.FormMean

namespace EnfflashVerified.Trace
open Paper EnfflashCore EnfflashCore.Ext Ord

variable {Voc : Vocabulary} {X : XProgram Voc} {Cau Sup : Set Voc.ℰ} {ρ : Trace Voc.toSignature}
  {hρ : ρ.length = ⊤}
  {hall : ∀ k, ∃ st σ, (enforcer X Cau Sup).run ρ k = some (some st, σ)}

theorem table_row_at (hO : Ordered X.prog.defs)
    (hA : Mean.Arity X (τI X Cau Sup hρ hall) (DI X Cau Sup hρ hall) (CI X Cau Sup hρ hall) (NI X Cau Sup hρ hall))
    {ℓ : Option Label} {p : Voc.ℰ} {cols : List (Col Voc)} {w : Option (ℕ × ℕ∞)} {a : Clause Voc}
    {r : Option (Clause Voc)} (hit : Item.table ℓ false p cols w a r ∈ X.prog.items)
    (huniq : ∀ ℓ' cols' w' a' r', Item.table ℓ' false p cols' w' a' r' ∈ X.prog.items → w' = w)
    (hfix : X.fixed p = ∅) (hb : Mean.Binds a (cols.map Col.name)) {n t : ℕ} {row : List Voc.𝔻}
    (hrow : row ∈ tablesAt X (TI X Cau Sup hρ hall n) t p) :
    ∃ j < n, τI X Cau Sup hρ hall j ≤ t ∧ (w.getD (0, ⊤)).1 ≤ t - τI X Cau Sup hρ hall j ∧
      ((t - τI X Cau Sup hρ hall j : ℕ) : ℕ∞) ≤ (w.getD (0, ⊤)).2 ∧
      ∃ v : Val Voc, (cols.map Col.name).map v = row.map some ∧
        (Mean.letF a (cols.map Col.name)).sat
          (Mean.outStr X (τI X Cau Sup hρ hall) (DI X Cau Sup hρ hall) (CI X Cau Sup hρ hall) (NI X Cau Sup hρ hall)) v j := by
  rw [TI, Mean.virtual_rows _ _ _ _ hO hit huniq hfix n t] at hrow
  obtain ⟨j, hj, hle, hlo, hhi, ha, -⟩ := hrow
  rw [Mean.let_meaning' hA j a _ hb] at ha
  exact ⟨j, hj, hle, hlo, hhi, ha⟩

end EnfflashVerified.Trace
