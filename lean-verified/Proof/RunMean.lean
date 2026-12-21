/-
  The meaning of a program's definitions, part 3: over a run. Given the time-points that
  the run commits (timestamps `τ i`, events `D i`, caused `C i`, suppressed `S i`), the
  tables before the commit at `i` are `tabs i`, and the interpretation there is `RI i`. A
  table has at `i` the rows added at some `j ≤ i` within its window and not removed since
  (`table_rows`); a lagged table, the rows of its clause at `i - 1` within its window
  (`lagged_rows`).
-/
import Proof.Order
import Proof.TableMean

namespace EnfflashVerified.Mean
open Paper EnfflashCore EnfflashCore.Ext Ord

variable {Voc : Vocabulary} (P : XProgram Voc) (τ : ℕ → ℕ) (D C S : ℕ → Set (REv Voc))

/-- The tables before the commit at `i`. -/
def tabs : ℕ → Tables Voc
  | 0 => fun _ => ∅
  | i + 1 => commit P (tabs i) (τ i) (D i) (C i) (S i)

/-- The interpretation of the time-point `i`. -/
def RI (i : ℕ) : Interpretation Voc := XInterp P.prog ⟨tabs P τ D C S i, τ i, D i, C i, S i⟩

def rmSet (R : Interpretation Voc) (xs : List Voc.𝕍) : Option (Clause Voc) → Set (List Voc.𝔻)
  | some r => rows R r xs
  | none => ∅

variable {P} (hO : Ordered P.prog.defs)
include hO

theorem tabs_table {ℓ : Option Label} {p : Voc.ℰ} {cols : List (Col Voc)} {w : Option (ℕ × ℕ∞)}
    {a : Clause Voc} {r : Option (Clause Voc)} (hit : Item.table ℓ false p cols w a r ∈ P.prog.items) :
    ∀ i, tabs P τ D C S i p = tabAt τ (fun j => rows (RI P τ D C S j) a (cols.map Col.name))
      (fun j => rmSet (RI P τ D C S j) (cols.map Col.name) r) i
  | 0 => rfl
  | i + 1 => by
    have h := (commit_eq P hO (tabs P τ D C S i) (τ i) (D i) (C i) (S i)).1 _ hit p rfl
    simp only [tabs, tabAt]
    rw [h, ← tabs_table hit i]
    simp only [bodyOf]
    congr 2
    ext tr
    cases r <;> simp [rmSet, RI]

theorem tabs_lagged {ℓ : Option Label} {p : Voc.ℰ} {cols : List (Col Voc)} {w : Option (ℕ × ℕ∞)}
    {c : Clause Voc} {r : Option (Clause Voc)} (hit : Item.table ℓ true p cols w c r ∈ P.prog.items) :
    ∀ i, tabs P τ D C S i p = lagAt τ (fun j => rows (RI P τ D C S j) c (cols.map Col.name)) i
  | 0 => rfl
  | i + 1 => by
    have h := (commit_eq P hO (tabs P τ D C S i) (τ i) (D i) (C i) (S i)).2.1 _ hit p rfl
    simp only [tabs, lagAt]
    rw [h]
    rfl

theorem interp_def {p : Voc.ℰ} {it : Item Voc} (h : (p, it) ∈ P.prog.defs) (i : ℕ) :
    RI P τ D C S i p = XEval it (RI P τ D C S i) (tabs P τ D C S i) (τ i) :=
  interp_eqns _ _ _ hO _ (p, it) h

variable (hτ : Monotone τ)
include hτ

/-- **The rows of a table at `i`.** -/
theorem table_rows {ℓ : Option Label} {p : Voc.ℰ} {cols : List (Col Voc)} {w : Option (ℕ × ℕ∞)}
    {a : Clause Voc} {r : Option (Clause Voc)} (hit : Item.table ℓ false p cols w a r ∈ P.prog.items)
    (i : ℕ) : RI P τ D C S i p =
      {row | ∃ j ≤ i, (w.getD (0, ⊤)).1 ≤ τ i - τ j ∧ ((τ i - τ j : ℕ) : ℕ∞) ≤ (w.getD (0, ⊤)).2 ∧
        row ∈ rows (RI P τ D C S j) a (cols.map Col.name) ∧
        ∀ k, j < k → k ≤ i → row ∉ rmSet (RI P τ D C S k) (cols.map Col.name) r} := by
  rw [interp_def τ D C S hO (table_def hit rfl) i, ← table_read τ hτ _ _ _ _ i,
    ← tabs_table τ D C S hO hit i]
  simp only [XEval, Eval]
  cases r <;> rfl

/-- **The rows of a lagged table at `i`.** -/
theorem lagged_rows {ℓ : Option Label} {p : Voc.ℰ} {cols : List (Col Voc)} {w : Option (ℕ × ℕ∞)}
    {c : Clause Voc} {r : Option (Clause Voc)} (hit : Item.table ℓ true p cols w c r ∈ P.prog.items)
    (i : ℕ) : RI P τ D C S i p =
      {row | i > 0 ∧ row ∈ rows (RI P τ D C S (i - 1)) c (cols.map Col.name) ∧
        (w.getD (0, ⊤)).1 ≤ τ i - τ (i - 1) ∧ ((τ i - τ (i - 1) : ℕ) : ℕ∞) ≤ (w.getD (0, ⊤)).2} := by
  have hd : (p, Item.table ℓ true p cols w c r) ∈ P.prog.defs := Fin.defs_mem hit rfl
  rw [interp_def τ D C S hO hd i]
  have := lagged_read τ hτ (fun j => rows (RI P τ D C S j) c (cols.map Col.name))
    (w.getD (0, ⊤)).1 (w.getD (0, ⊤)).2 i
  rw [← tabs_lagged τ D C S hO hit i] at this
  exact this

end EnfflashVerified.Mean
