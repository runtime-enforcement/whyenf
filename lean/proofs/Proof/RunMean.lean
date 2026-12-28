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
open Draft (Vocabulary Program Item Clause Interpretation Tables REv Eval Interp rows window Col Sign SecKind DKind Term Atom Filter Val EGuard EGuards GArg Label Formula Str
  WorkingSet evalList? DB DBOf InDB shown Event repeatUntilUnchanged)
open EnfflashVerified.EfNew (Trace runA)
open EnfflashCore EnfflashCore.Ext Ord

variable {Voc : Vocabulary} (P : XProgram Voc) (τ : ℕ → ℕ) (D C S : ℕ → Set (REv Voc))

/-- The tables before the commit at `i`. -/
def tabs : ℕ → Tables Voc
  | 0 => fun _ => ∅
  | i + 1 => commit P (tabs i) (τ i) (D i) (C i) (S i)

/-- The interpretation of the time-point `i`. -/
def RI (i : ℕ) : Interpretation Voc := Interp P.prog ⟨tabs P τ D C S i, τ i, D i, C i, S i⟩

def rmSet (R : Interpretation Voc) (xs : List Voc.𝕍) : Option (Clause Voc.toNames) → Set (List Voc.𝔻)
  | some r => rows R r xs
  | none => ∅

theorem rmSet_eq (R : Interpretation Voc) (xs : List Voc.𝕍) (r : Option (Clause Voc.toNames)) :
    {x | ∃ c ∈ r, x ∈ rows R c xs} = rmSet R xs r := by
  cases r <;> simp [rmSet]

variable {P} (hO : Ordered (defsOf P.prog))
include hO

theorem tabs_table {ℓ : Option Label} {p : Voc.ℰ} {cols : List (Col Voc.toNames)} {w : Option (ℕ × Option ℕ)}
    {a : Clause Voc.toNames} {r : Option (Clause Voc.toNames)} (hit : Item.table ℓ false p cols w a r ∈ P.prog.items) :
    ∀ i, tabs P τ D C S i p = tabAt τ (fun j => rows (RI P τ D C S j) a (cols.map Col.var))
      (fun j => rmSet (RI P τ D C S j) (cols.map Col.var) r) i
  | 0 => rfl
  | i + 1 => by
    have h := (commit_eq P hO (tabs P τ D C S i) (τ i) (D i) (C i) (S i)).1 _ hit p rfl
    simp only [tabs, tabAt]
    rw [h, ← tabs_table hit i]
    simp only [bodyOf]
    congr 2
    ext tr
    cases r <;> simp [rmSet, RI]

theorem tabs_lagged {ℓ : Option Label} {p : Voc.ℰ} {cols : List (Col Voc.toNames)} {w : Option (ℕ × Option ℕ)}
    {c : Clause Voc.toNames} {r : Option (Clause Voc.toNames)} (hit : Item.table ℓ true p cols w c r ∈ P.prog.items) :
    ∀ i, tabs P τ D C S i p = lagAt τ (fun j => rows (RI P τ D C S j) c (cols.map Col.var)) i
  | 0 => rfl
  | i + 1 => by
    have h := (commit_eq P hO (tabs P τ D C S i) (τ i) (D i) (C i) (S i)).2.1 _ hit p rfl
    simp only [tabs, lagAt]
    rw [h]
    rfl

theorem interp_def {p : Voc.ℰ} {it : Item Voc.toNames} (h : (p, it) ∈ (defsOf P.prog)) (i : ℕ) :
    RI P τ D C S i p = Eval it (RI P τ D C S i) (tabs P τ D C S i) (τ i) :=
  Ord.interp_def hO _ _ _ _ _ h

variable (hτ : Monotone τ)
include hτ

/-- **The rows of a table at `i`.** -/
theorem table_rows {ℓ : Option Label} {p : Voc.ℰ} {cols : List (Col Voc.toNames)} {w : Option (ℕ × Option ℕ)}
    {a : Clause Voc.toNames} {r : Option (Clause Voc.toNames)} (hit : Item.table ℓ false p cols w a r ∈ P.prog.items)
    (i : ℕ) : RI P τ D C S i p =
      {row | ∃ j ≤ i, (∀ nb ∈ w, nb.1 ≤ τ i - τ j ∧ ∀ b ∈ nb.2, τ i - τ j ≤ b) ∧
        row ∈ rows (RI P τ D C S j) a (cols.map Col.var) ∧
        ∀ k, j < k → k ≤ i → row ∉ rmSet (RI P τ D C S k) (cols.map Col.var) r} := by
  rw [Mean.interp_def τ D C S hO (table_def hit rfl) i, ← table_read τ hτ _ _ w i,
    ← tabs_table τ D C S hO hit i]
  simp only [Eval]
  rw [← rmSet_eq]

/-- **The rows of a lagged table at `i`.** -/
theorem lagged_rows {ℓ : Option Label} {p : Voc.ℰ} {cols : List (Col Voc.toNames)} {w : Option (ℕ × Option ℕ)}
    {c : Clause Voc.toNames} {r : Option (Clause Voc.toNames)} (hit : Item.table ℓ true p cols w c r ∈ P.prog.items)
    (i : ℕ) : RI P τ D C S i p =
      {row | i > 0 ∧ row ∈ rows (RI P τ D C S (i - 1)) c (cols.map Col.var) ∧
        ∀ nb ∈ w, nb.1 ≤ τ i - τ (i - 1) ∧ ∀ b ∈ nb.2, τ i - τ (i - 1) ≤ b} := by
  have hd : (p, Item.table ℓ true p cols w c r) ∈ (defsOf P.prog) := Fin.defs_mem hit rfl
  rw [Mean.interp_def τ D C S hO hd i]
  have := lagged_read τ hτ (fun j => rows (RI P τ D C S j) c (cols.map Col.var))
    w i
  rw [← tabs_lagged τ D C S hO hit i] at this
  exact this

end EnfflashVerified.Mean
