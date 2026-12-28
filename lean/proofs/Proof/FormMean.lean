/-
  The meaning of a program's definitions, part 4: as formulas. On the structure `outStr`
  whose events at `i` are the rows of the interpretation of the time-point `i` (the events
  of the output trace, and those of the defined names), a let has the rows where its
  formula `letF` holds (`let_meaning`), a table those of `(¬ letF r) S_[n,b] (letF a)`
  (`table_meaning`), and a lagged table those of `●_[n,b] (letF c)` (`lagged_meaning`).
-/
import Proof.Meaning
import Proof.RunMean

namespace EnfflashVerified.Mean
open Draft (Vocabulary Program Item Clause Interpretation Tables REv Eval Interp rows window Col Sign SecKind DKind Term Atom Filter Val
  EGuard EGuards GArg Label Formula Str Interval)
open EnfflashCore EnfflashCore.Ext Ord

variable {V : Type} [Vals V]

variable {Voc : Vocabulary}

theorem sat_congr (φ : UFormula Voc) (σ : Str Voc) (v w : Voc.𝕍 → Voc.𝔻) (i : ℕ)
    (h : ∀ x ∈ φ.fv, v x = w x) : φ.sat σ v i ↔ φ.sat σ w i := Formula.sat_congr φ σ v w i h

variable (P : XProgram Voc) (τ : ℕ → ℕ) (D C S : ℕ → Set (REv Voc))

/-- The output trace, with the events of the defined names. -/
def outStr : Str Voc := ⟨τ, fun i => {ev | ev.2 ∈ RI P τ D C S i ev.1}⟩

variable {P τ D C S}

theorem rowsAt_out (i : ℕ) (p : Voc.ℰ) : RI P τ D C S i p = rowsAt (outStr P τ D C S) i p := rfl

/-- The rows where `φ` holds, for the columns `xs`. -/
def rowsOf (σ : Str Voc) (i : ℕ) (xs : List Voc.𝕍) (φ : UFormula Voc) : Set (List Voc.𝔻) :=
  {r | ∃ v : Voc.𝕍 → Voc.𝔻, xs.map v = r ∧ φ.sat σ v i}

theorem rowsOf_iff {σ : Str Voc} {i : ℕ} {xs : List Voc.𝕍} {φ : UFormula Voc}
    (hfv : φ.fv ⊆ {x | x ∈ xs}) {r : List Voc.𝔻} {v : Voc.𝕍 → Voc.𝔻} (hv : xs.map v = r) :
    r ∈ rowsOf σ i xs φ ↔ φ.sat σ v i := by
  constructor
  · rintro ⟨w, hw, h⟩
    refine (sat_congr φ σ v w i fun x hx => ?_).2 h
    exact (List.map_inj_left.1 (hv.trans hw.symm)) x (hfv hx)
  · intro h; exact ⟨v, hv, h⟩

theorem let_meaning' (i : ℕ) (c : Clause Voc.toNames) (xs : List Voc.𝕍) (hb : Binds c xs) :
    rows (RI P τ D C S i) c xs = rowsOf (outStr P τ D C S) i xs (letF c xs) := by
  ext r; exact let_rows (rowsAt_out i) c xs hb r

/-- **A filter let means its formula.** -/
theorem filter_meaning (hO : Ordered (defsOf P.prog)) {ℓ : Option Label} {p : Voc.ℰ}
    {cols : List (Col Voc.toNames)} {c : Clause Voc.toNames} (hit : Item.let_ ℓ true p cols c ∈ P.prog.items)
    (hb : FBinds c (cols.map Col.var)) (i : ℕ) :
    RI P τ D C S i p = rowsOf (outStr P τ D C S) i (cols.map Col.var) (letF c (cols.map Col.var)) := by
  rw [Mean.interp_def τ D C S hO (Fin.defs_mem hit rfl) i]
  ext r
  exact filter_let_rows (rowsAt_out i) c _ hb r

/-- **An aggregation means its formula.** -/
theorem agg_meaning (hO : Ordered (defsOf P.prog)) {ℓ : Option Label} {p : Voc.ℰ}
    {cols : List (Col Voc.toNames)} {g : Voc.Ω} {ss : List (Term Voc.toNames)} {gs ys : List Voc.𝕍} {c : Clause Voc.toNames}
    (hit : Item.agg ℓ p cols g ss gs ys c ∈ P.prog.items) (V : Set Voc.𝕍) (hb : ABinds c V)
    (hcols : cols.map Col.var = gs ++ ys) (hyn : ys.Nodup) (hdis : ∀ y ∈ ys, y ∉ gs)
    (hlen : ∀ M, ∀ w ∈ Voc.ωhat g ys.length M, w.length = ys.length) (i : ℕ) :
    RI P τ D C S i p = rowsOf (outStr P τ D C S) i (gs ++ ys) (.agg ys g ss gs (clauseF c)) := by
  rw [Mean.interp_def τ D C S hO (Fin.defs_mem hit rfl) i]
  ext r
  exact agg_rows (rowsAt_out i) V hb hcols hyn hdis hlen _ _ r

/-- The formula of what a table removes. -/
noncomputable def rmF (xs : List Voc.𝕍) : Option (Clause Voc.toNames) → UFormula Voc
  | some r => letF r xs
  | none => .neg .top

def BindsOpt (r : Option (Clause Voc.toNames)) (xs : List Voc.𝕍) : Prop := ∀ c ∈ r, Binds c xs

theorem rmSet_meaning (i : ℕ) (r : Option (Clause Voc.toNames)) (xs : List Voc.𝕍) (hb : BindsOpt r xs) :
    rmSet (RI P τ D C S i) xs r = rowsOf (outStr P τ D C S) i xs (rmF xs r) := by
  cases r with
  | none =>
    ext row; simp [rmSet, rowsOf, rmF, Formula.sat]
  | some r => exact let_meaning' i r xs (hb r rfl)

theorem fv_rmF (xs : List Voc.𝕍) (r : Option (Clause Voc.toNames)) (hb : BindsOpt r xs) :
    (rmF xs r).fv ⊆ {x | x ∈ xs} := by
  cases r with
  | none => simp [rmF, Formula.fv]
  | some r => exact fv_letF r xs (hb r rfl)

/-- The interval of a window; no window is `[0, *]`. -/
def winI : Option (ℕ × Option ℕ) → Interval
  | some (n, b) => ⟨n, b⟩
  | none => ⟨0, none⟩

theorem mem_winI (w : Option (ℕ × Option ℕ)) (d : ℕ) :
    d ∈ winI w ↔ ∀ nb ∈ w, nb.1 ≤ d ∧ ∀ b ∈ nb.2, d ≤ b := by
  cases w with
  | none =>
    refine ⟨fun _ nb h => (Option.not_mem_none _ h).elim, fun _ => ⟨Nat.zero_le _, fun b h => ?_⟩⟩
    exact (Option.not_mem_none _ h).elim
  | some nb =>
    refine ⟨fun h nb' h' => ?_, fun h => h nb rfl⟩
    cases h'; exact h

variable (hO : Ordered (defsOf P.prog))
include hO

/-- **A let means its formula.** -/
theorem let_meaning {ℓ : Option Label} {p : Voc.ℰ} {cols : List (Col Voc.toNames)} {c : Clause Voc.toNames}
    (hit : Item.let_ ℓ false p cols c ∈ P.prog.items) (hb : Binds c (cols.map Col.var)) (i : ℕ) :
    RI P τ D C S i p = rowsOf (outStr P τ D C S) i (cols.map Col.var) (letF c (cols.map Col.var)) := by
  rw [Mean.interp_def τ D C S hO (Fin.defs_mem hit rfl) i]
  exact let_meaning' i c _ hb

variable (hτ : Monotone τ)
include hτ

/-- **A table means `(¬ r) S_[n,b] a`.** -/
theorem table_meaning {ℓ : Option Label} {p : Voc.ℰ} {cols : List (Col Voc.toNames)} {w : Option (ℕ × Option ℕ)}
    {a : Clause Voc.toNames} {r : Option (Clause Voc.toNames)} (hit : Item.table ℓ false p cols w a r ∈ P.prog.items)
    (ha : Binds a (cols.map Col.var)) (hr : BindsOpt r (cols.map Col.var)) (i : ℕ) :
    RI P τ D C S i p = rowsOf (outStr P τ D C S) i (cols.map Col.var)
      (.since (winI w) (.neg (rmF (cols.map Col.var) r)) (letF a (cols.map Col.var))) := by
  set xs := cols.map Col.var
  rw [table_rows τ D C S hO hτ hit i]
  ext row
  simp only [Set.mem_setOf_eq]
  constructor
  · rintro ⟨j, hj, hn, hja, hk⟩
    rw [let_meaning' j a xs ha] at hja
    obtain ⟨v, hv, hs⟩ := hja
    refine ⟨v, hv, j, hj, (mem_winI w _).2 hn, hs, fun k h1 h2 hrk => hk k h1 h2 ?_⟩
    rw [rmSet_meaning k r xs hr]
    exact ⟨v, hv, hrk⟩
  · rintro ⟨v, hv, j, hj, hI, hs, hk⟩
    refine ⟨j, hj, (mem_winI w _).1 hI, ?_, fun k h1 h2 hrk => ?_⟩
    · rw [let_meaning' j a xs ha]; exact ⟨v, hv, hs⟩
    · rw [rmSet_meaning k r xs hr, rowsOf_iff (fv_rmF xs r hr) hv] at hrk
      exact hk k h1 h2 hrk

/-- **A lagged table means `●_[n,b] c`.** -/
theorem lagged_meaning {ℓ : Option Label} {p : Voc.ℰ} {cols : List (Col Voc.toNames)} {w : Option (ℕ × Option ℕ)}
    {c : Clause Voc.toNames} {r : Option (Clause Voc.toNames)} (hit : Item.table ℓ true p cols w c r ∈ P.prog.items)
    (hc : Binds c (cols.map Col.var)) (i : ℕ) :
    RI P τ D C S i p = rowsOf (outStr P τ D C S) i (cols.map Col.var)
      (.prev (winI w) (letF c (cols.map Col.var))) := by
  set xs := cols.map Col.var
  rw [lagged_rows τ D C S hO hτ hit i]
  ext row
  simp only [Set.mem_setOf_eq]
  constructor
  · rintro ⟨hi, hc', hn⟩
    rw [let_meaning' (i - 1) c xs hc] at hc'
    obtain ⟨v, hv, hs⟩ := hc'
    exact ⟨v, hv, hi, hs, (mem_winI w _).2 hn⟩
  · rintro ⟨v, hv, hi, hs, hI⟩
    refine ⟨hi, ?_, (mem_winI w _).1 hI⟩
    rw [let_meaning' (i - 1) c xs hc]; exact ⟨v, hv, hs⟩

end EnfflashVerified.Mean
