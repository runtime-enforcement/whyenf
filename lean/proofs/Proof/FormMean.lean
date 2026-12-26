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
open Paper EnfflashCore EnfflashCore.Ext Ord

variable {V : Type} [Vals V]

variable {Voc : Vocabulary}

theorem sat_congr : ∀ (φ : UFormula Voc) (σ : Str Voc.toSignature) (v w : Val Voc) (i : ℕ),
    (∀ x ∈ φ.fv, v x = w x) → (φ.sat σ v i ↔ φ.sat σ w i)
  | .top, _, _, _, _, _ => Iff.rfl
  | .pred e ts, σ, v, w, i, h => by simp only [UFormula.sat]; rw [Term.evalList_congr v w ts h]
  | .neg φ, σ, v, w, i, h => by simp only [UFormula.sat]; rw [sat_congr φ σ v w i h]
  | .and φ ψ, σ, v, w, i, h => by
    simp only [UFormula.sat]
    rw [sat_congr φ σ v w i fun x hx => h x (.inl hx), sat_congr ψ σ v w i fun x hx => h x (.inr hx)]
  | .ex x φ, σ, v, w, i, h => by
    simp only [UFormula.sat]
    refine exists_congr fun d => sat_congr φ σ _ _ i fun y hy => ?_
    by_cases hyx : y = x
    · subst hyx; simp [Val.upd]
    · simp only [Val.upd, Function.update_of_ne hyx]; exact h y ⟨hy, hyx⟩
  | .next I φ, σ, v, w, i, h => by simp only [UFormula.sat]; rw [sat_congr φ σ v w _ h]
  | .prev I φ, σ, v, w, i, h => by simp only [UFormula.sat]; rw [sat_congr φ σ v w _ h]
  | .since I φ ψ, σ, v, w, i, h => by
    simp only [UFormula.sat]
    refine exists_congr fun j => ?_
    simp only [sat_congr φ σ v w _ fun x hx => h x (.inl hx), sat_congr ψ σ v w _ fun x hx => h x (.inr hx)]
  | .«until» I φ ψ, σ, v, w, i, h => by
    simp only [UFormula.sat]
    refine exists_congr fun j => ?_
    simp only [sat_congr φ σ v w _ fun x hx => h x (.inl hx), sat_congr ψ σ v w _ fun x hx => h x (.inr hx)]
  | .letin e xs φ ψ, σ, v, w, i, h => sat_congr ψ _ v w i h
  | .agg ys ω ss gs φ, σ, v, w, i, h => by
    have hg : gs.map v = gs.map w := List.map_congr_left fun x hx => h x (.inl hx)
    have hy : ys.map v = ys.map w := List.map_congr_left fun x hx => h x (.inr hx)
    simp only [UFormula.sat, hg, hy]
  | .eq t c, σ, v, w, i, h => by simp only [UFormula.sat]; rw [Term.eval_congr v w t h]

variable (P : XProgram Voc) (τ : ℕ → ℕ) (D C S : ℕ → Set (REv Voc))

/-- The output trace, with the events of the defined names. -/
def outStr : Str Voc.toSignature := ⟨τ, fun i => {ev | ev.args ∈ RI P τ D C S i ev.e}⟩

/-- The rows of the interpretations have the arities of their names. -/
def Arity : Prop := ∀ i p r, r ∈ RI P τ D C S i p → r.length = Voc.ι p

variable {P τ D C S}

theorem rowsAt_out (h : Arity P τ D C S) (i : ℕ) (p : Voc.ℰ) :
    RI P τ D C S i p = rowsAt (outStr P τ D C S) i p := by
  ext r
  simp only [rowsAt, outStr, Set.mem_setOf_eq]
  constructor
  · intro hr; exact ⟨⟨p, r, h i p r hr⟩, hr, rfl, rfl⟩
  · rintro ⟨ev, hev, rfl, rfl⟩; exact hev

/-- The rows where `φ` holds, for the columns `xs`. -/
def rowsOf (σ : Str Voc.toSignature) (i : ℕ) (xs : List Voc.𝕍) (φ : UFormula Voc) : Set (List Voc.𝔻) :=
  {r | ∃ v : Val Voc, xs.map v = r.map some ∧ φ.sat σ v i}

theorem rowsOf_iff {σ : Str Voc.toSignature} {i : ℕ} {xs : List Voc.𝕍} {φ : UFormula Voc}
    (hfv : φ.fv ⊆ {x | x ∈ xs}) {r : List Voc.𝔻} {v : Val Voc} (hv : xs.map v = r.map some) :
    r ∈ rowsOf σ i xs φ ↔ φ.sat σ v i := by
  constructor
  · rintro ⟨w, hw, h⟩
    refine (sat_congr φ σ v w i fun x hx => ?_).2 h
    have := hv.trans hw.symm
    exact (List.map_inj_left.1 this) x (hfv hx)
  · intro h; exact ⟨v, hv, h⟩

theorem let_meaning' (hA : Arity P τ D C S) (i : ℕ) (c : Clause Voc) (xs : List Voc.𝕍) (hb : Binds c xs) :
    rows (RI P τ D C S i) c xs = rowsOf (outStr P τ D C S) i xs (letF c xs) := by
  ext r; exact let_rows (rowsAt_out hA i) c xs hb r

/-- **A filter let means its formula.** -/
theorem filter_meaning (hO : Ordered P.prog.defs) (hA : Arity P τ D C S) {ℓ : Option Label} {p : Voc.ℰ}
    {cols : List (Col Voc)} {c : Clause Voc} (hit : Item.let_ ℓ true p cols c ∈ P.prog.items)
    (hb : FBinds c (cols.map Col.name)) (i : ℕ) :
    RI P τ D C S i p = rowsOf (outStr P τ D C S) i (cols.map Col.name) (letF c (cols.map Col.name)) := by
  rw [interp_def τ D C S hO (Fin.defs_mem hit rfl) i]
  ext r
  exact filter_let_rows (rowsAt_out hA i) c _ hb r

/-- **An aggregation means its formula**, with fresh variables `ys` for its outputs. -/
theorem agg_meaning (hO : Ordered P.prog.defs) (hA : Arity P τ D C S) {ℓ : Option Label} {p : Voc.ℰ}
    {cols : List (Col Voc)} {g : Voc.Ω} {ss : List (Term Voc)} {gs : List Voc.𝕍} {c : Clause Voc}
    (hit : Item.agg ℓ p cols g ss gs c ∈ P.prog.items) (V : Set Voc.𝕍) (hb : ABinds c V)
    (ys : List Voc.𝕍) (hyn : ys.Nodup) (hdis : ∀ y ∈ ys, y ∉ gs) (hlen : ys.length = (Voc.ι' g).2)
    (i : ℕ) :
    RI P τ D C S i p = rowsOf (outStr P τ D C S) i (gs ++ ys) (.agg ys g ss gs (clauseF c)) := by
  rw [interp_def τ D C S hO (Fin.defs_mem hit rfl) i]
  ext r
  exact agg_rows (ℓ := ℓ) (p := p) (cols := cols) (rowsAt_out hA i) V hb ys hyn hdis hlen (tabs P τ D C S i) (τ i) r

/-- The formula of what a table removes. -/
noncomputable def rmF (xs : List Voc.𝕍) : Option (Clause Voc) → UFormula Voc
  | some r => letF r xs
  | none => .neg .top

def BindsOpt (r : Option (Clause Voc)) (xs : List Voc.𝕍) : Prop := ∀ c ∈ r, Binds c xs

theorem rmSet_meaning (hA : Arity P τ D C S) (i : ℕ) (r : Option (Clause Voc)) (xs : List Voc.𝕍) (hb : BindsOpt r xs) :
    rmSet (RI P τ D C S i) xs r = rowsOf (outStr P τ D C S) i xs (rmF xs r) := by
  cases r with
  | none =>
    ext row; simp [rmSet, rowsOf, rmF, UFormula.sat]
  | some r => exact let_meaning' hA i r xs (hb r rfl)

theorem fv_rmF (xs : List Voc.𝕍) (r : Option (Clause Voc)) (hb : BindsOpt r xs) :
    (rmF xs r).fv ⊆ {x | x ∈ xs} := by
  cases r with
  | none => simp [rmF, UFormula.fv]
  | some r => exact fv_letF r xs (hb r rfl)

/-- The interval `[n, b]`, or none if it is empty. -/
noncomputable def winF (n : ℕ) (b : ℕ∞) (f : Interval → UFormula Voc) : UFormula Voc :=
  if h : (n : ℕ∞) ≤ b then f (Interval.icc n b h) else .neg .top

theorem mem_icc {n : ℕ} {b : ℕ∞} (h : (n : ℕ∞) ≤ b) (d : ℕ) :
    d ∈ Interval.icc n b h ↔ n ≤ d ∧ (d : ℕ∞) ≤ b := Iff.rfl


variable (hO : Ordered P.prog.defs) (hA : Arity P τ D C S)
include hO hA

/-- **A let means its formula.** -/
theorem let_meaning {ℓ : Option Label} {p : Voc.ℰ} {cols : List (Col Voc)} {c : Clause Voc}
    (hit : Item.let_ ℓ false p cols c ∈ P.prog.items) (hb : Binds c (cols.map Col.name)) (i : ℕ) :
    RI P τ D C S i p = rowsOf (outStr P τ D C S) i (cols.map Col.name) (letF c (cols.map Col.name)) := by
  rw [interp_def τ D C S hO (Fin.defs_mem hit rfl) i]
  exact let_meaning' hA i c _ hb


variable (hτ : Monotone τ)
include hτ

/-- **A table means `(¬ r) S_[n,b] a`.** -/
theorem table_meaning {ℓ : Option Label} {p : Voc.ℰ} {cols : List (Col Voc)} {w : Option (ℕ × ℕ∞)}
    {a : Clause Voc} {r : Option (Clause Voc)} (hit : Item.table ℓ false p cols w a r ∈ P.prog.items)
    (ha : Binds a (cols.map Col.name)) (hr : BindsOpt r (cols.map Col.name)) (i : ℕ) :
    RI P τ D C S i p = rowsOf (outStr P τ D C S) i (cols.map Col.name)
      (winF (w.getD (0, ⊤)).1 (w.getD (0, ⊤)).2 fun I =>
        .since I (.neg (rmF (cols.map Col.name) r)) (letF a (cols.map Col.name))) := by
  set xs := cols.map Col.name
  rw [table_rows τ D C S hO hτ hit i]
  ext row
  simp only [Set.mem_setOf_eq]
  unfold winF
  split
  · rename_i hnb
    constructor
    · rintro ⟨j, hj, hn, hb, hja, hk⟩
      rw [let_meaning' hA j a xs ha] at hja
      obtain ⟨v, hv, hs⟩ := hja
      refine ⟨v, hv, j, hj, (mem_icc hnb _).2 ⟨hn, hb⟩, hs, fun k h1 h2 hrk => hk k h1 h2 ?_⟩
      rw [rmSet_meaning hA k r xs hr]
      exact ⟨v, hv, hrk⟩
    · rintro ⟨v, hv, j, hj, hI, hs, hk⟩
      refine ⟨j, hj, ((mem_icc hnb _).1 hI).1, ((mem_icc hnb _).1 hI).2, ?_, fun k h1 h2 hrk => ?_⟩
      · rw [let_meaning' hA j a xs ha]; exact ⟨v, hv, hs⟩
      · rw [rmSet_meaning hA k r xs hr, rowsOf_iff (fv_rmF xs r hr) hv] at hrk
        exact hk k h1 h2 hrk
  · rename_i hnb
    constructor
    · rintro ⟨j, _, hn, hb, _⟩; exact absurd ((Nat.cast_le.2 hn).trans hb) hnb
    · rintro ⟨v, _, h⟩; exact absurd trivial h

/-- **A lagged table means `●_[n,b] c`.** -/
theorem lagged_meaning {ℓ : Option Label} {p : Voc.ℰ} {cols : List (Col Voc)} {w : Option (ℕ × ℕ∞)}
    {c : Clause Voc} {r : Option (Clause Voc)} (hit : Item.table ℓ true p cols w c r ∈ P.prog.items)
    (hc : Binds c (cols.map Col.name)) (i : ℕ) :
    RI P τ D C S i p = rowsOf (outStr P τ D C S) i (cols.map Col.name)
      (winF (w.getD (0, ⊤)).1 (w.getD (0, ⊤)).2 fun I => .prev I (letF c (cols.map Col.name))) := by
  set xs := cols.map Col.name
  rw [lagged_rows τ D C S hO hτ hit i]
  ext row
  simp only [Set.mem_setOf_eq]
  unfold winF
  split
  · rename_i hnb
    constructor
    · rintro ⟨hi, hc', hn, hb⟩
      rw [let_meaning' hA (i - 1) c xs hc] at hc'
      obtain ⟨v, hv, hs⟩ := hc'
      exact ⟨v, hv, hi, hs, (mem_icc hnb _).2 ⟨hn, hb⟩⟩
    · rintro ⟨v, hv, hi, hs, hI⟩
      refine ⟨hi, ?_, ((mem_icc hnb _).1 hI).1, ((mem_icc hnb _).1 hI).2⟩
      rw [let_meaning' hA (i - 1) c xs hc]; exact ⟨v, hv, hs⟩
  · rename_i hnb
    constructor
    · rintro ⟨_, _, hn, hb⟩; exact absurd ((Nat.cast_le.2 hn).trans hb) hnb
    · rintro ⟨v, _, h⟩; exact absurd trivial h

end EnfflashVerified.Mean
