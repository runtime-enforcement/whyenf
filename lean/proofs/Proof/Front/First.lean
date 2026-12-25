/-
  **The first pass keeps the meaning** (`simpFirst_sem`): the formula that `simpFirst` gives has a
  translation when the formula given has, holds at the same time-points of every structure, for
  every valuation, and has no other free variables.
-/
import Efc.First
import Proof.Front.QuantFvRev
import Proof.Front.Pass
import Proof.Front.Erase
import Proof.Compiler.AcSimp3
import Proof.FrontLink

namespace EnfflashVerified.Front
open Paper Efc

variable {V : Type} {S : EnfflashCore.Sem V}

/-! ### The formula with types and back -/

mutual
theorem term_untyped : ∀ t : Efc.Term String, Term.mapV Prod.fst (Term.mapV (fun x => (x, Efc.Ty.int)) t) = t
  | .var _ | .const _ => rfl
  | .app f ts => by simp only [Term.mapV, terms_untyped ts]
theorem terms_untyped : ∀ ts : List (Efc.Term String),
    Term.mapVList Prod.fst (Term.mapVList (fun x => (x, Efc.Ty.int)) ts) = ts
  | [] => rfl
  | t :: ts => by simp only [Term.mapVList, term_untyped t, terms_untyped ts]
end

theorem map_untyped (xs : List String) : (xs.map fun x => (x, Efc.Ty.int)).map Prod.fst = xs := by simp [Function.comp_def]

mutual
theorem form_untyped : ∀ f : Form String Unit, Form.mapV Prod.fst (Form.mapV (fun x => (x, Efc.Ty.int)) f) = f
  | .TT | .FF => rfl
  | .eqConst t _ => by simp only [Form.mapV, term_untyped t]
  | .pred _ ts => by simp only [Form.mapV, terms_untyped ts]
  | .pred' _ ts f => by simp only [Form.mapV, terms_untyped ts, formula_untyped f]
  | .flet _ _ vs f g | .flet' _ _ vs f g => by
    simp only [Form.mapV, formula_untyped f, formula_untyped g, List.map_map]; congr 1; simp [Function.comp_def]
  | .agg _ _ t gs f => by simp only [Form.mapV, term_untyped t, map_untyped, formula_untyped f]
  | .top _ _ ts gs f => by simp only [Form.mapV, terms_untyped ts, map_untyped, formula_untyped f]
  | .neg f | .exists _ f | .forall _ f | .prev _ f | .next _ f | .once _ f | .eventually _ f
  | .historically _ f | .always _ f | .type f _ | .label _ f => by simp only [Form.mapV, formula_untyped f]
  | .and _ fs | .or _ fs => by simp only [Form.mapV, formulas_untyped fs]
  | .imp _ f g | .since _ _ f g | .until _ _ f g => by simp only [Form.mapV, formula_untyped f, formula_untyped g]
theorem formula_untyped : ∀ f : F String Unit, F.mapV Prod.fst (F.mapV (fun x => (x, Efc.Ty.int)) f) = f
  | .mk f _ => by simp only [F.mapV, form_untyped f]
theorem formulas_untyped : ∀ fs : List (F String Unit),
    F.mapVList Prod.fst (F.mapVList (fun x => (x, Efc.Ty.int)) fs) = fs
  | [] => rfl
  | f :: fs => by simp only [F.mapVList, formula_untyped f, formulas_untyped fs]
end

/-! ### Formulas without instances, over some variables -/

mutual
theorem acOkForm_some (p : TVar → Bool) : ∀ f : Form TVar Unit, Form.hasPrime f = false →
    (∀ x ∈ Form.allVars f, p x = true) → acOkForm (some p) f = true
  | .TT, _, _ | .FF, _, _ | .eqConst .., _, _ | .pred .., _, _ => rfl
  | .pred' .., h, _ | .flet' .., h, _ => by simp [Form.hasPrime] at h
  | .flet _ _ vs f g, h, hx => by
    simp only [Form.hasPrime, Bool.or_eq_false_iff] at h
    simp only [acOkForm, Option.isSome_some, Bool.true_and, Bool.and_eq_true]
    exact ⟨acOkF_some p f h.1 fun x hx' => hx x (by simp [Form.allVars, hx']),
      acOkF_some p g h.2 fun x hx' => hx x (by simp [Form.allVars, hx'])⟩
  | .agg _ _ _ _ f, h, hx | .top _ _ _ _ f, h, hx => by
    simp only [Form.hasPrime] at h
    have hf : ∀ x ∈ F.allVars f, p x = true := fun x hx' => hx x (by simp [Form.allVars, hx'])
    simp only [acOkForm, Bool.and_eq_true]
    exact ⟨List.all_eq_true.2 hf, acOkF_some p f h hf⟩
  | .neg f, h, hx | .exists _ f, h, hx | .forall _ f, h, hx | .prev _ f, h, hx | .next _ f, h, hx
  | .once _ f, h, hx | .eventually _ f, h, hx | .historically _ f, h, hx | .always _ f, h, hx
  | .type f _, h, hx | .label _ f, h, hx => by
    simp only [Form.hasPrime] at h; simp only [acOkForm]
    exact acOkF_some p f h fun x hx' => hx x (by simp [Form.allVars, hx'])
  | .and _ fs, h, hx | .or _ fs, h, hx => by
    simp only [Form.hasPrime] at h; simp only [acOkForm]
    exact acOkL_some p fs h fun x hx' => hx x (by simp [Form.allVars, hx'])
  | .imp _ f g, h, hx | .since _ _ f g, h, hx | .until _ _ f g, h, hx => by
    simp only [Form.hasPrime, Bool.or_eq_false_iff] at h
    simp only [acOkForm, Bool.and_eq_true]
    exact ⟨acOkF_some p f h.1 fun x hx' => hx x (by simp [Form.allVars, hx']),
      acOkF_some p g h.2 fun x hx' => hx x (by simp [Form.allVars, hx'])⟩
theorem acOkF_some (p : TVar → Bool) : ∀ f : Enf.TF, F.hasPrime f = false →
    (∀ x ∈ F.allVars f, p x = true) → acOkF (some p) f = true
  | .mk f _, h, hx => by
    rw [acOkF]; exact acOkForm_some p f (by simpa only [F.hasPrime] using h) (by simpa only [F.allVars] using hx)
theorem acOkL_some (p : TVar → Bool) : ∀ fs : List Enf.TF, F.hasPrimeL fs = false →
    (∀ x ∈ F.allVarsL fs, p x = true) → acOkL (some p) fs = true
  | [], _, _ => rfl
  | f :: fs, h, hx => by
    simp only [F.hasPrimeL, Bool.or_eq_false_iff] at h
    simp only [acOkL, Bool.and_eq_true]
    exact ⟨acOkF_some p f h.1 fun x hx' => hx x (by simp [F.allVarsL, hx']),
      acOkL_some p fs h.2 fun x hx' => hx x (by simp [F.allVarsL, hx'])⟩
end

mutual
theorem acOkForm_prime {P : Allowed} : ∀ f : Form TVar Unit, acOkForm P f = true → Form.hasPrime f = false
  | .TT, _ | .FF, _ | .eqConst .., _ | .pred .., _ => rfl
  | .pred' .., h | .flet' .., h => by simp [acOkForm] at h
  | .flet _ _ _ f g, h => by
    simp only [acOkForm, Bool.and_eq_true] at h
    simp only [Form.hasPrime, acOkF_prime f h.1.2, acOkF_prime g h.2, Bool.or_false]
  | .agg _ _ _ _ f, h | .top _ _ _ _ f, h => by
    simp only [acOkForm, Bool.and_eq_true] at h
    simp only [Form.hasPrime, acOkF_prime f h.2]
  | .neg f, h | .exists _ f, h | .forall _ f, h | .prev _ f, h | .next _ f, h
  | .once _ f, h | .eventually _ f, h | .historically _ f, h | .always _ f, h
  | .type f _, h | .label _ f, h => by
    simp only [acOkForm] at h; simp only [Form.hasPrime, acOkF_prime f h]
  | .and _ fs, h | .or _ fs, h => by simp only [acOkForm] at h; simp only [Form.hasPrime, acOkL_prime fs h]
  | .imp _ f g, h | .since _ _ f g, h | .until _ _ f g, h => by
    simp only [acOkForm, Bool.and_eq_true] at h
    simp only [Form.hasPrime, acOkF_prime f h.1, acOkF_prime g h.2, Bool.or_false]
theorem acOkF_prime {P : Allowed} : ∀ f : Enf.TF, acOkF P f = true → F.hasPrime f = false
  | .mk f _, h => by rw [F.hasPrime]; exact acOkForm_prime f (by simpa only [acOkF] using h)
theorem acOkL_prime {P : Allowed} : ∀ fs : List Enf.TF, acOkL P fs = true → F.hasPrimeL fs = false
  | [], _ => rfl
  | f :: fs, h => by
    simp only [acOkL, Bool.and_eq_true] at h
    simp only [F.hasPrimeL, acOkF_prime f h.1, acOkL_prime fs h.2, Bool.or_false]
end

/-! ### The first pass -/

/-- Constants equal for `Dom.beq` are equal, if floats with the same bits are. -/
theorem dom_beq_eq (hfl : ∀ a b : Float, a.toBits = b.toBits → a = b) {a b : Efc.Dom} (h : Efc.Dom.beq a b = true) :
    a = b := by
  cases a <;> cases b <;> simp [Efc.Dom.beq] at h
  · rw [h]
  · rw [h]
  · rw [hfl _ _ h]

variable {N : Names String V}

theorem bodyOk_some {X : Set String} (hinj : ∀ x ∈ X, ∀ y ∈ X, N.var x = N.var y → x = y) {p : TVar → Bool}
    (hp : ∀ x, p x = true → x.1 ∈ X) : AcBodyOk S (some p) (liftN N) where
  keep := by
    intro f f' φ φ' hb hf' hfv hvs h h' y hy
    obtain ⟨x, hx, rfl⟩ := formula_efv (N := liftN N) (fun a b e => congrArg N.var e) f h y hy
    have hx' : x ∈ fv f' := by simpa using List.all_eq_true.1 hfv x hx
    exact formula_efv_rev (N := liftN N) (X := {x | p x = true}) (fun a ha b hb e => hinj _ (hp a ha) _ (hp b hb) e)
      f' (fun x hx => List.all_eq_true.1 hb x (hvs x hx)) (acOkF_prime f' hf') h' x hx'

/-- **The first pass keeps the meaning** at every time-point of every structure. The names of the
    variables have different numbers (`hinj`), and floats with the same bits are equal (`hN`). -/
theorem simpFirst_sem {f : Formula} (hinj : ∀ x ∈ F.allVars f, ∀ y ∈ F.allVars f, N.var x = N.var y → x = y)
    (hN : DomOk (liftN N)) {φ : UFormula S.voc} (h : formula N f = some φ) :
    ∃ φ', formula N (simpFirst f) = some φ' ∧ φ'.fv ⊆ φ.fv ∧ ∀ σ v i, φ'.sat σ v i ↔ φ.sat σ v i := by
  unfold simpFirst
  dsimp only
  split
  rotate_left
  · exact ⟨φ, h, le_rfl, fun _ _ _ => Iff.rfl⟩
  rename_i hok
  simp only [firstOk, Bool.and_eq_true, Bool.not_eq_true'] at hok
  have hv : F.allVars (untyped f) = (F.allVars f).map fun x => (x, Efc.Ty.int) := formula_vars_mapV _ f
  let p : TVar → Bool := fun x => decide (x.1 ∈ F.allVars f)
  have hf : acOkF (some p) (untyped f) = true := acOkF_some p _ hok.1.1 fun x hx => by
    rw [hv, List.mem_map] at hx
    obtain ⟨x, hx, rfl⟩ := hx
    exact decide_eq_true hx
  have hB : AcBodyOk S (some p) (liftN N) := bodyOk_some (X := {x | x ∈ F.allVars f}) hinj fun x hx => of_decide_eq_true hx
  have h1 : formula (liftN N) (untyped f) = some φ := by rw [formula_erase, untyped, formula_untyped]; exact h
  obtain ⟨φ', h', he, -⟩ := acs_soundP hN hB _ φ hf h1
  exact ⟨φ', by rw [erase, ← formula_erase]; exact h', he.2, he.1⟩

/-- What the formula given reads, the simplified one does. -/
theorem simpFirst_items (f : Formula) : items f ⊆ items (simpFirst f) := by
  unfold simpFirst
  dsimp only
  split
  · rename_i hok
    simp only [firstOk, Bool.and_eq_true] at hok
    intro i hi
    exact List.mem_eraseDups.1 (of_decide_eq_true (List.all_eq_true.1 hok.1.2 i hi))
  · exact fun _ h => h

/-- The simplified formula has no variable that the formula given has not. -/
theorem simpFirst_vars (f : Formula) : F.allVars (simpFirst f) ⊆ F.allVars f := by
  unfold simpFirst
  dsimp only
  split
  · rename_i hok
    simp only [firstOk, Bool.and_eq_true] at hok
    intro i hi
    exact List.mem_eraseDups.1 (of_decide_eq_true (List.all_eq_true.1 hok.2 i hi))
  · exact fun _ h => h

end EnfflashVerified.Front
