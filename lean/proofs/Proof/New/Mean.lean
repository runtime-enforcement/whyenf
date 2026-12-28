import trusted.Spec.Tool
import Proof.New.MeanAttr

/-!
# The meaning of policies, one lemma for each operator

`Formula.On`, `Formula.frees`, `Term.value`, `Term.frees` are only short names, internal to `Proof/New`: they are `Draft.Formula.sat`,
`Draft.Formula.fv`, `Draft.Term.eval`, `Draft.Term.vars` (`trusted/Spec/Semantics.lean`) for the names and values of the tool. The lemmas say
what they are for each operator. A LET changes what a formula is read on, and its events need not fit in memory. So the lemmas are
about a `Read`, not a `Trace`. `sat_on`: `MFOTL.sat` is `On`. -/

namespace EnfflashVerified
open Aeneas Aeneas.Std

/-- What a policy is read on (`Draft.Str`), with its times in order. -/
structure Read where
  τ : ℕ → ℕ
  D : ℕ → Set (String × List Value)
  mono : Monotone τ

/-- `Trace.read` -/
def Trace.toRead (σ : Trace) : Read := ⟨σ.τ, fun i => {x | ∃ ev ∈ σ.D i, ev.1 = str x.1 ∧ ev.2.val = x.2}, σ.mono⟩

/-- `Draft.Term.eval` -/
def _root_.Draft.Term.value (M : Meaning) (v : String → Value) (t : Draft.Term ToolNames) : Value := Draft.Term.eval M.voc v t
/-- `Draft.Term.vars` -/
def _root_.Draft.Term.frees (t : Draft.Term ToolNames) : Set String := Draft.Term.vars (Meaning.voc ⟨fun _ _ => .Bool false, fun _ _ _ => ∅⟩) t
/-- `MFOTL.fv` -/
def _root_.Draft.Formula.frees (φ : Draft.Formula ToolNames) : Set String := MFOTL.fv φ
/-- `Draft.Formula.sat` -/
def _root_.Draft.Formula.On (M : Meaning) (φ : Draft.Formula ToolNames) (σ : Read) (v : String → Value) (i : ℕ) : Prop :=
  Draft.Formula.sat (V := M.voc) φ ⟨σ.τ, σ.D⟩ v i

/-- **`On` is `MFOTL.sat`.** -/
theorem sat_on {M : Meaning} {φ : MFOTL} {σ : Trace} {v i} : φ.sat M σ v i ↔ φ.On M σ.toRead v i := Iff.rfl
theorem fv_frees (φ : MFOTL) : φ.fv = φ.frees := rfl

/-! ## Terms -/

section
variable {V : Draft.Vocabulary} {w : V.𝕍 → V.𝔻}
theorem eval_var {x} : Draft.Term.eval V w (.var x) = w x := by rw [Draft.Term.eval]
theorem eval_const {c} : Draft.Term.eval V w (.const c) = V.val c := by rw [Draft.Term.eval]
theorem eval_app {f ts} : Draft.Term.eval V w (.app f ts) = V.fhat f (ts.map (Draft.Term.eval V w)) := by rw [Draft.Term.eval]
theorem vars_var {x} : Draft.Term.vars V (.var x) = {x} := by rw [Draft.Term.vars]
theorem vars_const {c} : Draft.Term.vars V (.const c) = ∅ := by rw [Draft.Term.vars]
theorem vars_app {f ts} : Draft.Term.vars V (.app f ts) = {x | ∃ t ∈ ts, x ∈ Draft.Term.vars V t} := by
  rw [Draft.Term.vars]; simp only [exists_prop]
end

variable {M : Meaning} {v : String → Value}

@[ops] theorem value_var {x : String} : Draft.Term.value M v (.var x) = v x := eval_var (V := M.voc)
@[ops] theorem value_const {c : Const} : Draft.Term.value M v (.const c) = c.value := eval_const (V := M.voc)
@[ops] theorem value_app {f : String} {ts : List (Draft.Term ToolNames)} :
    Draft.Term.value M v (.app f ts) = M.fn (str f) (ts.map (Draft.Term.value M v)) := eval_app (V := M.voc)
@[ops] theorem frees_var {x : String} : Draft.Term.frees (.var x) = {x} := vars_var (V := Meaning.voc _)
@[ops] theorem frees_const {c : Const} : Draft.Term.frees (.const c) = ∅ := vars_const (V := Meaning.voc _)
@[ops] theorem frees_app {f : String} {ts : List (Draft.Term ToolNames)} : Draft.Term.frees (.app f ts) = {x | ∃ t ∈ ts, x ∈ t.frees} :=
  vars_app (V := Meaning.voc _)

/-! The free variables do not depend on what functions mean. -/

theorem vars_voc : ∀ t : Term, Draft.Term.vars M.voc t = t.frees
  | .var _ => (vars_var (V := M.voc)).trans frees_var.symm
  | .const _ => (vars_const (V := M.voc)).trans frees_const.symm
  | .app _ ts => by
      have ih : ∀ t : Draft.Term ToolNames, t ∈ ts → Draft.Term.vars M.voc t = t.frees := fun t _ => vars_voc t
      refine (vars_app (V := M.voc)).trans (Eq.trans ?_ frees_app.symm)
      exact Set.ext fun x => exists_congr fun t => and_congr_right fun h => iff_of_eq (congrArg (x ∈ ·) (ih t h))

theorem fv_voc : ∀ φ : MFOTL, Draft.Formula.fv (V := M.voc) φ = φ.frees
  | .top | .agg .. => rfl
  | .pred _ _ => Set.ext fun x => exists_congr fun t => and_congr_right fun _ => iff_of_eq (congrArg (x ∈ ·) (vars_voc t))
  | .eq t _ => vars_voc t
  | .neg φ | .next _ φ | .prev _ φ | .note _ φ | .letin _ _ _ φ => fv_voc φ
  | .and φ ψ | .since _ φ ψ | .«until» _ φ ψ => congrArg₂ (· ∪ ·) (fv_voc φ) (fv_voc ψ)
  | .ex x φ => congrArg (· \ {x}) (fv_voc φ)

/-! ## Formulas -/

section
variable {φ ψ : Draft.Formula ToolNames} {I : Interval} {x e h op : String} {xs ys gs : List String}
  {ts : List (Draft.Term ToolNames)} {t : Draft.Term ToolNames} {c : Const} {σ : Read} {i : ℕ}

@[ops] theorem frees_top : Draft.Formula.frees .top = ∅ := rfl
@[ops] theorem frees_pred : Draft.Formula.frees (.pred e ts) = {x | ∃ t ∈ ts, x ∈ t.frees} := rfl
@[ops] theorem frees_neg : Draft.Formula.frees (.neg φ) = φ.frees := rfl
@[ops] theorem frees_and : Draft.Formula.frees (.and φ ψ) = φ.frees ∪ ψ.frees := rfl
@[ops] theorem frees_ex : Draft.Formula.frees (.ex x φ) = φ.frees \ {x} := rfl
@[ops] theorem frees_next : Draft.Formula.frees (.next I φ) = φ.frees := rfl
@[ops] theorem frees_prev : Draft.Formula.frees (.prev I φ) = φ.frees := rfl
@[ops] theorem frees_since : Draft.Formula.frees (.since I φ ψ) = φ.frees ∪ ψ.frees := rfl
@[ops] theorem frees_until : Draft.Formula.frees (.«until» I φ ψ) = φ.frees ∪ ψ.frees := rfl
@[ops] theorem frees_letin : Draft.Formula.frees (.letin e xs φ ψ) = ψ.frees := rfl
@[ops] theorem frees_agg : Draft.Formula.frees (.agg ys op ts gs φ) = {x | x ∈ gs} ∪ {x | x ∈ ys} := rfl
@[ops] theorem frees_eq : Draft.Formula.frees (.eq t c) = t.frees := rfl
@[ops] theorem frees_note : Draft.Formula.frees (.note h φ) = φ.frees := rfl

@[ops] theorem on_top : Draft.Formula.On M .top σ v i ↔ True := Iff.rfl
@[ops] theorem on_pred : Draft.Formula.On M (.pred e ts) σ v i ↔ (e, ts.map (Draft.Term.value M v)) ∈ σ.D i := Iff.rfl
@[ops] theorem on_neg : Draft.Formula.On M (.neg φ) σ v i ↔ ¬ φ.On M σ v i := Iff.rfl
@[ops] theorem on_and : Draft.Formula.On M (.and φ ψ) σ v i ↔ φ.On M σ v i ∧ ψ.On M σ v i := Iff.rfl
@[ops] theorem on_ex : Draft.Formula.On M (.ex x φ) σ v i ↔ ∃ d, φ.On M σ (Function.update v x d) i := Iff.rfl
@[ops] theorem on_next : Draft.Formula.On M (.next I φ) σ v i ↔ φ.On M σ v (i + 1) ∧ σ.τ (i + 1) - σ.τ i ∈ I := Iff.rfl
@[ops] theorem on_prev : Draft.Formula.On M (.prev I φ) σ v i ↔ i > 0 ∧ φ.On M σ v (i - 1) ∧ σ.τ i - σ.τ (i - 1) ∈ I := Iff.rfl
@[ops] theorem on_since : Draft.Formula.On M (.since I φ ψ) σ v i ↔
    ∃ j ≤ i, σ.τ i - σ.τ j ∈ I ∧ ψ.On M σ v j ∧ ∀ k, j < k → k ≤ i → φ.On M σ v k := Iff.rfl
@[ops] theorem on_until : Draft.Formula.On M (.«until» I φ ψ) σ v i ↔
    ∃ j ≥ i, σ.τ j - σ.τ i ∈ I ∧ ψ.On M σ v j ∧ ∀ k, i ≤ k → k < j → φ.On M σ v k := Iff.rfl
@[ops] theorem on_letin : Draft.Formula.On M (.letin e xs φ ψ) σ v i ↔
    ψ.On M ⟨σ.τ, fun j => σ.D j ∪ {ev | ∃ v', ev = (e, xs.map v') ∧ φ.On M σ v' j}, σ.mono⟩ v i := Iff.rfl
@[ops] theorem on_eq : Draft.Formula.On M (.eq t c) σ v i ↔ t.value M v = c.value := Iff.rfl
@[ops] theorem on_note : Draft.Formula.On M (.note h φ) σ v i ↔ φ.On M σ v i := Iff.rfl

/-- The solutions of `φ` that agree with `v` on `gs`. -/
def Group (M : Meaning) (φ : Draft.Formula ToolNames) (gs : List String) (σ : Read) (v : String → Value) (i : ℕ) : Set (String → Value) :=
  {v' | φ.On M σ v' i ∧ (∀ x ∈ gs, v' x = v x) ∧ ∀ x ∉ φ.frees, v' x = v x}

@[ops] theorem on_agg : Draft.Formula.On M (.agg ys op ts gs φ) σ v i ↔
    (∀ x ∈ gs, x ∈ φ.frees) ∧ (∀ t ∈ ts, t.frees ⊆ φ.frees) ∧ (Group M φ gs σ v i).Nonempty ∧ ∃ fin : (Group M φ gs σ v i).Finite,
      ys.map v ∈ M.agg (str op) ys.length (fin.toFinset.val.map fun v' => ts.map (Draft.Term.value M v')) := by
  have hG : {v' : String → Value | φ.On M σ v' i ∧ (∀ x ∈ gs, v' x = v x) ∧ ∀ x ∉ Draft.Formula.fv (V := M.voc) φ, v' x = v x} =
      Group M φ gs σ v i :=
    Set.ext fun v' => and_congr Iff.rfl (and_congr Iff.rfl (by rw [fv_voc]; exact Iff.rfl))
  have key : ∀ G G' : Set (String → Value), G = G' →
      ((G.Nonempty ∧ ∃ fin : G.Finite, ys.map v ∈ M.agg (str op) ys.length (fin.toFinset.val.map fun v' => ts.map (Draft.Term.value M v'))) ↔
        G'.Nonempty ∧ ∃ fin : G'.Finite, ys.map v ∈ M.agg (str op) ys.length (fin.toFinset.val.map fun v' => ts.map (Draft.Term.value M v'))) := by
    rintro G _ rfl; exact Iff.rfl
  refine and_congr ?_ (and_congr ?_ (key _ _ hG))
  · exact forall₂_congr fun x _ => iff_of_eq (congrArg (x ∈ ·) (fv_voc φ))
  · exact forall₂_congr fun t _ => iff_of_eq (congrArg₂ (fun A B : Set String => A ⊆ B) (vars_voc t) (fv_voc φ))
end

end EnfflashVerified
#print axioms EnfflashVerified.on_agg
