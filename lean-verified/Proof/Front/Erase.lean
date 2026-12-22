/-
  **The typed formula means what the formula given means** (`front_equiv`): numbering a typed
  variable `(x, t)` as `x` (`liftN`), a typed formula means what it means without the types
  (`formula_erase`), so a formula that passes the front end's check (`frontOk`: α-equivalent to
  the formula given, without its types) means what the formula given means.
-/
import Proof.Front.AlphaTr

namespace EnfflashVerified.Front
open Paper

variable {V : Type} {S : EnfflashCore.Sem V}

/-- The numbers of typed variables: those of their names. -/
def liftN (N : Names String V) : Names Efc.TVar V :=
  { ev := N.ev, fn := N.fn, agg := N.agg, op := N.op, var := fun x => N.var x.1, dom := N.dom }

variable {N : Names String V}

mutual
theorem term_erase : ∀ (t : Efc.Term Efc.TVar), term (S := S) (liftN N) t = term N (Efc.Term.mapV Prod.fst t)
  | .var x => rfl
  | .const d => rfl
  | .app f ts => by simp only [term, Efc.Term.mapV, terms_erase ts]; rfl
theorem terms_erase : ∀ (ts : List (Efc.Term Efc.TVar)),
    terms (S := S) (liftN N) ts = terms N (Efc.Term.mapVList Prod.fst ts)
  | [] => rfl
  | t :: ts => by simp only [terms, Efc.Term.mapVList, term_erase t, terms_erase ts]
end

mutual
theorem form_erase : ∀ (f : Efc.Form Efc.TVar Unit),
    form (S := S) (liftN N) f = form N (Efc.Form.mapV Prod.fst f)
  | .TT | .FF => rfl
  | .eqConst t d => by simp only [form, Efc.Form.mapV, term_erase t]; rfl
  | .pred p ts => by simp only [form, Efc.Form.mapV, terms_erase ts]; rfl
  | .pred' p ts _ => by simp only [form, Efc.Form.mapV, terms_erase ts]; rfl
  | .flet n ty vs a b | .flet' n ty vs a b => by
    simp only [form, Efc.Form.mapV, formula_erase a, formula_erase b, List.map_map]; rfl
  | .agg s op x y a => by
    simp only [form, Efc.Form.mapV, formula_erase a, term_erase x, List.map_map]; rfl
  | .top s op x y a => by
    simp only [form, Efc.Form.mapV, formula_erase a, terms_erase x, List.map_map]; rfl
  | .neg a => by simp only [form, Efc.Form.mapV, formula_erase a]
  | .and _ fs => by simp only [form, Efc.Form.mapV, conj_erase fs]
  | .or _ fs => by simp only [form, Efc.Form.mapV, disj_erase fs]
  | .imp _ a b => by simp only [form, Efc.Form.mapV, formula_erase a, formula_erase b]
  | .exists x a | .forall x a => by simp only [form, Efc.Form.mapV, formula_erase a]; rfl
  | .prev _ a | .next _ a | .once _ a | .eventually _ a | .historically _ a | .always _ a => by
    simp only [form, Efc.Form.mapV, formula_erase a]
  | .since _ _ a b | .until _ _ a b => by simp only [form, Efc.Form.mapV, formula_erase a, formula_erase b]
  | .type a _ | .label _ a => by simp only [form, Efc.Form.mapV, formula_erase a]
theorem formula_erase : ∀ (f : Efc.F Efc.TVar Unit),
    formula (S := S) (liftN N) f = formula N (Efc.F.mapV Prod.fst f)
  | .mk f () => form_erase f
theorem conj_erase : ∀ (fs : List (Efc.F Efc.TVar Unit)),
    conj (S := S) (liftN N) fs = conj N (Efc.F.mapVList Prod.fst fs)
  | [] => rfl
  | [f] => by simp only [conj, Efc.F.mapVList, formula_erase f]
  | f :: g :: fs => by
    have := conj_erase (g :: fs)
    simp only [Efc.F.mapVList] at this
    simp only [conj, Efc.F.mapVList, formula_erase f, this]
theorem disj_erase : ∀ (fs : List (Efc.F Efc.TVar Unit)),
    disj (S := S) (liftN N) fs = disj N (Efc.F.mapVList Prod.fst fs)
  | [] => rfl
  | [f] => by simp only [disj, Efc.F.mapVList, formula_erase f]
  | f :: g :: fs => by
    have := disj_erase (g :: fs)
    simp only [Efc.F.mapVList] at this
    simp only [disj, Efc.F.mapVList, formula_erase f, this]
end

/-- **The front end** (`convertVars`, `typeFormula`): a typed formula that passes its check
    means what the formula given means. -/
theorem front_equiv {X : Set String} (hinj : ∀ x ∈ X, ∀ y ∈ X, N.var x = N.var y → x = y)
    {f : Efc.Formula} {g : Efc.TyFormula} (hfX : ∀ x ∈ Efc.F.allVars f, x ∈ X)
    (hgX : ∀ x ∈ Efc.F.allVars (Efc.erase g), x ∈ X)
    (h : Efc.frontOk f g = true) {φ : UFormula S.voc} (hf : formula N f = some φ) :
    ∃ ψ, formula (liftN N) g = some ψ ∧ Equiv φ ψ := by
  obtain ⟨ψ, hg, he⟩ := convert_equiv hinj hfX hgX h hf
  exact ⟨ψ, by rw [formula_erase]; exact hg, he⟩

end EnfflashVerified.Front
