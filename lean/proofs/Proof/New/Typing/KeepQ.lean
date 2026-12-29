/-
  **No quantifier, LET, aggregation or type annotation** (`QF`): all that `N` (KeepN.lean) asks of what stands below PREVIOUS and NEXT. `acSimplify`, `pushNegs`,
  `mapPredicate` keep it, and `makePastOnly` works on it.
-/
import Proof.New.Typing.Keep
import Proof.New.Typing.ShapeSimp
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open Efc Efc.Enf
namespace GuardKeep

def QF : TF → Prop := ShapeSimp.W (fun _ _ => True) (fun _ _ => True) fun _ => False
abbrev QFo : Form TVar Unit → Prop := ShapeSimp.WF (fun _ _ => True) (fun _ _ => True) fun _ => False
abbrev QFl : List TF → Prop := ShapeSimp.WL (fun _ _ => True) (fun _ _ => True) fun _ => False
theorem q_mk {f i} : QF (.mk f i) ↔ QFo f := ShapeSimp.gf_mk
theorem q_form {f : TF} : QFo f.form ↔ QF f := ShapeSimp.gf_form

theorem q_ac (f : TF) (h : QF f) : QF (acSimplify f) := ShapeSimp.gac f h

mutual
theorem q_noQuant : ∀ (f : TF), QF f → hasQuant f = false
  | .mk f _, h => by simp only [hasQuant]; exact q_noQuantF f (q_mk.1 h)
theorem q_noQuantF : ∀ (f : Form TVar Unit), QFo f → hasQuantF f = false
  | .TT, _ | .FF, _ | .eqConst .., _ | .pred .., _ => by simp [hasQuantF]
  | .neg f, h | .label _ f, h | .prev _ f, h | .next _ f, h | .once _ f, h | .eventually _ f, h | .historically _ f, h | .always _ f, h => by
    simp only [hasQuantF]; exact q_noQuant f h
  | .and _ fs, h | .or _ fs, h => by simp only [hasQuantF]; exact q_noQuantL fs h
  | .imp _ f g, h | .since _ _ f g, h | .until _ _ f g, h => by simp only [hasQuantF, q_noQuant f h.1, q_noQuant g h.2, Bool.or_self]
  | .exists .., h | .forall .., h => h.1.elim
  | .pred' .., h | .agg .., h | .top .., h | .flet .., h | .flet' .., h | .type .., h => h.elim
theorem q_noQuantL : ∀ (fs : List TF), QFl fs → hasQuantL fs = false
  | [], _ => by simp [hasQuantL]
  | f :: fs, h => by simp only [hasQuantL, q_noQuant f h.1, q_noQuantL fs h.2, Bool.or_self]
end

mutual
theorem q_pn (p : Bool) : ∀ (f : TF), QF f → QF (pushNegs p f)
  | .mk f i, h => by
    replace h := q_mk.1 h
    unfold pushNegs
    refine q_mk.2 ?_
    cases f with
    | TT | FF => cases p <;> trivial
    | eqConst | pred => cases p <;> first | exact h | exact q_mk.2 h
    | prev _ g | next _ g | once _ g => cases p <;> exact q_pn true g h
    | neg g => exact q_form.2 (q_pn (!p) g h)
    | eventually _ g | always _ g => cases p <;> exact q_pn _ g h
    | historically _ g => cases p <;> exact q_pn false g h
    | label _ g => exact q_pn p g h
    | and _ gs | or _ gs => cases p <;> exact q_pnL _ gs h
    | imp _ g k => cases p <;> first | exact ⟨q_pn true g h.1, q_pn true k h.2⟩ | exact ShapeSimp.gl_cons.2 ⟨q_pn true g h.1, ShapeSimp.gl_cons.2 ⟨q_pn false k h.2, ShapeSimp.gl_nil⟩⟩
    | since _ _ g k | «until» _ _ g k =>
      cases p <;> first | exact ⟨q_pn true g h.1, q_pn true k h.2⟩ | exact q_mk.2 (⟨q_pn true g h.1, q_pn true k h.2⟩)
    | «exists» | «forall» => exact h.1.elim
    | pred' | agg | top | flet | flet' | type => exact h.elim
theorem q_pnL (p : Bool) : ∀ (fs : List TF), QFl fs → QFl (pushNegsList p fs)
  | [], _ => by simp only [pushNegsList]; exact ShapeSimp.gl_nil
  | f :: fs, h => by simp only [pushNegsList]; exact ShapeSimp.gl_cons.2 ⟨q_pn p f h.1, q_pnL p fs h.2⟩
end

mutual
theorem q_ren {r : Bool → String → String} : ∀ (f : TF) (pol : Bool), QF f → QF (mapPredicate r pol f)
  | .mk f i, pol, h => by
    replace h := q_mk.1 h
    unfold mapPredicate
    refine q_mk.2 ?_
    cases f with
    | TT | FF | eqConst | pred => trivial
    | neg g | label _ g | prev _ g | next _ g | once _ g | eventually _ g | historically _ g | always _ g => exact q_ren g _ h
    | and s fs | or s fs => exact q_renL fs _ h
    | imp s f g | since _ _ f g | «until» _ _ f g => exact ⟨q_ren f _ h.1, q_ren g _ h.2⟩
    | «exists» | «forall» => exact h.1.elim
    | pred' | agg | top | flet | flet' | type => exact h.elim
theorem q_renL {r : Bool → String → String} : ∀ (fs : List TF) (pol : Bool), QFl fs → QFl (mapPredicateList r pol fs)
  | [], pol, _ => by simp only [mapPredicateList]; exact ShapeSimp.gl_nil
  | f :: fs, pol, h => by simp only [mapPredicateList]; exact ShapeSimp.gl_cons.2 ⟨q_ren f _ h.1, q_renL fs _ h.2⟩
end

mutual
theorem q_past : ∀ (f : TF) (q : Bool), QF f → ∃ g, makePastOnly q f = .ok g
  | .mk f i, q, h => by rw [makePastOnly]; exact q_pastF f q (q_mk.1 h)
theorem q_pastF : ∀ (f : Form TVar Unit) (q : Bool), QFo f → ∃ g, makePastOnlyF q f = .ok g
  | .TT, _, _ | .FF, _, _ | .eqConst .., _, _ | .pred .., _, _ => ⟨_, by simp only [makePastOnlyF]; rfl⟩
  | .next .., q, _ => by cases q <;> exact ⟨_, by simp only [makePastOnlyF]; rfl⟩
  | .neg f, q, h => by obtain ⟨g, e⟩ := q_past f (!q) h; exact ⟨_, by simp only [makePastOnlyF, e]; rfl⟩
  | .label _ f, q, h | .prev _ f, q, h | .once _ f, q, h | .historically _ f, q, h => by
    obtain ⟨g, e⟩ := q_past f q h; exact ⟨_, by simp only [makePastOnlyF, e]; rfl⟩
  | .and _ fs, q, h | .or _ fs, q, h => by obtain ⟨g, e⟩ := q_pastL fs q h; exact ⟨_, by simp only [makePastOnlyF, e]; rfl⟩
  | .imp _ f k, q, h | .since _ _ f k, q, h => by
    obtain ⟨g, e⟩ := q_past f (!q) h.1; obtain ⟨g', e'⟩ := q_past k q h.2
    exact ⟨_, by simp only [makePastOnlyF, e, e']; rfl⟩
  | .until _ i _ k, q, h => by
    obtain ⟨g, e⟩ := q_past k q h.2
    simp only [makePastOnlyF]; repeat' split
    all_goals first | exact ⟨_, e⟩ | exact ⟨_, rfl⟩
  | .eventually i f, q, h => by
    obtain ⟨g, e⟩ := q_past f q h
    simp only [makePastOnlyF]; repeat' split
    all_goals first | exact ⟨_, e⟩ | exact ⟨_, rfl⟩
  | .always i f, q, h => by
    obtain ⟨g, e⟩ := q_past f q h
    simp only [makePastOnlyF]; repeat' split
    all_goals first | exact ⟨_, by rw [e]; rfl⟩ | exact ⟨_, rfl⟩
  | .exists .., _, h | .forall .., _, h => h.1.elim
  | .pred' .., _, h | .agg .., _, h | .top .., _, h | .flet .., _, h | .flet' .., _, h | .type .., _, h => h.elim
theorem q_pastL : ∀ (fs : List TF) (q : Bool), QFl fs → ∃ gs, makePastOnlyL q fs = .ok gs
  | [], _, _ => ⟨_, by simp only [makePastOnlyL]; rfl⟩
  | f :: fs, q, h => by
    obtain ⟨g, e⟩ := q_past f q h.1; obtain ⟨gs, e'⟩ := q_pastL fs q h.2
    exact ⟨_, by simp only [makePastOnlyL, e, e']; rfl⟩
end
end GuardKeep
