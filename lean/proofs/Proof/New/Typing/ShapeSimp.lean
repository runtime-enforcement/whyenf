/-
  **`acSimplify` keeps what is said of the atoms, the equations and the bound variables** (`gac`). As CoreKeep.lean, with these three predicates.
-/
import Proof.New.EnfNames
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace ShapeSimp
open Efc

mutual
/-- No LET, aggregation or type annotation; `P` holds of the atoms, `Q` of the equations, `B` of the bound variables. -/
def W {ν ι : Type} (P : String → List (Efc.Term ν) → Prop) (Q : Efc.Term ν → Dom → Prop) (B : ν → Prop) : F ν ι → Prop
  | .mk f _ => WF P Q B f
def WF {ν ι : Type} (P : String → List (Efc.Term ν) → Prop) (Q : Efc.Term ν → Dom → Prop) (B : ν → Prop) : Form ν ι → Prop
  | .TT | .FF => True
  | .eqConst t d => Q t d
  | .pred e ts => P e ts
  | .pred' .. | .flet .. | .flet' .. | .agg .. | .top .. | .type .. => False
  | .exists x f | .forall x f => B x ∧ W P Q B f
  | .neg f | .prev _ f | .next _ f | .once _ f | .eventually _ f | .historically _ f | .always _ f | .label _ f => W P Q B f
  | .and _ fs | .or _ fs => WL P Q B fs
  | .imp _ f g | .since _ _ f g | .until _ _ f g => W P Q B f ∧ W P Q B g
def WL {ν ι : Type} (P : String → List (Efc.Term ν) → Prop) (Q : Efc.Term ν → Dom → Prop) (B : ν → Prop) : List (F ν ι) → Prop
  | [] => True
  | f :: fs => W P Q B f ∧ WL P Q B fs
end

section
variable {ν ι : Type} {P : String → List (Efc.Term ν) → Prop} {Q : Efc.Term ν → Dom → Prop} {B : ν → Prop}
theorem gf_mk {f : Form ν ι} {i : ι} : W P Q B (.mk f i) ↔ WF P Q B f := by simp only [W]
theorem gf_form {f : F ν ι} : WF P Q B f.form ↔ W P Q B f := by cases f; exact gf_mk.symm
theorem gl_iff : ∀ {fs : List (F ν ι)}, WL P Q B fs ↔ ∀ f ∈ fs, W P Q B f
  | [] => by simp [WL]
  | f :: fs => by simp [WL, gl_iff (fs := fs)]
theorem gl_nil : WL P Q B ([] : List (F ν ι)) := by simp [WL]
theorem gl_cons {f : F ν ι} {fs : List (F ν ι)} : WL P Q B (f :: fs) ↔ W P Q B f ∧ WL P Q B fs := by simp [WL]
theorem gl_append {fs gs : List (F ν ι)} : WL P Q B (fs ++ gs) ↔ WL P Q B fs ∧ WL P Q B gs := by
  simp only [gl_iff, List.mem_append, or_imp, forall_and]
theorem WLsub {fs gs : List (F ν ι)} (h : WL P Q B fs) (hs : ∀ g ∈ gs, g ∈ fs) : WL P Q B gs :=
  gl_iff.2 fun g hg => gl_iff.1 h g (hs g hg)

theorem unpr {f : F ν ι} (h : W P Q B f) : WF P Q B (unpr' f) := by
  unfold unpr'
  split
  · rename_i e ts g hg
    have := gf_form.2 h; rw [hg] at this; simp [WF] at this
  · exact gf_form.2 h
end
section
variable {ν ι : Type} [VarLike ν] [BEq ι] {P : String → List (Efc.Term ν) → Prop} {Q : Efc.Term ν → Dom → Prop} {B : ν → Prop}

theorem dedup {fs : List (F ν ι)} (h : WL P Q B fs) : WL P Q B (stableDedup fs) := by
  unfold stableDedup
  have : ∀ (fs acc : List (F ν ι)), WL P Q B fs → WL P Q B acc → WL P Q B (fs.foldl (fun acc f => if acc.contains f then acc else f :: acc) acc) := by
    intro fs
    induction fs with
    | nil => intro _ _ h; exact h
    | cons f fs ih =>
      intro acc h ha
      rw [gl_cons] at h
      rw [List.foldl_cons]
      refine ih _ h.2 ?_
      split
      · exact ha
      · exact gl_cons.2 ⟨h.1, ha⟩
  exact WLsub (this fs [] h gl_nil) fun g hg => List.mem_reverse.1 hg

theorem subsumed {p : F ν ι → List (F ν ι)} {fs : List (F ν ι)} (h : WL P Q B fs) : WL P Q B (removeSubsumed p fs) := by
  refine gl_iff.2 fun g hg => ?_
  simp only [removeSubsumed, List.mem_filterMap] at hg
  obtain ⟨⟨f, i⟩, hf, he⟩ := hg
  split at he
  · cases he
  · cases he; exact gl_iff.1 h _ (List.fst_mem_of_mem_zipIdx hf)

theorem and_step {s : Side} {fs : List (F ν ι)} {f : F ν ι} (h : WL P Q B fs) (hf : W P Q B f) : WL P Q B (andStep s fs f) := by
  have hu := unpr hf
  have h1 : WL P Q B (fs ++ [f]) := gl_append.2 ⟨h, gl_cons.2 ⟨hf, gl_nil⟩⟩
  unfold andStep
  split
  · rename_i e; rw [e] at hu
    split
    · exact gl_append.2 ⟨h, hu⟩
    · exact h1
  · exact h
  · exact h1

theorem or_step {s : Side} {fs : List (F ν ι)} {f : F ν ι} (h : WL P Q B fs) (hf : W P Q B f) : WL P Q B (orStep s fs f) := by
  have hu := unpr hf
  have h1 : WL P Q B (fs ++ [f]) := gl_append.2 ⟨h, gl_cons.2 ⟨hf, gl_nil⟩⟩
  unfold orStep
  split
  · rename_i e; rw [e] at hu
    split
    · exact gl_append.2 ⟨h, hu⟩
    · exact h1
  · exact h
  · exact h1

theorem steps {st : List (F ν ι) → F ν ι → List (F ν ι)} (hst : ∀ fs f, WL P Q B fs → W P Q B f → WL P Q B (st fs f)) :
    ∀ (l acc : List (F ν ι)), WL P Q B l → WL P Q B acc → WL P Q B (l.foldl st acc)
  | [], _, _, h => h
  | f :: l, acc, hl, h => steps hst l _ (gl_cons.1 hl).2 (hst _ _ h (gl_cons.1 hl).1)

theorem finish_and {s : Side} {fs : List (F ν ι)} (h : WL P Q B fs) : WF P Q B (finishAnd s fs) := by
  unfold finishAnd
  split
  · trivial
  · split
    · trivial
    · exact (gf_form.2 (gl_cons.1 h).1)
    · exact h

theorem finish_or {s : Side} {fs : List (F ν ι)} (h : WL P Q B fs) : WF P Q B (finishOr s fs) := by
  unfold finishOr
  split
  · trivial
  · split
    · trivial
    · exact (gf_form.2 (gl_cons.1 h).1)
    · exact h

theorem keep_vars {f g : F ν ι} (hf : W P Q B f) (hg : W P Q B g) : W P Q B (keepVars f g) := by
  unfold keepVars; split <;> assumption

mutual
/-- **`acSimplify` adds no names.** -/
theorem gac : ∀ (f : F ν ι), W P Q B f → W P Q B (acSimplify f)
  | .mk f i, h => by rw [acSimplify, gf_mk]; exact acForm f ((gf_mk.1 h))
termination_by f => sizeOf f

theorem acForm : ∀ (f : Form ν ι), WF P Q B f → WF P Q B (acSimplifyCore f)
  | .TT, h | .FF, h | .eqConst .., h | .pred .., h => by simpa only [acSimplifyCore] using h
  | .pred' .., h | .flet .., h | .flet' .., h | .agg .., h | .top .., h | .type .., h => by simp [WF] at h
  | .prev i f, h | .next i f, h => by simp only [acSimplifyCore]; exact gac f h
  | .neg (.mk (.neg g) _), h => by
    simp only [acSimplifyCore]; exact (gf_form.2 (gac g h))
  | .neg f, h => by
    have h1 := gac f h
    rw [acSimplifyCore.eq_def]
    split <;> rename_i heq <;> cases heq
    · rename_i g _
      exact (gf_form.2 (gac g h))
    · change WF P Q B (match unpr' (acSimplify f) with | .TT => .FF | .FF => .TT | _ => .neg (acSimplify f))
      split <;> trivial
  | .exists x f, h | .forall x f, h => by
    have h1 := gac f h.2
    simp only [acSimplifyCore]
    split <;> first | trivial | exact ⟨h.1, h1⟩
  | .label _ f, h => by
    have h1 := gac f h
    simp only [acSimplifyCore]
    split <;> trivial
  | .once _ f, h | .eventually _ f, h | .historically _ f, h | .always _ f, h => by
    have h1 := gac f h
    simp only [acSimplifyCore]
    repeat' split
    all_goals trivial
  | .imp _ f g, h | .since _ _ f g, h | .until _ _ f g, h => by
    have h1 := gac f h.1; have h2 := gac g h.2
    have u2 := (unpr h2)
    simp only [acSimplifyCore]
    repeat' split
    all_goals first | trivial | exact u2 | exact h1 | exact h2 | exact ⟨h1, h2⟩ | exact (gf_form.2 h2)
  | .and s fs, h => by
    simp only [acSimplifyCore]
    exact finish_and (subsumed (dedup (steps (fun _ _ => and_step) _ _ (acL fs h) gl_nil)))
  | .or s fs, h => by
    simp only [acSimplifyCore]
    exact finish_or (subsumed (dedup (steps (fun _ _ => or_step) _ _ (acL fs h) gl_nil)))
termination_by f => sizeOf f

theorem acL : ∀ (fs : List (F ν ι)), WL P Q B fs → WL P Q B (acSimplifyList fs)
  | [], _ => by simp only [acSimplifyList]; exact gl_nil
  | f :: fs, h => by
    simp only [acSimplifyList]; rw [gl_cons] at h ⊢; exact ⟨gac f h.1, acL fs h.2⟩
termination_by fs => sizeOf fs
end
end
end ShapeSimp
