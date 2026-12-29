/-
  **The compiler's formulas and those of the spec** (Accepts.lean): `Tr f φ` says that `φ` is `f` in the words of the spec, one case per operator.
  `tr_of`: this is what `IsFormula` gives. `v_of_grd`: what the paper's Figure 6 guards, the compiler's `V` guards.
-/
import Proof.New.Typing.Accepts
import Proof.New.Typing.Keep
set_option linter.unusedVariables false
set_option autoImplicit false
open Efc Efc.Enf
open EnfflashVerified (MFOTL)
open EnfflashVerified.Accept
namespace GuardKeep

/-- `t'` is the term `t` without types. -/
def TmTr (t : TT) (t' : EnfflashVerified.Term) : Prop := Pol.term (Efc.Term.mapV Prod.fst t) = .ok t'
def TmsTr (ts : List TT) (ts' : List EnfflashVerified.Term) : Prop := Pol.terms (Efc.Term.mapVList Prod.fst ts) = .ok ts'

mutual
/-- No part of `f` has a type annotation (`+`, `-`). -/
def NoTy : TF → Prop | .mk f _ => NoTyF f
def NoTyF : Form TVar Unit → Prop
  | .TT | .FF | .eqConst .. | .pred .. => True
  | .type .. => False
  | .pred' _ _ f | .agg _ _ _ _ f | .top _ _ _ _ f | .neg f | .exists _ f | .forall _ f | .prev _ f | .next _ f
  | .once _ f | .eventually _ f | .historically _ f | .always _ f | .label _ f => NoTy f
  | .flet _ _ _ f g | .flet' _ _ _ f g | .imp _ f g | .since _ _ f g | .until _ _ f g => NoTy f ∧ NoTy g
  | .and _ fs | .or _ fs => NoTyL fs
def NoTyL : List TF → Prop
  | [] => True
  | f :: fs => NoTy f ∧ NoTyL fs
end

mutual
inductive Tr : TF → MFOTL → Prop
  | TT {i} : Tr (.mk .TT i) .top
  | FF {i} : Tr (.mk .FF i) (.neg .top)
  | eqConst {t d t' c i} : TmTr t t' → Pol.val d = .ok c → Tr (.mk (.eqConst t d) i) (.eq t' c)
  | pred {e ts ts' i} : TmsTr ts ts' → Tr (.mk (.pred e ts) i) (.pred e ts')
  | flet {e ty ps f g φ ψ i} : Tr f φ → Tr g ψ → Tr (.mk (.flet e ty ps f g) i) (.letin e (ps.map (·.1.1)) φ ψ)
  | agg {y op t gs f t' φ i} : TmTr t t' → Tr f φ → Tr (.mk (.agg y op t gs f) i) (.agg [y.1] (Pol.aggName op) [t'] (gs.map (·.1)) φ)
  | top {ys op ts gs f ts' φ i} : TmsTr ts ts' → Tr f φ → Tr (.mk (.top ys op ts gs f) i) (.agg (ys.map (·.1)) op ts' (gs.map (·.1)) φ)
  | neg {f φ i} : Tr f φ → Tr (.mk (.neg f) i) (.neg φ)
  | and {s fs φs i} : TrL fs φs → Tr (.mk (.and s fs) i) (bigAnd φs)
  | or {s fs φs i} : TrL fs φs → Tr (.mk (.or s fs) i) (Pol.disj φs)
  | imp {s f g φ ψ i} : Tr f φ → Tr g ψ → Tr (.mk (.imp s f g) i) (.neg (.and φ (.neg ψ)))
  | «exists» {x f φ i} : Tr f φ → Tr (.mk (.exists x f) i) (.ex x.1 φ)
  | «forall» {x f φ i} : Tr f φ → Tr (.mk (.forall x f) i) (.neg (.ex x.1 (.neg φ)))
  | prev {I J f φ i} : Pol.ival I = .ok J → Tr f φ → Tr (.mk (.prev I f) i) (.prev J φ)
  | next {I J f φ i} : Pol.ival I = .ok J → Tr f φ → Tr (.mk (.next I f) i) (.next J φ)
  | once {I J f φ i} : Pol.ival I = .ok J → Tr f φ → Tr (.mk (.once I f) i) (.since J .top φ)
  | eventually {I J f φ i} : Pol.ival I = .ok J → Tr f φ → Tr (.mk (.eventually I f) i) (.«until» J .top φ)
  | historically {I J f φ i} : Pol.ival I = .ok J → Tr f φ → Tr (.mk (.historically I f) i) (.neg (.since J .top (.neg φ)))
  | always {I J f φ i} : Pol.ival I = .ok J → Tr f φ → Tr (.mk (.always I f) i) (.neg (.«until» J .top (.neg φ)))
  | since {s I J f g φ ψ i} : Pol.ival I = .ok J → Tr f φ → Tr g ψ → Tr (.mk (.since s I f g) i) (.since J φ ψ)
  | «until» {s I J f g φ ψ i} : Pol.ival I = .ok J → Tr f φ → Tr g ψ → Tr (.mk (.until s I f g) i) (.«until» J φ ψ)
  | label {l f φ i} : Tr f φ → Tr (.mk (.label l f) i) φ
inductive TrL : List TF → List MFOTL → Prop
  | nil : TrL [] []
  | cons {f fs φ φs} : Tr f φ → TrL fs φs → TrL (f :: fs) (φ :: φs)
end

theorem bare_conj : ∀ ψs : List MFOTL, bare (Pol.conj ψs) = bigAnd (ψs.map bare)
  | [] => rfl
  | [_] => rfl
  | _ :: ψ :: ψs => by
    have := bare_conj (ψ :: ψs)
    simp only [Pol.conj, bare, List.map_cons, bigAnd] at this ⊢; rw [this]
theorem bare_disj : ∀ ψs : List MFOTL, bare (Pol.disj ψs) = Pol.disj (ψs.map bare)
  | [] => rfl
  | [_] => rfl
  | _ :: ψ :: ψs => by
    have := bare_disj (ψ :: ψs)
    simp only [Pol.disj, bare, Lang.Formula.or, List.map_cons] at this ⊢; rw [this]

theorem okb {α β : Type} {x : Except String α} {k : α → Except String β} {b : β} (h : (do let a ← x; k a) = .ok b) : ∃ a, x = .ok a ∧ k a = .ok b :=
  Enf.except_bind_ok h

mutual
theorem tr_of' : ∀ (f : TF), NoTy f → ∀ {ψ}, Pol.desugar (F.mapV Prod.fst f) = .ok ψ → Tr f (bare ψ)
  | .mk f i, hn, ψ, h => by rw [F.mapV, Pol.desugar] at h; exact trF_of f hn h
theorem trF_of : ∀ (f : Form TVar Unit), NoTyF f → ∀ {i ψ}, Pol.form (Form.mapV Prod.fst f) = .ok ψ → Tr (.mk f i) (bare ψ)
  | .TT, _, _, _, h => by simp only [Form.mapV, Pol.form] at h; cases h; exact .TT
  | .FF, _, _, _, h => by simp only [Form.mapV, Pol.form] at h; cases h; exact .FF
  | .eqConst t d, _, _, _, h => by
    simp only [Form.mapV, Pol.form] at h
    obtain ⟨t', h1, h⟩ := okb h; obtain ⟨c, h2, h⟩ := okb h; cases h
    exact .eqConst h1 h2
  | .pred e ts, _, _, _, h => by
    simp only [Form.mapV, Pol.form] at h
    obtain ⟨t', h1, h⟩ := okb h; cases h
    exact .pred h1
  | .pred' .., _, _, _, h | .flet' .., _, _, _, h => by simp only [Form.mapV, Pol.form] at h; cases h
  | .type .., hn, _, _, h => hn.elim
  | .flet e ty ps f g, hn, _, _, h => by
    obtain ⟨s, c⟩ := ty
    simp only [Form.mapV, Pol.form] at h
    obtain ⟨a, h1, h⟩ := okb h; obtain ⟨b, h2, h⟩ := okb h; cases h
    have := Tr.flet (e := e) (ty := (s, c)) (ps := ps) (i := ()) (tr_of' f hn.1 h1) (tr_of' g hn.2 h2)
    simpa only [bare, List.map_map, Function.comp_def] using this
  | .agg y op t gs f, hn, _, _, h => by
    simp only [Form.mapV, Pol.form] at h
    obtain ⟨a, h1, h⟩ := okb h; obtain ⟨b, h2, h⟩ := okb h; cases h
    exact .agg h1 (tr_of' f hn h2)
  | .top ys op ts gs f, hn, _, _, h => by
    simp only [Form.mapV, Pol.form] at h
    obtain ⟨a, h1, h⟩ := okb h; obtain ⟨b, h2, h⟩ := okb h; cases h
    exact .top h1 (tr_of' f hn h2)
  | .neg f, hn, _, _, h => by
    simp only [Form.mapV, Pol.form] at h; obtain ⟨a, h1, h⟩ := okb h; cases h; exact .neg (tr_of' f hn h1)
  | .exists x f, hn, _, _, h => by
    simp only [Form.mapV, Pol.form] at h; obtain ⟨a, h1, h⟩ := okb h; cases h; exact .exists (tr_of' f hn h1)
  | .forall x f, hn, _, _, h => by
    simp only [Form.mapV, Pol.form] at h; obtain ⟨a, h1, h⟩ := okb h; cases h; exact .forall (tr_of' f hn h1)
  | .label l f, hn, _, _, h => by
    simp only [Form.mapV, Pol.form] at h; obtain ⟨a, h1, h⟩ := okb h; cases h; exact (Tr.label (tr_of' f hn h1) : Tr _ (bare a))
  | .and s fs, hn, _, _, h => by
    simp only [Form.mapV, Pol.form] at h; obtain ⟨a, h1, h⟩ := okb h; cases h
    rw [bare, bare_conj]; exact .and (trL_of fs hn h1)
  | .or s fs, hn, _, _, h => by
    simp only [Form.mapV, Pol.form] at h; obtain ⟨a, h1, h⟩ := okb h; cases h
    rw [bare, bare_disj]; exact .or (trL_of fs hn h1)
  | .imp s f g, hn, _, _, h => by
    simp only [Form.mapV, Pol.form] at h; obtain ⟨a, h1, h⟩ := okb h; obtain ⟨b, h2, h⟩ := okb h; cases h
    exact .imp (tr_of' f hn.1 h1) (tr_of' g hn.2 h2)
  | .prev I f, hn, _, _, h => by
    simp only [Form.mapV, Pol.form] at h; obtain ⟨J, h0, h⟩ := okb h; obtain ⟨a, h1, h⟩ := okb h; cases h; exact .prev h0 (tr_of' f hn h1)
  | .next I f, hn, _, _, h => by
    simp only [Form.mapV, Pol.form] at h; obtain ⟨J, h0, h⟩ := okb h; obtain ⟨a, h1, h⟩ := okb h; cases h; exact .next h0 (tr_of' f hn h1)
  | .once I f, hn, _, _, h => by
    simp only [Form.mapV, Pol.form] at h; obtain ⟨J, h0, h⟩ := okb h; obtain ⟨a, h1, h⟩ := okb h; cases h; exact .once h0 (tr_of' f hn h1)
  | .eventually I f, hn, _, _, h => by
    simp only [Form.mapV, Pol.form] at h; obtain ⟨J, h0, h⟩ := okb h; obtain ⟨a, h1, h⟩ := okb h; cases h; exact .eventually h0 (tr_of' f hn h1)
  | .historically I f, hn, _, _, h => by
    simp only [Form.mapV, Pol.form] at h; obtain ⟨J, h0, h⟩ := okb h; obtain ⟨a, h1, h⟩ := okb h; cases h; exact .historically h0 (tr_of' f hn h1)
  | .always I f, hn, _, _, h => by
    simp only [Form.mapV, Pol.form] at h; obtain ⟨J, h0, h⟩ := okb h; obtain ⟨a, h1, h⟩ := okb h; cases h; exact .always h0 (tr_of' f hn h1)
  | .since s I f g, hn, _, _, h => by
    simp only [Form.mapV, Pol.form] at h; obtain ⟨J, h0, h⟩ := okb h; obtain ⟨a, h1, h⟩ := okb h; obtain ⟨b, h2, h⟩ := okb h; cases h
    exact .since h0 (tr_of' f hn.1 h1) (tr_of' g hn.2 h2)
  | .until s I f g, hn, _, _, h => by
    simp only [Form.mapV, Pol.form] at h; obtain ⟨J, h0, h⟩ := okb h; obtain ⟨a, h1, h⟩ := okb h; obtain ⟨b, h2, h⟩ := okb h; cases h
    exact .until h0 (tr_of' f hn.1 h1) (tr_of' g hn.2 h2)
theorem trL_of : ∀ (fs : List TF), NoTyL fs → ∀ {ψs}, Pol.desugars (F.mapVList Prod.fst fs) = .ok ψs → TrL fs (ψs.map bare)
  | [], _, _, h => by simp only [F.mapVList, Pol.desugars] at h; cases h; exact .nil
  | f :: fs, hn, _, h => by
    simp only [F.mapVList, Pol.desugars] at h; obtain ⟨a, h1, h⟩ := okb h; obtain ⟨b, h2, h⟩ := okb h; cases h
    exact .cons (tr_of' f hn.1 h1) (trL_of fs hn.2 h2)
end

/-- **`IsFormula` gives `Tr`**, for a formula without type annotations. -/
theorem tr_of {f : TF} {φ : MFOTL} (hn : NoTy f) (h : IsFormula f φ) : Tr f φ := by obtain ⟨ψ, h, rfl⟩ := h; exact tr_of' f hn h

/-! ## Guards -/

theorem grd_bigAnd {m x} : ∀ {φs : List MFOTL}, Grd m x .pos (bigAnd φs) → ∃ φ ∈ φs, Grd m x .pos φ
  | [], h => by cases h
  | [φ], h => ⟨φ, by simp, h⟩
  | φ :: ψ :: φs, h => by
    cases h with
    | And_pos_L h => exact ⟨φ, by simp, h⟩
    | And_pos_R h => obtain ⟨χ, hm, h⟩ := grd_bigAnd h; exact ⟨χ, List.mem_cons_of_mem _ hm, h⟩
theorem grd_bigAnd_neg {m x} : ∀ {φs : List MFOTL}, Grd m x .neg (bigAnd φs) → ∀ φ ∈ φs, Grd m x .neg φ
  | [], _ => by simp
  | [φ], h => fun χ hm => by rw [List.mem_singleton.1 hm]; exact h
  | φ :: ψ :: φs, h => by
    cases h with
    | And_neg h1 h2 =>
      intro χ hm
      rcases List.mem_cons.1 hm with rfl | hm
      · exact h1
      · exact grd_bigAnd_neg h2 χ hm
theorem grd_disj {m x} : ∀ {φs : List MFOTL}, Grd m x .pos (Pol.disj φs) → ∀ φ ∈ φs, Grd m x .pos φ
  | [], _ => by simp
  | [φ], h => by simpa [Pol.disj] using h
  | φ :: ψ :: φs, h => by
    simp only [Pol.disj, Lang.Formula.or] at h
    cases h with
    | Neg h =>
      cases h with
      | And_neg h1 h2 =>
        cases h1 with
        | Neg h1 =>
          cases h2 with
          | Neg h2 =>
            intro χ hm
            rcases List.mem_cons.1 hm with rfl | hm
            · exact h1
            · exact grd_disj h2 χ hm
theorem grd_disj_neg {m x} : ∀ {φs : List MFOTL}, Grd m x .neg (Pol.disj φs) → ∃ φ ∈ φs, Grd m x .neg φ
  | [], h => by
    simp only [Pol.disj, Lang.Formula.bot] at h
    cases h with | Neg h => cases h
  | [φ], h => ⟨φ, by simp, by simpa [Pol.disj] using h⟩
  | φ :: ψ :: φs, h => by
    simp only [Pol.disj, Lang.Formula.or] at h
    cases h with
    | Neg h =>
      cases h with
      | And_pos_L h => cases h with | Neg h => exact ⟨φ, by simp, h⟩
      | And_pos_R h => cases h with | Neg h => obtain ⟨χ, hm, h⟩ := grd_disj_neg h; exact ⟨χ, List.mem_cons_of_mem _ hm, h⟩

/-- The polarity as the compiler writes it. -/
def pol : Bool → Polarity
  | true => .pos
  | false => .neg
theorem grd_neg {m x q} {φ : MFOTL} (h : Grd m x q (.neg φ)) : Grd m x q.flip φ := by cases h with | Neg h => exact h
theorem pol_flip (p : Bool) : (pol p).flip = pol (!p) := by cases p <;> rfl

theorem tm_var {x : TVar} {t : TT} {t'} (h : TmTr t t') (e : t' = .var x.1) (ho : ∀ y ∈ Term.allVars t, y.1 = x.1 → y = x) : (t == dummyVar x) = true := by
  cases t with
  | var y =>
    rw [TmTr, Efc.Term.mapV, Pol.term] at h
    cases h
    have : y = x := ho y (by simp [Term.allVars]) (by injection e)
    subst this
    show Efc.Term.beq _ _ = true
    simp [dummyVar, Efc.Term.beq]
  | const d =>
    rw [TmTr, Efc.Term.mapV, Pol.term] at h
    obtain ⟨c, -, h⟩ := okb h
    cases h; cases e
  | app f ts =>
    rw [TmTr, Efc.Term.mapV, Pol.term] at h
    obtain ⟨c, -, h⟩ := okb h
    cases h; cases e
theorem tms_var {x : TVar} : ∀ {ts : List TT} {ts'}, TmsTr ts ts' → .var x.1 ∈ ts' → (∀ y ∈ Term.allVarsL ts, y.1 = x.1 → y = x) →
    (ts.any (· == dummyVar x)) = true
  | [], _, h, hm, _ => by
    rw [TmsTr, Efc.Term.mapVList, Pol.terms] at h; cases h; cases hm
  | t :: ts, _, h, hm, ho => by
    rw [TmsTr, Efc.Term.mapVList, Pol.terms] at h
    obtain ⟨a, h1, h⟩ := okb h; obtain ⟨b, h2, h⟩ := okb h; cases h
    rw [List.any_cons, Bool.or_eq_true]
    rw [Term.allVarsL] at ho
    rcases List.mem_cons.1 hm with e | hm
    · exact .inl (tm_var h1 e.symm fun y hy => ho y (List.mem_append_left _ hy))
    · exact .inr (tms_var h2 hm fun y hy => ho y (List.mem_append_right _ hy))

mutual
/-- **What Figure 6 guards, the compiler guards.** `ho`: the name of `x` has one type in `f`. -/
theorem v_of_grd {G : String → Prop} {x : TVar} : ∀ {f : TF} {φ : MFOTL} (p : Bool), Tr f φ → (∀ y ∈ F.allVars f, y.1 = x.1 → y = x) →
    Grd {e | G e} x.1 (pol p) φ → V G x p f
  | .mk f i, φ, p, h, ho, hg => by rw [v_mk]; exact vF_of_grd p h (by simpa only [F.allVars] using ho) hg
theorem vF_of_grd {G : String → Prop} {x : TVar} : ∀ {f : Form TVar Unit} {i} {φ : MFOTL} (p : Bool), Tr (.mk f i) φ →
    (∀ y ∈ Form.allVars f, y.1 = x.1 → y = x) → Grd {e | G e} x.1 (pol p) φ → VF G x p f
  | .TT, _, _, p, .TT, ho, hg => by cases p with
    | true => cases hg
    | false => exact rfl
  | .FF, _, _, p, .FF, ho, hg => by cases p with
    | true => exact rfl
    | false => cases hg with | Neg h => cases h
  | .eqConst t d, _, _, p, .eqConst h1 h2, ho, hg => by
    cases p with
    | false => cases hg
    | true =>
      simp only [pol] at hg
      generalize e : (x.1 : String) = n at hg
      cases hg
      exact ⟨rfl, tm_var h1 (by rw [e]) (by simpa only [Form.allVars] using ho)⟩
  | .pred e ts, _, _, p, .pred h1, ho, hg => by
    cases p with
    | false => cases hg
    | true => cases hg with | Pred h2 h3 => exact ⟨rfl, h2, tms_var h1 h3 (by simpa only [Form.allVars] using ho)⟩
  | .pred' .., _, _, _, h, _, _ | .flet' .., _, _, _, h, _, _ | .type .., _, _, _, h, _, _ => by cases h
  | .flet .., _, _, p, .flet _ _, _, hg => by cases p <;> cases hg
  | .agg .., _, _, p, .agg _ _, _, hg => by cases p <;> cases hg
  | .top .., _, _, p, .top _ _, _, hg => by cases p <;> cases hg
  | .neg f, _, _, p, .neg h, ho, hg => by
    have hg := grd_neg hg
    rw [pol_flip] at hg
    exact v_of_grd _ h (by simpa only [Form.allVars] using ho) hg
  | .and s fs, _, _, p, .and h, ho, hg => by
    have ho : ∀ y ∈ F.allVarsL fs, y.1 = x.1 → y = x := by simpa only [Form.allVars] using ho
    simp only [VF]
    cases p with
    | true => rw [if_pos rfl]; exact vEx_of_grd true h ho (grd_bigAnd hg)
    | false => rw [if_neg (by simp)]; exact vAll_of_grd false h ho (grd_bigAnd_neg hg)
  | .or s fs, _, _, p, .or h, ho, hg => by
    have ho : ∀ y ∈ F.allVarsL fs, y.1 = x.1 → y = x := by simpa only [Form.allVars] using ho
    simp only [VF]
    cases p with
    | true => rw [if_pos rfl]; exact vAll_of_grd true h ho (grd_disj hg)
    | false => rw [if_neg (by simp)]; exact vEx_of_grd false h ho (grd_disj_neg hg)
  | .imp s f g, _, _, p, .imp h1 h2, ho, hg => by
    simp only [Form.allVars, List.mem_append] at ho
    have o1 := fun y hy => ho y (.inl hy); have o2 := fun y hy => ho y (.inr hy)
    simp only [VF]
    cases p with
    | true =>
      rw [if_pos rfl]
      cases hg with | Neg hg => cases hg with | And_neg a b => cases b with | Neg b => exact ⟨v_of_grd false h1 o1 a, v_of_grd true h2 o2 b⟩
    | false =>
      rw [if_neg (by simp)]
      cases hg with
      | Neg hg => cases hg with
        | And_pos_L a => exact .inl (v_of_grd true h1 o1 a)
        | And_pos_R b => cases b with | Neg b => exact .inr (v_of_grd false h2 o2 b)
  | .exists .., _, _, p, .exists _, _, hg => by cases p <;> cases hg
  | .forall .., _, _, p, .forall _, _, hg => by cases p <;> cases hg with | Neg h => cases h
  | .prev .., _, _, p, .prev _ _, _, hg => by cases p <;> cases hg
  | .next .., _, _, p, .next _ _, _, hg => by cases p <;> cases hg
  | .once .., _, _, p, .once _ _, _, hg => by cases p <;> cases hg
  | .eventually .., _, _, p, .eventually _ _, _, hg => by cases p <;> cases hg
  | .historically .., _, _, p, .historically _ _, _, hg => by cases p <;> cases hg with | Neg h => cases h
  | .always .., _, _, p, .always _ _, _, hg => by cases p <;> cases hg with | Neg h => cases h
  | .since .., _, _, p, .since _ _ _, _, hg => by cases p <;> cases hg
  | .until .., _, _, p, .until _ _ _, _, hg => by cases p <;> cases hg
  | .label l f, _, _, p, .label h, ho, hg => by simp only [VF]; exact v_of_grd p h (by simpa only [Form.allVars] using ho) hg
theorem vAll_of_grd {G : String → Prop} {x : TVar} : ∀ {fs : List TF} {φs : List MFOTL} (p : Bool), TrL fs φs → (∀ y ∈ F.allVarsL fs, y.1 = x.1 → y = x) →
    (∀ φ ∈ φs, Grd {e | G e} x.1 (pol p) φ) → VAll G x p fs
  | [], _, _, .nil, _, _ => trivial
  | f :: fs, _, p, .cons h1 h2, ho, hg => by
    simp only [F.allVarsL, List.mem_append] at ho
    exact ⟨v_of_grd p h1 (fun y hy => ho y (.inl hy)) (hg _ (by simp)), vAll_of_grd p h2 (fun y hy => ho y (.inr hy)) fun φ hφ => hg φ (List.mem_cons_of_mem _ hφ)⟩
theorem vEx_of_grd {G : String → Prop} {x : TVar} : ∀ {fs : List TF} {φs : List MFOTL} (p : Bool), TrL fs φs → (∀ y ∈ F.allVarsL fs, y.1 = x.1 → y = x) →
    (∃ φ ∈ φs, Grd {e | G e} x.1 (pol p) φ) → VEx G x p fs
  | [], _, _, .nil, _, h => by obtain ⟨_, h, -⟩ := h; cases h
  | f :: fs, _, p, .cons h1 h2, ho, h => by
    simp only [F.allVarsL, List.mem_append] at ho
    obtain ⟨φ, hm, h⟩ := h
    rcases List.mem_cons.1 hm with rfl | hm
    · exact .inl (v_of_grd p h1 (fun y hy => ho y (.inl hy)) h)
    · exact .inr (vEx_of_grd p h2 (fun y hy => ho y (.inr hy)) ⟨φ, hm, h⟩)
end
end GuardKeep
