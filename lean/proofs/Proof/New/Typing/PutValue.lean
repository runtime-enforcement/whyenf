/-
  **A value put for a variable** (rule Ex_C): the compiler's `subst` and the spec's agree (`tr_subst`).
-/
import Proof.New.Typing.Translate
import Proof.New.Typing.Shape
set_option linter.unusedVariables false
set_option autoImplicit false
open Efc Efc.Enf
open EnfflashVerified (MFOTL)
open EnfflashVerified.Accept
namespace GuardKeep

/-- `[(x, t)]`, or nothing once `x` is bound again. -/
def envOf (x : TVar) (t : TT) (b : Bool) : VMap TVar TT := if b then [(x, t)] else []
def putIf (c : EnfflashVerified.Const) (x : String) (b : Bool) (φ : MFOTL) : Option MFOTL := if b then EnfflashVerified.Accept.subst c x φ else some φ
def putT (c : EnfflashVerified.Const) (x : String) (b : Bool) (t : EnfflashVerified.Term) : EnfflashVerified.Term := if b then substT c x t else t
def putTs (c : EnfflashVerified.Const) (x : String) (b : Bool) (t : List EnfflashVerified.Term) : List EnfflashVerified.Term := if b then substTs c x t else t

variable {x : TVar} {d : TT} {c : EnfflashVerified.Const}

mutual
theorem tm_subst (hd : TmTr d (.const c)) (b : Bool) : ∀ (t : TT) {t'}, TmTr t t' → (∀ y ∈ Term.allVars t, y.1 = x.1 → y = x) →
    TmTr (t.subst (envOf x d b)) (putT c x.1 b t')
  | .var y, t', h, ho => by
    rw [TmTr, Efc.Term.mapV, Pol.term] at h
    cases h
    cases b with
    | false => rw [Efc.Term.subst]; simp [envOf, VMap.find, putT, TmTr, Efc.Term.mapV, Pol.term]
    | true =>
      rw [Efc.Term.subst]
      by_cases e : y.1 = x.1
      · have : y = x := ho y (by simp [Term.allVars]) e
        subst this
        simp only [envOf, if_true, VMap.find, List.find?, beq_self_eq_true, Option.map_some, putT, substT]
        exact hd
      · have hne : (x == y) = false := by rw [beq_eq_false_iff_ne]; exact fun h => e (by rw [h])
        simp only [envOf, if_true, VMap.find, List.find?, hne, Option.map_none, putT, substT, if_neg e]
        show Pol.term (Efc.Term.mapV Prod.fst (.var y)) = _
        rw [Efc.Term.mapV, Pol.term]
  | .const k, t', h, ho => by
    have h0 := h
    rw [TmTr, Efc.Term.mapV, Pol.term] at h
    obtain ⟨a, -, h⟩ := okb h
    cases h
    rw [Efc.Term.subst]
    cases b <;> exact h0
  | .app f ts, t', h, ho => by
    rw [TmTr, Efc.Term.mapV, Pol.term] at h
    obtain ⟨a, h1, h⟩ := okb h
    cases h
    have := tms_subst hd b ts h1 (by simpa only [Term.allVars] using ho)
    rw [Efc.Term.subst, TmTr, Efc.Term.mapV, Pol.term]
    rw [TmsTr] at this
    rw [this]
    cases b <;> rfl
theorem tms_subst (hd : TmTr d (.const c)) (b : Bool) : ∀ (ts : List TT) {ts'}, TmsTr ts ts' → (∀ y ∈ Term.allVarsL ts, y.1 = x.1 → y = x) →
    TmsTr (ts.map (·.subst (envOf x d b))) (putTs c x.1 b ts')
  | [], ts', h, ho => by
    rw [TmsTr, Efc.Term.mapVList, Pol.terms] at h; cases h
    cases b <;> rfl
  | t :: ts, ts', h, ho => by
    rw [TmsTr, Efc.Term.mapVList, Pol.terms] at h
    obtain ⟨a, h1, h⟩ := okb h; obtain ⟨a', h2, h⟩ := okb h; cases h
    rw [Term.allVarsL] at ho
    have i1 := tm_subst hd b t h1 fun y hy => ho y (List.mem_append_left _ hy)
    have i2 := tms_subst hd b ts h2 fun y hy => ho y (List.mem_append_right _ hy)
    rw [TmTr] at i1; rw [TmsTr] at i2
    rw [List.map_cons, TmsTr, Efc.Term.mapVList, Pol.terms, i1, i2]
    cases b <;> rfl
end

theorem putIf_bigAnd {x : String} {b} : ∀ {φs ψs : List MFOTL}, List.Forall₂ (fun φ ψ => putIf c x b φ = some ψ) φs ψs → putIf c x b (bigAnd φs) = some (bigAnd ψs)
  | [], [], _ => by cases b <;> rfl
  | [φ], [ψ], .cons h .nil => h
  | φ :: φ' :: φs, ψ :: ψ' :: ψs, .cons h hs => by
    have := putIf_bigAnd hs
    cases b with
    | false => simp only [putIf, Bool.false_eq_true, if_false, Option.some.injEq] at h this ⊢; simp only [bigAnd, h, this]
    | true =>
      simp only [putIf, if_true, bigAnd] at h this ⊢
      rw [EnfflashVerified.Accept.subst, h, this]; rfl
theorem putIf_disj {x : String} {b} : ∀ {φs ψs : List MFOTL}, List.Forall₂ (fun φ ψ => putIf c x b φ = some ψ) φs ψs → putIf c x b (Pol.disj φs) = some (Pol.disj ψs)
  | [], [], _ => by cases b <;> rfl
  | [φ], [ψ], .cons h .nil => h
  | φ :: φ' :: φs, ψ :: ψ' :: ψs, .cons h hs => by
    have := putIf_disj hs
    cases b with
    | false => cases h; simp only [putIf, Bool.false_eq_true, if_false, Option.some.injEq] at this ⊢; simp only [Pol.disj, this]
    | true =>
      simp only [putIf, if_true, Pol.disj, Lang.Formula.or] at h this ⊢
      simp only [EnfflashVerified.Accept.subst, h, this, Option.map_some, Option.bind_eq_bind, Option.bind_some]

theorem remove_env {y : TVar} {b} (ho : y.1 = x.1 → y = x) : VMap.remove (envOf x d b) y = envOf x d (b && !(y.1 == x.1)) := by
  cases b with
  | false => rfl
  | true =>
    by_cases e : y.1 = x.1
    · have := ho e
      subst this
      simp [envOf, VMap.remove]
    · have hne : (x != y) = true := by rw [bne_iff_ne]; exact fun h => e (by rw [h])
      simp [envOf, VMap.remove, hne, e]

mutual
/-- **The two substitutions agree.** -/
theorem tr_subst {A : String → Prop} (hd : TmTr d (.const c)) : ∀ (f : TF) (b : Bool) {φ g}, Shape.Sh A f → Tr f φ → (∀ y ∈ F.allVars f, y.1 = x.1 → y = x) →
    Efc.subst (envOf x d b) f = .ok g → ∃ ψ, putIf c x.1 b φ = some ψ ∧ Tr g ψ
  | .mk f u, b, φ, g, sh, h, ho, hs => by
    rw [Shape.sh_mk] at sh
    rw [F.allVars] at ho
    unfold Efc.subst at hs
    cases f with
    | TT => cases h; cases hs; exact ⟨_, by cases b <;> rfl, .TT⟩
    | FF => cases h; cases hs; exact ⟨_, by cases b <;> rfl, .FF⟩
    | eqConst t k =>
      cases h with
      | eqConst h1 h2 =>
        cases hs
        refine ⟨_, ?_, .eqConst (tm_subst (x := x) hd b t h1 (by simpa only [Form.allVars] using ho)) h2⟩
        cases b <;> rfl
    | pred e ts =>
      cases h with
      | pred h1 =>
        cases hs
        refine ⟨_, ?_, .pred (tms_subst (x := x) hd b ts h1 (by simpa only [Form.allVars] using ho))⟩
        cases b <;> rfl
    | «exists» y f =>
      cases h with
      | «exists» h =>
        obtain ⟨g', e', hs⟩ := except_bind_ok hs
        obtain ⟨_, e, hs⟩ := except_bind_ok hs
        cases e; cases hs
        simp only [Form.allVars, List.mem_cons] at ho
        rw [remove_env (ho y (.inl rfl))] at e'
        obtain ⟨ψ, h1, h2⟩ := tr_subst hd f _ sh.2 h (fun z hz => ho z (.inr hz)) e'
        refine ⟨_, ?_, .exists h2⟩
        cases b with
        | false => simp only [Bool.false_and, putIf, Bool.false_eq_true, if_false, Option.some.injEq] at h1 ⊢; rw [h1]
        | true =>
          by_cases e : y.1 = x.1
          · simp only [e, beq_self_eq_true, Bool.not_true, Bool.and_false, putIf, Bool.false_eq_true, if_false, if_true, Option.some.injEq] at h1 ⊢
            rw [EnfflashVerified.Accept.subst, if_pos rfl, h1]
          · have : (y.1 == x.1) = false := by simpa using e
            simp only [this, Bool.not_false, Bool.and_true, putIf, if_true] at h1 ⊢
            rw [EnfflashVerified.Accept.subst, if_neg e, h1]; rfl
    | neg f =>
      cases h with
      | neg h =>
        obtain ⟨_, e, hs⟩ := except_bind_ok hs
        obtain ⟨g', e', rfl⟩ := except_map_ok e
        cases hs
        obtain ⟨ψ, h1, h2⟩ := tr_subst hd f b sh h (by simpa only [Form.allVars] using ho) e'
        refine ⟨_, ?_, .neg h2⟩
        cases b with
        | false => cases h1; rfl
        | true => simp only [putIf, if_true] at h1 ⊢; rw [EnfflashVerified.Accept.subst, h1]; rfl
    | label l f =>
      cases h with
      | label h =>
        obtain ⟨_, e, hs⟩ := except_bind_ok hs
        obtain ⟨g', e', rfl⟩ := except_map_ok e
        cases hs
        obtain ⟨ψ, h1, h2⟩ := tr_subst hd f b sh h (by simpa only [Form.allVars] using ho) e'
        exact ⟨ψ, h1, .label h2⟩
    | prev I f =>
      cases h with
      | prev hi h =>
        obtain ⟨_, e, hs⟩ := except_bind_ok hs
        obtain ⟨g', e', rfl⟩ := except_map_ok e
        cases hs
        obtain ⟨ψ, h1, h2⟩ := tr_subst hd f b sh h (by simpa only [Form.allVars] using ho) e'
        refine ⟨_, ?_, .prev hi h2⟩
        cases b with
        | false => cases h1; rfl
        | true => simp only [putIf, if_true] at h1 ⊢; rw [EnfflashVerified.Accept.subst, h1]; rfl
    | next I f =>
      cases h with
      | next hi h =>
        obtain ⟨_, e, hs⟩ := except_bind_ok hs
        obtain ⟨g', e', rfl⟩ := except_map_ok e
        cases hs
        obtain ⟨ψ, h1, h2⟩ := tr_subst hd f b sh h (by simpa only [Form.allVars] using ho) e'
        refine ⟨_, ?_, .next hi h2⟩
        cases b with
        | false => cases h1; rfl
        | true => simp only [putIf, if_true] at h1 ⊢; rw [EnfflashVerified.Accept.subst, h1]; rfl
    | once I f =>
      cases h with
      | once hi h =>
        obtain ⟨_, e, hs⟩ := except_bind_ok hs
        obtain ⟨g', e', rfl⟩ := except_map_ok e
        cases hs
        obtain ⟨ψ, h1, h2⟩ := tr_subst hd f b sh h (by simpa only [Form.allVars] using ho) e'
        refine ⟨_, ?_, .once hi h2⟩
        cases b with
        | false => cases h1; rfl
        | true => simp only [putIf, if_true] at h1 ⊢; simp only [EnfflashVerified.Accept.subst, h1]; rfl
    | eventually I f =>
      cases h with
      | eventually hi h =>
        obtain ⟨_, e, hs⟩ := except_bind_ok hs
        obtain ⟨g', e', rfl⟩ := except_map_ok e
        cases hs
        obtain ⟨ψ, h1, h2⟩ := tr_subst hd f b sh h (by simpa only [Form.allVars] using ho) e'
        refine ⟨_, ?_, .eventually hi h2⟩
        cases b with
        | false => cases h1; rfl
        | true => simp only [putIf, if_true] at h1 ⊢; simp only [EnfflashVerified.Accept.subst, h1]; rfl
    | historically I f =>
      cases h with
      | historically hi h =>
        obtain ⟨_, e, hs⟩ := except_bind_ok hs
        obtain ⟨g', e', rfl⟩ := except_map_ok e
        cases hs
        obtain ⟨ψ, h1, h2⟩ := tr_subst hd f b sh h (by simpa only [Form.allVars] using ho) e'
        refine ⟨_, ?_, .historically hi h2⟩
        cases b with
        | false => cases h1; rfl
        | true => simp only [putIf, if_true] at h1 ⊢; simp only [EnfflashVerified.Accept.subst, h1, Option.map_some]; rfl
    | and s fs =>
      cases h with
      | and h =>
        obtain ⟨_, e, hs⟩ := except_bind_ok hs
        obtain ⟨g', e', rfl⟩ := except_map_ok e
        cases hs
        obtain ⟨ψs, h1, h2⟩ := trL_subst hd fs b sh.2 h (by simpa only [Form.allVars] using ho) e'
        exact ⟨_, putIf_bigAnd h1, .and h2⟩
    | or s fs =>
      cases h with
      | or h =>
        obtain ⟨_, e, hs⟩ := except_bind_ok hs
        obtain ⟨g', e', rfl⟩ := except_map_ok e
        cases hs
        obtain ⟨ψs, h1, h2⟩ := trL_subst hd fs b sh.2 h (by simpa only [Form.allVars] using ho) e'
        exact ⟨_, putIf_disj h1, .or h2⟩
    | imp s f g =>
      cases h with
      | imp h k =>
        obtain ⟨g1, e1, hs⟩ := except_bind_ok hs
        obtain ⟨g2, e2, hs⟩ := except_bind_ok hs
        obtain ⟨_, e, hs⟩ := except_bind_ok hs
        cases e; cases hs
        simp only [Form.allVars, List.mem_append] at ho
        obtain ⟨ψ, h1, h2⟩ := tr_subst hd f b sh.2.1 h (fun y hy => ho y (.inl hy)) e1
        obtain ⟨χ, k1, k2⟩ := tr_subst hd g b sh.2.2 k (fun y hy => ho y (.inr hy)) e2
        refine ⟨_, ?_, .imp h2 k2⟩
        cases b with
        | false => cases h1; cases k1; rfl
        | true => simp only [putIf, if_true] at h1 k1 ⊢; simp only [EnfflashVerified.Accept.subst, h1, k1, Option.map_some]; rfl
    | since s I f g =>
      cases h with
      | since hi h k =>
        obtain ⟨g1, e1, hs⟩ := except_bind_ok hs
        obtain ⟨g2, e2, hs⟩ := except_bind_ok hs
        obtain ⟨_, e, hs⟩ := except_bind_ok hs
        cases e; cases hs
        simp only [Form.allVars, List.mem_append] at ho
        obtain ⟨ψ, h1, h2⟩ := tr_subst hd f b sh.1 h (fun y hy => ho y (.inl hy)) e1
        obtain ⟨χ, k1, k2⟩ := tr_subst hd g b sh.2 k (fun y hy => ho y (.inr hy)) e2
        refine ⟨_, ?_, .since hi h2 k2⟩
        cases b with
        | false => cases h1; cases k1; rfl
        | true => simp only [putIf, if_true] at h1 k1 ⊢; simp only [EnfflashVerified.Accept.subst, h1, k1]; rfl
    | always I f =>
      cases h with
      | always hi h =>
        obtain ⟨_, e, hs⟩ := except_bind_ok hs
        obtain ⟨g', e', rfl⟩ := except_map_ok e
        cases hs
        obtain ⟨ψ, h1, h2⟩ := tr_subst hd f b sh h (by simpa only [Form.allVars] using ho) e'
        refine ⟨_, ?_, .always hi h2⟩
        cases b with
        | false => cases h1; rfl
        | true => simp only [putIf, if_true] at h1 ⊢; simp only [EnfflashVerified.Accept.subst, h1, Option.map_some]; rfl
    | «until» s I f g =>
      cases h with
      | «until» hi h k =>
        obtain ⟨g1, e1, hs⟩ := except_bind_ok hs
        obtain ⟨g2, e2, hs⟩ := except_bind_ok hs
        obtain ⟨_, e, hs⟩ := except_bind_ok hs
        cases e; cases hs
        simp only [Form.allVars, List.mem_append] at ho
        obtain ⟨ψ, h1, h2⟩ := tr_subst hd f b sh.2.1 h (fun y hy => ho y (.inl hy)) e1
        obtain ⟨χ, k1, k2⟩ := tr_subst hd g b sh.2.2 k (fun y hy => ho y (.inr hy)) e2
        refine ⟨_, ?_, .until hi h2 k2⟩
        cases b with
        | false => cases h1; cases k1; rfl
        | true => simp only [putIf, if_true] at h1 k1 ⊢; simp only [EnfflashVerified.Accept.subst, h1, k1]; rfl
    | _ => exact sh.elim
theorem trL_subst {A : String → Prop} (hd : TmTr d (.const c)) : ∀ (fs : List TF) (b : Bool) {φs gs}, Shape.ShL A fs → TrL fs φs →
    (∀ y ∈ F.allVarsL fs, y.1 = x.1 → y = x) → Efc.substList (envOf x d b) fs = .ok gs →
    ∃ ψs, List.Forall₂ (fun φ ψ => putIf c x.1 b φ = some ψ) φs ψs ∧ TrL gs ψs
  | [], b, _, _, _, .nil, _, hs => by rw [substList] at hs; cases hs; exact ⟨_, .nil, .nil⟩
  | f :: fs, b, _, _, sh, .cons h hr, ho, hs => by
    rw [substList] at hs
    obtain ⟨g, e, hs⟩ := except_bind_ok hs
    obtain ⟨gs, e', hs⟩ := except_bind_ok hs
    cases hs
    simp only [F.allVarsL, List.mem_append] at ho
    obtain ⟨ψ, h1, h2⟩ := tr_subst hd f b sh.1 h (fun y hy => ho y (.inl hy)) e
    obtain ⟨ψs, h3, h4⟩ := trL_subst hd fs b sh.2 hr (fun y hy => ho y (.inr hy)) e'
    exact ⟨_, .cons h1 h3, .cons h2 h4⟩
end
end GuardKeep
