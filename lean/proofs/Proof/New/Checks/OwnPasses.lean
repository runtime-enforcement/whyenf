import Proof.New.Checks.OwnVars
import Proof.New.LetOrder
import Proof.Front.PushQuants
import Proof.Front.Checked
import Proof.Front.Chain

/-! **The front end's passes give no variable a name of the compiler** (`lformula_own`): if no variable of `f` has one, then none in
the formula, the lets' bodies and the lets' parameters of `lformulaChecked`'s result. -/

namespace EnfflashVerified.OwnVars
open Efc Front EnfflashVerified.LetOrder
open Efc.Enf (except_bind_ok except_map_ok)

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

section
variable {ν ι : Type} [VarLike ν]

def TV (t : Efc.Term ν) : Prop := ∀ x ∈ Term.allVars t, G x
def TsV (ts : List (Efc.Term ν)) : Prop := ∀ x ∈ Term.allVarsL ts, G x
def LV (xs : List ν) : Prop := ∀ x ∈ xs, G x
def HV (f : F ν ι) : Prop := ∀ x ∈ F.allVars f, G x
def FV (f : Form ν ι) : Prop := ∀ x ∈ Form.allVars f, G x
def AV (fs : List (F ν ι)) : Prop := ∀ f ∈ fs, HV f

/-- What `HV` says of the parts, by the kind of the formula. -/
def PV : Form ν ι → Prop
  | .TT | .FF => True
  | .eqConst t _ => TV t
  | .pred _ ts => TsV ts
  | .pred' _ ts f => TsV ts ∧ HV f
  | .flet _ _ ps f g | .flet' _ _ ps f g => LV (ps.map (·.1)) ∧ HV f ∧ HV g
  | .agg s _ t ys f => (G s ∧ TV t ∧ LV ys) ∧ HV f
  | .top ss _ ts ys f => (LV ss ∧ TsV ts ∧ LV ys) ∧ HV f
  | .exists x f | .forall x f => G x ∧ HV f
  | .neg f | .prev _ f | .next _ f | .once _ f | .eventually _ f | .historically _ f | .always _ f | .type f _ | .label _ f => HV f
  | .and _ fs | .or _ fs => AV fs
  | .imp _ f g | .since _ _ f g | .until _ _ f g => HV f ∧ HV g

theorem hv_mk {f : Form ν ι} {i : ι} : HV (.mk f i) ↔ FV f := by simp only [HV, FV, F.allVars]
theorem hv_form {f : F ν ι} : FV f.form ↔ HV f := by cases f; exact hv_mk.symm
theorem av_nil : AV ([] : List (F ν ι)) := fun _ h => nomatch h
theorem av_cons {f : F ν ι} {fs : List (F ν ι)} : AV (f :: fs) ↔ HV f ∧ AV fs := by simp [AV]
theorem av_append {fs gs : List (F ν ι)} : AV (fs ++ gs) ↔ AV fs ∧ AV gs := by
  simp only [AV, List.mem_append, or_imp, forall_and]
theorem AV.sub {fs gs : List (F ν ι)} (h : AV fs) (hs : ∀ g ∈ gs, g ∈ fs) : AV gs := fun g hg => h g (hs g hg)
theorem av_iff : ∀ {fs : List (F ν ι)}, AV fs ↔ ∀ x ∈ F.allVarsL fs, G x
  | [] => by simp [AV, F.allVarsL]
  | f :: fs => by rw [av_cons, av_iff]; simp only [HV, F.allVarsL, List.mem_append, or_imp, forall_and]

theorem pv {f : Form ν ι} : FV f ↔ PV f := by
  cases f <;> simp only [FV, Form.allVars, PV, av_iff, HV, TV, TsV, LV, List.mem_cons, List.mem_append, List.not_mem_nil, or_imp,
    forall_and, forall_eq, false_implies, implies_true, and_true] <;> tauto

theorem mk' {f : Form ν ι} {u : ι} (h : PV f) : HV (F.mk f u) := hv_mk.2 (pv.2 h)
theorem un {f : Form ν ι} {u : ι} (h : HV (F.mk f u)) : PV f := pv.1 (hv_mk.1 h)
theorem ofForm {f : F ν ι} (h : HV f) : PV f.form := pv.1 (hv_form.2 h)

theorem tsv_cons {t : Efc.Term ν} {ts : List (Efc.Term ν)} : TsV (t :: ts) ↔ TV t ∧ TsV ts := by
  simp only [TsV, TV, Term.allVarsL, List.mem_append, or_imp, forall_and]
theorem tsv_iff : ∀ {ts : List (Efc.Term ν)}, TsV ts ↔ ∀ t ∈ ts, TV t
  | [] => by simp [TsV, Term.allVarsL]
  | t :: ts => by rw [tsv_cons, tsv_iff]; simp
theorem tv_app {f : String} {ts : List (Efc.Term ν)} : TV (.app f ts) ↔ TsV ts := by simp only [TV, TsV, Term.allVars]
theorem tv_var {x : ν} : TV (.var x) ↔ G x := by simp [TV, Term.allVars]
theorem tsv_vars {xs : List ν} (h : LV xs) : TsV (xs.map Efc.Term.var) := tsv_iff.2 fun t ht => by
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ht; exact tv_var.2 (h x hx)

theorem mem_keep {α : Type} : ∀ (k : List Bool) (xs : List α), ∀ x ∈ keepOnly k xs, x ∈ xs
  | [], xs, x, h => by simp [keepOnly] at h
  | _ :: _, [], x, h => by simp [keepOnly] at h
  | b :: k, y :: xs, x, h => by
    simp only [keepOnly] at h
    split at h
    · exact (List.mem_cons.1 h).elim (fun h => by simp [h]) fun h => .tail _ (mem_keep k xs x h)
    · exact .tail _ (mem_keep k xs x h)
end

/-! ### `acSimplify` -/

section
variable {ν ι : Type} [VarLike ν] [BEq ι]

theorem unpr {f : F ν ι} (h : HV f) : FV (unpr' f) := by
  unfold unpr'
  split
  · rename_i e ts g hg
    have := hv_form.2 h; rw [hg, pv] at this; exact hv_form.2 this.2
  · exact hv_form.2 h

theorem dedup {fs : List (F ν ι)} (h : AV fs) : AV (stableDedup fs) := by
  unfold stableDedup
  have : ∀ (fs acc : List (F ν ι)), AV fs → AV acc → AV (fs.foldl (fun acc f => if acc.contains f then acc else f :: acc) acc) := by
    intro fs
    induction fs with
    | nil => intro _ _ h; exact h
    | cons f fs ih =>
      intro acc h ha
      rw [av_cons] at h
      rw [List.foldl_cons]
      refine ih _ h.2 ?_
      split
      · exact ha
      · exact av_cons.2 ⟨h.1, ha⟩
  exact (this fs [] h av_nil).sub fun g hg => List.mem_reverse.1 hg

theorem subsumed {p : F ν ι → List (F ν ι)} {fs : List (F ν ι)} (h : AV fs) : AV (removeSubsumed p fs) := by
  intro g hg
  simp only [removeSubsumed, List.mem_filterMap] at hg
  obtain ⟨⟨f, i⟩, hf, he⟩ := hg
  split at he
  · cases he
  · cases he; exact h _ (List.fst_mem_of_mem_zipIdx hf)

theorem and_step {s : Side} {fs : List (F ν ι)} {f : F ν ι} (h : AV fs) (hf : HV f) : AV (andStep s fs f) := by
  have hu := unpr hf
  have h1 : AV (fs ++ [f]) := av_append.2 ⟨h, av_cons.2 ⟨hf, av_nil⟩⟩
  unfold andStep
  split
  · rename_i e; rw [e, pv] at hu
    split
    · exact av_append.2 ⟨h, hu⟩
    · exact h1
  · exact h
  · exact h1

theorem or_step {s : Side} {fs : List (F ν ι)} {f : F ν ι} (h : AV fs) (hf : HV f) : AV (orStep s fs f) := by
  have hu := unpr hf
  have h1 : AV (fs ++ [f]) := av_append.2 ⟨h, av_cons.2 ⟨hf, av_nil⟩⟩
  unfold orStep
  split
  · rename_i e; rw [e, pv] at hu
    split
    · exact av_append.2 ⟨h, hu⟩
    · exact h1
  · exact h
  · exact h1

theorem steps {st : List (F ν ι) → F ν ι → List (F ν ι)} (hst : ∀ fs f, AV fs → HV f → AV (st fs f)) :
    ∀ (l acc : List (F ν ι)), AV l → AV acc → AV (l.foldl st acc)
  | [], _, _, h => h
  | f :: l, acc, hl, h => steps hst l _ (av_cons.1 hl).2 (hst _ _ h (av_cons.1 hl).1)

theorem finish_and {s : Side} {fs : List (F ν ι)} (h : AV fs) : PV (finishAnd s fs) := by
  unfold finishAnd
  split
  · trivial
  · split
    · trivial
    · exact pv.1 (hv_form.2 (av_cons.1 h).1)
    · exact h

theorem finish_or {s : Side} {fs : List (F ν ι)} (h : AV fs) : PV (finishOr s fs) := by
  unfold finishOr
  split
  · trivial
  · split
    · trivial
    · exact pv.1 (hv_form.2 (av_cons.1 h).1)
    · exact h

theorem keep_vars {f g : F ν ι} (hf : HV f) (hg : HV g) : HV (keepVars f g) := by
  unfold keepVars; split <;> assumption

theorem keep_pars {xs : List String} {f g : F ν ι} (hf : HV f) (hg : HV g) : HV (keepPars xs f g) := by
  unfold keepPars; split <;> assumption

mutual
theorem gac : ∀ (f : F ν ι), HV f → HV (acSimplify f)
  | .mk f i, h => by rw [acSimplify]; exact mk' (acForm f (un h))
termination_by f => sizeOf f

theorem acForm : ∀ (f : Form ν ι), PV f → PV (acSimplifyCore f)
  | .TT, h | .FF, h | .eqConst .., h | .pred .., h => by simpa only [acSimplifyCore] using h
  | .pred' e t f, h => by simp only [acSimplifyCore]; exact ⟨h.1, gac f h.2⟩
  | .flet r e vs f g, h | .flet' r e vs f g, h => by simp only [acSimplifyCore]; exact ⟨h.1, keep_pars h.2.1 (gac f h.2.1), gac g h.2.2⟩
  | .agg s op x y f, h | .top s op x y f, h => by simp only [acSimplifyCore]; exact ⟨h.1, keep_vars h.2 (gac f h.2)⟩
  | .prev i f, h | .next i f, h => by simp only [acSimplifyCore]; exact gac f h
  | .neg (.mk (.neg g) _), h => by
    simp only [acSimplifyCore]; exact ofForm (gac g (un h))
  | .neg f, h => by
    have h1 := gac f h
    rw [acSimplifyCore.eq_def]
    split <;> rename_i heq <;> cases heq
    · rename_i g _
      exact ofForm (gac g (un h))
    · change PV (match unpr' (acSimplify f) with | .TT => .FF | .FF => .TT | _ => .neg (acSimplify f))
      split <;> trivial
  | .exists _ f, h | .forall _ f, h => by
    have h1 := gac f h.2
    simp only [acSimplifyCore]
    split
    · trivial
    · trivial
    · exact ⟨h.1, h1⟩
  | .type f _, h | .label _ f, h => by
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
    have u2 := pv.1 (unpr h2)
    simp only [acSimplifyCore]
    repeat' split
    all_goals first | trivial | exact u2 | exact h1 | exact h2 | exact ⟨h1, h2⟩ | exact ofForm h2
  | .and s fs, h => by
    simp only [acSimplifyCore]
    exact finish_and (subsumed (dedup (steps (fun _ _ => and_step) _ _ (acL fs h) av_nil)))
  | .or s fs, h => by
    simp only [acSimplifyCore]
    exact finish_or (subsumed (dedup (steps (fun _ _ => or_step) _ _ (acL fs h) av_nil)))
termination_by f => sizeOf f

theorem acL : ∀ (fs : List (F ν ι)), AV fs → AV (acSimplifyList fs)
  | [], _ => by simp only [acSimplifyList]; exact av_nil
  | f :: fs, h => by
    simp only [acSimplifyList]; rw [av_cons] at h ⊢; exact ⟨gac f h.1, acL fs h.2⟩
termination_by fs => sizeOf fs
end
end

section
variable {ν : Type} [VarLike ν]

/-! ### `pushNegs`, `convertLets`, `dropDeadRen` -/

mutual
theorem gpn (p : Bool) : ∀ (f : Efc.G ν), HV f → HV (pushNegs p f)
  | .mk f i, h => by
    have h := un h
    unfold pushNegs
    refine mk' ?_
    cases f with
    | TT | FF => cases p <;> trivial
    | eqConst | pred | pred' => cases p <;> first | exact h | exact mk' h
    | flet _ _ _ g k | flet' _ _ _ g k => exact ⟨h.1, gpn true g h.2.1, gpn p k h.2.2⟩
    | agg _ _ _ _ g | top _ _ _ _ g | «exists» _ g | «forall» _ g =>
      cases p <;> first | exact ⟨h.1, gpn true g h.2⟩ | exact mk' ⟨h.1, gpn true g h.2⟩
    | prev _ g | next _ g | once _ g =>
      cases p <;> first | exact gpn true g h | exact mk' (show PV (Form.prev _ _) from gpn true g h) |
        exact mk' (show PV (Form.next _ _) from gpn true g h) | exact mk' (show PV (Form.once _ _) from gpn true g h)
    | neg g => exact ofForm (gpn (!p) g h)
    | eventually _ g | always _ g | type g _ => cases p <;> exact gpn _ g h
    | historically _ g => cases p <;> first | exact gpn false g h | exact mk' (show PV (Form.once _ _) from gpn false g h)
    | label _ g => exact gpn p g h
    | and _ gs | or _ gs => cases p <;> exact gpnL _ gs h
    | imp _ g k => cases p <;> first | exact ⟨gpn true g h.1, gpn true k h.2⟩ | exact av_cons.2 ⟨gpn true g h.1, av_cons.2 ⟨gpn false k h.2, av_nil⟩⟩
    | since _ _ g k | «until» _ _ g k =>
      cases p <;> first | exact ⟨gpn true g h.1, gpn true k h.2⟩ | exact mk' ⟨gpn true g h.1, gpn true k h.2⟩
theorem gpnL (p : Bool) : ∀ (fs : List (Efc.G ν)), AV fs → AV (pushNegsList p fs)
  | [], _ => by simp only [pushNegsList]; exact av_nil
  | f :: fs, h => by simp only [pushNegsList]; rw [av_cons] at h ⊢; exact ⟨gpn p f h.1, gpnL p fs h.2⟩
end

mutual
theorem cl : ∀ (f : Efc.G ν) (v : AMap String) (s : AMap Nat), HV f → HV ((convertLets v f) s).1
  | .mk f u, v, s, h => by
    have h := un h
    unfold convertLets
    cases f with
    | TT | FF => exact mk' trivial
    | eqConst | pred => exact mk' h
    | pred' _ _ g => exact mk' ⟨h.1, cl g _ _ h.2⟩
    | flet _ _ _ g k | flet' _ _ _ g k => exact mk' ⟨h.1, cl g _ _ h.2.1, cl k _ _ h.2.2⟩
    | agg _ _ _ _ g | top _ _ _ _ g | «exists» _ g | «forall» _ g => exact mk' ⟨h.1, cl g v s h.2⟩
    | neg g | prev _ g | next _ g | once _ g | eventually _ g | historically _ g | always _ g | type g _ | label _ g =>
      exact mk' (cl g v s h)
    | and _ fs | or _ fs => exact mk' (clL fs v s h)
    | imp _ g k | since _ _ g k | «until» _ _ g k => exact mk' ⟨cl g v s h.1, cl k v _ h.2⟩
theorem clL : ∀ (fs : List (Efc.G ν)) (v : AMap String) (s : AMap Nat), AV fs → AV ((convertLetsL v fs) s).1
  | [], v, s, _ => by unfold convertLetsL; exact av_nil
  | f :: fs, v, s, h => by
    unfold convertLetsL; rw [av_cons] at h
    exact av_cons.2 ⟨cl f v _ h.1, clL fs v s h.2⟩
end

theorem lv_keep {α : Type} {k : List Bool} {ps : List (ν × α)} (h : LV (ps.map (·.1))) : LV ((keepOnly k ps).map (·.1)) := fun x hx => by
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx; exact h _ (List.mem_map_of_mem (mem_keep _ _ _ hp))

mutual
theorem dd : ∀ (f : Efc.G ν) (al : AMap (String × List Bool)), HV f → HV (dropDeadRen al f)
  | .mk f u, al, h => by
    have h := un h
    unfold dropDeadRen
    cases f with
    | TT | FF => exact mk' trivial
    | eqConst | pred' | flet' => exact mk' h
    | pred r ts =>
      refine mk' ?_
      dsimp only
      split
      · exact tsv_iff.2 fun t ht => tsv_iff.1 h t (mem_keep _ _ _ ht)
      · exact h
    | flet r e vs g k =>
      have K : ∀ keep : List Bool, PV (if keep.all id = true
          then Form.flet r e vs (dropDeadRen al g) (dropDeadRen (al.set r (r, keep)) k)
          else Form.flet (ddName r) e (keepOnly keep vs) (dropDeadRen al g) (dropDeadRen (al.set r (ddName r, keep)) k)) := by
        intro keep
        split
        · exact ⟨h.1, dd g al h.2.1, dd k _ h.2.2⟩
        · exact ⟨lv_keep h.1, dd g al h.2.1, dd k _ h.2.2⟩
      exact mk' (K _)
    | agg _ _ _ _ g | top _ _ _ _ g | «exists» _ g | «forall» _ g => exact mk' ⟨h.1, dd g al h.2⟩
    | neg g | prev _ g | next _ g | once _ g | eventually _ g | historically _ g | always _ g | type g _ | label _ g =>
      exact mk' (dd g al h)
    | and _ fs | or _ fs => exact mk' (ddL fs al h)
    | imp _ g k | since _ _ g k | «until» _ _ g k => exact mk' ⟨dd g al h.1, dd k al h.2⟩
theorem ddL : ∀ (fs : List (Efc.G ν)) (al : AMap (String × List Bool)), AV fs → AV (dropDeadRenL al fs)
  | [], _, _ => by unfold dropDeadRenL; exact av_nil
  | f :: fs, al, h => by
    unfold dropDeadRenL; rw [av_cons] at h ⊢
    exact ⟨dd f al h.1, ddL fs al h.2⟩
end

/-! ### `cfold`, `acPlain` -/

theorem ofConst_v {b : Bool} : PV (ofConst b : Form ν Unit) := by cases b <;> trivial

mutual
theorem cf (env : AMap Bool) : ∀ (f : Efc.G ν), HV f → HV (cfold env f)
  | .mk f u, h => by unfold cfold; exact mk' (cfF env f (un h))
theorem cfF (env : AMap Bool) : ∀ (f : Form ν Unit), PV f → PV (cfoldForm env f)
  | .TT, _ | .FF, _ => by simp only [cfoldForm]; trivial
  | .eqConst .., h | .pred' .., h | .flet' .., h | .agg .., h | .top .., h => by simpa only [cfoldForm] using h
  | .pred r ts, h => by
    simp only [cfoldForm]
    repeat' split
    all_goals first | exact h | trivial
  | .flet r e vs g k, h => by simp only [cfoldForm]; exact ⟨h.1, cf env g h.2.1, cf _ k h.2.2⟩
  | .neg g, h => by
    have h1 := cf env g h
    simp only [cfoldForm]
    split
    · exact ofConst_v
    · exact h1
  | .and _ fs, h | .or _ fs, h => by
    have h1 := cfL env fs h
    simp only [cfoldForm]
    split
    · trivial
    · split
      · trivial
      · rename_i g e
        exact ofForm ((h1.sub fun g hg => List.mem_of_mem_filter hg) g (by rw [e]; exact .head _))
      · exact h1.sub fun g hg => List.mem_of_mem_filter hg
  | .exists _ g, h | .forall _ g, h => by
    have h1 := cf env g h.2
    simp only [cfoldForm]
    split
    · trivial
    · exact ⟨h.1, h1⟩
  | .once _ g, h | .eventually _ g, h => by
    have h1 := cf env g h
    simp only [cfoldForm]
    split
    · trivial
    · exact h1
  | .imp _ g k, h => by simp only [cfoldForm]; exact ⟨cf env g h.1, cf env k h.2⟩
  | .since _ _ g k, h | .until _ _ g k, h => by
    have h1 := cf env g h.1; have h2 := cf env k h.2
    simp only [cfoldForm]
    split
    · trivial
    · exact ⟨h1, h2⟩
  | .prev _ g, h | .next _ g, h | .historically _ g, h | .always _ g, h | .type g _, h | .label _ g, h => by
    simp only [cfoldForm]; exact cf env g h
theorem cfL (env : AMap Bool) : ∀ (fs : List (Efc.G ν)), AV fs → AV (cfoldList env fs)
  | [], _ => by simp only [cfoldList]; exact av_nil
  | f :: fs, h => by simp only [cfoldList]; rw [av_cons] at h ⊢; exact ⟨cf env f h.1, cfL env fs h.2⟩
end

mutual
theorem ap : ∀ (f : Efc.G ν), HV f → HV (acPlain f)
  | .mk f u, h => by
    unfold acPlain
    split
    · exact gac _ h
    · exact mk' (apF f (un h))
theorem apF : ∀ (f : Form ν Unit), PV f → PV (acPlainForm f)
  | .TT, h | .FF, h | .eqConst .., h | .pred .., h | .pred' .., h | .flet' .., h | .agg .., h | .top .., h => by
    simpa only [acPlainForm] using h
  | .flet _ _ _ g k, h => by simp only [acPlainForm]; exact ⟨h.1, ap g h.2.1, ap k h.2.2⟩
  | .and _ fs, h | .or _ fs, h => by simp only [acPlainForm]; exact apL fs h
  | .imp _ g k, h | .since _ _ g k, h | .until _ _ g k, h => by simp only [acPlainForm]; exact ⟨ap g h.1, ap k h.2⟩
  | .exists _ g, h | .forall _ g, h => by simp only [acPlainForm]; exact ⟨h.1, ap g h.2⟩
  | .neg g, h | .prev _ g, h | .next _ g, h | .once _ g, h | .eventually _ g, h
  | .historically _ g, h | .always _ g, h | .type g _, h | .label _ g, h => by simp only [acPlainForm]; exact ap g h
theorem apL : ∀ (fs : List (Efc.G ν)), AV fs → AV (acPlainList fs)
  | [], _ => by simp only [acPlainList]; exact av_nil
  | f :: fs, h => by simp only [acPlainList]; rw [av_cons] at h ⊢; exact ⟨ap f h.1, apL fs h.2⟩
end

/-! ### `pushQuants` -/

/-- The quantifiers bind variables with good names. -/
def QV (qs : List (Bool × ν)) : Prop := ∀ q ∈ qs, G q.2

theorem addQ {f : Form ν Unit} (h : PV f) : ∀ {qs : List (Bool × ν)}, QV qs → PV (addQuants f qs)
  | [], _ => h
  | (true, x) :: qs, hq | (false, x) :: qs, hq => by
    unfold addQuants; exact ⟨hq _ (.head _), mk' (addQ h fun q hx => hq q (.tail _ hx))⟩

theorem sort_mem (onl : Option Bool) (fs : List (Efc.G ν)) : ∀ (qs : List (Bool × ν)),
    let r := qs.foldr (fun (b, x) (glob, one, cont, bOpt) =>
      let bOpt := some (bOpt.getD b)
      if cont && bOpt == some b then
        match (fs.filter fun f => (fv f).contains x).length with
        | 0 => (glob, one, true, bOpt)
        | 1 => (glob, (b, x) :: one, true, bOpt)
        | _ => ((b, x) :: glob, one, true, bOpt)
      else ((b, x) :: glob, one, false, bOpt)) (([], [], true, onl) : List (Bool × ν) × List (Bool × ν) × Bool × Option Bool)
    (∀ q ∈ r.1, q ∈ qs) ∧ ∀ q ∈ r.2.1, q ∈ qs
  | [] => by simp
  | (b, x) :: qs => by
    have ih := sort_mem onl fs qs
    dsimp only at ih ⊢
    rw [List.foldr_cons]
    generalize List.foldr _ _ qs = r at ih ⊢
    obtain ⟨g, o, c, w⟩ := r
    dsimp only at ih ⊢
    split
    · split <;> simp only [List.mem_cons] <;> grind
    · simp only [List.mem_cons]; grind

theorem sort_v {onl : Option Bool} {fs : List (Efc.G ν)} {qs : List (Bool × ν)} (h : QV qs) :
    QV (sortQuants onl qs fs).1 ∧ QV (sortQuants onl qs fs).2 :=
  ⟨fun q hq => h q ((sort_mem onl fs qs).1 q hq), fun q hq => h q ((sort_mem onl fs qs).2 q hq)⟩

theorem qv_neg {qs : List (Bool × ν)} (h : QV qs) : QV (qs.map fun (b, x) => (!b, x)) := fun q hq => by
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hq; exact h p hp

theorem qv_nil : QV ([] : List (Bool × ν)) := fun _ h => nomatch h

theorem pq : ∀ (k : ℕ) (f : Efc.G ν) {qs : List (Bool × ν)}, QV qs → sizeOf f ≤ k → HV f → HV (pushQuants qs f)
  | 0, .mk f u, qs, _, hk, _ => by simp at hk
  | k + 1, .mk f u, qs, hq, hk, h => by
    have h := un h
    have rl : ∀ (g : Efc.G ν) {qs}, QV qs → sizeOf g ≤ k → HV g → HV (addRelevantQuants qs g) := fun g qs hq hs hg => by
      unfold addRelevantQuants; exact pq k g (fun q h => hq q (List.mem_filter.1 h).1) hs hg
    have rs : ∀ (fs : List (Efc.G ν)) {qs}, QV qs → sizeOf fs ≤ k → AV fs → AV (fs.attach.map fun ⟨g, _⟩ => addRelevantQuants qs g) := by
      intro fs qs hq hs hf g hg
      obtain ⟨⟨g0, h0⟩, -, rfl⟩ := List.mem_map.1 hg
      exact rl g0 hq (by have := List.sizeOf_lt_of_mem h0; omega) (hf g0 h0)
    unfold pushQuants
    cases f with
    | TT | FF | eqConst | pred | pred' => exact mk' (addQ h hq)
    | flet _ _ _ g l | flet' _ _ _ g l =>
      simp only [F.mk.sizeOf_spec, Form.flet.sizeOf_spec, Form.flet'.sizeOf_spec] at hk
      exact mk' ⟨h.1, pq k g qv_nil (by omega) h.2.1, pq k l hq (by omega) h.2.2⟩
    | agg _ _ _ _ g | top _ _ _ _ g =>
      simp only [F.mk.sizeOf_spec, Form.agg.sizeOf_spec, Form.top.sizeOf_spec] at hk
      refine mk' (addQ ?_ hq); exact ⟨h.1, pq k g qv_nil (by omega) h.2⟩
    | next _ g | eventually _ g | always _ g =>
      simp only [F.mk.sizeOf_spec, Form.next.sizeOf_spec, Form.eventually.sizeOf_spec, Form.always.sizeOf_spec] at hk
      refine mk' (addQ ?_ hq); exact pq k g qv_nil (by omega) h
    | neg g =>
      simp only [F.mk.sizeOf_spec, Form.neg.sizeOf_spec] at hk
      exact mk' (pq k g (qv_neg hq) (by omega) h)
    | type g _ | label _ g =>
      simp only [F.mk.sizeOf_spec, Form.type.sizeOf_spec, Form.label.sizeOf_spec] at hk
      exact mk' (pq k g hq (by omega) h)
    | «exists» x g | «forall» x g =>
      simp only [F.mk.sizeOf_spec, Form.exists.sizeOf_spec, Form.forall.sizeOf_spec] at hk
      refine mk' (ofForm (pq k g (fun q hx => ?_) (by omega) h.2))
      rcases List.mem_append.1 hx with hx | hx
      · exact hq q hx
      · rw [List.mem_singleton.1 hx]; exact h.1
    | prev _ g | once _ g | historically _ g =>
      simp only [F.mk.sizeOf_spec, Form.prev.sizeOf_spec, Form.once.sizeOf_spec, Form.historically.sizeOf_spec] at hk
      refine mk' (addQ ?_ hq); exact rl g (sort_v hq).2 (by omega) h
    | and _ fs | or _ fs =>
      simp only [F.mk.sizeOf_spec, Form.and.sizeOf_spec, Form.or.sizeOf_spec] at hk
      refine mk' (addQ ?_ (sort_v hq).1); exact rs fs (sort_v hq).2 (by omega) h
    | imp _ g l =>
      simp only [F.mk.sizeOf_spec, Form.imp.sizeOf_spec] at hk
      refine mk' (addQ ?_ (sort_v hq).1); exact ⟨rl g (qv_neg (sort_v hq).2) (by omega) h.1, rl l (sort_v hq).2 (by omega) h.2⟩
    | since _ _ g l | «until» _ _ g l =>
      simp only [F.mk.sizeOf_spec, Form.since.sizeOf_spec, Form.until.sizeOf_spec] at hk
      refine mk' (addQ ?_ hq); exact ⟨pq k g qv_nil (by omega) h.1, pq k l qv_nil (by omega) h.2⟩

mutual
theorem pi : ∀ (f : Efc.G ν), HV f → HV (pushInst f)
  | .mk f u, h => by unfold pushInst; exact mk' (piF f (un h))
theorem piF : ∀ (f : Form ν Unit), PV f → PV (pushInstForm f)
  | .TT, h | .FF, h | .eqConst .., h | .pred .., h => by simpa only [pushInstForm] using h
  | .pred' _ _ g, h => by simp only [pushInstForm]; exact ⟨h.1, pq _ _ qv_nil le_rfl (pi g h.2)⟩
  | .flet _ _ _ g k, h | .flet' _ _ _ g k, h => by simp only [pushInstForm]; exact ⟨h.1, pi g h.2.1, pi k h.2.2⟩
  | .and _ fs, h | .or _ fs, h => by simp only [pushInstForm]; exact piL fs h
  | .imp _ g k, h | .since _ _ g k, h | .until _ _ g k, h => by simp only [pushInstForm]; exact ⟨pi g h.1, pi k h.2⟩
  | .agg _ _ _ _ g, h | .top _ _ _ _ g, h | .exists _ g, h | .forall _ g, h => by simp only [pushInstForm]; exact ⟨h.1, pi g h.2⟩
  | .neg g, h | .prev _ g, h | .next _ g, h
  | .once _ g, h | .eventually _ g, h | .historically _ g, h | .always _ g, h | .type g _, h | .label _ g, h => by
    simp only [pushInstForm]; exact pi g h
theorem piL : ∀ (fs : List (Efc.G ν)), AV fs → AV (pushInstList fs)
  | [], _ => by simp only [pushInstList]; exact av_nil
  | f :: fs, h => by simp only [pushInstList]; rw [av_cons] at h ⊢; exact ⟨pi f h.1, piL fs h.2⟩
end

/-! ### `fixS`, `inl`, `stripAlways` -/

theorem fsA {f g : Efc.G ν} (hf : HV f) (hg : HV g) : HV (fixSA f g) := by
  have O : HV (dummy (.once Interval.full g)) := mk' hg
  have N : ∀ {h : Efc.G ν}, HV h → HV (dummy (.neg h)) := fun h => mk' h
  have X : HV (dummy (.and .N [dummy (.neg f), dummy (.neg g), dummy (.prev Interval.full (dummy (.once Interval.full g)))])) :=
    mk' (av_cons.2 ⟨N hf, av_cons.2 ⟨N hg, av_cons.2 ⟨mk' O, av_nil⟩⟩⟩)
  have OX := mk' (f := .once Interval.full (dummy (.and .N [dummy (.neg f), dummy (.neg g), dummy (.prev Interval.full (dummy (.once Interval.full g)))]))) (u := ()) X
  unfold fixSA
  exact mk' (av_cons.2 ⟨O, av_cons.2 ⟨N (mk' ⟨mk' (av_cons.2 ⟨N hg, av_cons.2 ⟨N OX, av_nil⟩⟩), X⟩), av_nil⟩⟩)

mutual
theorem fs : ∀ (f : Efc.G ν), HV f → HV (fixS f)
  | .mk f u, h => by
    have h := un h
    unfold fixS
    cases f with
    | TT | FF | eqConst | pred => exact mk' h
    | pred' _ _ g | agg _ _ _ _ g | top _ _ _ _ g | «exists» _ g | «forall» _ g => exact mk' ⟨h.1, fs g h.2⟩
    | flet _ _ _ g k | flet' _ _ _ g k => exact mk' ⟨h.1, fs g h.2.1, fs k h.2.2⟩
    | since _ _ g k =>
      have h1 := fs g h.1; have h2 := fs k h.2
      dsimp only
      split
      · exact fsA h1 h2
      · split
        · have O := mk' (f := .once Interval.full (fixS k)) (u := ()) h2
          exact mk' ⟨mk' (av_cons.2 ⟨h1, av_cons.2 ⟨mk' (f := .neg _) O, av_nil⟩⟩), h2⟩
        · exact mk' ⟨h1, h2⟩
    | and _ gs | or _ gs => exact mk' (fsL gs h)
    | imp _ g k | «until» _ _ g k => exact mk' ⟨fs g h.1, fs k h.2⟩
    | neg g | prev _ g | next _ g | once _ g | eventually _ g
    | historically _ g | always _ g | type g _ | label _ g => exact mk' (fs g h)
theorem fsL : ∀ (gs : List (Efc.G ν)), AV gs → AV (fixSL gs)
  | [], _ => by unfold fixSL; exact av_nil
  | f :: gs, h => by unfold fixSL; rw [av_cons] at h ⊢; exact ⟨fs f h.1, fsL gs h.2⟩
end

mutual
theorem il : ∀ (f : Efc.G ν), HV f → HV (F.inl f)
  | .mk f u, h => by unfold F.inl; exact mk' (ilF f (un h))
theorem ilF : ∀ (f : Form ν Unit), PV f → PV (Form.inl f)
  | .TT, h | .FF, h | .eqConst .., h | .pred .., h => by simpa only [Form.inl] using h
  | .pred' _ _ g, h => by simp only [Form.inl]; exact ofForm (il g h.2)
  | .flet' _ _ _ _ k, h => by simp only [Form.inl]; exact ofForm (il k h.2.2)
  | .flet _ _ _ g k, h => by simp only [Form.inl]; exact ⟨h.1, il g h.2.1, il k h.2.2⟩
  | .and _ fs, h | .or _ fs, h => by simp only [Form.inl]; exact ilL fs h
  | .imp _ g k, h | .since _ _ g k, h | .until _ _ g k, h => by simp only [Form.inl]; exact ⟨il g h.1, il k h.2⟩
  | .agg _ _ _ _ g, h | .top _ _ _ _ g, h | .exists _ g, h | .forall _ g, h => by simp only [Form.inl]; exact ⟨h.1, il g h.2⟩
  | .neg g, h | .prev _ g, h | .next _ g, h
  | .once _ g, h | .eventually _ g, h | .historically _ g, h | .always _ g, h | .type g _, h | .label _ g, h => by
    simp only [Form.inl]; exact il g h
theorem ilL : ∀ (fs : List (Efc.G ν)), AV fs → AV (F.inlList fs)
  | [], _ => by unfold F.inlList; exact av_nil
  | f :: fs, h => by unfold F.inlList; rw [av_cons] at h ⊢; exact ⟨il f h.1, ilL fs h.2⟩
end

theorem strip1 {f : Efc.G ν} (h : HV f) : HV (stripOne f) := by
  have h' := ofForm h
  unfold stripOne
  split
  · rename_i e; rw [e] at h'; split
    · exact h'
    · exact h
  · exact h

mutual
theorem strip : ∀ (f : Efc.G ν), HV f → HV (stripAlways f)
  | .mk f u, h => by
    cases f with
    | and s fs => simp only [stripAlways]; exact mk' (stripL fs (un h))
    | _ => simp only [stripAlways]; exact strip1 h
theorem stripL : ∀ (fs : List (Efc.G ν)), AV fs → AV (stripAlwaysL fs)
  | [], _ => by simp only [stripAlwaysL]; exact av_nil
  | f :: fs, h => by simp only [stripAlwaysL]; rw [av_cons] at h ⊢; exact ⟨strip f h.1, stripL fs h.2⟩
end
end

/-! ### `subst`, `unrollLet`, `subE` -/

section
variable {ν : Type} [VarLike ν] [LawfulBEq ν] [LawVar ν]

/-- The terms put for variables have good names. -/
def SV (v : VMap ν (Efc.Term ν)) : Prop := ∀ p ∈ v, TV p.2

theorem SV.find {v : VMap ν (Efc.Term ν)} (h : SV v) {x : ν} {t : Efc.Term ν} (e : v.find x = some t) : TV t := by
  unfold VMap.find at e
  obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.1 e
  exact h p (List.mem_of_find?_eq_some hp)
theorem SV.filter {v : VMap ν (Efc.Term ν)} (h : SV v) (p) : SV (List.filter p v) := fun q hq => h q (List.mem_filter.1 hq).1

theorem substOf_sv {xs : List ν} {ts : List (Efc.Term ν)} {m : VMap ν (Efc.Term ν)} (h : TsV ts) (e : substOf xs ts = .ok m) : SV m := by
  unfold substOf at e
  obtain ⟨kvs, h1, e⟩ := except_bind_ok e
  unfold zipExn at h1
  split at h1
  swap
  · cases h1
  cases h1
  unfold VMap.ofListExn at e
  have hk : ∀ p ∈ xs.zip ts, TV p.2 := fun p hp => tsv_iff.1 h _ (List.of_mem_zip hp).2
  generalize xs.zip ts = kvs at hk e
  have : ∀ (kvs : List (ν × Efc.Term ν)) (m0 m : VMap ν (Efc.Term ν)), (∀ p ∈ kvs, TV p.2) → SV m0 →
      kvs.foldlM olStep m0 = .ok m → SV m := by
    intro kvs
    induction kvs with
    | nil => intro m0 m _ h0 e; cases e; exact h0
    | cons p kvs ih =>
      intro m0 m hk h0 e
      rw [List.foldlM_cons] at e
      obtain ⟨m1, h1, e⟩ := except_bind_ok e
      unfold olStep at h1
      split at h1
      · cases h1
      · cases h1
        refine ih _ m (fun q hq => hk q (.tail _ hq)) (fun q hq => ?_) e
        rcases List.mem_cons.1 hq with rfl | hq
        · exact hk _ (.head _)
        · exact h0.filter _ q hq
  exact this kvs [] m hk (fun _ h => nomatch h) e

mutual
theorem st {v : VMap ν (Efc.Term ν)} (hv : SV v) : ∀ (t : Efc.Term ν), TV t → TV (t.subst v)
  | .var y, h => by
    rw [Term.subst]
    cases hf : v.find y with
    | none => exact h
    | some t => exact hv.find hf
  | .const _, h => by rw [Term.subst]; exact h
  | .app f ts, h => by rw [Term.subst, tv_app]; exact sts hv ts (tv_app.1 h)
theorem sts {v : VMap ν (Efc.Term ν)} (hv : SV v) : ∀ (ts : List (Efc.Term ν)), TsV ts → TsV (ts.map (·.subst v))
  | [], h => h
  | t :: ts, h => by rw [List.map_cons, tsv_cons]; rw [tsv_cons] at h; exact ⟨st hv t h.1, sts hv ts h.2⟩
end

theorem sv {v : VMap ν (Efc.Term ν)} (hv : SV v) {x y : ν} (h : G x) (e : substVar v x = .ok y) : G y := by
  unfold substVar at e
  split at e
  · rename_i z hz; cases e
    have := tv_var.1 (hv.find hz)
    unfold G at *; rwa [LawVar.rep]
  · cases e
  · cases e; exact h

theorem svs {v : VMap ν (Efc.Term ν)} (hv : SV v) : ∀ {xs ys : List ν}, LV xs → xs.mapM (substVar v) = .ok ys → LV ys
  | [], ys, _, e => by cases e; exact fun _ h => nomatch h
  | x :: xs, ys, h, e => by
    rw [List.mapM_cons] at e
    obtain ⟨y, h1, e⟩ := except_bind_ok e
    obtain ⟨zs, h3, e⟩ := except_bind_ok e
    cases e
    intro z hz
    rcases List.mem_cons.1 hz with rfl | hz
    · exact sv hv (h x (.head _)) h1
    · exact svs hv (fun x hx => h x (.tail _ hx)) h3 z hz

mutual
theorem sb : ∀ (f : Efc.G ν) {v : VMap ν (Efc.Term ν)}, SV v → HV f → ∀ g, subst v f = .ok g → HV g
  | .mk f u, v, hv, h, g, e => by
    have h := un h
    unfold subst at e
    cases f with
    | TT | FF => obtain ⟨_, e', e⟩ := except_bind_ok e; cases e'; cases e; exact mk' h
    | eqConst t _ => obtain ⟨_, e', e⟩ := except_bind_ok e; cases e'; cases e; exact mk' (st hv t h)
    | pred _ ts => obtain ⟨_, e', e⟩ := except_bind_ok e; cases e'; cases e; exact mk' (sts hv ts h)
    | pred' _ ts f =>
      obtain ⟨_, e1, e⟩ := except_bind_ok e; obtain ⟨_, e', e⟩ := except_bind_ok e; cases e'; cases e
      exact mk' ⟨sts hv ts h.1, sb f hv h.2 _ e1⟩
    | «exists» _ f | «forall» _ f =>
      obtain ⟨_, e1, e⟩ := except_bind_ok e; obtain ⟨_, e', e⟩ := except_bind_ok e; cases e'; cases e
      exact mk' ⟨h.1, sb f (hv.filter _) h.2 _ e1⟩
    | flet _ _ _ f k =>
      obtain ⟨_, e1, e⟩ := except_bind_ok e; obtain ⟨_, e', e⟩ := except_bind_ok e; cases e'; cases e
      exact mk' ⟨h.1, h.2.1, sb k (hv.filter _) h.2.2 _ e1⟩
    | flet' _ _ _ f k =>
      obtain ⟨_, e1, e⟩ := except_bind_ok e; obtain ⟨_, e', e⟩ := except_bind_ok e; cases e'; cases e
      exact mk' ⟨h.1, h.2.1, sb k hv h.2.2 _ e1⟩
    | neg f | prev _ f | next _ f | once _ f | eventually _ f | historically _ f | always _ f | type f _ | label _ f =>
      obtain ⟨_, e', e⟩ := except_bind_ok e; obtain ⟨_, e1, rfl⟩ := except_map_ok e'; cases e
      exact mk' (sb f hv h _ e1)
    | and _ fs | or _ fs =>
      obtain ⟨_, e', e⟩ := except_bind_ok e; obtain ⟨_, e1, rfl⟩ := except_map_ok e'; cases e
      exact mk' (sbL fs hv h _ e1)
    | imp _ f k | since _ _ f k | «until» _ _ f k =>
      obtain ⟨_, e1, e⟩ := except_bind_ok e; obtain ⟨_, e2, e⟩ := except_bind_ok e; obtain ⟨_, e', e⟩ := except_bind_ok e
      cases e'; cases e
      exact mk' ⟨sb f hv h.1 _ e1, sb k hv h.2 _ e2⟩
    | agg _ _ t _ f =>
      obtain ⟨_, a1, e⟩ := except_bind_ok e; obtain ⟨_, a2, e⟩ := except_bind_ok e
      obtain ⟨_, e1, e⟩ := except_bind_ok e; obtain ⟨_, e', e⟩ := except_bind_ok e; cases e'; cases e
      exact mk' ⟨⟨sv hv h.1.1 a1, st hv t h.1.2.1, svs hv h.1.2.2 a2⟩, sb f hv h.2 _ e1⟩
    | top _ _ t _ f =>
      obtain ⟨_, a1, e⟩ := except_bind_ok e; obtain ⟨_, a2, e⟩ := except_bind_ok e
      obtain ⟨_, e1, e⟩ := except_bind_ok e; obtain ⟨_, e', e⟩ := except_bind_ok e; cases e'; cases e
      exact mk' ⟨⟨svs hv h.1.1 a1, sts hv t h.1.2.1, svs hv h.1.2.2 a2⟩, sb f hv h.2 _ e1⟩
theorem sbL : ∀ (fs : List (Efc.G ν)) {v : VMap ν (Efc.Term ν)}, SV v → AV fs → ∀ gs, substList v fs = .ok gs → AV gs
  | [], _, _, _, gs, e => by simp only [substList] at e; cases e; exact av_nil
  | f :: fs, v, hv, h, gs, e => by
    simp only [substList] at e
    obtain ⟨g1, e1, e⟩ := except_bind_ok e; obtain ⟨g2, e2, e⟩ := except_bind_ok e; cases e
    rw [av_cons] at h ⊢; exact ⟨sb f hv h.1 _ e1, sbL fs hv h.2 _ e2⟩
end

mutual
theorem ul (mo ac : Bool) : ∀ (f : Efc.G ν) (v : AMap (Bool × List ν × Efc.G ν)), HV f → (∀ r x, v.find r = some x → HV x.2.2) →
    ∀ g, unrollLet mo v f ac = .ok g → HV g
  | .mk f u, v, h, hv, g, e => by
    have h := un h
    unfold unrollLet at e
    cases f with
    | TT | FF | eqConst => obtain ⟨_, e', e⟩ := except_bind_ok e; cases e'; cases e; exact mk' h
    | pred r ts =>
      have I : ∀ x : Bool × List ν × Efc.G ν, v.find r = some x → ∀ g, (do
          let t ← substOf x.2.1 ts
          let b ← subst t x.2.2
          let y ← pure (Form.pred' r ts b)
          pure (F.mk y u) : Except String (Efc.G ν)) = .ok g → HV g := by
        intro x hx g e
        obtain ⟨_, e0, e⟩ := except_bind_ok e; obtain ⟨_, e1, e⟩ := except_bind_ok e; obtain ⟨_, e', e⟩ := except_bind_ok e
        cases e'; cases e; exact mk' ⟨h, sb _ (substOf_sv h e0) (hv _ _ hx) _ e1⟩
      dsimp only at e
      split at e
      · cases e; exact mk' h
      · exact I _ ‹_› _ e
      · split at e
        · cases e; exact mk' h
        · exact I _ ‹_› _ e
    | pred' | flet' => obtain ⟨_, e', e⟩ := except_bind_ok e; cases e'
    | flet r en vs g k =>
      obtain ⟨g1, e1, e'⟩ := except_bind_ok e
      have h1 := ul mo ac g v h.2.1 hv _ e1
      have h2 : HV (if ac = true then acSimplify g1 else g1) := by split; exacts [gac _ h1, h1]
      dsimp only at e'
      generalize (if ac = true then acSimplify g1 else g1) = g2 at e' h2
      have hs : ∀ b r' x, (v.set r (b, vs.map (·.1), g2)).find r' = some x → HV x.2.2 := by
        intro b r' x e
        rw [amap_find_set] at e
        split at e
        · cases e; exact h2
        · exact hv _ _ e
      split at e' <;>
      · obtain ⟨_, e2, e'⟩ := except_bind_ok e'; obtain ⟨_, e3, e'⟩ := except_bind_ok e'; cases e3; cases e'
        exact mk' ⟨h.1, h2, ul mo ac k _ h.2.2 (hs _) _ e2⟩
    | agg _ _ _ _ f | top _ _ _ _ f | «exists» _ f | «forall» _ f =>
      obtain ⟨_, e', e⟩ := except_bind_ok e; obtain ⟨_, e1, rfl⟩ := except_map_ok e'; cases e
      exact mk' ⟨h.1, ul mo ac f v h.2 hv _ e1⟩
    | neg f | prev _ f | next _ f | once _ f | eventually _ f
    | historically _ f | always _ f | type f _ | label _ f =>
      obtain ⟨_, e', e⟩ := except_bind_ok e; obtain ⟨_, e1, rfl⟩ := except_map_ok e'; cases e
      exact mk' (ul mo ac f v h hv _ e1)
    | and _ fs | or _ fs =>
      obtain ⟨_, e', e⟩ := except_bind_ok e; obtain ⟨_, e1, rfl⟩ := except_map_ok e'; cases e
      exact mk' (ulL mo ac fs v h hv _ e1)
    | imp _ f k | since _ _ f k | «until» _ _ f k =>
      obtain ⟨_, e1, e⟩ := except_bind_ok e; obtain ⟨_, e2, e⟩ := except_bind_ok e; obtain ⟨_, e', e⟩ := except_bind_ok e
      cases e'; cases e
      exact mk' ⟨ul mo ac f v h.1 hv _ e1, ul mo ac k v h.2 hv _ e2⟩
theorem ulL (mo ac : Bool) : ∀ (fs : List (Efc.G ν)) (v : AMap (Bool × List ν × Efc.G ν)), AV fs →
    (∀ r x, v.find r = some x → HV x.2.2) → ∀ gs, unrollLetL mo v fs ac = .ok gs → AV gs
  | [], _, _, _, gs, e => by unfold unrollLetL at e; cases e; exact av_nil
  | f :: fs, v, h, hv, gs, e => by
    unfold unrollLetL at e
    obtain ⟨g1, e1, e⟩ := except_bind_ok e; obtain ⟨g2, e2, e⟩ := except_bind_ok e; cases e
    rw [av_cons] at h ⊢; exact ⟨ul mo ac f v h.1 hv _ e1, ulL mo ac fs v h.2 hv _ e2⟩
end

theorem suA {xs : List ν} {a : Efc.G ν} (ha : HV a) {ts : List (Efc.Term ν)} (h : TsV ts) {f : Form ν Unit} (e : subAtom xs a ts = .ok f) : PV f := by
  unfold subAtom at e
  split at e
  · obtain ⟨m, h1, e⟩ := except_bind_ok e; obtain ⟨b, h2, e⟩ := except_bind_ok e; cases e
    exact ofForm (sb a (substOf_sv h h1) ha _ h2)
  · cases e

mutual
theorem su (n : String) (xs : List ν) {a : Efc.G ν} (ha : HV a) : ∀ (f : Efc.G ν), HV f → ∀ g, subE n xs a f = .ok g → HV g
  | .mk f u, h, g, e => by
    have h := un h
    unfold subE at e
    cases f with
    | TT | FF | eqConst => obtain ⟨_, e', e⟩ := except_bind_ok e; cases e'; cases e; exact mk' h
    | pred r ts =>
      dsimp only at e
      split at e
      · obtain ⟨_, e', e⟩ := except_bind_ok e; cases e; exact mk' (suA ha h e')
      · obtain ⟨_, e', e⟩ := except_bind_ok e; cases e'; cases e; exact mk' h
    | flet r _ _ f k | flet' r _ _ f k =>
      obtain ⟨_, e1, e⟩ := except_bind_ok e
      dsimp only at e
      split at e <;>
      · obtain ⟨_, e2, e⟩ := except_bind_ok e; obtain ⟨_, e', e⟩ := except_bind_ok e; cases e'; cases e
        refine mk' ⟨h.1, su n xs ha f h.2.1 _ e1, ?_⟩
        first | exact su n xs ha k h.2.2 _ e2 | (cases e2; exact h.2.2)
    | pred' _ _ f | agg _ _ _ _ f | top _ _ _ _ f | «exists» _ f | «forall» _ f =>
      obtain ⟨_, e1, e⟩ := except_bind_ok e; obtain ⟨_, e', e⟩ := except_bind_ok e; cases e'; cases e
      exact mk' ⟨h.1, su n xs ha f h.2 _ e1⟩
    | neg f | prev _ f | next _ f | once _ f | eventually _ f | historically _ f | always _ f | type f _ | label _ f =>
      obtain ⟨_, e1, e⟩ := except_bind_ok e; obtain ⟨_, e', e⟩ := except_bind_ok e; cases e'; cases e
      exact mk' (su n xs ha f h _ e1)
    | and _ fs | or _ fs =>
      obtain ⟨_, e1, e⟩ := except_bind_ok e; obtain ⟨_, e', e⟩ := except_bind_ok e; cases e'; cases e
      exact mk' (suL n xs ha fs h _ e1)
    | imp _ f k | since _ _ f k | «until» _ _ f k =>
      obtain ⟨_, e1, e⟩ := except_bind_ok e; obtain ⟨_, e2, e⟩ := except_bind_ok e; obtain ⟨_, e', e⟩ := except_bind_ok e
      cases e'; cases e
      exact mk' ⟨su n xs ha f h.1 _ e1, su n xs ha k h.2 _ e2⟩
theorem suL (n : String) (xs : List ν) {a : Efc.G ν} (ha : HV a) : ∀ (fs : List (Efc.G ν)), AV fs → ∀ gs, subEL n xs a fs = .ok gs → AV gs
  | [], _, gs, e => by unfold subEL at e; cases e; exact av_nil
  | f :: fs, h, gs, e => by
    unfold subEL at e
    obtain ⟨g1, e1, e⟩ := except_bind_ok e; obtain ⟨g2, e2, e⟩ := except_bind_ok e; cases e
    rw [av_cons] at h ⊢; exact ⟨su n xs ha f h.1 _ e1, suL n xs ha fs h.2 _ e2⟩
end

/-! ### `pullLets` -/

/-- The let's parameters and body have good names. -/
def DV (d : LetDef ν) : Prop := LV (d.args.map (·.1)) ∧ HV d.body

theorem fv_v {f : Efc.G ν} (h : HV f) : LV (fv f) := fun x hx => h x (fv_allVars f x hx)

theorem args_v {xs : List ν} (h : LV xs) : LV ((xs.map fun x => (x, (none : Option Ty))).map (·.1)) := by
  simpa [List.map_map, Function.comp_def] using h

theorem lift_v {p : String} {i : Nat} {xs : List ν} {b : Form ν Unit} {o : Efc.G ν} (h : LV xs) (hb : PV b) :
    DV (Front.liftDef p i xs b o) ∧ HV (Front.liftPred p i xs) := ⟨⟨args_v h, mk' hb⟩, mk' (tsv_vars h)⟩

theorem all_ex : ∀ (f : Efc.G ν), HV f → LV (allExists f).1 ∧ AV (allExists f).2
  | .mk f u, h => by
    cases f with
    | «exists» x g =>
      have h := un h
      have := all_ex g h.2
      rw [allExists]
      exact ⟨fun y hy => (List.mem_cons.1 hy).elim (fun e => e ▸ h.1) (this.1 y), av_cons.2 ⟨h.2, this.2⟩⟩
    | _ => exact ⟨fun _ h => (nomatch h), av_nil⟩

theorem all_fa : ∀ (f : Efc.G ν), HV f → LV (allForall f).1 ∧ HV (allForall f).2
  | .mk f u, h => by
    cases f with
    | «forall» x g =>
      have h' := un h
      have := all_fa g h'.2
      rw [allForall]
      exact ⟨fun y hy => (List.mem_cons.1 hy).elim (fun e => e ▸ h'.1) (this.1 y), this.2⟩
    | _ => exact ⟨fun _ h => (nomatch h), h⟩

theorem back_v {b : Efc.G ν} (hb : HV b) {xs : List ν} (h : LV xs) (fs : List (Efc.G ν)) : HV (addBackExists b xs fs) := by
  unfold addBackExists
  have hz : ∀ p ∈ xs.zip fs, G p.1 := fun p hp => h _ (List.of_mem_zip hp).1
  generalize xs.zip fs = l at hz
  induction l with
  | nil => exact hb
  | cons p l ih => exact mk' ⟨hz p (.head _), ih fun q hq => hz q (.tail _ hq)⟩

theorem fa_v {x : ν} {f : Efc.G ν} (hx : G x) (h : HV f) : HV (forallForm x f) := by
  obtain ⟨h1, h2⟩ := all_fa (dummy (.forall x f)) (mk' ⟨hx, h⟩)
  unfold forallForm
  refine mk' (f := .neg _) ?_
  generalize (allForall (dummy (.forall x f))).1 = xs at h1
  induction xs with
  | nil => exact mk' (f := .neg _) h2
  | cons y xs ih => exact mk' ⟨h1 y (.head _), ih fun z hz => h1 z (.tail _ hz)⟩

theorem pull_v : ∀ (k : ℕ) (f : Efc.G ν) n lets g n', PullOk k [] f n lets g n' → HV f → (∀ d ∈ lets, DV d) ∧ HV g
  | 0 => by
    intro f n lets g n' h
    simp [PullOk, pullLetsF, throw, throwThe, MonadExceptOf.throw, StateT.lift] at h
  | k + 1 => by
    have IH := pull_v k
    intro f n lets g n' h hf
    have h0 := hf
    obtain ⟨form0, info⟩ := f
    have hf := un hf
    have app : ∀ {l1 l2 : List (LetDef ν)}, (∀ d ∈ l1, DV d) → (∀ d ∈ l2, DV d) → ∀ d ∈ l1 ++ l2, DV d := fun h1 h2 d hd =>
      (List.mem_append.1 hd).elim (h1 d) (h2 d)
    have one : ∀ {d : LetDef ν}, DV d → ∀ e ∈ [d], DV e := fun h e he => by rw [List.mem_singleton.1 he]; exact h
    have li : ∀ {fs : List (Efc.G ν)} {n lets fs' n'}, PullList k [] fs n lets fs' n' → AV fs → (∀ d ∈ lets, DV d) ∧ AV fs' := by
      intro fs n lets fs' n' h
      induction h with
      | nil n => exact fun _ => ⟨fun _ h => (nomatch h), av_nil⟩
      | cons _ h2 ih =>
        intro h
        rw [av_cons] at h
        have i1 := ih h.2; have i2 := IH _ _ _ _ _ h2 h.1
        exact ⟨app i2.1 i1.1, av_cons.2 ⟨i2.2, i1.2⟩⟩
    cases form0 with
    | TT => obtain ⟨rfl, rfl, rfl⟩ := pull_atom (.inl rfl) h; exact ⟨fun _ h => (nomatch h), h0⟩
    | FF => obtain ⟨rfl, rfl, rfl⟩ := pull_atom (.inr (.inl rfl)) h; exact ⟨fun _ h => (nomatch h), h0⟩
    | eqConst t c => obtain ⟨rfl, rfl, rfl⟩ := pull_atom (.inr (.inr ⟨t, c, rfl⟩)) h; exact ⟨fun _ h => (nomatch h), h0⟩
    | pred r ts => obtain ⟨rfl, rfl, rfl⟩ := pull_pred rfl h; exact ⟨fun _ h => (nomatch h), h0⟩
    | pred' _ _ f => exact IH f n lets g n' (by pull_unfold h; exact h) hf.2
    | flet' _ _ _ _ f => exact IH f n lets g n' (by pull_unfold h; exact h) hf.2.2
    | type f ty => exact IH f n lets g n' (pull_type h) hf
    | label s f =>
      obtain ⟨g', h', rfl⟩ := pull_unary (mk := fun x => .label s x) (.inr (.inr (.inr (.inl ⟨s, fun _ => rfl⟩)))) h
      exact ⟨(IH f n lets g' n' h' hf).1, mk' (f := .label s g') (IH f n lets g' n' h' hf).2⟩
    | neg f =>
      obtain ⟨g', h', rfl⟩ := pull_unary (mk := fun x => .neg x) (.inr (.inr (.inr (.inr fun _ => rfl)))) h
      exact ⟨(IH f n lets g' n' h' hf).1, mk' (f := .neg g') (IH f n lets g' n' h' hf).2⟩
    | next itv f =>
      obtain ⟨g', h', rfl⟩ := pull_unary (mk := fun x => .next itv x) (.inl ⟨itv, fun _ => rfl⟩) h
      exact ⟨(IH f n lets g' n' h' hf).1, mk' (f := .next itv g') (IH f n lets g' n' h' hf).2⟩
    | eventually itv f =>
      obtain ⟨g', h', rfl⟩ := pull_unary (mk := fun x => .eventually itv x) (.inr (.inl ⟨itv, fun _ => rfl⟩)) h
      exact ⟨(IH f n lets g' n' h' hf).1, mk' (f := .eventually itv g') (IH f n lets g' n' h' hf).2⟩
    | always itv f =>
      obtain ⟨g', h', rfl⟩ := pull_unary (mk := fun x => .always itv x) (.inr (.inr (.inl ⟨itv, fun _ => rfl⟩))) h
      exact ⟨(IH f n lets g' n' h' hf).1, mk' (f := .always itv g') (IH f n lets g' n' h' hf).2⟩
    | prev itv f =>
      obtain ⟨la, f', n1, h1, rfl, rfl, rfl⟩ := pull_lift (mk := fun x => .prev itv x) (.inl ⟨⟨itv, fun _ => rfl⟩, rfl⟩) h
      have i := IH f n la f' n1 h1 hf
      have l := lift_v (p := "Prev") (i := n1) (b := .prev itv f') (o := .mk (.prev itv f) info) (fv_v i.2) i.2
      exact ⟨app i.1 (one l.1), l.2⟩
    | once itv f =>
      obtain ⟨la, f', n1, h1, rfl, rfl, rfl⟩ := pull_lift (mk := fun x => .once itv x) (.inr (.inl ⟨⟨itv, fun _ => rfl⟩, rfl⟩)) h
      have i := IH f n la f' n1 h1 hf
      have l := lift_v (p := "Once") (i := n1) (b := .once itv f') (o := .mk (.once itv f) info) (fv_v i.2) i.2
      exact ⟨app i.1 (one l.1), l.2⟩
    | historically itv f =>
      obtain ⟨la, f', n1, h1, rfl, rfl, rfl⟩ := pull_lift (mk := fun x => .historically itv x) (.inr (.inr ⟨⟨itv, fun _ => rfl⟩, rfl⟩)) h
      have i := IH f n la f' n1 h1 hf
      have l := lift_v (p := "Historically") (i := n1) (b := .historically itv f') (o := .mk (.historically itv f) info) (fv_v i.2) i.2
      exact ⟨app i.1 (one l.1), l.2⟩
    | agg y op t gs f =>
      obtain ⟨la, f', n1, h1, rfl, rfl, rfl⟩ :=
        pull_aggL (mk := fun x => .agg y op t gs x) (.inl ⟨⟨y, op, t, gs, fun _ => rfl⟩, rfl⟩) h
      have i := IH f n la f' n1 h1 hf.2
      have l := lift_v (p := "Agg") (i := n1) (b := .agg y op t gs f') (o := .mk (.agg y op t gs f) info) (fv_v h0) ⟨hf.1, i.2⟩
      exact ⟨app i.1 (one l.1), l.2⟩
    | top ys op ts gs f =>
      obtain ⟨la, f', n1, h1, rfl, rfl, rfl⟩ :=
        pull_aggL (mk := fun x => .top ys op ts gs x) (.inr ⟨⟨ys, op, ts, gs, fun _ => rfl⟩, rfl⟩) h
      have i := IH f n la f' n1 h1 hf.2
      have l := lift_v (p := "Top") (i := n1) (b := .top ys op ts gs f') (o := .mk (.top ys op ts gs f) info) (fv_v h0) ⟨hf.1, i.2⟩
      exact ⟨app i.1 (one l.1), l.2⟩
    | imp s f f2 =>
      obtain ⟨l1, g1, n1, l2, g2, h1, h2, rfl, rfl⟩ := pull_binary (mk := fun x y => .imp s x y) (.inr ⟨s, fun _ _ => rfl⟩) h
      have i1 := IH _ _ _ _ _ h1 hf.1; have i2 := IH _ _ _ _ _ h2 hf.2
      exact ⟨app i1.1 i2.1, mk' (f := .imp s g1 g2) ⟨i1.2, i2.2⟩⟩
    | «until» s itv f f2 =>
      obtain ⟨l1, g1, n1, l2, g2, h1, h2, rfl, rfl⟩ :=
        pull_binary (mk := fun x y => .until s itv x y) (.inl ⟨s, itv, fun _ _ => rfl⟩) h
      have i1 := IH _ _ _ _ _ h1 hf.1; have i2 := IH _ _ _ _ _ h2 hf.2
      exact ⟨app i1.1 i2.1, mk' (f := .until s itv g1 g2) ⟨i1.2, i2.2⟩⟩
    | since s itv f f2 =>
      obtain ⟨l1, g1, n1, l2, g2, n2, h1, h2, -, rfl, rfl, rfl⟩ := pull_since h
      have i1 := IH _ _ _ _ _ h1 hf.1; have i2 := IH _ _ _ _ _ h2 hf.2
      have l := lift_v (p := "Since") (i := n2) (xs := (fv g1).filter (fv g2).contains) (b := .since s itv g1 g2) (o := .mk (.since s itv f f2) info)
        (fun x hx => fv_v i1.2 x (List.mem_filter.1 hx).1) ⟨i1.2, i2.2⟩
      exact ⟨app (app i1.1 i2.1) (one l.1), l.2⟩
    | and s fs =>
      obtain ⟨fs', h1, rfl⟩ := pull_list (mk := fun s fs => .and s fs) (.inl fun _ _ => rfl) h
      exact ⟨(li h1 hf).1, mk' (f := .and s fs') (li h1 hf).2⟩
    | or s fs =>
      obtain ⟨fs', h1, rfl⟩ := pull_list (mk := fun s fs => .or s fs) (.inr fun _ _ => rfl) h
      exact ⟨(li h1 hf).1, mk' (f := .or s fs') (li h1 hf).2⟩
    | «exists» y f =>
      rcases pull_exists h with ⟨-, h'⟩ | ⟨-, lb, b', n1, h1, rfl, rfl, rfl⟩
      · exact IH f n lets g n' h' hf.2
      · have hne : (allExists (F.mk (.exists y f) info)).2 ≠ [] := by simp [allExists]
        have ex := all_ex _ h0
        have i := IH _ n lb b' n1 h1 (by
          rw [List.getLast!_eq_getLast?_getD, List.getLast?_eq_some_getLast hne]; exact ex.2 _ (List.getLast_mem hne))
        exact ⟨app i.1 (one ⟨args_v (fv_v h0), mk' (ofForm (back_v i.2 ex.1 _))⟩), mk' (tsv_vars (fv_v h0))⟩
    | «forall» x f =>
      rcases pull_forall h with ⟨-, h'⟩ | ⟨-, h'⟩
      · exact IH f n lets g n' h' hf.2
      · exact IH (forallForm x f) n lets g n' h' (fa_v hf.1 hf.2)
    | flet e ty vars a b =>
      obtain ⟨la, a', n1, h1, hc⟩ := pull_flet h
      have i1 := IH _ _ _ _ _ h1 hf.2.1
      rcases hc with ⟨-, lb, h2, rfl⟩ | ⟨-, -, -, -, -, -, -, b1, lb, hb1, h2, rfl⟩
      · have i2 := IH _ _ _ _ _ h2 hf.2.2
        exact ⟨app i1.1 fun d hd => (List.mem_cons.1 hd).elim (fun e => e ▸ ⟨hf.1, i1.2⟩) (i2.1 d), i2.2⟩
      · have i2 := IH _ _ _ _ _ h2 (su e _ i1.2 b hf.2.2 _ hb1)
        exact ⟨app i1.1 i2.1, i2.2⟩
end

/-! ### All of them -/

/-- **No variable of the front end's result has a name of the compiler**, if none of `f` has one. -/
theorem lformula_own {fx : Bool} {f : TyFormula} {evs : List String} {lf : LFormula TVar} (h : lformulaChecked fx false f evs = .ok lf) (hf : GF f) :
    GF lf.formula ∧ ∀ le ∈ lf.lets, GF le.body ∧ ∀ x ∈ le.args.map (·.1), G x := by
  obtain ⟨hc, hl, -, -⟩ := lformulaChecked_eq h
  obtain ⟨-, f2, f5, h2, -, -, -, -, -, h5, -, -, -, hpc⟩ := frontChecks_spec hc
  obtain ⟨-, -, -, -, -, lets, g, n', hF, hrun', -⟩ := pullChecks_spec hpc
  obtain ⟨hlets, hform⟩ := lformula_spec hl h2 h5 hrun'
  have a2 : HV f2 := convertVars_keep (gpn true f hf) h2
  have a4 : HV (dropDead false ((convertLets [] f2).run' [])) := dd _ [] (cl f2 [] [] a2)
  have a5 : HV f5 := ul true false _ [] (ap _ (cf [] _ a4)) (fun _ _ e => by cases e) _ h5
  have a6 : HV (fixIf fx (simpIf false (pushQ false f5))) := by
    have : HV (simpIf false (pushQ false f5)) := pi _ (pq _ _ qv_nil le_rfl a5)
    unfold fixIf; split
    · exact fs _ this
    · exact this
  have r := pull_v _ _ _ _ _ _ hF (il _ a6)
  rw [hlets, hform]
  refine ⟨strip _ r.2, fun le hle => ?_⟩
  obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hle
  exact ⟨(r.1 d hd).2, (r.1 d hd).1⟩

/-- The same for `"_h0"`. -/
theorem lformula_held {fx : Bool} {f : TyFormula} {evs : List String} {lf : LFormula TVar} (h : lformulaChecked fx false f evs = .ok lf) (hf : GF f) :
    (∀ x ∈ F.allVars lf.formula, x.1 ≠ "_h0") ∧ ∀ le ∈ lf.lets, (∀ x ∈ F.allVars le.body, x.1 ≠ "_h0") ∧ ∀ x ∈ le.args.map (·.1), x.1 ≠ "_h0" := by
  have key : ∀ {x : TVar}, G x → x.1 ≠ "_h0" := fun {x} h e => by
    have h : EF.ownVar x.1 = false := h
    rw [e] at h; exact absurd h (by decide)
  obtain ⟨h1, h2⟩ := lformula_own h hf
  exact ⟨fun x hx => key (h1 x hx), fun le hle => ⟨fun x hx => key ((h2 le hle).1 x hx), fun x hx => key ((h2 le hle).2 x hx)⟩⟩

#print axioms lformula_own
#print axioms lformula_held

end EnfflashVerified.OwnVars
