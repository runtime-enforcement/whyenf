/-
  **The first pass keeps scopes and constants** (F2, F3): `HV K X f`: every variable of `f` that isn't bound is in `X`, the parameters of each `LET` are different and are
  exactly the free variables of its formula, a use has as many arguments as the `LET` has parameters (`K`: the LETs in scope), and the constants are canonical. `simpFirst` and `mergeImps` keep it, so what `front` hands over (`Reads.front_ok`) holds after `firstPass`.
-/
import Proof.New.Typing.Reads
import Proof.New.TypeNames
import Proof.Front.First
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open Efc
namespace Scope
open Reads (CT CTs CF CFo CFs PX front_ok)
open EnfflashVerified.Passes (WL WLF WLL Params fv_nf)

section
variable {ν ι : Type} [VarLike ν]

mutual
def TV (X : String → Prop) : Efc.Term ν → Prop
  | .var x => X (VarLike.ident x)
  | .const d => Canon.dom d
  | .app _ ts => TVs X ts
def TVs (X : String → Prop) : List (Efc.Term ν) → Prop
  | [] => True
  | t :: ts => TV X t ∧ TVs X ts
end

/-- `X` and the variable `x`. -/
def add (X : String → Prop) (x : ν) : String → Prop := fun y => X y ∨ y = VarLike.ident x
/-- The parameters. -/
def pars (ps : List (ν × Option Ty)) : String → Prop := fun y => ∃ p ∈ ps, y = VarLike.ident p.1
def anyV : String → Prop := fun _ => True

mutual
def HV (K : List (String × ℕ)) (X : String → Prop) : F ν ι → Prop
  | .mk f _ => HVo K X f
def HVo (K : List (String × ℕ)) (X : String → Prop) : Form ν ι → Prop
  | .TT | .FF => True
  | .eqConst t d => TV X t ∧ Canon.dom d
  | .pred e ts => TVs X ts ∧ ∀ n, K.lookup e = some n → ts.length = n
  | .pred' .. | .flet' .. => False
  | .flet e _ ps f g => (((ps.map fun p => VarLike.ident p.1).Nodup ∧ ∀ p ∈ ps, ∃ x ∈ fv f, VarLike.ident x = VarLike.ident p.1) ∧ HV K (pars ps) f) ∧
      HV ((e, ps.length) :: K) X g
  | .agg s _ t ys f => (TV anyV t ∧ ∀ y ∈ s :: ys, X (VarLike.ident y)) ∧ HV K anyV f
  | .top ss _ ts ys f => (TVs anyV ts ∧ ∀ y ∈ ss ++ ys, X (VarLike.ident y)) ∧ HV K anyV f
  | .exists x f | .forall x f => HV K (add X x) f
  | .neg f | .prev _ f | .next _ f | .once _ f | .eventually _ f | .historically _ f | .always _ f | .type f _ | .label _ f => HV K X f
  | .and _ fs | .or _ fs => HVs K X fs
  | .imp _ f g | .since _ _ f g | .until _ _ f g => HV K X f ∧ HV K X g
def HVs (K : List (String × ℕ)) (X : String → Prop) : List (F ν ι) → Prop
  | [] => True
  | f :: fs => HV K X f ∧ HVs K X fs
end

def AllV (K : List (String × ℕ)) (X : String → Prop) (fs : List (F ν ι)) : Prop := ∀ f ∈ fs, HV K X f

/-- `HVo`, one step. -/
def Pt (K : List (String × ℕ)) (X : String → Prop) : Form ν ι → Prop
  | .TT | .FF => True
  | .eqConst t d => TV X t ∧ Canon.dom d
  | .pred e ts => TVs X ts ∧ ∀ n, K.lookup e = some n → ts.length = n
  | .pred' .. | .flet' .. => False
  | .flet e _ ps f g => (((ps.map fun p => VarLike.ident p.1).Nodup ∧ ∀ p ∈ ps, ∃ x ∈ fv f, VarLike.ident x = VarLike.ident p.1) ∧ HV K (pars ps) f) ∧
      HV ((e, ps.length) :: K) X g
  | .agg s _ t ys f => (TV anyV t ∧ ∀ y ∈ s :: ys, X (VarLike.ident y)) ∧ HV K anyV f
  | .top ss _ ts ys f => (TVs anyV ts ∧ ∀ y ∈ ss ++ ys, X (VarLike.ident y)) ∧ HV K anyV f
  | .exists x f | .forall x f => HV K (add X x) f
  | .neg f | .prev _ f | .next _ f | .once _ f | .eventually _ f | .historically _ f | .always _ f | .type f _ | .label _ f => HV K X f
  | .and _ fs | .or _ fs => AllV K X fs
  | .imp _ f g | .since _ _ f g | .until _ _ f g => HV K X f ∧ HV K X g

variable {K : List (String × ℕ)} {X : String → Prop}
theorem gl_nil : AllV K X ([] : List (F ν ι)) := fun _ h => nomatch h
theorem gl_cons {f : F ν ι} {fs : List (F ν ι)} : AllV K X (f :: fs) ↔ HV K X f ∧ AllV K X fs := by simp [AllV]
theorem gl_append {fs gs : List (F ν ι)} : AllV K X (fs ++ gs) ↔ AllV K X fs ∧ AllV K X gs := by
  simp only [AllV, List.mem_append, or_imp, forall_and]
theorem AllV.sub {fs gs : List (F ν ι)} (h : AllV K X fs) (hs : ∀ g ∈ gs, g ∈ fs) : AllV K X gs := fun g hg => h g (hs g hg)
theorem hvs : ∀ {fs : List (F ν ι)}, HVs K X fs ↔ AllV K X fs
  | [] => by simp [HVs, AllV]
  | f :: fs => by rw [gl_cons, HVs, hvs]
theorem gf_mk {f : Form ν ι} {i : ι} : HV K X (.mk f i) ↔ HVo K X f := by rw [HV]
theorem gf_form {f : F ν ι} : HVo K X f.form ↔ HV K X f := by cases f; exact gf_mk.symm
theorem gparts {f : Form ν ι} : HVo K X f ↔ Pt K X f := by cases f <;> simp only [HVo, Pt, hvs]
theorem un {f : Form ν ι} {i : ι} (h : HV K X (.mk f i)) : Pt K X f := gparts.1 (gf_mk.1 h)
theorem mk' {f : Form ν ι} {i : ι} (h : Pt K X f) : HV K X (.mk f i) := gf_mk.2 (gparts.2 h)
theorem unpr {f : F ν ι} (h : HV K X f) : HVo K X (unpr' f) := by
  unfold unpr'
  split
  · rename_i e ts g hg
    have := gf_form.2 h; rw [hg, gparts] at this; exact this.elim
  · exact gf_form.2 h
end

section
variable {ν ι : Type} [VarLike ν] [LawfulBEq ν] [BEq ι] {K : List (String × ℕ)} {X : String → Prop}

theorem dedup {fs : List (F ν ι)} (h : AllV K X fs) : AllV K X (stableDedup fs) := by
  unfold stableDedup
  have : ∀ (fs acc : List (F ν ι)), AllV K X fs → AllV K X acc → AllV K X (fs.foldl (fun acc f => if acc.contains f then acc else f :: acc) acc) := by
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
  exact (this fs [] h gl_nil).sub fun g hg => List.mem_reverse.1 hg

theorem subsumed {p : F ν ι → List (F ν ι)} {fs : List (F ν ι)} (h : AllV K X fs) : AllV K X (removeSubsumed p fs) := by
  intro g hg
  simp only [removeSubsumed, List.mem_filterMap] at hg
  obtain ⟨⟨f, i⟩, hf, he⟩ := hg
  split at he
  · cases he
  · cases he; exact h _ (List.fst_mem_of_mem_zipIdx hf)

theorem and_step {s : Side} {fs : List (F ν ι)} {f : F ν ι} (h : AllV K X fs) (hf : HV K X f) : AllV K X (andStep s fs f) := by
  have hu := unpr hf
  have h1 : AllV K X (fs ++ [f]) := gl_append.2 ⟨h, gl_cons.2 ⟨hf, gl_nil⟩⟩
  unfold andStep
  split
  · rename_i e; rw [e, gparts] at hu
    split
    · exact gl_append.2 ⟨h, hu⟩
    · exact h1
  · exact h
  · exact h1

theorem or_step {s : Side} {fs : List (F ν ι)} {f : F ν ι} (h : AllV K X fs) (hf : HV K X f) : AllV K X (orStep s fs f) := by
  have hu := unpr hf
  have h1 : AllV K X (fs ++ [f]) := gl_append.2 ⟨h, gl_cons.2 ⟨hf, gl_nil⟩⟩
  unfold orStep
  split
  · rename_i e; rw [e, gparts] at hu
    split
    · exact gl_append.2 ⟨h, hu⟩
    · exact h1
  · exact h
  · exact h1

theorem steps {st : List (F ν ι) → F ν ι → List (F ν ι)} (hst : ∀ fs f, AllV K X fs → HV K X f → AllV K X (st fs f)) :
    ∀ (l acc : List (F ν ι)), AllV K X l → AllV K X acc → AllV K X (l.foldl st acc)
  | [], _, _, h => h
  | f :: l, acc, hl, h => steps hst l _ (gl_cons.1 hl).2 (hst _ _ h (gl_cons.1 hl).1)

theorem finish_and {s : Side} {fs : List (F ν ι)} (h : AllV K X fs) : Pt K X (finishAnd s fs) := by
  unfold finishAnd
  split
  · trivial
  · split
    · trivial
    · exact gparts.1 (gf_form.2 (gl_cons.1 h).1)
    · exact h

theorem finish_or {s : Side} {fs : List (F ν ι)} (h : AllV K X fs) : Pt K X (finishOr s fs) := by
  unfold finishOr
  split
  · trivial
  · split
    · trivial
    · exact gparts.1 (gf_form.2 (gl_cons.1 h).1)
    · exact h

/-- `keepVars` keeps the free variables. -/
theorem keep_fv {f f' : F ν ι} {x} (hx : x ∈ fv f) : x ∈ fv (keepVars f f') := by
  unfold keepVars
  split
  · rename_i h
    rw [Bool.and_eq_true] at h
    exact List.contains_iff_mem.1 (List.all_eq_true.1 h.1 x hx)
  · exact hx

theorem keep_vars {f g : F ν ι} (hf : HV K X f) (hg : HV K X g) : HV K X (keepVars f g) := by
  unfold keepVars; split <;> assumption

/-- `keepPars` keeps the parameters `xs`. -/
theorem keep_par {xs : List String} {f f' : F ν ι} {x} (hx : x ∈ fv f) (hp : VarLike.ident x ∈ xs) : x ∈ fv (keepPars xs f f') := by
  unfold keepPars
  split
  · rename_i h
    have := List.all_eq_true.1 h x hx
    rw [Bool.or_eq_true, Bool.not_eq_true'] at this
    exact this.elim (fun h => absurd (List.contains_iff_mem.2 hp) (by rw [h]; exact Bool.false_ne_true)) List.contains_iff_mem.1
  · exact hx

theorem keep_pars {xs : List String} {f g : F ν ι} (hf : HV K X f) (hg : HV K X g) : HV K X (keepPars xs f g) := by
  unfold keepPars; split <;> assumption

mutual
/-- `acSimplify` keeps the scopes. -/
theorem gac {K : List (String × ℕ)} {X : String → Prop} : ∀ (f : F ν ι), HV K X f → HV K X (acSimplify f)
  | .mk f i, h => by rw [acSimplify, gf_mk, gparts]; exact acForm f (gparts.1 (gf_mk.1 h))
termination_by f => sizeOf f

theorem acForm {K : List (String × ℕ)} {X : String → Prop} : ∀ (f : Form ν ι), Pt K X f → Pt K X (acSimplifyCore f)
  | .TT, h | .FF, h | .eqConst .., h | .pred .., h => by simpa only [acSimplifyCore] using h
  | .pred' .., h | .flet' .., h => h.elim
  | .flet r e vs f g, h => by
    simp only [acSimplifyCore]
    exact ⟨⟨⟨h.1.1.1, fun p hp => let ⟨x, hx, e⟩ := h.1.1.2 p hp; ⟨x, keep_par hx (e ▸ List.mem_map_of_mem (f := fun p => VarLike.ident p.1) hp), e⟩⟩, keep_pars h.1.2 (gac f h.1.2)⟩, gac g h.2⟩
  | .agg s op x y f, h | .top s op x y f, h => by simp only [acSimplifyCore]; exact ⟨h.1, keep_vars h.2 (gac f h.2)⟩
  | .prev i f, h | .next i f, h => by simp only [acSimplifyCore]; exact gac f h
  | .neg (.mk (.neg g) i), h => by
    replace h : HV K X (.mk (.neg g) i) := h
    simp only [acSimplifyCore]; exact gparts.1 (gf_form.2 (gac g (gparts.1 (gf_mk.1 h))))
  | .neg f, h => by
    have h1 := gac f h
    rw [acSimplifyCore.eq_def]
    split <;> rename_i heq <;> cases heq
    · rename_i g j
      replace h : HV K X (.mk (.neg g) j) := h
      exact gparts.1 (gf_form.2 (gac g (gparts.1 (gf_mk.1 h))))
    · change Pt K X (match unpr' (acSimplify f) with | .TT => .FF | .FF => .TT | _ => .neg (acSimplify f))
      split <;> trivial
  | .exists _ f, h | .forall _ f, h | .type f _, h | .label _ f, h => by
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
    have u2 := gparts.1 (unpr h2)
    simp only [acSimplifyCore]
    repeat' split
    all_goals first | trivial | exact u2 | exact h1 | exact h2 | exact ⟨h1, h2⟩ | exact gparts.1 (gf_form.2 h2)
  | .and s fs, h => by
    simp only [acSimplifyCore]
    exact finish_and (subsumed (dedup (steps (fun _ _ => and_step) _ _ (acL fs h) gl_nil)))
  | .or s fs, h => by
    simp only [acSimplifyCore]
    exact finish_or (subsumed (dedup (steps (fun _ _ => or_step) _ _ (acL fs h) gl_nil)))
termination_by f => sizeOf f

theorem acL {K : List (String × ℕ)} {X : String → Prop} : ∀ (fs : List (F ν ι)), AllV K X fs → AllV K X (acSimplifyList fs)
  | [], _ => by simp only [acSimplifyList]; exact gl_nil
  | f :: fs, h => by
    simp only [acSimplifyList]; rw [gl_cons] at h ⊢; exact ⟨gac f h.1, acL fs h.2⟩
termination_by fs => sizeOf fs
end

end

section
variable {ν μ : Type} [VarLike ν] [VarLike μ]

mutual
theorem tv {X : String → Prop} (r : ν → μ) (hr : ∀ x, VarLike.ident (r x) = VarLike.ident x) : ∀ t : Efc.Term ν, TV X t → TV X (Term.mapV r t)
  | .var x, h => by rw [Term.mapV, TV, hr]; rw [TV] at h; exact h
  | .const _, h => by rw [Term.mapV, TV]; rw [TV] at h; exact h
  | .app _ ts, h => by rw [Term.mapV, TV]; rw [TV] at h; exact tvs r hr ts h
theorem tvs {X : String → Prop} (r : ν → μ) (hr : ∀ x, VarLike.ident (r x) = VarLike.ident x) : ∀ ts : List (Efc.Term ν), TVs X ts → TVs X (Term.mapVList r ts)
  | [], _ => by rw [Term.mapVList, TVs]; trivial
  | t :: ts, h => by rw [Term.mapVList, TVs]; rw [TVs] at h; exact ⟨tv r hr t h.1, tvs r hr ts h.2⟩
end

theorem pars_map (r : ν → μ) (hr : ∀ x, VarLike.ident (r x) = VarLike.ident x) (ps : List (ν × Option Ty)) :
    pars (ps.map fun (x, t) => (r x, t)) = pars ps := by
  funext y; simp only [pars, List.mem_map, eq_iff_iff]
  constructor
  · rintro ⟨_, ⟨p, hp, rfl⟩, e⟩; exact ⟨p, hp, e.trans (hr _)⟩
  · rintro ⟨p, hp, e⟩; exact ⟨_, ⟨p, hp, rfl⟩, e.trans (hr _).symm⟩

theorem add_map {X : String → Prop} (r : ν → μ) (hr : ∀ x, VarLike.ident (r x) = VarLike.ident x) (x : ν) : add X (r x) = add X x := by
  funext y; simp only [add, hr]

theorem mapVList_len (r : ν → μ) : ∀ ts : List (Efc.Term ν), (Term.mapVList r ts).length = ts.length
  | [] => rfl
  | _ :: ts => by rw [Term.mapVList, List.length_cons, List.length_cons, mapVList_len r ts]

mutual
theorem mv {K : List (String × ℕ)} {X : String → Prop} (r : ν → μ) (hr : ∀ x, VarLike.ident (r x) = VarLike.ident x)
    (hn : ∀ (f : F ν Unit), ∀ x ∈ fv f, ∃ y ∈ fv (F.mapV r f), VarLike.ident y = VarLike.ident x) : ∀ f : F ν Unit, HV K X f → HV K X (F.mapV r f)
  | .mk f _, h => by rw [F.mapV]; exact mk' (mvF r hr hn f (un h))
theorem mvF {K : List (String × ℕ)} {X : String → Prop} (r : ν → μ) (hr : ∀ x, VarLike.ident (r x) = VarLike.ident x)
    (hn : ∀ (f : F ν Unit), ∀ x ∈ fv f, ∃ y ∈ fv (F.mapV r f), VarLike.ident y = VarLike.ident x) : ∀ f : Form ν Unit, Pt K X f → Pt K X (Form.mapV r f)
  | .TT, _ | .FF, _ => trivial
  | .eqConst t _, h => ⟨tv r hr t h.1, h.2⟩
  | .pred _ ts, h => ⟨tvs r hr ts h.1, fun n hn => (mapVList_len r ts).trans (h.2 n hn)⟩
  | .pred' .., h | .flet' .., h => h.elim
  | .flet e _ ps f g, h => by
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · have e : ((ps.map fun (x, t) => (r x, t)).map fun p => VarLike.ident p.1) = ps.map fun p => VarLike.ident p.1 := by
        rw [List.map_map]; exact List.map_congr_left fun p _ => hr p.1
      rw [e]; exact h.1.1.1
    · intro q hq
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hq
      obtain ⟨x, hx, e⟩ := h.1.1.2 p hp
      obtain ⟨y, hy, e'⟩ := hn f x hx
      exact ⟨y, hy, e'.trans (e.trans (hr _).symm)⟩
    · rw [pars_map r hr]; exact mv r hr hn f h.1.2
    · have := mv r hr hn g h.2
      rwa [← List.length_map (f := fun (x, t) => (r x, t))] at this
  | .agg s _ t ys f, h => ⟨⟨tv r hr t h.1.1, fun y hy => by
      rw [← List.map_cons, List.mem_map] at hy; obtain ⟨z, hz, rfl⟩ := hy; rw [hr]; exact h.1.2 z hz⟩, mv r hr hn f h.2⟩
  | .top ss _ ts ys f, h => ⟨⟨tvs r hr ts h.1.1, fun y hy => by
      rw [← List.map_append, List.mem_map] at hy; obtain ⟨z, hz, rfl⟩ := hy; rw [hr]; exact h.1.2 z hz⟩, mv r hr hn f h.2⟩
  | .exists x f, h | .forall x f, h => by
    change HV K (add X (r x)) _; rw [add_map r hr]; exact mv r hr hn f h
  | .neg f, h | .prev _ f, h | .next _ f, h
  | .once _ f, h | .eventually _ f, h | .historically _ f, h | .always _ f, h | .type f _, h | .label _ f, h => mv r hr hn f h
  | .and _ fs, h | .or _ fs, h => mvL r hr hn fs h
  | .imp _ f g, h | .since _ _ f g, h | .until _ _ f g, h => ⟨mv r hr hn f h.1, mv r hr hn g h.2⟩
theorem mvL {K : List (String × ℕ)} {X : String → Prop} (r : ν → μ) (hr : ∀ x, VarLike.ident (r x) = VarLike.ident x)
    (hn : ∀ (f : F ν Unit), ∀ x ∈ fv f, ∃ y ∈ fv (F.mapV r f), VarLike.ident y = VarLike.ident x) : ∀ fs : List (F ν Unit), AllV K X fs → AllV K X (F.mapVList r fs)
  | [], _ => gl_nil
  | f :: fs, h => by rw [gl_cons] at h; exact gl_cons.2 ⟨mv r hr hn f h.1, mvL r hr hn fs h.2⟩
end
end

section
variable {ν : Type} [VarLike ν] {K : List (String × ℕ)} {X : String → Prop}

theorem alts_names {f : G ν} (h : HV K X f) : AllV K X (alts f) := by
  unfold alts
  split
  · have h := un h
    exact gl_cons.2 ⟨mk' (show HV K X _ from h.1), gl_cons.2 ⟨h.2, gl_nil⟩⟩
  · exact un h
  · exact gl_cons.2 ⟨h, gl_nil⟩

theorem mergeImp_names {f g : G ν} (hf : HV K X f) (hg : HV K X g) : Pt K X (mergeImp f g) := by
  have h := alts_names hg
  unfold mergeImp
  split
  · rename_i e; rw [e] at h; exact gl_cons.2 ⟨mk' (show HV K X _ from hf), h⟩
  · exact ⟨hf, hg⟩

theorem negAlts_names {f : G ν} (h : HV K X f) : AllV K X (negAlts f) := by
  unfold negAlts
  split
  · exact alts_names (un h)
  · exact gl_cons.2 ⟨mk' (show HV K X _ from h), gl_nil⟩

theorem flat {k : G ν → List (G ν)} (hk : ∀ f, HV K X f → AllV K X (k f)) {fs : List (G ν)} (h : AllV K X fs) :
    AllV K X (fs.flatMap k) := fun g hg => by
  obtain ⟨f, hf, hg⟩ := List.mem_flatMap.1 hg; exact hk f (h f hf) g hg

theorem mergeNeg_names {f : G ν} (h : HV K X f) : Pt K X (mergeNeg f) := by
  unfold mergeNeg
  split
  · split
    · exact flat (fun _ => negAlts_names) (un h)
    · exact h
  · exact h

theorem addEq_names {t : Efc.Term String} {c} (h : Pt K X (.eqConst t c : Form String Unit)) : Pt K X (addEq t c : Form String Unit) := by
  unfold addEq
  split
  all_goals first
    | exact h
    | (refine gl_cons.2 ⟨mk' ⟨?_, ?_⟩, gl_cons.2 ⟨mk' h, gl_nil⟩⟩
       · have := h.1; simp only [TV, TVs] at this ⊢; tauto
       · trivial)

/-! `mergeImps` loses no free variable. -/

theorem mU {a b : List String} {x} : x ∈ setUnion a b ↔ x ∈ a ∨ x ∈ b := EnfflashVerified.Front.mem_setUnion ..
theorem mS {a : List String} {x} : x ∈ setOfList a ↔ x ∈ a := EnfflashVerified.Front.mem_setOfList ..
theorem mfs {x} : ∀ {fs : List (G String)}, x ∈ fvs fs ↔ ∃ f ∈ fs, x ∈ fv f
  | [] => by simp [fvs]
  | f :: fs => by simp [fvs, mfs (fs := fs)]
theorem fmk {f : Form String Unit} {u : Unit} : fv (.mk f u) = fvForm f := by rw [fv]

theorem alts_fv {f : G String} {x} (h : x ∈ fv f) : ∃ g ∈ alts f, x ∈ fv g := by
  unfold alts
  split
  · rw [fmk, fvForm, mU] at h
    rcases h with h | h
    · exact ⟨_, .head _, by rw [fmk, fvForm]; exact h⟩
    · exact ⟨_, .tail _ (.head _), h⟩
  · rw [fmk, fvForm, mS] at h; exact mfs.1 h
  · exact ⟨f, .head _, h⟩
theorem mergeImp_fv {g k : G String} {x} (h : x ∈ fv g ∨ x ∈ fv k) : x ∈ fvForm (mergeImp g k) := by
  unfold mergeImp
  split
  · rename_i e
    rw [fvForm, mS]
    rcases h with h | h
    · exact mfs.2 ⟨_, .head _, by rw [fmk, fvForm]; exact h⟩
    · obtain ⟨a, ha, hx⟩ := alts_fv h; rw [e] at ha; exact mfs.2 ⟨a, .tail _ ha, hx⟩
  · rw [fvForm, mU]; exact h
theorem negAlts_fv {f : G String} {x} (h : x ∈ fv f) : ∃ g ∈ negAlts f, x ∈ fv g := by
  unfold negAlts
  split
  · rw [fmk, fvForm] at h; exact alts_fv h
  · exact ⟨_, .head _, by rw [fmk, fvForm]; exact h⟩
theorem mergeNeg_fv {f : G String} {x} (h : x ∈ fv f) : x ∈ fvForm (mergeNeg f) := by
  unfold mergeNeg
  split
  · split
    · rw [fmk, fvForm, mS] at h
      obtain ⟨a, ha, hx⟩ := mfs.1 h
      obtain ⟨b, hb, hx⟩ := negAlts_fv hx
      rw [fvForm, mS]; exact mfs.2 ⟨b, List.mem_flatMap.2 ⟨a, ha, hb⟩, hx⟩
    · rw [fvForm]; exact h
  · rw [fvForm]; exact h
theorem addEq_fv {t : Efc.Term String} {c x} (h : x ∈ fvForm (.eqConst t c : Form String Unit)) : x ∈ fvForm (addEq t c : Form String Unit) := by
  unfold addEq
  split
  all_goals first
    | exact h
    | (rw [fvForm, mS]; exact mfs.2 ⟨_, .tail _ (.head _), by rw [fmk]; exact h⟩)

mutual
theorem mi_fv {x} : ∀ f : G String, x ∈ fv f → x ∈ fv (mergeImps f)
  | .mk f u, h => by rw [mergeImps, fmk]; rw [fmk] at h; exact miF_fv f h
theorem miF_fv {x} : ∀ f : Form String Unit, x ∈ fvForm f → x ∈ fvForm (mergeImpsF f)
  | .TT, h | .FF, h | .pred .., h | .pred' .., h | .flet' .., h => by simpa only [mergeImpsF] using h
  | .eqConst .., h => by simp only [mergeImpsF]; exact addEq_fv h
  | .imp .N g k, h => by
    simp only [mergeImpsF]; rw [fvForm, mU] at h; exact mergeImp_fv (h.imp (mi_fv g) (mi_fv k))
  | .imp .L g k, h | .imp .R g k, h | .imp .LR g k, h | .since _ _ g k, h | .until _ _ g k, h => by
    simp only [mergeImpsF]; rw [fvForm, mU] at h ⊢; exact h.imp (mi_fv g) (mi_fv k)
  | .flet _ _ _ g k, h => by simp only [mergeImpsF]; rw [fvForm] at h ⊢; exact mi_fv k h
  | .neg g, h => by simp only [mergeImpsF]; rw [fvForm] at h; exact mergeNeg_fv (mi_fv g h)
  | .and _ fs, h | .or .L fs, h | .or .R fs, h | .or .LR fs, h => by
    simp only [mergeImpsF]; rw [fvForm, mS] at h ⊢; exact miL_fv fs h
  | .or .N fs, h => by
    simp only [mergeImpsF]; rw [fvForm, mS] at h ⊢
    obtain ⟨a, ha, hx⟩ := mfs.1 (miL_fv fs h)
    obtain ⟨b, hb, hx⟩ := alts_fv hx
    exact mfs.2 ⟨b, List.mem_flatMap.2 ⟨a, ha, hb⟩, hx⟩
  | .agg _ _ _ _ g, h | .top _ _ _ _ g, h => by simp only [mergeImpsF]; rw [fvForm] at h ⊢; exact h
  | .exists _ g, h | .forall _ g, h => by
    simp only [mergeImpsF]; rw [fvForm, List.mem_filter] at h ⊢; exact ⟨mi_fv g h.1, h.2⟩
  | .prev _ g, h | .next _ g, h
  | .once _ g, h | .eventually _ g, h | .historically _ g, h | .always _ g, h | .type g _, h | .label _ g, h => by
    simp only [mergeImpsF]; rw [fvForm] at h ⊢; exact mi_fv g h
theorem miL_fv {x} : ∀ fs : List (G String), x ∈ fvs fs → x ∈ fvs (mergeImpsL fs)
  | [], h => by rw [mergeImpsL]; exact h
  | f :: fs, h => by rw [mergeImpsL]; rw [fvs, List.mem_append] at h ⊢; exact h.imp (mi_fv f) (miL_fv fs)
end
mutual
theorem mi {K : List (String × ℕ)} {X : String → Prop} : ∀ f : G String, HV K X f → HV K X (mergeImps f)
  | .mk f u, h => by rw [mergeImps]; exact mk' (miF f (un h))
theorem miF {K : List (String × ℕ)} {X : String → Prop} : ∀ f : Form String Unit, Pt K X f → Pt K X (mergeImpsF f)
  | .TT, h | .FF, h | .pred .., h => by simpa only [mergeImpsF] using h
  | .pred' .., h | .flet' .., h => h.elim
  | .eqConst .., h => by simp only [mergeImpsF]; exact addEq_names h
  | .imp .N g k, h => by simp only [mergeImpsF]; exact mergeImp_names (mi g h.1) (mi k h.2)
  | .imp .L g k, h | .imp .R g k, h | .imp .LR g k, h | .since _ _ g k, h | .until _ _ g k, h => by
    simp only [mergeImpsF]; exact ⟨mi g h.1, mi k h.2⟩
  | .flet _ _ _ g k, h => by
    simp only [mergeImpsF]
    exact ⟨⟨⟨h.1.1.1, fun p hp => let ⟨x, hx, e⟩ := h.1.1.2 p hp; ⟨x, mi_fv g hx, e⟩⟩, mi g h.1.2⟩, mi k h.2⟩
  | .neg g, h => by simp only [mergeImpsF]; exact mergeNeg_names (mi g h)
  | .and _ fs, h | .or .L fs, h | .or .R fs, h | .or .LR fs, h => by simp only [mergeImpsF]; exact miL fs h
  | .or .N fs, h => by simp only [mergeImpsF]; exact flat (fun _ => alts_names) (miL fs h)
  | .agg _ _ _ _ g, h | .top _ _ _ _ g, h => by simp only [mergeImpsF]; exact ⟨h.1, mi g h.2⟩
  | .exists _ g, h | .forall _ g, h | .prev _ g, h | .next _ g, h
  | .once _ g, h | .eventually _ g, h | .historically _ g, h | .always _ g, h | .type g _, h | .label _ g, h => by
    simp only [mergeImpsF]; exact mi g h
theorem miL {K : List (String × ℕ)} {X : String → Prop} : ∀ fs : List (G String), AllV K X fs → AllV K X (mergeImpsL fs)
  | [], _ => by rw [mergeImpsL]; exact gl_nil
  | f :: fs, h => by rw [mergeImpsL]; rw [gl_cons] at h ⊢; exact ⟨mi f h.1, miL fs h.2⟩
end
end

theorem firstPass_scope {K : List (String × ℕ)} {X : String → Prop} (m : Bool) {f : Formula} (h : HV K X f) : HV K X (firstPass m f) := by
  have s : ∀ g : Formula, HV K X g → HV K X (simpFirst g) := fun g hg => by
    unfold simpFirst; dsimp only; split
    · refine mv Prod.fst (fun _ => rfl) (fun f x hx => ⟨x.1, (fv_nf f x.1).2 ⟨x, hx, rfl⟩, rfl⟩) _
        (gac _ (mv (fun x : String => ((x, Ty.int) : TVar)) (fun _ => rfl) (fun f x hx => ?_) _ hg))
      have := (fv_nf (F.mapV (fun x => (x, Ty.int)) f) x).1 (by
        rw [show F.mapV VarLike.ident (F.mapV (fun x => (x, Ty.int)) f) = f from EnfflashVerified.Front.formula_untyped f]; exact hx)
      exact this
    · exact hg
  unfold firstPass; dsimp only
  apply s; split
  · exact mi f h
  · exact h

/-! ### `HV` is `CF`, `WL` and the free variables -/

mutual
theorem t_iff {X : String → Prop} : ∀ t : Efc.Term String, TV X t ↔ CT t ∧ ∀ x ∈ Term.fvList [t], X x
  | .var x => by simp [TV, CT, Term.fvList]; rfl
  | .const d => by simp [TV, CT, Term.fvList]
  | .app f ts => by rw [TV, CT, ts_iff ts]; simp [Term.fvList]
theorem ts_iff {X : String → Prop} : ∀ ts : List (Efc.Term String), TVs X ts ↔ CTs ts ∧ ∀ x ∈ Term.fvList ts, X x
  | [] => by simp [TVs, CTs, Term.fvList]
  | t :: ts => by
    rw [TVs, CTs, t_iff t, ts_iff ts, EnfflashVerified.Front.fvList_cons t ts]
    simp only [List.mem_append, or_imp, forall_and]; tauto
end

open EnfflashVerified.Front (mem_setOfList mem_setUnion)

mutual
theorem hv_iff {K : List (String × ℕ)} {X : String → Prop} : ∀ f : F String Unit, HV K X f ↔ CF f ∧ WL K f ∧ ∀ x ∈ fv f, X x
  | .mk f _ => by rw [HV, CF, WL, fv]; exact hvo_iff f
theorem hvo_iff {K : List (String × ℕ)} {X : String → Prop} : ∀ f : Form String Unit, HVo K X f ↔ CFo f ∧ WLF K f ∧ ∀ x ∈ fvForm f, X x
  | .TT | .FF => by simp [HVo, CFo, WLF, fvForm]
  | .eqConst t d => by simp only [HVo, CFo, WLF, fvForm, t_iff t, mem_setOfList]; tauto
  | .pred _ ts => by simp only [HVo, CFo, WLF, fvForm, ts_iff ts, mem_setOfList]; tauto
  | .pred' _ ts f => by simp only [HVo, WLF]; tauto
  | .flet' _ _ ps f g => by simp only [HVo, WLF]; tauto
  | .flet e _ ps f g => by
    have e1 : ∀ x, pars ps x ↔ x ∈ ps.map (·.1) := fun x => by
      simp only [pars, List.mem_map]
      exact ⟨fun ⟨p, h, e⟩ => ⟨p, h, e.symm⟩, fun ⟨p, h, e⟩ => ⟨p, h, e.symm⟩⟩
    have e2 : (ps.map fun p => VarLike.ident p.1) = ps.map (·.1) := rfl
    have e3 : (∀ p ∈ ps, ∃ x ∈ fv f, VarLike.ident x = VarLike.ident p.1) ↔ ∀ x ∈ ps.map (·.1), x ∈ fv f := by
      constructor
      · rintro h x hx
        obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
        obtain ⟨y, hy, e⟩ := h p hp
        exact (show y = p.1 from e) ▸ hy
      · exact fun h p hp => ⟨p.1, h _ (List.mem_map_of_mem hp), rfl⟩
    simp only [HVo, CFo, WLF, fvForm, Params, hv_iff f, hv_iff g, e1, e2, e3]
    constructor
    · rintro ⟨⟨⟨a, b⟩, c, d, e⟩, u, v, w⟩; exact ⟨⟨c, u⟩, ⟨⟨fun x => ⟨e x, b x⟩, a⟩, d, v⟩, w⟩
    · rintro ⟨⟨c, u⟩, ⟨⟨h, a⟩, d, v⟩, w⟩; exact ⟨⟨⟨a, fun x hx => (h x).2 hx⟩, c, d, fun x hx => (h x).1 hx⟩, u, v, w⟩
  | .agg s _ t ys f => by
    simp only [HVo, CFo, WLF, fvForm, t_iff t, hv_iff f, mem_setOfList, anyV, implies_true, and_true]
    change (_ ∧ ∀ y ∈ s :: ys, X y) ∧ _ ↔ _; tauto
  | .top ss _ ts ys f => by
    simp only [HVo, CFo, WLF, fvForm, ts_iff ts, hv_iff f, mem_setOfList, anyV, implies_true, and_true]
    change (_ ∧ ∀ y ∈ ss ++ ys, X y) ∧ _ ↔ _; tauto
  | .exists x f | .forall x f => by
    simp only [HVo, CFo, WLF, fvForm, hv_iff f, List.mem_filter]
    have : (∀ y ∈ fv f, add X x y) ↔ ∀ y, y ∈ fv f ∧ (VarLike.ident y != VarLike.ident x) = true → X y := by
      constructor
      · rintro h y ⟨hy, hn⟩
        exact (h y hy).resolve_right fun e => by
          have e : VarLike.ident y = VarLike.ident x := e
          rw [e] at hn; simp at hn
      · intro h y hy
        by_cases e : y = x
        · exact .inr e
        · exact .inl (h y ⟨hy, by change (y != x) = true; simpa using e⟩)
    rw [this]
  | .neg f | .prev _ f | .next _ f | .once _ f | .eventually _ f | .historically _ f | .always _ f | .type f _ | .label _ f => by
    rw [HVo, CFo, WLF, fvForm]; exact hv_iff f
  | .and _ fs | .or _ fs => by simp only [HVo, CFo, WLF, fvForm, mem_setOfList]; exact hvs_iff fs
  | .imp _ f g | .since _ _ f g | .until _ _ f g => by
    simp only [HVo, CFo, WLF, fvForm, hv_iff f, hv_iff g, mem_setUnion, or_imp, forall_and]; tauto
theorem hvs_iff {K : List (String × ℕ)} {X : String → Prop} : ∀ fs : List (F String Unit), HVs K X fs ↔ CFs fs ∧ WLL K fs ∧ ∀ x ∈ fvs fs, X x
  | [] => by simp [HVs, CFs, WLL, fvs]
  | f :: fs => by
    simp only [HVs, CFs, WLL, fvs, hv_iff f, hvs_iff fs, List.mem_append, or_imp, forall_and]; tauto
end

/-- **F2 and F3**: what the first pass hands on, for a closed policy whose LETs have exactly their free variables as parameters, and as many arguments. -/
theorem first_ok {sg : EnfflashVerified.Sig} {φ : EnfflashVerified.MFOTL} {s f} (m : Bool) (h : Efc.Pol.front sg φ = .ok (s, f)) (hc : φ.fv = ∅) (hp : PX [] φ) :
    CF (firstPass m f) ∧ fv (firstPass m f) = [] ∧ WL [] (firstPass m f) := by
  obtain ⟨a, b, c⟩ := front_ok h hc hp
  have := (hv_iff _).1 (firstPass_scope m ((hv_iff (X := fun _ => False) f).2 ⟨a, c, by rw [b]; simp⟩))
  exact ⟨this.1, List.eq_nil_iff_forall_not_mem.2 this.2.2, this.2.1⟩
end Scope
