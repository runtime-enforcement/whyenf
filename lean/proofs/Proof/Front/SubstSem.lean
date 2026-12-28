/-
  **Substituting variables and constants for variables** (`subst`, as `unrollLet` instantiates a
  let at a use): on a formula without aggregation or let, `subst m g` at `v` means `g` at a
  valuation `v'` that gives each variable the value under `v` of what `m` puts for it
  (`sub_sat`), when no variable that `g` binds occurs in what `m` puts.
-/
import Proof.Front.Inline

namespace EnfflashVerified.Front
open Draft (Vocabulary Term Formula Str Interval)
open Logic Efc

set_option linter.unusedSectionVars false

variable {V : Type} {S : EnfflashCore.Sem V} {ν : Type} [VarLike ν] [LawfulBEq ν] {N : Names ν V}

/-! ### `VMap.remove` and the keys of `substOf` -/

section
variable {α : Type}

theorem find_remove (m : VMap ν α) (k y : ν) :
    (m.remove k).find y = if (k == y) = true then none else m.find y := by
  simp only [VMap.remove, VMap.find]
  induction m with
  | nil => simp
  | cons p m ih =>
    by_cases hp : p.1 = k
    · have : (p.1 != k) = false := by simp [hp]
      rw [List.filter_cons, if_neg (by simp [this]), ih]
      by_cases hk : (k == y) = true
      · simp [hk]
      · have hk' : k ≠ y := fun e => hk (by simp [e])
        have : (p.1 == y) = false := by simp [hp, hk']
        simp [hk, List.find?_cons, this]
    · have : (p.1 != k) = true := by simp [hp]
      rw [List.filter_cons, if_pos this, List.find?_cons, List.find?_cons]
      by_cases hpy : (p.1 == y) = true
      · have hpy' : p.1 = y := by simpa using hpy
        have hk : (k == y) = false := by simp; exact fun e => hp (hpy'.trans e.symm)
        simp [hpy, hk]
      · simp only [hpy]; exact ih

theorem ofList_none : ∀ (kvs : List (ν × α)) (m1 m : VMap ν α), kvs.foldlM olStep m1 = .ok m →
    ∀ k, (∀ p ∈ kvs, p.1 ≠ k) → m.find k = m1.find k
  | [], m1, m, h, k, _ => by
    simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at h; subst h; rfl
  | q :: kvs, m1, m, h, k, hk => by
    simp only [List.foldlM_cons, bind, Except.bind, olStep] at h
    by_cases hq : (m1.find q.1).isSome = true
    · simp [hq] at h
    · simp only [hq, Bool.false_eq_true, if_false] at h
      rw [ofList_none kvs _ m h k (fun p hp => hk p (List.mem_cons_of_mem _ hp)), find_set']
      have : (q.1 == k) = false := by simpa using hk q (List.mem_cons_self ..)
      simp [this]
end

theorem substOf_none {xs : List ν} {ts : List (Efc.Term ν)} {m : VMap ν (Efc.Term ν)}
    (h : substOf xs ts = .ok m) {y : ν} (hy : y ∉ xs) : m.find y = none := by
  simp only [substOf, zipExn, bind, Except.bind] at h
  by_cases hl : (xs.length == ts.length) = true
  · simp only [hl, if_true] at h
    rw [ofList_none (xs.zip ts) [] m (by simp only [VMap.ofListExn] at h; exact h) y
      (fun p hp he => hy (he ▸ (List.of_mem_zip hp).1))]
    rfl
  · simp [hl] at h

theorem substOf_val {xs : List ν} {ts : List (Efc.Term ν)} {m : VMap ν (Efc.Term ν)}
    (h : substOf xs ts = .ok m) {y : ν} {t : Efc.Term ν} (hyt : m.find y = some t) : y ∈ xs ∧ t ∈ ts := by
  obtain ⟨hl, -, hf⟩ := substOf_spec h
  by_cases hy : y ∈ xs
  · obtain ⟨t', ht'⟩ := mem_zip_left hy hl
    have := hf _ ht'
    rw [hyt] at this; cases this
    exact ⟨hy, (List.of_mem_zip ht').2⟩
  · rw [substOf_none h hy] at hyt; cases hyt

/-! ### Pointwise agreement of two formulas at two valuations -/

section PW
variable {Voc : Vocabulary} {σ : Str Voc} {v v' : Voc.𝕍 → Voc.𝔻}

/-- `A` at `v` means `B` at `v'`, at every time point of `σ`. -/
def PW (σ : Str Voc) (v v' : Voc.𝕍 → Voc.𝔻) (A B : UFormula Voc) : Prop := ∀ i, A.sat σ v i ↔ B.sat σ v' i

theorem pw_top : PW σ v v' (.top : UFormula Voc) .top := fun _ => Iff.rfl

theorem pw_neg {A B : UFormula Voc} (h : PW σ v v' A B) : PW σ v v' (.neg A) (.neg B) := fun i => by
  simp only [Formula.sat, h i]

theorem pw_and {A B C D : UFormula Voc} (h : PW σ v v' A B) (h' : PW σ v v' C D) :
    PW σ v v' (.and A C) (.and B D) := fun i => by simp only [Formula.sat, h i, h' i]

theorem pw_next (I : Draft.Interval) {A B : UFormula Voc} (h : PW σ v v' A B) : PW σ v v' (.next I A) (.next I B) :=
  fun i => by simp only [Formula.sat, h (i + 1)]

theorem pw_prev (I : Draft.Interval) {A B : UFormula Voc} (h : PW σ v v' A B) : PW σ v v' (.prev I A) (.prev I B) :=
  fun i => by simp only [Formula.sat, h (i - 1)]

theorem pw_since (I : Draft.Interval) {A B C D : UFormula Voc} (h : PW σ v v' A B) (h' : PW σ v v' C D) :
    PW σ v v' (.since I A C) (.since I B D) := fun i => by
  simp only [PW] at h h'; simp only [Formula.sat, h, h']

theorem pw_until (I : Draft.Interval) {A B C D : UFormula Voc} (h : PW σ v v' A B) (h' : PW σ v v' C D) :
    PW σ v v' (.«until» I A C) (.«until» I B D) := fun i => by
  simp only [PW] at h h'; simp only [Formula.sat, h, h']

theorem pw_conjU : ∀ {As Bs : List (UFormula Voc)}, List.Forall₂ (PW σ v v') As Bs → PW σ v v' (conjU As) (conjU Bs)
  | [], [], _ => pw_top
  | [_], [_], .cons h .nil => h
  | _ :: _ :: _, _ :: _ :: _, .cons h hs => pw_and h (pw_conjU hs)
  | [_], _ :: _ :: _, .cons _ h => by cases h
  | _ :: _ :: _, [_], .cons _ h => by cases h

theorem pw_disjU : ∀ {As Bs : List (UFormula Voc)}, List.Forall₂ (PW σ v v') As Bs → PW σ v v' (disjU As) (disjU Bs)
  | [], [], _ => pw_neg pw_top
  | [_], [_], .cons h .nil => h
  | _ :: _ :: _, _ :: _ :: _, .cons h hs => pw_neg (pw_and (pw_neg h) (pw_neg (pw_disjU hs)))
  | [_], _ :: _ :: _, .cons _ h => by cases h
  | _ :: _ :: _, [_], .cons _ h => by cases h
end PW

/-! ### Terms -/

/-- At each variable of `Y`, `v` gives what `m` puts for it the value `v'` gives the variable. -/
def Ag (N : Names ν V) (m : VMap ν (Efc.Term ν)) (Y : Set ν) (v v' : S.voc.𝕍 → S.voc.𝔻) : Prop :=
  ∀ y ∈ Y, Draft.Term.eval S.voc v (term (S := S) N ((Efc.Term.var y).subst m)) = v' (N.var y)

section
variable {m : VMap ν (Efc.Term ν)} {Y : Set ν} {v v' : S.voc.𝕍 → S.voc.𝔻}

mutual
theorem term_sub (hag : Ag N m Y v v') : ∀ (u : Efc.Term ν), (∀ y ∈ Term.fvList [u], y ∈ Y) →
    Draft.Term.eval S.voc v (term (S := S) N (u.subst m)) = Draft.Term.eval S.voc v' (term (S := S) N u)
  | .var y, h => by
    rw [hag y (h y (by simp [Term.fvList]))]; simp only [term, Draft.Term.eval]
  | .const c, _ => by simp [Efc.Term.subst, term, Draft.Term.eval]
  | .app f us, h => by
    simp only [Efc.Term.subst, term, Draft.Term.eval]
    rw [terms_sub hag us (fun y hy => h y (by simpa [Term.fvList] using hy))]

theorem terms_sub (hag : Ag N m Y v v') : ∀ (us : List (Efc.Term ν)), (∀ y ∈ Term.fvList us, y ∈ Y) →
    (terms (S := S) N (us.map (·.subst m))).map (Draft.Term.eval S.voc v) = (terms (S := S) N us).map (Draft.Term.eval S.voc v')
  | [], _ => rfl
  | u :: us, h => by
    rw [List.map_cons, terms_cons, terms_cons]
    simp only [List.map_cons]
    rw [term_sub hag u (fun y hy => h y (by rw [fvList_cons]; exact List.mem_append_left _ hy)),
      terms_sub hag us (fun y hy => h y (by rw [fvList_cons]; exact List.mem_append_right _ hy))]
end
end

section Upd
variable {X : Set ν} (hinj : ∀ a ∈ X, ∀ b ∈ X, N.var a = N.var b → a = b) {x : ν} (hx : x ∈ X)
  (v : S.voc.𝕍 → S.voc.𝔻) (d : S.voc.𝔻)
include hinj hx

mutual
/-- A term without the variable `x`: its value does not depend on `x`. -/
theorem eval_upd : ∀ (t : Efc.Term ν), (∀ z ∈ Term.fvList [t], z ∈ X) → x ∉ Term.fvList [t] →
    Draft.Term.eval S.voc (Function.update v (N.var x) d) (term (S := S) N t) = Draft.Term.eval S.voc v (term N t)
  | .var z, htX, hxt => by
    have hz : z ∈ X := htX z (by simp [Term.fvList])
    have hne : z ≠ x := fun e => hxt (by simp [Term.fvList, e])
    have : N.var z ≠ N.var x := fun e => hne (hinj z hz x hx e)
    simp only [term, Draft.Term.eval, Function.update_of_ne this]
  | .const c, _, _ => by simp only [term, Draft.Term.eval]
  | .app f us, htX, hxt => by
    simp only [term, Draft.Term.eval]
    rw [evalList_upd us (fun z hz => htX z (by simpa [Term.fvList] using hz))
      (fun h => hxt (by simpa [Term.fvList] using h))]

theorem evalList_upd : ∀ (us : List (Efc.Term ν)), (∀ z ∈ Term.fvList us, z ∈ X) → x ∉ Term.fvList us →
    (terms (S := S) N us).map (Draft.Term.eval S.voc (Function.update v (N.var x) d)) = (terms (S := S) N us).map (Draft.Term.eval S.voc v)
  | [], _, _ => rfl
  | u :: us, h1, h2 => by
    rw [terms_cons]
    simp only [List.map_cons]
    rw [eval_upd u (fun z hz => h1 z (by rw [fvList_cons]; exact List.mem_append_left _ hz))
        (fun h => h2 (by rw [fvList_cons]; exact List.mem_append_left _ h)),
      evalList_upd us (fun z hz => h1 z (by rw [fvList_cons]; exact List.mem_append_right _ hz))
        (fun h => h2 (by rw [fvList_cons]; exact List.mem_append_right _ h))]
end
end Upd

/-! ### Formulas -/

section Sub
variable {X : Set ν} (hinj : ∀ a ∈ X, ∀ b ∈ X, N.var a = N.var b → a = b)

/-- What `m` puts has its variables in `X`. -/
def MapOk (X : Set ν) (m : VMap ν (Efc.Term ν)) : Prop :=
  ∀ y t, m.find y = some t → ∀ z ∈ Term.fvList [t], z ∈ X

/-- No variable bound in `bv` occurs in what `m` puts. -/
def MapFree (bv : List ν) (m : VMap ν (Efc.Term ν)) : Prop :=
  ∀ x ∈ bv, ∀ y t, m.find y = some t → x ∉ Term.fvList [t]

theorem mapOk_remove {m : VMap ν (Efc.Term ν)} (h : MapOk X m) (x : ν) : MapOk X (m.remove x) := by
  intro y t hy
  rw [find_remove] at hy
  split at hy
  · cases hy
  · exact h y t hy

theorem mapFree_remove {bv : List ν} {m : VMap ν (Efc.Term ν)} (h : MapFree bv m) (x : ν) :
    MapFree bv (m.remove x) := by
  intro z hz y t hy
  rw [find_remove] at hy
  split at hy
  · cases hy
  · exact h z hz y t hy

include hinj in
/-- Under `∃x`: the agreement for `m` without `x`, at `x ↦ d` on both sides. -/
theorem ag_upd {m : VMap ν (Efc.Term ν)} {Y : Set ν} {v v' : S.voc.𝕍 → S.voc.𝔻} (hag : Ag N m Y v v')
    (hok : MapOk X m) (hfree : MapFree [x] m) (hx : x ∈ X) (hYX : ∀ y ∈ Y, y ∈ X) (Y' : Set ν)
    (hY' : ∀ y ∈ Y', y = x ∨ y ∈ Y) (d : S.voc.𝔻) :
    Ag N (m.remove x) Y' (Function.update v (N.var x) d) (Function.update v' (N.var x) d) := by
  intro y hy
  by_cases hyx : y = x
  · subst hyx
    simp only [Efc.Term.subst, find_remove, beq_self_eq_true, if_true, Option.getD_none, term, Draft.Term.eval,
      Function.update_self]
  · have hyY : y ∈ Y := (hY' y hy).resolve_left hyx
    have hne : N.var y ≠ N.var x := fun e => hyx (hinj y (hYX y hyY) x hx e)
    show _ = Function.update v' (N.var x) d (N.var y)
    rw [Function.update_of_ne hne, ← hag y hyY]
    simp only [Efc.Term.subst, find_remove, show (x == y) = false from by simpa using Ne.symm hyx,
      Bool.false_eq_true, if_false]
    cases hf : m.find y with
    | none =>
      simp only [Option.getD_none, term, Draft.Term.eval]
      exact Function.update_of_ne hne _ _
    | some t =>
      simp only [Option.getD_some]
      exact eval_upd hinj hx v d t (hok y t hf) (hfree x (by simp) y t hf)

theorem mem_bvF_ex {x : ν} {c : F ν Unit} {i : Unit} {z : ν} (h : z ∈ bvF c) :
    z ∈ bvF (.mk (.exists x c) i) := by simp [bvF, bvForm, h]

theorem mem_bvF_all {x : ν} {c : F ν Unit} {i : Unit} {z : ν} (h : z ∈ bvF c) :
    z ∈ bvF (.mk (.forall x c) i) := by simp [bvF, bvForm, h]

/-- The meaning of the substituted formula. -/
abbrev SubR (N : Names ν V) (m : VMap ν (Efc.Term ν)) (Y : Set ν) (ψ φ : UFormula S.voc) : Prop :=
  ∀ σ v v', Ag N m Y v v' → PW σ v v' ψ φ

theorem subR_mono {m : VMap ν (Efc.Term ν)} {Y Y' : Set ν} {ψ φ : UFormula S.voc} (h : SubR N m Y ψ φ)
    (hY : Y ⊆ Y') : SubR N m Y' ψ φ := fun σ v v' hag => h σ v v' (fun y hy => hag y (hY hy))

include hinj in
mutual
/-- **The substitution lemma.** -/
theorem sbs_form : ∀ (f : Form ν Unit) (i0 : Unit) {m : VMap ν (Efc.Term ν)} {b1 : F ν Unit} {φ : UFormula S.voc},
    subst m (.mk f i0) = .ok b1 → form N f = some φ → F.plain (.mk f i0) = true →
    MapOk X m → MapFree (bvF (.mk f i0)) m → (∀ y ∈ Form.allVars f, y ∈ X) →
    ∃ ψ, formula N b1 = some ψ ∧ SubR N m {y | y ∈ Form.allVars f} ψ φ
  | .TT, i0, m, b1, φ, h, hφ, _, _, _, _ => by
    simp only [subst, bind, pure, Except.bind, Except.pure, Except.ok.injEq] at h; subst h
    simp only [form, Option.some.injEq] at hφ; subst hφ
    exact ⟨_, rfl, fun σ v v' _ => pw_top⟩
  | .FF, i0, m, b1, φ, h, hφ, _, _, _, _ => by
    simp only [subst, bind, pure, Except.bind, Except.pure, Except.ok.injEq] at h; subst h
    simp only [form, Option.some.injEq] at hφ; subst hφ
    exact ⟨_, rfl, fun σ v v' _ => pw_neg pw_top⟩
  | .eqConst t c, i0, m, b1, φ, h, hφ, _, _, _, _ => by
    simp only [subst, bind, pure, Except.bind, Except.pure, Except.ok.injEq] at h; subst h
    simp only [form, Option.some.injEq] at hφ; subst hφ
    refine ⟨_, rfl, fun σ v v' hag i => ?_⟩
    simp only [Formula.sat]
    rw [term_sub hag t (fun y hy => by
      have := fvList_allVars [t] y hy
      simpa [Term.allVarsL, Form.allVars] using this)]
  | .pred r ts, i0, m, b1, φ, h, hφ, _, _, _, _ => by
    simp only [subst, bind, pure, Except.bind, Except.pure, Except.ok.injEq] at h; subst h
    simp only [form, Option.some.injEq] at hφ; subst hφ
    refine ⟨_, rfl, fun σ v v' hag i => ?_⟩
    simp only [Formula.sat]
    rw [terms_sub hag ts (fun y hy => by
      simp only [Form.allVars, Set.mem_setOf_eq]; exact fvList_allVars ts y hy)]
  | .pred' .., _, _, _, _, _, _, hp, _, _, _ | .flet' .., _, _, _, _, _, _, hp, _, _, _
  | .flet .., _, _, _, _, _, _, hp, _, _, _ | .agg .., _, _, _, _, _, _, hp, _, _, _
  | .top .., _, _, _, _, _, _, hp, _, _, _ => by simp [F.plain, Form.plain] at hp
  | .neg c, i0, m, b1, φ, h, hφ, hp, hok, hfree, hX => by
    simp only [subst] at h
    cases hc : subst m c with
    | error e => simp [hc, Functor.map, Except.map, bind, Except.bind] at h
    | ok c1 =>
      simp only [hc, Functor.map, Except.map, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h
      subst h
      simp only [form, Option.bind_eq_bind] at hφ
      obtain ⟨C, hC, hφ⟩ := bsome hφ
      simp only [Option.some.injEq] at hφ; subst hφ
      obtain ⟨C1, hC1, iC⟩ := sbs_formula c hc hC (by simpa [F.plain, Form.plain] using hp) hok
        (fun x hx => hfree x (by simpa [bvF, bvForm] using hx)) (by simpa [Form.allVars, F.allVars] using hX)
      refine ⟨_, by simp only [formula, form, hC1]; rfl, fun σ v v' hag => ?_⟩
      have iC' := iC σ v v' (fun y hy => hag y (by simpa [Form.allVars] using hy))
      exact pw_neg iC'
  | .prev itv c, i0, m, b1, φ, h, hφ, hp, hok, hfree, hX => by
    simp only [subst] at h
    cases hc : subst m c with
    | error e => simp [hc, Functor.map, Except.map, bind, Except.bind] at h
    | ok c1 =>
      simp only [hc, Functor.map, Except.map, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h
      subst h
      simp only [form, Option.bind_eq_bind] at hφ
      obtain ⟨I, hI, hφ⟩ := bsome hφ
      obtain ⟨C, hC, hφ⟩ := bsome hφ
      simp only [Option.some.injEq] at hφ; subst hφ
      obtain ⟨C1, hC1, iC⟩ := sbs_formula c hc hC (by simpa [F.plain, Form.plain] using hp) hok
        (fun x hx => hfree x (by simpa [bvF, bvForm] using hx)) (by simpa [Form.allVars, F.allVars] using hX)
      refine ⟨_, by simp only [formula, form, hI, hC1]; rfl, fun σ v v' hag => ?_⟩
      have iC' := iC σ v v' (fun y hy => hag y (by simpa [Form.allVars] using hy))
      exact pw_prev I iC'
  | .next itv c, i0, m, b1, φ, h, hφ, hp, hok, hfree, hX => by
    simp only [subst] at h
    cases hc : subst m c with
    | error e => simp [hc, Functor.map, Except.map, bind, Except.bind] at h
    | ok c1 =>
      simp only [hc, Functor.map, Except.map, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h
      subst h
      simp only [form, Option.bind_eq_bind] at hφ
      obtain ⟨I, hI, hφ⟩ := bsome hφ
      obtain ⟨C, hC, hφ⟩ := bsome hφ
      simp only [Option.some.injEq] at hφ; subst hφ
      obtain ⟨C1, hC1, iC⟩ := sbs_formula c hc hC (by simpa [F.plain, Form.plain] using hp) hok
        (fun x hx => hfree x (by simpa [bvF, bvForm] using hx)) (by simpa [Form.allVars, F.allVars] using hX)
      refine ⟨_, by simp only [formula, form, hI, hC1]; rfl, fun σ v v' hag => ?_⟩
      have iC' := iC σ v v' (fun y hy => hag y (by simpa [Form.allVars] using hy))
      exact pw_next I iC'
  | .once itv c, i0, m, b1, φ, h, hφ, hp, hok, hfree, hX => by
    simp only [subst] at h
    cases hc : subst m c with
    | error e => simp [hc, Functor.map, Except.map, bind, Except.bind] at h
    | ok c1 =>
      simp only [hc, Functor.map, Except.map, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h
      subst h
      simp only [form, Option.bind_eq_bind] at hφ
      obtain ⟨I, hI, hφ⟩ := bsome hφ
      obtain ⟨C, hC, hφ⟩ := bsome hφ
      simp only [Option.some.injEq] at hφ; subst hφ
      obtain ⟨C1, hC1, iC⟩ := sbs_formula c hc hC (by simpa [F.plain, Form.plain] using hp) hok
        (fun x hx => hfree x (by simpa [bvF, bvForm] using hx)) (by simpa [Form.allVars, F.allVars] using hX)
      refine ⟨_, by simp only [formula, form, hI, hC1]; rfl, fun σ v v' hag => ?_⟩
      have iC' := iC σ v v' (fun y hy => hag y (by simpa [Form.allVars] using hy))
      exact pw_since I pw_top iC'
  | .eventually itv c, i0, m, b1, φ, h, hφ, hp, hok, hfree, hX => by
    simp only [subst] at h
    cases hc : subst m c with
    | error e => simp [hc, Functor.map, Except.map, bind, Except.bind] at h
    | ok c1 =>
      simp only [hc, Functor.map, Except.map, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h
      subst h
      simp only [form, Option.bind_eq_bind] at hφ
      obtain ⟨I, hI, hφ⟩ := bsome hφ
      obtain ⟨C, hC, hφ⟩ := bsome hφ
      simp only [Option.some.injEq] at hφ; subst hφ
      obtain ⟨C1, hC1, iC⟩ := sbs_formula c hc hC (by simpa [F.plain, Form.plain] using hp) hok
        (fun x hx => hfree x (by simpa [bvF, bvForm] using hx)) (by simpa [Form.allVars, F.allVars] using hX)
      refine ⟨_, by simp only [formula, form, hI, hC1]; rfl, fun σ v v' hag => ?_⟩
      have iC' := iC σ v v' (fun y hy => hag y (by simpa [Form.allVars] using hy))
      exact pw_until I pw_top iC'
  | .historically itv c, i0, m, b1, φ, h, hφ, hp, hok, hfree, hX => by
    simp only [subst] at h
    cases hc : subst m c with
    | error e => simp [hc, Functor.map, Except.map, bind, Except.bind] at h
    | ok c1 =>
      simp only [hc, Functor.map, Except.map, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h
      subst h
      simp only [form, Option.bind_eq_bind] at hφ
      obtain ⟨I, hI, hφ⟩ := bsome hφ
      obtain ⟨C, hC, hφ⟩ := bsome hφ
      simp only [Option.some.injEq] at hφ; subst hφ
      obtain ⟨C1, hC1, iC⟩ := sbs_formula c hc hC (by simpa [F.plain, Form.plain] using hp) hok
        (fun x hx => hfree x (by simpa [bvF, bvForm] using hx)) (by simpa [Form.allVars, F.allVars] using hX)
      refine ⟨_, by simp only [formula, form, hI, hC1]; rfl, fun σ v v' hag => ?_⟩
      have iC' := iC σ v v' (fun y hy => hag y (by simpa [Form.allVars] using hy))
      exact pw_neg (pw_since I pw_top (pw_neg iC'))
  | .always itv c, i0, m, b1, φ, h, hφ, hp, hok, hfree, hX => by
    simp only [subst] at h
    cases hc : subst m c with
    | error e => simp [hc, Functor.map, Except.map, bind, Except.bind] at h
    | ok c1 =>
      simp only [hc, Functor.map, Except.map, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h
      subst h
      simp only [form, Option.bind_eq_bind] at hφ
      obtain ⟨I, hI, hφ⟩ := bsome hφ
      obtain ⟨C, hC, hφ⟩ := bsome hφ
      simp only [Option.some.injEq] at hφ; subst hφ
      obtain ⟨C1, hC1, iC⟩ := sbs_formula c hc hC (by simpa [F.plain, Form.plain] using hp) hok
        (fun x hx => hfree x (by simpa [bvF, bvForm] using hx)) (by simpa [Form.allVars, F.allVars] using hX)
      refine ⟨_, by simp only [formula, form, hI, hC1]; rfl, fun σ v v' hag => ?_⟩
      have iC' := iC σ v v' (fun y hy => hag y (by simpa [Form.allVars] using hy))
      exact pw_neg (pw_until I pw_top (pw_neg iC'))
  | .type c ty, i0, m, b1, φ, h, hφ, hp, hok, hfree, hX => by
    simp only [subst] at h
    cases hc : subst m c with
    | error e => simp [hc, Functor.map, Except.map, bind, Except.bind] at h
    | ok c1 =>
      simp only [hc, Functor.map, Except.map, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h
      subst h
      simp only [form] at hφ
      obtain ⟨C1, hC1, iC⟩ := sbs_formula c hc hφ (by simpa [F.plain, Form.plain] using hp) hok
        (fun x hx => hfree x (by simpa [bvF, bvForm] using hx)) (by simpa [Form.allVars, F.allVars] using hX)
      exact ⟨_, hC1, fun σ v v' hag => iC σ v v' (fun y hy => hag y (by simpa [Form.allVars] using hy))⟩
  | .label l c, i0, m, b1, φ, h, hφ, hp, hok, hfree, hX => by
    simp only [subst] at h
    cases hc : subst m c with
    | error e => simp [hc, Functor.map, Except.map, bind, Except.bind] at h
    | ok c1 =>
      simp only [hc, Functor.map, Except.map, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h
      subst h
      simp only [form] at hφ
      obtain ⟨C1, hC1, iC⟩ := sbs_formula c hc hφ (by simpa [F.plain, Form.plain] using hp) hok
        (fun x hx => hfree x (by simpa [bvF, bvForm] using hx)) (by simpa [Form.allVars, F.allVars] using hX)
      exact ⟨_, hC1, fun σ v v' hag => iC σ v v' (fun y hy => hag y (by simpa [Form.allVars] using hy))⟩
  | .exists x c, i0, m, b1, φ, h, hφ, hp, hok, hfree, hX => by
    simp only [subst, bind, pure] at h
    obtain ⟨c1, hc1, h⟩ := bind_ok' h
    simp only [Except.bind, Except.pure, Except.ok.injEq] at h; subst h
    simp only [form, Option.bind_eq_bind] at hφ
    obtain ⟨C, hC, hφ⟩ := bsome hφ
    simp only [Option.some.injEq] at hφ; subst hφ
    have hfx : MapFree [x] m := fun z hz => by
      rw [List.mem_singleton] at hz; subst hz; exact hfree z (by simp [bvF, bvForm])
    obtain ⟨C1, hC1, iC⟩ := sbs_formula c hc1 hC (by simpa [F.plain, Form.plain] using hp)
      (mapOk_remove hok x) (mapFree_remove (fun z hz => hfree z (by simp [bvF, bvForm, hz])) x)
      (by intro y hy; exact hX y (by simp [Form.allVars, hy]))
    refine ⟨_, by simp only [formula, form, hC1]; rfl, fun σ v v' hag i => ?_⟩
    have hxX : x ∈ X := hX x (by simp [Form.allVars])
    have hYX : ∀ y ∈ {y | y ∈ Form.allVars (.exists x c)}, y ∈ X := fun y hy => hX y hy
    simp only [Formula.sat]
    refine exists_congr fun d => ?_
    exact iC σ _ _ (ag_upd hinj hag hok hfx hxX hYX _ (fun y hy => .inr (by simp only [Set.mem_setOf_eq] at hy ⊢; simp [Form.allVars, hy])) d) i
  | .forall x c, i0, m, b1, φ, h, hφ, hp, hok, hfree, hX => by
    simp only [subst, bind, pure] at h
    obtain ⟨c1, hc1, h⟩ := bind_ok' h
    simp only [Except.bind, Except.pure, Except.ok.injEq] at h; subst h
    simp only [form, Option.bind_eq_bind] at hφ
    obtain ⟨C, hC, hφ⟩ := bsome hφ
    simp only [Option.some.injEq] at hφ; subst hφ
    have hfx : MapFree [x] m := fun z hz => by
      rw [List.mem_singleton] at hz; subst hz; exact hfree z (by simp [bvF, bvForm])
    obtain ⟨C1, hC1, iC⟩ := sbs_formula c hc1 hC (by simpa [F.plain, Form.plain] using hp)
      (mapOk_remove hok x) (mapFree_remove (fun z hz => hfree z (by simp [bvF, bvForm, hz])) x)
      (by intro y hy; exact hX y (by simp [Form.allVars, hy]))
    refine ⟨_, by simp only [formula, form, hC1]; rfl, fun σ v v' hag i => ?_⟩
    have hxX : x ∈ X := hX x (by simp [Form.allVars])
    have hYX : ∀ y ∈ {y | y ∈ Form.allVars (.forall x c)}, y ∈ X := fun y hy => hX y hy
    simp only [UFormula.all, Formula.sat]
    apply not_congr; refine exists_congr fun d => ?_
    apply not_congr; exact iC σ _ _ (ag_upd hinj hag hok hfx hxX hYX _ (fun y hy => .inr (by simp only [Set.mem_setOf_eq] at hy ⊢; simp [Form.allVars, hy])) d) i
  | .imp sd c d, i0, m, b1, φ, h, hφ, hp, hok, hfree, hX => by
    simp only [subst, bind, pure] at h
    obtain ⟨c1, hc1, h⟩ := bind_ok' h
    obtain ⟨d1, hd1, h⟩ := bind_ok' h
    simp only [Except.bind, Except.pure, Except.ok.injEq] at h; subst h
    simp only [form, Option.bind_eq_bind] at hφ
    obtain ⟨C, hC, hφ⟩ := bsome hφ
    obtain ⟨D, hD, hφ⟩ := bsome hφ
    simp only [Option.some.injEq] at hφ; subst hφ
    simp only [F.plain, Form.plain, Bool.and_eq_true] at hp
    obtain ⟨C1, hC1, iC⟩ := sbs_formula c hc1 hC hp.1 hok
      (fun x hx => hfree x (by simp [bvF, bvForm, hx])) (fun y hy => hX y (by simp [Form.allVars, hy]))
    obtain ⟨D1, hD1, iD⟩ := sbs_formula d hd1 hD hp.2 hok
      (fun x hx => hfree x (by simp [bvF, bvForm, hx])) (fun y hy => hX y (by simp [Form.allVars, hy]))
    refine ⟨_, by simp only [formula, form, hC1, hD1]; rfl, fun σ v v' hag => ?_⟩
    have iC' := iC σ v v' (fun y hy => hag y (by simp only [Set.mem_setOf_eq] at hy ⊢; simp [Form.allVars, hy]))
    have iD' := iD σ v v' (fun y hy => hag y (by simp only [Set.mem_setOf_eq] at hy ⊢; simp [Form.allVars, hy]))
    exact pw_neg (pw_and iC' (pw_neg iD'))
  | .since sd itv c d, i0, m, b1, φ, h, hφ, hp, hok, hfree, hX => by
    simp only [subst, bind, pure] at h
    obtain ⟨c1, hc1, h⟩ := bind_ok' h
    obtain ⟨d1, hd1, h⟩ := bind_ok' h
    simp only [Except.bind, Except.pure, Except.ok.injEq] at h; subst h
    simp only [form, Option.bind_eq_bind] at hφ
    obtain ⟨I, hI, hφ⟩ := bsome hφ
    obtain ⟨C, hC, hφ⟩ := bsome hφ
    obtain ⟨D, hD, hφ⟩ := bsome hφ
    simp only [Option.some.injEq] at hφ; subst hφ
    simp only [F.plain, Form.plain, Bool.and_eq_true] at hp
    obtain ⟨C1, hC1, iC⟩ := sbs_formula c hc1 hC hp.1 hok
      (fun x hx => hfree x (by simp [bvF, bvForm, hx])) (fun y hy => hX y (by simp [Form.allVars, hy]))
    obtain ⟨D1, hD1, iD⟩ := sbs_formula d hd1 hD hp.2 hok
      (fun x hx => hfree x (by simp [bvF, bvForm, hx])) (fun y hy => hX y (by simp [Form.allVars, hy]))
    refine ⟨_, by simp only [formula, form, hC1, hD1, hI]; rfl, fun σ v v' hag => ?_⟩
    have iC' := iC σ v v' (fun y hy => hag y (by simp only [Set.mem_setOf_eq] at hy ⊢; simp [Form.allVars, hy]))
    have iD' := iD σ v v' (fun y hy => hag y (by simp only [Set.mem_setOf_eq] at hy ⊢; simp [Form.allVars, hy]))
    exact pw_since I iC' iD'
  | .until sd itv c d, i0, m, b1, φ, h, hφ, hp, hok, hfree, hX => by
    simp only [subst, bind, pure] at h
    obtain ⟨c1, hc1, h⟩ := bind_ok' h
    obtain ⟨d1, hd1, h⟩ := bind_ok' h
    simp only [Except.bind, Except.pure, Except.ok.injEq] at h; subst h
    simp only [form, Option.bind_eq_bind] at hφ
    obtain ⟨I, hI, hφ⟩ := bsome hφ
    obtain ⟨C, hC, hφ⟩ := bsome hφ
    obtain ⟨D, hD, hφ⟩ := bsome hφ
    simp only [Option.some.injEq] at hφ; subst hφ
    simp only [F.plain, Form.plain, Bool.and_eq_true] at hp
    obtain ⟨C1, hC1, iC⟩ := sbs_formula c hc1 hC hp.1 hok
      (fun x hx => hfree x (by simp [bvF, bvForm, hx])) (fun y hy => hX y (by simp [Form.allVars, hy]))
    obtain ⟨D1, hD1, iD⟩ := sbs_formula d hd1 hD hp.2 hok
      (fun x hx => hfree x (by simp [bvF, bvForm, hx])) (fun y hy => hX y (by simp [Form.allVars, hy]))
    refine ⟨_, by simp only [formula, form, hC1, hD1, hI]; rfl, fun σ v v' hag => ?_⟩
    have iC' := iC σ v v' (fun y hy => hag y (by simp only [Set.mem_setOf_eq] at hy ⊢; simp [Form.allVars, hy]))
    have iD' := iD σ v v' (fun y hy => hag y (by simp only [Set.mem_setOf_eq] at hy ⊢; simp [Form.allVars, hy]))
    exact pw_until I iC' iD'
  | .and sd fs, i0, m, b1, φ, h, hφ, hp, hok, hfree, hX => by
    simp only [subst] at h
    cases hc : substList m fs with
    | error e => simp [hc, Functor.map, Except.map, bind, Except.bind] at h
    | ok fs1 =>
      simp only [hc, Functor.map, Except.map, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h
      subst h
      simp only [form] at hφ
      obtain ⟨φs, hφs, rfl⟩ := conj_some (N := N) (S := S) hφ
      obtain ⟨ψs, hψs, iψ⟩ := sbs_list fs hc hφs (by simpa [F.plain, Form.plain] using hp) hok
        (fun x hx => hfree x (by simpa [bvF, bvForm] using hx)) (by simpa [Form.allVars] using hX)
      refine ⟨_, conj_of N hψs, fun σ v v' hag => pw_conjU (iψ.imp fun _ _ hr => hr σ v v' (fun y hy => hag y (by simpa [Form.allVars] using hy)))⟩
  | .or sd fs, i0, m, b1, φ, h, hφ, hp, hok, hfree, hX => by
    simp only [subst] at h
    cases hc : substList m fs with
    | error e => simp [hc, Functor.map, Except.map, bind, Except.bind] at h
    | ok fs1 =>
      simp only [hc, Functor.map, Except.map, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h
      subst h
      simp only [form] at hφ
      obtain ⟨φs, hφs, rfl⟩ := disj_some (N := N) (S := S) hφ
      obtain ⟨ψs, hψs, iψ⟩ := sbs_list fs hc hφs (by simpa [F.plain, Form.plain] using hp) hok
        (fun x hx => hfree x (by simpa [bvF, bvForm] using hx)) (by simpa [Form.allVars] using hX)
      refine ⟨_, disj_of N hψs, fun σ v v' hag => pw_disjU (iψ.imp fun _ _ hr => hr σ v v' (fun y hy => hag y (by simpa [Form.allVars] using hy)))⟩

theorem sbs_formula : ∀ (f : F ν Unit) {m : VMap ν (Efc.Term ν)} {b1 : F ν Unit} {φ : UFormula S.voc},
    subst m f = .ok b1 → formula N f = some φ → F.plain f = true →
    MapOk X m → MapFree (bvF f) m → (∀ y ∈ F.allVars f, y ∈ X) →
    ∃ ψ, formula N b1 = some ψ ∧ SubR N m {y | y ∈ F.allVars f} ψ φ
  | .mk f i, _, _, _, h, hφ, hp, hok, hfree, hX => sbs_form f i h hφ hp hok hfree hX

theorem sbs_list : ∀ (fs : List (F ν Unit)) {m : VMap ν (Efc.Term ν)} {fs1 : List (F ν Unit)} {φs : List (UFormula S.voc)},
    substList m fs = .ok fs1 → List.Forall₂ (fun f φ => formula N f = some φ) fs φs → F.plainList fs = true →
    MapOk X m → MapFree (bvFs fs) m → (∀ y ∈ F.allVarsL fs, y ∈ X) →
    ∃ ψs, List.Forall₂ (fun f ψ => formula N f = some ψ) fs1 ψs ∧
      List.Forall₂ (SubR N m {y | y ∈ F.allVarsL fs}) ψs φs
  | [], m, fs1, φs, h, hφs, _, _, _, _ => by
    simp only [substList, pure, Except.pure, Except.ok.injEq] at h; subst h
    cases hφs; exact ⟨[], .nil, .nil⟩
  | c :: fs, m, fs1, φs, h, hφs, hp, hok, hfree, hX => by
    simp only [substList, bind, pure] at h
    obtain ⟨c1, hc1, h⟩ := bind_ok' h
    obtain ⟨r1, hr1, h⟩ := bind_ok' h
    simp only [Except.pure, Except.ok.injEq] at h; subst h
    simp only [F.plainList, Bool.and_eq_true] at hp
    cases hφs with
    | cons hC hrest =>
      obtain ⟨C1, hC1, iC⟩ := sbs_formula c hc1 hC hp.1 hok
        (fun x hx => hfree x (by simp [bvFs, hx])) (fun y hy => hX y (by simp [F.allVarsL, hy]))
      obtain ⟨ψs, hψs, iψ⟩ := sbs_list fs hr1 hrest hp.2 hok
        (fun x hx => hfree x (by simp [bvFs, hx])) (fun y hy => hX y (by simp [F.allVarsL, hy]))
      exact ⟨C1 :: ψs, .cons hC1 hψs, .cons (subR_mono iC (fun y hy => by
          simp only [Set.mem_setOf_eq, F.allVarsL, List.mem_append] at hy ⊢; exact .inl hy))
        (iψ.imp fun _ _ hr => subR_mono hr (fun y hy => by
          simp only [Set.mem_setOf_eq, F.allVarsL, List.mem_append] at hy ⊢; exact .inr hy))⟩
end
end Sub

end EnfflashVerified.Front
