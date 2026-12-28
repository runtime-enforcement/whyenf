/-
  `acSimplify` keeps the meaning of plain formulas: the steps on lists (flattening, removing
  duplicates and subsumed formulas) and the special cases of the temporal operators.
-/
import Proof.Compiler.AcSimp

namespace EnfflashVerified
open Draft (Vocabulary Program Item Clause Interpretation Tables REv Eval Interp rows window Col Sign SecKind DKind Term Atom Filter Val EGuard EGuards GArg Label Formula Str
  WorkingSet evalList? Enforcer DB DBOf InDB shown Event repeatUntilUnchanged)
open EnfflashVerified.EfNew (Trace Seq runA proLoop proRange iter)
open Efc

variable {V : Type} {S : EnfflashCore.Sem V} {N : Names Efc.TVar V} {P : Allowed}

/-! ## Intervals -/

theorem interval_hasZero {i : Efc.Interval} {I : Draft.Interval} (h : interval i = some I) :
    i.hasZero = true ↔ 0 ∈ I := by
  refine ⟨fun hz => interval_zero hz h, fun h0 => ?_⟩
  have hs : ∀ a : Span, ∀ x, seconds a = some x → x = 0 → a.isZero = true := by
    intro a x hx hx0
    subst hx0
    cases a <;> simp only [seconds] at hx <;> (try split at hx) <;> simp_all [Span.isZero] <;> omega
  cases i with
  | B a b =>
    simp only [interval, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨x, hx, y, hy, h⟩ := h
    split at h
    · cases h
      exact hs a x hx (by simpa [Draft.Interval.icc] using h0.1)
    · cases h
  | U a =>
    simp only [interval, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨x, hx, h⟩ := h
    cases h
    exact hs a x hx (by simpa [Draft.Interval.icc] using h0.1)

/-! ## Lists of formulas -/

/-- All formulas of the list hold. -/
def LAll (N : Names Efc.TVar V) (fs : List Enf.TF) (σ : Draft.Str S.voc) (v : (S.voc.𝕍 → S.voc.𝔻)) (i : ℕ) : Prop :=
  ∀ f ∈ fs, T N f σ v i

/-- Some formula of the list holds. -/
def LAny (N : Names Efc.TVar V) (fs : List Enf.TF) (σ : Draft.Str S.voc) (v : (S.voc.𝕍 → S.voc.𝔻)) (i : ℕ) : Prop :=
  ∃ f ∈ fs, T N f σ v i

/-- The free variables of the formulas of the list. -/
def LV (N : Names Efc.TVar V) (fs : List Enf.TF) : Set S.voc.𝕍 := {y | ∃ f ∈ fs, y ∈ TV (S := S) N f}

/-- Every formula of the list is plain and has a translation. -/
def LOk (P : Allowed) (N : Names Efc.TVar V) (fs : List Enf.TF) : Prop := ∀ f ∈ fs, acOkF P f = true ∧ Tr (S := S) N f

/-- The second list means what the first does: all its formulas hold together (`b = true`) or
    some formula holds (`b = false`) exactly where those of the first do. -/
def LMeans (N : Names Efc.TVar V) (b : Bool) (fs : List Enf.TF) (σ : Draft.Str S.voc) (v : (S.voc.𝕍 → S.voc.𝔻)) (i : ℕ) : Prop :=
  if b then LAll N fs σ v i else LAny N fs σ v i

structure LSim (P : Allowed) (N : Names Efc.TVar V) (b : Bool) (fs gs : List Enf.TF) : Prop where
  ok : LOk (S := S) P N gs
  sem : ∀ σ v i, LMeans (S := S) N b gs σ v i ↔ LMeans N b fs σ v i
  fv : LV (S := S) N gs ⊆ LV N fs

theorem LSim.trans {b : Bool} {fs gs hs : List Enf.TF} (h1 : LSim (S := S) P N b fs gs) (h2 : LSim (S := S) P N b gs hs) :
    LSim (S := S) P N b fs hs :=
  ⟨h2.ok, fun σ v i => (h2.sem σ v i).trans (h1.sem σ v i), h2.fv.trans h1.fv⟩

theorem LSim.refl {b : Bool} {fs : List Enf.TF} (h : LOk (S := S) P N fs) : LSim (S := S) P N b fs fs :=
  ⟨h, fun _ _ _ => Iff.rfl, le_rfl⟩

theorem lsim_forall₂ (b : Bool) : ∀ {fs gs : List Enf.TF},
    List.Forall₂ (fun f g => Sim (S := S) N f g ∧ acOkF P g = true) fs gs → LSim (S := S) P N b fs gs
  | [], [], .nil => LSim.refl fun f hf => by cases hf
  | f :: fs, g :: gs, .cons ⟨hs, hp⟩ h => by
    have ih := lsim_forall₂ b h
    refine ⟨fun k hk => ?_, fun σ v i => ?_, ?_⟩
    · rcases List.mem_cons.1 hk with rfl | hk
      · exact ⟨hp, hs.1⟩
      · exact ih.ok k hk
    · have := ih.sem σ v i
      cases b
      · simp only [LMeans, LAny, Bool.false_eq_true, if_false] at this ⊢
        constructor
        · rintro ⟨k, hk, ht⟩
          rcases List.mem_cons.1 hk with rfl | hk
          · exact ⟨f, .head _, (hs.2.1 σ v i).1 ht⟩
          · obtain ⟨k', hk', ht'⟩ := this.1 ⟨k, hk, ht⟩; exact ⟨k', .tail _ hk', ht'⟩
        · rintro ⟨k, hk, ht⟩
          rcases List.mem_cons.1 hk with rfl | hk
          · exact ⟨g, .head _, (hs.2.1 σ v i).2 ht⟩
          · obtain ⟨k', hk', ht'⟩ := this.2 ⟨k, hk, ht⟩; exact ⟨k', .tail _ hk', ht'⟩
      · simp only [LMeans, LAll, List.forall_mem_cons, if_true] at this ⊢
        rw [hs.2.1, this]
    · rintro y ⟨k, hk, hy⟩
      rcases List.mem_cons.1 hk with rfl | hk
      · exact ⟨f, .head _, hs.2.2 hy⟩
      · obtain ⟨k', hk', hy'⟩ := ih.fv ⟨k, hk, hy⟩
        exact ⟨k', .tail _ hk', hy'⟩

/-- A fold that appends the parts of each formula appends all the parts. -/
theorem foldl_append {α β : Type} (F : List β → α → List β) (L : α → List β) (hF : ∀ acc a, F acc a = acc ++ L a) :
    ∀ (xs : List α) (acc : List β), xs.foldl F acc = acc ++ xs.flatMap L
  | [], acc => by simp
  | x :: xs, acc => by rw [List.foldl_cons, hF, foldl_append F L hF xs, List.flatMap_cons, List.append_assoc]

/-- Replacing each formula of a list by parts that mean it together. -/
theorem lsim_flatMap {b : Bool} (L : Enf.TF → List Enf.TF) {fs : List Enf.TF}
    (hL : ∀ f ∈ fs, LOk (S := S) P N (L f) ∧ LV (S := S) N (L f) ⊆ TV N f ∧
      ∀ σ v i, LMeans (S := S) N b (L f) σ v i ↔ T N f σ v i) :
    LSim (S := S) P N b fs (fs.flatMap L) := by
  refine ⟨fun g hg => ?_, fun σ v i => ?_, ?_⟩
  · obtain ⟨f, hf, hg⟩ := List.mem_flatMap.1 hg; exact (hL f hf).1 g hg
  · cases b
    · simp only [LMeans, LAny, List.mem_flatMap, Bool.false_eq_true, if_false]
      constructor
      · rintro ⟨g, ⟨f, hf, hg⟩, ht⟩
        have := (hL f hf).2.2 σ v i
        simp only [LMeans, LAny, Bool.false_eq_true, if_false] at this
        exact ⟨f, hf, this.1 ⟨g, hg, ht⟩⟩
      · rintro ⟨f, hf, ht⟩
        have := (hL f hf).2.2 σ v i
        simp only [LMeans, LAny, Bool.false_eq_true, if_false] at this
        obtain ⟨g, hg, ht⟩ := this.2 ht
        exact ⟨g, ⟨f, hf, hg⟩, ht⟩
    · simp only [LMeans, LAll, List.mem_flatMap, if_true]
      constructor
      · intro h f hf
        have := (hL f hf).2.2 σ v i
        simp only [LMeans, LAll, if_true] at this
        exact this.1 fun g hg => h g ⟨f, hf, hg⟩
      · rintro h g ⟨f, hf, hg⟩
        have := (hL f hf).2.2 σ v i
        simp only [LMeans, LAll, if_true] at this
        exact this.2 (h f hf) g hg
  · rintro y ⟨g, hg, hy⟩
    obtain ⟨f, hf, hg⟩ := List.mem_flatMap.1 hg
    exact ⟨f, hf, (hL f hf).2.1 ⟨g, hg, hy⟩⟩

variable (hN : DomOk N)
include hN

theorem T_beqP {f g : Enf.TF} (hp : acOkF P f = true) (h : (f == g) = true) {σ v i} :
    T (S := S) N f σ v i ↔ T N g σ v i := by
  have := formula_beqP (S := S) hN f g h hp
  simp only [T, this]

theorem TV_beqP {f g : Enf.TF} (hp : acOkF P f = true) (h : (f == g) = true) : TV (S := S) N f = TV N g := by
  have := formula_beqP (S := S) hN f g h hp
  simp only [TV, this]

omit hN in
theorem acOkL_mem : ∀ {fs : List Enf.TF}, acOkL P fs = true → ∀ f ∈ fs, acOkF P f = true
  | [], _, f, hf => by cases hf
  | g :: fs, h, f, hf => by
    simp only [acOkL, Bool.and_eq_true] at h
    rcases List.mem_cons.1 hf with rfl | hf
    · exact h.1
    · exact acOkL_mem h.2 f hf

omit hN in
theorem acOkL_of : ∀ {fs : List Enf.TF}, (∀ f ∈ fs, acOkF P f = true) → acOkL P fs = true
  | [], _ => rfl
  | g :: fs, h => by
    simp only [acOkL, Bool.and_eq_true]
    exact ⟨h g (.head _), acOkL_of fun f hf => h f (.tail _ hf)⟩

omit hN in
theorem plainList_mem {fs : List Enf.TF} (h : Efc.F.plainList fs = true) (f : Enf.TF) (hf : f ∈ fs) :
    f.plain = true := by
  rw [← acOkF_none]; exact acOkL_mem (P := none) (by rw [acOkL_none]; exact h) f hf

omit hN in
theorem plainList_of {fs : List Enf.TF} (h : ∀ f ∈ fs, f.plain = true) : Efc.F.plainList fs = true := by
  rw [← acOkL_none]; exact acOkL_of fun f hf => by rw [acOkF_none]; exact h f hf

theorem T_beq {f g : Enf.TF} (hp : f.plain = true) (h : (f == g) = true) {σ v i} :
    T (S := S) N f σ v i ↔ T N g σ v i :=
  T_beqP hN (P := none) (by rw [acOkF_none]; exact hp) h

theorem lsim_dedup {b : Bool} {fs : List Enf.TF} (hok : LOk (S := S) P N fs) :
    LSim (S := S) P N b fs (Efc.stableDedup fs) := by
  obtain ⟨hsub, hcov⟩ := stableDedup_spec fs
  have heq : ∀ f ∈ fs, ∃ g ∈ Efc.stableDedup fs, (∀ σ v i, T (S := S) N f σ v i ↔ T N g σ v i) ∧
      TV (S := S) N f = TV N g := by
    intro f hf
    obtain ⟨g, hg, rfl | hb⟩ := hcov f hf
    · exact ⟨f, hg, fun _ _ _ => Iff.rfl, rfl⟩
    · exact ⟨g, hg, fun _ _ _ => T_beqP hN (hok f hf).1 hb, TV_beqP hN (hok f hf).1 hb⟩
  refine ⟨fun g hg => hok g (hsub g hg), fun σ v i => ?_, fun y ⟨g, hg, hy⟩ => ⟨g, hsub g hg, hy⟩⟩
  cases b
  · simp only [LMeans, LAny, Bool.false_eq_true, if_false]
    constructor
    · rintro ⟨g, hg, ht⟩; exact ⟨g, hsub g hg, ht⟩
    · rintro ⟨f, hf, ht⟩
      obtain ⟨g, hg, hs, -⟩ := heq f hf
      exact ⟨g, hg, (hs σ v i).1 ht⟩
  · simp only [LMeans, LAll, if_true]
    constructor
    · intro h f hf
      obtain ⟨g, hg, hs, -⟩ := heq f hf
      exact (hs σ v i).2 (h g hg)
    · intro h g hg; exact h g (hsub g hg)

/-- The parts of a formula that are equal to parts of another mean the same. -/
theorem parts_contains {ps qs : List Enf.TF} (hps : LOk (S := S) P N ps)
    (h : (ps.all fun c => qs.contains c) = true) :
    ∀ c ∈ ps, ∃ c' ∈ qs, ∀ σ v i, T (S := S) N c σ v i ↔ T N c' σ v i := by
  intro c hc
  have := List.all_eq_true.1 h c hc
  obtain ⟨c', hc', hb⟩ := contains_beq this
  exact ⟨c', hc', fun _ _ _ => T_beqP hN (hps c hc).1 hb⟩

/-- Removing the conjuncts of which another one's disjuncts are a part keeps the conjunction. -/
theorem lsim_removeSubsumed_all (partsOf : Enf.TF → List Enf.TF) {fs : List Enf.TF}
    (hok : LOk (S := S) P N fs)
    (hparts : ∀ f ∈ fs, LOk (S := S) P N (partsOf f) ∧ ∀ σ v i, T (S := S) N f σ v i ↔ LAny N (partsOf f) σ v i) :
    LSim (S := S) P N true fs (Efc.removeSubsumed partsOf fs) := by
  obtain ⟨hsub, hcov⟩ := removeSubsumed_spec partsOf fs
  have key := hcov (fun g f => ∀ σ v i, T (S := S) N g σ v i → T N f σ v i) (fun _ _ _ _ h => h)
    (fun _ _ _ h1 h2 σ v i h => h2 σ v i (h1 σ v i h)) (by
      intro g hg f hf hall σ v i ht
      obtain ⟨c, hc, htc⟩ := ((hparts g hg).2 σ v i).1 ht
      obtain ⟨c', hc', heq⟩ := parts_contains hN (hparts g hg).1 hall c hc
      exact ((hparts f hf).2 σ v i).2 ⟨c', hc', (heq σ v i).1 htc⟩)
  refine ⟨fun g hg => hok g (hsub g hg), fun σ v i => ?_, fun y ⟨g, hg, hy⟩ => ⟨g, hsub g hg, hy⟩⟩
  simp only [LMeans, LAll, if_true]
  constructor
  · intro h f hf
    obtain ⟨g, hg, himp⟩ := key f hf
    exact himp σ v i (h g hg)
  · intro h g hg; exact h g (hsub g hg)

/-- Removing the disjuncts of which another one's conjuncts are a part keeps the disjunction. -/
theorem lsim_removeSubsumed_any (partsOf : Enf.TF → List Enf.TF) {fs : List Enf.TF}
    (hok : LOk (S := S) P N fs)
    (hparts : ∀ f ∈ fs, LOk (S := S) P N (partsOf f) ∧ ∀ σ v i, T (S := S) N f σ v i ↔ LAll N (partsOf f) σ v i) :
    LSim (S := S) P N false fs (Efc.removeSubsumed partsOf fs) := by
  obtain ⟨hsub, hcov⟩ := removeSubsumed_spec partsOf fs
  have key := hcov (fun g f => ∀ σ v i, T (S := S) N f σ v i → T N g σ v i) (fun _ _ _ _ h => h)
    (fun _ _ _ h1 h2 σ v i h => h1 σ v i (h2 σ v i h)) (by
      intro g hg f hf hall σ v i ht
      have hf' := ((hparts f hf).2 σ v i).1 ht
      refine ((hparts g hg).2 σ v i).2 fun c hc => ?_
      obtain ⟨c', hc', heq⟩ := parts_contains hN (hparts g hg).1 hall c hc
      exact (heq σ v i).2 (hf' c' hc'))
  refine ⟨fun g hg => hok g (hsub g hg), fun σ v i => ?_, fun y ⟨g, hg, hy⟩ => ⟨g, hsub g hg, hy⟩⟩
  simp only [LMeans, LAny, Bool.false_eq_true, if_false]
  constructor
  · rintro ⟨g, hg, ht⟩; exact ⟨g, hsub g hg, ht⟩
  · rintro ⟨f, hf, ht⟩
    obtain ⟨g, hg, himp⟩ := key f hf
    exact ⟨g, hg, himp σ v i ht⟩

omit hN in
theorem formula_mk (f : Efc.Form Efc.TVar Unit) (u : Unit) : formula (S := S) N (.mk f u) = form N f := rfl

omit hN in
theorem T_TT (u : Unit) {σ v i} : T (S := S) N (.mk .TT u) σ v i := ⟨.top, rfl, trivial⟩

omit hN in
theorem T_FF (u : Unit) {σ v i} : ¬ T (S := S) N (.mk .FF u) σ v i := by
  rintro ⟨φ, h, hs⟩; cases h; exact hs trivial

omit hN in
theorem TV_TT (u : Unit) : TV (S := S) N (.mk .TT u) = ∅ := by
  ext y; simp only [TV, formula_mk, form, Option.some.injEq, exists_eq_left', Draft.Formula.fv]; simp

omit hN in
theorem TV_FF (u : Unit) : TV (S := S) N (.mk .FF u) = ∅ := by
  ext y; simp only [TV, formula_mk, form, Option.some.injEq, exists_eq_left', UFormula.bot, Draft.Formula.fv]; simp

omit hN in
theorem form_of_mk (f : Enf.TF) : formula (S := S) N (.mk f.form ()) = formula N f := by
  obtain ⟨f, u⟩ := f; rfl

/-- The end of the conjunction case: flattening, removing duplicates and subsumed conjuncts,
    and the result. -/
theorem and_tail (s : Side) (fs1 : List Enf.TF) (hok : LOk (S := S) P N fs1) :
    let fs2 := fs1.foldl (Efc.andStep s) []
    let fs3 := Efc.stableDedup fs2
    let fs4 := Efc.removeSubsumed Efc.disjunctsOf fs3
    let r := Efc.finishAnd s fs4
    Tr (S := S) N (.mk r ()) ∧ (∀ σ v i, T (S := S) N (.mk r ()) σ v i ↔ LAll N fs1 σ v i) ∧
      TV (S := S) N (.mk r ()) ⊆ LV N fs1 ∧ acOkForm P r = true := by
  intro fs2 fs3 fs4 r
  let L : Enf.TF → List Enf.TF := fun f' => match Efc.unpr' f' with
    | .and s' fs' => if s == s' then fs' else [f']
    | .TT => []
    | _ => [f']
  have hF : ∀ acc f', Efc.andStep s acc f' = acc ++ L f' := by
    intro acc f'
    simp only [Efc.andStep, L]
    split <;> split <;> simp_all
  have h2 : LSim (S := S) P N true fs1 fs2 := by
    have : fs2 = fs1.flatMap L := by
      simp only [fs2]; rw [foldl_append _ L hF]; rfl
    rw [this]
    refine lsim_flatMap L fun f hf => ?_
    obtain ⟨hp, φ, hφ⟩ := hok f hf
    obtain ⟨form, u⟩ := f
    cases form
    case and s' fs' =>
      by_cases hs : (s == s') = true
      · dsimp only [L, Efc.unpr', Efc.F.form]
        simp only [hs, if_true]
        simp only [formula_mk, form] at hφ
        obtain ⟨htr, hsat, hfv⟩ := conj_iff fs' hφ
        simp only [acOkF, acOkForm] at hp
        refine ⟨fun g hg => ⟨acOkL_mem hp g hg, htr g hg⟩, ?_, fun σ v i => ?_⟩
        · rw [TV_of (by simpa [formula_mk, form] using hφ), hfv]; exact fun y hy => hy
        · simp only [LMeans, if_true, T_of (show formula N (.mk (.and s' fs') u) = some φ from hφ), hsat, LAll]
      · dsimp only [L, Efc.unpr', Efc.F.form]
        simp only [Bool.not_eq_true] at hs
        simp only [hs, Bool.false_eq_true, if_false]
        refine ⟨fun g hg => ?_, fun y ⟨g, hg, hy⟩ => ?_, fun σ v i => ?_⟩
        · rw [List.mem_singleton.1 hg]; exact ⟨hp, φ, hφ⟩
        · rw [List.mem_singleton.1 hg] at hy; exact hy
        · simp [LMeans, LAll]
    case TT =>
      dsimp only [L, Efc.unpr', Efc.F.form]
      refine ⟨(fun g hg => by cases hg), (fun y ⟨g, hg, _⟩ => by cases hg), fun σ v i => ?_⟩
      simp only [LMeans, LAll, if_true, List.not_mem_nil, false_imp_iff, implies_true, true_iff]
      exact T_TT u
    case pred' => simp [acOkF, acOkForm] at hp
    all_goals
      dsimp only [L, Efc.unpr', Efc.F.form]
      refine ⟨fun g hg => ?_, fun y ⟨g, hg, hy⟩ => ?_, fun σ v i => ?_⟩
      · rw [List.mem_singleton.1 hg]; exact ⟨hp, φ, hφ⟩
      · rw [List.mem_singleton.1 hg] at hy; exact hy
      · simp [LMeans, LAll]
  have h3 : LSim (S := S) P N true fs1 fs3 := h2.trans (lsim_dedup hN h2.ok)
  have h4 : LSim (S := S) P N true fs1 fs4 := by
    refine h3.trans (lsim_removeSubsumed_all hN Efc.disjunctsOf h3.ok fun f hf => ?_)
    obtain ⟨hp, φ, hφ⟩ := h3.ok f hf
    obtain ⟨form, u⟩ := f
    cases form
    case or s' gs =>
      dsimp only [Efc.disjunctsOf, Efc.unpr', Efc.F.form]
      simp only [formula_mk, form] at hφ
      obtain ⟨htr, hsat, -⟩ := disj_iff gs hφ
      simp only [acOkF, acOkForm] at hp
      refine ⟨fun g hg => ⟨acOkL_mem hp g hg, htr g hg⟩, fun σ v i => ?_⟩
      rw [T_of (show formula N (.mk (.or s' gs) u) = some φ from hφ), hsat]; rfl
    case pred' => simp [acOkF, acOkForm] at hp
    all_goals
      dsimp only [Efc.disjunctsOf, Efc.unpr', Efc.F.form]
      refine ⟨fun g hg => by rw [List.mem_singleton.1 hg]; exact ⟨hp, φ, hφ⟩, fun σ v i => ?_⟩
      simp [LAny]
  have hall : ∀ σ v i, LAll (S := S) N fs4 σ v i ↔ LAll N fs1 σ v i := fun σ v i => by
    have := h4.sem σ v i; simpa only [LMeans, if_true] using this
  have hfv : LV (S := S) N fs4 ⊆ LV N fs1 := h4.fv
  simp only [r, Efc.finishAnd]
  split
  · rename_i hff
    obtain ⟨f', hf', hff⟩ := List.any_eq_true.1 hff
    have hp' := (h4.ok _ hf').1
    obtain ⟨form, u⟩ := f'
    have : form = .FF := by
      cases form <;> simp_all [Efc.isFF, Efc.unpr', Efc.F.form, acOkF, acOkForm]
    subst this
    refine ⟨⟨_, rfl⟩, fun σ v i => ⟨fun h => (T_FF () h).elim, fun h => ?_⟩, by rw [TV_FF]; exact fun _ h => h.elim, rfl⟩
    exact (T_FF u (((hall σ v i).2 h) _ hf')).elim
  · rename_i hnff
    generalize hfs : fs4 = l at hall hfv hnff ⊢
    have hok4 : LOk (S := S) P N l := hfs ▸ h4.ok
    match l, hok4, hall, hfv with
    | [], _, hall, _ =>
      refine ⟨⟨_, rfl⟩, fun σ v i => ⟨fun _ => ?_, fun _ => T_TT ()⟩, by rw [TV_TT]; exact fun _ h => h.elim, rfl⟩
      exact (hall σ v i).1 fun f hf => by cases hf
    | [f], hok4, hall, hfv =>
      obtain ⟨hp, φ, hφ⟩ := hok4 f (.head _)
      refine ⟨⟨φ, by rw [form_of_mk]; exact hφ⟩, fun σ v i => ?_, ?_, ?_⟩
      · rw [← hall σ v i]
        simp only [LAll, List.mem_singleton, forall_eq, T, form_of_mk]
      · intro y hy
        exact hfv ⟨f, .head _, by simpa only [TV, form_of_mk] using hy⟩
      · obtain ⟨form, u⟩ := f; exact hp
    | f :: g :: rest, hok4, hall, hfv =>
      have htr : ∀ k ∈ f :: g :: rest, Tr (S := S) N k := fun k hk => (hok4 k hk).2
      obtain ⟨φ, hφ⟩ := conj_some _ htr
      obtain ⟨-, hsat, hfv'⟩ := conj_iff _ hφ
      have hφ' : formula N (.mk (.and s (f :: g :: rest)) ()) = some φ := by simpa [formula_mk, form] using hφ
      refine ⟨⟨φ, hφ'⟩, fun σ v i => ?_, ?_, ?_⟩
      · rw [T_of hφ', hsat, ← hall σ v i]; rfl
      · rw [TV_of hφ', hfv']; exact hfv
      · simp only [acOkForm]; exact acOkL_of fun k hk => (hok4 k hk).1

/-- The end of the disjunction case. -/
theorem or_tail (s : Side) (fs1 : List Enf.TF) (hok : LOk (S := S) P N fs1) :
    let fs2 := fs1.foldl (Efc.orStep s) []
    let fs3 := Efc.stableDedup fs2
    let fs4 := Efc.removeSubsumed Efc.conjunctsOf fs3
    let r := Efc.finishOr s fs4
    Tr (S := S) N (.mk r ()) ∧ (∀ σ v i, T (S := S) N (.mk r ()) σ v i ↔ LAny N fs1 σ v i) ∧
      TV (S := S) N (.mk r ()) ⊆ LV N fs1 ∧ acOkForm P r = true := by
  intro fs2 fs3 fs4 r
  let L : Enf.TF → List Enf.TF := fun f' => match Efc.unpr' f' with
    | .or s' fs' => if s == s' then fs' else [f']
    | .FF => []
    | _ => [f']
  have hF : ∀ acc f', Efc.orStep s acc f' = acc ++ L f' := by
    intro acc f'
    simp only [Efc.orStep, L]
    split <;> split <;> simp_all
  have h2 : LSim (S := S) P N false fs1 fs2 := by
    have : fs2 = fs1.flatMap L := by
      simp only [fs2]; rw [foldl_append _ L hF]; rfl
    rw [this]
    refine lsim_flatMap L fun f hf => ?_
    obtain ⟨hp, φ, hφ⟩ := hok f hf
    obtain ⟨form, u⟩ := f
    cases form
    case or s' fs' =>
      by_cases hs : (s == s') = true
      · dsimp only [L, Efc.unpr', Efc.F.form]
        simp only [hs, if_true]
        simp only [formula_mk, form] at hφ
        obtain ⟨htr, hsat, hfv⟩ := disj_iff fs' hφ
        simp only [acOkF, acOkForm] at hp
        refine ⟨fun g hg => ⟨acOkL_mem hp g hg, htr g hg⟩, ?_, fun σ v i => ?_⟩
        · rw [TV_of (by simpa [formula_mk, form] using hφ), hfv]; exact fun y hy => hy
        · simp only [LMeans, Bool.false_eq_true, if_false, T_of (show formula N (.mk (.or s' fs') u) = some φ from hφ), hsat, LAny]
      · dsimp only [L, Efc.unpr', Efc.F.form]
        simp only [Bool.not_eq_true] at hs
        simp only [hs, Bool.false_eq_true, if_false]
        refine ⟨fun g hg => ?_, fun y ⟨g, hg, hy⟩ => ?_, fun σ v i => ?_⟩
        · rw [List.mem_singleton.1 hg]; exact ⟨hp, φ, hφ⟩
        · rw [List.mem_singleton.1 hg] at hy; exact hy
        · simp [LMeans, LAny]
    case FF =>
      dsimp only [L, Efc.unpr', Efc.F.form]
      refine ⟨(fun g hg => by cases hg), (fun y ⟨g, hg, _⟩ => by cases hg), fun σ v i => ?_⟩
      simp only [LMeans, LAny, Bool.false_eq_true, if_false, List.not_mem_nil, false_and, exists_false, false_iff]
      exact T_FF u
    case pred' => simp [acOkF, acOkForm] at hp
    all_goals
      dsimp only [L, Efc.unpr', Efc.F.form]
      refine ⟨fun g hg => ?_, fun y ⟨g, hg, hy⟩ => ?_, fun σ v i => ?_⟩
      · rw [List.mem_singleton.1 hg]; exact ⟨hp, φ, hφ⟩
      · rw [List.mem_singleton.1 hg] at hy; exact hy
      · simp [LMeans, LAny]
  have h3 : LSim (S := S) P N false fs1 fs3 := h2.trans (lsim_dedup hN h2.ok)
  have h4 : LSim (S := S) P N false fs1 fs4 := by
    refine h3.trans (lsim_removeSubsumed_any hN Efc.conjunctsOf h3.ok fun f hf => ?_)
    obtain ⟨hp, φ, hφ⟩ := h3.ok f hf
    obtain ⟨form, u⟩ := f
    cases form
    case and s' gs =>
      dsimp only [Efc.conjunctsOf, Efc.unpr', Efc.F.form]
      simp only [formula_mk, form] at hφ
      obtain ⟨htr, hsat, -⟩ := conj_iff gs hφ
      simp only [acOkF, acOkForm] at hp
      refine ⟨fun g hg => ⟨acOkL_mem hp g hg, htr g hg⟩, fun σ v i => ?_⟩
      rw [T_of (show formula N (.mk (.and s' gs) u) = some φ from hφ), hsat]; rfl
    case pred' => simp [acOkF, acOkForm] at hp
    all_goals
      dsimp only [Efc.conjunctsOf, Efc.unpr', Efc.F.form]
      refine ⟨fun g hg => by rw [List.mem_singleton.1 hg]; exact ⟨hp, φ, hφ⟩, fun σ v i => ?_⟩
      simp [LAll]
  have hall : ∀ σ v i, LAny (S := S) N fs4 σ v i ↔ LAny N fs1 σ v i := fun σ v i => by
    have := h4.sem σ v i; simpa only [LMeans, Bool.false_eq_true, if_false] using this
  have hfv : LV (S := S) N fs4 ⊆ LV N fs1 := h4.fv
  simp only [r, Efc.finishOr]
  split
  · rename_i hff
    obtain ⟨f', hf', hff⟩ := List.any_eq_true.1 hff
    have hp' := (h4.ok _ hf').1
    obtain ⟨form, u⟩ := f'
    have : form = .TT := by
      cases form <;> simp_all [Efc.isTT, Efc.unpr', Efc.F.form, acOkF, acOkForm]
    subst this
    refine ⟨⟨_, rfl⟩, fun σ v i => ⟨fun _ => (hall σ v i).1 ⟨_, hf', T_TT u⟩, fun _ => T_TT ()⟩, by rw [TV_TT]; exact fun _ h => h.elim, rfl⟩
  · rename_i hnff
    generalize hfs : fs4 = l at hall hfv hnff ⊢
    have hok4 : LOk (S := S) P N l := hfs ▸ h4.ok
    match l, hok4, hall, hfv with
    | [], _, hall, _ =>
      refine ⟨⟨_, rfl⟩, fun σ v i => ⟨fun h => (T_FF () h).elim, fun h => ?_⟩, by rw [TV_FF]; exact fun _ h => h.elim, rfl⟩
      obtain ⟨f, hf, _⟩ := (hall σ v i).2 h; cases hf
    | [f], hok4, hall, hfv =>
      obtain ⟨hp, φ, hφ⟩ := hok4 f (.head _)
      refine ⟨⟨φ, by rw [form_of_mk]; exact hφ⟩, fun σ v i => ?_, ?_, ?_⟩
      · rw [← hall σ v i]
        simp only [LAny, List.mem_singleton, exists_eq_left, T, form_of_mk]
      · intro y hy
        exact hfv ⟨f, .head _, by simpa only [TV, form_of_mk] using hy⟩
      · obtain ⟨form, u⟩ := f; exact hp
    | f :: g :: rest, hok4, hall, hfv =>
      have htr : ∀ k ∈ f :: g :: rest, Tr (S := S) N k := fun k hk => (hok4 k hk).2
      obtain ⟨φ, hφ⟩ := disj_some _ htr
      obtain ⟨-, hsat, hfv'⟩ := disj_iff _ hφ
      have hφ' : formula N (.mk (.or s (f :: g :: rest)) ()) = some φ := by simpa [formula_mk, form] using hφ
      refine ⟨⟨φ, hφ'⟩, fun σ v i => ?_, ?_, ?_⟩
      · rw [T_of hφ', hsat, ← hall σ v i]; rfl
      · rw [TV_of hφ', hfv']; exact hfv
      · simp only [acOkForm]; exact acOkL_of fun k hk => (hok4 k hk).1

end EnfflashVerified
