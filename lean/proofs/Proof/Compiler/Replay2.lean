/-
  C3: the clauses that `replay` rebuilds from a derivation are covered by an alternative that
  the rules of the logic (`Logic.Rw`) derive for the formula (`replay_sound`).
-/
import Proof.Compiler.Subst
import Proof.Compiler.Next

namespace EnfflashVerified
open Draft (Vocabulary Program Item Clause Interpretation Tables REv Eval Interp rows window Col Sign SecKind DKind Term Atom Filter Val EGuard EGuards GArg Label Formula Str
  WorkingSet evalList? Enforcer DB DBOf InDB shown Event repeatUntilUnchanged)
open EnfflashVerified.EfNew (Trace Seq runA proLoop proRange iter)
open Efc Logic

variable {V : Type} {S : EnfflashCore.Sem V} {N : Names Efc.TVar V}

/-- The mode of an enforcement type: causing or suppressing. -/
def modeOf (t : Enftype) : Logic.Mode := if Enftype.isCausable t then .C else .S

/-- `t` causes or suppresses, not both. -/
def Proper (t : Enftype) : Prop := Enftype.isCausable t = !Enftype.isSuppressable t

theorem modeOf_neg {t : Enftype} (h : Proper t) (h' : Proper (Enftype.neg t)) :
    modeOf (Enftype.neg t) = (modeOf t).flip := by
  obtain ⟨a, b⟩ := t
  cases a <;> cases b <;> simp_all [Proper, modeOf, Enftype.neg, Enftype.isCausable, Enftype.isSuppressable,
    Sup.value, Cau.value, Logic.Mode.flip]

theorem modeOf_C {t : Enftype} (h : Enftype.isCausable t = true) : modeOf t = .C := by simp [modeOf, h]

theorem modeOf_S {t : Enftype} (h : Enftype.isCausable t = false) : modeOf t = .S := by simp [modeOf, h]

/-- What `replay_sound` assumes of the names, the lets and the structures. -/
structure Hyp (P : Draft.Str S.voc → Prop) (Γ : Set (Obl S.voc)) (N : Names Efc.TVar V)
    (m : Enf.LetMap) : Prop where
  dom : DomOk N
  ren : ∀ σ, P σ → RenOk (S := S) N (Enf.fixPredicateNames m) σ
  letC : ∀ (e : String) df, m.find e = some df → (N.ev e, N.ev s!"Cau_{e}", Sign.plus) ∈ Γ
  letS : ∀ (e : String) df, m.find e = some df → (N.ev e, N.ev s!"Sup_{e}", Sign.minus) ∈ Γ
  fixCau : ∀ (e : String) b, Enf.fixPredicateNames m b s!"Cau_{e}" = s!"Cau_{e}"
  fixSup : ∀ (e : String) b, Enf.fixPredicateNames m b s!"Sup_{e}" = s!"Sup_{e}"
  fixIdem : FixIdem m

/-- The conclusion of `replay_sound` for the derivation `d`. -/
def RS (P : Draft.Str S.voc → Prop) (Γ : Set (Obl S.voc)) (N : Names Efc.TVar V) (ctx : Enf.Ctx)
    (m : Enf.LetMap) (d : Enf.Deriv) : Prop :=
  ∀ (t : Enftype) (f : Enf.TF) (cs : List Enf.Clause) (φ : UFormula S.voc),
    Enf.replay ctx m t f d = some cs → f.plain = true → formula N f = some φ → Set.InjOn N.var (Vs f) →
    Proper t ∧ ∃ 𝒞 : Logic.CSet S.voc, Rw Γ P (modeOf t) φ 𝒞 ∧ ∃ C ∈ 𝒞, Covers P N ctx m C cs

theorem fix_none {m : Enf.LetMap} {e : String} (h : m.find e = none) (b : Bool) :
    Enf.fixPredicateNames m b e = e := by
  simp [Enf.fixPredicateNames, h]

theorem triggerFormula_make (f : Enf.TF) : EF.triggerFormula (Enf.Trigger.make f) = f := rfl

theorem covers_one {P : Draft.Str S.voc → Prop} {m : Enf.LetMap} {c : LClause S.voc}
    {cl : Enf.Clause} {e : Enf.Effect} (he : e ∈ cl.effects) (h : Corr P N ctx m c cl e) :
    Covers P N ctx m {c} [cl] := by
  intro c' hc'; rw [Set.mem_singleton_iff] at hc'; subst hc'
  exact ⟨cl, .head _, e, he, h⟩

/-- The clause of a leaf with an unconditional trigger. -/
theorem corr_top {P : Draft.Str S.voc → Prop} {m : Enf.LetMap} {α : Sign} {r : String}
    {ts : List Enf.TT} {e : Enf.Effect} (hec : EffCorr (S := S) N ctx m e (.now α (N.ev r) (terms N ts)))
    (hfix : Enf.Effect.mapPredicate (Enf.fixPredicateNames m) e = e) :
    Corr P N ctx m ⟨.top, .now α (N.ev r) (terms N ts)⟩ ⟨Enf.Trigger.make (Enf.mkF .TT), [e], []⟩ e :=
  ⟨rfl, hec, hfix, .top, rfl, fun _ h => h.elim, fun _ _ _ _ h => h⟩

/-- The clause of a leaf triggered by its event. -/
theorem corr_pred {P : Draft.Str S.voc → Prop} {m : Enf.LetMap} {α : Sign} {r q : String}
    {ts : List Enf.TT} {e : Enf.Effect} {f : Enf.TF} (hf : f.form = .pred q ts) (hp : f.plain = true)
    (hec : EffCorr (S := S) N ctx m e (.now α (N.ev r) (terms N ts)))
    (hfix : Enf.Effect.mapPredicate (Enf.fixPredicateNames m) e = e) :
    Corr P N ctx m ⟨.pred (N.ev q) (terms N ts), .now α (N.ev r) (terms N ts)⟩ ⟨Enf.Trigger.make f, [e], []⟩ e := by
  refine ⟨by rw [triggerFormula_make]; exact hp, hec, hfix, .pred (N.ev q) (terms N ts), ?_,
    fun y hy => .inl hy, fun _ _ _ _ h => h⟩
  rw [triggerFormula_make, formula_form, hf]; rfl

theorem covers_relabel {P : Draft.Str S.voc → Prop} {m : Enf.LetMap} {C : Set (LClause S.voc)}
    {cs : List Enf.Clause} (h : Covers P N ctx m C cs) (s : String) :
    Covers P N ctx m C (cs.map fun cl => { trigger := cl.trigger, effects := cl.effects, labels := s :: cl.labels }) := by
  intro c hc
  obtain ⟨cl, hcl, e, he, hcorr⟩ := h c hc
  exact ⟨_, List.mem_map.2 ⟨cl, hcl, rfl⟩, e, he, hcorr⟩

theorem sizeOf_one (d : Enf.Deriv) : (measure (sizeOf : Enf.Deriv → ℕ)).rel d (.one d) := by
  show sizeOf d < sizeOf (Enf.Deriv.one d); simp
theorem sizeOf_pick (k : ℕ) (d : Enf.Deriv) : (measure (sizeOf : Enf.Deriv → ℕ)).rel d (.pick k d) := by
  show sizeOf d < sizeOf (Enf.Deriv.pick k d); simp
theorem sizeOf_ev (h : Option Enf.Held) (d : Enf.Deriv) : (measure (sizeOf : Enf.Deriv → ℕ)).rel d (.ev h d) := by
  show sizeOf d < sizeOf (Enf.Deriv.ev h d); simp

/-- What the induction gives for the parts of a conjunction or disjunction. -/
def PartsIH (P : Draft.Str S.voc → Prop) (Γ : Set (Obl S.voc)) (N : Names Efc.TVar V) (ctx : Enf.Ctx)
    (m : Enf.LetMap) (t : Enftype) (fs : List Enf.TF) (ds : List Enf.Deriv) : Prop :=
  ∀ p ∈ fs.zip ds, ∀ (cs : List Enf.Clause) (φ : UFormula S.voc), Enf.replay ctx m t p.1 p.2 = some cs →
    p.1.plain = true → formula N p.1 = some φ →
    Proper t ∧ ∃ 𝒞 : Logic.CSet S.voc, Rw Γ P (modeOf t) φ 𝒞 ∧ ∃ C ∈ 𝒞, Covers P N ctx m C cs

theorem PartsIH.tail {P : Draft.Str S.voc → Prop} {Γ : Set (Obl S.voc)} {ctx : Enf.Ctx} {m : Enf.LetMap}
    {t : Enftype} {f : Enf.TF} {fs : List Enf.TF} {d : Enf.Deriv} {ds : List Enf.Deriv}
    (h : PartsIH P Γ N ctx m t (f :: fs) (d :: ds)) : PartsIH P Γ N ctx m t fs ds :=
  fun p hp => h p (List.mem_cons_of_mem _ hp)

/-- Causing a conjunction: one alternative of each conjunct, together. -/
theorem conj_tensor {P : Draft.Str S.voc → Prop} {Γ : Set (Obl S.voc)} {ctx : Enf.Ctx} {m : Enf.LetMap}
    {t : Enftype} (hmode : modeOf t = .C) :
    ∀ (fs : List Enf.TF) (ds : List Enf.Deriv) (css : List (List Enf.Clause)) {φ : UFormula S.voc},
    PartsIH P Γ N ctx m t fs ds → fs.length = ds.length →
    (fs.zip ds).mapM (fun p => Enf.replay ctx m t p.1 p.2) = some css → Efc.F.plainList fs = true →
    conj N fs = some φ → ∃ 𝒞 : Logic.CSet S.voc, Rw Γ P .C φ 𝒞 ∧ ∃ C ∈ 𝒞, Covers P N ctx m C css.flatten
  | [], [], css, φ, _, _, h, _, hφ => by
    simp only [List.zip_nil_left, List.mapM_nil, pure, Option.some.injEq] at h; subst h
    cases hφ
    exact ⟨{∅}, .top, ∅, rfl, covers_empty _⟩
  | [f], [d], css, φ, ih, _, h, hp, hφ => by
    simp only [List.zip_cons_cons, List.zip_nil_left, List.mapM_cons, List.mapM_nil, Option.pure_def,
      Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨cs, hcs, _, rfl, rfl⟩ := h
    simp only [Efc.F.plainList, Bool.and_true] at hp
    obtain ⟨-, 𝒞, hr, C, hC, hcov⟩ := ih (f, d) (.head _) cs φ hcs hp hφ
    rw [hmode] at hr
    exact ⟨𝒞, hr, C, hC, by simpa using hcov⟩
  | f :: f2 :: fs, d :: d2 :: ds, css, φ, ih, hl, h, hp, hφ => by
    simp only [List.zip_cons_cons, List.mapM_cons, Option.pure_def, Option.bind_eq_bind,
      Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨cs, hcs, css', hcss', rfl⟩ := h
    simp only [Efc.F.plainList, Bool.and_eq_true] at hp
    simp only [conj, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hφ
    obtain ⟨φ1, h1, φ2, h2, rfl⟩ := hφ
    obtain ⟨-, 𝒞₁, hr1, C₁, hC₁, hcov1⟩ := ih (f, d) (.head _) cs φ1 hcs hp.1 h1
    rw [hmode] at hr1
    have hrest : (f2 :: fs).zip (d2 :: ds) = (f2, d2) :: fs.zip ds := rfl
    obtain ⟨𝒞₂, hr2, C₂, hC₂, hcov2⟩ := conj_tensor hmode (f2 :: fs) (d2 :: ds) css' ih.tail
      (by simpa using hl) (by rw [hrest, List.mapM_cons]; simpa [Option.bind_eq_some_iff] using hcss')
      (by simpa [Efc.F.plainList] using hp.2) h2
    refine ⟨tensor 𝒞₁ 𝒞₂, .andC hr1 hr2, C₁ ∪ C₂, ⟨C₁, hC₁, C₂, hC₂, rfl⟩, ?_⟩
    simpa using covers_union hcov1 hcov2
  | [], _ :: _, _, _, _, hl, _, _, _ => by simp at hl
  | _ :: _, [], _, _, _, hl, _, _, _ => by simp at hl
  | [_], _ :: _ :: _, _, _, _, hl, _, _, _ => by simp at hl
  | _ :: _ :: _, [_], _, _, _, hl, _, _, _ => by simp at hl

/-- Suppressing a disjunction: one alternative of each disjunct, together. -/
theorem disj_tensor {P : Draft.Str S.voc → Prop} {Γ : Set (Obl S.voc)} {ctx : Enf.Ctx} {m : Enf.LetMap}
    {t : Enftype} (hmode : modeOf t = .S) :
    ∀ (fs : List Enf.TF) (ds : List Enf.Deriv) (css : List (List Enf.Clause)) {φ : UFormula S.voc},
    PartsIH P Γ N ctx m t fs ds → fs.length = ds.length →
    (fs.zip ds).mapM (fun p => Enf.replay ctx m t p.1 p.2) = some css → Efc.F.plainList fs = true →
    disj N fs = some φ → ∃ 𝒞 : Logic.CSet S.voc, Rw Γ P .S φ 𝒞 ∧ ∃ C ∈ 𝒞, Covers P N ctx m C css.flatten
  | [], [], css, φ, _, _, h, _, hφ => by
    simp only [List.zip_nil_left, List.mapM_nil, pure, Option.some.injEq] at h; subst h
    cases hφ
    exact ⟨{∅}, .neg .top, ∅, rfl, covers_empty _⟩
  | [f], [d], css, φ, ih, _, h, hp, hφ => by
    simp only [List.zip_cons_cons, List.zip_nil_left, List.mapM_cons, List.mapM_nil, Option.pure_def,
      Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨cs, hcs, _, rfl, rfl⟩ := h
    simp only [Efc.F.plainList, Bool.and_true] at hp
    obtain ⟨-, 𝒞, hr, C, hC, hcov⟩ := ih (f, d) (.head _) cs φ hcs hp hφ
    rw [hmode] at hr
    exact ⟨𝒞, hr, C, hC, by simpa using hcov⟩
  | f :: f2 :: fs, d :: d2 :: ds, css, φ, ih, hl, h, hp, hφ => by
    simp only [List.zip_cons_cons, List.mapM_cons, Option.pure_def, Option.bind_eq_bind,
      Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨cs, hcs, css', hcss', rfl⟩ := h
    simp only [Efc.F.plainList, Bool.and_eq_true] at hp
    simp only [disj, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hφ
    obtain ⟨φ1, h1, φ2, h2, rfl⟩ := hφ
    obtain ⟨-, 𝒞₁, hr1, C₁, hC₁, hcov1⟩ := ih (f, d) (.head _) cs φ1 hcs hp.1 h1
    rw [hmode] at hr1
    have hrest : (f2 :: fs).zip (d2 :: ds) = (f2, d2) :: fs.zip ds := rfl
    obtain ⟨𝒞₂, hr2, C₂, hC₂, hcov2⟩ := disj_tensor hmode (f2 :: fs) (d2 :: ds) css' ih.tail
      (by simpa using hl) (by rw [hrest, List.mapM_cons]; simpa [Option.bind_eq_some_iff] using hcss')
      (by simpa [Efc.F.plainList] using hp.2) h2
    refine ⟨tensor 𝒞₁ 𝒞₂, .neg (.andC (.neg hr1) (.neg hr2)), C₁ ∪ C₂, ⟨C₁, hC₁, C₂, hC₂, rfl⟩, ?_⟩
    simpa using covers_union hcov1 hcov2
  | [], _ :: _, _, _, _, hl, _, _, _ => by simp at hl
  | _ :: _, [], _, _, _, hl, _, _, _ => by simp at hl
  | [_], _ :: _ :: _, _, _, _, hl, _, _, _ => by simp at hl
  | _ :: _ :: _, [_], _, _, _, hl, _, _, _ => by simp at hl

/-- The others of the list `fs` but the `k`-th fail. -/
def QNeg (N : Names Efc.TVar V) (fs : List Enf.TF) (k : ℕ) (σ : Draft.Str S.voc) (w : (S.voc.𝕍 → S.voc.𝔻)) (i : ℕ) : Prop :=
  ∀ j (hj : j < fs.length), j ≠ k → ¬ T N fs[j] σ w i

/-- The others of the list `fs` but the `k`-th hold. -/
def QPos (N : Names Efc.TVar V) (fs : List Enf.TF) (k : ℕ) (σ : Draft.Str S.voc) (w : (S.voc.𝕍 → S.voc.𝔻)) (i : ℕ) : Prop :=
  ∀ j (hj : j < fs.length), j ≠ k → T N fs[j] σ w i

/-- The free variables of the others. -/
def XO (N : Names Efc.TVar V) (fs : List Enf.TF) (k : ℕ) : Set S.voc.𝕍 :=
  {y | ∃ j, ∃ hj : j < fs.length, j ≠ k ∧ y ∈ TV (S := S) N fs[j]}

/-- Causing the `k`-th disjunct, where the others fail, causes the disjunction. -/
theorem disj_pick {P : Draft.Str S.voc → Prop} {Γ : Set (Obl S.voc)} {φk : UFormula S.voc}
    {𝒞 : Logic.CSet S.voc} {C : Set (LClause S.voc)} (hr : Rw Γ P .C φk 𝒞) (hC : C ∈ 𝒞) :
    ∀ (fs : List Enf.TF) (k : ℕ) (g : Enf.TF) {φ : UFormula S.voc}, fs[k]? = some g → formula N g = some φk →
    disj N fs = some φ → ∃ (𝒞' : Logic.CSet S.voc) (C' : Set (LClause S.voc)), Rw Γ P .C φ 𝒞' ∧ C' ∈ 𝒞' ∧
      RelQ P C' C (QNeg N fs k) (XO N fs k)
  | [f], 0, g, φ, hk, hg, hφ => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hk; subst hk
    simp only [disj] at hφ; rw [hg] at hφ; cases hφ
    refine ⟨𝒞, C, hr, hC, (RelQ.refl P C).mono (fun σ w i _ j hj hjk => ?_) ?_⟩
    · simp at hj; omega
    · rintro y ⟨j, hj, hjk, -⟩; simp at hj; omega
  | f :: f2 :: fs, 0, g, φ, hk, hg, hφ => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hk; subst hk
    simp only [disj, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hφ
    obtain ⟨φ1, h1, φ2, h2, rfl⟩ := hφ
    rw [hg] at h1; cases h1
    obtain ⟨-, hsat2, hfv2⟩ := disj_iff (f2 :: fs) (by simpa [disj] using h2)
    refine ⟨_, _, .neg (.andSL (.neg hr)), ⟨C, hC, rfl⟩, (filt_rel P).mono (fun σ w i h j hj hjk => ?_) ?_⟩
    · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      intro ht
      exact h ((hsat2 σ w i).2 ⟨_, List.getElem_mem (by simpa using hj), ht⟩)
    · rintro y ⟨j, hj, hjk, hy⟩
      obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      show y ∈ (Draft.Formula.neg _).fv
      simp only [Draft.Formula.fv]
      rw [hfv2]; exact ⟨_, List.getElem_mem (by simpa using hj), hy⟩
  | f :: f2 :: fs, k + 1, g, φ, hk, hg, hφ => by
    simp only [List.getElem?_cons_succ] at hk
    simp only [disj, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hφ
    obtain ⟨φ1, h1, φ2, h2, rfl⟩ := hφ
    obtain ⟨𝒞'', C'', hr'', hC'', hrel''⟩ := disj_pick hr hC (f2 :: fs) k g hk hg (by simpa [disj] using h2)
    refine ⟨_, _, .neg (.andSR (.neg hr'')), ⟨C'', hC'', rfl⟩,
      ((filt_rel P).trans hrel'').mono (fun σ w i h j hj hjk => ?_) ?_⟩
    · rcases j with _ | j
      · intro ht; exact h.2 ((T_of h1).1 ht)
      · exact h.1 j (by simpa using hj) (by omega)
    · rintro y ⟨j, hj, hjk, hy⟩
      rcases j with _ | j
      · exact .inr (by simp only [List.getElem_cons_zero] at hy; rw [TV_of h1] at hy; exact hy)
      · exact .inl ⟨j, by simpa using hj, by omega, hy⟩
  | [], _, _, _, hk, _, _ => by simp at hk
  | [_], _ + 1, _, _, hk, _, _ => by simp at hk

/-- Suppressing the `k`-th conjunct, where the others hold, suppresses the conjunction. -/
theorem conj_pick {P : Draft.Str S.voc → Prop} {Γ : Set (Obl S.voc)} {φk : UFormula S.voc}
    {𝒞 : Logic.CSet S.voc} {C : Set (LClause S.voc)} (hr : Rw Γ P .S φk 𝒞) (hC : C ∈ 𝒞) :
    ∀ (fs : List Enf.TF) (k : ℕ) (g : Enf.TF) {φ : UFormula S.voc}, fs[k]? = some g → formula N g = some φk →
    conj N fs = some φ → ∃ (𝒞' : Logic.CSet S.voc) (C' : Set (LClause S.voc)), Rw Γ P .S φ 𝒞' ∧ C' ∈ 𝒞' ∧
      RelQ P C' C (QPos N fs k) (XO N fs k)
  | [f], 0, g, φ, hk, hg, hφ => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hk; subst hk
    simp only [conj] at hφ; rw [hg] at hφ; cases hφ
    refine ⟨𝒞, C, hr, hC, (RelQ.refl P C).mono (fun σ w i _ j hj hjk => ?_) ?_⟩
    · simp at hj; omega
    · rintro y ⟨j, hj, hjk, -⟩; simp at hj; omega
  | f :: f2 :: fs, 0, g, φ, hk, hg, hφ => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hk; subst hk
    simp only [conj, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hφ
    obtain ⟨φ1, h1, φ2, h2, rfl⟩ := hφ
    rw [hg] at h1; cases h1
    obtain ⟨-, hsat2, hfv2⟩ := conj_iff (f2 :: fs) (by simpa [conj] using h2)
    refine ⟨_, _, .andSL hr, ⟨C, hC, rfl⟩, (filt_rel P).mono (fun σ w i h j hj hjk => ?_) ?_⟩
    · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      exact (hsat2 σ w i).1 h _ (List.getElem_mem (by simpa using hj))
    · rintro y ⟨j, hj, hjk, hy⟩
      obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      rw [hfv2]; exact ⟨_, List.getElem_mem (by simpa using hj), hy⟩
  | f :: f2 :: fs, k + 1, g, φ, hk, hg, hφ => by
    simp only [List.getElem?_cons_succ] at hk
    simp only [conj, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hφ
    obtain ⟨φ1, h1, φ2, h2, rfl⟩ := hφ
    obtain ⟨𝒞'', C'', hr'', hC'', hrel''⟩ := conj_pick hr hC (f2 :: fs) k g hk hg (by simpa [conj] using h2)
    refine ⟨_, _, .andSR hr'', ⟨C'', hC'', rfl⟩,
      ((filt_rel P).trans hrel'').mono (fun σ w i h j hj hjk => ?_) ?_⟩
    · rcases j with _ | j
      · exact (T_of h1).2 h.2
      · exact h.1 j (by simpa using hj) (by omega)
    · rintro y ⟨j, hj, hjk, hy⟩
      rcases j with _ | j
      · exact .inr (by simp only [List.getElem_cons_zero] at hy; rw [TV_of h1] at hy; exact hy)
      · exact .inl ⟨j, by simpa using hj, by omega, hy⟩
  | [], _, _, _, hk, _, _ => by simp at hk
  | [_], _ + 1, _, _, hk, _, _ => by simp at hk

theorem formula_negF {f : Enf.TF} {φ : UFormula S.voc} (h : formula N f = some φ) :
    formula N (Enf.negF f) = some (.neg φ) := by
  simp [Enf.negF, Enf.mkF, formula, form, h]

theorem plain_negF (f : Enf.TF) : (Enf.negF f).plain = f.plain := by
  simp [Enf.negF, Enf.mkF, Efc.F.plain, Efc.Form.plain]

theorem idx_tail {α : Type} {fs : List α} {e : α} (h : e ∈ fs.tail) :
    ∃ j, ∃ hj : j < fs.length, j ≠ 0 ∧ fs[j] = e := by
  cases fs with
  | nil => cases h
  | cons a fs =>
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem h
    simp only [List.tail_cons] at hj ⊢
    exact ⟨j + 1, by simp; omega, by omega, rfl⟩

theorem idx_dropLast {α : Type} {fs : List α} {e : α} (h : e ∈ fs.dropLast) :
    ∃ j, ∃ hj : j < fs.length, j ≠ fs.length - 1 ∧ fs[j] = e := by
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem h
  simp only [List.length_dropLast] at hj
  exact ⟨j, by omega, by omega, by simp [List.getElem_dropLast]⟩

theorem idx_others {α : Type} {fs : List α} {k : ℕ} {e : α} (h : e ∈ (fs.take k).reverse ++ fs.drop (k + 1)) :
    ∃ j, ∃ hj : j < fs.length, j ≠ k ∧ fs[j] = e := by
  rcases List.mem_append.1 h with h | h
  · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (List.mem_reverse.1 h)
    simp only [List.length_take] at hj
    exact ⟨j, by omega, by omega, by simp⟩
  · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem h
    simp only [List.length_drop] at hj
    exact ⟨k + 1 + j, by omega, by omega, by simp⟩

/-- The extra filters `¬f` for the others `f` of the list. -/
theorem filtQ_neg (hN : DomOk N) (fs : List Enf.TF) (k : ℕ) (ys : List Enf.TF)
    (hys : ∀ e ∈ ys, ∃ j, ∃ hj : j < fs.length, j ≠ k ∧ fs[j] = e)
    (hok : ∀ f ∈ fs, f.plain = true ∧ Tr (S := S) N f) :
    FiltQ N (fun flt => Enf.andN (flt :: ys.map Enf.negF)) (QNeg (S := S) N fs k) (XO N fs k) := by
  refine andN_filter hN _ (fun e he => ?_) (fun σ w i hQ e he => ?_) (fun e he => ?_)
  · obtain ⟨f, hf, rfl⟩ := List.mem_map.1 he
    obtain ⟨j, hj, -, rfl⟩ := hys f hf
    obtain ⟨hp, φ, hφ⟩ := hok _ (List.getElem_mem hj)
    exact ⟨by rw [plain_negF]; exact hp, _, formula_negF hφ⟩
  · obtain ⟨f, hf, rfl⟩ := List.mem_map.1 he
    obtain ⟨j, hj, hjk, rfl⟩ := hys f hf
    obtain ⟨-, φ, hφ⟩ := hok _ (List.getElem_mem hj)
    rw [T_of (formula_negF hφ)]
    exact fun hs => hQ j hj hjk ((T_of hφ).2 hs)
  · obtain ⟨f, hf, rfl⟩ := List.mem_map.1 he
    obtain ⟨j, hj, hjk, rfl⟩ := hys f hf
    obtain ⟨-, φ, hφ⟩ := hok _ (List.getElem_mem hj)
    intro y hy
    rw [TV_of (formula_negF hφ)] at hy
    exact ⟨j, hj, hjk, by rw [TV_of hφ]; exact hy⟩

/-- The extra filters `f` for the others `f` of the list. -/
theorem filtQ_pos (hN : DomOk N) (fs : List Enf.TF) (k : ℕ) (ys : List Enf.TF)
    (hys : ∀ e ∈ ys, ∃ j, ∃ hj : j < fs.length, j ≠ k ∧ fs[j] = e)
    (hok : ∀ f ∈ fs, f.plain = true ∧ Tr (S := S) N f) :
    FiltQ N (fun flt => Enf.andN (flt :: ys)) (QPos (S := S) N fs k) (XO N fs k) := by
  refine andN_filter hN _ (fun e he => ?_) (fun σ w i hQ e he => ?_) (fun e he => ?_)
  · obtain ⟨j, hj, -, rfl⟩ := hys e he
    exact hok _ (List.getElem_mem hj)
  · obtain ⟨j, hj, hjk, rfl⟩ := hys e he
    exact hQ j hj hjk
  · obtain ⟨j, hj, hjk, rfl⟩ := hys e he
    exact fun y hy => ⟨j, hj, hjk, hy⟩

theorem okList {fs : List Enf.TF} (hp : Efc.F.plainList fs = true) (htr : ∀ f ∈ fs, Tr (S := S) N f) :
    ∀ f ∈ fs, f.plain = true ∧ Tr (S := S) N f := fun f hf => ⟨plainList_mem hp f hf, htr f hf⟩

/-- What the induction gives for one subformula. -/
def SubIH (P : Draft.Str S.voc → Prop) (Γ : Set (Obl S.voc)) (N : Names Efc.TVar V) (ctx : Enf.Ctx)
    (m : Enf.LetMap) (t : Enftype) (g : Enf.TF) (d : Enf.Deriv) : Prop :=
  ∀ (cs : List Enf.Clause) (φ : UFormula S.voc), Enf.replay ctx m t g d = some cs → g.plain = true →
    formula N g = some φ → Proper t ∧ ∃ 𝒞 : Logic.CSet S.voc, Rw Γ P (modeOf t) φ 𝒞 ∧ ∃ C ∈ 𝒞, Covers P N ctx m C cs

/-- Causing the disjunct `g` of `L`, filtered by the failure of the others `ys`. -/
theorem or_case {P : Draft.Str S.voc → Prop} {Γ : Set (Obl S.voc)} {m : Enf.LetMap} (H : Hyp P Γ N m)
    {ctx : Enf.Ctx} {t : Enftype} (hc : Enftype.isCausable t = true) (hs : Enftype.isSuppressable t = false)
    (L : List Enf.TF) (k : ℕ) (g : Enf.TF) (ys : List Enf.TF) (hk : L[k]? = some g)
    (hys : ∀ e ∈ ys, ∃ j, ∃ hj : j < L.length, j ≠ k ∧ L[j] = e) {φ : UFormula S.voc} (hφ : disj N L = some φ)
    (hpl : Efc.F.plainList L = true) {d : Enf.Deriv} (ih : SubIH P Γ N ctx m t g d) {cs1 : List Enf.Clause}
    (h1 : Enf.replay ctx m t g d = some cs1) :
    Proper t ∧ ∃ 𝒞 : Logic.CSet S.voc, Rw Γ P (modeOf t) φ 𝒞 ∧
      ∃ C ∈ 𝒞, Covers P N ctx m C (Enf.filterCls (fun flt => Enf.andN (flt :: ys.map Enf.negF)) cs1) := by
  have htr := (disj_iff L hφ).1
  have hgL : g ∈ L := List.mem_of_getElem? hk
  obtain ⟨φg, hφg⟩ := htr g hgL
  obtain ⟨-, 𝒞, hr, C, hC, hcov⟩ := ih cs1 φg h1 (plainList_mem hpl g hgL) hφg
  rw [modeOf_C hc] at hr
  obtain ⟨𝒞', C', hr', hC', hrel⟩ := disj_pick hr hC L k g hk hφg hφ
  exact ⟨by simp [Proper, hc, hs], 𝒞', by rw [modeOf_C hc]; exact hr', C', hC',
    covers_filterCls hcov _ hrel (filtQ_neg H.dom L k ys hys (okList hpl htr))⟩

/-- Suppressing the conjunct `g` of `L`, filtered by the others `ys`. -/
theorem and_case {P : Draft.Str S.voc → Prop} {Γ : Set (Obl S.voc)} {m : Enf.LetMap} (H : Hyp P Γ N m)
    {ctx : Enf.Ctx} {t : Enftype} (hc : Enftype.isCausable t = false) (hs : Enftype.isSuppressable t = true)
    (L : List Enf.TF) (k : ℕ) (g : Enf.TF) (ys : List Enf.TF) (hk : L[k]? = some g)
    (hys : ∀ e ∈ ys, ∃ j, ∃ hj : j < L.length, j ≠ k ∧ L[j] = e) {φ : UFormula S.voc} (hφ : conj N L = some φ)
    (hpl : Efc.F.plainList L = true) {d : Enf.Deriv} (ih : SubIH P Γ N ctx m t g d) {cs1 : List Enf.Clause}
    (h1 : Enf.replay ctx m t g d = some cs1) :
    Proper t ∧ ∃ 𝒞 : Logic.CSet S.voc, Rw Γ P (modeOf t) φ 𝒞 ∧
      ∃ C ∈ 𝒞, Covers P N ctx m C (Enf.filterCls (fun flt => Enf.andN (flt :: ys)) cs1) := by
  have htr := (conj_iff L hφ).1
  have hgL : g ∈ L := List.mem_of_getElem? hk
  obtain ⟨φg, hφg⟩ := htr g hgL
  obtain ⟨-, 𝒞, hr, C, hC, hcov⟩ := ih cs1 φg h1 (plainList_mem hpl g hgL) hφg
  rw [modeOf_S hc] at hr
  obtain ⟨𝒞', C', hr', hC', hrel⟩ := conj_pick hr hC L k g hk hφg hφ
  exact ⟨by simp [Proper, hc, hs], 𝒞', by rw [modeOf_S hc]; exact hr', C', hC',
    covers_filterCls hcov _ hrel (filtQ_pos H.dom L k ys hys (okList hpl htr))⟩

/-- The extra filter of one formula `x` (or its negation) of meaning `χ`. -/
theorem filtQ_one (hN : DomOk N) {x : Enf.TF} {χ : UFormula S.voc} (hx : formula N x = some χ)
    (hp : x.plain = true) : FiltQ N (fun flt => Enf.andN [flt, x]) (fun σ w i => χ.sat σ w i) χ.fv :=
  andN_filter hN [x] (fun e he => by rw [List.mem_singleton.1 he]; exact ⟨hp, χ, hx⟩)
    (fun σ w i h e he => by rw [List.mem_singleton.1 he]; exact (T_of hx).2 h)
    (fun e he => by rw [List.mem_singleton.1 he, TV_of hx])

theorem imp_inv {s : Side} {g h : Enf.TF} {φ : UFormula S.voc} (hφ : form N (.imp s g h) = some φ) :
    ∃ φg φh, formula N g = some φg ∧ formula N h = some φh ∧ φ = UFormula.imp φg φh := by
  simp only [form, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hφ
  obtain ⟨φg, hg, φh, hh, rfl⟩ := hφ
  exact ⟨φg, φh, hg, hh, rfl⟩

/-- Causing `g → h` by suppressing `g` where `h` fails. -/
theorem impL_case {P : Draft.Str S.voc → Prop} {Γ : Set (Obl S.voc)} {m : Enf.LetMap} (H : Hyp P Γ N m)
    {ctx : Enf.Ctx} {t : Enftype} (hc : Enftype.isCausable t = true) (hs : Enftype.isSuppressable t = false)
    {g h : Enf.TF} {φg φh : UFormula S.voc} (hg : formula N g = some φg) (hh : formula N h = some φh)
    (hpg : g.plain = true) (hph : h.plain = true) {d : Enf.Deriv} (ih : SubIH P Γ N ctx m (Enftype.neg t) g d)
    {cs1 : List Enf.Clause} (h1 : Enf.replay ctx m (Enftype.neg t) g d = some cs1) :
    Proper t ∧ ∃ 𝒞 : Logic.CSet S.voc, Rw Γ P (modeOf t) (UFormula.imp φg φh) 𝒞 ∧
      ∃ C ∈ 𝒞, Covers P N ctx m C (Enf.filterCls (fun flt => Enf.andN [flt, Enf.negF h]) cs1) := by
  have hpr : Proper t := by simp [Proper, hc, hs]
  obtain ⟨hpr', 𝒞, hr, C, hC, hcov⟩ := ih cs1 φg h1 hpg hg
  rw [modeOf_neg hpr hpr', modeOf_C hc] at hr
  refine ⟨hpr, filt (.neg φh) 𝒞, by rw [modeOf_C hc]; exact .neg (.andSL hr), _, ⟨C, hC, rfl⟩,
    covers_filterCls hcov _ (filt_rel P) (filtQ_one H.dom (formula_negF hh) (by rw [plain_negF]; exact hph))⟩

/-- Causing `g → h` by causing `h` where `g` holds. -/
theorem impR_case {P : Draft.Str S.voc → Prop} {Γ : Set (Obl S.voc)} {m : Enf.LetMap} (H : Hyp P Γ N m)
    {ctx : Enf.Ctx} {t : Enftype} (hc : Enftype.isCausable t = true) (hs : Enftype.isSuppressable t = false)
    {g h : Enf.TF} {φg φh : UFormula S.voc} (hg : formula N g = some φg) (hh : formula N h = some φh)
    (hpg : g.plain = true) (hph : h.plain = true) {d : Enf.Deriv} (ih : SubIH P Γ N ctx m t h d)
    {cs1 : List Enf.Clause} (h1 : Enf.replay ctx m t h d = some cs1) :
    Proper t ∧ ∃ 𝒞 : Logic.CSet S.voc, Rw Γ P (modeOf t) (UFormula.imp φg φh) 𝒞 ∧
      ∃ C ∈ 𝒞, Covers P N ctx m C (Enf.filterCls (fun flt => Enf.andN [flt, g]) cs1) := by
  have hpr : Proper t := by simp [Proper, hc, hs]
  obtain ⟨-, 𝒞, hr, C, hC, hcov⟩ := ih cs1 φh h1 hph hh
  rw [modeOf_C hc] at hr
  refine ⟨hpr, filt φg 𝒞, by rw [modeOf_C hc]; exact .neg (.andSR (.neg hr)), _, ⟨C, hC, rfl⟩,
    covers_filterCls hcov _ (filt_rel P) (filtQ_one H.dom hg hpg)⟩

theorem sizeOf_all2 (d1 d2 : Enf.Deriv) :
    (measure (sizeOf : Enf.Deriv → ℕ)).rel d1 (.all [d1, d2]) ∧
      (measure (sizeOf : Enf.Deriv → ℕ)).rel d2 (.all [d1, d2]) := by
  constructor <;> (show sizeOf _ < sizeOf (Enf.Deriv.all [d1, d2]); simp; omega)

theorem until_inv {s : Side} {i : Efc.Interval} {g h : Enf.TF} {φ : UFormula S.voc}
    (hφ : form N (.until s i g h) = some φ) :
    ∃ I φg φh, interval i = some I ∧ formula N g = some φg ∧ formula N h = some φh ∧ φ = .«until» I φg φh := by
  simp only [form, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hφ
  obtain ⟨I, hI, φg, hg, φh, hh, rfl⟩ := hφ
  exact ⟨I, φg, φh, hI, hg, hh, rfl⟩

/-- `φ U_I ψ` fails where `φ ∨ ψ` does. -/
theorem until_or_clean {φ ψ : UFormula S.voc} (G : Set S.voc.𝕍) (h : Logic.Clean (.«until» I φ ψ) G) :
    Logic.Clean (UFormula.or φ ψ) G := by
  obtain ⟨h1, h2⟩ := h
  simp only [UFormula.or, Logic.Clean, Draft.Formula.fv]
  refine ⟨h1.mono φ ?_, h2.mono ψ ?_⟩ <;> intro y hy <;> simp only [Set.mem_union] at hy ⊢ <;> tauto

theorem vs_form (f : Enf.TF) : Vs f = VsF f.form := by cases f; rfl

-- A part of the formula has no more variables.
set_option hygiene false in
macro "vsub" : tactic => `(tactic| (rw [vs_form f, hform]; intro z hz; simp only [Vs, VsF, VsL, Set.mem_union, Set.mem_insert_iff, Set.mem_empty_iff_false] at hz ⊢; tauto))

theorem replay_sound {P : Draft.Str S.voc → Prop} {Γ : Set (Obl S.voc)} {m : Enf.LetMap}
    (H : Hyp P Γ N m) (ctx : Enf.Ctx) : ∀ d, RS P Γ N ctx m d := by
  intro d
  induction d using (measure (sizeOf : Enf.Deriv → ℕ)).wf.induction with
  | h d ih =>
  intro t f cs φ h hp hφ hi
  rw [Enf.replay.eq_def] at h
  simp only [Option.map_eq_some_iff] at h
  obtain ⟨cs0, h0, rfl⟩ := h
  rw [fixSols_one]
  suffices Proper t ∧ ∃ 𝒞 : Logic.CSet S.voc, Rw Γ P (modeOf t) φ 𝒞 ∧ ∃ C ∈ 𝒞, Covers P N ctx m C cs0 by
    obtain ⟨hpr, 𝒞, hr, C, hC, hcov⟩ := this
    exact ⟨hpr, 𝒞, hr, C, hC, covers_fix hcov H.ren⟩
  rw [formula_form] at hφ
  split at h0
  -- causing `⊤`
  · rename_i hc hs hform
    cases h0
    rw [hform] at hφ; cases hφ
    exact ⟨by simp [Proper, hc, hs], {∅}, by rw [modeOf_C hc]; exact .top, ∅, rfl, covers_empty _⟩
  -- causing an event
  · rename_i e ts hc hs hform
    rw [hform] at hφ; cases hφ
    refine ⟨by simp [Proper, hc, hs], ?_⟩
    rw [modeOf_C hc]
    split at h0
    · rename_i df hdf
      cases h0
      exact ⟨_, .letC _ _ (terms N ts) (H.letC e df hdf), _, rfl,
        covers_one (.head _) (corr_top rfl (by simp [Enf.Effect.mapPredicate, H.fixCau]))⟩
    · rename_i hdf
      split at h0
      · split at h0
        · cases h0
          exact ⟨_, .predC _ _, _, rfl,
            covers_one (.head _) (corr_top rfl (by simp [Enf.Effect.mapPredicate, fix_none hdf]))⟩
        · cases h0
      · cases h0
  -- causing a negation
  · rename_i g d' hc hs hform
    rw [hform] at hφ
    simp only [form, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hφ
    obtain ⟨φg, hφg, rfl⟩ := hφ
    have hpg : g.plain = true := by rw [plain_form, hform] at hp; simpa [Efc.Form.plain] using hp
    have hpr0 : Proper t := by simp [Proper, hc, hs]
    obtain ⟨hpr, 𝒞, hr, C, hC, hcov⟩ := ih d' (sizeOf_one d') _ g cs0 φg h0 hpg hφg (hi.mono (by vsub))
    refine ⟨hpr0, 𝒞, ?_, C, hC, hcov⟩
    rw [modeOf_neg hpr0 hpr] at hr
    exact .neg hr
  -- causing a conjunction
  · rename_i s' fs ds hc hs hform
    rw [hform] at hφ
    have hpl : Efc.F.plainList fs = true := by rw [plain_form, hform] at hp; simpa [Efc.Form.plain] using hp
    split at h0
    · rename_i hl
      simp only [Option.map_eq_some_iff] at h0
      obtain ⟨css, hcss, rfl⟩ := h0
      rw [List.mapM_subtype (g := fun p => Enf.replay ctx m t p.1 p.2) (fun _ _ => rfl), List.unattach_attach] at hcss
      have ihp : PartsIH P Γ N ctx m t fs ds := fun p hmem cs φ h1 h2 h3 =>
        ih p.2 (by show sizeOf p.2 < sizeOf (Enf.Deriv.all ds)
                   have := List.sizeOf_lt_of_mem (List.of_mem_zip hmem).2; simp; omega) _ _ _ _ h1 h2 h3
          (hi.mono fun z hz => by rw [vs_form f, hform]; exact VsL_mem (List.of_mem_zip hmem).1 hz)
      exact ⟨by simp [Proper, hc, hs], by
        rw [modeOf_C hc]; exact conj_tensor (modeOf_C hc) fs ds css ihp hl hcss hpl hφ⟩
    · cases h0
  -- causing a disjunction, left side
  · rename_i g fs d' hc hs hform
    rw [hform] at hφ; simp only [form] at hφ
    have hpl : Efc.F.plainList (g :: fs) = true := by rw [plain_form, hform] at hp; simpa [Efc.Form.plain] using hp
    obtain ⟨cs1, h1, rfl⟩ := Option.map_eq_some_iff.1 h0
    exact or_case H hc hs (g :: fs) 0 g fs rfl (fun e he => idx_tail (fs := g :: fs) he) hφ hpl
      (fun cs φ a b c => ih d' (sizeOf_one d') t g cs φ a b c (hi.mono (by vsub))) h1
  -- causing a disjunction, right side
  · rename_i fs d' hc hs hform
    rw [hform] at hφ; simp only [form] at hφ
    have hpl : Efc.F.plainList fs = true := by rw [plain_form, hform] at hp; simpa [Efc.Form.plain] using hp
    split at h0
    · rename_i g hlast
      obtain ⟨cs1, h1, rfl⟩ := Option.map_eq_some_iff.1 h0
      have hk : fs[fs.length - 1]? = some g := by rw [← List.getLast?_eq_getElem?]; exact hlast
      exact or_case H hc hs fs (fs.length - 1) g fs.dropLast hk (fun e he => idx_dropLast he) hφ hpl
        (fun cs φ a b c => ih d' (sizeOf_one d') t g cs φ a b c (hi.mono fun z hz => by rw [vs_form f, hform]; exact VsL_mem (List.mem_of_getElem? hk) hz)) h1
    · cases h0
  -- causing a disjunction, picked
  · rename_i fs k d' hc hs hform
    rw [hform] at hφ; simp only [form] at hφ
    have hpl : Efc.F.plainList fs = true := by rw [plain_form, hform] at hp; simpa [Efc.Form.plain] using hp
    split at h0
    · rename_i g hk
      obtain ⟨cs1, h1, rfl⟩ := Option.map_eq_some_iff.1 h0
      exact or_case H hc hs fs k g _ hk (fun e he => idx_others he) hφ hpl
        (fun cs φ a b c => ih d' (sizeOf_pick k d') t g cs φ a b c (hi.mono fun z hz => by rw [vs_form f, hform]; exact VsL_mem (List.mem_of_getElem? hk) hz)) h1
    · cases h0
  -- causing an implication, left side
  · rename_i g h d' hc hs hform
    rw [hform] at hφ
    obtain ⟨φg, φh, hg, hh, rfl⟩ := imp_inv hφ
    have hpp : g.plain = true ∧ h.plain = true := by
      rw [plain_form, hform] at hp; simpa [Efc.Form.plain] using hp
    obtain ⟨cs1, h1, rfl⟩ := Option.map_eq_some_iff.1 h0
    exact impL_case H hc hs hg hh hpp.1 hpp.2 (fun cs φ a b c => ih d' (sizeOf_one d') _ g cs φ a b c (hi.mono (by vsub))) h1
  -- causing an implication, right side
  · rename_i g h d' hc hs hform
    rw [hform] at hφ
    obtain ⟨φg, φh, hg, hh, rfl⟩ := imp_inv hφ
    have hpp : g.plain = true ∧ h.plain = true := by
      rw [plain_form, hform] at hp; simpa [Efc.Form.plain] using hp
    obtain ⟨cs1, h1, rfl⟩ := Option.map_eq_some_iff.1 h0
    exact impR_case H hc hs hg hh hpp.1 hpp.2 (fun cs φ a b c => ih d' (sizeOf_one d') _ h cs φ a b c (hi.mono (by vsub))) h1
  -- causing an implication, picked left
  · rename_i g h d' hc hs hform
    rw [hform] at hφ
    obtain ⟨φg, φh, hg, hh, rfl⟩ := imp_inv hφ
    have hpp : g.plain = true ∧ h.plain = true := by
      rw [plain_form, hform] at hp; simpa [Efc.Form.plain] using hp
    obtain ⟨cs1, h1, rfl⟩ := Option.map_eq_some_iff.1 h0
    exact impL_case H hc hs hg hh hpp.1 hpp.2 (fun cs φ a b c => ih d' (sizeOf_pick 0 d') _ g cs φ a b c (hi.mono (by vsub))) h1
  -- causing an implication, picked right
  · rename_i g h d' hc hs hform
    rw [hform] at hφ
    obtain ⟨φg, φh, hg, hh, rfl⟩ := imp_inv hφ
    have hpp : g.plain = true ∧ h.plain = true := by
      rw [plain_form, hform] at hp; simpa [Efc.Form.plain] using hp
    obtain ⟨cs1, h1, rfl⟩ := Option.map_eq_some_iff.1 h0
    exact impR_case H hc hs hg hh hpp.1 hpp.2 (fun cs φ a b c => ih d' (sizeOf_pick 1 d') _ h cs φ a b c (hi.mono (by vsub))) h1
  -- causing an existential
  · rename_i x g d' hc hs hform
    rw [hform] at hφ
    simp only [form, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hφ
    obtain ⟨φg, hφg, rfl⟩ := hφ
    have hpg : g.plain = true := by rw [plain_form, hform] at hp; simpa [Efc.Form.plain] using hp
    split at h0
    · rename_i g' hg'
      obtain ⟨c, hcx⟩ : ∃ c, Enf.dummyForVar x = .const c := ⟨_, rfl⟩
      have hmap : [(x, Enf.dummyForVar x)] = mapOf x (some c) := by rw [hcx]; rfl
      rw [hmap] at hg'
      have hix : Set.InjOn N.var (insert x (Vs g)) := hi.mono (by rw [vs_form f, hform]; exact subset_rfl)
      obtain ⟨hpg', φ', hφ', hsr⟩ := subst_sound x g (some c) g' hpg (nc_of_inj hix) hg' φg hφg
      have hvs := vs_subst g _ g' (by simp [mapOf]) hpg hg'
      obtain ⟨hpr, 𝒞, hr, C, hC, hcov⟩ := ih d' (sizeOf_one d') t g' cs0 φ' h0 hpg' hφ'
        (hix.mono (hvs.trans (Set.subset_insert _ _)))
      have hfv : φ'.fv ⊆ φg.fv \ {N.var x} := fun z hz =>
        ⟨hsr.2.1 hz, fun e => hsr.2.2.1 rfl (by rw [Set.mem_singleton_iff.1 e] at hz; exact hz)⟩
      rw [modeOf_C hc] at hr ⊢
      refine ⟨hpr, 𝒞, .imply hr hfv (fun G hG => hsr.2.2.2 _ G (fun z hz => .inl (.inl hz)) hG.2)
        (fun _ _ v i _ hs' => ⟨N.dom c, (hsr.1 _ v i).1 hs'⟩) (fun _ _ _ _ h => by cases h), C, hC, hcov⟩
    · cases h0
  -- causing a universal: refused
  · cases h0
  -- causing an eventually
  · rename_i i g held d' hc hs hform
    rw [hform] at hφ
    simp only [form, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hφ
    obtain ⟨I, hI, φg, hφg, rfl⟩ := hφ
    have hpg : g.plain = true := by rw [plain_form, hform] at hp; simpa [Efc.Form.plain] using hp
    split at h0
    · cases h0
    rename_i hheld
    simp only [Option.bind_eq_some_iff] at h0
    obtain ⟨cs1, h1, cls, hev, hck⟩ := h0
    obtain ⟨hpr, 𝒞, hr, C, hC, hcov⟩ := ih d' (sizeOf_ev held d') t g cs1 φg h1 hpg hφg (hi.mono (by vsub))
    have hcs1 := h1
    rw [Enf.replay.eq_def] at hcs1; simp only [Option.map_eq_some_iff] at hcs1
    obtain ⟨cs1', -, rfl⟩ := hcs1
    rw [fixSols_one] at hcov hev
    split at hck
    · rename_i hz
      cases hck
      rw [modeOf_C hc] at hr ⊢
      obtain ⟨𝒞', hr', C', hC', hcov'⟩ :=
        ev_sound H.fixIdem (N.dom (.int 0)) hI hpg hφg (fun _ _ _ => Iff.rfl) (by simpa using hheld)
          hr hC hcov hev (by simpa using hz)
      exact ⟨hpr, 𝒞', hr', C', hC', hcov'⟩
    · cases hck
  -- causing an until
  · rename_i s' i g h d' hc hs hform
    rw [hform] at hφ
    obtain ⟨I, φg, φh, hI, hg, hh, rfl⟩ := until_inv hφ
    have hpp : g.plain = true ∧ h.plain = true := by
      rw [plain_form, hform] at hp; simpa [Efc.Form.plain] using hp
    split at h0
    · rename_i hgT
      cases arg_TT hg hgT
      have hφ' : formula N (Efc.F.mk (.eventually i h) f.info) = some (UFormula.eventually I φh) := by
        simp [formula, form, hI, hh]
      obtain ⟨hpr, 𝒞, hr, C, hC, hcov⟩ := ih d' (sizeOf_one d') t _ cs0 _ h0
        (by simpa [Efc.F.plain, Efc.Form.plain] using hpp.2) hφ' (hi.mono (by vsub))
      exact ⟨hpr, 𝒞, hr, C, hC, hcov⟩
    · split at h0
      · rename_i hz
        obtain ⟨hpr, 𝒞, hr, C, hC, hcov⟩ := ih d' (sizeOf_one d') t h cs0 φh h0 hpp.2 hh (hi.mono (by vsub))
        rw [modeOf_C hc] at hr ⊢
        exact ⟨hpr, 𝒞, .untilC0 ((interval_hasZero hI).1 hz) hr, C, hC, hcov⟩
      · cases h0
  -- causing a next
  · rename_i i g d' hc hs hform
    have hφf : formula N f = some φ := by rw [formula_form]; exact hφ
    have hf : f = .mk (.next i g) f.info := by
      obtain ⟨ff, fi⟩ := f; simp only [Efc.F.form] at hform; subst hform; rfl
    split at h0
    · rename_i hcond
      rcases hdn : Enf.destructNexts g with ⟨innerIs, innerFs⟩
      rw [hdn] at h0
      dsimp only at h0
      split at h0
      · cases h0
      rename_i hchain
      obtain ⟨Is, φ', hIs, hφ', rfl, hp', hvs⟩ := chain_inv f φ hφf hp
      have hg' : (g :: innerFs).getLast?.getD g = lastN f := by
        rw [hf, lastN_next, lastN, hdn]; exact getLast_cons_getD g innerFs
      have hd1 : (Enf.destructNexts f).1 = i :: innerIs := by rw [hf, destructNexts_next, hdn]
      rw [hd1] at hIs
      have RI := mapM_forall₂ hIs
      have hlen : ((i :: innerIs).map (Enf.setB ctx.b)).length = Is.length := by
        rw [List.length_map]; exact RI.length_eq
      have hIs0 : Is ≠ [] := by intro h; subst h; cases RI
      simp only [Option.bind_eq_some_iff] at h0
      obtain ⟨cls, ⟨cs1, h1, hnx⟩, hck⟩ := h0
      rw [hg'] at h1
      obtain ⟨hpr, 𝒞, hr, C, hC, hcov⟩ := ih d' (sizeOf_one d') t (lastN f) cs1 φ' h1 hp' hφ' (hi.mono hvs)
      have hcs1 := h1
      rw [Enf.replay.eq_def] at hcs1; simp only [Option.map_eq_some_iff] at hcs1
      obtain ⟨cs1', -, rfl⟩ := hcs1
      rw [fixSols_one] at hcov hnx
      split at hck
      · cases hck
      rename_i hne
      simp only [Option.some.injEq] at hck; subst hck
      have hne' : cls ≠ [] := by simpa using hne
      rw [modeOf_C hc] at hr ⊢
      by_cases hall : ((i :: innerIs).all fun i => !Enf.Interval.isBounded i && i.hasZero) = true
      · have hallI : ∀ I ∈ Is, ∀ k : ℕ, k ∈ I := by
          intro I hI
          obtain ⟨i', hi', hiI⟩ := forall₂_left RI I hI
          have := List.all_eq_true.1 hall i' hi'
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at this
          exact interval_all hiI this.2 this.1
        obtain ⟨𝒞', hr', C', hC', hcov'⟩ := nextU_sound H.fixIdem hlen hIs0 hallI hr hC hcov hnx
        exact ⟨hpr, 𝒞', hr', C', hC', hcov'⟩
      · have hshort : innerIs = [] := by
          simp only [hall, Bool.or_false, decide_eq_true_eq, List.length_cons] at hchain
          cases innerIs with
          | nil => rfl
          | cons _ _ => simp at hchain
        subst hshort
        obtain ⟨I, rfl⟩ : ∃ I, Is = [I] := by
          cases RI with
          | cons _ t => cases t; exact ⟨_, rfl⟩
        have hiI : interval i = some I := by cases RI; assumption
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond
        obtain ⟨h0', h1'⟩ := interval_next1 hiI hcond.2 hcond.1
        obtain ⟨𝒞', hr', C', hC', hcov'⟩ :=
          next1_sound H.fixIdem (N.dom (.int 0)) (by simp) h0' h1' hr hC hcov hnx hne'
        exact ⟨hpr, 𝒞', hr', C', hC', hcov'⟩
    · cases h0
  -- causing a label
  · rename_i l g d' hc hs hform
    rw [hform] at hφ; simp only [form] at hφ
    have hpg : g.plain = true := by rw [plain_form, hform] at hp; simpa [Efc.Form.plain] using hp
    obtain ⟨cs1, h1, rfl⟩ := Option.map_eq_some_iff.1 h0
    obtain ⟨hpr, 𝒞, hr, C, hC, hcov⟩ := ih d' (sizeOf_one d') t g cs1 φ h1 hpg hφ (hi.mono (by vsub))
    exact ⟨hpr, 𝒞, hr, C, hC, covers_relabel hcov l⟩
  -- suppressing `⊥`
  · rename_i hc hs hform
    cases h0
    rw [hform] at hφ; cases hφ
    exact ⟨by simp [Proper, hc, hs], {∅}, by rw [modeOf_S hc]; exact .neg .top, ∅, rfl, covers_empty _⟩
  -- suppressing an event
  · rename_i e ts hc hs hform
    have hφ0 := hφ
    rw [hform] at hφ; cases hφ
    refine ⟨by simp [Proper, hc, hs], ?_⟩
    rw [modeOf_S hc]
    split at h0
    · rename_i df hdf
      cases h0
      exact ⟨_, .letS _ _ (terms N ts) (H.letS e df hdf), _, rfl,
        covers_one (.head _) (corr_pred hform hp rfl (by simp [Enf.Effect.mapPredicate, H.fixSup]))⟩
    · rename_i hdf
      split at h0
      · split at h0
        · cases h0
          exact ⟨_, .predS _ _, _, rfl,
            covers_one (.head _) (corr_pred hform hp rfl (by simp [Enf.Effect.mapPredicate, fix_none hdf]))⟩
        · cases h0
      · cases h0
  -- suppressing a negation
  · rename_i g d' hc hs hform
    rw [hform] at hφ
    simp only [form, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hφ
    obtain ⟨φg, hφg, rfl⟩ := hφ
    have hpg : g.plain = true := by rw [plain_form, hform] at hp; simpa [Efc.Form.plain] using hp
    have hpr0 : Proper t := by simp [Proper, hc, hs]
    obtain ⟨hpr, 𝒞, hr, C, hC, hcov⟩ := ih d' (sizeOf_one d') _ g cs0 φg h0 hpg hφg (hi.mono (by vsub))
    refine ⟨hpr0, 𝒞, ?_, C, hC, hcov⟩
    rw [modeOf_neg hpr0 hpr] at hr
    exact .neg hr
  -- suppressing a disjunction
  · rename_i s' fs ds hc hs hform
    rw [hform] at hφ
    have hpl : Efc.F.plainList fs = true := by rw [plain_form, hform] at hp; simpa [Efc.Form.plain] using hp
    split at h0
    · rename_i hl
      simp only [Option.map_eq_some_iff] at h0
      obtain ⟨css, hcss, rfl⟩ := h0
      rw [List.mapM_subtype (g := fun p => Enf.replay ctx m t p.1 p.2) (fun _ _ => rfl), List.unattach_attach] at hcss
      have ihp : PartsIH P Γ N ctx m t fs ds := fun p hmem cs φ h1 h2 h3 =>
        ih p.2 (by show sizeOf p.2 < sizeOf (Enf.Deriv.all ds)
                   have := List.sizeOf_lt_of_mem (List.of_mem_zip hmem).2; simp; omega) _ _ _ _ h1 h2 h3
          (hi.mono fun z hz => by rw [vs_form f, hform]; exact VsL_mem (List.of_mem_zip hmem).1 hz)
      exact ⟨by simp [Proper, hc, hs], by
        rw [modeOf_S hc]; exact disj_tensor (modeOf_S hc) fs ds css ihp hl hcss hpl hφ⟩
    · cases h0
  -- suppressing a conjunction, left side
  · rename_i g fs d' hc hs hform
    rw [hform] at hφ; simp only [form] at hφ
    have hpl : Efc.F.plainList (g :: fs) = true := by rw [plain_form, hform] at hp; simpa [Efc.Form.plain] using hp
    obtain ⟨cs1, h1, rfl⟩ := Option.map_eq_some_iff.1 h0
    exact and_case H hc hs (g :: fs) 0 g fs rfl (fun e he => idx_tail (fs := g :: fs) he) hφ hpl
      (fun cs φ a b c => ih d' (sizeOf_one d') t g cs φ a b c (hi.mono (by vsub))) h1
  -- suppressing a conjunction, right side
  · rename_i fs d' hc hs hform
    rw [hform] at hφ; simp only [form] at hφ
    have hpl : Efc.F.plainList fs = true := by rw [plain_form, hform] at hp; simpa [Efc.Form.plain] using hp
    split at h0
    · rename_i g hlast
      obtain ⟨cs1, h1, rfl⟩ := Option.map_eq_some_iff.1 h0
      have hk : fs[fs.length - 1]? = some g := by rw [← List.getLast?_eq_getElem?]; exact hlast
      exact and_case H hc hs fs (fs.length - 1) g fs.dropLast hk (fun e he => idx_dropLast he) hφ hpl
        (fun cs φ a b c => ih d' (sizeOf_one d') t g cs φ a b c (hi.mono fun z hz => by rw [vs_form f, hform]; exact VsL_mem (List.mem_of_getElem? hk) hz)) h1
    · cases h0
  -- suppressing a conjunction, picked
  · rename_i fs k d' hc hs hform
    rw [hform] at hφ; simp only [form] at hφ
    have hpl : Efc.F.plainList fs = true := by rw [plain_form, hform] at hp; simpa [Efc.Form.plain] using hp
    split at h0
    · rename_i g hk
      obtain ⟨cs1, h1, rfl⟩ := Option.map_eq_some_iff.1 h0
      exact and_case H hc hs fs k g _ hk (fun e he => idx_others he) hφ hpl
        (fun cs φ a b c => ih d' (sizeOf_pick k d') t g cs φ a b c (hi.mono fun z hz => by rw [vs_form f, hform]; exact VsL_mem (List.mem_of_getElem? hk) hz)) h1
    · cases h0
  -- suppressing an implication: both sides
  · rename_i g h d1 d2 hc hs hform
    rw [hform] at hφ
    obtain ⟨φg, φh, hg, hh, rfl⟩ := imp_inv hφ
    have hpp : g.plain = true ∧ h.plain = true := by
      rw [plain_form, hform] at hp; simpa [Efc.Form.plain] using hp
    have hpr0 : Proper t := by simp [Proper, hc, hs]
    split at h0
    · rename_i c1 c2 h1 h2
      cases h0
      obtain ⟨hpr1, 𝒞₁, hr1, C₁, hC₁, hcov1⟩ := ih d1 (sizeOf_all2 d1 d2).1 _ g c1 φg h1 hpp.1 hg (hi.mono (by vsub))
      obtain ⟨-, 𝒞₂, hr2, C₂, hC₂, hcov2⟩ := ih d2 (sizeOf_all2 d1 d2).2 t h c2 φh h2 hpp.2 hh (hi.mono (by vsub))
      rw [modeOf_neg hpr0 hpr1, modeOf_S hc] at hr1
      rw [modeOf_S hc] at hr2
      refine ⟨hpr0, tensor 𝒞₁ 𝒞₂, ?_, C₁ ∪ C₂, ⟨C₁, hC₁, C₂, hC₂, rfl⟩, covers_union hcov1 hcov2⟩
      rw [modeOf_S hc]
      exact .neg (.andC hr1 (.neg hr2))
    · cases h0
  -- suppressing a universal
  · rename_i x g d' hc hs hform
    rw [hform] at hφ
    simp only [form, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hφ
    obtain ⟨φg, hφg, rfl⟩ := hφ
    have hpg : g.plain = true := by rw [plain_form, hform] at hp; simpa [Efc.Form.plain] using hp
    split at h0
    · rename_i g' hg'
      obtain ⟨c, hcx⟩ : ∃ c, Enf.dummyForVar x = .const c := ⟨_, rfl⟩
      have hmap : [(x, Enf.dummyForVar x)] = mapOf x (some c) := by rw [hcx]; rfl
      rw [hmap] at hg'
      have hix : Set.InjOn N.var (insert x (Vs g)) := hi.mono (by rw [vs_form f, hform]; exact subset_rfl)
      obtain ⟨hpg', φ', hφ', hsr⟩ := subst_sound x g (some c) g' hpg (nc_of_inj hix) hg' φg hφg
      have hvs := vs_subst g _ g' (by simp [mapOf]) hpg hg'
      obtain ⟨hpr, 𝒞, hr, C, hC, hcov⟩ := ih d' (sizeOf_one d') t g' cs0 φ' h0 hpg' hφ'
        (hix.mono (hvs.trans (Set.subset_insert _ _)))
      have hfv : φ'.fv ⊆ φg.fv \ {N.var x} := fun z hz =>
        ⟨hsr.2.1 hz, fun e => hsr.2.2.1 rfl (by rw [Set.mem_singleton_iff.1 e] at hz; exact hz)⟩
      rw [modeOf_S hc] at hr ⊢
      refine ⟨hpr, 𝒞, .imply hr (by simpa [UFormula.all, Draft.Formula.fv] using hfv)
        (fun G hG => hsr.2.2.2 _ G ?_ hG.2) (fun _ _ _ _ h => by cases h)
        (fun _ _ v i _ hs' => (hsr.1 _ v i).2 ?_), C, hC, hcov⟩
      · intro z hz; simp [hz]
      · simp only [UFormula.all, Draft.Formula.sat, not_exists, not_not] at hs'
        exact hs' (N.dom c)
    · cases h0
  -- suppressing an existential
  · rename_i x g d' hc hs hform
    rw [hform] at hφ
    simp only [form, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hφ
    obtain ⟨φg, hφg, rfl⟩ := hφ
    have hpg : g.plain = true := by rw [plain_form, hform] at hp; simpa [Efc.Form.plain] using hp
    simp only [Option.bind_eq_some_iff] at h0
    obtain ⟨cs1, h1, hq⟩ := h0
    obtain ⟨hpr, 𝒞, hr, C, hC, hcov⟩ := ih d' (sizeOf_one d') t g cs1 φg h1 hpg hφg (hi.mono (by vsub))
    rw [modeOf_S hc] at hr ⊢
    exact ⟨hpr, 𝒞, .exS _ hr, C, hC, covers_quantCls H.dom hcov hq⟩
  -- suppressing an always
  · rename_i i g held d' hc hs hform
    rw [hform] at hφ
    simp only [form, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hφ
    obtain ⟨I, hI, φg, hφg, rfl⟩ := hφ
    have hpg : g.plain = true := by rw [plain_form, hform] at hp; simpa [Efc.Form.plain] using hp
    split at h0
    · cases h0
    rename_i hheld
    simp only [Option.bind_eq_some_iff] at h0
    obtain ⟨cs1, h1, cls, hev, hck⟩ := h0
    obtain ⟨hpr, 𝒞, hr, C, hC, hcov⟩ := ih d' (sizeOf_ev held d') t g cs1 φg h1 hpg hφg (hi.mono (by vsub))
    have hcs1 := h1
    rw [Enf.replay.eq_def] at hcs1; simp only [Option.map_eq_some_iff] at hcs1
    obtain ⟨cs1', -, rfl⟩ := hcs1
    rw [fixSols_one] at hcov hev
    split at hck
    · rename_i hz
      cases hck
      rw [modeOf_S hc] at hr ⊢
      have hok : Ok (S := S) N g := ⟨hpg, φg, hφg⟩
      obtain ⟨on, sn, -⟩ := T_neg (S := S) (N := N) (u := ()) hok
      obtain ⟨oa, sa, -⟩ := T_acs H.dom on
      obtain ⟨φ'', hφ''⟩ := oa.2
      have hsem : ∀ σ v j, φ''.sat σ v j ↔ (Draft.Formula.neg φg).sat σ v j := fun σ v j =>
        (T_of hφ'').symm.trans ((sa σ v j).trans ((sn σ v j).trans (by rw [T_of hφg]; rfl)))
      obtain ⟨𝒞', hr', C', hC', hcov'⟩ :=
        ev_sound H.fixIdem (N.dom (.int 0)) hI oa.1 hφ'' hsem (by simpa [Enf.negF, Enf.mkF] using hheld)
          (.neg hr : Rw Γ P .C (.neg φg) 𝒞) hC hcov hev (by simpa using hz)
      exact ⟨hpr, 𝒞', (.neg hr' : Rw Γ P .S (.neg (.«until» I .top (.neg φg))) 𝒞'), C', hC', hcov'⟩
    · cases hck
  -- suppressing an until
  · rename_i s' i g h d' hc hs hform
    rw [hform] at hφ
    obtain ⟨I, φg, φh, hI, hg, hh, rfl⟩ := until_inv hφ
    have hpp : g.plain = true ∧ h.plain = true := by
      rw [plain_form, hform] at hp; simpa [Efc.Form.plain] using hp
    split at h0
    · rename_i hz
      have hφ' : formula N (Efc.F.mk (.or s' [g, h]) f.info) = some (UFormula.or φg φh) := by
        simp [formula, form, disj, hg, hh]
      obtain ⟨hpr, 𝒞, hr, C, hC, hcov⟩ := ih d' (sizeOf_one d') t _ cs0 _ h0
        (by simp [Efc.F.plain, Efc.Form.plain, Efc.F.plainList, hpp.1, hpp.2]) hφ' (hi.mono (by vsub))
      rw [modeOf_S hc] at hr ⊢
      refine ⟨hpr, 𝒞, .imply hr (by simp [UFormula.or, Draft.Formula.fv]) until_or_clean
        (fun _ _ _ _ h => by cases h) (fun _ _ v i _ hs' => ?_), C, hC, hcov⟩
      obtain ⟨j, hj, -, hψ, hφ⟩ := hs'
      simp only [UFormula.or, Draft.Formula.sat, not_and, not_not]
      intro hng
      rcases Nat.lt_or_eq_of_le hj with hj | rfl
      · exact absurd (hφ i le_rfl hj) hng
      · exact hψ
    · obtain ⟨hpr, 𝒞, hr, C, hC, hcov⟩ := ih d' (sizeOf_one d') t g cs0 φg h0 hpp.1 hg (hi.mono (by vsub))
      rw [modeOf_S hc] at hr ⊢
      rename_i hz
      exact ⟨hpr, 𝒞, .untilS (fun h0 => hz ((interval_hasZero hI).2 h0)) hr, C, hC, hcov⟩
  -- suppressing a next
  · rename_i i g d' hc hs hform
    have hφf : formula N f = some φ := by rw [formula_form]; exact hφ
    have hf : f = .mk (.next i g) f.info := by
      obtain ⟨ff, fi⟩ := f; simp only [Efc.F.form] at hform; subst hform; rfl
    split at h0
    · rename_i hcond
      rcases hdn : Enf.destructNexts g with ⟨innerIs, innerFs⟩
      rw [hdn] at h0
      dsimp only at h0
      split at h0
      · cases h0
      rename_i hchain
      obtain ⟨Is, φ', hIs, hφ', rfl, hp', hvs⟩ := chain_inv f φ hφf hp
      have hg' : (g :: innerFs).getLast?.getD g = lastN f := by
        rw [hf, lastN_next, lastN, hdn]; exact getLast_cons_getD g innerFs
      have hd1 : (Enf.destructNexts f).1 = i :: innerIs := by rw [hf, destructNexts_next, hdn]
      rw [hd1] at hIs
      have RI := mapM_forall₂ hIs
      have hlen : ((i :: innerIs).map (Enf.setB ctx.b)).length = Is.length := by
        rw [List.length_map]; exact RI.length_eq
      have hIs0 : Is ≠ [] := by intro h; subst h; cases RI
      simp only [Option.bind_eq_some_iff] at h0
      obtain ⟨cs1, h1, hnx⟩ := h0
      rw [hg'] at h1
      obtain ⟨hpr, 𝒞, hr, C, hC, hcov⟩ := ih d' (sizeOf_one d') t (lastN f) cs1 φ' h1 hp' hφ' (hi.mono hvs)
      have hcs1 := h1
      rw [Enf.replay.eq_def] at hcs1; simp only [Option.map_eq_some_iff] at hcs1
      obtain ⟨cs1', -, rfl⟩ := hcs1
      rw [fixSols_one] at hcov hnx
      rw [modeOf_S hc] at hr ⊢
      obtain ⟨𝒞', hr', C', hC', hcov'⟩ := nextS_sound H.fixIdem hlen hIs0 hr hC hcov hnx
      exact ⟨hpr, 𝒞', hr', C', hC', hcov'⟩
    · cases h0
  -- suppressing a label
  · rename_i l g d' hc hs hform
    rw [hform] at hφ; simp only [form] at hφ
    have hpg : g.plain = true := by rw [plain_form, hform] at hp; simpa [Efc.Form.plain] using hp
    obtain ⟨cs1, h1, rfl⟩ := Option.map_eq_some_iff.1 h0
    obtain ⟨hpr, 𝒞, hr, C, hC, hcov⟩ := ih d' (sizeOf_one d') t g cs1 φ h1 hpg hφ (hi.mono (by vsub))
    exact ⟨hpr, 𝒞, hr, C, hC, covers_relabel hcov l⟩
  -- no derivation
  · cases h0

end EnfflashVerified
