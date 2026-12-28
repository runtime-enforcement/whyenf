/-
  C3, `NEXT`: the clauses that `nextCls` builds are covered by those of `futNext1`,
  `futNextU` (causing) and `futNextS` (suppressing).
-/
import Proof.Compiler.Future
import Proof.Compiler.Subst

namespace EnfflashVerified
open Draft (Vocabulary Program Item Clause Interpretation Tables REv Eval Interp rows window Col Sign SecKind DKind Term Atom Filter Val EGuard EGuards GArg Label Formula Str
  WorkingSet evalList? Enforcer DB DBOf InDB shown Event repeatUntilUnchanged)
open EnfflashVerified.EfNew (Trace Seq runA proLoop proRange iter)
open Efc Logic

variable {V : Type} {S : EnfflashCore.Sem V} {N : Names Efc.TVar V}

/-- The clauses that `nextClauses` keeps and how it defers them. -/
def NxRel (is : List Efc.Interval) (cl cl' : Enf.Clause) : Prop :=
  Trivial cl'.trigger ∧ (∀ e ∈ cl.effects, Enf.Effect.isSimple e = true) ∧ cl.effects ≠ [] ∧
    List.Forall₂ (fun e e' => Enf.Effect.nextize is e = .ok e') cl.effects cl'.effects

theorem forall₂_comp {α β γ : Type} {R : α → β → Prop} {Q : β → γ → Prop} :
    ∀ {xs : List α} {ys : List β} {zs : List γ}, List.Forall₂ R xs ys → List.Forall₂ Q ys zs →
      List.Forall₂ (fun x z => ∃ y, R x y ∧ Q y z) xs zs
  | _, _, _, .nil, .nil => .nil
  | _, _, _, .cons h1 t1, .cons h2 t2 => .cons ⟨_, h1, h2⟩ (forall₂_comp t1 t2)

theorem nextCls_rel {is : List Efc.Interval} {cs cls : List Enf.Clause} (h : Enf.nextCls is cs = some cls) :
    List.Forall₂ (NxRel is) cs cls := by
  unfold Enf.nextCls at h
  split at h
  · rename_i cs' c' d' hnc
    cases h
    simp [Enf.nextClauses, List.filterMapM_cons] at hnc
    generalize hm : List.mapM (m := Except String) (α := Enf.Clause) (β := Option Enf.Clause) _ cs = r at hnc
    cases r with
    | error _ => cases hnc
    | ok a =>
      simp only [bind, Except.bind] at hnc
      split at hnc
      · cases hnc
      · rename_i b hb
        simp only [pure, Except.pure, Except.ok.injEq, List.cons.injEq, and_true] at hnc
        simp only [Option.map_eq_some_iff] at hb
        obtain ⟨cls', hcl', rfl⟩ := hb
        cases hnc
        have R1 := mapM_except_forall₂ hm
        have R2 := mapM_forall₂ (show a.mapM id = some cls from hcl')
        refine (forall₂_comp R1 R2).imp fun cl cl' ⟨o, ho, hoc⟩ => ?_
        simp only [id] at hoc; subst hoc
        split_ifs at ho with hcond
        · have hsimp := hcond.2.1
          have hne := hcond.2.2
          cases hm' : List.mapM (Enf.Effect.nextize is) cl.effects with
          | error _ => rw [hm'] at ho; cases ho
          | ok effs =>
            rw [hm'] at ho
            simp only [Functor.map, Except.map, Except.ok.injEq, Option.some.injEq] at ho
            subst ho
            exact ⟨⟨rfl, rfl⟩, hsimp, hne, mapM_except_forall₂ hm'⟩
        · cases ho
  · cases h


/-! ### Intervals -/

theorem seconds_zero {a : Span} (ha : a.isZero = true) {x : ℕ} (hx : seconds a = some x) : x = 0 := by
  cases a <;> simp_all [Span.isZero, seconds]
  all_goals (obtain ⟨_, rfl⟩ := hx; simp_all)

theorem zero_seconds {a : Span} {x : ℕ} (hx : seconds a = some x) (h0 : x = 0) : a.isZero = true := by
  subst h0
  cases a <;> simp only [seconds] at hx <;> (try split at hx) <;> simp_all [Span.isZero] <;> omega

/-- A single `NEXT`: its interval has `0` and `1`. -/
theorem interval_next1 {i : Efc.Interval} {I : Draft.Interval} (h : interval i = some I)
    (hz : i.hasZero = true) (hnz : Enf.Interval.isZero i = false) : 0 ∈ I ∧ 1 ∈ I := by
  refine ⟨interval_zero hz h, ?_⟩
  cases i with
  | B a b =>
    simp only [interval, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨x, hx, y, hy, h⟩ := h
    split at h
    · cases h
      have hx0 := seconds_zero hz hx
      subst hx0
      have : y ≠ 0 := fun hy0 => by
        simp [Enf.Interval.isZero, zero_seconds hx rfl, zero_seconds hy hy0] at hnz
      exact ⟨by simp, fun _ hh => by cases hh; exact Nat.one_le_iff_ne_zero.2 this⟩
    · cases h
  | U a =>
    simp only [interval, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨x, hx, h⟩ := h
    cases h
    have hx0 := seconds_zero hz hx
    subst hx0
    exact ⟨by simp, fun _ hh => by cases hh⟩

/-- An unbounded interval with `0` has every number. -/
theorem interval_all {i : Efc.Interval} {I : Draft.Interval} (h : interval i = some I)
    (hz : i.hasZero = true) (hu : Enf.Interval.isBounded i = false) : ∀ k : ℕ, k ∈ I := by
  cases i with
  | B a b => simp [Enf.Interval.isBounded] at hu
  | U a =>
    simp only [interval, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨x, hx, h⟩ := h
    cases h
    have hx0 := seconds_zero hz hx
    subst hx0
    exact fun k => ⟨by simp, fun _ hh => by cases hh⟩

/-! ### Chains of `NEXT` -/

/-- The formula under a chain of `NEXT`s. -/
def lastN (g : Enf.TF) : Enf.TF := (Enf.destructNexts g).2.getLast?.getD g

theorem destructNexts_cases (g : Enf.TF) : Enf.destructNexts g = ([], []) ∨
    ∃ i h info, g = .mk (.next i h) info := by
  unfold Enf.destructNexts
  split
  · exact .inr ⟨_, _, _, rfl⟩
  · exact .inl rfl

theorem getLast_cons_getD {α : Type} (a : α) (l : List α) : (a :: l).getLast?.getD a = l.getLast?.getD a := by
  cases l with
  | nil => rfl
  | cons b l => simp [List.getLast?_cons]

theorem destructNexts_next (i : Efc.Interval) (h : Enf.TF) (info : Unit) :
    Enf.destructNexts (.mk (.next i h) info) = (i :: (Enf.destructNexts h).1, h :: (Enf.destructNexts h).2) := by
  conv_lhs => unfold Enf.destructNexts

theorem lastN_next (i : Efc.Interval) (h : Enf.TF) (info : Unit) : lastN (.mk (.next i h) info) = lastN h := by
  simp only [lastN, destructNexts_next]
  exact getLast_cons_getD h _

/-- What `chain_inv` says of `g`. -/
def ChainInv (N : Names Efc.TVar V) (g : Enf.TF) : Prop := ∀ (φ : UFormula S.voc), formula N g = some φ → g.plain = true →
    ∃ Is φ', (Enf.destructNexts g).1.mapM interval = some Is ∧ formula N (lastN g) = some φ' ∧
      φ = nextsL Is φ' ∧ (lastN g).plain = true ∧ Vs (lastN g) ⊆ Vs g

theorem chain_inv_aux : ∀ (n : ℕ) (g : Enf.TF), sizeOf g ≤ n → ChainInv (S := S) N g
  | n, g, hn, φ, hφ, hp => by
    rcases destructNexts_cases g with hd | ⟨i, h, info, rfl⟩
    · have hl : lastN g = g := by simp [lastN, hd]
      exact ⟨[], φ, by simp [hd], by rw [hl]; exact hφ, rfl, by rw [hl]; exact hp, by rw [hl]⟩
    · simp only [formula, form, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hφ
      obtain ⟨I, hI, φh, hφh, rfl⟩ := hφ
      have hph : h.plain = true := by simpa [Efc.F.plain, Efc.Form.plain] using hp
      cases n with
      | zero => simp at hn
      | succ n =>
        have hsz : sizeOf h ≤ n := by simp at hn; omega
        obtain ⟨Is, φ', hIs, hφ', rfl, hp', hvs⟩ := chain_inv_aux n h hsz φh hφh hph
        refine ⟨I :: Is, φ', ?_, by rw [lastN_next]; exact hφ', rfl, by rw [lastN_next]; exact hp', ?_⟩
        · simp [destructNexts_next, hI, hIs]
        · rw [lastN_next]; refine hvs.trans ?_
          intro z hz; simp only [Vs, VsF] at hz ⊢; exact hz

/-- A chain of `NEXT`s means `○_{I₁} … ○_{Iₙ} φ'`. -/
theorem chain_inv (g : Enf.TF) : ChainInv (S := S) N g := chain_inv_aux _ g le_rfl


/-! ### Deferring to later time-points -/

theorem nextize_inv {is : List Efc.Interval} {e e' : Enf.Effect} (h : Enf.Effect.nextize is e = .ok e') :
    (∃ r ts, e = .cau r ts ∧ e' = .nextCau is r ts) ∨ (∃ r ts, e = .sup r ts ∧ e' = .nextSup is r ts) := by
  cases e <;> simp [Enf.Effect.nextize] at h
  · subst h; exact .inl ⟨_, _, rfl, rfl⟩
  · subst h; exact .inr ⟨_, _, rfl, rfl⟩

section nx
variable {P : Draft.Str S.voc → Prop} {Γ : Set (Obl S.voc)} {m : Enf.LetMap}

/-- Every clause of `C1` has the effect of one of a clause of `cs`, fixed by the renaming. -/
def EffCov (N : Names Efc.TVar V) (ctx : Enf.Ctx) (m : Enf.LetMap) (C1 : Set (LClause S.voc)) (cs : List Enf.Clause) : Prop :=
  ∀ c ∈ C1, ∃ cl ∈ cs, ∃ e ∈ cl.effects, EffCorr N ctx m e c.eff ∧
    Enf.Effect.mapPredicate (Enf.fixPredicateNames m) e = e

/-- The clauses of the logic, with trigger `⊤`: nonempty if a compiler clause has an effect. -/
theorem top_clauses (hid : FixIdem m) {α : Logic.Mode} {φ : UFormula S.voc} {𝒞 : Logic.CSet S.voc}
    (hr : Rw Γ P α φ 𝒞) {C : Set (LClause S.voc)} (hC : C ∈ 𝒞) {cs0 : List Enf.Clause}
    (hcov : Covers P N ctx m C (cs0.map (renCl m)))
    (hsimp : ∀ cl ∈ cs0.map (renCl m), ∀ e ∈ cl.effects, Enf.Effect.isSimple e = true) :
    ∃ C1 : Set (LClause S.voc), Rw Γ P α φ {C1} ∧ Uncond C1 ∧ EffCov N ctx m C1 (cs0.map (renCl m)) ∧
      ((∃ cl ∈ cs0.map (renCl m), cl.effects ≠ []) → C1 ≠ ∅) := by
  have hfixd := fixed_renCl hid (cs0 := cs0)
  have now_of : ∀ e, Enf.Effect.isSimple e = true → ∀ l : LEff S.voc, EffCorr N ctx m e l → ∃ α e' ts, l = .now α e' ts := by
    intro e hs l hl
    cases e <;> simp [Enf.Effect.isSimple] at hs
    · exact ⟨_, _, _, hl⟩
    · exact ⟨_, _, _, hl⟩
  by_cases hC0 : C = ∅
  · subst hC0
    have weak : ∀ C1 : Set (LClause S.voc), Rw Γ P α φ {C1} := fun C1 =>
      .weaken hr (fun C' hC' => ⟨∅, hC, fun c hc => absurd hc (Set.notMem_empty c)⟩)
    by_cases hany : ∃ cl ∈ cs0.map (renCl m), cl.effects ≠ []
    · obtain ⟨cl, hcl, hne⟩ := hany
      obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil _ hne
      obtain ⟨l, hl⟩ : ∃ l : LEff S.voc, EffCorr N ctx m e l := by
        have := hsimp cl hcl e he
        cases e <;> simp [Enf.Effect.isSimple] at this
        · exact ⟨_, rfl⟩
        · exact ⟨_, rfl⟩
      refine ⟨{⟨.top, l⟩}, weak _, ?_, ?_, fun _ => Set.singleton_ne_empty _⟩
      · intro c hc; rw [Set.mem_singleton_iff] at hc; subst hc
        exact ⟨rfl, now_of e (hsimp cl hcl e he) l hl⟩
      · intro c hc; rw [Set.mem_singleton_iff] at hc; subst hc
        exact ⟨cl, hcl, e, he, hl, hfixd cl hcl e he⟩
    · exact ⟨∅, weak ∅, fun c hc => absurd hc (Set.notMem_empty c), fun c hc => absurd hc (Set.notMem_empty c),
        fun h => absurd h hany⟩
  · refine ⟨(fun c => (⟨.top, c.eff⟩ : LClause S.voc)) '' C, .weaken hr ?_, ?_, ?_,
      fun _ => by simpa [Set.image_eq_empty] using hC0⟩
    · intro C' hC'; rw [Set.mem_singleton_iff] at hC'; subst hC'
      refine ⟨C, hC, fun c hc => ⟨_, ⟨c, hc, rfl⟩, rfl, ?_, fun _ _ _ _ _ => trivial⟩⟩
      intro y hy
      simp only [LClause.vars, Draft.Formula.fv, Set.empty_union] at hy
      exact .inr hy
    · rintro _ ⟨c, hc, rfl⟩
      obtain ⟨cl, hcl, e, he, hcorr⟩ := hcov c hc
      exact ⟨rfl, now_of e (hsimp cl hcl e he) _ hcorr.2.1⟩
    · rintro _ ⟨c, hc, rfl⟩
      obtain ⟨cl, hcl, e, he, hcorr⟩ := hcov c hc
      exact ⟨cl, hcl, e, he, hcorr.2.1, hcorr.2.2.1⟩

/-- Deferring the effects `n` time-points covers the deferred clauses. -/
theorem covers_nx {is : List Efc.Interval} {C1 : Set (LClause S.voc)} {cs cls : List Enf.Clause}
    (hc : EffCov N ctx m C1 cs) (R : List.Forall₂ (NxRel is) cs cls) (ξ : UFormula S.voc) :
    Covers P N ctx m (deferNx is.length ξ '' C1) cls := by
  rintro _ ⟨c, hc1, rfl⟩
  obtain ⟨cl, hcl, e, he, hec, hfix⟩ := hc c hc1
  obtain ⟨cl', hcl', ht, -, -, RE⟩ := forall₂_right R cl hcl
  obtain ⟨e', he', hnx⟩ := forall₂_right RE e he
  refine ⟨cl', hcl', e', he', ?_⟩
  rcases nextize_inv hnx with ⟨r, ts, rfl, rfl⟩ | ⟨r, ts, rfl, rfl⟩
  · simp only [EffCorr] at hec
    have hd : deferNx is.length ξ c = ⟨.top, .nexts .plus is.length (N.ev r) (terms N ts) ξ⟩ := by
      unfold deferNx; rw [hec]
    rw [hd]
    exact corr_trivial ht (by simpa [Enf.Effect.mapPredicate] using hfix) ⟨ξ, rfl⟩
  · simp only [EffCorr] at hec
    have hd : deferNx is.length ξ c = ⟨.top, .nexts .minus is.length (N.ev r) (terms N ts) ξ⟩ := by
      unfold deferNx; rw [hec]
    rw [hd]
    exact corr_trivial ht (by simpa [Enf.Effect.mapPredicate] using hfix) ⟨ξ, rfl⟩

theorem nx_simple {is : List Efc.Interval} {cs cls : List Enf.Clause} (R : List.Forall₂ (NxRel is) cs cls) :
    ∀ cl ∈ cs, ∀ e ∈ cl.effects, Enf.Effect.isSimple e = true := fun cl hcl => by
  obtain ⟨_, -, h⟩ := forall₂_right R cl hcl
  exact h.2.1

theorem nx_some {is : List Efc.Interval} {cs cls : List Enf.Clause} (R : List.Forall₂ (NxRel is) cs cls)
    (hne : cls ≠ []) : ∃ cl ∈ cs, cl.effects ≠ [] := by
  cases R with
  | nil => exact absurd rfl hne
  | cons h _ => exact ⟨_, .head _, h.2.2.1⟩

/-- **Causing `○_I φ`** with `0, 1 ∈ I`. -/
theorem next1_sound (hid : FixIdem m) (d₀ : S.voc.𝔻) {is : List Efc.Interval} (hlen : is.length = 1)
    {I : Draft.Interval} (h0 : 0 ∈ I) (h1 : 1 ∈ I) {φ : UFormula S.voc} {𝒞 : Logic.CSet S.voc}
    (hr : Rw Γ P .C φ 𝒞) {C : Set (LClause S.voc)} (hC : C ∈ 𝒞) {cs0 cls : List Enf.Clause}
    (hcov : Covers P N ctx m C (cs0.map (renCl m))) (hnx : Enf.nextCls is (cs0.map (renCl m)) = some cls)
    (hne : cls ≠ []) :
    ∃ 𝒞' : Logic.CSet S.voc, Rw Γ P .C (.next I φ) 𝒞' ∧ ∃ C' ∈ 𝒞', Covers P N ctx m C' cls := by
  have R := nextCls_rel hnx
  obtain ⟨C1, hr1, hun, hec, hne1⟩ := top_clauses hid hr hC hcov (nx_simple R)
  have hcov' := covers_nx (P := P) hec R (.next I φ)
  rw [hlen] at hcov'
  exact ⟨_, .futNext1 d₀ h0 h1 hr1, _, ⟨C1, rfl, hun, hne1 (nx_some R hne), rfl⟩, hcov'⟩

/-- **Causing `○_{I₁} … ○_{Iₙ} φ`** with `Iₖ = [0, ∞)`. -/
theorem nextU_sound (hid : FixIdem m) {is : List Efc.Interval} {Is : List Draft.Interval}
    (hlen : is.length = Is.length) (hIs : Is ≠ []) (hall : ∀ I ∈ Is, ∀ k : ℕ, k ∈ I)
    {φ : UFormula S.voc} {𝒞 : Logic.CSet S.voc}
    (hr : Rw Γ P .C φ 𝒞) {C : Set (LClause S.voc)} (hC : C ∈ 𝒞) {cs0 cls : List Enf.Clause}
    (hcov : Covers P N ctx m C (cs0.map (renCl m))) (hnx : Enf.nextCls is (cs0.map (renCl m)) = some cls) :
    ∃ 𝒞' : Logic.CSet S.voc, Rw Γ P .C (nextsL Is φ) 𝒞' ∧ ∃ C' ∈ 𝒞', Covers P N ctx m C' cls := by
  have R := nextCls_rel hnx
  obtain ⟨C1, hr1, hun, hec, -⟩ := top_clauses hid hr hC hcov (nx_simple R)
  have hcov' := covers_nx (P := P) hec R (nextsL Is φ)
  rw [hlen] at hcov'
  exact ⟨_, .futNextU hIs hall hr1, _, ⟨C1, rfl, hun, rfl⟩, hcov'⟩

/-- **Suppressing `○_{I₁} … ○_{Iₙ} φ`**. -/
theorem nextS_sound (hid : FixIdem m) {is : List Efc.Interval} {Is : List Draft.Interval}
    (hlen : is.length = Is.length) (hIs : Is ≠ []) {φ : UFormula S.voc} {𝒞 : Logic.CSet S.voc}
    (hr : Rw Γ P .S φ 𝒞) {C : Set (LClause S.voc)} (hC : C ∈ 𝒞) {cs0 cls : List Enf.Clause}
    (hcov : Covers P N ctx m C (cs0.map (renCl m))) (hnx : Enf.nextCls is (cs0.map (renCl m)) = some cls) :
    ∃ 𝒞' : Logic.CSet S.voc, Rw Γ P .S (nextsL Is φ) 𝒞' ∧ ∃ C' ∈ 𝒞', Covers P N ctx m C' cls := by
  have R := nextCls_rel hnx
  obtain ⟨C1, hr1, hun, hec, -⟩ := top_clauses hid hr hC hcov (nx_simple R)
  have hcov' := covers_nx (P := P) hec R (.neg (nextsL Is φ))
  rw [hlen] at hcov'
  exact ⟨_, .futNextS hIs hr1, _, ⟨C1, rfl, hun, rfl⟩, hcov'⟩

end nx

end EnfflashVerified
