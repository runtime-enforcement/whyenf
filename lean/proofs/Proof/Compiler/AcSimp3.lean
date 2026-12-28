/-
  `acSimplify` keeps the meaning of plain formulas (`acSimplify_sound`).
-/
import Proof.Compiler.AcSimp2
import Proof.FormMean

namespace EnfflashVerified
open Draft (Vocabulary Program Item Clause Interpretation Tables REv Eval Interp rows window Col Sign SecKind DKind Term Atom Filter Val EGuard EGuards GArg Label Formula Str
  WorkingSet evalList? Enforcer DB DBOf InDB shown Event repeatUntilUnchanged)
open EnfflashVerified.EfNew (Trace Seq runA proLoop proRange iter)
open Efc

variable {V : Type} {S : EnfflashCore.Sem V} {N : Names Efc.TVar V} {P : Allowed}

/-- A formula without instances is not a `pred'`: `unpr'` is its form. -/
theorem unpr'_ok {f : Enf.TF} (h : acOkF P f = true) : Efc.unpr' f = f.form := by
  obtain ⟨g, u⟩ := f
  cases g <;> simp_all [Efc.unpr', acOkF, acOkForm, Efc.F.form]

/-! ## Equivalent formulas of MFOTL -/

/-- `ψ` means what `φ` does, and has no other free variables. -/
def Eqv (φ ψ : UFormula S.voc) : Prop := (∀ σ v i, ψ.sat σ v i ↔ φ.sat σ v i) ∧ ψ.fv ⊆ φ.fv

namespace Eqv
variable {φ φ' ψ ψ' : UFormula S.voc}

theorem refl (φ : UFormula S.voc) : Eqv φ φ := ⟨fun _ _ _ => Iff.rfl, le_rfl⟩

theorem trans {χ : UFormula S.voc} (h1 : Eqv φ ψ) (h2 : Eqv ψ χ) : Eqv φ χ :=
  ⟨fun σ v i => (h2.1 σ v i).trans (h1.1 σ v i), h2.2.trans h1.2⟩

theorem neg (h : Eqv φ φ') : Eqv (.neg φ) (.neg φ') :=
  ⟨fun σ v i => by simp only [Draft.Formula.sat, h.1], h.2⟩

theorem and (h : Eqv φ φ') (h' : Eqv ψ ψ') : Eqv (.and φ ψ) (.and φ' ψ') :=
  ⟨fun σ v i => by simp only [Draft.Formula.sat, h.1, h'.1], Set.union_subset_union h.2 h'.2⟩

theorem ex (x) (h : Eqv φ φ') : Eqv (.ex x φ) (.ex x φ') :=
  ⟨fun σ v i => by simp only [Draft.Formula.sat, h.1], Set.diff_subset_diff_left h.2⟩

theorem next (I) (h : Eqv φ φ') : Eqv (.next I φ) (.next I φ') :=
  ⟨fun σ v i => by simp only [Draft.Formula.sat, h.1], h.2⟩

theorem prev (I) (h : Eqv φ φ') : Eqv (.prev I φ) (.prev I φ') :=
  ⟨fun σ v i => by simp only [Draft.Formula.sat, h.1], h.2⟩

theorem since (I) (h : Eqv φ φ') (h' : Eqv ψ ψ') : Eqv (.since I φ ψ) (.since I φ' ψ') :=
  ⟨fun σ v i => by simp only [Draft.Formula.sat, h.1, h'.1], Set.union_subset_union h.2 h'.2⟩

theorem «until» (I) (h : Eqv φ φ') (h' : Eqv ψ ψ') : Eqv (.«until» I φ ψ) (.«until» I φ' ψ') :=
  ⟨fun σ v i => by simp only [Draft.Formula.sat, h.1, h'.1], Set.union_subset_union h.2 h'.2⟩

theorem or (h : Eqv φ φ') (h' : Eqv ψ ψ') : Eqv (UFormula.or φ ψ) (UFormula.or φ' ψ') :=
  ((h.neg).and h'.neg).neg

theorem imp (h : Eqv φ φ') (h' : Eqv ψ ψ') : Eqv (UFormula.imp φ ψ) (UFormula.imp φ' ψ') :=
  (h.and h'.neg).neg

theorem all (x) (h : Eqv φ φ') : Eqv (UFormula.all x φ) (UFormula.all x φ') := ((h.neg).ex x).neg

theorem once (I) (h : Eqv φ φ') : Eqv (UFormula.once I φ) (UFormula.once I φ') := (refl _).since I h

theorem eventually (I) (h : Eqv φ φ') : Eqv (UFormula.eventually I φ) (UFormula.eventually I φ') :=
  (refl _).«until» I h

theorem historically (I) (h : Eqv φ φ') : Eqv (UFormula.historically I φ) (UFormula.historically I φ') :=
  (h.neg.once I).neg

theorem alwaysI (I) (h : Eqv φ φ') : Eqv (UFormula.alwaysI I φ) (UFormula.alwaysI I φ') :=
  (Eqv.eventually I h.neg).neg

/-- A formula that always holds. -/
theorem to_top (h : ∀ σ v i, φ.sat σ v i) : Eqv φ .top :=
  ⟨fun σ v i => by simp only [Draft.Formula.sat, h], fun _ h => h.elim⟩

/-- A formula that never holds. -/
theorem to_bot (h : ∀ σ v i, ¬ φ.sat σ v i) : Eqv φ UFormula.bot :=
  ⟨fun σ v i => by simp only [UFormula.bot, Draft.Formula.sat, h, not_true, false_iff, not_false_eq_true],
    fun _ h => h.elim⟩

theorem top_sat (h : Eqv φ .top) σ v i : φ.sat σ v i := (h.1 σ v i).1 trivial

theorem bot_sat (h : Eqv φ UFormula.bot) σ v i : ¬ φ.sat σ v i := fun hs =>
  ((h.1 σ v i).2 hs) trivial

/-- A let whose body means the same. -/
theorem letin (E : S.voc.ℰ) (xs : List S.voc.𝕍) (h : Eqv φ φ') (h' : Eqv ψ ψ') :
    Eqv (.letin E xs φ ψ) (.letin E xs φ' ψ') := by
  refine ⟨fun σ v i => ?_, h'.2⟩
  simp only [Draft.Formula.sat]
  have heq : (fun j => σ.D j ∪ {ev | ∃ v', ev = (E, xs.map v') ∧ φ'.sat σ v' j}) =
      (fun j => σ.D j ∪ {ev | ∃ v', ev = (E, xs.map v') ∧ φ.sat σ v' j}) := by
    funext j; ext ev
    simp only [Set.mem_union, Set.mem_setOf_eq]
    exact or_congr_right (exists_congr fun v' => and_congr_right fun _ => h.1 σ v' j)
  rw [heq]
  exact h'.1 _ v i

/-- An aggregation whose body means the same, and has the same free variables. -/
theorem agg (ys : List S.voc.𝕍) (ω : S.voc.Ω) (ss : List (Term S.voc.toNames)) (gs : List S.voc.𝕍) (hx : φ.fv ⊆ φ'.fv)
    (h : Eqv φ φ') : Eqv (.agg ys ω ss gs φ) (.agg ys ω ss gs φ') := by
  have hf : φ'.fv = φ.fv := h.2.antisymm hx
  exact ⟨fun σ v i => by simp only [Draft.Formula.sat, hf, h.1], le_rfl⟩

end Eqv

/-! ## Compiler formulas -/

theorem formula_form (g : Enf.TF) : formula (S := S) N g = form N g.form := by cases g; rfl

theorem acOkF_form (g : Enf.TF) : acOkF P g = acOkForm P g.form := by cases g; rfl

theorem plain_form (g : Enf.TF) : g.plain = g.form.plain := by cases g; rfl

/-- The result of a step that keeps the meaning. -/
def Good (P : Allowed) (N : Names Efc.TVar V) (φ : UFormula S.voc) (r : Efc.Form Efc.TVar Unit) : Prop :=
  ∃ φ', form N r = some φ' ∧ Eqv φ φ' ∧ acOkForm P r = true

theorem good_TT {φ : UFormula S.voc} (h : ∀ σ v i, φ.sat σ v i) : Good P N φ .TT :=
  ⟨.top, rfl, Eqv.to_top h, rfl⟩

theorem good_FF {φ : UFormula S.voc} (h : ∀ σ v i, ¬ φ.sat σ v i) : Good P N φ .FF :=
  ⟨UFormula.bot, rfl, Eqv.to_bot h, rfl⟩

theorem good_of {φ φ' : UFormula S.voc} {r : Efc.Form Efc.TVar Unit} (h : form N r = some φ') (he : Eqv φ φ')
    (hp : acOkForm P r = true) : Good P N φ r := ⟨φ', h, he, hp⟩

/-- The simplified argument, when it is `⊤` or `⊥`. -/
theorem arg_TT {g : Enf.TF} {φ' : UFormula S.voc} (h : formula N g = some φ') (hg : g.form = .TT) :
    φ' = .top := by
  rw [formula_form, hg] at h; cases h; rfl

theorem arg_FF {g : Enf.TF} {φ' : UFormula S.voc} (h : formula N g = some φ') (hg : g.form = .FF) :
    φ' = UFormula.bot := by
  rw [formula_form, hg] at h; cases h; rfl

/-! ## Temporal and quantifier facts -/

section facts
variable {φ ψ : UFormula S.voc} {I : Draft.Interval}

theorem once_true (h0 : 0 ∈ I) (h : ∀ σ v i, φ.sat σ v i) σ v i : (UFormula.once I φ).sat σ v i :=
  ⟨i, le_rfl, by simpa using h0, h σ v i, fun k hk hk' => absurd hk' (not_le.2 hk)⟩

theorem once_false (h : ∀ σ v i, ¬ φ.sat σ v i) σ v i : ¬ (UFormula.once I φ).sat σ v i :=
  fun ⟨j, _, _, hj, _⟩ => h σ v j hj

theorem ev_true (h0 : 0 ∈ I) (h : ∀ σ v i, φ.sat σ v i) σ v i : (UFormula.eventually I φ).sat σ v i :=
  ⟨i, le_rfl, by simpa using h0, h σ v i, fun k hk hk' => absurd hk' (not_lt.2 hk)⟩

theorem ev_false (h : ∀ σ v i, ¬ φ.sat σ v i) σ v i : ¬ (UFormula.eventually I φ).sat σ v i :=
  fun ⟨j, _, _, hj, _⟩ => h σ v j hj

theorem since_now (h : ∀ σ v i, ¬ φ.sat σ v i) σ v i :
    (Draft.Formula.since I φ ψ).sat σ v i ↔ 0 ∈ I ∧ ψ.sat σ v i := by
  constructor
  · rintro ⟨j, hj, hI, hψ, hφ⟩
    rcases lt_or_eq_of_le hj with hj | rfl
    · exact (h σ v i (hφ i hj le_rfl)).elim
    · exact ⟨by simpa using hI, hψ⟩
  · rintro ⟨h0, hψ⟩
    exact ⟨i, le_rfl, by simpa using h0, hψ, fun k hk hk' => absurd hk' (not_le.2 hk)⟩

theorem until_now (h : ∀ σ v i, ¬ φ.sat σ v i) σ v i :
    (Draft.Formula.«until» I φ ψ).sat σ v i ↔ 0 ∈ I ∧ ψ.sat σ v i := by
  constructor
  · rintro ⟨j, hj, hI, hψ, hφ⟩
    rcases lt_or_eq_of_le hj with hj | rfl
    · exact (h σ v i (hφ i le_rfl hj)).elim
    · exact ⟨by simpa using hI, hψ⟩
  · rintro ⟨h0, hψ⟩
    exact ⟨i, le_rfl, by simpa using h0, hψ, fun k hk hk' => absurd hk' (not_lt.2 hk)⟩

theorem since_false (h : ∀ σ v i, ¬ ψ.sat σ v i) σ v i : ¬ (Draft.Formula.since I φ ψ).sat σ v i :=
  fun ⟨j, _, _, hj, _⟩ => h σ v j hj

theorem until_false (h : ∀ σ v i, ¬ ψ.sat σ v i) σ v i : ¬ (Draft.Formula.«until» I φ ψ).sat σ v i :=
  fun ⟨j, _, _, hj, _⟩ => h σ v j hj

end facts

/-! ## The simplifier -/

variable (hN : DomOk N)
include hN

theorem sim_of_eqv {f g : Enf.TF} {φ φ' : UFormula S.voc} (hf : formula N f = some φ) (hg : formula N g = some φ')
    (he : Eqv φ φ') : Sim (S := S) N f g :=
  ⟨⟨φ', hg⟩, fun σ v i => by rw [T_of hf, T_of hg]; exact he.1 σ v i, by rw [TV_of hf, TV_of hg]; exact he.2⟩

theorem and_good (s : Side) (fs : List Enf.TF) {φ : UFormula S.voc} (h : conj N fs = some φ)
    (hl : List.Forall₂ (fun f g => Sim (S := S) N f g ∧ acOkF P g = true) fs (acSimplifyList fs)) :
    Good P N φ (acSimplifyCore (.and s fs)) := by
  obtain ⟨-, hsat, hfv⟩ := conj_iff fs h
  have hL := lsim_forall₂ true hl
  obtain ⟨⟨φ', hφ'⟩, hsem, hsub, hpl⟩ := and_tail hN s (acSimplifyList fs) hL.ok
  rw [acSimplifyCore]
  refine ⟨φ', hφ', ⟨fun σ v i => ?_, ?_⟩, hpl⟩
  · have h1 := hsem σ v i
    rw [T_of hφ'] at h1
    have h2 := hL.sem σ v i
    simp only [LMeans, if_true] at h2
    rw [h1, h2, hsat]; rfl
  · have := hsub; rw [TV_of hφ'] at this
    rw [hfv]; exact this.trans hL.fv

theorem or_good (s : Side) (fs : List Enf.TF) {φ : UFormula S.voc} (h : disj N fs = some φ)
    (hl : List.Forall₂ (fun f g => Sim (S := S) N f g ∧ acOkF P g = true) fs (acSimplifyList fs)) :
    Good P N φ (acSimplifyCore (.or s fs)) := by
  obtain ⟨-, hsat, hfv⟩ := disj_iff fs h
  have hL := lsim_forall₂ false hl
  obtain ⟨⟨φ', hφ'⟩, hsem, hsub, hpl⟩ := or_tail hN s (acSimplifyList fs) hL.ok
  rw [acSimplifyCore]
  refine ⟨φ', hφ', ⟨fun σ v i => ?_, ?_⟩, hpl⟩
  · have h1 := hsem σ v i
    rw [T_of hφ'] at h1
    have h2 := hL.sem σ v i
    simp only [LMeans, Bool.false_eq_true, if_false] at h2
    rw [h1, h2, hsat]; rfl
  · have := hsub; rw [TV_of hφ'] at this
    rw [hfv]; exact this.trans hL.fv

omit hN in
theorem acOk_of_form {g : Enf.TF} (h : acOkF P g = true) : acOkForm P g.form = true := by rw [← acOkF_form]; exact h

omit hN in
theorem formula_of_form {g : Enf.TF} {φ : UFormula S.voc} (h : formula N g = some φ) : form N g.form = some φ := by
  rw [← formula_form]; exact h

omit hN in
theorem good_iff {φ φ' : UFormula S.voc} {r : Efc.Form Efc.TVar Unit} (h : form N r = some φ')
    (hs : ∀ σ v i, φ'.sat σ v i ↔ φ.sat σ v i) (hfv : φ'.fv ⊆ φ.fv) (hp : acOkForm P r = true) : Good P N φ r :=
  ⟨φ', h, ⟨hs, hfv⟩, hp⟩

/-- What the bodies of aggregations need, if `P` allows these. -/
structure AcBodyOk (S : EnfflashCore.Sem V) (P : Allowed) (N : Names Efc.TVar V) : Prop where
  /-- The simplified body that `keepVars` keeps has all the free variables. -/
  keep : ∀ {f f' : Enf.TF} {φ φ' : UFormula S.voc}, P.body f = true → acOkF P f' = true →
    (fv f).all (fv f').contains = true → (∀ x ∈ F.allVars f', x ∈ F.allVars f) →
    formula N f = some φ → formula N f' = some φ' → φ.fv ⊆ φ'.fv

omit hN in
theorem bodyOk_none : AcBodyOk S none N := ⟨fun h => by simp [Allowed.body] at h⟩

omit hN in
/-- The body that `keepVars` gives, for a simplified body. -/
theorem keepVars_good (hB : AcBodyOk S P N) {f f' : Enf.TF} {φ φ' : UFormula S.voc} (hb : P.body f = true)
    (hf : acOkF P f = true) (h : formula N f = some φ) (h' : formula N f' = some φ') (he : Eqv φ φ')
    (hf' : acOkF P f' = true) :
    ∃ ψ, formula N (keepVars f f') = some ψ ∧ Eqv φ ψ ∧ φ.fv ⊆ ψ.fv ∧
      (P.body (keepVars f f') && acOkF P (keepVars f f')) = true := by
  unfold keepVars
  split
  · rename_i hk
    rw [Bool.and_eq_true] at hk
    have hs : ∀ x ∈ F.allVars f', x ∈ F.allVars f := fun x hx => by
      have := List.all_eq_true.1 hk.2 x hx
      obtain ⟨y, hy, he⟩ := List.any_eq_true.1 (by rw [List.contains_eq_any_beq] at this; exact this)
      rw [tvar_beq (x := x) (y := y) he]
      exact List.mem_eraseDups.1 hy
    refine ⟨φ', h', he, hB.keep hb hf' hk.1 hs h h', ?_⟩
    rw [Bool.and_eq_true]; refine ⟨?_, hf'⟩
    cases P with
    | none => cases hb
    | some p => exact List.all_eq_true.2 fun x hx => List.all_eq_true.1 hb x (hs x hx)
  · exact ⟨φ, h, Eqv.refl _, le_rfl, by rw [hb, hf]; rfl⟩

omit hN in
/-- The body of a LET: `keepPars` gives the simplified one or the one it had. -/
theorem keepPars_let {xs : List String} {f f' : Enf.TF} {φ φ' : UFormula S.voc} (hf : acOkF P f = true) (h : formula N f = some φ)
    (h' : formula N f' = some φ') (he : Eqv φ φ') (hf' : acOkF P f' = true) :
    ∃ ψ, formula N (keepPars xs f f') = some ψ ∧ Eqv φ ψ ∧ acOkF P (keepPars xs f f') = true := by
  unfold keepPars
  split
  · exact ⟨φ', h', he, hf'⟩
  · exact ⟨φ, h, Eqv.refl _, hf⟩

variable (hB : AcBodyOk S P N)
include hB

mutual
theorem acs_soundP : ∀ (f : Enf.TF) (φ : UFormula S.voc), acOkF P f = true → formula N f = some φ →
    ∃ φ', formula N (acSimplify f) = some φ' ∧ Eqv φ φ' ∧ acOkF P (acSimplify f) = true
  | .mk f u, φ, hp, h => by
    simp only [acSimplify, formula, acOkF] at hp h ⊢
    exact acsCore_sound f φ hp h

theorem acsCore_sound : ∀ (f : Efc.Form Efc.TVar Unit) (φ : UFormula S.voc), acOkForm P f = true → form N f = some φ →
    Good P N φ (acSimplifyCore f)
  | .TT, φ, _, h => by rw [acSimplifyCore]; exact ⟨φ, h, Eqv.refl _, rfl⟩
  | .FF, φ, _, h => by rw [acSimplifyCore]; exact ⟨φ, h, Eqv.refl _, rfl⟩
  | .eqConst _ _, φ, _, h => by rw [acSimplifyCore]; exact ⟨φ, h, Eqv.refl _, rfl⟩
  | .pred _ _, φ, _, h => by rw [acSimplifyCore]; exact ⟨φ, h, Eqv.refl _, rfl⟩
  | .pred' .., _, hp, _ | .flet' .., _, hp, _ => by simp [acOkForm] at hp
  | .agg y op t gs f, φ, hp, h => by
    simp only [acOkForm, Bool.and_eq_true] at hp
    simp only [form, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨φf, hφf, rfl⟩ := h
    obtain ⟨φ', h', he, hp'⟩ := acs_soundP f φf hp.2 hφf
    obtain ⟨ψ, hψ, heψ, hv, hpψ⟩ := keepVars_good hB hp.1 hp.2 hφf h' he hp'
    rw [acSimplifyCore]
    exact good_of (by simp [form, hψ]) (Eqv.agg _ _ _ _ hv heψ) (by rw [acOkForm]; exact hpψ)
  | .top ys op ts gs f, φ, hp, h => by
    simp only [acOkForm, Bool.and_eq_true] at hp
    simp only [form, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨φf, hφf, rfl⟩ := h
    obtain ⟨φ', h', he, hp'⟩ := acs_soundP f φf hp.2 hφf
    obtain ⟨ψ, hψ, heψ, hv, hpψ⟩ := keepVars_good hB hp.1 hp.2 hφf h' he hp'
    rw [acSimplifyCore]
    exact good_of (by simp [form, hψ]) (Eqv.agg _ _ _ _ hv heψ) (by rw [acOkForm]; exact hpψ)
  | .flet r e vs f g, φ, hp, h => by
    simp only [acOkForm, Bool.and_eq_true] at hp
    simp only [form, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨φf, hφf, φg, hφg, rfl⟩ := h
    obtain ⟨φ0, h0, he0, hp0⟩ := acs_soundP f φf hp.1.2 hφf
    obtain ⟨ψ', hg', heg, hpg'⟩ := acs_soundP g φg hp.2 hφg
    rw [acSimplifyCore]
    generalize (vs.map fun p => VarLike.ident p.1) = xs
    obtain ⟨φ', h', he, hp'⟩ := keepPars_let (xs := xs) hp.1.2 hφf h0 he0 hp0
    exact good_of (by simp [form, h', hg']) (Eqv.letin _ _ he heg) (by simp [acOkForm, hp.1.1, hp', hpg'])
  | .neg f, φ, hp, h => by
    simp only [acOkForm] at hp
    simp only [form, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨φf, hφf, rfl⟩ := h
    obtain ⟨φ', h', he, hp'⟩ := acs_soundP f φf hp hφf
    rcases f with ⟨g, u⟩
    cases g
    case neg f2 =>
      simp only [acOkF, acOkForm] at hp
      simp only [formula, form, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hφf
      obtain ⟨φ2, hφ2, rfl⟩ := hφf
      obtain ⟨φ'', h'', he'', hp''⟩ := acs_soundP f2 φ2 hp hφ2
      rw [acSimplifyCore]
      exact good_iff (formula_of_form h'') (fun σ v i => by simp only [Draft.Formula.sat, not_not]; exact he''.1 σ v i)
        he''.2 (acOk_of_form hp'')
    all_goals
      rw [acSimplifyCore]
      generalize (acSimplify (.mk _ u) : Enf.TF) = f' at h' hp' ⊢
      simp (disch := assumption) only [unpr'_ok]
      split
      · rename_i heq; cases arg_TT h' heq
        exact good_FF fun σ v i hs => hs (he.top_sat σ v i)
      · rename_i heq; cases arg_FF h' heq
        exact good_TT fun σ v i => he.bot_sat σ v i
      · exact good_of (by simp [form, h']) he.neg (by simpa [acOkForm] using hp')
    all_goals (intro _ _ h; cases h)
  | .and s fs, φ, hp, h => by
    simp only [acOkForm] at hp
    exact and_good hN s fs h (acsList_sound fs hp (conj_iff fs h).1)
  | .or s fs, φ, hp, h => by
    simp only [acOkForm] at hp
    exact or_good hN s fs h (acsList_sound fs hp (disj_iff fs h).1)
  | .imp s f g, φ, hp, h => by
    simp only [acOkForm, Bool.and_eq_true] at hp
    simp only [form, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨φf, hφf, φg, hφg, rfl⟩ := h
    obtain ⟨φ', h', he, hp'⟩ := acs_soundP f φf hp.1 hφf
    obtain ⟨ψ', hg', heg, hpg'⟩ := acs_soundP g φg hp.2 hφg
    rw [acSimplifyCore]
    generalize acSimplify f = f' at h' hp' ⊢
    generalize acSimplify g = g' at hg' hpg' ⊢
    simp (disch := assumption) only [unpr'_ok]
    split
    · rename_i heq; cases arg_FF h' heq
      exact good_TT fun σ v i hs => he.bot_sat σ v i hs.1
    · have heq : g'.form = .TT := by assumption
      cases arg_TT hg' heq
      exact good_TT fun σ v i hs => hs.2 (heg.top_sat σ v i)
    · have heq1 : f'.form = .TT := by assumption
      have heq2 : g'.form = .FF := by assumption
      cases arg_TT h' heq1; cases arg_FF hg' heq2
      exact good_FF fun σ v i hs => hs ⟨he.top_sat σ v i, heg.bot_sat σ v i⟩
    · have heq : f'.form = .TT := by assumption
      cases arg_TT h' heq
      refine good_iff (formula_of_form hg') (fun σ v i => ?_) ?_ (acOk_of_form hpg')
      · simp only [UFormula.imp, Draft.Formula.sat, not_and, not_not]
        rw [heg.1 σ v i]; exact ⟨fun h _ => h, fun h => h (he.top_sat σ v i)⟩
      · exact heg.2.trans Set.subset_union_right
    · have heq : g'.form = .FF := by assumption
      cases arg_FF hg' heq
      refine good_iff (φ' := .neg φ') (by simp [form, h']) (fun σ v i => ?_) ?_ (by simpa [acOkForm] using hp')
      · simp only [UFormula.imp, Draft.Formula.sat, not_and, not_not]
        rw [he.1 σ v i]; exact ⟨fun h h' => (h h').elim, fun h h' => (heg.bot_sat σ v i (h h')).elim⟩
      · exact he.2.trans Set.subset_union_left
    · exact good_of (by simp [form, h', hg']) (he.imp heg) (by simp [acOkForm, hp', hpg'])
  | .exists x f, φ, hp, h => by
    simp only [acOkForm] at hp
    simp only [form, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨φf, hφf, rfl⟩ := h
    obtain ⟨φ', h', he, hp'⟩ := acs_soundP f φf hp hφf
    rw [acSimplifyCore]
    generalize acSimplify f = f' at h' hp' ⊢
    simp (disch := assumption) only [unpr'_ok]
    split
    · rename_i heq; cases arg_TT h' heq
      exact good_TT fun σ v i => ⟨N.dom (.int 0), he.top_sat _ _ _⟩
    · rename_i heq; cases arg_FF h' heq
      exact good_FF fun σ v i ⟨d, hd⟩ => he.bot_sat _ _ _ hd
    · exact good_of (by simp [form, h']) (he.ex _) (by simpa [acOkForm] using hp')
  | .forall x f, φ, hp, h => by
    simp only [acOkForm] at hp
    simp only [form, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨φf, hφf, rfl⟩ := h
    obtain ⟨φ', h', he, hp'⟩ := acs_soundP f φf hp hφf
    rw [acSimplifyCore]
    generalize acSimplify f = f' at h' hp' ⊢
    simp (disch := assumption) only [unpr'_ok]
    split
    · rename_i heq; cases arg_TT h' heq
      exact good_TT fun σ v i ⟨d, hd⟩ => hd (he.top_sat _ _ _)
    · rename_i heq; cases arg_FF h' heq
      exact good_FF fun σ v i hs => hs ⟨N.dom (.int 0), he.bot_sat _ _ _⟩
    · exact good_of (by simp [form, h']) (he.all _) (by simpa [acOkForm] using hp')
  | .prev i f, φ, hp, h => by
    simp only [acOkForm] at hp
    simp only [form, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨I, hI, φf, hφf, rfl⟩ := h
    obtain ⟨φ', h', he, hp'⟩ := acs_soundP f φf hp hφf
    rw [acSimplifyCore]
    exact good_of (by simp [form, hI, h']) (he.prev I) (by simpa [acOkForm] using hp')
  | .next i f, φ, hp, h => by
    simp only [acOkForm] at hp
    simp only [form, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨I, hI, φf, hφf, rfl⟩ := h
    obtain ⟨φ', h', he, hp'⟩ := acs_soundP f φf hp hφf
    rw [acSimplifyCore]
    exact good_of (by simp [form, hI, h']) (he.next I) (by simpa [acOkForm] using hp')
  | .once i f, φ, hp, h => by
    simp only [acOkForm] at hp
    simp only [form, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨I, hI, φf, hφf, rfl⟩ := h
    obtain ⟨φ', h', he, hp'⟩ := acs_soundP f φf hp hφf
    rw [acSimplifyCore]
    generalize acSimplify f = f' at h' hp' ⊢
    simp (disch := assumption) only [unpr'_ok]
    split
    · rename_i heq; cases arg_FF h' heq
      exact good_FF (once_false he.bot_sat)
    · rename_i heq; cases arg_TT h' heq
      split
      · rename_i hz
        exact good_TT (once_true ((interval_hasZero hI).1 hz) he.top_sat)
      · exact good_of (by simp [form, hI, h']) (he.once I) (by simpa [acOkForm] using hp')
    · exact good_of (by simp [form, hI, h']) (he.once I) (by simpa [acOkForm] using hp')
  | .eventually i f, φ, hp, h => by
    simp only [acOkForm] at hp
    simp only [form, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨I, hI, φf, hφf, rfl⟩ := h
    obtain ⟨φ', h', he, hp'⟩ := acs_soundP f φf hp hφf
    rw [acSimplifyCore]
    generalize acSimplify f = f' at h' hp' ⊢
    simp (disch := assumption) only [unpr'_ok]
    split
    · rename_i heq; cases arg_FF h' heq
      exact good_FF (ev_false he.bot_sat)
    · rename_i heq; cases arg_TT h' heq
      split
      · rename_i hz
        exact good_TT (ev_true ((interval_hasZero hI).1 hz) he.top_sat)
      · exact good_of (by simp [form, hI, h']) (he.eventually I) (by simpa [acOkForm] using hp')
    · exact good_of (by simp [form, hI, h']) (he.eventually I) (by simpa [acOkForm] using hp')
  | .historically i f, φ, hp, h => by
    simp only [acOkForm] at hp
    simp only [form, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨I, hI, φf, hφf, rfl⟩ := h
    obtain ⟨φ', h', he, hp'⟩ := acs_soundP f φf hp hφf
    rw [acSimplifyCore]
    generalize acSimplify f = f' at h' hp' ⊢
    simp (disch := assumption) only [unpr'_ok]
    split
    · rename_i heq; cases arg_FF h' heq
      split
      · rename_i hz
        exact good_FF fun σ v i hs => hs (once_true (φ := .neg φf) ((interval_hasZero hI).1 hz)
          (fun σ v i => he.bot_sat σ v i) σ v i)
      · exact good_of (by simp [form, hI, h']) (he.historically I) (by simpa [acOkForm] using hp')
    · rename_i heq; cases arg_TT h' heq
      exact good_TT fun σ v i => once_false (φ := .neg φf) (fun σ v i hn => hn (he.top_sat σ v i)) σ v i
    · exact good_of (by simp [form, hI, h']) (he.historically I) (by simpa [acOkForm] using hp')
  | .always i f, φ, hp, h => by
    simp only [acOkForm] at hp
    simp only [form, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨I, hI, φf, hφf, rfl⟩ := h
    obtain ⟨φ', h', he, hp'⟩ := acs_soundP f φf hp hφf
    rw [acSimplifyCore]
    generalize acSimplify f = f' at h' hp' ⊢
    simp (disch := assumption) only [unpr'_ok]
    split
    · rename_i heq; cases arg_FF h' heq
      split
      · rename_i hz
        exact good_FF fun σ v i hs => hs (ev_true (φ := .neg φf) ((interval_hasZero hI).1 hz)
          (fun σ v i => he.bot_sat σ v i) σ v i)
      · exact good_of (by simp [form, hI, h']) (he.alwaysI I) (by simpa [acOkForm] using hp')
    · rename_i heq; cases arg_TT h' heq
      exact good_TT fun σ v i => ev_false (φ := .neg φf) (fun σ v i hn => hn (he.top_sat σ v i)) σ v i
    · exact good_of (by simp [form, hI, h']) (he.alwaysI I) (by simpa [acOkForm] using hp')
  | .since s i f g, φ, hp, h => by
    simp only [acOkForm, Bool.and_eq_true] at hp
    simp only [form, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨I, hI, φf, hφf, φg, hφg, rfl⟩ := h
    obtain ⟨φ', h', he, hp'⟩ := acs_soundP f φf hp.1 hφf
    obtain ⟨ψ', hg', heg, hpg'⟩ := acs_soundP g φg hp.2 hφg
    rw [acSimplifyCore]
    generalize acSimplify f = f' at h' hp' ⊢
    generalize acSimplify g = g' at hg' hpg' ⊢
    simp (disch := assumption) only [unpr'_ok]
    split
    · rename_i heq; cases arg_FF hg' heq
      exact good_FF (since_false heg.bot_sat)
    · have heq : f'.form = .FF := by assumption
      cases arg_FF h' heq
      split
      · rename_i hz
        refine good_iff (formula_of_form hg') (fun σ v i => ?_) (heg.2.trans Set.subset_union_right)
          (acOk_of_form hpg')
        rw [since_now he.bot_sat, heg.1 σ v i]
        exact ⟨fun h => ⟨(interval_hasZero hI).1 hz, h⟩, fun h => h.2⟩
      · rename_i hz
        exact good_FF fun σ v i hs => hz ((interval_hasZero hI).2 ((since_now he.bot_sat σ v i).1 hs).1)
    · have heq1 : f'.form = .TT := by assumption
      have heq2 : g'.form = .TT := by assumption
      cases arg_TT h' heq1; cases arg_TT hg' heq2
      split
      · rename_i hz
        exact good_TT fun σ v i => ⟨i, le_rfl, by simpa using (interval_hasZero hI).1 hz, heg.top_sat σ v i,
          fun k _ _ => he.top_sat σ v k⟩
      · exact good_of (by simp [form, hI, hg', UFormula.once]) (he.since I heg) (by simpa [acOkForm] using hpg')
    · have heq : f'.form = .TT := by assumption
      cases arg_TT h' heq
      exact good_of (by simp [form, hI, hg', UFormula.once]) (he.since I heg) (by simpa [acOkForm] using hpg')
    · exact good_of (by simp [form, hI, h', hg']) (he.since I heg) (by simp [acOkForm, hp', hpg'])
  | .until s i f g, φ, hp, h => by
    simp only [acOkForm, Bool.and_eq_true] at hp
    simp only [form, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨I, hI, φf, hφf, φg, hφg, rfl⟩ := h
    obtain ⟨φ', h', he, hp'⟩ := acs_soundP f φf hp.1 hφf
    obtain ⟨ψ', hg', heg, hpg'⟩ := acs_soundP g φg hp.2 hφg
    rw [acSimplifyCore]
    generalize acSimplify f = f' at h' hp' ⊢
    generalize acSimplify g = g' at hg' hpg' ⊢
    simp (disch := assumption) only [unpr'_ok]
    split
    · rename_i heq; cases arg_FF hg' heq
      exact good_FF (until_false heg.bot_sat)
    · have heq : f'.form = .FF := by assumption
      cases arg_FF h' heq
      split
      · rename_i hz
        refine good_iff (formula_of_form hg') (fun σ v i => ?_) (heg.2.trans Set.subset_union_right)
          (acOk_of_form hpg')
        rw [until_now he.bot_sat, heg.1 σ v i]
        exact ⟨fun h => ⟨(interval_hasZero hI).1 hz, h⟩, fun h => h.2⟩
      · rename_i hz
        exact good_FF fun σ v i hs => hz ((interval_hasZero hI).2 ((until_now he.bot_sat σ v i).1 hs).1)
    · have heq1 : f'.form = .TT := by assumption
      have heq2 : g'.form = .TT := by assumption
      cases arg_TT h' heq1; cases arg_TT hg' heq2
      split
      · rename_i hz
        exact good_TT fun σ v i => ⟨i, le_rfl, by simpa using (interval_hasZero hI).1 hz, heg.top_sat σ v i,
          fun k _ _ => he.top_sat σ v k⟩
      · exact good_of (by simp [form, hI, hg', UFormula.eventually]) (he.«until» I heg) (by simpa [acOkForm] using hpg')
    · have heq : f'.form = .TT := by assumption
      cases arg_TT h' heq
      exact good_of (by simp [form, hI, hg', UFormula.eventually]) (he.«until» I heg) (by simpa [acOkForm] using hpg')
    · exact good_of (by simp [form, hI, h', hg']) (he.«until» I heg) (by simp [acOkForm, hp', hpg'])
  | .type f ty, φ, hp, h => by
    simp only [acOkForm] at hp
    simp only [form] at h
    obtain ⟨φ', h', he, hp'⟩ := acs_soundP f φ hp h
    rw [acSimplifyCore]
    generalize acSimplify f = f' at h' hp' ⊢
    simp (disch := assumption) only [unpr'_ok]
    split
    · rename_i heq; cases arg_FF h' heq; exact good_FF he.bot_sat
    · rename_i heq; cases arg_TT h' heq; exact good_TT he.top_sat
    · exact good_of (by simpa [form] using h') he (by simpa [acOkForm] using hp')
  | .label l f, φ, hp, h => by
    simp only [acOkForm] at hp
    simp only [form] at h
    obtain ⟨φ', h', he, hp'⟩ := acs_soundP f φ hp h
    rw [acSimplifyCore]
    generalize acSimplify f = f' at h' hp' ⊢
    simp (disch := assumption) only [unpr'_ok]
    split
    · rename_i heq; cases arg_FF h' heq; exact good_FF he.bot_sat
    · rename_i heq; cases arg_TT h' heq; exact good_TT he.top_sat
    · exact good_of (by simpa [form] using h') he (by simpa [acOkForm] using hp')

theorem acsList_sound : ∀ (fs : List Enf.TF), acOkL P fs = true → (∀ f ∈ fs, Tr (S := S) N f) →
    List.Forall₂ (fun f g => Sim (S := S) N f g ∧ acOkF P g = true) fs (acSimplifyList fs)
  | [], _, _ => by rw [acSimplifyList]; exact .nil
  | f :: fs, hp, htr => by
    simp only [acOkL, Bool.and_eq_true] at hp
    rw [acSimplifyList]
    obtain ⟨φ, hφ⟩ := htr f (.head _)
    obtain ⟨φ', h', he, hp'⟩ := acs_soundP f φ hp.1 hφ
    exact .cons ⟨sim_of_eqv hN hφ h' he, hp'⟩ (acsList_sound fs hp.2 fun g hg => htr g (.tail _ hg))
end

omit hB in
/-- **`acSimplify` keeps the meaning of a plain formula**, and gives one. -/
theorem acs_sound (f : Enf.TF) (φ : UFormula S.voc) (hp : f.plain = true) (h : formula N f = some φ) :
    ∃ φ', formula N (acSimplify f) = some φ' ∧ Eqv φ φ' ∧ (acSimplify f).plain = true := by
  have := acs_soundP hN (P := none) bodyOk_none f φ (by rw [acOkF_none]; exact hp) h
  simpa only [acOkF_none] using this

omit hB in
/-- `acSimplify` keeps the meaning of a plain formula, and its free variables shrink. -/
theorem acSimplify_sound {f : Enf.TF} (hp : f.plain = true) (htr : Tr (S := S) N f) :
    Sim (S := S) N f (acSimplify f) ∧ (acSimplify f).plain = true := by
  obtain ⟨φ, hφ⟩ := htr
  obtain ⟨φ', h', he, hp'⟩ := acs_sound hN f φ hp hφ
  exact ⟨sim_of_eqv hN hφ h' he, hp'⟩

end EnfflashVerified
