/-
  C3, the clauses of a derivation: the correspondence between the compiler's clauses (a
  trigger, effects) and the clauses of the logic (`Logic.LClause`: a trigger formula and one
  effect), and the steps of `replay` that change triggers (filters, renaming).

  `Covers P N ctx m C cs`: every clause of the logic `c ∈ C` has a compiler clause `cl ∈ cs` and an
  effect of it that correspond (`Corr`): the formula of `cl`'s trigger follows from `c`'s
  trigger on the structures where `P` holds, has no other free variables, and the effects agree.
  Then the program's rules are weaker than `C`'s clauses (`Logic.WeakerOn`).
-/
import Proof.Compiler.Ren
import Proof.Logic.Main

namespace EnfflashVerified
open Draft (Vocabulary Program Item Clause Interpretation Tables REv Eval Interp rows window Col Sign SecKind DKind Term Atom Filter Val EGuard EGuards GArg Label Formula Str
  WorkingSet evalList? Enforcer DB DBOf InDB shown Event repeatUntilUnchanged)
open EnfflashVerified.EfNew (Trace Seq runA proLoop proRange iter)
open Efc Logic

variable {V : Type} {S : EnfflashCore.Sem V} {N : Names Efc.TVar V}

/-- The delay of a deferred effect: the end of its interval, in seconds. -/
def delayOf : Efc.Interval → Option Int
  | .B _ b => some b.minSeconds
  | .U _ => none

/-- A deferred effect in `i` with the held let `h`: its delay `b` is the end of `i`, which is
    `setB` of the interval `i0` of the formula, and lies in it (`I`); its excuse `ξ` is `◇_I ψ`,
    where `ψ` means the plain formula `g` whose held let `replay` checked. -/
def EvOk (N : Names Efc.TVar V) (ctx : Enf.Ctx) (m : Enf.LetMap) (i : Efc.Interval) (h : Option Enf.Held)
    (b : ℕ) (ξ : UFormula S.voc) : Prop :=
  delayOf i = some (b : Int) ∧
  ∃ (i0 : Efc.Interval) (I : Draft.Interval) (g : Enf.TF) (ψ φg : UFormula S.voc),
    i = Enf.setB ctx.b i0 ∧ interval i0 = some I ∧ b ∈ I ∧ ξ = .«until» I .top ψ ∧
    g.plain = true ∧ formula N g = some φg ∧ (∀ σ v j, φg.sat σ v j ↔ ψ.sat σ v j) ∧
    Enf.heldOk ctx m ctx.held i g h = true

/-- A compiler effect and an effect of the logic. Deferred effects: their time, delay and
    excuse are not fixed here yet. -/
def EffCorr (N : Names Efc.TVar V) (ctx : Enf.Ctx) (m : Enf.LetMap) : Enf.Effect → LEff S.voc → Prop
  | .cau r ts, l => l = .now .plus (N.ev r) (terms N ts)
  | .sup r ts, l => l = .now .minus (N.ev r) (terms N ts)
  | .evCau i r ts h, l => ∃ b ξ, l = .ev .plus b (N.ev r) (terms N ts) ξ ∧ EvOk N ctx m i h b ξ
  | .evSup i r ts h, l => ∃ b ξ, l = .ev .minus b (N.ev r) (terms N ts) ξ ∧ EvOk N ctx m i h b ξ
  | .nextCau is r ts, l => ∃ ξ, l = .nexts .plus is.length (N.ev r) (terms N ts) ξ
  | .nextSup is r ts, l => ∃ ξ, l = .nexts .minus is.length (N.ev r) (terms N ts) ξ
  | .nextTT _, _ => False

/-- The clause `c` of the logic and the effect `e` of the compiler clause `cl`. -/
def Corr (P : Draft.Str S.voc → Prop) (N : Names Efc.TVar V) (ctx : Enf.Ctx) (m : Enf.LetMap) (c : LClause S.voc)
    (cl : Enf.Clause) (e : Enf.Effect) : Prop :=
  (EF.triggerFormula cl.trigger).plain = true ∧ EffCorr N ctx m e c.eff ∧
    Enf.Effect.mapPredicate (Enf.fixPredicateNames m) e = e ∧
    ∃ τ, formula N (EF.triggerFormula cl.trigger) = some τ ∧ τ.fv ⊆ c.vars ∧ ∀ σ, P σ → Mon σ c.trig τ

/-- Every clause of `C` corresponds to a clause of `cs` and one of its effects. -/
def Covers (P : Draft.Str S.voc → Prop) (N : Names Efc.TVar V) (ctx : Enf.Ctx) (m : Enf.LetMap) (C : Set (LClause S.voc))
    (cs : List Enf.Clause) : Prop :=
  ∀ c ∈ C, ∃ cl ∈ cs, ∃ e ∈ cl.effects, Corr P N ctx m c cl e

theorem covers_empty {P : Draft.Str S.voc → Prop} {m : Enf.LetMap} (cs : List Enf.Clause) :
    Covers P N ctx m ∅ cs := fun _ h => h.elim

theorem covers_union {P : Draft.Str S.voc → Prop} {m : Enf.LetMap} {C₁ C₂ : Set (LClause S.voc)}
    {cs₁ cs₂ : List Enf.Clause} (h1 : Covers P N ctx m C₁ cs₁) (h2 : Covers P N ctx m C₂ cs₂) :
    Covers P N ctx m (C₁ ∪ C₂) (cs₁ ++ cs₂) := by
  rintro c (hc | hc)
  · obtain ⟨cl, hcl, e, he, h⟩ := h1 c hc; exact ⟨cl, List.mem_append_left _ hcl, e, he, h⟩
  · obtain ⟨cl, hcl, e, he, h⟩ := h2 c hc; exact ⟨cl, List.mem_append_right _ hcl, e, he, h⟩

theorem covers_mono_cs {P : Draft.Str S.voc → Prop} {m : Enf.LetMap} {C : Set (LClause S.voc)}
    {cs cs' : List Enf.Clause} (h : Covers P N ctx m C cs) (hs : cs ⊆ cs') : Covers P N ctx m C cs' := by
  intro c hc; obtain ⟨cl, hcl, e, he, h⟩ := h c hc; exact ⟨cl, hs hcl, e, he, h⟩

/-! ## Triggers with another filter -/

theorem triggerFormula_nil {t : Enf.Trigger} (h : t.guards = []) : EF.triggerFormula t = t.filter := by
  unfold EF.triggerFormula; rw [h]

/-- The guards of a trigger, as a formula. -/
def guardF (gs : List (List Enf.TF)) : Enf.TF := Enf.mkF (.or .N (gs.map fun fs => Enf.mkF (.and .N fs)))

theorem triggerFormula_cons {t : Enf.Trigger} (h : t.guards ≠ []) :
    EF.triggerFormula t = Enf.mkF (.and .N [guardF t.guards, t.filter]) := by
  unfold EF.triggerFormula guardF
  split
  · contradiction
  · rfl

/-- The trigger with the filter `F'`, where `F'` holds where the filter and `χ` do. -/
theorem refilter {t : Enf.Trigger} {τ : UFormula S.voc} (hτ : formula N (EF.triggerFormula t) = some τ)
    (hp : (EF.triggerFormula t).plain = true) {F' : Enf.TF} {Q : Draft.Str S.voc → (S.voc.𝕍 → S.voc.𝔻) → ℕ → Prop}
    {X : Set S.voc.𝕍}
    (hF : ∀ φf, formula N t.filter = some φf → t.filter.plain = true → ∃ φ', formula N F' = some φ' ∧
      F'.plain = true ∧ φ'.fv ⊆ φf.fv ∪ X ∧ ∀ σ w i, φf.sat σ w i → Q σ w i → φ'.sat σ w i) :
    ∃ τ', formula N (EF.triggerFormula { t with filter := F' }) = some τ' ∧
      (EF.triggerFormula { t with filter := F' }).plain = true ∧ τ'.fv ⊆ τ.fv ∪ X ∧
      ∀ σ w i, τ.sat σ w i → Q σ w i → τ'.sat σ w i := by
  by_cases hg : t.guards = []
  · rw [triggerFormula_nil hg] at hτ hp
    rw [triggerFormula_nil (t := { t with filter := F' }) hg]
    exact hF τ hτ hp
  · rw [triggerFormula_cons hg] at hτ hp
    rw [triggerFormula_cons (t := { t with filter := F' }) hg]
    simp only [Enf.mkF, formula, form, conj, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.some.injEq] at hτ
    obtain ⟨γ, hγ, φf, hφf, rfl⟩ := hτ
    simp only [Enf.mkF, Efc.F.plain, Efc.Form.plain, Efc.F.plainList, Bool.and_eq_true, Bool.and_true] at hp
    obtain ⟨φ', h', hp', hfv, hs⟩ := hF φf hφf hp.2
    refine ⟨.and γ φ', ?_, ?_, ?_, fun σ w i h hχ => ⟨h.1, hs σ w i h.2 hχ⟩⟩
    · simp [Enf.mkF, formula, form, conj, hγ, h']
    · simp only [Enf.mkF, Efc.F.plain, Efc.Form.plain, Efc.F.plainList, Bool.and_eq_true, Bool.and_true]
      exact ⟨hp.1, hp'⟩
    · simp only [Draft.Formula.fv]
      intro y hy
      rcases hy with hy | hy
      · exact .inl (.inl hy)
      · rcases hfv hy with hy | hy
        · exact .inl (.inr hy)
        · exact .inr hy

/-- Every clause of `C'` has a clause of `C` with the same effect, whose trigger, with `Q`, it
    implies (on the structures where `P` holds), and at least its variables and `X`. -/
def RelQ (P : Draft.Str S.voc → Prop) (C' C : Set (LClause S.voc))
    (Q : Draft.Str S.voc → (S.voc.𝕍 → S.voc.𝔻) → ℕ → Prop) (X : Set S.voc.𝕍) : Prop :=
  ∀ c' ∈ C', ∃ c ∈ C, c'.eff = c.eff ∧ c.vars ∪ X ⊆ c'.vars ∧
      ∀ σ, P σ → ∀ w i, c'.trig.sat σ w i → c.trig.sat σ w i ∧ Q σ w i

/-- The filter `acSimplify (f flt)` holds where `flt` and `Q` do, and has no variables but
    those of `flt` and `X`. -/
def FiltQ (N : Names Efc.TVar V) (f : Enf.TF → Enf.TF) (Q : Draft.Str S.voc → (S.voc.𝕍 → S.voc.𝔻) → ℕ → Prop)
    (X : Set S.voc.𝕍) : Prop :=
  ∀ flt φf, formula N flt = some φf → flt.plain = true → ∃ φ', formula N (acSimplify (f flt)) = some φ' ∧
      (acSimplify (f flt)).plain = true ∧ φ'.fv ⊆ φf.fv ∪ X ∧
      ∀ σ w i, φf.sat σ w i → Q σ w i → φ'.sat σ w i

/-- The filters of the clauses become `acSimplify (f flt)`. -/
theorem covers_filterCls {P : Draft.Str S.voc → Prop} {m : Enf.LetMap} {C C' : Set (LClause S.voc)}
    {cs : List Enf.Clause} (hcov : Covers P N ctx m C cs) (f : Enf.TF → Enf.TF)
    {Q : Draft.Str S.voc → (S.voc.𝕍 → S.voc.𝔻) → ℕ → Prop} {X : Set S.voc.𝕍}
    (hrel : RelQ P C' C Q X) (hf : FiltQ N f Q X) :
    Covers P N ctx m C' (Enf.filterCls f cs) := by
  intro c' hc'
  obtain ⟨c, hc, heff, hvars, htrig⟩ := hrel c' hc'
  obtain ⟨cl, hcl, e, he, hp, hec, hfix, τ, hτ, hτfv, hmon⟩ := hcov c hc
  obtain ⟨τ', hτ', hp', hfv', hs'⟩ := refilter hτ hp (F' := acSimplify (f cl.trigger.filter)) (Q := Q) (X := X)
    (fun φf h1 h2 => hf _ φf h1 h2)
  refine ⟨_, List.mem_map.2 ⟨cl, hcl, rfl⟩, e, he, hp', heff ▸ hec, hfix, τ', hτ', ?_, fun σ hP w i h => ?_⟩
  · exact hfv'.trans (fun y hy => hvars (hy.elim (fun hy => .inl (hτfv hy)) .inr))
  · obtain ⟨h1, h2⟩ := htrig σ hP w i h
    exact hs' σ w i (hmon σ hP w i h1) h2

/-- The filter `f flt = andN (flt :: extras)`, where `Q` implies every formula of `extras`. -/
theorem andN_filter (hN : DomOk N) (extras : List Enf.TF) (hx : ∀ e ∈ extras, e.plain = true ∧ Tr (S := S) N e)
    {Q : Draft.Str S.voc → (S.voc.𝕍 → S.voc.𝔻) → ℕ → Prop} {X : Set S.voc.𝕍}
    (hχ : ∀ σ w i, Q σ w i → ∀ e ∈ extras, T N e σ w i)
    (hχfv : ∀ e ∈ extras, TV (S := S) N e ⊆ X) :
    FiltQ N (fun flt => Enf.andN (flt :: extras)) Q X := by
  intro flt φf hφf hpf
  have htr : ∀ e ∈ flt :: extras, Tr (S := S) N e := by
    intro e he; rcases List.mem_cons.1 he with rfl | he
    · exact ⟨φf, hφf⟩
    · exact (hx e he).2
  obtain ⟨ψ, hψ⟩ := conj_some (flt :: extras) htr
  obtain ⟨-, hsat, hfv⟩ := conj_iff (flt :: extras) hψ
  have hpl : (Enf.andN (flt :: extras)).plain = true := by
    simp only [Enf.andN, Enf.mkF, Efc.F.plain, Efc.Form.plain]
    exact plainList_of fun e he => by
      rcases List.mem_cons.1 he with rfl | he
      · exact hpf
      · exact (hx e he).1
  have hform : formula N (Enf.andN (flt :: extras)) = some ψ := by simpa [Enf.andN, Enf.mkF, formula, form] using hψ
  obtain ⟨⟨⟨φ', h'⟩, hsem, hsub⟩, hp'⟩ := acSimplify_sound hN hpl ⟨ψ, hform⟩
  refine ⟨φ', h', hp', ?_, fun σ w i h1 h2 => ?_⟩
  · intro y hy
    have : y ∈ TV (S := S) N (Enf.andN (flt :: extras)) := hsub ⟨φ', h', hy⟩
    rw [TV_of hform, hfv] at this
    obtain ⟨e, he, hy⟩ := this
    rcases List.mem_cons.1 he with rfl | he
    · rw [TV_of hφf] at hy; exact .inl hy
    · exact .inr (hχfv e he hy)
  · have : T N (Enf.andN (flt :: extras)) σ w i := by
      rw [T_of hform, hsat]
      intro e he; rcases List.mem_cons.1 he with rfl | he
      · exact (T_of hφf).2 h1
      · exact hχ σ w i h2 e he
    exact (T_of h').1 ((hsem σ w i).2 this)

/-- `filt χ 𝒞`'s clauses imply those of `𝒞` with `χ`. -/
theorem filt_rel {χ : UFormula S.voc} {C : Set (LClause S.voc)} (P : Draft.Str S.voc → Prop) :
    RelQ P ((fun c => (⟨.and c.trig χ, c.eff⟩ : LClause S.voc)) '' C) C (fun σ w i => χ.sat σ w i) χ.fv := by
  rintro _ ⟨c, hc, rfl⟩
  refine ⟨c, hc, rfl, ?_, fun σ _ w i h => h⟩
  intro y hy
  simp only [LClause.vars, Draft.Formula.fv] at hy ⊢
  rcases hy with (hy | hy) | hy
  · exact .inl (.inl hy)
  · exact .inr hy
  · exact .inl (.inr hy)

/-! ## Renaming (`fixSols`) -/

theorem mapPredicateList_eq (rn : Bool → String → String) (pol : Bool) :
    ∀ l : List Enf.TF, Enf.mapPredicateList rn pol l = l.map (Enf.mapPredicate rn pol)
  | [] => by simp [Enf.mapPredicateList]
  | f :: l => by simp [Enf.mapPredicateList, mapPredicateList_eq rn pol l]

/-- The renamed clause of `fixSols`. -/
def renCl (m : Enf.LetMap) (cl : Enf.Clause) : Enf.Clause :=
  { trigger := { guards := cl.trigger.guards.map (·.map (Enf.mapPredicate (Enf.fixPredicateNames m) false)),
                 filter := Enf.mapPredicate (Enf.fixPredicateNames m) false cl.trigger.filter },
    effects := cl.effects.map (Enf.Effect.mapPredicate (Enf.fixPredicateNames m)), labels := cl.labels }

theorem fixSols_one (m : Enf.LetMap) (cs : List Enf.Clause) (c : Enf.Constr) (d : Enf.Deriv) :
    (Enf.fixSols m [(cs, c, d)]).head!.1 = cs.map (renCl m) := by
  simp [Enf.fixSols, renCl]

theorem triggerFormula_ren (rn : Bool → String → String) (t : Enf.Trigger) :
    EF.triggerFormula (Enf.Trigger.mk (t.guards.map (·.map (Enf.mapPredicate rn false)))
      (Enf.mapPredicate rn false t.filter)) = Enf.mapPredicate rn false (EF.triggerFormula t) := by
  by_cases hg : t.guards = []
  · rw [triggerFormula_nil hg, triggerFormula_nil (by simp [hg])]
  · rw [triggerFormula_cons hg, triggerFormula_cons (by simpa using hg)]
    simp only [guardF, Enf.mkF, Enf.mapPredicate, mapPredicateList_eq, List.map_map, List.map_cons,
      List.map_nil]
    congr 4
    congr 1
    apply List.map_congr_left
    intro fs _
    simp [Enf.mapPredicate, mapPredicateList_eq]

theorem RelQ.refl (P : Draft.Str S.voc → Prop) (C : Set (LClause S.voc)) :
    RelQ P C C (fun _ _ _ => True) ∅ :=
  fun c hc => ⟨c, hc, rfl, by simp, fun _ _ _ _ h => ⟨h, trivial⟩⟩

theorem RelQ.trans {P : Draft.Str S.voc → Prop} {C'' C' C : Set (LClause S.voc)}
    {Q Q' : Draft.Str S.voc → (S.voc.𝕍 → S.voc.𝔻) → ℕ → Prop} {X X' : Set S.voc.𝕍}
    (h2 : RelQ P C'' C' Q' X') (h1 : RelQ P C' C Q X) :
    RelQ P C'' C (fun σ w i => Q σ w i ∧ Q' σ w i) (X ∪ X') := by
  intro c'' hc''
  obtain ⟨c', hc', he', hv', ht'⟩ := h2 c'' hc''
  obtain ⟨c, hc, he, hv, ht⟩ := h1 c' hc'
  refine ⟨c, hc, he'.trans he, ?_, fun σ hP w i h => ?_⟩
  · intro y hy
    rcases hy with hy | hy | hy
    · exact hv' (.inl (hv (.inl hy)))
    · exact hv' (.inl (hv (.inr hy)))
    · exact hv' (.inr hy)
  · obtain ⟨a, b⟩ := ht' σ hP w i h
    obtain ⟨c1, d⟩ := ht σ hP w i a
    exact ⟨c1, d, b⟩

/-- Weakening the condition. -/
theorem RelQ.mono {P : Draft.Str S.voc → Prop} {C' C : Set (LClause S.voc)}
    {Q Q' : Draft.Str S.voc → (S.voc.𝕍 → S.voc.𝔻) → ℕ → Prop} {X X' : Set S.voc.𝕍}
    (h : RelQ P C' C Q X) (hQ : ∀ σ w i, Q σ w i → Q' σ w i) (hX : X' ⊆ X) : RelQ P C' C Q' X' := by
  intro c' hc'
  obtain ⟨c, hc, he, hv, ht⟩ := h c' hc'
  exact ⟨c, hc, he, (Set.union_subset_union_right _ hX).trans hv,
    fun σ hP w i h => ⟨(ht σ hP w i h).1, hQ σ w i (ht σ hP w i h).2⟩⟩

theorem covers_fix {P : Draft.Str S.voc → Prop} {m : Enf.LetMap} {C : Set (LClause S.voc)}
    {cs : List Enf.Clause} (hcov : Covers P N ctx m C cs)
    (hren : ∀ σ, P σ → RenOk (S := S) N (Enf.fixPredicateNames m) σ) :
    Covers P N ctx m C (cs.map (renCl m)) := by
  intro c hc
  obtain ⟨cl, hcl, e, he, hp, hec, hfix, τ, hτ, hτfv, hmon⟩ := hcov c hc
  have hrt := triggerFormula_ren (Enf.fixPredicateNames m) cl.trigger
  obtain ⟨τ', h', hfv', hp', hd⟩ := ren_sound (S := S) (N := N) (rn := Enf.fixPredicateNames m) _ false τ hp hτ
  refine ⟨renCl m cl, List.mem_map.2 ⟨cl, hcl, rfl⟩, e, ?_, ?_, hec, hfix, τ', ?_, hfv' ▸ hτfv,
    fun σ hP w i h => ?_⟩
  · simp only [renCl]; exact List.mem_map.2 ⟨e, he, hfix⟩
  · simp only [renCl]; rw [hrt]; exact hp'
  · simp only [renCl]; rw [hrt]; exact h'
  · have := hd σ (hren σ hP)
    simp only [Bool.false_eq_true, if_false] at this
    exact this w i (hmon σ hP w i h)

end EnfflashVerified
