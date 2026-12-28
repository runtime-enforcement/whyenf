/-
  Substituting a constant for a variable (`subst [(x, c)]`, which `replay` applies to the
  body of a caused `∃x` or a suppressed `∀x`): the result means the body at `x = c`
  (`subst_sound`), has the same binders, and no longer has `x` free. This needs that no
  other variable of the body has the number of `x` (`NC`).
-/
import Proof.Compiler.Replay1

namespace EnfflashVerified
open Draft (Vocabulary Program Item Clause Interpretation Tables REv Eval Interp rows window Col Sign SecKind DKind Term Atom Filter Val EGuard EGuards GArg Label Formula Str
  WorkingSet evalList? Enforcer DB DBOf InDB shown Event repeatUntilUnchanged)
open EnfflashVerified.EfNew (Trace Seq runA proLoop proRange iter)
open Efc

variable {V : Type} {S : EnfflashCore.Sem V} {N : Names Efc.TVar V}

theorem tvar_beq_iff (a b : Efc.TVar) : (a == b) = true ↔ a = b := by
  obtain ⟨a1, a2⟩ := a; obtain ⟨b1, b2⟩ := b
  show (a1 == b1 && a2 == b2) = true ↔ _
  simp [Prod.ext_iff]

/-- The substitution `[(x, c)]`, or none. -/
def mapOf (x : Efc.TVar) : Option Efc.Dom → VMap Efc.TVar (Efc.Term Efc.TVar)
  | none => []
  | some c => [(x, .const c)]

/-- The valuation it stands for. -/
def wo (N : Names Efc.TVar V) (x : Efc.TVar) : Option Efc.Dom → (S.voc.𝕍 → S.voc.𝔻) → (S.voc.𝕍 → S.voc.𝔻)
  | none, w => w
  | some c, w => Function.update w (N.var x) (N.dom c)

theorem find_mapOf (x z : Efc.TVar) (o : Option Efc.Dom) :
    (mapOf x o).find z = (match o with | some c => if z = x then some (.const c) else none | none => none) := by
  cases o with
  | none => rfl
  | some c =>
    simp only [mapOf, VMap.find, List.find?_cons, List.find?_nil]
    by_cases h : z = x
    · subst h; simp [(tvar_beq_iff z z).2 rfl]
    · have : (x == z) = false := by
        cases hb : (x == z)
        · rfl
        · exact absurd ((tvar_beq_iff x z).1 hb).symm h
      simp [this, h]

theorem remove_mapOf_self (x : Efc.TVar) (o : Option Efc.Dom) : (mapOf x o).remove x = mapOf x none := by
  cases o <;> simp [mapOf, VMap.remove, (tvar_beq_iff x x).2 rfl]

theorem remove_mapOf_ne {x y : Efc.TVar} (h : y ≠ x) (o : Option Efc.Dom) :
    (mapOf x o).remove y = mapOf x o := by
  cases o with
  | none => rfl
  | some c =>
    have : (x == y) = false := by
      cases hb : (x == y)
      · rfl
      · exact absurd ((tvar_beq_iff x y).1 hb).symm h
    simp only [mapOf, VMap.remove, List.filter_cons, List.filter_nil]
    have : (x != y) = true := by simp [bne, this]
    simp [this]

/-! ### No clashes -/

section nc
variable (N : Names Efc.TVar V) (x : Efc.TVar)

mutual
/-- No variable of the term other than `x` has the number of `x`. -/
def ncT : Efc.Term Efc.TVar → Prop
  | .var z => N.var z = N.var x → z = x
  | .const _ => True
  | .app _ ts => ncTs ts
def ncTs : List (Efc.Term Efc.TVar) → Prop
  | [] => True
  | t :: ts => ncT t ∧ ncTs ts
end

mutual
/-- No variable of the formula other than `x` has the number of `x`. -/
def NC : Enf.TF → Prop
  | .mk f _ => NCf f
def NCf : Efc.Form Efc.TVar Unit → Prop
  | .eqConst t _ => ncT N x t
  | .pred _ ts | .pred' _ ts _ => ncTs N x ts
  | .neg f | .prev _ f | .next _ f | .once _ f | .eventually _ f | .historically _ f | .always _ f
  | .type f _ | .label _ f => NC f
  | .exists y f | .forall y f => (N.var y = N.var x → y = x) ∧ NC f
  | .and _ fs | .or _ fs => NCl fs
  | .imp _ f g | .since _ _ f g | .until _ _ f g => NC f ∧ NC g
  | _ => True
def NCl : List Enf.TF → Prop
  | [] => True
  | f :: fs => NC f ∧ NCl fs
end
end nc

mutual
/-- The variables of a term. -/
def tVs : Efc.Term Efc.TVar → Set Efc.TVar
  | .var z => {z}
  | .const _ => ∅
  | .app _ ts => tsVs ts
def tsVs : List (Efc.Term Efc.TVar) → Set Efc.TVar
  | [] => ∅
  | t :: ts => tVs t ∪ tsVs ts
end

mutual
/-- The variables of a formula, free or bound, that its meaning depends on. -/
def Vs : Enf.TF → Set Efc.TVar
  | .mk f _ => VsF f
def VsF : Efc.Form Efc.TVar Unit → Set Efc.TVar
  | .eqConst t _ => tVs t
  | .pred _ ts | .pred' _ ts _ => tsVs ts
  | .neg f | .prev _ f | .next _ f | .once _ f | .eventually _ f | .historically _ f | .always _ f
  | .type f _ | .label _ f => Vs f
  | .exists y f | .forall y f => insert y (Vs f)
  | .and _ fs | .or _ fs => VsL fs
  | .imp _ f g | .since _ _ f g | .until _ _ f g => Vs f ∪ Vs g
  | _ => ∅
def VsL : List Enf.TF → Set Efc.TVar
  | [] => ∅
  | f :: fs => Vs f ∪ VsL fs
end

theorem VsL_mem : ∀ {fs : List Enf.TF} {f : Enf.TF}, f ∈ fs → Vs f ⊆ VsL fs
  | _ :: _, _, .head _ => Set.subset_union_left
  | _ :: _, _, .tail _ h => (VsL_mem h).trans Set.subset_union_right

section ncof
variable {N : Names Efc.TVar V} {x : Efc.TVar}

mutual
theorem ncT_of : ∀ t : Efc.Term Efc.TVar, (∀ z ∈ tVs t, N.var z = N.var x → z = x) → ncT N x t
  | .var z, h => h z rfl
  | .const _, _ => trivial
  | .app _ ts, h => ncTs_of ts h
theorem ncTs_of : ∀ ts : List (Efc.Term Efc.TVar), (∀ z ∈ tsVs ts, N.var z = N.var x → z = x) → ncTs N x ts
  | [], _ => trivial
  | t :: ts, h => ⟨ncT_of t fun z hz => h z (.inl hz), ncTs_of ts fun z hz => h z (.inr hz)⟩
end

mutual
theorem nc_of : ∀ f : Enf.TF, (∀ z ∈ Vs f, N.var z = N.var x → z = x) → NC N x f
  | .mk g _, h => ncF_of g h
theorem ncF_of : ∀ g : Efc.Form Efc.TVar Unit, (∀ z ∈ VsF g, N.var z = N.var x → z = x) → NCf N x g
  | .TT, _ | .FF, _ | .flet .., _ | .flet' .., _ | .agg .., _ | .top .., _ => trivial
  | .eqConst t _, h => ncT_of t h
  | .pred _ ts, h | .pred' _ ts _, h => ncTs_of ts h
  | .neg f, h | .prev _ f, h | .next _ f, h | .once _ f, h | .eventually _ f, h | .historically _ f, h
  | .always _ f, h | .type f _, h | .label _ f, h => nc_of f h
  | .exists y f, h | .forall y f, h => ⟨h y (Set.mem_insert _ _), nc_of f fun z hz => h z (Set.mem_insert_of_mem _ hz)⟩
  | .and _ fs, h | .or _ fs, h => ncL_of fs h
  | .imp _ f g, h | .since _ _ f g, h | .until _ _ f g, h =>
    ⟨nc_of f fun z hz => h z (.inl hz), nc_of g fun z hz => h z (.inr hz)⟩
theorem ncL_of : ∀ fs : List Enf.TF, (∀ z ∈ VsL fs, N.var z = N.var x → z = x) → NCl N x fs
  | [], _ => trivial
  | f :: fs, h => ⟨nc_of f fun z hz => h z (.inl hz), ncL_of fs fun z hz => h z (.inr hz)⟩
end

/-- No clash for a binder `x` of a formula on whose variables `N.var` is injective. -/
theorem nc_of_inj {f : Enf.TF} (h : Set.InjOn N.var (insert x (Vs f))) : NC N x f :=
  nc_of f fun z hz e => h (Set.mem_insert_of_mem _ hz) (Set.mem_insert _ _) e
end ncof

/-! ### Terms -/

theorem wo_var (x : Efc.TVar) (o : Option Efc.Dom) (w : (S.voc.𝕍 → S.voc.𝔻)) {z : Efc.TVar} (hz : N.var z ≠ N.var x) :
    wo N x o w (N.var z) = w (N.var z) := by
  cases o <;> simp [wo, Function.update, hz]

mutual
theorem term_subst (x : Efc.TVar) (o : Option Efc.Dom) (w : (S.voc.𝕍 → S.voc.𝔻)) : ∀ t : Efc.Term Efc.TVar, ncT N x t →
    Term.eval S.voc w (term N (t.subst (mapOf x o))) = Term.eval S.voc (wo N x o w) (term N t) ∧
    Term.vars S.voc (term N (t.subst (mapOf x o))) ⊆ Term.vars S.voc (term (S := S) N t) ∧
    (o.isSome → N.var x ∉ Term.vars S.voc (term (S := S) N (t.subst (mapOf x o))))
  | .var z, h => by
    by_cases hzx : z = x
    · subst hzx
      cases o with
      | none => simp [Efc.Term.subst, find_mapOf, wo]
      | some c => simp [Efc.Term.subst, find_mapOf, wo, term, Term.eval, Term.vars]
    · have hn : N.var z ≠ N.var x := fun e => hzx (h e)
      have hf : (mapOf x o).find z = none := by rw [find_mapOf]; cases o <;> simp [hzx]
      simp only [Efc.Term.subst, hf, Option.getD_none, term, Term.eval, wo_var x o w hn, Term.vars,
        subset_refl, true_and, Set.mem_singleton_iff]
      exact fun _ e => hn e.symm
  | .const d, _ => by simp [Efc.Term.subst, term, Term.eval, Term.vars]
  | .app f ts, h => by
    obtain ⟨h1, h2, h3⟩ := terms_subst x o w ts h
    simp only [Efc.Term.subst, term, Term.eval, Term.vars_app]
    exact ⟨by rw [h1], h2, h3⟩

theorem terms_subst (x : Efc.TVar) (o : Option Efc.Dom) (w : (S.voc.𝕍 → S.voc.𝔻)) : ∀ ts : List (Efc.Term Efc.TVar), ncTs N x ts →
    (terms N (ts.map (·.subst (mapOf x o)))).map (Term.eval S.voc w) = (terms N ts).map (Term.eval S.voc (wo N x o w)) ∧
    Term.varsList (terms N (ts.map (·.subst (mapOf x o)))) ⊆ Term.varsList (terms (S := S) N ts) ∧
    (o.isSome → N.var x ∉ Term.varsList (terms (S := S) N (ts.map (·.subst (mapOf x o)))))
  | [], _ => by simp [terms, Term.varsList]
  | t :: ts, h => by
    obtain ⟨a1, a2, a3⟩ := term_subst x o w t h.1
    obtain ⟨b1, b2, b3⟩ := terms_subst x o w ts h.2
    have vc : ∀ (u : Term S.voc.toNames) us, Term.varsList (u :: us) = Term.vars S.voc u ∪ Term.varsList us := by
      intro u us; ext y; simp [Term.varsList]
    simp only [List.map_cons, terms, vc, a1, b1]
    refine ⟨by simp, Set.union_subset_union a2 b2, fun ho hm => ?_⟩
    rcases hm with hm | hm
    · exact a3 ho hm
    · exact b3 ho hm
end

/-! ### Formulas -/

/-- `φ'` is `φ` with `x` set by `o`: it means `φ` at the updated valuation, has no more free
    variables (and not `x`, if `o` sets it), and the same binders. -/
def SR (N : Names Efc.TVar V) (x : Efc.TVar) (o : Option Efc.Dom) (φ φ' : UFormula S.voc) : Prop :=
  (∀ σ w i, φ'.sat σ w i ↔ φ.sat σ (wo N x o w) i) ∧ φ'.fv ⊆ φ.fv ∧ (o.isSome → N.var x ∉ φ'.fv) ∧
    ∀ G G', G' ⊆ G → Logic.Clean φ G → Logic.Clean φ' G'

namespace SR
variable {x : Efc.TVar} {o : Option Efc.Dom} {φ φ' ψ ψ' : UFormula S.voc}

theorem top : SR (S := S) N x o .top .top :=
  ⟨fun _ _ _ => Iff.rfl, subset_refl _, fun _ h => h, fun _ _ _ _ => trivial⟩

theorem neg (h : SR N x o φ φ') : SR N x o (.neg φ) (.neg φ') :=
  ⟨fun σ w i => not_congr (h.1 σ w i), h.2.1, h.2.2.1,
    fun G G' hG hc => h.2.2.2 _ _ (Set.union_subset_union hG h.2.1) hc⟩

theorem and (h : SR N x o φ φ') (h' : SR N x o ψ ψ') : SR N x o (.and φ ψ) (.and φ' ψ') :=
  ⟨fun σ w i => and_congr (h.1 σ w i) (h'.1 σ w i), Set.union_subset_union h.2.1 h'.2.1,
    fun ho hm => hm.elim (h.2.2.1 ho) (h'.2.2.1 ho),
    fun G G' hG hc => ⟨h.2.2.2 _ _ (Set.union_subset_union (Set.union_subset_union hG h.2.1) h'.2.1) hc.1,
      h'.2.2.2 _ _ (Set.union_subset_union (Set.union_subset_union hG h.2.1) h'.2.1) hc.2⟩⟩

theorem next (I) (h : SR N x o φ φ') : SR N x o (.next I φ) (.next I φ') :=
  ⟨fun σ w i => and_congr_left' (h.1 σ w _), h.2.1, h.2.2.1,
    fun G G' hG hc => h.2.2.2 _ _ (Set.union_subset_union hG h.2.1) hc⟩

theorem prev (I) (h : SR N x o φ φ') : SR N x o (.prev I φ) (.prev I φ') :=
  ⟨fun σ w i => and_congr_right' (and_congr_left' (h.1 σ w _)), h.2.1, h.2.2.1,
    fun G G' hG hc => h.2.2.2 _ _ (Set.union_subset_union hG h.2.1) hc⟩

theorem since (I) (h : SR N x o φ φ') (h' : SR N x o ψ ψ') : SR N x o (.since I φ ψ) (.since I φ' ψ') := by
  refine ⟨fun σ w i => ?_, Set.union_subset_union h.2.1 h'.2.1,
    fun ho hm => hm.elim (h.2.2.1 ho) (h'.2.2.1 ho),
    fun G G' hG hc => ⟨h.2.2.2 _ _ (Set.union_subset_union (Set.union_subset_union hG h.2.1) h'.2.1) hc.1,
      h'.2.2.2 _ _ (Set.union_subset_union (Set.union_subset_union hG h.2.1) h'.2.1) hc.2⟩⟩
  simp only [Draft.Formula.sat, h.1, h'.1]

theorem «until» (I) (h : SR N x o φ φ') (h' : SR N x o ψ ψ') :
    SR N x o (.«until» I φ ψ) (.«until» I φ' ψ') := by
  refine ⟨fun σ w i => ?_, Set.union_subset_union h.2.1 h'.2.1,
    fun ho hm => hm.elim (h.2.2.1 ho) (h'.2.2.1 ho),
    fun G G' hG hc => ⟨h.2.2.2 _ _ (Set.union_subset_union (Set.union_subset_union hG h.2.1) h'.2.1) hc.1,
      h'.2.2.2 _ _ (Set.union_subset_union (Set.union_subset_union hG h.2.1) h'.2.1) hc.2⟩⟩
  simp only [Draft.Formula.sat, h.1, h'.1]

/-- A binder of another number than `x`. -/
theorem exNe (y : Efc.TVar) (hy : N.var y ≠ N.var x) (h : SR N x o φ φ') :
    SR N x o (.ex (N.var y) φ) (.ex (N.var y) φ') := by
  refine ⟨fun σ w i => ?_, Set.diff_subset_diff_left h.2.1, fun ho hm => h.2.2.1 ho hm.1,
    fun G G' hG hc => ⟨fun hm => hc.1 (hG hm), h.2.2.2 _ _ ?_ hc.2⟩⟩
  · simp only [Draft.Formula.sat, h.1]
    have : ∀ d, wo N x o (Function.update w (N.var y) d) = Function.update (wo N x o w) (N.var y) d := by
      intro d; cases o <;> simp [wo, Function.update_comm hy]
    simp only [this]
  · exact Set.union_subset_union (Set.union_subset_union hG subset_rfl) h.2.1

/-- A binder of `x` itself: inside, nothing is set. -/
theorem exEq (h : SR N x none φ φ') : SR N x o (.ex (N.var x) φ) (.ex (N.var x) φ') := by
  refine ⟨fun σ w i => ?_, Set.diff_subset_diff_left h.2.1, fun _ hm => hm.2 rfl,
    fun G G' hG hc => ⟨fun hm => hc.1 (hG hm), h.2.2.2 _ _ ?_ hc.2⟩⟩
  · simp only [Draft.Formula.sat, h.1]
    have : ∀ d, wo N x none (Function.update w (N.var x) d) = Function.update (wo N x o w) (N.var x) d := by
      intro d; cases o <;> simp [wo]
    simp only [this]
  · exact Set.union_subset_union (Set.union_subset_union hG subset_rfl) h.2.1

theorem or (h : SR N x o φ φ') (h' : SR N x o ψ ψ') : SR N x o (UFormula.or φ ψ) (UFormula.or φ' ψ') :=
  (h.neg.and h'.neg).neg

theorem imp (h : SR N x o φ φ') (h' : SR N x o ψ ψ') : SR N x o (UFormula.imp φ ψ) (UFormula.imp φ' ψ') :=
  (h.and h'.neg).neg

theorem bot : SR (S := S) N x o UFormula.bot UFormula.bot := top.neg

theorem once (I) (h : SR N x o φ φ') : SR N x o (UFormula.once I φ) (UFormula.once I φ') := since I top h

theorem eventually (I) (h : SR N x o φ φ') : SR N x o (UFormula.eventually I φ) (UFormula.eventually I φ') :=
  «until» I top h

theorem historically (I) (h : SR N x o φ φ') :
    SR N x o (UFormula.historically I φ) (UFormula.historically I φ') := (once I h.neg).neg

theorem alwaysI (I) (h : SR N x o φ φ') : SR N x o (UFormula.alwaysI I φ) (UFormula.alwaysI I φ') :=
  (eventually I h.neg).neg

theorem allNe (y : Efc.TVar) (hy : N.var y ≠ N.var x) (h : SR N x o φ φ') :
    SR N x o (UFormula.all (N.var y) φ) (UFormula.all (N.var y) φ') := (exNe y hy h.neg).neg

theorem allEq (h : SR N x none φ φ') : SR N x o (UFormula.all (N.var x) φ) (UFormula.all (N.var x) φ') :=
  (exEq h.neg).neg

theorem pred (e : S.voc.ℰ) (ts : List (Efc.Term Efc.TVar)) (h : ncTs N x ts) :
    SR (S := S) N x o (.pred e (terms N ts)) (.pred e (terms N (ts.map (·.subst (mapOf x o))))) := by
  refine ⟨fun σ w i => ?_, (terms_subst x o (fun _ => Classical.choice S.voc.ne𝔻) ts h).2.1, (terms_subst x o (fun _ => Classical.choice S.voc.ne𝔻) ts h).2.2,
    fun _ _ _ _ => trivial⟩
  simp only [Draft.Formula.sat, (terms_subst x o w ts h).1]

theorem eq (t : Efc.Term Efc.TVar) (d) (h : ncT N x t) :
    SR (S := S) N x o (.eq (term N t) d) (.eq (term N (t.subst (mapOf x o))) d) := by
  refine ⟨fun σ w i => ?_, (term_subst x o (fun _ => Classical.choice S.voc.ne𝔻) t h).2.1, (term_subst x o (fun _ => Classical.choice S.voc.ne𝔻) t h).2.2,
    fun _ _ _ _ => trivial⟩
  simp only [Draft.Formula.sat, (term_subst x o w t h).1]
end SR

theorem ebind_ok {ε α β : Type} {e : Except ε α} {k : α → Except ε β} {b : β} :
    (e >>= k) = .ok b ↔ ∃ a, e = .ok a ∧ k a = .ok b := by
  cases e <;> simp [bind, Except.bind]

theorem emap_ok {ε α β : Type} {e : Except ε α} {f : α → β} {b : β} :
    (f <$> e) = .ok b ↔ ∃ a, e = .ok a ∧ f a = b := by
  cases e <;> simp [Functor.map, Except.map]

theorem epure_ok {ε α : Type} {a b : α} : (pure a : Except ε α) = .ok b ↔ a = b := by
  simp [pure, Except.pure]

/-- What the substitution gives for one formula. -/
def SubR (N : Names Efc.TVar V) (x : Efc.TVar) (o : Option Efc.Dom) (f f' : Enf.TF) : Prop :=
  ∀ φ : UFormula S.voc, formula N f = some φ → f'.plain = true ∧ ∃ φ', formula N f' = some φ' ∧ SR N x o φ φ'

theorem conj_sr {x : Efc.TVar} {o : Option Efc.Dom} : ∀ {fs gs : List Enf.TF},
    List.Forall₂ (SubR (S := S) N x o) fs gs →
    ∀ {φ : UFormula S.voc}, conj N fs = some φ → ∃ φ', conj N gs = some φ' ∧ SR N x o φ φ'
  | [], [], .nil, φ, h => by cases h; exact ⟨_, rfl, SR.top⟩
  | [f], [g], .cons hfg .nil, φ, h => by
    obtain ⟨-, φ', h', hs⟩ := hfg φ h
    exact ⟨φ', h', hs⟩
  | f :: f2 :: fs, g :: g2 :: gs, .cons hfg hrest, φ, h => by
    simp only [conj, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨φ1, h1, φ2, h2, rfl⟩ := h
    obtain ⟨-, ψ1, k1, hs1⟩ := hfg φ1 h1
    obtain ⟨ψ2, k2, hs2⟩ := conj_sr hrest h2
    refine ⟨.and ψ1 ψ2, ?_, hs1.and hs2⟩
    simp only [conj] at k2 ⊢; simp [k1, k2]
  | [_], _ :: _ :: _, .cons _ h, _, _ => by cases h
  | _ :: _ :: _, [_], .cons _ h, _, _ => by cases h

theorem disj_sr {x : Efc.TVar} {o : Option Efc.Dom} : ∀ {fs gs : List Enf.TF},
    List.Forall₂ (SubR (S := S) N x o) fs gs →
    ∀ {φ : UFormula S.voc}, disj N fs = some φ → ∃ φ', disj N gs = some φ' ∧ SR N x o φ φ'
  | [], [], .nil, φ, h => by cases h; exact ⟨_, rfl, SR.bot⟩
  | [f], [g], .cons hfg .nil, φ, h => by
    obtain ⟨-, φ', h', hs⟩ := hfg φ h
    exact ⟨φ', h', hs⟩
  | f :: f2 :: fs, g :: g2 :: gs, .cons hfg hrest, φ, h => by
    simp only [disj, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨φ1, h1, φ2, h2, rfl⟩ := h
    obtain ⟨-, ψ1, k1, hs1⟩ := hfg φ1 h1
    obtain ⟨ψ2, k2, hs2⟩ := disj_sr hrest h2
    refine ⟨UFormula.or ψ1 ψ2, ?_, hs1.or hs2⟩
    simp only [disj] at k2 ⊢; simp [k1, k2]
  | [_], _ :: _ :: _, .cons _ h, _, _ => by cases h
  | _ :: _ :: _, [_], .cons _ h, _, _ => by cases h

theorem plainList_sr {x : Efc.TVar} {o : Option Efc.Dom} : ∀ {fs gs : List Enf.TF},
    List.Forall₂ (SubR (S := S) N x o) fs gs → (∀ f ∈ fs, Tr (S := S) N f) → Efc.F.plainList gs = true
  | [], [], .nil, _ => rfl
  | f :: fs, g :: gs, .cons hfg hrest, htr => by
    obtain ⟨φ, hφ⟩ := htr f (.head _)
    obtain ⟨hp, _⟩ := hfg φ hφ
    simp only [Efc.F.plainList, Bool.and_eq_true]
    exact ⟨hp, plainList_sr hrest fun k hk => htr k (.tail _ hk)⟩

/-- One argument under a unary connective. -/
theorem sub_un {x : Efc.TVar} {o : Option Efc.Dom} {g g' : Enf.TF} {u : Unit}
    {k : Enf.TF → Efc.Form Efc.TVar Unit} {K : UFormula S.voc → UFormula S.voc}
    (hk : ∀ a, (k a).plain = a.plain) (hK : ∀ a, form N (k a) = (formula N a).bind fun φ => some (K φ))
    (hc : ∀ {φ φ'}, SR N x o φ φ' → SR N x o (K φ) (K φ'))
    (ih : SubR (S := S) N x o g g') : SubR (S := S) N x o (.mk (k g) u) (.mk (k g') u) := by
  intro φ hφ
  simp only [formula, hK, Option.bind_eq_some_iff, Option.some.injEq] at hφ
  obtain ⟨φg, hφg, rfl⟩ := hφ
  obtain ⟨hp, φ', h', hs⟩ := ih φg hφg
  exact ⟨by simpa [Efc.F.plain, hk] using hp, _, by simp [formula, hK, h'], hc hs⟩

variable (x : Efc.TVar)

mutual
theorem subst_sound : ∀ (f : Enf.TF) (o : Option Efc.Dom) (f' : Enf.TF), f.plain = true → NC N x f →
    Efc.subst (mapOf x o) f = .ok f' → SubR (S := S) N x o f f'
  | .mk g u, o, f', hp, hn, h => substCore_sound g u o f' hp hn h

theorem substCore_sound : ∀ (g : Efc.Form Efc.TVar Unit) (u : Unit) (o : Option Efc.Dom) (f' : Enf.TF),
    g.plain = true → NCf N x g → Efc.subst (mapOf x o) (.mk g u) = .ok f' → SubR (S := S) N x o (.mk g u) f'
  | .TT, u, o, f', _, _, h => by
    simp only [Efc.subst, pure_bind, epure_ok] at h; subst h
    intro φ hφ; cases hφ; exact ⟨rfl, _, rfl, SR.top⟩
  | .FF, u, o, f', _, _, h => by
    simp only [Efc.subst, pure_bind, epure_ok] at h; subst h
    intro φ hφ; cases hφ; exact ⟨rfl, _, rfl, SR.bot⟩
  | .eqConst t d, u, o, f', _, hn, h => by
    simp only [Efc.subst, pure_bind, epure_ok] at h; subst h
    intro φ hφ; cases hφ; exact ⟨rfl, _, rfl, SR.eq t _ hn⟩
  | .pred r ts, u, o, f', _, hn, h => by
    simp only [Efc.subst, pure_bind, epure_ok] at h; subst h
    intro φ hφ; cases hφ; exact ⟨rfl, _, rfl, SR.pred _ ts hn⟩
  | .pred' .., _, _, _, hp, _, _ | .flet .., _, _, _, hp, _, _ | .flet' .., _, _, _, hp, _, _ | .agg .., _, _, _, hp, _, _
  | .top .., _, _, _, hp, _, _ => by simp [Efc.Form.plain] at hp
  | .neg g, u, o, f', hp, hn, h => by
    simp only [Efc.subst, ebind_ok, emap_ok, epure_ok] at h
    obtain ⟨_, ⟨g', hg', rfl⟩, rfl⟩ := h
    exact sub_un (k := .neg) (K := .neg) (fun _ => rfl) (fun _ => rfl) SR.neg
      (subst_sound g o g' hp hn hg')
  | .prev i g, u, o, f', hp, hn, h => by
    simp only [Efc.subst, ebind_ok, emap_ok, epure_ok] at h
    obtain ⟨_, ⟨g', hg', rfl⟩, rfl⟩ := h
    intro φ hφ
    simp only [formula, form, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hφ
    obtain ⟨I, hI, φg, hφg, rfl⟩ := hφ
    obtain ⟨hp', φ', h', hs⟩ := subst_sound g o g' hp hn hg' φg hφg
    exact ⟨by simpa [Efc.F.plain, Efc.Form.plain] using hp', _, by simp [formula, form, hI, h'], hs.prev I⟩
  | .next i g, u, o, f', hp, hn, h => by
    simp only [Efc.subst, ebind_ok, emap_ok, epure_ok] at h
    obtain ⟨_, ⟨g', hg', rfl⟩, rfl⟩ := h
    intro φ hφ
    simp only [formula, form, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hφ
    obtain ⟨I, hI, φg, hφg, rfl⟩ := hφ
    obtain ⟨hp', φ', h', hs⟩ := subst_sound g o g' hp hn hg' φg hφg
    exact ⟨by simpa [Efc.F.plain, Efc.Form.plain] using hp', _, by simp [formula, form, hI, h'], hs.next I⟩
  | .once i g, u, o, f', hp, hn, h => by
    simp only [Efc.subst, ebind_ok, emap_ok, epure_ok] at h
    obtain ⟨_, ⟨g', hg', rfl⟩, rfl⟩ := h
    intro φ hφ
    simp only [formula, form, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hφ
    obtain ⟨I, hI, φg, hφg, rfl⟩ := hφ
    obtain ⟨hp', φ', h', hs⟩ := subst_sound g o g' hp hn hg' φg hφg
    exact ⟨by simpa [Efc.F.plain, Efc.Form.plain] using hp', _, by simp [formula, form, hI, h'], hs.once I⟩
  | .eventually i g, u, o, f', hp, hn, h => by
    simp only [Efc.subst, ebind_ok, emap_ok, epure_ok] at h
    obtain ⟨_, ⟨g', hg', rfl⟩, rfl⟩ := h
    intro φ hφ
    simp only [formula, form, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hφ
    obtain ⟨I, hI, φg, hφg, rfl⟩ := hφ
    obtain ⟨hp', φ', h', hs⟩ := subst_sound g o g' hp hn hg' φg hφg
    exact ⟨by simpa [Efc.F.plain, Efc.Form.plain] using hp', _, by simp [formula, form, hI, h'], hs.eventually I⟩
  | .historically i g, u, o, f', hp, hn, h => by
    simp only [Efc.subst, ebind_ok, emap_ok, epure_ok] at h
    obtain ⟨_, ⟨g', hg', rfl⟩, rfl⟩ := h
    intro φ hφ
    simp only [formula, form, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hφ
    obtain ⟨I, hI, φg, hφg, rfl⟩ := hφ
    obtain ⟨hp', φ', h', hs⟩ := subst_sound g o g' hp hn hg' φg hφg
    exact ⟨by simpa [Efc.F.plain, Efc.Form.plain] using hp', _, by simp [formula, form, hI, h'], hs.historically I⟩
  | .always i g, u, o, f', hp, hn, h => by
    simp only [Efc.subst, ebind_ok, emap_ok, epure_ok] at h
    obtain ⟨_, ⟨g', hg', rfl⟩, rfl⟩ := h
    intro φ hφ
    simp only [formula, form, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hφ
    obtain ⟨I, hI, φg, hφg, rfl⟩ := hφ
    obtain ⟨hp', φ', h', hs⟩ := subst_sound g o g' hp hn hg' φg hφg
    exact ⟨by simpa [Efc.F.plain, Efc.Form.plain] using hp', _, by simp [formula, form, hI, h'], hs.alwaysI I⟩
  | .type g ty, u, o, f', hp, hn, h => by
    simp only [Efc.subst, ebind_ok, emap_ok, epure_ok] at h
    obtain ⟨_, ⟨g', hg', rfl⟩, rfl⟩ := h
    intro φ hφ
    simp only [formula, form] at hφ
    obtain ⟨hp', φ', h', hs⟩ := subst_sound g o g' hp hn hg' φ hφ
    exact ⟨by simpa [Efc.F.plain, Efc.Form.plain] using hp', _, by simpa [formula, form] using h', hs⟩
  | .label l g, u, o, f', hp, hn, h => by
    simp only [Efc.subst, ebind_ok, emap_ok, epure_ok] at h
    obtain ⟨_, ⟨g', hg', rfl⟩, rfl⟩ := h
    intro φ hφ
    simp only [formula, form] at hφ
    obtain ⟨hp', φ', h', hs⟩ := subst_sound g o g' hp hn hg' φ hφ
    exact ⟨by simpa [Efc.F.plain, Efc.Form.plain] using hp', _, by simpa [formula, form] using h', hs⟩
  | .imp sd g k, u, o, f', hp, hn, h => by
    simp only [Efc.Form.plain, Bool.and_eq_true] at hp
    simp only [Efc.subst, ebind_ok, pure_bind, epure_ok] at h
    obtain ⟨g', hg', k', hk', rfl⟩ := h
    intro φ hφ
    simp only [formula, form, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hφ
    obtain ⟨φg, hφg, φk, hφk, rfl⟩ := hφ
    obtain ⟨hp1, ψ1, k1, hs1⟩ := subst_sound g o g' hp.1 hn.1 hg' φg hφg
    obtain ⟨hp2, ψ2, k2, hs2⟩ := subst_sound k o k' hp.2 hn.2 hk' φk hφk
    exact ⟨by simp [Efc.F.plain, Efc.Form.plain] at hp1 hp2 ⊢; exact ⟨hp1, hp2⟩, _,
      by simp [formula, form, k1, k2], hs1.imp hs2⟩
  | .since sd i g k, u, o, f', hp, hn, h => by
    simp only [Efc.Form.plain, Bool.and_eq_true] at hp
    simp only [Efc.subst, ebind_ok, pure_bind, epure_ok] at h
    obtain ⟨g', hg', k', hk', rfl⟩ := h
    intro φ hφ
    simp only [formula, form, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hφ
    obtain ⟨I, hI, φg, hφg, φk, hφk, rfl⟩ := hφ
    obtain ⟨hp1, ψ1, k1, hs1⟩ := subst_sound g o g' hp.1 hn.1 hg' φg hφg
    obtain ⟨hp2, ψ2, k2, hs2⟩ := subst_sound k o k' hp.2 hn.2 hk' φk hφk
    exact ⟨by simp [Efc.F.plain, Efc.Form.plain] at hp1 hp2 ⊢; exact ⟨hp1, hp2⟩, _,
      by simp [formula, form, hI, k1, k2], hs1.since I hs2⟩
  | .until sd i g k, u, o, f', hp, hn, h => by
    simp only [Efc.Form.plain, Bool.and_eq_true] at hp
    simp only [Efc.subst, ebind_ok, pure_bind, epure_ok] at h
    obtain ⟨g', hg', k', hk', rfl⟩ := h
    intro φ hφ
    simp only [formula, form, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hφ
    obtain ⟨I, hI, φg, hφg, φk, hφk, rfl⟩ := hφ
    obtain ⟨hp1, ψ1, k1, hs1⟩ := subst_sound g o g' hp.1 hn.1 hg' φg hφg
    obtain ⟨hp2, ψ2, k2, hs2⟩ := subst_sound k o k' hp.2 hn.2 hk' φk hφk
    exact ⟨by simp [Efc.F.plain, Efc.Form.plain] at hp1 hp2 ⊢; exact ⟨hp1, hp2⟩, _,
      by simp [formula, form, hI, k1, k2], hs1.«until» I hs2⟩
  | .exists y g, u, o, f', hp, hn, h => by
    simp only [Efc.subst, ebind_ok, pure_bind, epure_ok] at h
    obtain ⟨g', hg', rfl⟩ := h
    intro φ hφ
    simp only [formula, form, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hφ
    obtain ⟨φg, hφg, rfl⟩ := hφ
    by_cases hyx : y = x
    · subst y
      rw [remove_mapOf_self] at hg'
      obtain ⟨hp', ψ, h', hs⟩ := subst_sound g none g' hp hn.2 hg' φg hφg
      exact ⟨by simpa [Efc.F.plain, Efc.Form.plain] using hp', _, by simp [formula, form, h'], SR.exEq hs⟩
    · rw [remove_mapOf_ne hyx] at hg'
      obtain ⟨hp', ψ, h', hs⟩ := subst_sound g o g' hp hn.2 hg' φg hφg
      exact ⟨by simpa [Efc.F.plain, Efc.Form.plain] using hp', _, by simp [formula, form, h'],
        SR.exNe y (fun e => hyx (hn.1 e)) hs⟩
  | .forall y g, u, o, f', hp, hn, h => by
    simp only [Efc.subst, ebind_ok, pure_bind, epure_ok] at h
    obtain ⟨g', hg', rfl⟩ := h
    intro φ hφ
    simp only [formula, form, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hφ
    obtain ⟨φg, hφg, rfl⟩ := hφ
    by_cases hyx : y = x
    · subst y
      rw [remove_mapOf_self] at hg'
      obtain ⟨hp', ψ, h', hs⟩ := subst_sound g none g' hp hn.2 hg' φg hφg
      exact ⟨by simpa [Efc.F.plain, Efc.Form.plain] using hp', _, by simp [formula, form, h'], SR.allEq hs⟩
    · rw [remove_mapOf_ne hyx] at hg'
      obtain ⟨hp', ψ, h', hs⟩ := subst_sound g o g' hp hn.2 hg' φg hφg
      exact ⟨by simpa [Efc.F.plain, Efc.Form.plain] using hp', _, by simp [formula, form, h'],
        SR.allNe y (fun e => hyx (hn.1 e)) hs⟩
  | .and sd gs, u, o, f', hp, hn, h => by
    simp only [Efc.subst, ebind_ok, emap_ok, epure_ok] at h
    obtain ⟨_, ⟨gs', hgs', rfl⟩, rfl⟩ := h
    have hall := substList_sound gs o gs' hp hn hgs'
    intro φ hφ
    simp only [formula, form] at hφ
    obtain ⟨ψ, h', hs⟩ := conj_sr hall hφ
    exact ⟨by simpa [Efc.F.plain, Efc.Form.plain] using plainList_sr hall (conj_iff gs hφ).1, ψ,
      by simpa [formula, form] using h', hs⟩
  | .or sd gs, u, o, f', hp, hn, h => by
    simp only [Efc.subst, ebind_ok, emap_ok, epure_ok] at h
    obtain ⟨_, ⟨gs', hgs', rfl⟩, rfl⟩ := h
    have hall := substList_sound gs o gs' hp hn hgs'
    intro φ hφ
    simp only [formula, form] at hφ
    obtain ⟨ψ, h', hs⟩ := disj_sr hall hφ
    exact ⟨by simpa [Efc.F.plain, Efc.Form.plain] using plainList_sr hall (disj_iff gs hφ).1, ψ,
      by simpa [formula, form] using h', hs⟩

theorem substList_sound : ∀ (gs : List Enf.TF) (o : Option Efc.Dom) (gs' : List Enf.TF),
    Efc.F.plainList gs = true → NCl N x gs → Efc.substList (mapOf x o) gs = .ok gs' →
    List.Forall₂ (SubR (S := S) N x o) gs gs'
  | [], o, gs', _, _, h => by
    simp only [Efc.substList, epure_ok] at h; subst h; exact .nil
  | g :: gs, o, gs', hp, hn, h => by
    simp only [Efc.F.plainList, Bool.and_eq_true] at hp
    simp only [Efc.substList, ebind_ok, epure_ok] at h
    obtain ⟨g', hg', gs'', hgs'', rfl⟩ := h
    exact .cons (subst_sound g o g' hp.1 hn.1 hg') (substList_sound gs o gs'' hp.2 hn.2 hgs'')
end


section vs
variable {m : VMap Efc.TVar (Efc.Term Efc.TVar)} (hm : ∀ z t, m.find z = some t → tVs t = ∅)
include hm

mutual
theorem tVs_subst : ∀ t : Efc.Term Efc.TVar, tVs (t.subst m) ⊆ tVs t
  | .var z => by
    simp only [Efc.Term.subst]
    cases hf : m.find z with
    | none => exact subset_rfl
    | some t => simp [hm z t hf]
  | .const _ => by simp [Efc.Term.subst]
  | .app _ ts => by simpa [Efc.Term.subst, tVs] using tsVs_subst ts
theorem tsVs_subst : ∀ ts : List (Efc.Term Efc.TVar), tsVs (ts.map (·.subst m)) ⊆ tsVs ts
  | [] => subset_rfl
  | t :: ts => Set.union_subset_union (tVs_subst t) (tsVs_subst ts)
end
end vs

theorem find_const {m : VMap Efc.TVar (Efc.Term Efc.TVar)} (hm : ∀ p ∈ m, ∃ c, p.2 = .const c) :
    ∀ z t, m.find z = some t → tVs t = ∅ := by
  intro z t h
  simp only [VMap.find, Option.map_eq_some_iff] at h
  obtain ⟨p, hp, rfl⟩ := h
  obtain ⟨c, hc⟩ := hm p (List.mem_of_find?_eq_some hp)
  simp [hc, tVs]

theorem const_remove {m : VMap Efc.TVar (Efc.Term Efc.TVar)} (hm : ∀ p ∈ m, ∃ c, p.2 = .const c) (y) :
    ∀ p ∈ m.remove y, ∃ c, p.2 = .const c := fun p hp => hm p (List.mem_filter.1 hp).1

mutual
theorem vs_subst : ∀ (f : Enf.TF) (m : VMap Efc.TVar (Efc.Term Efc.TVar)) (f' : Enf.TF),
    (∀ p ∈ m, ∃ c, p.2 = .const c) → f.plain = true → Efc.subst m f = .ok f' → Vs f' ⊆ Vs f
  | .mk g u, m, f', hm, hp, h => vsF_subst g u m f' hm hp h
theorem vsF_subst : ∀ (g : Efc.Form Efc.TVar Unit) (u : Unit) (m : VMap Efc.TVar (Efc.Term Efc.TVar)) (f' : Enf.TF),
    (∀ p ∈ m, ∃ c, p.2 = .const c) → g.plain = true → Efc.subst m (.mk g u) = .ok f' → Vs f' ⊆ VsF g
  | .TT, u, m, f', _, _, h | .FF, u, m, f', _, _, h => by
    simp only [Efc.subst, pure_bind, epure_ok] at h; subst h; exact subset_rfl
  | .eqConst t d, u, m, f', hm, _, h => by
    simp only [Efc.subst, pure_bind, epure_ok] at h; subst h
    exact tVs_subst (find_const hm) t
  | .pred r ts, u, m, f', hm, _, h => by
    simp only [Efc.subst, pure_bind, epure_ok] at h; subst h
    exact tsVs_subst (find_const hm) ts
  | .pred' r ts g, u, m, f', hm, _, h => by
    simp only [Efc.subst, ebind_ok, pure_bind, epure_ok] at h
    obtain ⟨g', -, rfl⟩ := h
    exact tsVs_subst (find_const hm) ts
  | .flet .., _, _, _, _, hp, _ | .flet' .., _, _, _, _, hp, _ | .agg .., _, _, _, _, hp, _
  | .top .., _, _, _, _, hp, _ => by simp [Efc.Form.plain] at hp
  | .neg g, u, m, f', hm, hp, h | .prev _ g, u, m, f', hm, hp, h | .next _ g, u, m, f', hm, hp, h
  | .once _ g, u, m, f', hm, hp, h | .eventually _ g, u, m, f', hm, hp, h
  | .historically _ g, u, m, f', hm, hp, h | .always _ g, u, m, f', hm, hp, h
  | .type g _, u, m, f', hm, hp, h | .label _ g, u, m, f', hm, hp, h => by
    simp only [Efc.subst, ebind_ok, emap_ok, epure_ok] at h
    obtain ⟨_, ⟨g', hg', rfl⟩, rfl⟩ := h
    exact vs_subst g m g' hm hp hg'
  | .imp _ g k, u, m, f', hm, hp, h | .since _ _ g k, u, m, f', hm, hp, h
  | .until _ _ g k, u, m, f', hm, hp, h => by
    simp only [Efc.Form.plain, Bool.and_eq_true] at hp
    simp only [Efc.subst, ebind_ok, pure_bind, epure_ok] at h
    obtain ⟨g', hg', k', hk', rfl⟩ := h
    exact Set.union_subset_union (vs_subst g m g' hm hp.1 hg') (vs_subst k m k' hm hp.2 hk')
  | .exists y g, u, m, f', hm, hp, h | .forall y g, u, m, f', hm, hp, h => by
    simp only [Efc.subst, ebind_ok, pure_bind, epure_ok] at h
    obtain ⟨g', hg', rfl⟩ := h
    exact Set.insert_subset_insert (vs_subst g _ g' (const_remove hm y) hp hg')
  | .and _ gs, u, m, f', hm, hp, h | .or _ gs, u, m, f', hm, hp, h => by
    simp only [Efc.subst, ebind_ok, emap_ok, epure_ok] at h
    obtain ⟨_, ⟨gs', hgs', rfl⟩, rfl⟩ := h
    exact vsL_subst gs m gs' hm hp hgs'
theorem vsL_subst : ∀ (gs : List Enf.TF) (m : VMap Efc.TVar (Efc.Term Efc.TVar)) (gs' : List Enf.TF),
    (∀ p ∈ m, ∃ c, p.2 = .const c) → Efc.F.plainList gs = true → Efc.substList m gs = .ok gs' → VsL gs' ⊆ VsL gs
  | [], m, gs', _, _, h => by
    simp only [Efc.substList, epure_ok] at h; subst h; exact subset_rfl
  | g :: gs, m, gs', hm, hp, h => by
    simp only [Efc.F.plainList, Bool.and_eq_true] at hp
    simp only [Efc.substList, ebind_ok, epure_ok] at h
    obtain ⟨g', hg', gs'', hgs'', rfl⟩ := h
    exact Set.union_subset_union (vs_subst g m g' hm hp.1 hg') (vsL_subst gs m gs'' hm hp.2 hgs'')
end

end EnfflashVerified
