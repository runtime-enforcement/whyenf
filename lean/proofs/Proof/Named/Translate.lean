/-
  **The two translations of a formula are related** (`formula_rf`): by names (`Gen.formula`,
  `Spec/Tool.lean`) and by numbers (`formula`, `Spec/Formula.lean`), for a numbering that gives
  the names in the formula their meaning (`NumOk`).
-/
import Proof.Named.Rename
import Proof.Named.Items
import Spec.Formula

namespace EnfflashVerified.Gen
open Named hiding Item
open Efc (items itemsF itemsL)
open Draft (Vocabulary Program Item Clause Interpretation Tables REv Eval Interp rows window Col Sign SecKind DKind Term Atom Filter Val EGuard EGuards GArg Label Formula Str
  WorkingSet evalList? Enforcer DB DBOf InDB shown Event repeatUntilUnchanged)
open EnfflashVerified.EfNew (Trace Seq runA proLoop proRange iter)
open Aeneas Aeneas.Std EnfflashCore
open Classical

variable {V : Type} [Vals V]

variable {M : Meaning V} {E : Finset (String × ℕ)} {S : Sem V}

/-- The numbering `N` gives what `L` has the meaning it has in `voc M E`. -/
structure NumOk (M : Meaning V) (E : Finset (String × ℕ)) (S : Sem V) (N : Names String V) (L : List Efc.Item) : Prop where
  dom : ∀ d, N.dom d = Vals.of (Efc.EF.domToEf d)
  ev : ∀ e n, .ev e n ∈ L → (e, n) ∈ E
  letd : ∀ e n, .letd e n ∈ L → (e, n) ∈ E ∧ S.ι (N.ev e) = n
  fn : ∀ g, .use (.fn g) ∈ L → S.ιF (N.fn g) = M.arity g ∧ ∀ a, S.fhat (N.fn g) a = M.fn g a
  agg : ∀ op, .use (.agg op) ∈ L → ∀ X : Multiset (List V), (∀ r ∈ X, r.length = 1) → ∀ y,
    y ∈ (voc M E).ωhat (.builtin (Efc.EF.aggOpOf op), 1, 1) 1 X ↔ y ∈ S.ωhat (N.agg op) 1 X
  top : ∀ op n m, .use (.top op n m) ∈ L → ∀ X : Multiset (List V), (∀ r ∈ X, r.length = n) → ∀ y,
    y ∈ (voc M E).ωhat (.python op, n, m) m X ↔ y ∈ S.ωhat (N.op op) m X

theorem NumOk.sub {N : Names String V} {L L' : List Efc.Item} (h : NumOk M E S N L) (hs : L' ⊆ L) : NumOk M E S N L' :=
  ⟨h.dom, fun e n hm => h.ev e n (hs hm), fun e n hm => h.letd e n (hs hm), fun g hm => h.fn g (hs hm),
    fun op hm => h.agg op (hs hm), fun op n m hm => h.top op n m (hs hm)⟩

/-- The events of `L`. -/
def evsOfItems (L : List Efc.Item) : Set String := {e | ∃ n, .ev e n ∈ L ∨ .letd e n ∈ L}

theorem varsList_nil {Voc : Vocabulary} : Term.varsList (Voc := Voc) [] = ∅ := by
  ext x; simp [Term.varsList]

theorem varsList_cons {Voc : Vocabulary} (t : Term Voc.toNames) (ts : List (Term Voc.toNames)) :
    Term.varsList (Voc := Voc) (t :: ts) = Term.vars Voc t ∪ Term.varsList (Voc := Voc) ts := by
  ext x; simp [Term.varsList]

theorem vars_app {Voc : Vocabulary} (f : Voc.𝔽) (ts : List (Term Voc.toNames)) :
    Term.vars Voc (.app f ts) = Term.varsList (Voc := Voc) ts := by
  ext x; simp [Term.varsList, Term.vars]

variable {Q : Num} {N : Names String V}

mutual
theorem term_rel (hv : Q.var = N.var) : ∀ (t : Efc.Term String) {L}, NumOk M E S N L →
    (∀ u ∈ Efc.Term.uses t, .use u ∈ L) → (∀ x ∈ Efc.Term.allVars t, x ∈ Q.X) →
    (∀ v w, VR Q v w → Term.eval S.voc w (EnfflashVerified.term (S := S) N t) = Term.eval (voc M E) v (term M E t)) ∧
    Term.vars S.voc (EnfflashVerified.term (S := S) N t) = Q.var '' Term.vars (voc M E) (term M E t) ∧ Term.vars (voc M E) (term M E t) ⊆ Q.X
  | .var x, L, _, _, hX => by
    have hx := hX x (by simp [Efc.Term.allVars])
    refine ⟨fun v w h => ?_, ?_, ?_⟩
    · simp only [EnfflashVerified.term, term, Term.eval, ← hv]; exact h x hx
    · simp only [EnfflashVerified.term, term, Term.vars, ← hv]; exact (Set.image_singleton).symm
    · simp only [term, Term.vars]; exact Set.singleton_subset_iff.2 hx
  | .const d, L, h, _, _ => by
    refine ⟨fun v w _ => ?_, ?_, ?_⟩
    · simp only [EnfflashVerified.term, term, Term.eval, h.dom]; rfl
    · simp only [EnfflashVerified.term, term, Term.vars]; exact (Set.image_empty _).symm
    · simp only [term, Term.vars]; exact Set.empty_subset _
  | .app g ts, L, h, hu, hX => by
    obtain ⟨h1, h2, h3⟩ := terms_rel hv ts h (fun u hm => hu u (by simp [Efc.Term.uses, hm]))
      (fun x hx => hX x (by simpa [Efc.Term.allVars] using hx))
    obtain ⟨ha, hf⟩ := h.fn g (hu _ (by simp [Efc.Term.uses]))
    refine ⟨fun v w hvw => ?_, by simpa only [EnfflashVerified.term, term, vars_app] using h2,
      by simpa only [term, vars_app] using h3⟩
    simp only [EnfflashVerified.term, term, Term.eval, h1 v w hvw]
    exact hf _
theorem terms_rel (hv : Q.var = N.var) : ∀ (ts : List (Efc.Term String)) {L}, NumOk M E S N L →
    (∀ u ∈ Efc.Term.usesL ts, .use u ∈ L) → (∀ x ∈ Efc.Term.allVarsL ts, x ∈ Q.X) →
    (∀ v w, VR Q v w → (EnfflashVerified.terms (S := S) N ts).map (Term.eval S.voc w) = (terms M E ts).map (Term.eval (voc M E) v)) ∧
    Term.varsList (Voc := S.voc) (EnfflashVerified.terms (S := S) N ts) = Q.var '' Term.varsList (Voc := voc M E) (terms M E ts) ∧
    Term.varsList (Voc := voc M E) (terms M E ts) ⊆ Q.X
  | [], L, _, _, _ => by
    refine ⟨fun v w _ => rfl, ?_, ?_⟩
    · simp only [EnfflashVerified.terms, terms, varsList_nil]; exact (Set.image_empty _).symm
    · simp only [terms, varsList_nil]; exact Set.empty_subset _
  | t :: ts, L, h, hu, hX => by
    obtain ⟨a1, a2, a3⟩ := term_rel hv t h (fun u hm => hu u (by simp [Efc.Term.usesL, hm]))
      (fun x hx => hX x (by simp [Efc.Term.allVarsL, hx]))
    obtain ⟨b1, b2, b3⟩ := terms_rel hv ts h (fun u hm => hu u (by simp [Efc.Term.usesL, hm]))
      (fun x hx => hX x (by simp [Efc.Term.allVarsL, hx]))
    refine ⟨fun v w hvw => ?_, ?_, ?_⟩
    · simp only [EnfflashVerified.terms, terms, List.map_cons, a1 v w hvw, b1 v w hvw]
    · simp only [EnfflashVerified.terms, terms, varsList_cons, a2, b2]; exact (Set.image_union _ _ _).symm
    · simp only [terms, varsList_cons]; exact Set.union_subset a3 b3
end

theorem terms_length : ∀ ts : List (Efc.Term String), (terms M E ts).length = ts.length
  | [] => rfl
  | t :: ts => by simp only [terms, List.length_cons, terms_length ts]

theorem event_some {e : String} {n : ℕ} (h : (e, n) ∈ E) : event E e n = some ⟨(e, n), h⟩ := dif_pos h

theorem bind_some' {α β : Type} {o : Option α} {g : α → Option β} {b : β} (h : (o >>= g) = some b) :
    ∃ a, o = some a ∧ g a = some b := Option.bind_eq_some_iff.1 h

/-- What the relation asks at a formula with the items `L'` and the variables `vs`. -/
structure Ctx (M : Meaning V) (E : Finset (String × ℕ)) (S : Sem V) (N : Names String V) (Q : Num) (L : List Efc.Item)
    (vs : List String) : Prop where
  ok : NumOk M E S N L
  K : evsOfItems L ⊆ Q.K
  X : ∀ x ∈ vs, x ∈ Q.X

theorem Ctx.sub {L L' : List Efc.Item} {vs vs' : List String} (h : Ctx M E S N Q L vs) (hs : L' ⊆ L) (hv : vs' ⊆ vs) :
    Ctx M E S N Q L' vs' :=
  ⟨h.ok.sub hs, fun _ ⟨n, he⟩ => h.K ⟨n, he.imp (@hs _) (@hs _)⟩, fun x hx => h.X x (hv hx)⟩

theorem rf_or {φ ψ φ' ψ'} (h : RF (M := M) (E := E) (S := S) Q φ φ') (h' : RF Q ψ ψ') :
    RF Q (or φ ψ) (UFormula.or φ' ψ') := .neg (.and (.neg h) (.neg h'))

set_option maxHeartbeats 1000000 in
mutual
theorem form_rf (hv : Q.var = N.var) (he : Q.ev = N.ev) : ∀ (f : Efc.Form String Unit) {φ' : UFormula S.voc},
    Ctx M E S N Q (itemsF f) (Efc.Form.allVars f) → EnfflashVerified.form N f = some φ' →
    ∃ φ, form M E f = some φ ∧ RF Q φ φ'
  | .TT, φ', _, h => by simp only [EnfflashVerified.form, Option.some.injEq] at h; subst h; exact ⟨_, rfl, .top⟩
  | .FF, φ', _, h => by simp only [EnfflashVerified.form, Option.some.injEq] at h; subst h; exact ⟨_, rfl, .neg .top⟩
  | .eqConst t d, φ', c, h => by
    simp only [EnfflashVerified.form, Option.some.injEq] at h; subst h
    obtain ⟨a1, a2, a3⟩ := term_rel (S := S) hv t c.ok (fun u hu => by simp [itemsF, hu]) (fun x hx => c.X x (by simpa [Efc.Form.allVars] using hx))
    refine ⟨_, rfl, ?_⟩
    rw [c.ok.dom]
    refine .eq _ ⟨fun v w hvw => ?_, ?_, ?_⟩
    · simp only [List.map_cons, List.map_nil, a1 v w hvw]
    · rw [vars_single, vars_single]; exact a2
    · rw [vars_single]; exact a3
  | .pred e ts, φ', c, h | .pred' e ts _, φ', c, h => by
    simp only [EnfflashVerified.form, Option.some.injEq] at h; subst h
    obtain ⟨a1, a2, a3⟩ := terms_rel (S := S) hv ts c.ok (fun u hu => by simp [itemsF, hu]) (fun x hx => c.X x (by simp [Efc.Form.allVars, hx]))
    have hE := c.ok.ev e ts.length (by simp [itemsF])
    refine ⟨.pred ⟨_, hE⟩ (terms M E ts), by simp only [form, event_some hE]; rfl, ?_⟩
    rw [← he]
    exact .pred _ (by rw [terms_length]) (c.K ⟨ts.length, .inl (by simp [itemsF])⟩) ⟨a1, a2, a3⟩
  | .flet e _ ps a b, φ', c, h | .flet' e _ ps a b, φ', c, h => by
    simp only [EnfflashVerified.form] at h
    obtain ⟨x, hx, h⟩ := bind_some' h
    obtain ⟨y, hy, h⟩ := bind_some' h
    simp only [Option.some.injEq] at h; subst h
    obtain ⟨x', hx', rx⟩ := formula_rf hv he a (c.sub (fun _ h => by simp [itemsF, h]) (fun _ h => by simp [Efc.Form.allVars, h])) hx
    obtain ⟨y', hy', ry⟩ := formula_rf hv he b (c.sub (fun _ h => by simp [itemsF, h]) (fun _ h => by simp [Efc.Form.allVars, h])) hy
    obtain ⟨hE, hι⟩ := c.ok.letd e ps.length (by simp [itemsF])
    refine ⟨.letin ⟨_, hE⟩ (ps.map (·.1)) x' y', by simp only [form, event_some hE, hx', hy']; rfl, ?_⟩
    have hm : (ps.map fun p => N.var p.1) = (ps.map (·.1)).map Q.var := by rw [hv]; simp
    rw [hm, ← he]
    exact .letin _ (by simp) (c.K ⟨ps.length, .inr (by simp [itemsF])⟩) (by rw [he]; simpa using hι)
      (fun x hx => c.X x (by simp only [Efc.Form.allVars, List.mem_append]; exact .inl (.inl hx))) rx ry
  | .agg y op t gs a, φ', c, h => by
    simp only [EnfflashVerified.form] at h
    obtain ⟨x, hx, h⟩ := bind_some' h
    simp only [Option.some.injEq] at h; subst h
    obtain ⟨x', hx', rx⟩ := formula_rf hv he a (c.sub (fun _ h => by simp [itemsF, h]) (fun _ h => by simp [Efc.Form.allVars, h])) hx
    obtain ⟨a1, a2, a3⟩ := term_rel (S := S) hv t c.ok (fun u hu => by simp [itemsF, hu]) (fun x hx => c.X x (by simp [Efc.Form.allVars, hx]))
    refine ⟨_, by simp only [form, hx']; rfl, ?_⟩
    rw [← hv]
    refine .agg (ys := [y]) (fun x hx => c.X x (by simp at hx; simp [Efc.Form.allVars, hx]))
      (fun x hx => c.X x (by simp [Efc.Form.allVars, hx])) (c.ok.agg op (by simp [itemsF])) ⟨fun v w hvw => ?_, ?_, ?_⟩ rx
    · simp only [List.map_cons, List.map_nil, a1 v w hvw]
    · rw [vars_single, vars_single]; exact a2
    · rw [vars_single]; exact a3
  | .top ys op ts gs a, φ', c, h => by
    simp only [EnfflashVerified.form] at h
    obtain ⟨x, hx, h⟩ := bind_some' h
    simp only [Option.some.injEq] at h; subst h
    obtain ⟨x', hx', rx⟩ := formula_rf hv he a (c.sub (fun _ h => by simp [itemsF, h]) (fun _ h => by simp [Efc.Form.allVars, h])) hx
    obtain ⟨a1, a2, a3⟩ := terms_rel (S := S) hv ts c.ok (fun u hu => by simp [itemsF, hu]) (fun x hx => c.X x (by simp [Efc.Form.allVars, hx]))
    refine ⟨_, by simp only [form, hx']; rfl, ?_⟩
    rw [← hv]
    exact .agg (fun x hx => c.X x (by simp [Efc.Form.allVars, hx])) (fun x hx => c.X x (by simp [Efc.Form.allVars, hx]))
      (by rw [terms_length]; exact c.ok.top op ts.length ys.length (by simp [itemsF])) ⟨a1, a2, a3⟩ rx
  | .and _ fs, φ', c, h => by
    simp only [EnfflashVerified.form] at h; simp only [form]
    exact conj_rf hv he fs (by simpa only [itemsF, Efc.Form.allVars] using c) h
  | .or _ fs, φ', c, h => by
    simp only [EnfflashVerified.form] at h; simp only [form]
    exact disj_rf hv he fs (by simpa only [itemsF, Efc.Form.allVars] using c) h
  | .type a _, φ', c, h | .label _ a, φ', c, h => by
    simp only [EnfflashVerified.form] at h; simp only [form]
    exact formula_rf hv he a (by simpa only [itemsF, Efc.Form.allVars] using c) h
  | .neg a, φ', c, h => by
    simp only [EnfflashVerified.form] at h
    obtain ⟨x, hx, h⟩ := bind_some' h
    simp only [Option.some.injEq] at h; subst h
    obtain ⟨x', hx', rx⟩ := formula_rf hv he a (by simpa only [itemsF, Efc.Form.allVars] using c) hx
    exact ⟨_, by simp only [form, hx']; rfl, .neg rx⟩
  | .exists z a, φ', c, h => by
    simp only [EnfflashVerified.form] at h
    obtain ⟨x, hx, h⟩ := bind_some' h
    simp only [Option.some.injEq] at h; subst h
    obtain ⟨x', hx', rx⟩ := formula_rf hv he a (c.sub (fun _ h => by simpa [itemsF] using h) (fun _ h => by simp [Efc.Form.allVars, h])) hx
    refine ⟨_, by simp only [form, hx']; rfl, ?_⟩
    rw [← hv]; exact .ex (c.X z (by simp [Efc.Form.allVars])) rx
  | .forall z a, φ', c, h => by
    simp only [EnfflashVerified.form] at h
    obtain ⟨x, hx, h⟩ := bind_some' h
    simp only [Option.some.injEq] at h; subst h
    obtain ⟨x', hx', rx⟩ := formula_rf hv he a (c.sub (fun _ h => by simpa [itemsF] using h) (fun _ h => by simp [Efc.Form.allVars, h])) hx
    refine ⟨_, by simp only [form, hx']; rfl, ?_⟩
    unfold UFormula.all
    rw [← hv]; exact .neg (.ex (c.X z (by simp [Efc.Form.allVars])) (.neg rx))
  | .prev i a, φ', c, h | .next i a, φ', c, h | .once i a, φ', c, h | .eventually i a, φ', c, h
  | .historically i a, φ', c, h | .always i a, φ', c, h => by
    simp only [EnfflashVerified.form] at h
    obtain ⟨I, hI, h⟩ := bind_some' h
    obtain ⟨x, hx, h⟩ := bind_some' h
    simp only [Option.some.injEq] at h; subst h
    obtain ⟨x', hx', rx⟩ := formula_rf hv he a (by simpa only [itemsF, Efc.Form.allVars] using c) hx
    refine ⟨_, by simp only [form, hx', hI]; rfl, ?_⟩
    first
      | exact .prev rx
      | exact .next rx
      | exact .since .top rx
      | exact .«until» .top rx
      | exact .neg (.since .top (.neg rx))
      | exact .neg (.«until» .top (.neg rx))
  | .imp _ a b, φ', c, h => by
    simp only [EnfflashVerified.form] at h
    obtain ⟨x, hx, h⟩ := bind_some' h
    obtain ⟨y, hy, h⟩ := bind_some' h
    simp only [Option.some.injEq] at h; subst h
    obtain ⟨x', hx', rx⟩ := formula_rf hv he a (c.sub (fun _ h => by simp [itemsF, h]) (fun _ h => by simp [Efc.Form.allVars, h])) hx
    obtain ⟨y', hy', ry⟩ := formula_rf hv he b (c.sub (fun _ h => by simp [itemsF, h]) (fun _ h => by simp [Efc.Form.allVars, h])) hy
    exact ⟨_, by simp only [form, hx', hy']; rfl, .neg (.and rx (.neg ry))⟩
  | .since _ i a b, φ', c, h | .until _ i a b, φ', c, h => by
    simp only [EnfflashVerified.form] at h
    obtain ⟨I, hI, h⟩ := bind_some' h
    obtain ⟨x, hx, h⟩ := bind_some' h
    obtain ⟨y, hy, h⟩ := bind_some' h
    simp only [Option.some.injEq] at h; subst h
    obtain ⟨x', hx', rx⟩ := formula_rf hv he a (c.sub (fun _ h => by simp [itemsF, h]) (fun _ h => by simp [Efc.Form.allVars, h])) hx
    obtain ⟨y', hy', ry⟩ := formula_rf hv he b (c.sub (fun _ h => by simp [itemsF, h]) (fun _ h => by simp [Efc.Form.allVars, h])) hy
    refine ⟨_, by simp only [form, hx', hy', hI]; rfl, ?_⟩
    first
      | exact .since rx ry
      | exact .«until» rx ry
/-- **The two translations are related.** -/
theorem formula_rf (hv : Q.var = N.var) (he : Q.ev = N.ev) : ∀ (f : Efc.F String Unit) {φ' : UFormula S.voc},
    Ctx M E S N Q (items f) (Efc.F.allVars f) → EnfflashVerified.formula N f = some φ' →
    ∃ φ, formula M E f = some φ ∧ RF Q φ φ'
  | .mk f _, φ', c, h => by
    simp only [EnfflashVerified.formula] at h; simp only [formula]
    exact form_rf hv he f (by simpa only [items, Efc.F.allVars] using c) h
theorem conj_rf (hv : Q.var = N.var) (he : Q.ev = N.ev) : ∀ (fs : List (Efc.F String Unit)) {φ' : UFormula S.voc},
    Ctx M E S N Q (itemsL fs) (Efc.F.allVarsL fs) → EnfflashVerified.conj N fs = some φ' →
    ∃ φ, conj M E fs = some φ ∧ RF Q φ φ'
  | [], φ', _, h => by simp only [EnfflashVerified.conj, Option.some.injEq] at h; subst h; exact ⟨_, rfl, .top⟩
  | [a], φ', c, h => by
    simp only [EnfflashVerified.conj] at h; simp only [conj]
    exact formula_rf hv he a (c.sub (fun _ h => by simp [itemsL, h]) (fun _ h => by simp [Efc.F.allVarsL, h])) h
  | a :: b :: fs, φ', c, h => by
    simp only [EnfflashVerified.conj] at h
    obtain ⟨x, hx, h⟩ := bind_some' h
    obtain ⟨y, hy, h⟩ := bind_some' h
    simp only [Option.some.injEq] at h; subst h
    obtain ⟨x', hx', rx⟩ := formula_rf hv he a (c.sub (fun _ h => by simp [itemsL, h]) (fun _ h => by simp [Efc.F.allVarsL, h])) hx
    obtain ⟨y', hy', ry⟩ := conj_rf hv he (b :: fs) (c.sub (fun _ h => by rw [itemsL, List.mem_append]; exact .inr h)
      (fun _ h => by rw [Efc.F.allVarsL, List.mem_append]; exact .inr h)) hy
    exact ⟨_, by simp only [conj, hx', hy']; rfl, .and rx ry⟩
theorem disj_rf (hv : Q.var = N.var) (he : Q.ev = N.ev) : ∀ (fs : List (Efc.F String Unit)) {φ' : UFormula S.voc},
    Ctx M E S N Q (itemsL fs) (Efc.F.allVarsL fs) → EnfflashVerified.disj N fs = some φ' →
    ∃ φ, disj M E fs = some φ ∧ RF Q φ φ'
  | [], φ', _, h => by simp only [EnfflashVerified.disj, Option.some.injEq] at h; subst h; exact ⟨_, rfl, .neg .top⟩
  | [a], φ', c, h => by
    simp only [EnfflashVerified.disj] at h; simp only [disj]
    exact formula_rf hv he a (c.sub (fun _ h => by simp [itemsL, h]) (fun _ h => by simp [Efc.F.allVarsL, h])) h
  | a :: b :: fs, φ', c, h => by
    simp only [EnfflashVerified.disj] at h
    obtain ⟨x, hx, h⟩ := bind_some' h
    obtain ⟨y, hy, h⟩ := bind_some' h
    simp only [Option.some.injEq] at h; subst h
    obtain ⟨x', hx', rx⟩ := formula_rf hv he a (c.sub (fun _ h => by simp [itemsL, h]) (fun _ h => by simp [Efc.F.allVarsL, h])) hx
    obtain ⟨y', hy', ry⟩ := disj_rf hv he (b :: fs) (c.sub (fun _ h => by rw [itemsL, List.mem_append]; exact .inr h)
      (fun _ h => by rw [Efc.F.allVarsL, List.mem_append]; exact .inr h)) hy
    exact ⟨_, by simp only [disj, hx', hy']; rfl, rf_or rx ry⟩
end

end EnfflashVerified.Gen
