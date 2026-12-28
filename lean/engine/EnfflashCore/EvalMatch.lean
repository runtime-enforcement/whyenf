/-
  The matching of guards (`enfflash/core/src/eval.rs`) with respect to the semantics of
  EF: `join` computes `⋈ ⟦γ⟧_R`.
-/
import EnfflashCore.EvalBasics

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace EnfflashCore
open Aeneas Aeneas.Std Result ControlFlow
open enfflash_core enfflash_core.eval
open Classical

variable {R V F : Type} {S : Sem V}

abbrev Val (V : Type) := U32 → Option V

/-! ### Guards in the semantics

OneEF writes the join of guards out (`Draft.Clause.sem`); the engine computes it atom by atom. -/

section
variable {Voc : Draft.Vocabulary}
/-- `v` and `w` agree where both have a value. -/
def vcompat (v w : Draft.Val Voc) : Prop := ∀ x a b, v x = some a → w x = some b → a = b
def vunion (v w : Draft.Val Voc) : Draft.Val Voc := fun x => (v x).or (w x)
/-- `A ⋈ B` -/
def vjoin (A B : Set (Draft.Val Voc)) : Set (Draft.Val Voc) := {u | ∃ v ∈ A, ∃ w ∈ B, vcompat v w ∧ u = vunion v w}
/-- `⟦γ⟧_R` -/
def atomSem (R : Draft.Interpretation Voc) (γ : Draft.Atom Voc.toNames) : Set (Draft.Val Voc) :=
  {v | v.dom = γ.vars ∧ γ.holds R v}
end


def Arg.abs (S : Sem V) : eval.Arg V → Draft.GArg S.voc.toNames
  | .Var x => .var x
  | .Val v => .val v

def Atom.abs (S : Sem V) : eval.Atom V → Draft.Atom S.voc.toNames
  | .Pred p args => .pred p (args.val.map (Arg.abs S))
  | .Eq x v => .eq x v

/-- The value of an argument. -/
def argVal (E : Val V) : eval.Arg V → Option V
  | .Var x => E x
  | .Val v => some v

/-- `E'` extends `E` by the variables of `args` only, and makes `args` equal to `ds`. -/
structure Binds (E : Val V) (args : List (eval.Arg V)) (ds : List V) (E' : Val V) : Prop where
  vals : args.map (argVal E') = ds.map some
  ext : ∀ x v, E x = some v → E' x = some v
  dom : ∀ x, E' x ≠ none → E x ≠ none ∨ eval.Arg.Var x ∈ args

theorem Binds.nil (E : Val V) : Binds E [] [] E := ⟨rfl, fun _ _ h => h, fun _ h => Or.inl h⟩

/-- The extension is unique. -/
theorem Binds.unique {E E₁ E₂ : Val V} {args : List (eval.Arg V)} {ds : List V}
    (h₁ : Binds E args ds E₁) (h₂ : Binds E args ds E₂) : E₁ = E₂ := by
  have key : ∀ {A B : Val V}, Binds E args ds A → Binds E args ds B → ∀ x v, A x = some v → B x = some v := by
    intro A B hA hB x v hv
    rcases hA.dom x (by rw [hv]; simp) with h | h
    · obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.1 h
      have := hA.ext x w hw
      rw [hv] at this; cases this
      exact hB.ext x v hw
    · obtain ⟨i, hi, hx⟩ := List.getElem_of_mem h
      have e₁ := congrArg (·[i]?) hA.vals
      have e₂ := congrArg (·[i]?) hB.vals
      simp only [List.getElem?_map, List.getElem?_eq_getElem hi, Option.map_some, hx, argVal] at e₁ e₂
      rw [hv] at e₁
      rw [← e₂] at e₁
      exact (Option.some.inj e₁).symm
  funext x
  cases h : E₁ x with
  | some v => exact (key h₁ h₂ x v h).symm
  | none =>
    cases h' : E₂ x with
    | none => rfl
    | some v => rw [key h₂ h₁ x v h'] at h; cases h

/-- One more argument. -/
theorem Binds.snoc {E E₁ E₂ : Val V} {args : List (eval.Arg V)} {ds : List V} {a : eval.Arg V}
    {d : V} (h : Binds E args ds E₁) (h' : Binds E₁ [a] [d] E₂) :
    Binds E (args ++ [a]) (ds ++ [d]) E₂ where
  vals := by
    rw [List.map_append, List.map_append, h'.vals, ← h.vals]
    congr 1
    refine List.map_congr_left fun b hb => ?_
    cases b with
    | Val v => rfl
    | Var x =>
      obtain ⟨i, hi, hx⟩ := List.getElem_of_mem hb
      have e := congrArg (·[i]?) h.vals
      simp only [List.getElem?_map, List.getElem?_eq_getElem hi, Option.map_some, hx] at e
      have hl : i < ds.length := by
        have := congrArg List.length h.vals; simp at this; omega
      rw [List.getElem?_eq_getElem hl, Option.map_some] at e
      have e := Option.some.inj e
      show E₂ x = E₁ x
      have e : E₁ x = some ds[i] := e
      rw [e]; exact h'.ext x _ e
  ext := fun x v hv => h'.ext x v (h.ext x v hv)
  dom := by
    intro x hx
    rcases h'.dom x hx with h₁ | h₁
    · rcases h.dom x h₁ with h₂ | h₂
      · exact Or.inl h₂
      · exact Or.inr (List.mem_append_left _ h₂)
    · exact Or.inr (List.mem_append_right _ h₁)

/-- A prefix of the arguments. -/
theorem Binds.prefix {E E₂ : Val V} {args : List (eval.Arg V)} {ds : List V} {a : eval.Arg V}
    {d : V} (h : Binds E (args ++ [a]) (ds ++ [d]) E₂) (hl : args.length = ds.length) :
    ∃ E₁, Binds E args ds E₁ ∧ Binds E₁ [a] [d] E₂ := by
  have hv := h.vals
  rw [List.map_append, List.map_append] at hv
  obtain ⟨hv₁, hv₂⟩ := List.append_inj hv (by simpa using hl)
  refine ⟨fun x => if E x ≠ none ∨ eval.Arg.Var x ∈ args then E₂ x else none, ⟨?_, ?_, ?_⟩, ⟨hv₂, ?_, ?_⟩⟩
  · rw [← hv₁]
    refine List.map_congr_left fun b hb => ?_
    cases b with
    | Val v => rfl
    | Var x => show (if _ then _ else _) = _; rw [if_pos (Or.inr hb)]; rfl
  · intro x v hx
    rw [if_pos (Or.inl (by rw [hx]; simp))]; exact h.ext x v hx
  · intro x hx
    by_contra hc
    rw [if_neg hc] at hx; exact hx rfl
  · intro x v hx
    split_ifs at hx
    exact hx
  · intro x hx
    by_cases hc : E x ≠ none ∨ eval.Arg.Var x ∈ args
    · left; rw [if_pos hc]; exact hx
    · right
      rcases h.dom x hx with h₁ | h₁
      · exact absurd (Or.inl h₁) hc
      · rcases List.mem_append.1 h₁ with h₂ | h₂
        · exact absurd (Or.inr h₂) hc
        · exact h₂

theorem binds_var {E : Val V} {x : U32} {d : V} (h : E x = none ∨ E x = some d) :
    Binds E [.Var x] [d] (Function.update E x (some d)) where
  vals := by simp [argVal]
  ext := by
    intro y v hy
    by_cases e : y = x
    · subst e
      rcases h with h | h
      · rw [h] at hy; cases hy
      · rw [h] at hy; cases hy; simp
    · rw [Function.update_of_ne e]; exact hy
  dom := by
    intro y hy
    by_cases e : y = x
    · subst e; right; simp
    · rw [Function.update_of_ne e] at hy; exact Or.inl hy

theorem binds_val {E : Val V} {c : V} : Binds E [.Val c] [c] E :=
  ⟨rfl, fun _ _ h => h, fun _ h => Or.inl h⟩

theorem binds_one {E E' : Val V} {a : eval.Arg V} {d : V} (h : Binds E [a] [d] E') :
    match a with
    | .Var x => E x = none ∨ E x = some d
    | .Val c => c = d := by
  have hv := h.vals
  cases a with
  | Val c => simpa [argVal] using hv
  | Var x =>
    have hv : E' x = some d := by simpa [argVal] using hv
    cases hx : E x with
    | none => exact Or.inl hx
    | some v =>
      right
      have := h.ext x v hx
      rw [hv] at this; rw [hx]; exact this.symm

/-! ### `⋈` -/

theorem mapM_eval (w : Draft.Val S.voc) (args : List (eval.Arg V)) (ds : List V) :
    Draft.evalList? w ((args.map (Arg.abs S)).map Draft.GArg.term) = some ds ↔ args.map (argVal w) = ds.map some := by
  induction args generalizing ds with
  | nil => rw [List.map_nil, List.map_nil, evalList?_nil]; cases ds <;> simp
  | cons a args ih =>
    have ha : Draft.Term.eval? w (Draft.GArg.term (Arg.abs S a)) = argVal w a := by
      cases a with
      | Var x => exact eval?_var w x
      | Val v => exact eval?_const w v
    rw [List.map_cons, List.map_cons, evalList?_cons, ha]
    cases hv : argVal w a with
    | none => cases ds <;> simp [hv]
    | some d =>
      cases ds with
      | nil =>
        simp only [List.map_cons, List.map_nil, reduceCtorEq, iff_false]
        cases h : Draft.evalList? w ((args.map (Arg.abs S)).map Draft.GArg.term) <;> simp
      | cons d' ds =>
        simp only [List.map_cons, hv, List.cons.injEq, Option.some.injEq]
        rw [← ih ds]
        cases h : Draft.evalList? w ((args.map (Arg.abs S)).map Draft.GArg.term) <;> simp

theorem vars_abs (args : List (eval.Arg V)) (p : U32) (x : U32) :
    x ∈ (Draft.Atom.pred p (args.map (Arg.abs S)) : Draft.Atom S.voc.toNames).vars (V := S.voc) ↔ eval.Arg.Var x ∈ args := by
  simp only [Draft.Atom.vars, Set.mem_setOf_eq, List.mem_map]
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, hx⟩
    cases a with
    | Var y =>
      have hx : x ∈ (Draft.Term.var y : Draft.Term S.voc.toNames).vars S.voc := hx
      rw [Draft.Term.vars] at hx
      have : x = y := hx
      subst this; exact ha
    | Val v =>
      have hx : x ∈ (Draft.Term.const v : Draft.Term S.voc.toNames).vars S.voc := hx
      rw [Draft.Term.vars] at hx; exact hx.elim
  · intro h
    refine ⟨_, ⟨_, h, rfl⟩, ?_⟩
    show x ∈ (Draft.Term.var x : Draft.Term S.voc.toNames).vars S.voc
    rw [Draft.Term.vars]; rfl

/-- The extensions of `E` by a valuation of `A`. -/
def extensions (S : Sem V) (E : Val V) (A : Set (Draft.Val S.voc)) : Set (Val V) :=
  {u | ∃ w ∈ A, vcompat (Voc := S.voc) E w ∧ u = vunion (Voc := S.voc) E w}

theorem extensions_pred (RI : Draft.Interpretation S.voc) (E : Val V) (p : U32)
    (args : List (eval.Arg V)) (E' : Val V) :
    E' ∈ extensions S E (atomSem (Voc := S.voc) RI (.pred p (args.map (Arg.abs S)))) ↔
      ∃ ds ∈ RI p, Binds E args ds E' := by
  constructor
  · rintro ⟨w, ⟨hdom, ds, hR, hds⟩, hc, rfl⟩
    refine ⟨ds, hR, ?_, ?_, ?_⟩
    · rw [← (mapM_eval w args ds).1 hds]
      refine List.map_congr_left fun a ha => ?_
      cases a with
      | Val v => rfl
      | Var x =>
        have hx : (w x).isSome := by
          have : x ∈ Draft.Val.dom (V := S.voc) w := by rw [hdom, vars_abs]; exact ha
          exact this
        obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hx
        show (E x).or (w x) = w x
        cases hE : E x with
        | none => rfl
        | some v' => rw [hv, hc x v' v hE hv]; rfl
    · intro x v hx
      show (E x).or (w x) = some v
      rw [hx]; rfl
    · intro x hx
      by_cases hE : E x = none
      · right
        have hx : (E x).or (w x) ≠ none := hx
        rw [hE] at hx
        have : x ∈ Draft.Val.dom (V := S.voc) w := Option.isSome_iff_ne_none.2 hx
        rwa [hdom, vars_abs] at this
      · exact Or.inl hE
  · rintro ⟨ds, hR, hb⟩
    refine ⟨fun x => if eval.Arg.Var x ∈ args then E' x else none, ⟨?_, ds, hR, ?_⟩, ?_, ?_⟩
    · ext x
      rw [vars_abs]
      change ((if eval.Arg.Var x ∈ args then E' x else none : Option V).isSome = true) ↔ _
      by_cases hx : eval.Arg.Var x ∈ args
      · simp only [hx, if_true, iff_true]
        obtain ⟨i, hi, hxi⟩ := List.getElem_of_mem hx
        have e := congrArg (·[i]?) hb.vals
        have hl : i < ds.length := by
          have := congrArg List.length hb.vals; simp at this; omega
        simp only [List.getElem?_map, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hl,
          Option.map_some, hxi, argVal] at e
        rw [Option.some.inj e]; rfl
      · simp [hx]
    · rw [mapM_eval, ← hb.vals]
      refine List.map_congr_left fun a ha => ?_
      cases a with
      | Val v => rfl
      | Var x => show (if _ then _ else _) = _; rw [if_pos ha]; rfl
    · intro x a b ha hb'
      dsimp only at hb'
      split_ifs at hb'
      have := hb.ext x a ha
      rw [this] at hb'; exact Option.some.inj hb'
    · funext x
      show E' x = (E x).or (if _ then _ else _)
      cases hE : E x with
      | some v => rw [hb.ext x v hE]; rfl
      | none =>
        by_cases hx : eval.Arg.Var x ∈ args
        · rw [if_pos hx]; rfl
        · rw [if_neg hx]
          by_contra hne
          rcases hb.dom x hne with h | h
          · exact h hE
          · exact hx h

theorem atomSem_eq (RI : Draft.Interpretation S.voc) (x : U32) (d : V) (w : Draft.Val S.voc) :
    w ∈ atomSem (Voc := S.voc) RI (.eq x d) ↔ w = Function.update (fun _ => none) x (some d) := by
  constructor
  · rintro ⟨hd, hx⟩
    have hx : w x = some d := hx
    funext y
    by_cases e : y = x
    · subst e; rw [hx]; simp
    · rw [Function.update_of_ne e]
      by_contra hne
      have : y ∈ Draft.Val.dom (V := S.voc) w := Option.isSome_iff_ne_none.2 hne
      rw [hd] at this; exact e this
  · rintro rfl
    refine ⟨?_, by show Function.update _ x _ x = _; simp⟩
    ext y
    show (Function.update (fun _ => none) x (some d) y).isSome ↔ y = x
    by_cases e : y = x
    · subst e; simp
    · rw [Function.update_of_ne e]; simp [e]

theorem extensions_eq (RI : Draft.Interpretation S.voc) (E : Val V) (x : U32) (d : V) (E' : Val V) :
    E' ∈ extensions S E (atomSem (Voc := S.voc) RI (.eq x d)) ↔
      (E x = none ∨ E x = some d) ∧ E' = Function.update E x (some d) := by
  constructor
  · rintro ⟨w, hw, hc, rfl⟩
    have hw := (atomSem_eq RI x d w).1 hw
    subst hw
    refine ⟨?_, ?_⟩
    · cases hE : E x with
      | none => exact Or.inl rfl
      | some v =>
        right
        rw [hc x v d hE (by simp)]
    · funext y
      show (E y).or (Function.update (fun _ => none) x (some d) y) = _
      by_cases e : y = x
      · subst e
        rw [Function.update_self, Function.update_self]
        cases hE : E y with
        | none => rfl
        | some v => rw [hc y v d hE (by simp)]; rfl
      · rw [Function.update_of_ne e, Function.update_of_ne e]; cases E y <;> rfl
  · rintro ⟨h, rfl⟩
    refine ⟨_, (atomSem_eq RI x d _).2 rfl, ?_, ?_⟩
    · intro y a b ha hb
      by_cases e : y = x
      · subst e
        rw [Function.update_self] at hb; cases hb
        rcases h with h | h
        · rw [h] at ha; cases ha
        · rw [h] at ha; exact (Option.some.inj ha).symm
      · rw [Function.update_of_ne e] at hb; cases hb
    · funext y
      show _ = (E y).or (Function.update (fun _ => none) x (some d) y)
      by_cases e : y = x
      · subst e
        rw [Function.update_self, Function.update_self]
        rcases h with h | h <;> rw [h] <;> rfl
      · rw [Function.update_of_ne e, Function.update_of_ne e]; cases E y <;> rfl

end EnfflashCore
