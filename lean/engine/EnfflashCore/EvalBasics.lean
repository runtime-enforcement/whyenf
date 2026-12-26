/-
  The evaluation of terms, and the matching of guards (`enfflash/core/src/eval.rs`),
  with respect to the semantics of EF (`Paper.EFSemantics`).
-/
import EnfflashCore.Partial

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace EnfflashCore
open Aeneas Aeneas.Std Result ControlFlow
open enfflash_core enfflash_core.eval
open Classical

variable {R V F : Type}

/-! ### The vocabulary -/

instance : Finite U32 :=
  Finite.of_injective (fun k : U32 => (⟨k.val, by scalar_tac⟩ : Fin (U32.max + 1))) fun x y h =>
    UScalar.eq_of_val_eq (by simpa using h)

/-- The arities and the meaning of the functions and aggregation operators of a program. -/
structure Sem (V : Type) where
  ι : U32 → ℕ
  ιF : U32 → ℕ
  fhat : (f : U32) → (Fin (ιF f) → V) → V
  ι' : U32 → ℕ × ℕ
  ωhat : (ω : U32) → Multiset (Fin (ι' ω).1 → V) → Finset (Fin (ι' ω).2 → V)
  /-- The rows that satisfy a test. -/
  test : U32 → Set (List V)
  /-- The numbers of functions, tests and operators that a program may use: nothing is assumed of the others. -/
  fdom : U32 → Prop := fun _ => True
  tdom : U32 → Prop := fun _ => True
  odom : U32 → Prop := fun _ => True

/-- Names are numbers, and the domain is that of the values. -/
@[reducible] def Sem.voc (S : Sem V) : Paper.Vocabulary where
  𝔻 := V
  ℰ := U32
  ι := S.ι
  𝕍 := U32
  decV := inferInstance
  𝔽 := U32
  ιF := S.ιF
  fhat := S.fhat
  Ω := U32
  ι' := S.ι'
  ωhat := S.ωhat

/-! ### Simple steps -/

theorem ret_push {α : Type} (v : alloc.vec.Vec α) (x : α) :
    Ret (alloc.vec.Vec.push v x) fun v' => v'.val = v.val ++ [x] := by
  unfold alloc.vec.Vec.push
  dsimp only
  split
  · exact ret_ok.2 (by simp)
  · exact ret_fail

theorem ret_succ (i : Usize) : Ret (i + 1#usize) fun j => j.val = i.val + 1 := by
  by_cases h : i.val + 1 ≤ Usize.max
  · refine ret_of_spec (WP.spec_mono (Usize.add_spec (x := i) (y := 1#usize) (by simpa using h)) ?_)
    intro j hj; simpa using hj
  · have hu : (i + 1#usize) = fail .integerOverflow := by
      show UScalar.add i 1#usize = _
      have hb : ¬ UScalar.inBounds .Usize (i.val + (1#usize).val) := by
        intro hb
        have : i.val + 1 < 2 ^ UScalarTy.Usize.numBits := by simpa [UScalar.inBounds] using hb
        apply h
        have h2 : Usize.max = 2 ^ UScalarTy.Usize.numBits - 1 := by simp [Usize.max, Usize.numBits]
        omega
      unfold UScalar.add UScalar.tryMk UScalar.tryMkOpt
      rw [dif_neg (fun hc => hb (UScalar.check_bounds_imp_inBounds hc))]; rfl
    rw [hu]; exact ret_fail

/-- A loop over a vector, with an invariant about the elements seen. -/
theorem Ret.vec_loop {α σ β : Type} (v : alloc.vec.Vec α) {body : σ × Usize → Result (ControlFlow (σ × Usize) β)}
    (inv : ℕ → σ → Prop) (post : β → Prop)
    (hs : ∀ s (i : Usize) (h : i.val < v.val.length), inv i.val s →
      Ret (body (s, i)) fun r => match r with
        | .done y => post y
        | .cont (s', j) => j.val = i.val + 1 ∧ inv (i.val + 1) s')
    (he : ∀ s (i : Usize), inv v.val.length s → ¬ i.val < v.val.length →
      Ret (body (s, i)) fun r => match r with
        | .done y => post y
        | .cont _ => False)
    {s : σ} (h0 : inv 0 s) : Ret (Std.loop body (s, 0#usize)) post := by
  refine Ret.loop (fun x => x.2.val ≤ v.val.length ∧ inv x.2.val x.1)
    (fun x => v.val.length - x.2.val) post ?_ ⟨by simp, by simpa using h0⟩
  rintro ⟨s, i⟩ ⟨hi, hI⟩
  dsimp only at hi hI
  by_cases h : i.val < v.val.length
  · refine (hs s i h hI).mono ?_
    rintro (⟨s', j⟩ | y) hr
    · exact ⟨⟨by dsimp only; rw [hr.1]; omega, by dsimp only; rw [hr.1]; exact hr.2⟩,
        by dsimp only; rw [hr.1]; omega⟩
    · exact hr
  · have : i.val = v.val.length := by omega
    rw [this] at hI
    refine (he s i hI h).mono ?_
    rintro (⟨s', j⟩ | y) hr
    · exact hr.elim
    · exact hr

/-! ### Environments -/

/-- The valuation that an environment represents. -/
def envVal (e : Env V) : U32 → Option V := fun x => (e.vars.val.find? (·.1 = x)).map Prod.snd

theorem env_new (K : coll.Key V) : ∃ e, Env.new K = ok e ∧ envVal e = fun _ => none :=
  ⟨_, rfl, by funext x; simp [envVal]⟩

theorem env_get_spec (K : coll.Key V) (e : Env V) (x : U32) :
    Ret (Env.get K e x) fun o => o = envVal e x := by
  unfold Env.get Env.get_loop
  refine Ret.loop (fun i => i.val ≤ e.vars.val.length ∧ (e.vars.val.take i.val).find? (·.1 = x) = none)
    (fun i => e.vars.val.length - i.val) _ ?_ (by simp)
  rintro i ⟨hi, hn⟩
  unfold Env.get_loop.body
  by_cases h : i.val < e.vars.val.length
  · simp only [(lt_len _ i).2 h, if_true]
    refine rgo (index_eq _ i h) ?_
    have hd : e.vars.val = e.vars.val.take i.val ++ e.vars.val[i.val] :: e.vars.val.drop (i.val + 1) := by
      rw [← List.drop_eq_getElem_cons h, List.take_append_drop]
    generalize hp : e.vars.val[i.val] = p at hd
    obtain ⟨y, v⟩ := p
    refine rgo_if (fun hy => ?_) (fun hy => ?_)
    · refine ret_ok.2 ?_
      dsimp only
      unfold envVal
      rw [hd, List.find?_append, hn]
      simp [hy]
    · refine (ret_succ i).bind fun j hj => ret_ok.2 ⟨⟨by omega, ?_⟩, by omega⟩
      rw [hj, ← List.take_append_getElem h, List.find?_append, hn, hp]
      simp [hy]
  · simp only [(lt_len _ i).not.2 h, if_false]
    refine ret_ok.2 ?_
    dsimp only
    rw [List.take_of_length_le (by omega)] at hn
    unfold envVal; rw [hn]; rfl

theorem env_bind_spec (K : coll.Key V) (e : Env V) (x : U32) (v : V) (h : envVal e x = none) :
    Ret (Env.bind K e x v) fun e' => envVal e' = Function.update (envVal e) x (some v) := by
  unfold Env.bind
  refine (ret_push _ _).bind fun w hw => ret_ok.2 ?_
  funext y
  unfold envVal at *
  rw [Option.map_eq_none_iff] at h
  dsimp only
  rw [hw, List.find?_append]
  by_cases e' : y = x
  · subst e'; rw [h]; simp
  · rw [Function.update_of_ne e']
    have : x ≠ y := fun h => e' h.symm
    cases h1 : e.vars.val.find? (·.1 = y) <;> simp [h1, this]

theorem env_copy_spec (K : coll.Key V) (e : Env V) :
    Ret (Env.copy K e) fun e' => envVal e' = envVal e := by
  unfold Env.copy
  refine (ret_succ _).bind fun n _ => ?_
  refine Ret.bind (p := fun w => w.val = e.vars.val) ?_ fun w hw => ret_ok.2 ?_
  · unfold Env.copy_loop
    refine Ret.vec_loop e.vars (fun n (w : alloc.vec.Vec (U32 × V)) => w.val = e.vars.val.take n)
      _ ?_ ?_ ?_
    · intro w i h hI
      unfold Env.copy_loop.body
      simp only [(lt_len _ i).2 h, if_true]
      refine rgo (index_eq _ i h) ?_
      generalize hp : e.vars.val[i.val] = p
      obtain ⟨y, v⟩ := p
      refine rgo (x := v) rfl ?_
      refine (ret_push _ _).bind fun w' hw' => ?_
      refine (ret_succ i).bind fun j hj => ret_ok.2 ⟨hj, ?_⟩
      rw [hw', hI, ← hp, List.take_append_getElem h]
    · intro w i hI h
      unfold Env.copy_loop.body
      simp only [(lt_len _ i).not.2 h, if_false]
      refine ret_ok.2 ?_
      dsimp only
      rw [hI, List.take_length]
    · simp [alloc.vec.Vec.with_capacity]
  · funext x; unfold envVal; dsimp only; rw [hw]

/-! ### Terms -/

/-- `funs` computes the functions, tests and aggregations of `S`. -/
structure Lawful (I : coll.Functions F V) (funs : F) (S : Sem V) : Prop where
  call : ∀ f (args : alloc.vec.Vec V), S.fdom f → I.call funs f args =
    ok (do let a ← Paper.toVec (S.ιF f) args.val; pure (S.fhat f a))
  check : ∀ f (args : alloc.vec.Vec V), S.tdom f → I.check funs f args = ok (decide (args.val ∈ S.test f))
  /-- For rows of the right length. -/
  aggregate : ∀ f (rows : alloc.vec.Vec (alloc.vec.Vec V)) (M : Multiset (Fin (S.ι' f).1 → V)), S.odom f →
    M.map some = ((rows.val.map fun r => Paper.toVec (S.ι' f).1 r.val : List _) : Multiset _) →
    Ret (I.aggregate funs f rows) fun out =>
      ∀ r, (∃ r' ∈ out.val, r'.val = r) ↔ ∃ w ∈ S.ωhat f M, r = List.ofFn w

mutual
def Term.abs (S : Sem V) : eval.Term V → Paper.Term S.voc
  | .Var x => .var x
  | .Const c => .const c
  | .App f ts => .app f (Terms.abs S ts)
def Terms.abs (S : Sem V) : eval.Terms V → List (Paper.Term S.voc)
  | .Nil => []
  | .Cons t ts => Term.abs S t :: Terms.abs S ts
end

mutual
/-- The program may use the functions of the term. -/
def TermOk (S : Sem V) : eval.Term V → Prop
  | .Var _ => True
  | .Const _ => True
  | .App f ts => S.fdom f ∧ TermsOk S ts
def TermsOk (S : Sem V) : eval.Terms V → Prop
  | .Nil => True
  | .Cons t ts => TermOk S t ∧ TermsOk S ts
end

section
variable (K : coll.Key V) {I : coll.Functions F V} {funs : F} {S : Sem V}
  (hf : Lawful I funs S) (e : Env V)
include hf

mutual
theorem term_spec (t : eval.Term V) (hd : TermOk S t) :
    Ret (eval.term K I funs e t) fun o => o = Paper.Term.eval (Voc := S.voc) (envVal e) (Term.abs S t) := by
  cases t with
  | Var x =>
    rw [eval.term]
    refine (env_get_spec K e x).bind ?_
    rintro o rfl
    simp only [Term.abs, Paper.Term.eval]
    cases envVal e x with
    | none => exact ret_ok.2 rfl
    | some v => exact rgo (x := v) rfl (ret_ok.2 rfl)
  | Const c =>
    rw [eval.term]
    exact rgo (x := c) rfl (ret_ok.2 (by simp [Term.abs, Paper.Term.eval]))
  | App f ts =>
    rw [eval.term]
    refine (terms_spec ts (by rw [TermOk] at hd; exact hd.2) (alloc.vec.Vec.new V)).bind ?_
    rintro ⟨b, args⟩ hb
    simp only [Term.abs, Paper.Term.eval]
    refine rgo_if (fun hbt => ?_) (fun hbf => ?_)
    · subst hbt
      obtain ⟨l, hl, ha⟩ := hb
      rw [hf.call f args (by rw [TermOk] at hd; exact hd.1), hl]
      refine ret_ok.2 ?_
      have : args.val = l := by simpa using ha
      rw [this]; rfl
    · have hbf : b = false := by simpa using hbf
      subst hbf
      have hb : Paper.Term.evalList (Voc := S.voc) (envVal e) (Terms.abs S ts) = none := hb
      rw [hb]
      exact ret_ok.2 rfl
termination_by structural t

theorem terms_spec (ts : eval.Terms V) (hd : TermsOk S ts) (out : alloc.vec.Vec V) :
    Ret (eval.terms K I funs e ts out) fun x => match x.1 with
      | true => ∃ l, Paper.Term.evalList (Voc := S.voc) (envVal e) (Terms.abs S ts) = some l ∧
          x.2.val = out.val ++ l
      | false => Paper.Term.evalList (Voc := S.voc) (envVal e) (Terms.abs S ts) = none := by
  cases ts with
  | Nil =>
    rw [eval.terms]
    exact ret_ok.2 ⟨[], rfl, by simp⟩
  | Cons t ts =>
    rw [eval.terms]
    refine (term_spec t (by rw [TermsOk] at hd; exact hd.1)).bind ?_
    rintro o rfl
    simp only [Terms.abs, Paper.Term.evalList]
    cases ht : Paper.Term.eval (Voc := S.voc) (envVal e) (Term.abs S t) with
    | none => exact ret_ok.2 rfl
    | some v =>
      refine (ret_push out v).bind fun out' ho => ?_
      refine (terms_spec ts (by rw [TermsOk] at hd; exact hd.2) out').mono ?_
      rintro ⟨b, args⟩ hb
      cases b with
      | true =>
        obtain ⟨l, hl, ha⟩ := hb
        refine ⟨v :: l, by rw [hl]; rfl, ?_⟩
        dsimp only at ha ⊢
        rw [ha, ho]; simp
      | false =>
        have hb : Paper.Term.evalList (Voc := S.voc) (envVal e) (Terms.abs S ts) = none := hb
        dsimp only
        rw [hb]; rfl
termination_by structural ts
end
end

end EnfflashCore
