/-
  The evaluation of terms, and the matching of guards (`enfflash/core/src/eval.rs`),
  with respect to the semantics of EF (`Draft.Term.eval?`).
-/
import EnfflashCore.Partial
import trusted.Ef.Algorithm2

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
  ne : Nonempty V
  ι : U32 → ℕ
  ιF : U32 → ℕ
  fhat : U32 → List V → V
  ι' : U32 → ℕ × ℕ
  ωhat : U32 → ℕ → Multiset (List V) → Finset (List V)
  /-- The rows that satisfy a test. -/
  test : U32 → Set (List V)
  /-- The numbers of functions, tests and operators that a program may use: nothing is assumed of the others. -/
  fdom : U32 → Prop := fun _ => True
  tdom : U32 → Prop := fun _ => True
  odom : U32 → Prop := fun _ => True

/-- Names are numbers, the domain is that of the values, and a constant is its value. -/
@[reducible] def Sem.voc (S : Sem V) : Draft.Vocabulary where
  𝔻 := V
  ℰ := U32
  ι := S.ι
  𝕍 := U32
  𝔽 := U32
  Ω := U32
  𝕂 := V
  ne𝔻 := S.ne
  dec𝕍 := inferInstanceAs (DecidableEq U32)
  decℰ := inferInstanceAs (DecidableEq U32)
  ιF := S.ιF
  ι' := S.ι'
  fhat := S.fhat
  ωhat := S.ωhat
  val := id

/-! ### The value of a term, by its parts -/

section
variable {Voc : Draft.Vocabulary} (v : Draft.Val Voc)

theorem eval?_var (x : Voc.𝕍) : Draft.Term.eval? v (.var x : Draft.Term Voc.toNames) = v x := by
  unfold Draft.Term.eval?
  simp only [Draft.Term.vars, Set.singleton_subset_iff, Draft.Val.dom, Set.mem_setOf_eq, Draft.Term.eval]
  cases v x <;> simp

theorem eval?_const (c : Voc.𝕂) : Draft.Term.eval? v (.const c : Draft.Term Voc.toNames) = some (Voc.val c) := by
  unfold Draft.Term.eval?
  simp only [Draft.Term.vars, Set.empty_subset, if_true, Draft.Term.eval]

theorem evalList?_nil : Draft.evalList? v [] = some [] := rfl

theorem evalList?_cons (t : Draft.Term Voc.toNames) (ts : List (Draft.Term Voc.toNames)) :
    Draft.evalList? v (t :: ts) =
      (Draft.Term.eval? v t).bind fun a => (Draft.evalList? v ts).map fun ds => a :: ds := by
  unfold Draft.evalList?
  rw [List.mapM_cons]
  cases Draft.Term.eval? v t <;> [rfl; (cases ts.mapM (Draft.Term.eval? v) <;> rfl)]

/-- A list of terms has a value iff `v` has all their variables. -/
theorem evalList?_eq (ts : List (Draft.Term Voc.toNames)) :
    Draft.evalList? v ts = if (∀ t ∈ ts, t.vars Voc ⊆ v.dom)
      then some (ts.map (Draft.Term.eval Voc fun x => (v x).getD (Classical.arbitrary _))) else none := by
  induction ts with
  | nil => simp [evalList?_nil]
  | cons t ts ih =>
    rw [evalList?_cons, ih]
    unfold Draft.Term.eval?
    by_cases h : t.vars Voc ⊆ v.dom <;> by_cases h' : ∀ t ∈ ts, t.vars Voc ⊆ v.dom <;> simp [h, h']

theorem eval?_app (f : Voc.𝔽) (ts : List (Draft.Term Voc.toNames)) :
    Draft.Term.eval? v (.app f ts) = (Draft.evalList? v ts).map (Voc.fhat f) := by
  rw [evalList?_eq]
  unfold Draft.Term.eval?
  have h : (Draft.Term.app f ts : Draft.Term Voc.toNames).vars Voc ⊆ v.dom ↔ ∀ t ∈ ts, t.vars Voc ⊆ v.dom := by
    rw [Draft.Term.vars]
    exact ⟨fun h t ht x hx => h ⟨t, ht, hx⟩, fun h x ⟨t, ht, hx⟩ => h t ht hx⟩
  by_cases h' : ∀ t ∈ ts, t.vars Voc ⊆ v.dom
  · rw [if_pos (h.2 h'), if_pos h', Draft.Term.eval]; rfl
  · rw [if_neg (fun k => h' (h.1 k)), if_neg h']; rfl
end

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
    ok (if args.val.length = S.ιF f then some (S.fhat f args.val) else none)
  check : ∀ f (args : alloc.vec.Vec V), S.tdom f → I.check funs f args = ok (decide (args.val ∈ S.test f))
  /-- For rows of the right length. -/
  aggregate : ∀ f (rows : alloc.vec.Vec (alloc.vec.Vec V)), S.odom f → (∀ r ∈ rows.val, r.val.length = (S.ι' f).1) →
    Ret (I.aggregate funs f rows) fun out =>
      ∀ r, (∃ r' ∈ out.val, r'.val = r) ↔ r ∈ S.ωhat f (S.ι' f).2 (rows.val.map (·.val) : List (List V))
  /-- The results have as many columns as the operator gives. -/
  width : ∀ f M, S.odom f → ∀ w ∈ S.ωhat f (S.ι' f).2 M, w.length = (S.ι' f).2

mutual
def Term.abs (S : Sem V) : eval.Term V → Draft.Term S.voc.toNames
  | .Var x => .var x
  | .Const c => .const c
  | .App f ts => .app f (Terms.abs S ts)
def Terms.abs (S : Sem V) : eval.Terms V → List (Draft.Term S.voc.toNames)
  | .Nil => []
  | .Cons t ts => Term.abs S t :: Terms.abs S ts
end

mutual
/-- The program may use the functions of the term, and gives them their numbers of arguments. -/
def TermOk (S : Sem V) : eval.Term V → Prop
  | .Var _ => True
  | .Const _ => True
  | .App f ts => S.fdom f ∧ (Terms.abs S ts).length = S.ιF f ∧ TermsOk S ts
def TermsOk (S : Sem V) : eval.Terms V → Prop
  | .Nil => True
  | .Cons t ts => TermOk S t ∧ TermsOk S ts
end

theorem evalList?_length {Voc : Draft.Vocabulary} {v : Draft.Val Voc} {ts : List (Draft.Term Voc.toNames)} {l : List Voc.𝔻}
    (h : Draft.evalList? v ts = some l) : l.length = ts.length := by
  rw [evalList?_eq] at h
  split at h
  · cases h; simp
  · cases h

section
variable (K : coll.Key V) {I : coll.Functions F V} {funs : F} {S : Sem V}
  (hf : Lawful I funs S) (e : Env V)
include hf

mutual
theorem term_spec (t : eval.Term V) (hd : TermOk S t) :
    Ret (eval.term K I funs e t) fun o => o = Draft.Term.eval? (V := S.voc) (envVal e) (Term.abs S t) := by
  cases t with
  | Var x =>
    rw [eval.term]
    refine (env_get_spec K e x).bind ?_
    rintro o rfl
    simp only [Term.abs]
    rw [eval?_var (Voc := S.voc)]
    cases envVal e x with
    | none => exact ret_ok.2 rfl
    | some v => exact rgo (x := v) rfl (ret_ok.2 rfl)
  | Const c =>
    rw [eval.term]
    exact rgo (x := c) rfl (ret_ok.2 (by simp only [Term.abs]; exact (eval?_const (Voc := S.voc) _ c).symm))
  | App f ts =>
    rw [eval.term]
    refine (terms_spec ts (by rw [TermOk] at hd; exact hd.2.2) (alloc.vec.Vec.new V)).bind ?_
    rintro ⟨b, args⟩ hb
    simp only [Term.abs]
    rw [eval?_app (Voc := S.voc)]
    refine rgo_if (fun hbt => ?_) (fun hbf => ?_)
    · subst hbt
      obtain ⟨l, hl, ha⟩ := hb
      rw [hf.call f args (by rw [TermOk] at hd; exact hd.1), hl]
      refine ret_ok.2 ?_
      have : args.val = l := by simpa using ha
      rw [this, if_pos ((evalList?_length (Voc := S.voc) hl).trans (by rw [TermOk] at hd; exact hd.2.1))]; rfl
    · have hbf : b = false := by simpa using hbf
      subst hbf
      have hb : Draft.evalList? (V := S.voc) (envVal e) (Terms.abs S ts) = none := hb
      rw [hb]
      exact ret_ok.2 rfl
termination_by structural t

theorem terms_spec (ts : eval.Terms V) (hd : TermsOk S ts) (out : alloc.vec.Vec V) :
    Ret (eval.terms K I funs e ts out) fun x => match x.1 with
      | true => ∃ l, Draft.evalList? (V := S.voc) (envVal e) (Terms.abs S ts) = some l ∧
          x.2.val = out.val ++ l
      | false => Draft.evalList? (V := S.voc) (envVal e) (Terms.abs S ts) = none := by
  cases ts with
  | Nil =>
    rw [eval.terms]
    exact ret_ok.2 ⟨[], rfl, by simp⟩
  | Cons t ts =>
    rw [eval.terms]
    refine (term_spec t (by rw [TermsOk] at hd; exact hd.1)).bind ?_
    rintro o rfl
    simp only [Terms.abs]
    rw [evalList?_cons (Voc := S.voc)]
    cases ht : Draft.Term.eval? (V := S.voc) (envVal e) (Term.abs S t) with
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
        have hb : Draft.evalList? (V := S.voc) (envVal e) (Terms.abs S ts) = none := hb
        dsimp only
        rw [hb]; rfl
termination_by structural ts
end
end

end EnfflashCore
