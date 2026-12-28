/-
  Evaluating a definition (`evaluate` in `enfflash/core/src/engine.rs`).
-/
import EnfflashCore.EngineAgg

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace EnfflashCore
open Aeneas Aeneas.Std Result ControlFlow
open enfflash_core enfflash_core.eval enfflash_core.table enfflash_core.engine
open Classical

variable {R V F : Type} {S : Sem V}

/-! ### Definitions -/

def defName : engine.Def V → U32
  | .Table p _ _ _ => p
  | .Lagged p _ _ _ _ => p
  | .Let p _ _ => p
  | .Agg p _ _ _ _ _ => p

theorem defined_eq (d : engine.Def V) : engine.defined d = ok (defName d) := by
  cases d <;> rfl

/-- The relations that a definition reads when it is evaluated. -/
def defReads : engine.Def V → Set U32
  | .Table _ _ a r => creads a ∪ {p | ∃ c ∈ r, p ∈ creads c}
  | .Lagged _ _ _ _ c => creads c
  | .Let _ _ c => creads c
  | .Agg _ _ _ _ _ c => creads c

/-- Without guards, a clause must not have variables. -/
def ClauseOk (S : Sem V) (c : eval.Clause V) : Prop :=
  c.guards.val = [] → (Filter.abs S c.filter).fv = ∅

/-- A definition has `n` columns, and its clauses can be evaluated. -/
def DefOk (S : Sem V) (n : ℕ) : engine.Def V → Prop
  | .Table _ cols a r => cols.val.length = n ∧ ClauseOk S a ∧ ∀ c ∈ r, ClauseOk S c
  | .Lagged _ cols _ _ a => cols.val.length = n ∧ ClauseOk S a
  | .Let _ cols c => cols.val.length = n ∧ ClauseOk S c
  | .Agg _ f args groups vars c => groups.val.length + (S.ι' f).2 = n ∧ ClauseOk S c ∧
      BodyOk S vars.val c ∧ OpOk S f args ∧ AggOk S vars.val groups.val args

/-- The clauses of a definition. -/
def defClauses : engine.Def V → List (eval.Clause V)
  | .Table _ _ a none => [a]
  | .Table _ _ a (some r) => [a, r]
  | .Lagged _ _ _ _ c => [c]
  | .Let _ _ c => [c]
  | .Agg _ _ _ _ _ c => [c]

/-- What a table removes and adds. -/
def removals (RI : Draft.Interpretation S.voc) : engine.Def V → Set (List V)
  | .Table _ cols _ (some c) => rowsC RI c cols.val
  | _ => ∅
def additions (RI : Draft.Interpretation S.voc) : engine.Def V → Set (List V)
  | .Table _ cols a _ => rowsC RI a cols.val
  | _ => ∅

/-- The value of a let or an aggregation. -/
def letValue (RI : Draft.Interpretation S.voc) : engine.Def V → Set (List V)
  | .Let _ cols c => rowsC RI c cols.val
  | .Agg _ f args groups _ c => aggC RI f args groups.val c
  | _ => ∅

theorem rowsC_local {RI RI' : Draft.Interpretation S.voc} {c : eval.Clause V} (xs : List U32)
    (h : ∀ p ∈ creads c, RI p = RI' p) : rowsC RI c xs = rowsC RI' c xs := by
  unfold rowsC; rw [clauseSem_local c h]

theorem removals_local {RI RI' : Draft.Interpretation S.voc} (d : engine.Def V)
    (h : ∀ p ∈ defReads d, RI p = RI' p) : removals RI d = removals RI' d := by
  cases d with
  | Table p cols a r =>
    cases r with
    | none => rfl
    | some c => exact rowsC_local _ fun p hp => h p (Or.inr ⟨c, rfl, hp⟩)
  | _ => rfl

theorem additions_local {RI RI' : Draft.Interpretation S.voc} (d : engine.Def V)
    (h : ∀ p ∈ defReads d, RI p = RI' p) : additions RI d = additions RI' d := by
  cases d with
  | Table p cols a r => exact rowsC_local _ fun p hp => h p (Or.inl hp)
  | _ => rfl

theorem letValue_local {RI RI' : Draft.Interpretation S.voc} (d : engine.Def V)
    (h : ∀ p ∈ defReads d, RI p = RI' p) : letValue RI d = letValue RI' d := by
  cases d with
  | Let p cols c => exact rowsC_local _ h
  | Agg p f args groups vars c =>
    show aggC RI f args groups.val c = aggC RI' f args groups.val c
    unfold aggC; rw [clauseSem_local c h]
  | _ => rfl

/-! ### What the table of a definition contains during a time-point -/

/-- A table without window or checkpoint, with the rows `A`. -/
def Plain (cells : R → List V) (t : Table V R) (A : Set (List V)) : Prop :=
  t.window = none ∧ t.journal = none ∧ ∃ s, Tab cells t s s ∧ A = cells '' ↑s.rows

/-- At `τ`, `t` belongs to the definition `d`, whose table in the semantics was `X` at
    the previous time-point. -/
def Held (cells : R → List V) (win : Option (ℕ × Option ℕ)) (τ : ℕ) (X : Set (ℕ × List V)) (d : engine.Def V)
    (t : Table V R) : Prop :=
  match d with
  | .Table _ _ _ _ => t.journal ≠ none ∧ bounds t.window = win ∧
      ∃ s₀ s, Tab cells t s₀ s ∧ Means cells t.window τ s₀ X
  | .Lagged _ _ a b _ => Plain cells t
      {l | ∃ k, (k, l) ∈ X ∧ k ≤ τ ∧ a.val ≤ τ - k ∧ ∀ b' ∈ b, τ - k ≤ b'.val}
  | _ => ∃ A, Plain cells t A

/-- And `t` is as `d` defines it when the relations are `RI`. -/
def Fresh (cells : R → List V) (win : Option (ℕ × Option ℕ)) (τ : ℕ) (X : Set (ℕ × List V))
    (RI : Draft.Interpretation S.voc) (active : Bool) (d : engine.Def V) (t : Table V R) : Prop :=
  match d with
  | .Table _ _ _ _ => t.journal ≠ none ∧ bounds t.window = win ∧
      (∃ s₀ s, Tab cells t s₀ s ∧ Means cells t.window τ s₀ X ∧
        Means cells t.window τ s (updated X τ (removals RI d) (additions RI d))) ∧
      (active = false → removals RI d = ∅ ∧ additions RI d = ∅)
  | .Lagged _ cols a b c => Plain cells t
      {l | ∃ k, (k, l) ∈ X ∧ k ≤ τ ∧ a.val ≤ τ - k ∧ ∀ b' ∈ b, τ - k ≤ b'.val} ∧
      Plain cells t (rowsC RI c cols.val)
  | _ => Plain cells t (letValue RI d)

theorem Fresh.held {cells : R → List V} {win : Option (ℕ × Option ℕ)} {τ : ℕ} {X : Set (ℕ × List V)}
    {RI : Draft.Interpretation S.voc} {active : Bool} {d : engine.Def V} {t : Table V R}
    (h : Fresh cells win τ X RI active d t) : Held cells win τ X d t := by
  cases d with
  | Table => obtain ⟨h₁, h₂, ⟨s₀, s, h₃, h₄, _⟩, _⟩ := h; exact ⟨h₁, h₂, s₀, s, h₃, h₄⟩
  | Lagged => exact h.1
  | Let => exact ⟨_, h⟩
  | Agg => exact ⟨_, h⟩

theorem Fresh.local {cells : R → List V} {win : Option (ℕ × Option ℕ)} {τ : ℕ} {X : Set (ℕ × List V)}
    {RI RI' : Draft.Interpretation S.voc} {active : Bool} {d : engine.Def V} {t : Table V R}
    (hr : ∀ p ∈ defReads d, RI p = RI' p)
    (h : Fresh cells win τ X RI active d t) : Fresh cells win τ X RI' active d t := by
  cases d with
  | Table =>
    unfold Fresh at h ⊢
    rw [← removals_local _ hr, ← additions_local _ hr]; exact h
  | Lagged => exact ⟨h.1, by rw [← rowsC_local _ hr]; exact h.2⟩
  | Let => unfold Fresh at h ⊢; rw [← letValue_local _ hr]; exact h
  | Agg => unfold Fresh at h ⊢; rw [← letValue_local _ hr]; exact h

/-- Taking notice of the changes does not matter. -/
theorem Plain.take {cells : R → List V} {t t' : Table V R} {A : Set (List V)} (h : Plain cells t A)
    (hT : ∀ s₀ s, Tab cells t s₀ s → Tab cells t' s₀ s) (hw : t'.window = t.window)
    (hj : t'.journal = t.journal) : Plain cells t' A := by
  obtain ⟨h₁, h₂, s, h₃, h₄⟩ := h
  exact ⟨hw.trans h₁, hj.trans h₂, s, hT _ _ h₃, h₄⟩

theorem Fresh.take {cells : R → List V} {win : Option (ℕ × Option ℕ)} {τ : ℕ} {X : Set (ℕ × List V)}
    {RI : Draft.Interpretation S.voc} {active : Bool} {d : engine.Def V} {t t' : Table V R}
    (h : Fresh cells win τ X RI active d t)
    (hT : ∀ s₀ s, Tab cells t s₀ s → Tab cells t' s₀ s) (hw : t'.window = t.window)
    (hj : t'.journal = t.journal) : Fresh cells win τ X RI active d t' := by
  cases d with
  | Table =>
    obtain ⟨h₁, h₂, ⟨s₀, s, h₃, h₄, h₅⟩, h₆⟩ := h
    exact ⟨by rw [hj]; exact h₁, by rw [hw]; exact h₂, ⟨s₀, s, hT _ _ h₃, by rw [hw]; exact h₄,
      by rw [hw]; exact h₅⟩, h₆⟩
  | Lagged => exact ⟨Plain.take h.1 hT hw hj, Plain.take h.2 hT hw hj⟩
  | Let => exact Plain.take h hT hw hj
  | Agg => exact Plain.take h hT hw hj

/-! ### Evaluation -/

section
variable (K : coll.Key V) (I : coll.Tuple R V) (J : coll.Functions F V) {cells : R → List V}
  (hR : Rowlike I cells) {funs : F}
include hR

omit hR in
theorem no_window {t t' : Table V R} (h : t.window = none) (hS : SameWindow t.window t'.window) :
    t'.window = none := by
  rw [h] at hS
  cases hw' : t'.window with
  | none => rfl
  | some w => rw [hw'] at hS; exact hS.elim

omit hR in
/-- The checkpoint does not matter if there is none. -/
theorem plain_of_tab {t : Table V R} (hw : t.window = none) (hj : t.journal = none) {s₀ s : State R}
    (h : Tab cells t s₀ s) : Plain cells t (cells '' ↑s.rows) :=
  ⟨hw, hj, s, ⟨h.ok, fun j hj' => absurd (hj.symm.trans hj') (by simp), h.rows, h.obs, h.rows, h.obs⟩, rfl⟩

theorem plain_clear {t : Table V R} {A : Set (List V)} (h : Plain cells t A) :
    Ret (Table.clear K I t) fun t' => Plain cells t' ∅ ∧ Same t t' := by
  obtain ⟨h₁, h₂, s, h₃, _⟩ := h
  refine (tab_clear K I hR h₃ h₁ h₂).mono fun t₁ h₅ => ?_
  obtain ⟨s₁, he, hT, hS⟩ := h₅
  refine ⟨?_, hS⟩
  have := plain_of_tab (no_window h₁ hS.window) (hS.journal.2 h₂) hT
  rw [he] at this; simpa using this

theorem plain_fill {t : Table V R} {A : Set (List V)} (h : Plain cells t A)
    (rows : alloc.vec.Vec R) (hw : ∀ r ∈ rows.val, (cells r).length = t.width.val) :
    Ret (engine.add_all K I t rows) fun t' =>
      Plain cells t' (A ∪ rowSet cells rows.val) ∧ Same t t' := by
  obtain ⟨h₁, h₂, s, hT, h₄⟩ := h
  have hM : Means cells t.window 0 s {x | x.1 = 0 ∧ x.2 ∈ A} := by
    rw [h₁]
    refine ⟨fun x hx => hx.1.le, fun l => ?_⟩
    rw [h₄]
    constructor
    · rintro ⟨r, hr, e⟩; exact ⟨0, rfl, r, hr, e⟩
    · rintro ⟨_, _, r, hr, e⟩; exact ⟨r, hr, e⟩
  refine (add_all_spec K I hR hT rows hw hM).mono ?_
  rintro t₂ ⟨s₂, hT₂, hS₂, hM₂⟩
  have hw₂ := no_window h₁ hS₂.window
  refine ⟨?_, hS₂⟩
  have := plain_of_tab hw₂ (hS₂.journal.2 h₂) hT₂
  convert this using 1
  rw [hw₂] at hM₂
  ext l
  constructor
  · rintro (hl | hl)
    · obtain ⟨r, hr, e⟩ := (hM₂.2 l).2 ⟨0, Or.inl ⟨rfl, hl⟩⟩
      exact ⟨r, hr, e⟩
    · obtain ⟨r, hr, e⟩ := (hM₂.2 l).2 ⟨0, Or.inr ⟨rfl, hl⟩⟩
      exact ⟨r, hr, e⟩
  · rintro ⟨r, hr, e⟩
    obtain ⟨k, hk | hk⟩ := (hM₂.2 l).1 ⟨r, hr, e⟩
    · exact Or.inl hk.2
    · exact Or.inr hk.2

omit hR in
theorem insert_all_spec (KR : coll.Key R) (set : coll.Rows R) (rows : alloc.vec.Vec R) :
    Ret (engine.insert_all KR set rows) fun set' => ∀ r, r ∈ set' ↔ r ∈ set ∨ r ∈ rows.val := by
  unfold engine.insert_all engine.insert_all_loop
  refine Ret.vec_loop rows (fun n (s' : coll.Rows R) => ∀ r, r ∈ s' ↔ r ∈ set ∨ r ∈ rows.val.take n)
    _ ?_ ?_ (by simp)
  · intro s' i h hI
    unfold engine.insert_all_loop.body
    simp only [(lt_len _ i).2 h, if_true]
    refine rgo (index_eq _ i h) ?_
    refine rgo (x := rows.val[i.val]) rfl ?_
    refine rgo (x := (decide (rows.val[i.val] ∉ s'), Insert.insert rows.val[i.val] s')) rfl ?_
    refine (ret_succ i).bind fun j hj => ret_ok.2 ⟨hj, fun r => ?_⟩
    rw [Finset.mem_insert, hI, ← List.take_append_getElem h]
    simp only [List.mem_append, List.mem_singleton]
    tauto
  · intro s' i hI h
    unfold engine.insert_all_loop.body
    simp only [(lt_len _ i).not.2 h, if_false]
    rw [List.take_length] at hI
    exact ret_ok.2 hI

omit hR in
theorem absent_spec (KR : coll.Key R) (rows : alloc.vec.Vec R) (set : coll.Rows R) :
    Ret (engine.absent KR rows set) fun out => ∀ r, r ∈ out.val ↔ r ∈ rows.val ∧ r ∉ set := by
  unfold engine.absent engine.absent_loop
  refine Ret.vec_loop rows (fun n (out : alloc.vec.Vec R) =>
    ∀ r, r ∈ out.val ↔ r ∈ rows.val.take n ∧ r ∉ set) _ ?_ ?_ (by simp)
  · intro out i h hI
    unfold engine.absent_loop.body
    simp only [(lt_len _ i).2 h, if_true]
    refine rgo (index_eq _ i h) ?_
    refine rgo (x := decide (rows.val[i.val] ∈ set)) rfl ?_
    refine Ret.bind (p := fun out' : alloc.vec.Vec R => ∀ r, r ∈ out'.val ↔
        r ∈ out.val ∨ (r = rows.val[i.val] ∧ r ∉ set)) ?_ ?_
    · refine rgo_if (fun hb => ret_ok.2 fun r => ?_) (fun hb => ?_)
      · have : rows.val[i.val] ∈ set := by simpa using hb
        constructor
        · exact Or.inl
        · rintro (h | ⟨rfl, hn⟩)
          · exact h
          · exact absurd this hn
      · refine rgo (x := rows.val[i.val]) rfl ?_
        refine (ret_push out _).mono fun out' ho r => ?_
        have : rows.val[i.val] ∉ set := by simpa using hb
        rw [ho, List.mem_append, List.mem_singleton]
        constructor
        · rintro (h | rfl)
          · exact Or.inl h
          · exact Or.inr ⟨rfl, this⟩
        · rintro (h | ⟨rfl, _⟩)
          · exact Or.inl h
          · exact Or.inr rfl
    · intro out' ho
      refine (ret_succ i).bind fun j hj => ret_ok.2 ⟨hj, fun r => ?_⟩
      rw [ho, hI, ← List.take_append_getElem h]
      simp only [List.mem_append, List.mem_singleton]
      tauto
  · intro out i hI h
    unfold engine.absent_loop.body
    simp only [(lt_len _ i).not.2 h, if_false]
    rw [List.take_length] at hI
    exact ret_ok.2 hI

theorem plain_remove_all {t : Table V R} {A : Set (List V)} (h : Plain cells t A)
    (rows : alloc.vec.Vec R) :
    Ret (engine.remove_all K I t rows) fun t' =>
      Plain cells t' (A \ rowSet cells rows.val) ∧ Same t t' := by
  obtain ⟨h₁, h₂, s, hT, h₄⟩ := h
  have hM : Means cells t.window 0 s {x | x.1 = 0 ∧ x.2 ∈ A} := by
    rw [h₁]
    refine ⟨fun x hx => hx.1.le, fun l => ?_⟩
    rw [h₄]
    constructor
    · rintro ⟨r, hr, e⟩; exact ⟨0, rfl, r, hr, e⟩
    · rintro ⟨_, _, r, hr, e⟩; exact ⟨r, hr, e⟩
  refine (remove_all_spec K I hR hT rows hM).mono ?_
  rintro t₂ ⟨s₂, hT₂, hS₂, hM₂⟩
  have hw₂ := no_window h₁ hS₂.window
  refine ⟨?_, hS₂⟩
  have := plain_of_tab hw₂ (hS₂.journal.2 h₂) hT₂
  convert this using 1
  rw [hw₂] at hM₂
  ext l
  constructor
  · rintro ⟨hl, hn⟩
    obtain ⟨r, hr, e⟩ := (hM₂.2 l).2 ⟨0, ⟨rfl, hl⟩, hn⟩
    exact ⟨r, hr, e⟩
  · rintro ⟨r, hr, e⟩
    obtain ⟨k, hk, hn⟩ := (hM₂.2 l).1 ⟨r, hr, e⟩
    exact ⟨hk.2, hn⟩

/-- `set_rows` makes `rows` the rows of a plain table. -/
theorem plain_set {t : Table V R} {A : Set (List V)} (h : Plain cells t A)
    (rows : alloc.vec.Vec R) (hw : ∀ r ∈ rows.val, (cells r).length = t.width.val) :
    Ret (engine.set_rows K I t rows) fun t' => Plain cells t' (rowSet cells rows.val) ∧ Same t t' := by
  unfold engine.set_rows
  refine rgo (x := (∅ : coll.Rows R)) rfl ?_
  refine (insert_all_spec I.KeyInst ∅ rows).bind fun new hnew => ?_
  obtain ⟨h₁, h₂, s, hT, h₄⟩ := h
  obtain ⟨seen, hok⟩ := hT.ok
  refine (candidates_spec K I hR.rows t hok.toRowsOk _).bind fun v ⟨hv₁, hv₂⟩ => ?_
  refine (absent_spec I.KeyInst v new).bind fun stale hst => ?_
  refine (plain_remove_all K I hR ⟨h₁, h₂, s, hT, h₄⟩ stale).bind ?_
  rintro t₁ ⟨hP₁, hS₁⟩
  refine (plain_fill K I hR hP₁ rows (fun r hr => (hw r hr).trans (by rw [hS₁.width]))).mono ?_
  rintro t₂ ⟨hP₂, hS₂⟩
  refine ⟨?_, hS₁.trans hS₂⟩
  convert hP₂ using 1
  ext l
  constructor
  · exact Or.inr
  · rintro (⟨hl, hn⟩ | hl)
    · rw [h₄] at hl
      obtain ⟨r, hr, rfl⟩ := hl
      have hrv : r ∈ v.val := hv₂ r hr (by
        intro c hc; rw [deref_val] at hc; simp [alloc.vec.Vec.new] at hc)
      by_cases hin : r ∈ new
      · have := ((hnew r).1 hin).resolve_left (by simp)
        exact ⟨r, this, rfl⟩
      · exact absurd ⟨r, (hst r).2 ⟨hrv, hin⟩, rfl⟩ hn
    · exact hl

theorem rowsC_length {RI : Draft.Interpretation S.voc} {c : eval.Clause V} {xs : List U32}
    {l : List V} (h : l ∈ rowsC RI c xs) : l.length = xs.length := by
  obtain ⟨v, _, h⟩ := h
  have := congrArg List.length ((mapM_some _ _ _).1 h)
  simpa using this.symm

theorem aggC_length {RI : Draft.Interpretation S.voc} {f : U32} {args : eval.Terms V}
    {groups : List U32} {c : eval.Clause V} {l : List V} (hw : ∀ M, ∀ w ∈ S.ωhat f (S.ι' f).2 M, w.length = (S.ι' f).2)
    (h : l ∈ aggC RI f args groups c) :
    l.length = groups.length + (S.ι' f).2 := by
  obtain ⟨vb, _, gv, hg, _, M, _, w, hwm, rfl⟩ := h
  have := congrArg List.length ((mapM_some _ _ _).1 hg)
  simp at this
  simp [this, hw M w hwm]

theorem evaluate_spec (hf : Lawful J funs S) {rels : alloc.vec.Vec (Relation V R)}
    {RI : Draft.Interpretation S.voc} (hrels : RelsOk cells rels.val RI) (d : engine.Def V)
    {t : Table V R} (ht : rels.val[(defName d).val]? = some (.Rows t))
    {win : Option (ℕ × Option ℕ)} {τ : ℕ} {X : Set (ℕ × List V)} (hd : DefOk S t.width.val d)
    (hrd : ∀ c ∈ defClauses d, ReadsOk S rels.val rels.val.length c)
    (h : Held cells win τ X d t) (hl : ¬ ∃ p xs a b c, d = .Lagged p xs a b c) :
    Ret (engine.evaluate K I J rels funs d) fun x => ∃ t',
      x.2.val = rels.val.set (defName d).val (.Rows t') ∧ Fresh cells win τ X RI x.1 d t' ∧
      t'.width = t.width ∧ Quiet t t' := by
  have hisr : IsRows rels.val (defName d) := ⟨t, ht⟩
  have hmut : ∀ {p : U32} {x : Table V R × (Table V R → alloc.vec.Vec (Relation V R))},
      p = defName d → (rels.val[p.val]? = some (.Rows x.1) ∧
        ∀ t, (x.2 t).val = rels.val.set p.val (.Rows t)) →
      x.1 = t ∧ ∀ t, (x.2 t).val = rels.val.set (defName d).val (.Rows t) := by
    rintro p x rfl ⟨h₁, h₂⟩
    rw [ht] at h₁
    cases h₁
    exact ⟨rfl, h₂⟩
  cases d with
  | Table p cols a r =>
    obtain ⟨hlen, ha, hr⟩ := hd
    obtain ⟨hj, hb, s₀, s, hT, hM⟩ := h
    unfold engine.evaluate
    refine Ret.bind (p := fun rm : alloc.vec.Vec R => rowSet cells rm.val = removals RI (.Table p cols a r))
      ?_ fun rm hrm => ?_
    · cases r with
      | none => exact ret_ok.2 (by ext x; simp [rowSet, removals])
      | some c => exact rows_of_spec K I J hR hf hrels c (hr c rfl) (hrd c (by simp [defClauses])) cols
    refine (rows_of_spec K I J hR hf hrels a ha (hrd a (by cases r <;> simp [defClauses])) cols).bind fun ad had => ?_
    refine (table_mut_ret rels p hisr).bind fun x hx => ?_
    obtain ⟨t₀, back⟩ := x
    obtain ⟨e, hback⟩ := hmut rfl hx
    have e : t₀ = t := e
    subst e
    refine (tab_restore K I hR hT hj).bind ?_
    rintro t₁ ⟨hT₁, hS₁⟩
    refine (remove_all_spec K I hR hT₁ rm (means_same hS₁.window hM)).bind ?_
    rintro t₂ ⟨s₂, hT₂, hS₂, hM₂⟩
    have hwd : ∀ r ∈ ad.val, (cells r).length = t₂.width.val := by
      intro r hr'
      have : cells r ∈ rowsC RI a cols.val := by rw [← had]; exact ⟨r, hr', rfl⟩
      rw [rowsC_length I hR this, hlen, hS₂.width, hS₁.width]
    refine (add_all_spec K I hR hT₂ ad hwd hM₂).bind ?_
    rintro t₃ ⟨s₃, hT₃, hS₃, hM₃⟩
    have hS := (hS₁.trans hS₂).trans hS₃
    have key : ∀ b : Bool, (b = false → rm.val = [] ∧ ad.val = []) →
        Fresh cells win τ X RI b (.Table p cols a r) t₃ := by
      intro b hb'
      refine ⟨fun h => hj (hS.journal.1 h), (bounds_same hS.window).trans hb,
        ⟨s₀, s₃, hT₃, means_same hS.window hM, ?_⟩, fun hbf => ?_⟩
      · rw [← hrm]
        show Means cells t₃.window τ s₃ (updated X τ _ (rowsC RI a cols.val))
        rw [← had]; exact hM₃
      · obtain ⟨e₁, e₂⟩ := hb' hbf
        rw [← hrm, e₁]
        show _ ∧ rowsC RI a cols.val = ∅
        rw [← had, e₂]
        exact ⟨by ext x; simp [rowSet], by ext x; simp [rowSet]⟩
    refine rgo_if (fun _ => ?_) (fun h0 => ?_)
    · exact ret_ok.2 ⟨t₃, hback t₃, key _ (by simp), hS.width, hS.quiet⟩
    · refine ret_ok.2 ⟨t₃, hback t₃, key _ (fun h1 => ?_), hS.width, hS.quiet⟩
      have h1 := of_decide_eq_false h1
      exact ⟨List.length_eq_zero_iff.1 (by scalar_tac), List.length_eq_zero_iff.1 (by scalar_tac)⟩
  | Lagged p cols a b add => exact absurd ⟨_, _, _, _, _, rfl⟩ hl
  | Let p cols c =>
    obtain ⟨hlen, hc⟩ := hd
    obtain ⟨A, hP⟩ := h
    unfold engine.evaluate
    refine (rows_of_spec K I J hR hf hrels c hc (hrd c (by simp [defClauses])) cols).bind fun rows hrows => ?_
    refine (table_mut_ret rels p hisr).bind fun x hx => ?_
    obtain ⟨t₀, back⟩ := x
    obtain ⟨e, hback⟩ := hmut rfl hx
    have e : t₀ = t := e
    subst e
    have hwd : ∀ r ∈ rows.val, (cells r).length = t₀.width.val := by
      intro r hr'
      have : cells r ∈ rowsC RI c cols.val := by rw [← hrows]; exact ⟨r, hr', rfl⟩
      rw [rowsC_length I hR this, hlen]
    refine (plain_set K I hR hP rows hwd).bind ?_
    rintro t₂ ⟨hP₂, hS⟩
    refine ret_ok.2 ⟨t₂, hback t₂, ?_, hS.width, hS.quiet⟩
    rw [hrows] at hP₂
    exact hP₂
  | Agg p f args groups vars c =>
    obtain ⟨hlen, hc, hb, hargs, hag⟩ := hd
    obtain ⟨A, hP⟩ := h
    unfold engine.evaluate
    refine (aggregate_spec K I J hR hf hrels f args hargs groups vars c hc hb (hrd c (by simp [defClauses])) hag).bind
      fun rows hrows => ?_
    refine (table_mut_ret rels p hisr).bind fun x hx => ?_
    obtain ⟨t₀, back⟩ := x
    obtain ⟨e, hback⟩ := hmut rfl hx
    have e : t₀ = t := e
    subst e
    have hwd : ∀ r ∈ rows.val, (cells r).length = t₀.width.val := by
      intro r hr'
      have : cells r ∈ aggC RI f args groups.val c := by rw [← hrows]; exact ⟨r, hr', rfl⟩
      rw [aggC_length I hR (fun M => hf.width f M hargs.2) this, hlen]
    refine (plain_set K I hR hP rows hwd).bind ?_
    rintro t₂ ⟨hP₂, hS⟩
    refine ret_ok.2 ⟨t₂, hback t₂, ?_, hS.width, hS.quiet⟩
    rw [hrows] at hP₂
    exact hP₂

end

end EnfflashCore
