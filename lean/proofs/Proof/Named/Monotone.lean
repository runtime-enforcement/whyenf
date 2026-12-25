/-
  **With other functions the engine does the same, unless a call goes wrong.** `Le r m m'`: `m` does what `m'` does,
  or goes wrong (`Rel.Bad`: it fails with an error that the functions may give, or runs forever). `FunsLe r I J` says
  this of the calls of `I` and `J`; then it holds for each of the translated definitions that take the functions as an
  argument, up to `react`, `act` and `step`. The engine never looks at a failure, so each proof goes through both
  bodies in step (`le_go`); recursive functions by `mutual_fixpoint_induct`, loops by `Le.loop`.
-/
import EnfflashCore.Eval

namespace EnfflashVerified.HostMono
open EnfflashCore Aeneas Aeneas.Std Result ControlFlow enfflash_core Lean.Order Aeneas.Data.Coinductive

unseal Result in
/-- A property that holds of the program that runs forever holds of the limit of a chain if it holds of its members. -/
theorem flat_admissible {α : Type u} {P : Result α → Prop} (h : P Result.div) : admissible P := by
  intro c hc hP
  show P (CCPO.csup hc)
  generalize hm : CCPO.csup hc = m
  induction m using ITree.cases with
  | ret r => exact hP _ (ITree.csup_ret_mem hc hm)
  | div => exact h
  | vis i k =>
    obtain ⟨k', hk⟩ := ITree.csup_vis_mem hc hm
    have : k' = k := funext fun x => PEmpty.elim (by cases i; exact x)
    exact this ▸ hP _ hk

/-- What may happen when the calls of functions go wrong: a failure with an error of `errs`, and if `forever`, any run
    without end. `left` is for the proofs of recursive functions, by induction on one of the two programs. -/
structure Rel where
  errs : Set Error
  forever : Prop
  left : Bool

/-- `m` goes wrong. -/
def Rel.Bad (r : Rel) {α : Type u} (m : Result α) : Prop := (∃ e ∈ r.errs, m = fail e) ∨ (r.forever ∧ m = Result.div)

/-- `m` and `m'` are the same, or `m` goes wrong (or, by `left`, `m` or `m'` runs forever). -/
def Le (r : Rel) {α : Type u} (m m' : Result α) : Prop :=
  (if r.left then m = Result.div else m' = Result.div) ∨ m = m' ∨ r.Bad m

unseal Result in
theorem res_cases {α : Type u} (m : Result α) : (∃ a, m = ok a) ∨ (∃ e, m = fail e) ∨ m = Result.div := by
  induction m using ITree.cases with
  | ret r => exact .inl ⟨r, rfl⟩
  | div => exact .inr (.inr rfl)
  | vis i k =>
    obtain ⟨e⟩ := i
    refine .inr (.inl ⟨e, ?_⟩)
    rw [Result.fail_eq_vis]
    unfold Result.vis
    congr 1; funext x; exact PEmpty.elim x

namespace Le
variable {r : Rel}
theorem bad {α : Type u} {m m' : Result α} (h : r.Bad m) : Le r m m' := .inr (.inr h)
theorem refl {α : Type u} (m : Result α) : Le r m m := .inr (.inl rfl)
theorem bind {α : Type u} {β : Type v} {m m' : Result α} {f g : α → Result β} (h : Le r m m')
    (hf : ∀ a, Le r (f a) (g a)) : Le r (Std.bind m f) (Std.bind m' g) := by
  rcases h with h | rfl | ⟨e, he, rfl⟩ | ⟨h, rfl⟩
  · refine .inl ?_
    split_ifs at h ⊢ <;> rw [h, Std.bind_div]
  · rcases res_cases m with ⟨a, rfl⟩ | ⟨e, rfl⟩ | rfl
    · rw [Std.bind_ok, Std.bind_ok]; exact hf a
    · rw [Std.bind_fail, Std.bind_fail]; exact refl _
    · rw [Std.bind_div, Std.bind_div]; exact refl _
  · exact bad (.inl ⟨e, he, Std.bind_fail _ _⟩)
  · exact bad (.inr ⟨h, Std.bind_div _⟩)
theorem adm {α : Type u} (hr : r.left = true) (m' : Result α) : admissible fun m : Result α => Le r m m' :=
  flat_admissible (.inl (by rw [if_pos hr]))
theorem adm' {α : Type u} (hr : r.left = false) (m : Result α) : admissible fun m' : Result α => Le r m m' :=
  flat_admissible (.inl (by rw [if_neg (by simp [hr])]))
theorem ite {α : Type u} {c : Prop} [Decidable c] {a a' b b' : Result α} (h : Le r a a') (h' : Le r b b') :
    Le r (if c then a else b) (if c then a' else b') := by
  by_cases hc : c
  · rw [if_pos hc, if_pos hc]; exact h
  · rw [if_neg hc, if_neg hc]; exact h'
theorem loop {α : Type u} {β : Type v} {b c : α → Result (ControlFlow α β)} (h : ∀ x, Le r (b x) (c x)) (x : α) :
    Le r (Std.loop b x) (Std.loop c x) := by
  cases hr : r.left with
  | true =>
    refine loop.fixpoint_induct b (fun l => ∀ x, Le r (l x) (Std.loop c x)) ?_ ?_ x
    · exact admissible_pi _ fun a => admissible_apply (fun _ m => Le r m _) a (adm hr _)
    · intro l hl x
      rw [Std.loop.eq_1 c x]
      refine bind (h x) fun a => ?_
      cases a with
      | cont x => exact hl x
      | done y => exact refl _
  | false =>
    refine loop.fixpoint_induct c (fun l => ∀ x, Le r (Std.loop b x) (l x)) ?_ ?_ x
    · exact admissible_pi _ fun a => admissible_apply (fun _ m => Le r _ m) a (adm' hr _)
    · intro l hl x
      rw [Std.loop.eq_1 b x]
      refine bind (h x) fun a => ?_
      cases a with
      | cont x => exact hl x
      | done y => exact refl _
/-- When every way not to return is wrong: if `m` returns, `m'` returns the same. -/
theorem eq_ok {α : Type u} {m m' : Result α} (h : Le ⟨Set.univ, True, true⟩ m m') {a : α} (ha : m = ok a) : m' = ok a := by
  subst ha
  rcases h with h | h | ⟨e, -, h⟩ | ⟨-, h⟩
  · simp at h
  · exact h.symm
  · simp at h
  · simp at h
theorem of {α : Type u} {m m' : Result α} (h : ∀ a, m = ok a → m' = ok a) : Le ⟨Set.univ, True, true⟩ m m' := by
  rcases res_cases m with ⟨a, rfl⟩ | ⟨e, rfl⟩ | rfl
  · rw [h a rfl]; exact refl _
  · exact bad (.inl ⟨e, trivial, rfl⟩)
  · exact bad (.inr ⟨trivial, rfl⟩)
/-- If `m'` ends, `m` is the same or goes wrong. -/
theorem same {α : Type u} {m m' : Result α} (h : Le r m m') (hr : r.left = false) (hd : m' ≠ Result.div) :
    m = m' ∨ r.Bad m := by
  rcases h with h | h
  · rw [if_neg (by simp [hr])] at h; exact absurd h hd
  · exact h
attribute [irreducible] Le
end Le

/-- The functions of `I` do what those of `J` do, or go wrong. -/
structure FunsLe (r : Rel) {F V : Type} (I J : coll.Functions F V) (funs : F) : Prop where
  call : ∀ f a, Le r (I.call funs f a) (J.call funs f a)
  check : ∀ f a, Le r (I.check funs f a) (J.check funs f a)
  aggregate : ∀ f a, Le r (I.aggregate funs f a) (J.aggregate funs f a)

/-- Goes through both programs in step; the terms are the lemmas for the calls. -/
syntax "le_go" "[" term,* "]" : tactic
macro_rules
  | `(tactic| le_go [$hs,*]) => `(tactic|
    repeat' first
      | with_reducible exact Le.refl _
      $[| with_reducible apply $hs]*
      | with_reducible apply_assumption
      | (with_reducible refine Le.bind ?_ (fun _ => ?_))
      | (with_reducible refine Le.loop (fun _ => ?_) _)
      | with_reducible refine Le.ite ?_ ?_
      | dsimp only [Aeneas.Std.uncurry]
      | split)

variable {r : Rel} {F V R : Type} {I J : coll.Functions F V} {funs : F} (K : coll.Key V) (T : coll.Tuple R V)

/-- Admissible, for a function of any number of arguments. -/
theorem adm₁ (hr : r.left = true) {α β : Type} (m : α → Result β) : admissible fun g : α → Result β => ∀ a, Le r (g a) (m a) :=
  admissible_pi _ fun a => admissible_apply (fun _ x => Le r x _) a (Le.adm hr _)
theorem adm₂ (hr : r.left = true) {α α' β : Type} (m : α → α' → Result β) : admissible fun g : α → α' → Result β => ∀ a b, Le r (g a b) (m a b) :=
  admissible_pi _ fun a => admissible_apply (fun _ (g : α' → Result β) => ∀ b, Le r (g b) (m a b)) a (adm₁ hr _)
theorem adm₃ (hr : r.left = true) {α α' α'' β : Type} (m : α → α' → α'' → Result β) :
    admissible fun g : α → α' → α'' → Result β => ∀ a b c, Le r (g a b c) (m a b c) :=
  admissible_pi _ fun a => admissible_apply (fun _ (g : α' → α'' → Result β) => ∀ b c, Le r (g b c) (m a b c)) a (adm₂ hr _)
theorem adm₄ (hr : r.left = true) {α α' α'' α₃ β : Type} (m : α → α' → α'' → α₃ → Result β) :
    admissible fun g : α → α' → α'' → α₃ → Result β => ∀ a b c d, Le r (g a b c d) (m a b c d) :=
  admissible_pi _ fun a => admissible_apply (fun _ (g : α' → α'' → α₃ → Result β) => ∀ b c d, Le r (g b c d) (m a b c d)) a (adm₃ hr _)
/-- The same for the other program. -/
theorem adm₁' (hr : r.left = false) {α β : Type} (m : α → Result β) : admissible fun g : α → Result β => ∀ a, Le r (m a) (g a) :=
  admissible_pi _ fun a => admissible_apply (fun _ x => Le r _ x) a (Le.adm' hr _)
theorem adm₂' (hr : r.left = false) {α α' β : Type} (m : α → α' → Result β) : admissible fun g : α → α' → Result β => ∀ a b, Le r (m a b) (g a b) :=
  admissible_pi _ fun a => admissible_apply (fun _ (g : α' → Result β) => ∀ b, Le r (m a b) (g b)) a (adm₁' hr _)
theorem adm₃' (hr : r.left = false) {α α' α'' β : Type} (m : α → α' → α'' → Result β) :
    admissible fun g : α → α' → α'' → Result β => ∀ a b c, Le r (m a b c) (g a b c) :=
  admissible_pi _ fun a => admissible_apply (fun _ (g : α' → α'' → Result β) => ∀ b c, Le r (m a b c) (g b c)) a (adm₂' hr _)
theorem adm₄' (hr : r.left = false) {α α' α'' α₃ β : Type} (m : α → α' → α'' → α₃ → Result β) :
    admissible fun g : α → α' → α'' → α₃ → Result β => ∀ a b c d, Le r (m a b c d) (g a b c d) :=
  admissible_pi _ fun a => admissible_apply (fun _ (g : α' → α'' → α₃ → Result β) => ∀ b c d, Le r (m a b c d) (g b c d)) a (adm₃' hr _)

theorem term_le (h : FunsLe r I J funs) :
    (∀ e t, Le r (eval.term K I funs e t) (eval.term K J funs e t)) ∧
    (∀ e ts o, Le r (eval.terms K I funs e ts o) (eval.terms K J funs e ts o)) := by
  have key : ∀ e, (∀ t, Le r (eval.term K I funs e t) (eval.term K J funs e t)) ∧
      (∀ ts o, Le r (eval.terms K I funs e ts o) (eval.terms K J funs e ts o)) := by
    intro e
    cases hr : r.left with
    | true =>
      refine eval.term.mutual_fixpoint_induct K I funs e
        (motive_1 := fun g => ∀ t, Le r (g t) (eval.term K J funs e t))
        (motive_2 := fun g => ∀ ts o, Le r (g ts o) (eval.terms K J funs e ts o)) (adm₁ hr _) (adm₂ hr _) ?_ ?_
      · intro tms h2 t; rw [eval.term.eq_def]; dsimp only; cases t <;> dsimp only <;> le_go [h.call]
      · intro tm tms h1 h2 ts o; rw [eval.terms.eq_def]; dsimp only; cases ts <;> dsimp only <;> le_go [h.call]
    | false =>
      refine eval.term.mutual_fixpoint_induct K J funs e
        (motive_1 := fun g => ∀ t, Le r (eval.term K I funs e t) (g t))
        (motive_2 := fun g => ∀ ts o, Le r (eval.terms K I funs e ts o) (g ts o)) (adm₁' hr _) (adm₂' hr _) ?_ ?_
      · intro tms h2 t; rw [eval.term.eq_def]; dsimp only; cases t <;> dsimp only <;> le_go [h.call]
      · intro tm tms h1 h2 ts o; rw [eval.terms.eq_def]; dsimp only; cases ts <;> dsimp only <;> le_go [h.call]
  exact ⟨fun e => (key e).1, fun e => (key e).2⟩

theorem holds_le (h : FunsLe r I J funs) (rels : alloc.vec.Vec (eval.Relation V R)) :
    (∀ e f, Le r (eval.holds K T I rels funs e f) (eval.holds K T J rels funs e f)) ∧
    (∀ p x, Le r (eval.contains K T I rels funs p x) (eval.contains K T J rels funs p x)) ∧
    (∀ e c, Le r (eval.satisfiable K T I rels funs e c) (eval.satisfiable K T J rels funs e c)) ∧
    (∀ e v f i, Le r (eval.satisfiable_loop K T I rels funs e v f i) (eval.satisfiable_loop K T J rels funs e v f i)) ∧
    (∀ e v f i, Le r (eval.satisfiable_loop.body K T I rels funs e v f i) (eval.satisfiable_loop.body K T J rels funs e v f i)) ∧
    (∀ es f, Le r (eval.any_holds K T I rels funs es f) (eval.any_holds K T J rels funs es f)) ∧
    (∀ es f i, Le r (eval.any_holds_loop K T I rels funs es f i) (eval.any_holds_loop K T J rels funs es f i)) ∧
    (∀ es f i, Le r (eval.any_holds_loop.body K T I rels funs es f i) (eval.any_holds_loop.body K T J rels funs es f i)) := by
  have ht := (term_le K h).2
  cases hr : r.left with
  | true =>
    refine eval.holds.mutual_fixpoint_induct K T I rels funs
      (motive_1 := fun g => ∀ e f, Le r (g e f) (eval.holds K T J rels funs e f))
      (motive_2 := fun g => ∀ p x, Le r (g p x) (eval.contains K T J rels funs p x))
      (motive_3 := fun g => ∀ e c, Le r (g e c) (eval.satisfiable K T J rels funs e c))
      (motive_4 := fun g => ∀ e v f i, Le r (g e v f i) (eval.satisfiable_loop K T J rels funs e v f i))
      (motive_5 := fun g => ∀ e v f i, Le r (g e v f i) (eval.satisfiable_loop.body K T J rels funs e v f i))
      (motive_6 := fun g => ∀ es f, Le r (g es f) (eval.any_holds K T J rels funs es f))
      (motive_7 := fun g => ∀ es f i, Le r (g es f i) (eval.any_holds_loop K T J rels funs es f i))
      (motive_8 := fun g => ∀ es f i, Le r (g es f i) (eval.any_holds_loop.body K T J rels funs es f i))
      (adm₂ hr _) (adm₂ hr _) (adm₂ hr _) (adm₄ hr _) (adm₄ hr _) (adm₂ hr _) (adm₃ hr _) (adm₃ hr _) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intros; rw [eval.holds.eq_def]; le_go [ht]
    · intros; rw [eval.contains.eq_def]; le_go [h.check]
    · intro hol sl h1 h2 e c
      rw [eval.satisfiable.eq_def]
      dsimp only
      by_cases hi : alloc.vec.Vec.len c.guards = 0#usize
      · rw [if_pos hi, if_pos hi]; exact h1 _ _
      · rw [if_neg hi, if_neg hi]
        refine Le.bind (Le.refl _) fun b => ?_
        cases b
        · exact Le.refl _
        · exact h2 _ _ _ _
    · intros; rw [eval.satisfiable_loop.eq_def]; le_go [ht]
    · intros; rw [eval.satisfiable_loop.body.eq_def]; le_go [ht]
    · intros; rw [eval.any_holds.eq_def]; le_go [ht]
    · intros; rw [eval.any_holds_loop.eq_def]; le_go [ht]
    · intros; rw [eval.any_holds_loop.body.eq_def]; le_go [ht]
  | false =>
    refine eval.holds.mutual_fixpoint_induct K T J rels funs
      (motive_1 := fun g => ∀ e f, Le r (eval.holds K T I rels funs e f) (g e f))
      (motive_2 := fun g => ∀ p x, Le r (eval.contains K T I rels funs p x) (g p x))
      (motive_3 := fun g => ∀ e c, Le r (eval.satisfiable K T I rels funs e c) (g e c))
      (motive_4 := fun g => ∀ e v f i, Le r (eval.satisfiable_loop K T I rels funs e v f i) (g e v f i))
      (motive_5 := fun g => ∀ e v f i, Le r (eval.satisfiable_loop.body K T I rels funs e v f i) (g e v f i))
      (motive_6 := fun g => ∀ es f, Le r (eval.any_holds K T I rels funs es f) (g es f))
      (motive_7 := fun g => ∀ es f i, Le r (eval.any_holds_loop K T I rels funs es f i) (g es f i))
      (motive_8 := fun g => ∀ es f i, Le r (eval.any_holds_loop.body K T I rels funs es f i) (g es f i))
      (adm₂' hr _) (adm₂' hr _) (adm₂' hr _) (adm₄' hr _) (adm₄' hr _) (adm₂' hr _) (adm₃' hr _) (adm₃' hr _) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intros; rw [eval.holds.eq_def]; le_go [ht]
    · intros; rw [eval.contains.eq_def]; le_go [h.check]
    · intro hol sl h1 h2 e c
      rw [eval.satisfiable.eq_def]
      dsimp only
      by_cases hi : alloc.vec.Vec.len c.guards = 0#usize
      · rw [if_pos hi, if_pos hi]; exact h1 _ _
      · rw [if_neg hi, if_neg hi]
        refine Le.bind (Le.refl _) fun b => ?_
        cases b
        · exact Le.refl _
        · exact h2 _ _ _ _
    · intros; rw [eval.satisfiable_loop.eq_def]; le_go [ht]
    · intros; rw [eval.satisfiable_loop.body.eq_def]; le_go [ht]
    · intros; rw [eval.any_holds.eq_def]; le_go [ht]
    · intros; rw [eval.any_holds_loop.eq_def]; le_go [ht]
    · intros; rw [eval.any_holds_loop.body.eq_def]; le_go [ht]

theorem eval_clause_loop0_loop0_body_le (h : FunsLe r I J funs) (rels : alloc.vec.Vec (eval.Relation V R)) (f : eval.Filter V) (envs : alloc.vec.Vec (eval.Env V)) (out : alloc.vec.Vec (eval.Env V)) (j : Std.Usize) :
    Le r (eval.clause_loop0_loop0.body K T I rels funs f envs out j)
      (eval.clause_loop0_loop0.body K T J rels funs f envs out j) := by
  unfold eval.clause_loop0_loop0.body
  le_go [(holds_le K T h _).1]

theorem eval_clause_loop0_loop0_le (h : FunsLe r I J funs) (rels : alloc.vec.Vec (eval.Relation V R)) (f : eval.Filter V) (out : alloc.vec.Vec (eval.Env V)) (envs : alloc.vec.Vec (eval.Env V)) (j : Std.Usize) :
    Le r (eval.clause_loop0_loop0 K T I rels funs f out envs j)
      (eval.clause_loop0_loop0 K T J rels funs f out envs j) := by
  unfold eval.clause_loop0_loop0
  le_go [(eval_clause_loop0_loop0_body_le K T h)]

theorem eval_clause_loop0_body_le (h : FunsLe r I J funs) (rels : alloc.vec.Vec (eval.Relation V R)) (v : alloc.vec.Vec (alloc.vec.Vec (eval.Atom V))) (f : eval.Filter V) (out : alloc.vec.Vec (eval.Env V)) (i : Std.Usize) :
    Le r (eval.clause_loop0.body K T I rels funs v f out i)
      (eval.clause_loop0.body K T J rels funs v f out i) := by
  unfold eval.clause_loop0.body
  le_go [(eval_clause_loop0_loop0_le K T h)]

theorem eval_clause_loop0_le (h : FunsLe r I J funs) (rels : alloc.vec.Vec (eval.Relation V R)) (v : alloc.vec.Vec (alloc.vec.Vec (eval.Atom V))) (f : eval.Filter V) (out : alloc.vec.Vec (eval.Env V)) (i : Std.Usize) :
    Le r (eval.clause_loop0 K T I rels funs v f out i)
      (eval.clause_loop0 K T J rels funs v f out i) := by
  unfold eval.clause_loop0
  le_go [(eval_clause_loop0_body_le K T h)]

theorem eval_clause_le (h : FunsLe r I J funs) (rels : alloc.vec.Vec (eval.Relation V R)) (c : eval.Clause V) :
    Le r (eval.clause K T I rels funs c)
      (eval.clause K T J rels funs c) := by
  unfold eval.clause
  le_go [(holds_le K T h _).1, (eval_clause_loop0_le K T h)]

theorem engine_rows_of_le (h : FunsLe r I J funs) (rels : alloc.vec.Vec (eval.Relation V R)) (c : eval.Clause V) (xs : alloc.vec.Vec Std.U32) :
    Le r (engine.rows_of K T I rels funs c xs)
      (engine.rows_of K T J rels funs c xs) := by
  unfold engine.rows_of
  le_go [(eval_clause_le K T h)]

theorem engine_group_results_loop_body_le (h : FunsLe r I J funs) (args : eval.Terms V) (cols : alloc.vec.Vec Std.U32) (members : alloc.vec.Vec R) (vals : alloc.vec.Vec (alloc.vec.Vec V)) (i : Std.Usize) :
    Le r (engine.group_results_loop.body K T I funs args cols members vals i)
      (engine.group_results_loop.body K T J funs args cols members vals i) := by
  unfold engine.group_results_loop.body
  le_go [(term_le K h).2]

theorem engine_group_results_loop_le (h : FunsLe r I J funs) (args : eval.Terms V) (cols : alloc.vec.Vec Std.U32) (members : alloc.vec.Vec R) (vals : alloc.vec.Vec (alloc.vec.Vec V)) (i : Std.Usize) :
    Le r (engine.group_results_loop K T I funs args cols members vals i)
      (engine.group_results_loop K T J funs args cols members vals i) := by
  unfold engine.group_results_loop
  le_go [(engine_group_results_loop_body_le K T h)]

theorem engine_group_results_le (h : FunsLe r I J funs) (f : Std.U32) (args : eval.Terms V) (cols : alloc.vec.Vec Std.U32) (key : R) (rows : coll.Rows R) :
    Le r (engine.group_results K T I funs f args cols key rows)
      (engine.group_results K T J funs f args cols key rows) := by
  unfold engine.group_results
  le_go [(engine_group_results_loop_le K T h), h.aggregate]

theorem engine_regroup_le (h : FunsLe r I J funs) (rels : alloc.vec.Vec (eval.Relation V R)) (p : Std.U32) (f : Std.U32) (args : eval.Terms V) (l : engine.Live R) (key : R) :
    Le r (engine.regroup K T I rels funs p f args l key)
      (engine.regroup K T J rels funs p f args l key) := by
  unfold engine.regroup
  le_go [(engine_group_results_le K T h)]

theorem engine_update_live_loop2_body_le (h : FunsLe r I J funs) (p : Std.U32) (f : Std.U32) (args : eval.Terms V) (keys : alloc.vec.Vec R) (rels : alloc.vec.Vec (eval.Relation V R)) (l : engine.Live R) (k : Std.Usize) :
    Le r (engine.update_live_loop2.body K T I funs p f args keys rels l k)
      (engine.update_live_loop2.body K T J funs p f args keys rels l k) := by
  unfold engine.update_live_loop2.body
  le_go [(engine_regroup_le K T h)]

theorem engine_update_live_loop2_le (h : FunsLe r I J funs) (rels : alloc.vec.Vec (eval.Relation V R)) (l : engine.Live R) (p : Std.U32) (f : Std.U32) (args : eval.Terms V) (keys : alloc.vec.Vec R) (k : Std.Usize) :
    Le r (engine.update_live_loop2 K T I rels funs l p f args keys k)
      (engine.update_live_loop2 K T J rels funs l p f args keys k) := by
  unfold engine.update_live_loop2
  le_go [(engine_update_live_loop2_body_le K T h)]

theorem engine_update_live_le (h : FunsLe r I J funs) (rels : alloc.vec.Vec (eval.Relation V R)) (d : engine.Def V) (l : engine.Live R) :
    Le r (engine.update_live K T I rels funs d l)
      (engine.update_live K T J rels funs d l) := by
  unfold engine.update_live
  le_go [(engine_update_live_loop2_le K T h)]

theorem engine_group_le (h : FunsLe r I J funs) (by_group : coll.Groups R (alloc.vec.Vec V)) (row : R) (args : eval.Terms V) (groups : alloc.vec.Vec Std.U32) (vars : alloc.vec.Vec Std.U32) :
    Le r (engine.group K T I by_group funs row args groups vars)
      (engine.group K T J by_group funs row args groups vars) := by
  unfold engine.group
  le_go [(term_le K h).2]

theorem engine_aggregate_loop0_body_le (h : FunsLe r I J funs) (args : eval.Terms V) (groups : alloc.vec.Vec Std.U32) (vars : alloc.vec.Vec Std.U32) (all : alloc.vec.Vec R) (seen : coll.Rows R) (by_group : coll.Groups R (alloc.vec.Vec V)) (i : Std.Usize) :
    Le r (engine.aggregate_loop0.body K T I funs args groups vars all seen by_group i)
      (engine.aggregate_loop0.body K T J funs args groups vars all seen by_group i) := by
  unfold engine.aggregate_loop0.body
  le_go [(engine_group_le K T h)]

theorem engine_aggregate_loop0_le (h : FunsLe r I J funs) (args : eval.Terms V) (groups : alloc.vec.Vec Std.U32) (vars : alloc.vec.Vec Std.U32) (all : alloc.vec.Vec R) (seen : coll.Rows R) (by_group : coll.Groups R (alloc.vec.Vec V)) (i : Std.Usize) :
    Le r (engine.aggregate_loop0 K T I funs args groups vars all seen by_group i)
      (engine.aggregate_loop0 K T J funs args groups vars all seen by_group i) := by
  unfold engine.aggregate_loop0
  le_go [(engine_aggregate_loop0_body_le K T h)]

theorem engine_aggregate_loop1_body_le (h : FunsLe r I J funs) (f : Std.U32) (by_group : coll.Groups R (alloc.vec.Vec V)) (out : alloc.vec.Vec R) :
    Le r (engine.aggregate_loop1.body K T I funs f by_group out)
      (engine.aggregate_loop1.body K T J funs f by_group out) := by
  unfold engine.aggregate_loop1.body
  le_go [h.aggregate]

theorem engine_aggregate_loop1_le (h : FunsLe r I J funs) (by_group : coll.Groups R (alloc.vec.Vec V)) (f : Std.U32) (out : alloc.vec.Vec R) :
    Le r (engine.aggregate_loop1 K T I by_group funs f out)
      (engine.aggregate_loop1 K T J by_group funs f out) := by
  unfold engine.aggregate_loop1
  le_go [(engine_aggregate_loop1_body_le K T h)]

theorem engine_aggregate_le (h : FunsLe r I J funs) (rels : alloc.vec.Vec (eval.Relation V R)) (f : Std.U32) (args : eval.Terms V) (groups : alloc.vec.Vec Std.U32) (vars : alloc.vec.Vec Std.U32) (body : eval.Clause V) :
    Le r (engine.aggregate K T I rels funs f args groups vars body)
      (engine.aggregate K T J rels funs f args groups vars body) := by
  unfold engine.aggregate
  le_go [(engine_rows_of_le K T h), (engine_aggregate_loop0_le K T h), (engine_aggregate_loop1_le K T h)]

theorem engine_evaluate_le (h : FunsLe r I J funs) (rels : alloc.vec.Vec (eval.Relation V R)) (d : engine.Def V) :
    Le r (engine.evaluate K T I rels funs d)
      (engine.evaluate K T J rels funs d) := by
  unfold engine.evaluate
  le_go [(engine_rows_of_le K T h), (engine_aggregate_le K T h)]

theorem engine_excused_loop_body_le (h : FunsLe r I J funs) (rels : alloc.vec.Vec (eval.Relation V R)) (env : eval.Env V) (clauses : alloc.vec.Vec (eval.Clause V)) (i : Std.Usize) :
    Le r (engine.excused_loop.body K T I rels funs env clauses i)
      (engine.excused_loop.body K T J rels funs env clauses i) := by
  unfold engine.excused_loop.body
  le_go [(holds_le K T h _).2.2.1]

theorem engine_excused_loop_le (h : FunsLe r I J funs) (rels : alloc.vec.Vec (eval.Relation V R)) (env : eval.Env V) (clauses : alloc.vec.Vec (eval.Clause V)) (i : Std.Usize) :
    Le r (engine.excused_loop K T I rels funs env clauses i)
      (engine.excused_loop K T J rels funs env clauses i) := by
  unfold engine.excused_loop
  le_go [(engine_excused_loop_body_le K T h)]

theorem engine_excused_le (h : FunsLe r I J funs) (rels : alloc.vec.Vec (eval.Relation V R)) (env : eval.Env V) (clauses : alloc.vec.Vec (eval.Clause V)) :
    Le r (engine.excused K T I rels funs env clauses)
      (engine.excused K T J rels funs env clauses) := by
  unfold engine.excused
  le_go [(engine_excused_loop_le K T h)]

theorem engine_Engine_refresh_one_le (h : FunsLe r I J funs) (self : engine.Engine V R) (prog : engine.Program V) (i : Std.Usize) :
    Le r (engine.Engine.refresh_one K T I self prog funs i)
      (engine.Engine.refresh_one K T J self prog funs i) := by
  unfold engine.Engine.refresh_one
  le_go [(engine_update_live_le K T h), (engine_evaluate_le K T h)]

theorem engine_Engine_refresh_loop_body_le (h : FunsLe r I J funs) (prog : engine.Program V) (self : engine.Engine V R) (i : Std.Usize) :
    Le r (engine.Engine.refresh_loop.body K T I prog funs self i)
      (engine.Engine.refresh_loop.body K T J prog funs self i) := by
  unfold engine.Engine.refresh_loop.body
  le_go [(engine_Engine_refresh_one_le K T h)]

theorem engine_Engine_refresh_loop_le (h : FunsLe r I J funs) (self : engine.Engine V R) (prog : engine.Program V) (i : Std.Usize) :
    Le r (engine.Engine.refresh_loop K T I self prog funs i)
      (engine.Engine.refresh_loop K T J self prog funs i) := by
  unfold engine.Engine.refresh_loop
  le_go [(engine_Engine_refresh_loop_body_le K T h)]

theorem engine_Engine_refresh_le (h : FunsLe r I J funs) (self : engine.Engine V R) (prog : engine.Program V) :
    Le r (engine.Engine.refresh K T I self prog funs)
      (engine.Engine.refresh K T J self prog funs) := by
  unfold engine.Engine.refresh
  le_go [(engine_Engine_refresh_loop_le K T h)]

theorem engine_Engine_apply_for_le (h : FunsLe r I J funs) (self : engine.Engine V R) (prog : engine.Program V) (now : Std.U64) (rule : engine.Rule V) (env : eval.Env V) :
    Le r (engine.Engine.apply_for K T I self prog funs now rule env)
      (engine.Engine.apply_for K T J self prog funs now rule env) := by
  unfold engine.Engine.apply_for
  le_go [(term_le K h).2]

theorem engine_Engine_apply_loop_body_le (h : FunsLe r I J funs) (prog : engine.Program V) (now : Std.U64) (b : Bool) (i : Std.U32) (t : eval.Terms V) (w : engine.When) (c : eval.Clause V) (envs : alloc.vec.Vec (eval.Env V)) (self : engine.Engine V R) (changed : Bool) (i1 : Std.Usize) :
    Le r (engine.Engine.apply_loop.body K T I prog funs now b i t w c envs self changed i1)
      (engine.Engine.apply_loop.body K T J prog funs now b i t w c envs self changed i1) := by
  unfold engine.Engine.apply_loop.body
  le_go [(engine_Engine_apply_for_le K T h)]

theorem engine_Engine_apply_loop_le (h : FunsLe r I J funs) (self : engine.Engine V R) (prog : engine.Program V) (now : Std.U64) (b : Bool) (i : Std.U32) (t : eval.Terms V) (w : engine.When) (c : eval.Clause V) (envs : alloc.vec.Vec (eval.Env V)) (changed : Bool) (i1 : Std.Usize) :
    Le r (engine.Engine.apply_loop K T I self prog funs now b i t w c envs changed i1)
      (engine.Engine.apply_loop K T J self prog funs now b i t w c envs changed i1) := by
  unfold engine.Engine.apply_loop
  le_go [(engine_Engine_apply_loop_body_le K T h)]

theorem engine_Engine_apply_le (h : FunsLe r I J funs) (self : engine.Engine V R) (prog : engine.Program V) (now : Std.U64) (rule : engine.Rule V) :
    Le r (engine.Engine.apply K T I self prog funs now rule)
      (engine.Engine.apply K T J self prog funs now rule) := by
  unfold engine.Engine.apply
  le_go [(eval_clause_le K T h), (engine_Engine_refresh_le K T h), (engine_Engine_apply_loop_le K T h)]

theorem engine_Engine_pass_loop_body_le (h : FunsLe r I J funs) (prog : engine.Program V) (now : Std.U64) (s : engine.Section V) (self : engine.Engine V R) (changed : Bool) (i : Std.Usize) :
    Le r (engine.Engine.pass_loop.body K T I prog funs now s self changed i)
      (engine.Engine.pass_loop.body K T J prog funs now s self changed i) := by
  unfold engine.Engine.pass_loop.body
  le_go [(engine_Engine_apply_le K T h)]

theorem engine_Engine_pass_loop_le (h : FunsLe r I J funs) (self : engine.Engine V R) (prog : engine.Program V) (now : Std.U64) (s : engine.Section V) (changed : Bool) (i : Std.Usize) :
    Le r (engine.Engine.pass_loop K T I self prog funs now s changed i)
      (engine.Engine.pass_loop K T J self prog funs now s changed i) := by
  unfold engine.Engine.pass_loop
  le_go [(engine_Engine_pass_loop_body_le K T h)]

theorem engine_Engine_pass_le (h : FunsLe r I J funs) (self : engine.Engine V R) (prog : engine.Program V) (now : Std.U64) (s : engine.Section V) :
    Le r (engine.Engine.pass K T I self prog funs now s)
      (engine.Engine.pass K T J self prog funs now s) := by
  unfold engine.Engine.pass
  le_go [(engine_Engine_pass_loop_le K T h)]

theorem engine_Engine_run_loop_body_le (h : FunsLe r I J funs) (prog : engine.Program V) (now : Std.U64) (s : engine.Section V) (self : engine.Engine V R) (again : Bool) :
    Le r (engine.Engine.run_loop.body K T I prog funs now s self again)
      (engine.Engine.run_loop.body K T J prog funs now s self again) := by
  unfold engine.Engine.run_loop.body
  le_go [(engine_Engine_pass_le K T h)]

theorem engine_Engine_run_loop_le (h : FunsLe r I J funs) (self : engine.Engine V R) (prog : engine.Program V) (now : Std.U64) (s : engine.Section V) (again : Bool) :
    Le r (engine.Engine.run_loop K T I self prog funs now s again)
      (engine.Engine.run_loop K T J self prog funs now s again) := by
  unfold engine.Engine.run_loop
  le_go [(engine_Engine_run_loop_body_le K T h)]

theorem engine_Engine_run_le (h : FunsLe r I J funs) (self : engine.Engine V R) (prog : engine.Program V) (now : Std.U64) (s : engine.Section V) :
    Le r (engine.Engine.run K T I self prog funs now s)
      (engine.Engine.run K T J self prog funs now s) := by
  unfold engine.Engine.run
  le_go [(engine_Engine_pass_le K T h), (engine_Engine_run_loop_le K T h)]

theorem engine_Engine_required_loop_body_le (h : FunsLe r I J funs) (self : engine.Engine V R) (prog : engine.Program V) (due : alloc.vec.Vec (engine.Obligation V R)) (out : alloc.vec.Vec (engine.Obligation V R)) (i : Std.Usize) :
    Le r (engine.Engine.required_loop.body K T I self prog funs due out i)
      (engine.Engine.required_loop.body K T J self prog funs due out i) := by
  unfold engine.Engine.required_loop.body
  le_go [(engine_excused_le K T h)]

theorem engine_Engine_required_loop_le (h : FunsLe r I J funs) (self : engine.Engine V R) (prog : engine.Program V) (due : alloc.vec.Vec (engine.Obligation V R)) (out : alloc.vec.Vec (engine.Obligation V R)) (i : Std.Usize) :
    Le r (engine.Engine.required_loop K T I self prog funs due out i)
      (engine.Engine.required_loop K T J self prog funs due out i) := by
  unfold engine.Engine.required_loop
  le_go [(engine_Engine_required_loop_body_le K T h)]

theorem engine_Engine_required_le (h : FunsLe r I J funs) (self : engine.Engine V R) (prog : engine.Program V) (due : alloc.vec.Vec (engine.Obligation V R)) :
    Le r (engine.Engine.required K T I self prog funs due)
      (engine.Engine.required K T J self prog funs due) := by
  unfold engine.Engine.required
  le_go [(engine_Engine_required_loop_le K T h)]

theorem engine_fill_le (h : FunsLe r I J funs) (rels : alloc.vec.Vec (eval.Relation V R)) (d : engine.Def V) :
    Le r (engine.fill K T I rels funs d)
      (engine.fill K T J rels funs d) := by
  unfold engine.fill
  le_go [(engine_rows_of_le K T h)]

theorem engine_Engine_commit_loop0_body_le (h : FunsLe r I J funs) (prog : engine.Program V) (self : engine.Engine V R) (fills : alloc.vec.Vec (Option (alloc.vec.Vec R))) (i : Std.Usize) :
    Le r (engine.Engine.commit_loop0.body K T I prog funs self fills i)
      (engine.Engine.commit_loop0.body K T J prog funs self fills i) := by
  unfold engine.Engine.commit_loop0.body
  le_go [(engine_fill_le K T h)]

theorem engine_Engine_commit_loop0_le (h : FunsLe r I J funs) (self : engine.Engine V R) (prog : engine.Program V) (fills : alloc.vec.Vec (Option (alloc.vec.Vec R))) (i : Std.Usize) :
    Le r (engine.Engine.commit_loop0 K T I self prog funs fills i)
      (engine.Engine.commit_loop0 K T J self prog funs fills i) := by
  unfold engine.Engine.commit_loop0
  le_go [(engine_Engine_commit_loop0_body_le K T h)]

theorem engine_Engine_commit_le (h : FunsLe r I J funs) (self : engine.Engine V R) (prog : engine.Program V) (now : Std.U64) :
    Le r (engine.Engine.commit K T I self prog funs now)
      (engine.Engine.commit K T J self prog funs now) := by
  unfold engine.Engine.commit
  le_go [(engine_Engine_commit_loop0_le K T h)]

theorem engine_Engine_saturate_loop_body_le (h : FunsLe r I J funs) (prog : engine.Program V) (now : Std.U64) (self : engine.Engine V R) (i : Std.Usize) :
    Le r (engine.Engine.saturate_loop.body K T I prog funs now self i)
      (engine.Engine.saturate_loop.body K T J prog funs now self i) := by
  unfold engine.Engine.saturate_loop.body
  le_go [(engine_Engine_run_le K T h)]

theorem engine_Engine_saturate_loop_le (h : FunsLe r I J funs) (self : engine.Engine V R) (prog : engine.Program V) (now : Std.U64) (i : Std.Usize) :
    Le r (engine.Engine.saturate_loop K T I self prog funs now i)
      (engine.Engine.saturate_loop K T J self prog funs now i) := by
  unfold engine.Engine.saturate_loop
  le_go [(engine_Engine_saturate_loop_body_le K T h)]

theorem engine_Engine_saturate_le (h : FunsLe r I J funs) (self : engine.Engine V R) (prog : engine.Program V) (now : Std.U64) (events : alloc.vec.Vec (Std.U32 × R)) (due : alloc.vec.Vec (engine.Obligation V R)) :
    Le r (engine.Engine.saturate K T I self prog funs now events due)
      (engine.Engine.saturate K T J self prog funs now events due) := by
  unfold engine.Engine.saturate
  le_go [(engine_Engine_refresh_le K T h), (engine_Engine_commit_le K T h), (engine_Engine_saturate_loop_le K T h)]

theorem engine_Engine_react_le (h : FunsLe r I J funs) (self : engine.Engine V R) (prog : engine.Program V) (now : Std.U64) (events : alloc.vec.Vec (Std.U32 × R)) :
    Le r (engine.Engine.react K T I self prog funs now events)
      (engine.Engine.react K T J self prog funs now events) := by
  unfold engine.Engine.react
  le_go [(engine_Engine_required_le K T h), (engine_Engine_saturate_le K T h)]

theorem engine_Engine_act_le (h : FunsLe r I J funs) (self : engine.Engine V R) (prog : engine.Program V) (now : Std.U64) (events : alloc.vec.Vec (Std.U32 × R)) :
    Le r (engine.Engine.act K T I self prog funs now events)
      (engine.Engine.act K T J self prog funs now events) := by
  unfold engine.Engine.act
  le_go [(engine_Engine_required_le K T h), (engine_Engine_saturate_le K T h)]

theorem enforcer_act_le (h : FunsLe r I J funs) (C : load.Constant V) (self : enforcer.Enforcer V R) (t : Std.U64) :
    Le r (enforcer.Enforcer.act K C T I self funs t) (enforcer.Enforcer.act K C T J self funs t) := by
  unfold enforcer.Enforcer.act
  le_go [(engine_Engine_act_le K T h)]

theorem enforcer_step_le (h : FunsLe r I J funs) (C : load.Constant V) (self : enforcer.Enforcer V R) :
    Le r (enforcer.Enforcer.step K C T I self funs) (enforcer.Enforcer.step K C T J self funs) := by
  unfold enforcer.Enforcer.step
  le_go [(enforcer_act_le K T h), (engine_Engine_react_le K T h)]

end EnfflashVerified.HostMono
