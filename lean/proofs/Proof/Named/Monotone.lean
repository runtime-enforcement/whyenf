/-
  **If the engine returns, it returns the same with functions that return more often.** `Le m m'`: if `m`
  returns, `m'` returns the same. `FunsLe I J` says this of the calls of `I` and `J`; then it holds for each of
  the 59 translated definitions that take the functions as an argument, up to `react` and `act`. The engine
  never looks at a failure, so each proof goes through both bodies in step (`le_go`); recursive functions by
  `mutual_fixpoint_induct`, loops by `Le.loop`.
-/
import EnfflashCore.Eval

namespace EnfflashVerified.HostMono
open EnfflashCore Aeneas Aeneas.Std Result ControlFlow enfflash_core Lean.Order

/-- If `m` returns, `m'` returns the same. -/
def Le {α : Type u} (m m' : Result α) : Prop := Ret m fun a => m' = ok a

namespace Le
theorem of {α : Type u} {m m' : Result α} (h : ∀ a, m = ok a → m' = ok a) : Le m m' := ret_of_eq_ok h
theorem eq_ok {α : Type u} {m m' : Result α} (h : Le m m') {a : α} (ha : m = ok a) : m' = ok a := Ret.eq_ok h ha
theorem refl {α : Type u} (m : Result α) : Le m m := ret_of_eq_ok fun _ h => h
theorem bind {α : Type u} {β : Type v} {m m' : Result α} {f g : α → Result β} (h : Le m m')
    (hf : ∀ a, Le (f a) (g a)) : Le (Std.bind m f) (Std.bind m' g) := by
  refine Ret.sbind (show Ret m fun a => m' = ok a from h) fun a ha => ?_
  rw [ha, Std.bind_ok]; exact hf a
theorem adm {α : Type u} (m' : Result α) : admissible fun m : Result α => Le m m' := ret_admissible _
theorem ite {α : Type u} {c : Prop} [Decidable c] {a a' b b' : Result α} (h : Le a a') (h' : Le b b') :
    Le (if c then a else b) (if c then a' else b') := by
  by_cases hc : c
  · rw [if_pos hc, if_pos hc]; exact h
  · rw [if_neg hc, if_neg hc]; exact h'
theorem loop {α : Type u} {β : Type v} {b c : α → Result (ControlFlow α β)} (h : ∀ x, Le (b x) (c x)) (x : α) :
    Le (Std.loop b x) (Std.loop c x) := by
  refine loop.fixpoint_induct b (fun l => ∀ x, Le (l x) (Std.loop c x)) ?_ ?_ x
  · exact admissible_pi _ fun a => admissible_apply (fun _ m => Le m _) a (adm _)
  · intro l hl x
    refine (show Ret (b x) fun r => c x = ok r from h x).sbind fun r hr => ?_
    show Le _ _
    rw [Std.loop.eq_1 c x, hr, Std.bind_ok]
    clear hr
    cases r with
    | cont x => exact hl x
    | done y => exact refl _
attribute [irreducible] Le
end Le

/-- The functions of `J` return at least where those of `I` do, with the same result. -/
structure FunsLe {F V : Type} (I J : coll.Functions F V) (funs : F) : Prop where
  call : ∀ f a, Le (I.call funs f a) (J.call funs f a)
  check : ∀ f a, Le (I.check funs f a) (J.check funs f a)
  aggregate : ∀ f a, Le (I.aggregate funs f a) (J.aggregate funs f a)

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

variable {F V R : Type} {I J : coll.Functions F V} {funs : F} (K : coll.Key V) (T : coll.Tuple R V)

theorem term_le (h : FunsLe I J funs) :
    (∀ e t, Le (eval.term K I funs e t) (eval.term K J funs e t)) ∧
    (∀ e ts o, Le (eval.terms K I funs e ts o) (eval.terms K J funs e ts o)) := by
  have key : ∀ e, (∀ t, Le (eval.term K I funs e t) (eval.term K J funs e t)) ∧
      (∀ ts o, Le (eval.terms K I funs e ts o) (eval.terms K J funs e ts o)) := by
    intro e
    refine eval.term.mutual_fixpoint_induct K I funs e
      (motive_1 := fun g => ∀ t, Le (g t) (eval.term K J funs e t))
      (motive_2 := fun g => ∀ ts o, Le (g ts o) (eval.terms K J funs e ts o)) ?_ ?_ ?_ ?_
    · exact admissible_pi _ fun a => admissible_apply (fun _ m => Le m _) a (Le.adm _)
    · exact admissible_pi _ fun a => admissible_pi _ fun b =>
        admissible_apply (fun _ (g : _ → Result _) => Le (g b) _) a (admissible_apply (fun _ m => Le m _) b (Le.adm _))
    · intro tms h2 t; rw [eval.term.eq_def]; dsimp only; cases t <;> dsimp only <;> le_go [h.call]
    · intro tm tms h1 h2 ts o; rw [eval.terms.eq_def]; dsimp only; cases ts <;> dsimp only <;> le_go [h.call]
  exact ⟨fun e => (key e).1, fun e => (key e).2⟩

/-- Admissible, for a function of any number of arguments. -/
theorem adm₁ {α : Type} {β : Type} (m : α → Result β) : admissible fun g : α → Result β => ∀ a, Le (g a) (m a) :=
  admissible_pi _ fun a => admissible_apply (fun _ x => Le x _) a (Le.adm _)
theorem adm₂ {α α' β : Type} (m : α → α' → Result β) : admissible fun g : α → α' → Result β => ∀ a b, Le (g a b) (m a b) :=
  admissible_pi _ fun a => admissible_apply (fun _ (g : α' → Result β) => ∀ b, Le (g b) (m a b)) a (adm₁ _)
theorem adm₃ {α α' α'' β : Type} (m : α → α' → α'' → Result β) :
    admissible fun g : α → α' → α'' → Result β => ∀ a b c, Le (g a b c) (m a b c) :=
  admissible_pi _ fun a => admissible_apply (fun _ (g : α' → α'' → Result β) => ∀ b c, Le (g b c) (m a b c)) a (adm₂ _)
theorem adm₄ {α α' α'' α₃ β : Type} (m : α → α' → α'' → α₃ → Result β) :
    admissible fun g : α → α' → α'' → α₃ → Result β => ∀ a b c d, Le (g a b c d) (m a b c d) :=
  admissible_pi _ fun a => admissible_apply (fun _ (g : α' → α'' → α₃ → Result β) => ∀ b c d, Le (g b c d) (m a b c d)) a (adm₃ _)

theorem holds_le (h : FunsLe I J funs) (rels : alloc.vec.Vec (eval.Relation V R)) :
    (∀ e f, Le (eval.holds K T I rels funs e f) (eval.holds K T J rels funs e f)) ∧
    (∀ p r, Le (eval.contains K T I rels funs p r) (eval.contains K T J rels funs p r)) ∧
    (∀ e c, Le (eval.satisfiable K T I rels funs e c) (eval.satisfiable K T J rels funs e c)) ∧
    (∀ e v f i, Le (eval.satisfiable_loop K T I rels funs e v f i) (eval.satisfiable_loop K T J rels funs e v f i)) ∧
    (∀ e v f i, Le (eval.satisfiable_loop.body K T I rels funs e v f i) (eval.satisfiable_loop.body K T J rels funs e v f i)) ∧
    (∀ es f, Le (eval.any_holds K T I rels funs es f) (eval.any_holds K T J rels funs es f)) ∧
    (∀ es f i, Le (eval.any_holds_loop K T I rels funs es f i) (eval.any_holds_loop K T J rels funs es f i)) ∧
    (∀ es f i, Le (eval.any_holds_loop.body K T I rels funs es f i) (eval.any_holds_loop.body K T J rels funs es f i)) := by
  have ht := (term_le K h).2
  refine eval.holds.mutual_fixpoint_induct K T I rels funs
    (motive_1 := fun g => ∀ e f, Le (g e f) (eval.holds K T J rels funs e f))
    (motive_2 := fun g => ∀ p r, Le (g p r) (eval.contains K T J rels funs p r))
    (motive_3 := fun g => ∀ e c, Le (g e c) (eval.satisfiable K T J rels funs e c))
    (motive_4 := fun g => ∀ e v f i, Le (g e v f i) (eval.satisfiable_loop K T J rels funs e v f i))
    (motive_5 := fun g => ∀ e v f i, Le (g e v f i) (eval.satisfiable_loop.body K T J rels funs e v f i))
    (motive_6 := fun g => ∀ es f, Le (g es f) (eval.any_holds K T J rels funs es f))
    (motive_7 := fun g => ∀ es f i, Le (g es f i) (eval.any_holds_loop K T J rels funs es f i))
    (motive_8 := fun g => ∀ es f i, Le (g es f i) (eval.any_holds_loop.body K T J rels funs es f i))
    (adm₂ _) (adm₂ _) (adm₂ _) (adm₄ _) (adm₄ _) (adm₂ _) (adm₃ _) (adm₃ _) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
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


theorem eval_clause_loop0_loop0_body_le (h : FunsLe I J funs) (rels : alloc.vec.Vec (eval.Relation V R)) (f : eval.Filter V) (envs : alloc.vec.Vec (eval.Env V)) (out : alloc.vec.Vec (eval.Env V)) (j : Std.Usize) :
    Le (eval.clause_loop0_loop0.body K T I rels funs f envs out j)
      (eval.clause_loop0_loop0.body K T J rels funs f envs out j) := by
  unfold eval.clause_loop0_loop0.body
  le_go [(holds_le K T h _).1]

theorem eval_clause_loop0_loop0_le (h : FunsLe I J funs) (rels : alloc.vec.Vec (eval.Relation V R)) (f : eval.Filter V) (out : alloc.vec.Vec (eval.Env V)) (envs : alloc.vec.Vec (eval.Env V)) (j : Std.Usize) :
    Le (eval.clause_loop0_loop0 K T I rels funs f out envs j)
      (eval.clause_loop0_loop0 K T J rels funs f out envs j) := by
  unfold eval.clause_loop0_loop0
  le_go [(eval_clause_loop0_loop0_body_le K T h)]

theorem eval_clause_loop0_body_le (h : FunsLe I J funs) (rels : alloc.vec.Vec (eval.Relation V R)) (v : alloc.vec.Vec (alloc.vec.Vec (eval.Atom V))) (f : eval.Filter V) (out : alloc.vec.Vec (eval.Env V)) (i : Std.Usize) :
    Le (eval.clause_loop0.body K T I rels funs v f out i)
      (eval.clause_loop0.body K T J rels funs v f out i) := by
  unfold eval.clause_loop0.body
  le_go [(eval_clause_loop0_loop0_le K T h)]

theorem eval_clause_loop0_le (h : FunsLe I J funs) (rels : alloc.vec.Vec (eval.Relation V R)) (v : alloc.vec.Vec (alloc.vec.Vec (eval.Atom V))) (f : eval.Filter V) (out : alloc.vec.Vec (eval.Env V)) (i : Std.Usize) :
    Le (eval.clause_loop0 K T I rels funs v f out i)
      (eval.clause_loop0 K T J rels funs v f out i) := by
  unfold eval.clause_loop0
  le_go [(eval_clause_loop0_body_le K T h)]

theorem eval_clause_le (h : FunsLe I J funs) (rels : alloc.vec.Vec (eval.Relation V R)) (c : eval.Clause V) :
    Le (eval.clause K T I rels funs c)
      (eval.clause K T J rels funs c) := by
  unfold eval.clause
  le_go [(holds_le K T h _).1, (eval_clause_loop0_le K T h)]

theorem engine_rows_of_le (h : FunsLe I J funs) (rels : alloc.vec.Vec (eval.Relation V R)) (c : eval.Clause V) (xs : alloc.vec.Vec Std.U32) :
    Le (engine.rows_of K T I rels funs c xs)
      (engine.rows_of K T J rels funs c xs) := by
  unfold engine.rows_of
  le_go [(eval_clause_le K T h)]

theorem engine_group_results_loop_body_le (h : FunsLe I J funs) (args : eval.Terms V) (cols : alloc.vec.Vec Std.U32) (members : alloc.vec.Vec R) (vals : alloc.vec.Vec (alloc.vec.Vec V)) (i : Std.Usize) :
    Le (engine.group_results_loop.body K T I funs args cols members vals i)
      (engine.group_results_loop.body K T J funs args cols members vals i) := by
  unfold engine.group_results_loop.body
  le_go [(term_le K h).2]

theorem engine_group_results_loop_le (h : FunsLe I J funs) (args : eval.Terms V) (cols : alloc.vec.Vec Std.U32) (members : alloc.vec.Vec R) (vals : alloc.vec.Vec (alloc.vec.Vec V)) (i : Std.Usize) :
    Le (engine.group_results_loop K T I funs args cols members vals i)
      (engine.group_results_loop K T J funs args cols members vals i) := by
  unfold engine.group_results_loop
  le_go [(engine_group_results_loop_body_le K T h)]

theorem engine_group_results_le (h : FunsLe I J funs) (f : Std.U32) (args : eval.Terms V) (cols : alloc.vec.Vec Std.U32) (key : R) (rows : coll.Rows R) :
    Le (engine.group_results K T I funs f args cols key rows)
      (engine.group_results K T J funs f args cols key rows) := by
  unfold engine.group_results
  le_go [(engine_group_results_loop_le K T h), h.aggregate]

theorem engine_regroup_le (h : FunsLe I J funs) (rels : alloc.vec.Vec (eval.Relation V R)) (p : Std.U32) (f : Std.U32) (args : eval.Terms V) (l : engine.Live R) (key : R) :
    Le (engine.regroup K T I rels funs p f args l key)
      (engine.regroup K T J rels funs p f args l key) := by
  unfold engine.regroup
  le_go [(engine_group_results_le K T h)]

theorem engine_update_live_loop2_body_le (h : FunsLe I J funs) (p : Std.U32) (f : Std.U32) (args : eval.Terms V) (keys : alloc.vec.Vec R) (rels : alloc.vec.Vec (eval.Relation V R)) (l : engine.Live R) (k : Std.Usize) :
    Le (engine.update_live_loop2.body K T I funs p f args keys rels l k)
      (engine.update_live_loop2.body K T J funs p f args keys rels l k) := by
  unfold engine.update_live_loop2.body
  le_go [(engine_regroup_le K T h)]

theorem engine_update_live_loop2_le (h : FunsLe I J funs) (rels : alloc.vec.Vec (eval.Relation V R)) (l : engine.Live R) (p : Std.U32) (f : Std.U32) (args : eval.Terms V) (keys : alloc.vec.Vec R) (k : Std.Usize) :
    Le (engine.update_live_loop2 K T I rels funs l p f args keys k)
      (engine.update_live_loop2 K T J rels funs l p f args keys k) := by
  unfold engine.update_live_loop2
  le_go [(engine_update_live_loop2_body_le K T h)]

theorem engine_update_live_le (h : FunsLe I J funs) (rels : alloc.vec.Vec (eval.Relation V R)) (d : engine.Def V) (l : engine.Live R) :
    Le (engine.update_live K T I rels funs d l)
      (engine.update_live K T J rels funs d l) := by
  unfold engine.update_live
  le_go [(engine_update_live_loop2_le K T h)]

theorem engine_group_le (h : FunsLe I J funs) (by_group : coll.Groups R (alloc.vec.Vec V)) (row : R) (args : eval.Terms V) (groups : alloc.vec.Vec Std.U32) (vars : alloc.vec.Vec Std.U32) :
    Le (engine.group K T I by_group funs row args groups vars)
      (engine.group K T J by_group funs row args groups vars) := by
  unfold engine.group
  le_go [(term_le K h).2]

theorem engine_aggregate_loop0_body_le (h : FunsLe I J funs) (args : eval.Terms V) (groups : alloc.vec.Vec Std.U32) (vars : alloc.vec.Vec Std.U32) (all : alloc.vec.Vec R) (seen : coll.Rows R) (by_group : coll.Groups R (alloc.vec.Vec V)) (i : Std.Usize) :
    Le (engine.aggregate_loop0.body K T I funs args groups vars all seen by_group i)
      (engine.aggregate_loop0.body K T J funs args groups vars all seen by_group i) := by
  unfold engine.aggregate_loop0.body
  le_go [(engine_group_le K T h)]

theorem engine_aggregate_loop0_le (h : FunsLe I J funs) (args : eval.Terms V) (groups : alloc.vec.Vec Std.U32) (vars : alloc.vec.Vec Std.U32) (all : alloc.vec.Vec R) (seen : coll.Rows R) (by_group : coll.Groups R (alloc.vec.Vec V)) (i : Std.Usize) :
    Le (engine.aggregate_loop0 K T I funs args groups vars all seen by_group i)
      (engine.aggregate_loop0 K T J funs args groups vars all seen by_group i) := by
  unfold engine.aggregate_loop0
  le_go [(engine_aggregate_loop0_body_le K T h)]

theorem engine_aggregate_loop1_body_le (h : FunsLe I J funs) (f : Std.U32) (by_group : coll.Groups R (alloc.vec.Vec V)) (out : alloc.vec.Vec R) :
    Le (engine.aggregate_loop1.body K T I funs f by_group out)
      (engine.aggregate_loop1.body K T J funs f by_group out) := by
  unfold engine.aggregate_loop1.body
  le_go [h.aggregate]

theorem engine_aggregate_loop1_le (h : FunsLe I J funs) (by_group : coll.Groups R (alloc.vec.Vec V)) (f : Std.U32) (out : alloc.vec.Vec R) :
    Le (engine.aggregate_loop1 K T I by_group funs f out)
      (engine.aggregate_loop1 K T J by_group funs f out) := by
  unfold engine.aggregate_loop1
  le_go [(engine_aggregate_loop1_body_le K T h)]

theorem engine_aggregate_le (h : FunsLe I J funs) (rels : alloc.vec.Vec (eval.Relation V R)) (f : Std.U32) (args : eval.Terms V) (groups : alloc.vec.Vec Std.U32) (vars : alloc.vec.Vec Std.U32) (body : eval.Clause V) :
    Le (engine.aggregate K T I rels funs f args groups vars body)
      (engine.aggregate K T J rels funs f args groups vars body) := by
  unfold engine.aggregate
  le_go [(engine_rows_of_le K T h), (engine_aggregate_loop0_le K T h), (engine_aggregate_loop1_le K T h)]

theorem engine_evaluate_le (h : FunsLe I J funs) (rels : alloc.vec.Vec (eval.Relation V R)) (d : engine.Def V) :
    Le (engine.evaluate K T I rels funs d)
      (engine.evaluate K T J rels funs d) := by
  unfold engine.evaluate
  le_go [(engine_rows_of_le K T h), (engine_aggregate_le K T h)]

theorem engine_excused_loop_body_le (h : FunsLe I J funs) (rels : alloc.vec.Vec (eval.Relation V R)) (env : eval.Env V) (clauses : alloc.vec.Vec (eval.Clause V)) (i : Std.Usize) :
    Le (engine.excused_loop.body K T I rels funs env clauses i)
      (engine.excused_loop.body K T J rels funs env clauses i) := by
  unfold engine.excused_loop.body
  le_go [(holds_le K T h _).2.2.1]

theorem engine_excused_loop_le (h : FunsLe I J funs) (rels : alloc.vec.Vec (eval.Relation V R)) (env : eval.Env V) (clauses : alloc.vec.Vec (eval.Clause V)) (i : Std.Usize) :
    Le (engine.excused_loop K T I rels funs env clauses i)
      (engine.excused_loop K T J rels funs env clauses i) := by
  unfold engine.excused_loop
  le_go [(engine_excused_loop_body_le K T h)]

theorem engine_excused_le (h : FunsLe I J funs) (rels : alloc.vec.Vec (eval.Relation V R)) (env : eval.Env V) (clauses : alloc.vec.Vec (eval.Clause V)) :
    Le (engine.excused K T I rels funs env clauses)
      (engine.excused K T J rels funs env clauses) := by
  unfold engine.excused
  le_go [(engine_excused_loop_le K T h)]

theorem engine_Engine_refresh_one_le (h : FunsLe I J funs) (self : engine.Engine V R) (prog : engine.Program V) (i : Std.Usize) :
    Le (engine.Engine.refresh_one K T I self prog funs i)
      (engine.Engine.refresh_one K T J self prog funs i) := by
  unfold engine.Engine.refresh_one
  le_go [(engine_update_live_le K T h), (engine_evaluate_le K T h)]

theorem engine_Engine_refresh_loop_body_le (h : FunsLe I J funs) (prog : engine.Program V) (self : engine.Engine V R) (i : Std.Usize) :
    Le (engine.Engine.refresh_loop.body K T I prog funs self i)
      (engine.Engine.refresh_loop.body K T J prog funs self i) := by
  unfold engine.Engine.refresh_loop.body
  le_go [(engine_Engine_refresh_one_le K T h)]

theorem engine_Engine_refresh_loop_le (h : FunsLe I J funs) (self : engine.Engine V R) (prog : engine.Program V) (i : Std.Usize) :
    Le (engine.Engine.refresh_loop K T I self prog funs i)
      (engine.Engine.refresh_loop K T J self prog funs i) := by
  unfold engine.Engine.refresh_loop
  le_go [(engine_Engine_refresh_loop_body_le K T h)]

theorem engine_Engine_refresh_le (h : FunsLe I J funs) (self : engine.Engine V R) (prog : engine.Program V) :
    Le (engine.Engine.refresh K T I self prog funs)
      (engine.Engine.refresh K T J self prog funs) := by
  unfold engine.Engine.refresh
  le_go [(engine_Engine_refresh_loop_le K T h)]

theorem engine_Engine_apply_for_le (h : FunsLe I J funs) (self : engine.Engine V R) (prog : engine.Program V) (now : Std.U64) (rule : engine.Rule V) (env : eval.Env V) :
    Le (engine.Engine.apply_for K T I self prog funs now rule env)
      (engine.Engine.apply_for K T J self prog funs now rule env) := by
  unfold engine.Engine.apply_for
  le_go [(term_le K h).2]

theorem engine_Engine_apply_loop_body_le (h : FunsLe I J funs) (prog : engine.Program V) (now : Std.U64) (b : Bool) (i : Std.U32) (t : eval.Terms V) (w : engine.When) (c : eval.Clause V) (envs : alloc.vec.Vec (eval.Env V)) (self : engine.Engine V R) (changed : Bool) (i1 : Std.Usize) :
    Le (engine.Engine.apply_loop.body K T I prog funs now b i t w c envs self changed i1)
      (engine.Engine.apply_loop.body K T J prog funs now b i t w c envs self changed i1) := by
  unfold engine.Engine.apply_loop.body
  le_go [(engine_Engine_apply_for_le K T h)]

theorem engine_Engine_apply_loop_le (h : FunsLe I J funs) (self : engine.Engine V R) (prog : engine.Program V) (now : Std.U64) (b : Bool) (i : Std.U32) (t : eval.Terms V) (w : engine.When) (c : eval.Clause V) (envs : alloc.vec.Vec (eval.Env V)) (changed : Bool) (i1 : Std.Usize) :
    Le (engine.Engine.apply_loop K T I self prog funs now b i t w c envs changed i1)
      (engine.Engine.apply_loop K T J self prog funs now b i t w c envs changed i1) := by
  unfold engine.Engine.apply_loop
  le_go [(engine_Engine_apply_loop_body_le K T h)]

theorem engine_Engine_apply_le (h : FunsLe I J funs) (self : engine.Engine V R) (prog : engine.Program V) (now : Std.U64) (rule : engine.Rule V) :
    Le (engine.Engine.apply K T I self prog funs now rule)
      (engine.Engine.apply K T J self prog funs now rule) := by
  unfold engine.Engine.apply
  le_go [(eval_clause_le K T h), (engine_Engine_refresh_le K T h), (engine_Engine_apply_loop_le K T h)]

theorem engine_Engine_pass_loop_body_le (h : FunsLe I J funs) (prog : engine.Program V) (now : Std.U64) (s : engine.Section V) (self : engine.Engine V R) (changed : Bool) (i : Std.Usize) :
    Le (engine.Engine.pass_loop.body K T I prog funs now s self changed i)
      (engine.Engine.pass_loop.body K T J prog funs now s self changed i) := by
  unfold engine.Engine.pass_loop.body
  le_go [(engine_Engine_apply_le K T h)]

theorem engine_Engine_pass_loop_le (h : FunsLe I J funs) (self : engine.Engine V R) (prog : engine.Program V) (now : Std.U64) (s : engine.Section V) (changed : Bool) (i : Std.Usize) :
    Le (engine.Engine.pass_loop K T I self prog funs now s changed i)
      (engine.Engine.pass_loop K T J self prog funs now s changed i) := by
  unfold engine.Engine.pass_loop
  le_go [(engine_Engine_pass_loop_body_le K T h)]

theorem engine_Engine_pass_le (h : FunsLe I J funs) (self : engine.Engine V R) (prog : engine.Program V) (now : Std.U64) (s : engine.Section V) :
    Le (engine.Engine.pass K T I self prog funs now s)
      (engine.Engine.pass K T J self prog funs now s) := by
  unfold engine.Engine.pass
  le_go [(engine_Engine_pass_loop_le K T h)]

theorem engine_Engine_run_loop_body_le (h : FunsLe I J funs) (prog : engine.Program V) (now : Std.U64) (s : engine.Section V) (self : engine.Engine V R) (again : Bool) :
    Le (engine.Engine.run_loop.body K T I prog funs now s self again)
      (engine.Engine.run_loop.body K T J prog funs now s self again) := by
  unfold engine.Engine.run_loop.body
  le_go [(engine_Engine_pass_le K T h)]

theorem engine_Engine_run_loop_le (h : FunsLe I J funs) (self : engine.Engine V R) (prog : engine.Program V) (now : Std.U64) (s : engine.Section V) (again : Bool) :
    Le (engine.Engine.run_loop K T I self prog funs now s again)
      (engine.Engine.run_loop K T J self prog funs now s again) := by
  unfold engine.Engine.run_loop
  le_go [(engine_Engine_run_loop_body_le K T h)]

theorem engine_Engine_run_le (h : FunsLe I J funs) (self : engine.Engine V R) (prog : engine.Program V) (now : Std.U64) (s : engine.Section V) :
    Le (engine.Engine.run K T I self prog funs now s)
      (engine.Engine.run K T J self prog funs now s) := by
  unfold engine.Engine.run
  le_go [(engine_Engine_pass_le K T h), (engine_Engine_run_loop_le K T h)]

theorem engine_Engine_required_loop_body_le (h : FunsLe I J funs) (self : engine.Engine V R) (prog : engine.Program V) (due : alloc.vec.Vec (engine.Obligation V R)) (out : alloc.vec.Vec (engine.Obligation V R)) (i : Std.Usize) :
    Le (engine.Engine.required_loop.body K T I self prog funs due out i)
      (engine.Engine.required_loop.body K T J self prog funs due out i) := by
  unfold engine.Engine.required_loop.body
  le_go [(engine_excused_le K T h)]

theorem engine_Engine_required_loop_le (h : FunsLe I J funs) (self : engine.Engine V R) (prog : engine.Program V) (due : alloc.vec.Vec (engine.Obligation V R)) (out : alloc.vec.Vec (engine.Obligation V R)) (i : Std.Usize) :
    Le (engine.Engine.required_loop K T I self prog funs due out i)
      (engine.Engine.required_loop K T J self prog funs due out i) := by
  unfold engine.Engine.required_loop
  le_go [(engine_Engine_required_loop_body_le K T h)]

theorem engine_Engine_required_le (h : FunsLe I J funs) (self : engine.Engine V R) (prog : engine.Program V) (due : alloc.vec.Vec (engine.Obligation V R)) :
    Le (engine.Engine.required K T I self prog funs due)
      (engine.Engine.required K T J self prog funs due) := by
  unfold engine.Engine.required
  le_go [(engine_Engine_required_loop_le K T h)]

theorem engine_fill_le (h : FunsLe I J funs) (rels : alloc.vec.Vec (eval.Relation V R)) (d : engine.Def V) :
    Le (engine.fill K T I rels funs d)
      (engine.fill K T J rels funs d) := by
  unfold engine.fill
  le_go [(engine_rows_of_le K T h)]

theorem engine_Engine_commit_loop0_body_le (h : FunsLe I J funs) (prog : engine.Program V) (self : engine.Engine V R) (fills : alloc.vec.Vec (Option (alloc.vec.Vec R))) (i : Std.Usize) :
    Le (engine.Engine.commit_loop0.body K T I prog funs self fills i)
      (engine.Engine.commit_loop0.body K T J prog funs self fills i) := by
  unfold engine.Engine.commit_loop0.body
  le_go [(engine_fill_le K T h)]

theorem engine_Engine_commit_loop0_le (h : FunsLe I J funs) (self : engine.Engine V R) (prog : engine.Program V) (fills : alloc.vec.Vec (Option (alloc.vec.Vec R))) (i : Std.Usize) :
    Le (engine.Engine.commit_loop0 K T I self prog funs fills i)
      (engine.Engine.commit_loop0 K T J self prog funs fills i) := by
  unfold engine.Engine.commit_loop0
  le_go [(engine_Engine_commit_loop0_body_le K T h)]

theorem engine_Engine_commit_le (h : FunsLe I J funs) (self : engine.Engine V R) (prog : engine.Program V) (now : Std.U64) :
    Le (engine.Engine.commit K T I self prog funs now)
      (engine.Engine.commit K T J self prog funs now) := by
  unfold engine.Engine.commit
  le_go [(engine_Engine_commit_loop0_le K T h)]

theorem engine_Engine_saturate_loop_body_le (h : FunsLe I J funs) (prog : engine.Program V) (now : Std.U64) (self : engine.Engine V R) (i : Std.Usize) :
    Le (engine.Engine.saturate_loop.body K T I prog funs now self i)
      (engine.Engine.saturate_loop.body K T J prog funs now self i) := by
  unfold engine.Engine.saturate_loop.body
  le_go [(engine_Engine_run_le K T h)]

theorem engine_Engine_saturate_loop_le (h : FunsLe I J funs) (self : engine.Engine V R) (prog : engine.Program V) (now : Std.U64) (i : Std.Usize) :
    Le (engine.Engine.saturate_loop K T I self prog funs now i)
      (engine.Engine.saturate_loop K T J self prog funs now i) := by
  unfold engine.Engine.saturate_loop
  le_go [(engine_Engine_saturate_loop_body_le K T h)]

theorem engine_Engine_saturate_le (h : FunsLe I J funs) (self : engine.Engine V R) (prog : engine.Program V) (now : Std.U64) (events : alloc.vec.Vec (Std.U32 × R)) (due : alloc.vec.Vec (engine.Obligation V R)) :
    Le (engine.Engine.saturate K T I self prog funs now events due)
      (engine.Engine.saturate K T J self prog funs now events due) := by
  unfold engine.Engine.saturate
  le_go [(engine_Engine_refresh_le K T h), (engine_Engine_commit_le K T h), (engine_Engine_saturate_loop_le K T h)]

theorem engine_Engine_react_le (h : FunsLe I J funs) (self : engine.Engine V R) (prog : engine.Program V) (now : Std.U64) (events : alloc.vec.Vec (Std.U32 × R)) :
    Le (engine.Engine.react K T I self prog funs now events)
      (engine.Engine.react K T J self prog funs now events) := by
  unfold engine.Engine.react
  le_go [(engine_Engine_required_le K T h), (engine_Engine_saturate_le K T h)]

theorem engine_Engine_act_le (h : FunsLe I J funs) (self : engine.Engine V R) (prog : engine.Program V) (now : Std.U64) (events : alloc.vec.Vec (Std.U32 × R)) :
    Le (engine.Engine.act K T I self prog funs now events)
      (engine.Engine.act K T J self prog funs now events) := by
  unfold engine.Engine.act
  le_go [(engine_Engine_required_le K T h), (engine_Engine_saturate_le K T h)]

end EnfflashVerified.HostMono
