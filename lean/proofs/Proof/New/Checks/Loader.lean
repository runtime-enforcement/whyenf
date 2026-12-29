/-
  **Checks of `Fragment.checks` that every loaded program passes** (8, 10, 11), and check 9 up to the signature: `_tp` is unary
  unless the signature declares an event `_tp` with another number of arguments.
-/
import Proof.Named.EfHost
import Proof.Named.EfCalls

namespace EnfflashVerified.Checks
open Efc Efc.Load LoadProof Named Gen.Ef.EfProof

variable {pg : EF.Program} {l : Core.Loaded}

/-- Check 8. -/
theorem namesOk_load (h : Load.load pg = .ok l) : RunCheck.namesOk l = true := by
  obtain ⟨-, sf, -, -, hok, hr, -, -, -, -, -, -, -, -, -, hgo⟩ := load_full h
  unfold RunCheck.namesOk
  rw [(loadGo_out hgo).1, hr]
  simpa using hok.names

/-- Check 10. -/
theorem checksOk_load (h : Load.load pg = .ok l) : RunCheck.checksOk l = true := (LoadNums.nums_load h).2

/-- The relation of a comparison has its test. -/
def TestRow (s : St) : Prop := ∀ e ∈ s.testRels, ∃ f, s.rels[e.2]? = some (.check f) ∧ s.tests[f]? = some e.1

theorem mem_find {op : EF.Cmp} {q : EF.Cmp} {p : ℕ} {L : List (EF.Cmp × ℕ)} (h : L.find? (·.1 == op) = some (q, p)) :
    (op, p) ∈ L := by
  have h1 := List.mem_of_find?_eq_some h
  have h2 := List.find?_some h
  have : q = op := by
    have h3 : (q == op) = true := h2
    revert h3; clear h h1 h2; cases q <;> cases op <;> first | (intro _; rfl) | exact fun h => absurd h (by decide)
  exact this ▸ h1

/-- After `test op`, every comparison that had its row has it still, and `op` has one. -/
theorem test_row {op : EF.Cmp} {s t : St} {p : ℕ} (h : Runs (Load.test op) s p t) (hs : Ok s) (hr : TestRow s) : TestRow t := by
  unfold Load.test at h
  obtain ⟨s', t', hg, h2⟩ := runs_bind h
  obtain ⟨rfl, rfl⟩ := runs_get hg
  split at h2
  · obtain ⟨-, rfl⟩ := runs_pure h2; exact hr
  · obtain ⟨s2, t2, hg2, h3⟩ := runs_bind h2
    obtain ⟨rfl, rfl⟩ := runs_get hg2
    obtain ⟨x, t3, hm, h4⟩ := runs_bind h3
    have := runs_modify hm; subst this
    obtain ⟨p', t4, hrel, h5⟩ := runs_bind h4
    unfold Load.relation at hrel
    obtain ⟨s5, t5, hg5, h6⟩ := runs_bind hrel
    obtain ⟨rfl, rfl⟩ := runs_get hg5
    dsimp only at h6
    split at h6
    · obtain ⟨_, _, h7, -⟩ := runs_bind h6; exact (runs_throw h7).elim
    obtain ⟨_, t6, h7, h8⟩ := runs_bind h6
    obtain ⟨-, rfl⟩ := runs_pure h7
    simp only [Runs, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, StateT.run, pure, Except.pure, Except.ok.injEq,
      Prod.mk.injEq] at h8
    obtain ⟨rfl, rfl⟩ := h8
    obtain ⟨x', t7, hm', h9⟩ := runs_bind h5
    have := runs_modify hm'; subst this
    obtain ⟨-, rfl⟩ := runs_pure h9
    intro e he
    simp only [List.mem_append, List.mem_singleton] at he
    rcases he with he | rfl
    · obtain ⟨f, h1, h2⟩ := hr e he
      refine ⟨f, ?_, ?_⟩
      · obtain ⟨hlt, h1⟩ := Array.getElem?_eq_some_iff.1 h1
        simp only [Array.getElem?_push, if_neg (Nat.ne_of_lt hlt)]
        rw [Array.getElem?_eq_getElem hlt, h1]
      · obtain ⟨hlt, h2⟩ := Array.getElem?_eq_some_iff.1 h2
        simp only [Array.getElem?_push, if_neg (Nat.ne_of_lt hlt)]
        rw [Array.getElem?_eq_getElem hlt, h2]
    · exact ⟨t2.tests.size, by simp [hs.names], by simp⟩

/-! ### One pass over the loader: tests stay where they are, and names come from the program -/

/-- The number of each name is its place. -/
def Placed (s : St) : Prop := ∀ (p : ℕ) (n : String), s.names[p]? = some n → s.numbers.find n = some p

/-- The arity of a relation (`Arity.relClaim`). -/
def relAr : Core.Rel → ℕ
  | .rows w _ => w
  | .test args _ => args.length
  | .check _ => 2

/-- From `s` to `t`, every new relation, with its name and arity, satisfies `N`. -/
def News (N : String → ℕ → Prop) (s t : St) : Prop :=
  s.names.size = s.rels.size → t.names.size = t.rels.size ∧ ∀ (p : ℕ) (n : String) (r : Core.Rel),
    t.names[p]? = some n → t.rels[p]? = some r → (s.names[p]? = some n ∧ s.rels[p]? = some r) ∨ N n (relAr r)

/-- From `s` to `t`, the tests and the relations read stay, every new relation satisfies `N`, and the names stay `Placed`. -/
def Keep (N : String → ℕ → Prop) (s t : St) : Prop :=
  ((∀ (i : ℕ) (f : EF.Cmp), s.tests[i]? = some f → t.tests[i]? = some f) ∧ ∀ p ∈ s.used, p ∈ t.used) ∧ News N s t ∧ (Placed s → Placed t)

theorem News.refl {N : String → ℕ → Prop} {s t : St} (h1 : t.names = s.names) (h2 : t.rels = s.rels) : News N s t := fun h =>
  ⟨by rw [h1, h2]; exact h, fun p n r hn hr => .inl ⟨h1 ▸ hn, h2 ▸ hr⟩⟩

def K (N : String → ℕ → Prop) {α : Type} (m : LM α) : Prop := ∀ s a t, Runs m s a t → Keep N s t

variable {N : String → ℕ → Prop} {α β : Type}

theorem Keep.refl (s : St) : Keep N s s := ⟨⟨fun _ _ h => h, fun _ h => h⟩, .refl rfl rfl, id⟩

theorem Keep.trans {s t u : St} (h1 : Keep N s t) (h2 : Keep N t u) : Keep N s u :=
  ⟨⟨fun i f h => h2.1.1 i f (h1.1.1 i f h), fun p h => h2.1.2 p (h1.1.2 p h)⟩, fun h =>
    let ⟨a, b⟩ := h1.2.1 h; let ⟨c, d⟩ := h2.2.1 a
    ⟨c, fun p n r hn hr => (d p n r hn hr).elim (fun h => b p n r h.1 h.2) .inr⟩, fun h => h2.2.2 (h1.2.2 h)⟩

theorem k_bind' {m : LM α} {f : α → LM β} (h1 : K N m) (h2 : ∀ s a t, Runs m s a t → K N (f a)) : K N (m >>= f) := fun _ _ _ h =>
  let ⟨_, _, ha, hb⟩ := runs_bind h; (h1 _ _ _ ha).trans (h2 _ _ _ ha _ _ _ hb)

theorem k_bind {m : LM α} {f : α → LM β} (h1 : K N m) (h2 : ∀ a, K N (f a)) : K N (m >>= f) := fun _ _ _ h =>
  let ⟨_, _, ha, hb⟩ := runs_bind h; (h1 _ _ _ ha).trans (h2 _ _ _ _ hb)

theorem k_pure {a : α} : K N (pure a : LM α) := fun s _ _ h => by obtain ⟨-, rfl⟩ := runs_pure h; exact Keep.refl _

theorem k_throw {e : String} : K N (throw e : LM α) := fun _ _ _ h => (runs_throw h).elim

theorem k_get : K N (get : LM St) := fun _ _ _ h => by obtain ⟨-, rfl⟩ := runs_get h; exact Keep.refl _

theorem k_lift {e : Except String α} : K N (StateT.lift e : LM α) := fun s _ _ h => by
  obtain ⟨-, rfl⟩ := runs_lift h; exact Keep.refl _

theorem k_map {m : LM α} {f : α → β} (h : K N m) : K N (f <$> m) := fun _ _ _ hr =>
  let ⟨_, ha, _⟩ := runs_map hr; h _ _ _ ha

theorem k_modify {f : St → St} (h : ∀ s, (f s).tests = s.tests ∧ (f s).names = s.names ∧ (f s).rels = s.rels ∧ (f s).numbers = s.numbers)
    (hu : ∀ s, ∀ p ∈ s.used, p ∈ (f s).used) : K N (modify f : LM PUnit) :=
  fun s _ _ hr => by
    obtain rfl := runs_modify hr
    exact ⟨⟨fun i g hg => by rw [(h s).1]; exact hg, hu s⟩, .refl (h s).2.1 (h s).2.2.1,
      fun hp => by unfold Placed; rw [(h s).2.1, (h s).2.2.2]; exact hp⟩

theorem k_mapM {f : α → LM β} (h : ∀ a, K N (f a)) : ∀ es : List α, K N (es.mapM f)
  | [] => by rw [List.mapM_nil]; exact k_pure
  | e :: es => by rw [List.mapM_cons]; exact k_bind (h e) fun _ => k_bind (k_mapM h es) fun _ => k_pure

theorem k_var {x : String} : K N (Load.var x) := fun s a t hr => by
  unfold Load.var at hr
  obtain ⟨s', t1, hg, h2⟩ := runs_bind hr
  obtain ⟨rfl, rfl⟩ := runs_get hg
  split at h2
  · obtain ⟨-, rfl⟩ := runs_pure h2; exact Keep.refl _
  · split at h2
    · obtain ⟨_, t2, h3, h4⟩ := runs_bind h2
      obtain rfl := runs_set h3
      obtain ⟨-, rfl⟩ := runs_pure h4
      exact ⟨⟨fun _ _ h => h, fun _ h => h⟩, .refl rfl rfl, id⟩
    · exact (runs_throw h2).elim

theorem k_fresh : K N Load.fresh := fun s a t hr => by
  unfold Load.fresh at hr
  obtain ⟨s', t1, hg, h2⟩ := runs_bind hr
  obtain ⟨rfl, rfl⟩ := runs_get hg
  split at h2
  · obtain ⟨_, t2, h3, h4⟩ := runs_bind h2
    obtain rfl := runs_set h3
    obtain ⟨-, rfl⟩ := runs_pure h4
    exact ⟨⟨fun _ _ h => h, fun _ h => h⟩, .refl rfl rfl, id⟩
  · exact (runs_throw h2).elim

theorem k_call {f : String} : K N (Load.call f) := fun s a t hr => by
  unfold Load.call at hr
  obtain ⟨s', t1, hg, h2⟩ := runs_bind hr
  obtain ⟨rfl, rfl⟩ := runs_get hg
  split at h2
  · obtain ⟨-, rfl⟩ := runs_pure h2; exact Keep.refl _
  · obtain ⟨_, t2, h3, h4⟩ := runs_bind h2
    obtain rfl := runs_set h3
    obtain ⟨-, rfl⟩ := runs_pure h4
    exact ⟨⟨fun _ _ h => h, fun _ h => h⟩, .refl rfl rfl, id⟩

theorem k_relation {n : String} {r : Core.Rel} (hn : N n (relAr r)) : K N (Load.relation n r) := fun s a t hr => by
  unfold Load.relation at hr
  obtain ⟨s', t1, hg, h2⟩ := runs_bind hr
  obtain ⟨rfl, rfl⟩ := runs_get hg
  dsimp only at h2
  split at h2
  · obtain ⟨_, _, h3, -⟩ := runs_bind h2; exact (runs_throw h3).elim
  rename_i hnew
  obtain ⟨_, t2, h3, h4⟩ := runs_bind h2
  obtain ⟨-, rfl⟩ := runs_pure h3
  simp only [Runs, StateT.run, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, pure,
    Except.pure, Except.ok.injEq, Prod.mk.injEq] at h4
  obtain ⟨rfl, rfl⟩ := h4
  simp only [Option.isSome_iff_ne_none, ne_eq, Decidable.not_not] at hnew
  refine ⟨⟨fun _ _ h => h, fun _ h => h⟩, fun hsz => ⟨by simp [hsz], fun p m q hm hq => ?_⟩, fun hp p m hm => ?_⟩
  rotate_left
  · simp only [Array.getElem?_push] at hm ⊢
    split at hm
    · rename_i e; cases hm; rw [e]; exact find_set_self _ _ _
    · have h1 := hp p m hm
      rw [find_set_ne _ _ _ _ (by rintro rfl; rw [hnew] at h1; cases h1)]; exact h1
  simp only [Array.getElem?_push] at hm hq
  split at hm
  · rename_i e; rw [if_pos (e.trans hsz)] at hq; cases hm; cases hq; exact .inr hn
  · rename_i e; rw [if_neg (hsz ▸ e)] at hq; exact .inl ⟨hm, hq⟩

theorem k_number {n : String} : K N (Load.number n) := fun s a t hr => by
  obtain ⟨rfl, -⟩ := number_le hr; exact Keep.refl _

theorem k_ordered [Inhabited α] {n : String} {args : List α} : K N (ordered n args) := fun s a t hr => by
  obtain ⟨rfl, -⟩ := ordered_eq hr; exact Keep.refl _

theorem k_pushTest {op : EF.Cmp} : K N (modify fun s : St => { s with tests := s.tests.push op } : LM PUnit) :=
  fun s _ _ hr => by
    obtain rfl := runs_modify hr
    refine ⟨⟨fun i g hg => ?_, fun _ h => h⟩, .refl rfl rfl, id⟩
    obtain ⟨hlt, h⟩ := Array.getElem?_eq_some_iff.1 hg
    simp only [Array.getElem?_push, if_neg (Nat.ne_of_lt hlt)]
    rw [Array.getElem?_eq_getElem hlt, h]

/-- The names of the comparisons may be made. -/
def Cmps (N : String → ℕ → Prop) : Prop := ∀ op, N (cmpName op) 2

macro "walk" : tactic => `(tactic| repeat' first
  | with_reducible assumption
  | with_reducible exact k_pure | with_reducible exact k_throw | with_reducible exact k_get | with_reducible exact k_lift
  | with_reducible exact k_var | with_reducible exact k_fresh | with_reducible exact k_call | with_reducible exact k_number
  | with_reducible exact k_ordered | with_reducible exact k_pushTest
  | with_reducible refine k_mapM (fun _ => ?_) _
  | with_reducible refine k_bind ?_ fun _ => ?_
  | with_reducible refine k_map ?_
  | exact k_modify (fun _ => ⟨rfl, rfl, rfl, rfl⟩) fun _ _ h => h
  | split)

section
variable (hC : Cmps N)
include hC

theorem k_test (op : EF.Cmp) : K N (Load.test op) := by
  have := k_relation (r := .check 0) (hC op)
  unfold Load.test
  refine k_bind k_get fun _ => ?_
  split
  · exact k_pure
  · exact k_bind k_get fun _ => k_bind k_pushTest fun _ => k_bind (k_relation (hC op)) fun _ =>
      k_bind (k_modify (fun _ => ⟨rfl, rfl, rfl, rfl⟩) fun _ _ h => h) fun _ => k_pure

omit hC in
theorem k_read {p : ℕ} {rs : List ℕ} : K N (Load.read p rs) := by
  unfold Load.read
  refine k_bind (k_modify (fun _ => ⟨rfl, rfl, rfl, rfl⟩) fun s q h => ?_) fun _ => k_pure
  dsimp only
  split
  · exact h
  · exact .tail _ h

omit hC in
mutual
theorem k_term : ∀ e : EF.TE, K N (Load.term e)
  | .var _ => by unfold Load.term; walk
  | .lit _ => by unfold Load.term; walk
  | .app _ args => by have := k_terms args; unfold Load.term; walk
theorem k_terms : ∀ es : List EF.TE, K N (Load.terms es)
  | [] => by unfold Load.terms; walk
  | e :: es => by have := k_term e; have := k_terms es; unfold Load.terms; walk
end

theorem k_filter : ∀ (e : EF.FE) (reads : List ℕ), K N (Load.filter reads e)
  | .bool true, _ => by unfold Load.filter; walk
  | .bool false, _ => by unfold Load.filter; walk
  | .lookup n args, reads => by
    unfold Load.filter
    exact k_bind k_number fun _ => k_bind k_read fun _ => k_bind k_ordered fun _ => k_bind (k_terms _) fun _ => k_pure
  | .cmp l op r, reads => by
    unfold Load.filter
    exact k_bind (k_test hC op) fun _ => k_bind (k_term _) fun _ => k_bind (k_term _) fun _ => k_pure
  | .and f g, reads => by
    unfold Load.filter
    exact k_bind (k_filter f _) fun _ => k_bind (k_filter g _) fun _ => k_pure
  | .or f g, reads => by
    unfold Load.filter
    exact k_bind (k_filter f _) fun _ => k_bind (k_filter g _) fun _ => k_pure
  | .not f, reads => by unfold Load.filter; exact k_bind (k_filter f _) fun _ => k_pure

omit hC in
theorem k_patArg (a : EF.PA) : K N (patArg a) := by cases a <;> (unfold patArg; walk)

omit hC in
theorem k_patArgs : ∀ gs : List EF.PA, K N (patArgs gs)
  | [] => by unfold patArgs; walk
  | a :: gs => by have := k_patArg (N := N) a; have := k_patArgs gs; unfold patArgs; walk

omit hC in
theorem k_atom {reads : List ℕ} (g : EF.GP) : K N (atom reads g) := by
  cases g with
  | eqConst x v => unfold atom; walk
  | event ep =>
    unfold atom
    refine k_bind k_number fun _ => k_bind k_get fun _ => ?_
    have h : ∀ (u : Unit), K N (do
        let reads ← Load.read ‹ℕ› reads
        pure (Core.Atom.pred ‹ℕ› (← patArgs (← ordered ep.name ep.args)), reads) : LM (Core.Atom × List ℕ)) := fun _ =>
      k_bind k_read fun _ => k_bind k_ordered fun _ => k_bind (k_patArgs _) fun _ => k_pure
    dsimp only
    split
    · exact k_bind k_pure h
    · exact k_bind k_throw h

omit hC in
theorem k_conjunction : ∀ (gs : List EF.GP) (reads : List ℕ), K N (conjunction reads gs)
  | [], _ => by unfold conjunction; walk
  | g :: gs, reads => by
    unfold conjunction
    exact k_bind (k_atom g) fun _ => k_bind (k_conjunction gs _) fun _ => k_pure

omit hC in
theorem k_conjunctions : ∀ (gs : List (List EF.GP)) (reads : List ℕ), K N (conjunctions reads gs)
  | [], _ => by unfold conjunctions; walk
  | g :: gs, reads => by
    unfold conjunctions
    exact k_bind (k_conjunction g _) fun _ => k_bind (k_conjunctions gs _) fun _ => k_pure

theorem k_clause (c : EF.EClause) (ps : List String) (reads : List ℕ) : K N (Load.clause c ps reads) := by
  have h1 := k_conjunctions (N := N)
  have h2 := k_filter hC
  unfold Load.clause
  dsimp only
  walk
  all_goals first | exact h1 _ _ | exact h2 _ _

theorem k_excuses (env used : List String) : ∀ f : EF.FE, K N (Load.excuses env used f)
  | .and f g => by have := k_excuses env used f; have := k_excuses env used g; unfold Load.excuses; walk
  | .not f => by unfold Load.excuses; exact k_bind (k_clause hC _ _ _) fun _ => k_pure
  | .bool _ => by unfold Load.excuses; walk
  | .lookup .. => by unfold Load.excuses; walk
  | .cmp .. => by unfold Load.excuses; walk
  | .or .. => by unfold Load.excuses; walk

theorem k_removeClause (c : EF.EClause) (t : EF.TableDef) (reads : List ℕ) : K N (removeClause c t reads) := by
  have := k_clause hC c [] reads
  unfold removeClause; walk

theorem k_aggregation {nm : String} {cols : List (String × Efc.Ty)} (hn : N nm cols.length) (f args groups results body reads expected) :
    K N (aggregation nm cols f args groups results body reads expected) := by
  have h1 := k_relation (r := .rows cols.length false) hn
  have h2 := k_clause hC body [] reads
  unfold aggregation; walk
  all_goals exact k_term _

/-- The number of columns of an item. -/
def itemAr : EF.Item → ℕ
  | .table t => t.columns.length
  | .let_ d => d.params.length
  | .agg d => d.columns.length
  | .top d => d.columns.length

omit hC in
theorem mapM_len {f : α → LM β} : ∀ {es : List α} {s t : St} {r : List β}, Runs (es.mapM f) s r t → r.length = es.length
  | [], _, _, _, h => by rw [List.mapM_nil] at h; obtain ⟨rfl, -⟩ := runs_pure h; rfl
  | e :: es, _, _, _, h => by
    rw [List.mapM_cons] at h
    obtain ⟨_, _, -, h⟩ := runs_bind h
    obtain ⟨_, _, h1, h⟩ := runs_bind h
    obtain ⟨rfl, -⟩ := runs_pure h
    simp [mapM_len h1]

theorem k_item (it : EF.Item) (hn : N it.defName (itemAr it)) (acc : ItemsAcc) : K N (item acc it) := by
  have h2 := k_clause hC
  have h3 := k_removeClause hC
  cases it with
  | table t => unfold item; dsimp only; walk; all_goals first | exact h2 _ _ _ | exact h3 _ _ _
  | let_ d =>
    unfold item; dsimp only
    split
    · refine k_bind' (by walk) fun _ args _ ha => ?_
      have h1 := fun c => k_relation (N := N) (r := .test args c) (n := d.name) (by show N _ args.length; rw [mapM_len ha]; exact hn)
      walk; all_goals first | exact h2 _ _ _ | exact h1 _
    · refine k_bind' (by walk) fun _ cols _ ha => ?_
      have h1 := k_relation (N := N) (r := .rows cols.length false) (n := d.name) (by show N _ cols.length; rw [mapM_len ha]; exact hn)
      walk; all_goals exact h2 _ _ _
  | agg d =>
    have := k_aggregation hC (hn : N d.name d.columns.length)
    unfold item; dsimp only; walk; all_goals exact this _ _ _ _ _ _ _
  | top d =>
    have := k_aggregation hC (hn : N d.name d.columns.length)
    unfold item; dsimp only; walk; all_goals exact this _ _ _ _ _ _ _

theorem k_items : ∀ (its : List EF.Item) (_ : ∀ it ∈ its, N it.defName (itemAr it)) (acc : ItemsAcc), K N (Load.items its acc)
  | [], _, _ => by unfold Load.items; walk
  | it :: its, h, acc => by
    unfold Load.items
    exact k_bind (k_item hC it (h it (.head _)) acc) fun _ => k_items its (fun i hi => h i (.tail _ hi)) _

theorem k_ruleExcuse (r : EF.RuleDef) (c : Core.Clause) (ex : Array (List Core.Clause)) : K N (ruleExcuse r c ex) := by
  have h := k_excuses hC
  unfold ruleExcuse; walk
  all_goals exact h _ _ _

theorem k_rule (rules : Array EF.RuleDef) (ex : Array (List Core.Clause)) (i : ℕ) : K N (rule rules ex i) := by
  have h1 := k_clause hC
  have h2 := k_ruleExcuse hC
  have h3 : ∀ r e, K N (ruleWhen r e) := by intro r e; unfold ruleWhen whenOf checkWhen; walk
  have h4 : ∀ n, K N (ruleEventCheck n) := by intro n; unfold ruleEventCheck; walk
  unfold rule; walk
  all_goals first | exact h1 _ _ _ | exact h2 _ _ _ | exact h3 _ _ | exact h4 _ | exact k_term _

theorem k_ruleList (rules : Array EF.RuleDef) : ∀ (is : List ℕ) (ex : Array (List Core.Clause)) (out : Array Core.Rule),
    K N (ruleList rules is ex out)
  | [], _, _ => by unfold ruleList; walk
  | i :: is, ex, out => by
    unfold ruleList
    exact k_bind (k_rule hC rules ex i) fun _ => k_ruleList rules is _ _

theorem k_sectionList (rules : Array EF.RuleDef) : ∀ (ss : List (Bool × List ℕ)) (ex : Array (List Core.Clause))
    (secs : Array Core.Section), K N (sectionList rules ss ex secs)
  | [], _, _ => by unfold sectionList; walk
  | s :: ss, ex, secs => by
    unfold sectionList
    exact k_bind (k_ruleList hC rules _ ex _) fun _ => k_sectionList rules ss _ _

omit hC in
theorem k_setOrders : ∀ L : List (String × List ℕ), K N (setOrders L)
  | [] => by unfold setOrders; walk
  | _ :: L => by have := k_setOrders L; unfold setOrders; walk

omit hC in
theorem k_declare : ∀ L : List (String × Core.Rel), (∀ d ∈ L, N d.1 (relAr d.2)) → K N (declare L)
  | [], _ => by unfold declare; walk
  | (n, r) :: L, h => by
    unfold declare
    exact k_bind (k_map (k_relation (h _ (.head _)))) fun _ => k_declare L fun d hd => h d (.tail _ hd)

theorem k_declareTests : ∀ ops : List EF.Cmp, K N (declareTests ops)
  | [] => by unfold declareTests; walk
  | op :: ops => by unfold declareTests; exact k_bind (k_map (k_test hC op)) fun _ => k_declareTests ops

theorem k_declareBuiltins : ∀ L : List String, (∀ n ∈ L, N n 1) → K N (declareBuiltins L)
  | [], _ => by unfold declareBuiltins; exact k_declareTests hC _
  | n :: L, h => by
    have h1 := k_relation (r := .rows 1 false) (h n (.head _))
    have h2 := k_declareBuiltins L fun m hm => h m (.tail _ hm)
    have h3 : K N (discard (relation n (Core.Rel.rows 1 false))) := k_map h1
    unfold declareBuiltins; walk

end

/-! ### The names of a loaded program -/

/-- Where the names of a loaded program come from. -/
def Source (pg : EF.Program) (n : String) : Prop :=
  n ∈ pg.eventDecls.map (·.name) ∨ n ∈ ["tp", "ts", "_tp"] ∨ n ∈ pg.tables.map (·.name) ∨ n ∈ pg.items.map EF.Item.defName ∨
    ∃ op, n = cmpName op

/-- Where they come from, with the arities of their relations. -/
def SourceAr (pg : EF.Program) (n : String) (a : ℕ) : Prop :=
  (∃ e ∈ pg.eventDecls, e.name = n ∧ e.types.length = a) ∨ (n ∈ ["tp", "ts", "_tp"] ∧ a = 1) ∨
    (∃ t ∈ pg.tables, t.name = n ∧ t.columns.length = a) ∨ (∃ it ∈ pg.items, it.defName = n ∧ itemAr it = a) ∨
    ∃ op, n = cmpName op ∧ a = 2

/-- The whole run. -/
theorem keep_load {sf : St} (hgo : (loadGo pg).run {} = .ok (l, sf)) : Keep (SourceAr pg) {} sf := by
  have hC : Cmps (SourceAr pg) := fun op => .inr (.inr (.inr (.inr ⟨op, rfl, rfl⟩)))
  have hR : Runs (loadGo pg) {} l sf := hgo
  unfold loadGo at hR
  obtain ⟨os, t1, h1, h2⟩ := runs_bind hR
  obtain ⟨-, rfl⟩ := runs_lift h1
  obtain ⟨_, t2, h3, h4⟩ := runs_bind h2
  obtain ⟨_, t3, h5, h6⟩ := runs_bind h4
  obtain ⟨_, t4, h7, h8⟩ := runs_bind h6
  obtain ⟨_, t5, h9, h10⟩ := runs_bind h8
  obtain ⟨acc, t6, h11, h12⟩ := runs_bind h10
  obtain ⟨⟨ex, secs⟩, t7, h13, h14⟩ := runs_bind h12
  obtain ⟨s, t8, h15, h16⟩ := runs_bind h14
  obtain ⟨rfl, rfl⟩ := runs_get h15
  obtain ⟨-, rfl⟩ := runs_pure h16
  exact (k_setOrders (N := SourceAr pg) _ _ _ _ h3).trans <|
    (k_declare _ (fun d hd => by
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 hd; exact .inl ⟨e, he, rfl, rfl⟩) _ _ _ h5).trans <|
    (k_declareBuiltins hC _ (fun n hn => .inr (.inl ⟨hn, rfl⟩)) _ _ _ h7).trans <|
    (k_declare _ (fun d hd => by
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 hd; exact .inr (.inr (.inl ⟨e, he, rfl, rfl⟩))) _ _ _ h9).trans <|
    (k_items hC _ (fun it hit => .inr (.inr (.inr (.inl ⟨it, hit, rfl, rfl⟩)))) _ _ _ _ h11).trans
      (k_sectionList hC _ _ _ _ _ _ _ h13)

/-- **The arity of each relation of a loaded program** is that of its declaration, table or item. -/
theorem widths_load {sf : St} (hgo : (loadGo pg).run {} = .ok (l, sf)) {p : ℕ} {n : String} {r : Core.Rel}
    (hn : sf.names[p]? = some n) (hr : sf.rels[p]? = some r) : SourceAr pg n (relAr r) :=
  (((keep_load hgo).2.1 rfl).2 p n r hn hr).elim (fun h => by simp at h) id

theorem names_load (h : Load.load pg = .ok l) : ∀ n ∈ l.names, Source pg n := by
  obtain ⟨-, sf, -, -, -, -, -, -, -, -, -, -, -, -, -, hgo⟩ := load_full h
  rw [(loadGo_out hgo).1]
  intro n hn
  obtain ⟨p, hp, rfl⟩ := List.getElem_of_mem hn
  have hp' : p < sf.names.size := by simpa using hp
  have hs := ((keep_load hgo).2.1 rfl).1
  have := widths_load hgo (p := p) (n := sf.names.toList[p]) (r := sf.rels[p]'(hs ▸ hp')) (by simp [hp']) (by simp [hs ▸ hp'])
  rcases this with ⟨e, he, h, -⟩ | ⟨h, -⟩ | ⟨e, he, h, -⟩ | ⟨e, he, h, -⟩ | ⟨op, h, -⟩
  · exact .inl (List.mem_map.2 ⟨e, he, h⟩)
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl (List.mem_map.2 ⟨e, he, h⟩)))
  · exact .inr (.inr (.inr (.inl (List.mem_map.2 ⟨e, he, h⟩))))
  · exact .inr (.inr (.inr (.inr ⟨op, h⟩)))

/-- Check 16. -/
theorem namesApart_load {sf : St} (hgo : (loadGo pg).run {} = .ok (l, sf)) : Arity.namesApart sf = true := by
  have h : Placed sf := (keep_load hgo).2.2 (fun p n h => by simp at h)
  unfold Arity.namesApart
  refine List.all_eq_true.2 fun ⟨n, p⟩ hx => ?_
  rw [List.mem_zipIdx_iff_getElem?, Array.getElem?_toList] at hx
  simpa using h p n hx

/-! ### Check 11 -/

theorem declareTests_rows : ∀ {ops : List EF.Cmp} {s t : St} {u : Unit}, Runs (declareTests ops) s u t → Ok s → TestRow s →
    TestRow t ∧ Ok t ∧ (∀ op, (∃ p, CmpIs s op p) ∨ op ∈ ops → ∃ p, CmpIs t op p)
  | [], s, t, u, h, hs, hr => by
    simp only [declareTests] at h; obtain ⟨-, rfl⟩ := runs_pure h
    exact ⟨hr, hs, fun _ h => h.elim id fun h => by cases h⟩
  | op :: ops, s, t, u, h, hs, hr => by
    simp only [declareTests] at h
    obtain ⟨_, t1, h1, h2⟩ := runs_bind h
    obtain ⟨p, hp, -⟩ := runs_map h1
    obtain ⟨hle, hok, hq, -⟩ := test_le hp hs
    obtain ⟨a, b, c⟩ := declareTests_rows h2 hok (test_row hp hs hr)
    refine ⟨a, b, fun op' h => c op' ?_⟩
    rcases h with ⟨q, h⟩ | h
    · exact .inl ⟨q, cmpIs_le hle h⟩
    · rcases List.mem_cons.1 h with rfl | h
      · exact .inl ⟨p, hq⟩
      · exact .inr h

theorem relation_tests {n : String} {r : Core.Rel} {s t : St} {p : ℕ} (h : Runs (Load.relation n r) s p t) : t.tests = s.tests := by
  unfold Load.relation at h
  obtain ⟨s', t1, hg, h2⟩ := runs_bind h
  obtain ⟨rfl, rfl⟩ := runs_get hg
  dsimp only at h2
  split at h2
  · obtain ⟨_, _, h3, -⟩ := runs_bind h2; exact (runs_throw h3).elim
  obtain ⟨_, t2, h3, h4⟩ := runs_bind h2
  obtain ⟨-, rfl⟩ := runs_pure h3
  simp only [Runs, StateT.run, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, pure,
    Except.pure, Except.ok.injEq, Prod.mk.injEq] at h4
  obtain ⟨rfl, rfl⟩ := h4
  rfl

theorem relation_row {n : String} {r : Core.Rel} {s t : St} {p : ℕ} (h : Runs (Load.relation n r) s p t) (hs : Ok s) (hr : TestRow s) :
    TestRow t := by
  obtain ⟨hle, -, -, -, htr, -⟩ := relation_le h hs
  intro e he
  rw [htr] at he
  obtain ⟨f, h1, h2⟩ := hr e he
  exact ⟨f, hle.rels _ _ h1, by rw [relation_tests h]; exact h2⟩

theorem declare_rows : ∀ {L : List (String × Core.Rel)} {s t : St} {u : Unit}, Runs (declare L) s u t → Ok s → TestRow s → TestRow t
  | [], s, t, u, h, _, hr => by simp only [declare] at h; obtain ⟨-, rfl⟩ := runs_pure h; exact hr
  | (n, r) :: L, s, t, u, h, hs, hr => by
    simp only [declare] at h
    obtain ⟨_, t1, h1, h2⟩ := runs_bind h
    obtain ⟨p, hp, -⟩ := runs_map h1
    exact declare_rows h2 (relation_step hp hs).2.1 (relation_row hp hs hr)

theorem declareBuiltins_rows : ∀ {L : List String} {s t : St} {u : Unit}, Runs (declareBuiltins L) s u t → Ok s → TestRow s →
    TestRow t ∧ ∀ op, ∃ p, CmpIs t op p
  | [], s, t, u, h, hs, hr => by
    simp only [declareBuiltins] at h
    obtain ⟨a, -, c⟩ := declareTests_rows h hs hr
    exact ⟨a, fun op => c op (.inr (by cases op <;> simp))⟩
  | n :: L, s, t, u, h, hs, hr => by
    simp only [declareBuiltins] at h
    obtain ⟨s', t1, hg, h2⟩ := runs_bind h
    obtain ⟨rfl, rfl⟩ := runs_get hg
    split at h2
    · obtain ⟨_, t2, h3, h4⟩ := runs_bind h2
      obtain ⟨p, hp, -⟩ := runs_map h3
      exact declareBuiltins_rows h4 (relation_step hp hs).2.1 (relation_row hp hs hr)
    · obtain ⟨_, t2, h3, h4⟩ := runs_bind h2
      obtain ⟨-, rfl⟩ := runs_pure h3
      exact declareBuiltins_rows h4 hs hr

/-- Check 11, for the state `sf` that the loader ends in. -/
theorem cmpsOk_load {sf : St} (h : Load.load pg = .ok l) (hgo : (loadGo pg).run {} = .ok (l, sf)) :
    RunCheck.cmpsOk sf l = true := by
  obtain ⟨-, sf', -, -, hokf, hrels, -, -, -, -, -, -, -, -, -, hgo'⟩ := load_full h
  rw [hgo] at hgo'; cases hgo'
  have hR : Runs (loadGo pg) {} l sf := hgo
  unfold loadGo at hR
  obtain ⟨os, t1, h1, h2⟩ := runs_bind hR
  obtain ⟨-, rfl⟩ := runs_lift h1
  obtain ⟨_, t2, h3, h4⟩ := runs_bind h2
  have hok2 := setOrders_ok h3 ok_init
  have r2 : TestRow t2 := by
    have : t2.testRels = [] := by
      clear h1 h2 h4 hR
      have : ∀ (L : List (String × List ℕ)) (s t : St) (u : Unit), Runs (setOrders L) s u t → t.testRels = s.testRels := by
        intro L
        induction L with
        | nil => intro s t u h; simp only [setOrders] at h; obtain ⟨-, rfl⟩ := runs_pure h; rfl
        | cons e L ih =>
          obtain ⟨n, o⟩ := e
          intro s t u h
          simp only [setOrders] at h
          obtain ⟨s', t', hg, h2⟩ := runs_bind h
          obtain ⟨rfl, rfl⟩ := runs_get hg
          split at h2
          · obtain ⟨_, _, h3, -⟩ := runs_bind h2; exact (runs_throw h3).elim
          · obtain ⟨_, t2, h3, h4⟩ := runs_bind h2
            obtain ⟨-, rfl⟩ := runs_pure h3
            obtain ⟨_, t3, h5, h6⟩ := runs_bind h4
            obtain rfl := runs_modify h5
            rw [ih _ _ _ h6]
      exact this _ _ _ _ h3
    intro e he; rw [this] at he; cases he
  obtain ⟨_, t3, h5, h6⟩ := runs_bind h4
  have hok3 := (declare_step h5 hok2).2.1
  obtain ⟨_, t4, h7, h8⟩ := runs_bind h6
  obtain ⟨r4, c4⟩ := declareBuiltins_rows h7 hok3 (declare_rows h5 hok2 r2)
  have hok4 := (declareBuiltins_step h7 hok3).2.1
  obtain ⟨_, t5, h9, h10⟩ := runs_bind h8
  obtain ⟨acc, t6, h11, h12⟩ := runs_bind h10
  obtain ⟨⟨ex, secs⟩, t7, h13, h14⟩ := runs_bind h12
  obtain ⟨s, t8, h15, h16⟩ := runs_bind h14
  obtain ⟨rfl, rfl⟩ := runs_get h15
  obtain ⟨-, rfl⟩ := runs_pure h16
  have hC : Cmps fun _ _ => True := fun _ => trivial
  have k := (k_declare (N := fun _ _ => True) _ (fun _ _ => trivial) _ _ _ h9).trans <|
    (k_items hC _ (fun _ _ => trivial) _ _ _ _ h11).trans (k_sectionList hC _ _ _ _ _ _ _ h13)
  obtain ⟨hle, -, -⟩ := ((declare_step h9).trans ((items_step h11).trans (sectionList_step h13))) hok4
  unfold RunCheck.cmpsOk
  refine List.all_eq_true.2 fun op _ => ?_
  obtain ⟨p, q, hq⟩ := c4 op
  have hn := hle.numbers _ _ (hok4.cmpNum _ _ _ hq)
  obtain ⟨f, e1, e2⟩ := r4 _ (mem_find hq)
  unfold RunCheck.cmpOk
  rw [hn]
  simp only [(loadGo_out hgo).1, (loadGo_out hgo).2.2, hrels, Array.getElem?_toList, hle.rels _ _ e1, k.1.1 _ _ e2, hokf.numName _ _ hn]
  cases op <;> rfl

#print axioms namesOk_load
#print axioms checksOk_load
#print axioms cmpsOk_load
#print axioms names_load
#print axioms widths_load
#print axioms namesApart_load

end EnfflashVerified.Checks
