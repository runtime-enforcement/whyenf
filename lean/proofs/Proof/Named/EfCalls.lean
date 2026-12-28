/-
  **Every number of a function or a comparison in a loaded `.ef` program is in its table** (`callNums_load`, `checks_load`).
  For policies the compiler checks this again (`RunCheck.callNumsOk`, `RunCheck.checksOk`); for `.ef` files it follows from
  the loader, which gives numbers only to what it puts into the tables.
-/
import Proof.Compiler.LoadRules
import Efc.RunCheck
import Proof.Named.EfClause

namespace EnfflashVerified.LoadNums
open Efc Efc.Load LoadProof Efc.Arity Efc.RunCheck

/-- The functions in `ts` have numbers below `n`. -/
def Below (n : ℕ) (ts : List Core.Term) : Prop := ∀ t ∈ ts, ∀ q ∈ termApps t, q.1 < n

theorem Below.mono {n m : ℕ} {ts : List Core.Term} (h : Below n ts) (hm : n ≤ m) : Below m ts :=
  fun t ht q hq => (h t ht q hq).trans_le hm

theorem below_nil {n : ℕ} : Below n [] := fun _ h => by cases h

theorem below_append {n : ℕ} {a b : List Core.Term} : Below n (a ++ b) ↔ Below n a ∧ Below n b := by
  simp only [Below, List.mem_append, or_imp, forall_and]

theorem below_cons {n : ℕ} {a : Core.Term} {b : List Core.Term} : Below n (a :: b) ↔ (∀ q ∈ termApps a, q.1 < n) ∧ Below n b := by
  simp only [Below, List.mem_cons, forall_eq_or_imp]

theorem mem_termsApps {q : ℕ × ℕ} : ∀ {ts : List Core.Term}, q ∈ termsApps ts → ∃ t ∈ ts, q ∈ termApps t
  | [], h => by simp [termsApps] at h
  | t :: ts, h => by
    rw [termsApps, List.mem_append] at h
    rcases h with h | h
    · exact ⟨t, .head _, h⟩
    · obtain ⟨t', h1, h2⟩ := mem_termsApps h; exact ⟨t', .tail _ h1, h2⟩

/-- The relations of the state use numbers of its tables, and `J` holds for the filter lets (all of them, or for example
    those that were there before). -/
def InvJ (J : Core.Rel → Prop) (s : St) : Prop := ∀ r ∈ s.rels, match r with
  | .check k => k < s.tests.size
  | .rows .. => True
  | .test a c => Below s.calls.size (relTerms (.test a c)) ∧ J (.test a c)

variable {J : Core.Rel → Prop}

local notation "Inv" => InvJ J

theorem InvJ.mono {s t : St} (h : Inv s) (hr : t.rels = s.rels) (h1 : s.calls.size ≤ t.calls.size) (h2 : s.tests.size ≤ t.tests.size) : Inv t := by
  intro r hr'
  rw [hr] at hr'
  have := h r hr'
  cases r with
  | check k => exact this.trans_le h2
  | rows => trivial
  | test => exact ⟨Below.mono this.1 h1, this.2⟩

/-- From a state with at least `n` functions, `m` keeps `Inv`, and gives a result with `P` for the number of functions then. -/
def TrJ {α : Type} (J : Core.Rel → Prop) (n : ℕ) (m : LM α) (P : ℕ → α → Prop) : Prop :=
  ∀ s a t, Runs m s a t → InvJ J s → n ≤ s.calls.size → InvJ J t ∧ s.calls.size ≤ t.calls.size ∧ P t.calls.size a

local notation "Tr" => TrJ J

variable {α β : Type} {n : ℕ}

theorem tr_bind {m : LM α} {f : α → LM β} {P : ℕ → α → Prop} {Q : ℕ → β → Prop} (h1 : Tr n m P)
    (h2 : ∀ a n', n ≤ n' → P n' a → Tr n' (f a) Q) : Tr n (m >>= f) Q := by
  intro s b u h hi hn
  obtain ⟨a, t, ha, hb⟩ := runs_bind h
  obtain ⟨i1, l1, p1⟩ := h1 s a t ha hi hn
  obtain ⟨i2, l2, p2⟩ := h2 a _ (hn.trans l1) p1 t b u hb i1 le_rfl
  exact ⟨i2, l1.trans l2, p2⟩

theorem tr_pure {a : α} {P : ℕ → α → Prop} (h : ∀ m, n ≤ m → P m a) : Tr n (pure a : LM α) P := by
  intro s b t hr hi hn
  obtain ⟨rfl, rfl⟩ := runs_pure hr
  exact ⟨hi, le_rfl, h _ hn⟩

theorem tr_throw {e : String} {P : ℕ → α → Prop} : Tr n (throw e : LM α) P := fun _ _ _ h => (runs_throw h).elim

theorem tr_lift {e : Except String α} : Tr n (StateT.lift e : LM α) (fun _ _ => True) := by
  intro s b t hr hi _
  obtain ⟨-, rfl⟩ := runs_lift hr
  exact ⟨hi, le_rfl, trivial⟩

theorem tr_get : Tr n (get : LM St) (fun _ _ => True) := by
  intro s b t hr hi _
  obtain ⟨-, rfl⟩ := runs_get hr
  exact ⟨hi, le_rfl, trivial⟩

/-- A change that leaves the relations and the tables. -/
theorem tr_modify {f : St → St} (h : ∀ s, (f s).rels = s.rels ∧ (f s).calls = s.calls ∧ (f s).tests = s.tests) :
    Tr n (modify f : LM PUnit) (fun _ _ => True) := by
  intro s b t hr hi _
  obtain rfl := runs_modify hr
  obtain ⟨h1, h2, h3⟩ := h s
  exact ⟨hi.mono h1 (by rw [h2]) (by rw [h3]), by rw [h2], trivial⟩

theorem tr_mono {m : LM α} {P Q : ℕ → α → Prop} (h : Tr n m P) (hPQ : ∀ k a, P k a → Q k a) : Tr n m Q :=
  fun s a t hr hi hn => let ⟨h1, h2, h3⟩ := h s a t hr hi hn; ⟨h1, h2, hPQ _ _ h3⟩

theorem tr_any {m : LM α} {P : ℕ → α → Prop} (h : Tr n m P) : Tr n m (fun _ _ => True) := tr_mono h fun _ _ _ => trivial

theorem tr_map {m : LM α} {f : α → β} {Q : ℕ → β → Prop} (h : Tr n m fun k a => Q k (f a)) : Tr n (f <$> m) Q := by
  intro s b t hr hi hn
  obtain ⟨a, ha, rfl⟩ := runs_map hr
  exact h s a t ha hi hn

theorem tr_ite {c : Prop} [Decidable c] {a b : LM α} {P : ℕ → α → Prop} (h1 : Tr n a P) (h2 : Tr n b P) : Tr n (if c then a else b) P := by
  split <;> assumption

theorem tr_mapM {f : α → LM β} {P : ℕ → β → Prop} (hm : ∀ k k' b, P k b → k ≤ k' → P k' b) (h : ∀ k a, Tr k (f a) P) :
    ∀ (es : List α) (n : ℕ), Tr n (es.mapM f) fun k bs => ∀ b ∈ bs, P k b
  | [], n => by rw [List.mapM_nil]; exact tr_pure fun _ _ _ h => by cases h
  | a :: es, n => by
    rw [List.mapM_cons]
    refine tr_bind (h n a) fun b n1 _ hb => tr_bind (tr_mapM hm h es n1) fun bs n2 h2 hbs => tr_pure fun m hm' b' hb' => ?_
    rcases List.mem_cons.1 hb' with rfl | hb'
    · exact hm _ _ _ hb (h2.trans hm')
    · exact hm _ _ _ (hbs b' hb') hm'

abbrev Any {α : Type} : ℕ → α → Prop := fun _ _ => True

/-- One check: `throw`, or nothing. -/
macro "check" h:ident : tactic => `(tactic| first
  | with_reducible refine tr_bind (P := Any) tr_throw fun _ _ $h _ => ?_
  | with_reducible refine tr_bind (P := Any) (tr_pure fun _ _ => trivial) fun _ _ $h _ => ?_
  | (have $h := le_refl (0 : ℕ); skip))

/-! ## The loader -/

theorem tr_var (x : String) : Tr n (var x) Any := by
  intro s a t hr hi _
  unfold var at hr
  obtain ⟨s', t1, hg, h2⟩ := runs_bind hr
  obtain ⟨rfl, rfl⟩ := runs_get hg
  split at h2
  · obtain ⟨-, rfl⟩ := runs_pure h2; exact ⟨hi, le_rfl, trivial⟩
  · split at h2
    · obtain ⟨_, t2, h3, h4⟩ := runs_bind h2
      obtain rfl := runs_set h3
      obtain ⟨-, rfl⟩ := runs_pure h4
      exact ⟨hi.mono rfl le_rfl le_rfl, le_rfl, trivial⟩
    · exact (runs_throw h2).elim

theorem tr_fresh : Tr n fresh Any := by
  intro s a t hr hi _
  unfold fresh at hr
  obtain ⟨s', t1, hg, h2⟩ := runs_bind hr
  obtain ⟨rfl, rfl⟩ := runs_get hg
  split at h2
  · obtain ⟨_, t2, h3, h4⟩ := runs_bind h2
    obtain rfl := runs_set h3
    obtain ⟨-, rfl⟩ := runs_pure h4
    exact ⟨hi.mono rfl le_rfl le_rfl, le_rfl, trivial⟩
  · exact (runs_throw h2).elim

theorem tr_call (f : String) : Tr n (call f) fun k i => i < k := by
  intro s a t hr hi _
  unfold call at hr
  obtain ⟨s', t1, hg, h2⟩ := runs_bind hr
  obtain ⟨rfl, rfl⟩ := runs_get hg
  split at h2
  · rename_i i he
    obtain ⟨rfl, rfl⟩ := runs_pure h2
    exact ⟨hi, le_rfl, (Array.findIdx?_eq_some_iff_getElem.1 he).1⟩
  · obtain ⟨_, t2, h3, h4⟩ := runs_bind h2
    obtain rfl := runs_set h3
    obtain ⟨rfl, rfl⟩ := runs_pure h4
    exact ⟨hi.mono rfl (by simp) le_rfl, by simp, by simp⟩

mutual
theorem tr_term : ∀ (e : EF.TE) (n : ℕ), Tr n (Load.term e) fun k t => ∀ q ∈ termApps t, q.1 < k
  | .var x, n => by unfold Load.term; exact tr_map (tr_mono (tr_var x) fun _ _ _ _ h => by simp [termApps] at h)
  | .lit v, n => by unfold Load.term; exact tr_pure fun _ _ _ h => by simp [termApps] at h
  | .app f es, n => by
    unfold Load.term
    refine tr_bind (tr_call f) fun i n1 _ hi => tr_bind (tr_terms es n1) fun ts n2 h2 hts => tr_pure fun m hm q hq => ?_
    rw [termApps, List.mem_cons] at hq
    rcases hq with rfl | hq
    · exact (hi.trans_le h2).trans_le hm
    · obtain ⟨t, h3, h4⟩ := mem_termsApps hq; exact (hts t h3 q h4).trans_le hm
theorem tr_terms : ∀ (es : List EF.TE) (n : ℕ), Tr n (Load.terms es) Below
  | [], n => by unfold Load.terms; exact tr_pure fun _ _ => below_nil
  | e :: es, n => by
    unfold Load.terms
    exact tr_bind (tr_term e n) fun t n1 _ ht => tr_bind (tr_terms es n1) fun ts n2 h2 hts => tr_pure fun m hm =>
      below_cons.2 ⟨fun q hq => (ht q hq).trans_le (h2.trans hm), hts.mono hm⟩
end

theorem tr_relation (nm : String) (r : Core.Rel) (h : match r with | .check _ => False | .rows .. => True | .test a c => Below n (relTerms (.test a c)) ∧ J (.test a c)) :
    Tr n (relation nm r) Any := by
  intro s a t hr hi hn
  unfold relation at hr
  obtain ⟨s', t1, hg, h2⟩ := runs_bind hr
  obtain ⟨rfl, rfl⟩ := runs_get hg
  split at h2
  · obtain ⟨_, _, h3, -⟩ := runs_bind h2; exact (runs_throw h3).elim
  obtain ⟨_, t2, h3, h4⟩ := runs_bind h2
  obtain ⟨-, rfl⟩ := runs_pure h3
  simp only [Runs, StateT.run, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, pure, Except.pure, Except.ok.injEq,
    Prod.mk.injEq] at h4
  obtain ⟨-, rfl⟩ := h4
  refine ⟨fun r' hr' => ?_, le_rfl, trivial⟩
  rcases Array.mem_push.1 hr' with hr' | rfl
  · exact hi r' hr'
  · cases r' with
    | check k => exact h.elim
    | rows => trivial
    | test => exact ⟨Below.mono h.1 hn, h.2⟩

theorem tr_number (nm : String) : Tr n (Load.number nm) Any := by
  unfold Load.number
  refine tr_bind tr_get fun s n1 _ _ => ?_
  split
  · exact tr_pure fun _ _ => trivial
  · exact tr_throw

theorem tr_ordered {γ : Type} [Inhabited γ] (nm : String) (es : List γ) :
    Tr n (ordered nm es) Any := by
  unfold ordered
  refine tr_bind tr_get fun s n1 _ _ => ?_
  split
  · exact tr_pure fun _ _ => trivial
  · exact tr_ite (tr_pure fun _ _ => trivial) tr_throw

theorem tr_test (op : EF.Cmp) : Tr n (test op) Any := by
  intro s a t hr hi _
  unfold test at hr
  obtain ⟨s', t1, hg, h2⟩ := runs_bind hr
  obtain ⟨rfl, rfl⟩ := runs_get hg
  split at h2
  · obtain ⟨-, rfl⟩ := runs_pure h2; exact ⟨hi, le_rfl, trivial⟩
  obtain ⟨s', t1, hg', h2'⟩ := runs_bind h2
  obtain ⟨rfl, rfl⟩ := runs_get hg'
  obtain ⟨_, t2, h3, h4⟩ := runs_bind h2'
  obtain rfl := runs_modify h3
  obtain ⟨p, t3, h5, h6⟩ := runs_bind h4
  obtain ⟨_, t4, h7, h8⟩ := runs_bind h6
  obtain rfl := runs_modify h7
  obtain ⟨-, rfl⟩ := runs_pure h8
  unfold relation at h5
  obtain ⟨s', t1, hg, h2⟩ := runs_bind h5
  obtain ⟨rfl, rfl⟩ := runs_get hg
  split at h2
  · obtain ⟨_, _, h3, -⟩ := runs_bind h2; exact (runs_throw h3).elim
  obtain ⟨_, t2, h3, h4⟩ := runs_bind h2
  obtain ⟨-, rfl⟩ := runs_pure h3
  simp only [Runs, StateT.run, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, pure, Except.pure, Except.ok.injEq,
    Prod.mk.injEq] at h4
  obtain ⟨-, rfl⟩ := h4
  refine ⟨fun r' hr' => ?_, le_rfl, trivial⟩
  rcases Array.mem_push.1 hr' with hr' | rfl
  · have := hi r' hr'
    cases r' with
    | check k => exact Nat.lt_of_lt_of_le this (by simp)
    | rows => trivial
    | test => exact this
  · simp

theorem tr_read (p : ℕ) (rs : List ℕ) : Tr n (Load.read p rs) Any := by
  unfold Load.read
  exact tr_bind (tr_modify fun _ => ⟨rfl, rfl, rfl⟩) fun _ _ _ _ => tr_pure fun _ _ => trivial

theorem tr_filter : ∀ (f : EF.FE) (rs : List ℕ) (n : ℕ), Tr n (Load.filter rs f) fun k r => Below k (filterTerms r.1)
  | .bool true, rs, n => by unfold Load.filter; exact tr_pure fun _ _ => below_nil
  | .bool false, rs, n => by unfold Load.filter; exact tr_pure fun _ _ => below_nil
  | .lookup nm es, rs, n => by
    unfold Load.filter
    exact tr_bind (tr_number nm) fun p n1 _ _ => tr_bind (tr_read p rs) fun _ n2 _ _ => tr_bind (tr_ordered nm es) fun es' n3 _ _ =>
      tr_bind (tr_terms es' n3) fun ts n4 _ h => tr_pure fun m hm => h.mono hm
  | .cmp l op r, rs, n => by
    unfold Load.filter
    exact tr_bind (tr_test op) fun p n1 _ _ => tr_bind (tr_term l n1) fun a n2 _ ha => tr_bind (tr_term r n2) fun b n3 h3 hb =>
      tr_pure fun m hm => below_cons.2 ⟨fun q hq => (ha q hq).trans_le (h3.trans hm), below_cons.2 ⟨fun q hq => (hb q hq).trans_le hm, below_nil⟩⟩
  | .and f g, rs, n => by
    unfold Load.filter
    exact tr_bind (tr_filter f rs n) fun a n1 _ ha => tr_bind (tr_filter g a.2 n1) fun b n2 h2 hb => tr_pure fun m hm =>
      below_append.2 ⟨ha.mono (h2.trans hm), hb.mono hm⟩
  | .or f g, rs, n => by
    unfold Load.filter
    exact tr_bind (tr_filter f rs n) fun a n1 _ ha => tr_bind (tr_filter g a.2 n1) fun b n2 h2 hb => tr_pure fun m hm =>
      below_append.2 ⟨ha.mono (h2.trans hm), hb.mono hm⟩
  | .not f, rs, n => by
    unfold Load.filter
    exact tr_bind (tr_filter f rs n) fun a n1 _ ha => tr_pure fun m hm => ha.mono hm

theorem tr_patArg (a : EF.PA) : Tr n (patArg a) Any := by
  cases a <;> unfold patArg
  · exact tr_map (tr_any (tr_var _))
  · exact tr_pure fun _ _ => trivial
  · exact tr_map (tr_any tr_fresh)

theorem tr_patArgs : ∀ (es : List EF.PA) (n : ℕ), Tr n (patArgs es) Any
  | [], n => by unfold patArgs; exact tr_pure fun _ _ => trivial
  | a :: es, n => by
    unfold patArgs
    exact tr_bind (tr_patArg a) fun _ n1 _ _ => tr_bind (tr_patArgs es n1) fun _ _ _ _ => tr_pure fun _ _ => trivial

theorem tr_atom (rs : List ℕ) (g : EF.GP) : Tr n (atom rs g) Any := by
  cases g with
  | eqConst x v => unfold atom; exact tr_bind (tr_var x) fun _ _ _ _ => tr_pure fun _ _ => trivial
  | event ep =>
    unfold atom
    refine tr_bind (tr_number _) fun p n1 _ _ => tr_bind tr_get fun s n2 _ _ => ?_
    split
    · exact tr_bind (tr_pure (P := Any) fun _ _ => trivial) fun _ n3 _ _ => tr_bind (tr_read p rs) fun _ n4 _ _ =>
        tr_bind (tr_ordered _ _) fun es n5 _ _ => tr_bind (tr_patArgs es n5) fun _ _ _ _ => tr_pure fun _ _ => trivial
    · exact tr_bind (P := Any) tr_throw fun _ n3 _ _ => tr_bind (tr_read p rs) fun _ n4 _ _ =>
        tr_bind (tr_ordered _ _) fun es n5 _ _ => tr_bind (tr_patArgs es n5) fun _ _ _ _ => tr_pure fun _ _ => trivial

theorem tr_conjunction : ∀ (gs : List EF.GP) (rs : List ℕ) (n : ℕ), Tr n (conjunction rs gs) Any
  | [], rs, n => by unfold conjunction; exact tr_pure fun _ _ => trivial
  | g :: gs, rs, n => by
    unfold conjunction
    exact tr_bind (tr_atom rs g) fun a n1 _ _ => tr_bind (tr_conjunction gs a.2 n1) fun _ _ _ _ => tr_pure fun _ _ => trivial

theorem tr_conjunctions : ∀ (gs : List (List EF.GP)) (rs : List ℕ) (n : ℕ), Tr n (conjunctions rs gs) Any
  | [], rs, n => by unfold conjunctions; exact tr_pure fun _ _ => trivial
  | g :: gs, rs, n => by
    unfold conjunctions
    exact tr_bind (tr_conjunction g rs n) fun a n1 _ _ => tr_bind (tr_conjunctions gs a.2 n1) fun _ _ _ _ => tr_pure fun _ _ => trivial

/-- The body of `clause` after its checks. -/
theorem tr_clause (c : EF.EClause) (ps : List String) (rs : List ℕ) (n : ℕ) :
    Tr n (clause c ps rs) fun k r => Below k (filterTerms r.1.filter) := by
  have hb : ∀ n, Tr n (do
      let (guards, rs1) ← conjunctions rs ((guardFilterVariables c ps).patterns.filter (!·.isEmpty))
      let (f, rs') ← Load.filter rs1 (guardFilterVariables c ps).filter
      pure (({ guards, filter := f } : Core.Clause), rs')) fun k r => Below k (filterTerms r.1.filter) := fun n =>
    tr_bind (tr_conjunctions _ rs n) fun a n1 _ _ => tr_bind (tr_filter _ a.2 n1) fun f _ _ hf => tr_pure fun m hm => hf.mono hm
  unfold clause
  dsimp only
  split <;> check h1 <;> split <;> check h2 <;> exact hb _

def CBelow (n : ℕ) (cs : List Core.Clause) : Prop := ∀ c ∈ cs, Below n (filterTerms c.filter)

theorem CBelow.mono {n m : ℕ} {cs : List Core.Clause} (h : CBelow n cs) (hm : n ≤ m) : CBelow m cs := fun c hc => (h c hc).mono hm

theorem tr_excuses (env used : List String) : ∀ (f : EF.FE) (n : ℕ), Tr n (excuses env used f) CBelow
  | .and f g, n => by
    unfold excuses
    exact tr_bind (tr_excuses env used f n) fun a n1 _ ha => tr_bind (tr_excuses env used g n1) fun b n2 h2 hb => tr_pure fun m hm c hc =>
      (List.mem_append.1 hc).elim (ha.mono (h2.trans hm) c) (hb.mono hm c)
  | .not f, n => by
    unfold excuses
    exact tr_bind (tr_clause _ _ _ n) fun a n1 _ ha => tr_pure fun m hm c hc => by rw [List.mem_singleton.1 hc]; exact ha.mono hm
  | .bool _, n => by unfold excuses; exact tr_throw
  | .lookup _ _, n => by unfold excuses; exact tr_throw
  | .cmp _ _ _, n => by unfold excuses; exact tr_throw
  | .or _ _, n => by unfold excuses; exact tr_throw

theorem tr_vars (xs : List String) (n : ℕ) : Tr n (xs.mapM var) Any :=
  tr_any (tr_mapM (P := Any) (fun _ _ _ _ _ => trivial) (fun _ _ => tr_var _) xs n)

theorem tr_varsOf {γ : Type} (g : γ → String) (xs : List γ) (n : ℕ) : Tr n (xs.mapM fun x => var (g x)) Any :=
  tr_any (tr_mapM (P := Any) (fun _ _ _ _ _ => trivial) (fun _ _ => tr_var _) xs n)

theorem tr_args (es : List EF.TE) (n : ℕ) : Tr n (es.mapM Load.term) Below :=
  tr_mapM (P := fun k t => ∀ q ∈ termApps t, q.1 < k) (fun _ _ _ h hk q hq => (h q hq).trans_le hk) (fun k e => tr_term e k) es n

theorem tr_aggregation (nm : String) (cols : List (String × Ty)) (f : ℕ) (es : List EF.TE) (gs : List String) (res : List (String × Ty))
    (body : EF.EClause) (rs : List ℕ) (ex : List String) (n : ℕ) :
    Tr n (aggregation nm cols f es gs res body rs ex) fun k r => Below k (defTerms r.1) := by
  have hb : ∀ n (bv : List String), Tr n (do
      let args ← es.mapM Load.term
      let groups ← gs.mapM var
      let vars ← bv.mapM var
      let (body, reads) ← clause body [] rs
      let p ← relation nm (.rows cols.length false)
      pure (Core.Def.agg p f args groups vars body, reads)) fun k r => Below k (defTerms r.1) := fun n bv =>
    tr_bind (tr_args es n) fun ts n1 _ hts => tr_bind (tr_vars gs n1) fun _ n2 h2 _ => tr_bind (tr_vars bv n2) fun _ n3 h3 _ =>
      tr_bind (tr_clause body [] rs n3) fun c n4 h4 hc => tr_bind (tr_relation nm _ trivial) fun p n5 h5 _ => tr_pure fun m hm =>
        below_append.2 ⟨hts.mono (by omega), hc.mono (h5.trans hm)⟩
  unfold aggregation
  refine tr_bind tr_lift fun order n1 _ _ => tr_bind tr_get fun s n2 _ _ => ?_
  split <;> check h1 <;> refine tr_bind tr_lift fun bv n4 _ _ => ?_ <;> split <;> check h2 <;> exact hb _ bv

def DBelow (n : ℕ) (ds : Array Core.Def) : Prop := ∀ d ∈ ds, Below n (defTerms d)

theorem dbelow_push {n m : ℕ} {ds : Array Core.Def} {d : Core.Def} (h : DBelow n ds) (hm : n ≤ m) (hd : Below m (defTerms d)) :
    DBelow m (ds.push d) := fun d' hd' => (Array.mem_push.1 hd').elim (fun h' => (h d' h').mono hm) fun h' => h' ▸ hd

theorem tr_remove (c : EF.EClause) (t : EF.TableDef) (rs : List ℕ) (n : ℕ) :
    Tr n (removeClause c t rs) fun k r => Below k (filterTerms r.1.filter) := by
  unfold removeClause
  split <;> check h1 <;> exact tr_clause c [] rs _

/-- `J` is asked of the filter let that `it` may be. -/
theorem tr_item (acc : ItemsAcc) (it : EF.Item) (n : ℕ) (hJ : (∃ d, it = .let_ d ∧ d.isFilter = true) → ∀ a c, J (.test a c)) (h : DBelow n acc.defs) : Tr n (item acc it) fun k r => DBelow k r.defs := by
  have push : ∀ {d : Core.Def} (m : ℕ), n ≤ m → Below m (defTerms d) → DBelow m (acc.defs.push d) := fun m hm hd => dbelow_push h hm hd
  cases it with
  | table t =>
    rw [item]
    refine tr_bind tr_get fun s n1 h1 _ => tr_ite tr_throw ?_
    refine tr_bind (tr_number _) fun p n2 h2 _ => tr_bind (tr_varsOf _ _ _) fun cols n3 h3 _ => tr_bind (tr_clause _ _ _ _) fun a n4 h4 ha => ?_
    split
    split
    · by_cases hc : t.remove.isSome = true
      · simp only [hc, if_true]; exact tr_bind (P := Any) tr_throw fun _ n5 h5 _ => tr_pure fun m hm => by
          refine push m (by omega) ?_
          exact ha.mono (by omega)
      · simp only [hc, if_false]; exact tr_pure fun m hm => by
          refine push m (by omega) ?_
          exact ha.mono (by omega)
    · cases t.remove with
      | none =>
        refine tr_bind (P := fun _ (r : Option Core.Clause × List ℕ) => r.1 = none) (tr_pure fun _ _ => rfl) fun r n5 h5 hr => tr_pure fun m hm => ?_
        refine push m (by omega) ?_
        exact below_append.2 ⟨ha.mono (by omega), by rw [hr]; exact below_nil⟩
      | some c =>
        refine tr_bind (tr_remove _ _ _ _) fun r n5 h5 hr =>
          tr_bind (P := fun k (r : Option Core.Clause × List ℕ) => Below k (r.1.toList.flatMap (filterTerms ·.filter)))
            (tr_pure fun m hm => by simpa using hr.mono hm) fun r n6 h6 hr => tr_pure fun m hm => ?_
        refine push m (by omega) ?_
        exact below_append.2 ⟨ha.mono (by omega), hr.mono hm⟩
  | let_ d =>
    rw [item]
    split
    · rename_i hflt
      refine tr_bind (P := Any) (tr_any (tr_mapM (P := Any) (fun _ _ _ _ _ => trivial) (fun _ _ => tr_map (tr_any (tr_var _))) _ _)) fun args n1 h1 _ => ?_
      refine tr_bind (tr_clause _ _ _ _) fun b n2 h2 hb => tr_bind (tr_relation _ _ ⟨hb, hJ ⟨d, rfl, hflt⟩ _ _⟩) fun p n3 h3 _ => ?_
      exact tr_bind (tr_modify fun _ => ⟨rfl, rfl, rfl⟩) fun _ n4 h4 _ => tr_pure fun m hm d hd => (h d hd).mono (by omega)
    · exact tr_bind (tr_varsOf _ _ _) fun cols n1 h1 _ => tr_bind (tr_clause _ _ _ _) fun b n2 h2 hb => tr_bind (tr_relation _ _ trivial) fun p n3 h3 _ =>
        tr_pure fun m hm => push m (by omega) (hb.mono (by omega))
  | agg d => unfold item; exact tr_bind (tr_aggregation _ _ _ _ _ _ _ _ _ _) fun a n1 h1 ha => tr_pure fun m hm => push m (by omega) (ha.mono hm)
  | top d => unfold item; exact tr_bind (tr_aggregation _ _ _ _ _ _ _ _ _ _) fun a n1 h1 ha => tr_pure fun m hm => push m (by omega) (ha.mono hm)

theorem tr_items (hJ : ∀ a c, J (.test a c)) : ∀ (its : List EF.Item) (acc : ItemsAcc) (n : ℕ), DBelow n acc.defs → Tr n (Load.items its acc) fun k r => DBelow k r.defs
  | [], acc, n, h => by unfold Load.items; exact tr_pure fun m hm d hd => (h d hd).mono hm
  | it :: its, acc, n, h => by unfold Load.items; exact tr_bind (tr_item acc it n (fun _ => hJ) h) fun a n1 _ ha => tr_items hJ its a n1 ha

def EBelow (n : ℕ) (ex : Array (List Core.Clause)) : Prop := ∀ cs ∈ ex, CBelow n cs

theorem EBelow.mono {n m : ℕ} {ex : Array (List Core.Clause)} (h : EBelow n ex) (hm : n ≤ m) : EBelow m ex := fun c hc => (h c hc).mono hm

theorem tr_ruleExcuse (r : EF.RuleDef) (tr : Core.Clause) (ex : Array (List Core.Clause)) (n : ℕ) (h : EBelow n ex) :
    Tr n (ruleExcuse r tr ex) fun k r => EBelow k r.2 := by
  unfold ruleExcuse
  split
  · rename_i f _
    have hb : ∀ n, EBelow n ex → Tr n (do
        let cs ← excuses (r.trigger.patterns.flatMap guardVars) (feVars r.trigger.filter) f
        let ks ← (feVars f).mapM var
        if !((feVars f).zip ks).all (fun (x, k) => x == "_held" || (firstNums tr).contains k) then
          throw "an excuse has a variable that its trigger does not bind"
        let excuseList := ex.push cs
        pure (excuseList.size - 1, excuseList)) fun k r => EBelow k r.2 := fun n h => by
      refine tr_bind (tr_excuses _ _ f n) fun cs n1 h1 hcs => tr_bind (tr_vars _ n1) fun ks n2 h2 _ => ?_
      have hp : ∀ m, n2 ≤ m → EBelow m (ex.push cs) := fun m hm cs' hc =>
        (Array.mem_push.1 hc).elim (fun h' => (h cs' h').mono (by omega)) fun h' => h' ▸ hcs.mono (by omega)
      split
      · check h3; exact tr_pure fun m hm => hp m (by omega)
      · check h3; exact tr_pure fun m hm => hp m (by omega)
    split
    · check h1; exact hb _ (h.mono h1)
    · check h1; first | exact hb _ h | exact hb _ (h.mono h1)
  · exact tr_pure fun m hm => h.mono hm

theorem tr_ruleWhen (r : EF.RuleDef) (e : ℕ) : Tr n (ruleWhen r e) Any := by
  unfold ruleWhen
  refine tr_bind (P := Any) ?_ fun w n1 _ _ => tr_bind (P := Any) ?_ fun _ _ _ _ => tr_pure fun _ _ => trivial
  · unfold whenOf; split <;> first | exact tr_pure fun _ _ => trivial | exact tr_throw
  · unfold checkWhen; exact tr_ite tr_throw (tr_pure fun _ _ => trivial)

def RBelow (n : ℕ) (r : Core.Rule) : Prop := Below n (r.args ++ filterTerms r.trigger.filter)

theorem tr_rule (rules : Array EF.RuleDef) (ex : Array (List Core.Clause)) (i n : ℕ) (h : EBelow n ex) :
    Tr n (rule rules ex i) fun k r => RBelow k r.1 ∧ EBelow k r.2 := by
  unfold rule
  split
  · refine tr_bind (tr_clause _ _ _ n) fun c n1 h1 hc => tr_bind (tr_ruleExcuse _ _ ex n1 (h.mono h1)) fun e n2 h2 he =>
      tr_bind (tr_ruleWhen _ _) fun w n3 h3 _ => tr_bind (tr_number _) fun ev n4 h4 _ => tr_bind (P := Any) ?_ fun _ n5 h5 _ =>
      tr_bind (tr_args _ n5) fun es n6 h6 has => tr_pure fun m hm => ⟨below_append.2 ⟨has.mono hm, hc.mono (by omega)⟩, he.mono (by omega)⟩
    unfold ruleEventCheck
    exact tr_bind tr_get fun s n1 _ _ => tr_ite tr_throw (tr_pure fun _ _ => trivial)
  · exact tr_throw

theorem tr_ruleList (rules : Array EF.RuleDef) : ∀ (is : List ℕ) (ex : Array (List Core.Clause)) (out : Array Core.Rule) (n : ℕ), EBelow n ex →
    (∀ r ∈ out, RBelow n r) → Tr n (ruleList rules is ex out) fun k r => EBelow k r.1 ∧ ∀ x ∈ r.2, RBelow k x
  | [], ex, out, n, h, ho => by unfold ruleList; exact tr_pure fun m hm => ⟨h.mono hm, fun r hr => Below.mono (ho r hr) hm⟩
  | i :: is, ex, out, n, h, ho => by
    unfold ruleList
    exact tr_bind (tr_rule rules ex i n h) fun r n1 h1 hr => tr_ruleList rules is r.2 _ n1 hr.2 fun x hx =>
      (Array.mem_push.1 hx).elim (fun h' => Below.mono (ho x h') h1) fun h' => h' ▸ hr.1

theorem tr_sectionList (rules : Array EF.RuleDef) : ∀ (ss : List (Bool × List ℕ)) (ex : Array (List Core.Clause)) (out : Array Core.Section) (n : ℕ),
    EBelow n ex → (∀ s ∈ out, ∀ r ∈ s.rules, RBelow n r) →
    Tr n (sectionList rules ss ex out) fun k r => EBelow k r.1 ∧ ∀ s ∈ r.2, ∀ x ∈ s.rules, RBelow k x
  | [], ex, out, n, h, ho => by unfold sectionList; exact tr_pure fun m hm => ⟨h.mono hm, fun s hs r hr => Below.mono (ho s hs r hr) hm⟩
  | (fp, is) :: ss, ex, out, n, h, ho => by
    unfold sectionList
    exact tr_bind (tr_ruleList rules is ex #[] n h (by simp)) fun r n1 h1 hr => tr_sectionList rules ss r.1 _ n1 hr.1 fun s hs =>
      (Array.mem_push.1 hs).elim (fun h' x hx => Below.mono (ho s h' x hx) h1) fun h' x hx => hr.2 x (by simpa [h'] using hx)

theorem tr_setOrders : ∀ (os : List (String × List ℕ)) (n : ℕ), Tr n (setOrders os) Any
  | [], n => by unfold setOrders; exact tr_pure fun _ _ => trivial
  | (m, o) :: os, n => by
    unfold setOrders
    refine tr_bind tr_get fun s n1 _ _ => ?_
    have hb : ∀ n, Tr n (do modify (fun s : St => { s with orders := s.orders.set m o }); setOrders os) Any := fun n =>
      tr_bind (tr_modify fun _ => ⟨rfl, rfl, rfl⟩) fun _ n2 _ _ => tr_setOrders os n2
    split <;> check h1 <;> exact hb _

theorem tr_declare : ∀ (ds : List (String × Core.Rel)) (n : ℕ), (∀ d ∈ ds, ∃ w b, d.2 = .rows w b) → Tr n (declare ds) Any
  | [], n, _ => by unfold declare; exact tr_pure fun _ _ => trivial
  | (m, r) :: ds, n, h => by
    unfold declare
    obtain ⟨w, b, rfl⟩ := h _ (.head _)
    exact tr_bind (P := Any) (tr_map (tr_any (tr_relation m _ trivial))) fun _ n1 _ _ => tr_declare ds n1 fun d hd => h d (.tail _ hd)

theorem tr_declareTests : ∀ (ops : List EF.Cmp) (n : ℕ), Tr n (declareTests ops) Any
  | [], n => by unfold declareTests; exact tr_pure fun _ _ => trivial
  | op :: ops, n => by
    unfold declareTests
    exact tr_bind (P := Any) (tr_map (tr_any (tr_test op))) fun _ n1 _ _ => tr_declareTests ops n1

theorem tr_declareBuiltins : ∀ (ns : List String) (n : ℕ), Tr n (declareBuiltins ns) Any
  | [], n => by unfold declareBuiltins; exact tr_declareTests _ n
  | m :: ns, n => by
    unfold declareBuiltins
    refine tr_bind tr_get fun s n1 _ _ => ?_
    split
    · exact tr_bind (P := Any) (tr_map (tr_any (tr_relation m _ trivial))) fun _ n2 _ _ => tr_declareBuiltins ns n2
    · exact tr_declareBuiltins ns n1

/-- **What the loader makes uses only numbers of its tables.** -/
theorem nums_load {pg : EF.Program} {l : Core.Loaded} (h : Load.load pg = .ok l) : callNumsOk l = true ∧ checksOk l = true := by
  obtain ⟨-, sf, -, -, -, -, -, -, -, -, -, -, -, -, -, hgo⟩ := load_full h
  have hR : Runs (loadGo pg) {} l sf := hgo
  unfold loadGo at hR
  obtain ⟨os, t1, h1, h2⟩ := runs_bind hR
  have i0 : InvJ (fun _ => True) ({} : St) := fun r hr => by simp at hr
  obtain ⟨i1, -, -⟩ := tr_lift _ _ _ h1 i0 (Nat.zero_le _)
  obtain ⟨u1, t2, h3, h4⟩ := runs_bind h2
  obtain ⟨i2, -, -⟩ := tr_setOrders os 0 _ _ _ h3 i1 (Nat.zero_le _)
  obtain ⟨u2, t3, h5, h6⟩ := runs_bind h4
  obtain ⟨i3, -, -⟩ := tr_declare _ 0 (fun d hd => by obtain ⟨e, -, rfl⟩ := List.mem_map.1 hd; exact ⟨_, _, rfl⟩) _ _ _ h5 i2 (Nat.zero_le _)
  obtain ⟨u3, t4, h7, h8⟩ := runs_bind h6
  obtain ⟨i4, -, -⟩ := tr_declareBuiltins _ 0 _ _ _ h7 i3 (Nat.zero_le _)
  obtain ⟨u4, t5, h9, h10⟩ := runs_bind h8
  obtain ⟨i5, -, -⟩ := tr_declare _ 0 (fun d hd => by obtain ⟨e, -, rfl⟩ := List.mem_map.1 hd; exact ⟨_, _, rfl⟩) _ _ _ h9 i4 (Nat.zero_le _)
  obtain ⟨acc, t6, h11, h12⟩ := runs_bind h10
  obtain ⟨i6, -, hd⟩ := tr_items (fun _ _ => trivial) _ {} 0 (fun d hd => by simp at hd) _ _ _ h11 i5 (Nat.zero_le _)
  obtain ⟨⟨ex, secs⟩, t7, h13, h14⟩ := runs_bind h12
  obtain ⟨i7, hle, hex, hsec⟩ := tr_sectionList _ _ _ #[] 0 (fun cs hcs c hc => by simp at hcs; subst hcs; cases hc) (by simp) _ _ _ h13 i6 (Nat.zero_le _)
  obtain ⟨s, t8, h15, h16⟩ := runs_bind h14
  obtain ⟨rfl, rfl⟩ := runs_get h15
  obtain ⟨hl, rfl⟩ := runs_pure h16
  have e1 : l.prog.defs = acc.defs.toList := by rw [← hl]
  have e2 : l.rels = t8.rels.toList := by rw [← hl]
  have e3 : l.prog.sections = secs.toList := by rw [← hl]
  have e4 : l.prog.excuses = ex.toList := by rw [← hl]
  have e5 : l.calls = t8.calls.toList := by rw [← hl]
  have e6 : l.tests = t8.tests.toList := by rw [← hl]
  clear hl
  constructor
  · unfold callNumsOk
    have : Below t8.calls.size (allTerms l) := ?_
    · exact List.all_eq_true.2 fun t ht => List.all_eq_true.2 fun q hq => decide_eq_true (by simpa [e5] using this t ht q hq)
    unfold allTerms
    refine below_append.2 ⟨below_append.2 ⟨below_append.2 ⟨?_, ?_⟩, ?_⟩, ?_⟩
    · intro t ht
      obtain ⟨d, h1, h2⟩ := List.mem_flatMap.1 ht
      exact (hd d (by simpa [e1] using h1)).mono hle t h2
    · intro t ht
      obtain ⟨r, h1, h2⟩ := List.mem_flatMap.1 ht
      have := i7 r (by simpa [e2] using h1)
      cases r with
      | check => cases h2
      | rows => cases h2
      | test => exact this.1 t h2
    · intro t ht
      obtain ⟨r, h1, h2⟩ := List.mem_flatMap.1 ht
      obtain ⟨sec, h3, h4⟩ := List.mem_flatMap.1 h1
      exact hsec sec (by simpa [e3] using h3) r h4 t h2
    · intro t ht
      obtain ⟨cs, h1, h2⟩ := List.mem_flatMap.1 ht
      obtain ⟨c, h3, h4⟩ := List.mem_flatMap.1 h2
      exact hex cs (by simpa [e4] using h1) c h3 t h4
  · unfold checksOk
    refine List.all_eq_true.2 fun r hr => ?_
    have := i7 r (by simpa [e2] using hr)
    cases r with
    | check k => exact decide_eq_true (by simpa [e6] using this)
    | _ => rfl

end EnfflashVerified.LoadNums
