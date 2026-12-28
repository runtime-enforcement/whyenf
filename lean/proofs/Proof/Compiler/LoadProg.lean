/-
  The loader on a whole program (`Load.items`, `sectionList`): every step only extends the
  state and keeps the column orders, which the loader sets before any clause (`aggOrders`).
-/
import Proof.Compiler.Load
import Mathlib.Data.List.Forall2

namespace EnfflashVerified.LoadProof
open Efc Efc.Load

theorem relation_step {n : String} {r : Core.Rel} {s t : St} {p : Nat} (h : Runs (relation n r) s p t) :
    Step s t := fun hs => by
  obtain ⟨hle, _, _, hok, _, ho⟩ := relation_le h hs
  exact ⟨hle, hok, ho⟩

theorem runs_lift {α : Type} {e : Except String α} {a : α} {s t : St}
    (h : Runs (StateT.lift e : LM α) s a t) : e = .ok a ∧ t = s := by
  simp only [Runs, StateT.run, StateT.lift, bind, Except.bind] at h
  cases e with
  | error _ => cases h
  | ok x =>
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    exact ⟨by rw [h.1], h.2.symm⟩

theorem lift_step {α : Type} {e : Except String α} {a : α} {s t : St}
    (h : Runs (StateT.lift e : LM α) s a t) : Step s t := by
  obtain ⟨-, rfl⟩ := runs_lift h; exact Step.refl _

theorem mapM_step {α β : Type} {f : α → LM β} (hf : ∀ x s t b, Runs (f x) s b t → Step s t) :
    ∀ {xs : List α} {s t : St} {bs : List β}, Runs (xs.mapM f) s bs t → Step s t
  | [], s, t, bs, h => by
    simp only [List.mapM_nil] at h; exact pure_step h
  | x :: xs, s, t, bs, h => by
    simp only [List.mapM_cons] at h
    obtain ⟨b, t1, h1, h2⟩ := runs_bind h
    obtain ⟨bs', t2, h3, h4⟩ := runs_bind h2
    exact (hf x _ _ _ h1).trans ((mapM_step hf h3).trans (pure_step h4))

theorem throw_step {α : Type} {e : String} {s t : St} {a : α} (h : Runs (throw e : LM α) s a t) :
    Step s t := (runs_throw h).elim

theorem get_bind_step {α : Type} {f : St → LM α} {s t : St} {a : α}
    (hf : ∀ s' t' b, Runs (f s') s' b t' → Step s' t') (h : Runs (get >>= f) s a t) : Step s t := by
  obtain ⟨s', t1, hg, h2⟩ := runs_bind h
  obtain ⟨rfl, rfl⟩ := runs_get hg
  exact hf _ _ _ h2

theorem removeClause_step {c : EF.EClause} {td : EF.TableDef} {reads : List Nat} {s t : St}
    {r : Core.Clause × List Nat} (h : Runs (removeClause c td reads) s r t) : Step s t := by
  unfold removeClause at h
  split at h
  · obtain ⟨u, t1, hu, _⟩ := runs_bind h; exact (runs_throw hu).elim
  · obtain ⟨u, t1, hu, h2⟩ := runs_bind h
    obtain ⟨-, rfl⟩ := runs_pure hu
    exact clause_step h2

theorem aggregation_step {name : String} {columns : List (String × Efc.Ty)} {f : Nat} {args : List EF.TE}
    {groups : List String} {results : List (String × Efc.Ty)} {body : EF.EClause} {reads : List Nat}
    {expected : List String} {s t : St} {r : Core.Def × List Nat}
    (h : Runs (aggregation name columns f args groups results body reads expected) s r t) : Step s t := by
  unfold aggregation at h
  obtain ⟨o, t1, h1, h2⟩ := runs_bind h
  have s1 := lift_step h1
  obtain ⟨s', t2, hg, h3⟩ := runs_bind h2
  obtain ⟨rfl, rfl⟩ := runs_get hg
  dsimp only at h3
  split at h3
  · obtain ⟨u, t3, hu, _⟩ := runs_bind h3; exact (runs_throw hu).elim
  obtain ⟨u, t3, hu, h4⟩ := runs_bind h3
  obtain ⟨-, rfl⟩ := runs_pure hu
  obtain ⟨bv, t4, h5, h6⟩ := runs_bind h4
  split at h6
  · obtain ⟨u, t3, hu, _⟩ := runs_bind h6; exact (runs_throw hu).elim
  obtain ⟨u', t4', hu', h6⟩ := runs_bind h6
  obtain ⟨-, rfl⟩ := runs_pure hu'
  obtain ⟨as, t5, h7, h8⟩ := runs_bind h6
  obtain ⟨gs, t6, h9, h10⟩ := runs_bind h8
  obtain ⟨vs, t7, h11, h12⟩ := runs_bind h10
  obtain ⟨br, t8, h13, h14⟩ := runs_bind h12
  obtain ⟨p, t9, h15, h16⟩ := runs_bind h14
  exact s1.trans ((lift_step h5).trans ((mapM_step (fun _ _ _ _ h => term_step h) h7).trans
    ((mapM_step (fun _ _ _ _ h => var_step h) h9).trans ((mapM_step (fun _ _ _ _ h => var_step h) h11).trans
    ((clause_step h13).trans ((relation_step h15).trans (pure_step h16)))))))

theorem modify_step {f : St → St} (hf : ∀ s, f s = { s with testReads := (f s).testReads })
    {s t : St} {x : PUnit} (h : Runs (modify f : LM PUnit) s x t) : Step s t := by
  have := runs_modify h
  subst this
  rw [hf s]
  exact fun hs => ⟨⟨fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, ⟨[], by simp⟩,
    fun _ _ h => h, Nat.le_refl _⟩, ⟨hs.names, hs.vars, hs.apart, hs.bound, hs.varsInj, hs.numName, hs.cmpNum⟩, rfl⟩

theorem item_step {acc acc' : ItemsAcc} {it : EF.Item} {s t : St}
    (h : Runs (item acc it) s acc' t) : Step s t := by
  cases it with
  | table td =>
    simp only [item] at h
    obtain ⟨s', t0, hg, hh⟩ := runs_bind h
    obtain ⟨hs', ht0⟩ := runs_get hg
    subst s' t0
    split at hh
    · exact (runs_throw hh).elim
    obtain ⟨p, t1, h1, h2⟩ := runs_bind hh
    obtain ⟨cols, t2, h3, h4⟩ := runs_bind h2
    obtain ⟨ar, t3, h5, h6⟩ := runs_bind h4
    have s3 := (number_step h1).trans ((mapM_step (fun _ _ _ _ h => var_step h) h3).trans (clause_step h5))
    split at h6
    · split at h6
      · obtain ⟨u, t4, hu, _⟩ := runs_bind h6; exact (runs_throw hu).elim
      · obtain ⟨u, t4, hu, h7⟩ := runs_bind h6
        obtain ⟨-, rfl⟩ := runs_pure hu
        exact s3.trans (pure_step h7)
    · refine s3.trans ?_
      split at h6
      · obtain ⟨rr, t4, h7, h8⟩ := runs_bind h6
        exact (pure_step h7).trans (pure_step h8)
      · obtain ⟨cr, t4, h7, h8⟩ := runs_bind h6
        obtain ⟨rr, t5, h9, h10⟩ := runs_bind h8
        exact (removeClause_step h7).trans ((pure_step h9).trans (pure_step h10))
  | let_ d =>
    simp only [item] at h
    split at h
    · obtain ⟨args, t1, h1, h2⟩ := runs_bind h
      obtain ⟨br, t2, h3, h4⟩ := runs_bind h2
      obtain ⟨p, t3, h5, h6⟩ := runs_bind h4
      obtain ⟨u, t4, h7, h8⟩ := runs_bind h6
      refine (mapM_step (fun x _ _ _ h => ?_) h1).trans ((clause_step h3).trans
        ((relation_step h5).trans ((modify_step (fun _ => rfl) h7).trans (pure_step h8))))
      obtain ⟨k, hk, rfl⟩ := runs_map h
      exact var_step hk
    · obtain ⟨cols, t1, h1, h2⟩ := runs_bind h
      obtain ⟨br, t2, h3, h4⟩ := runs_bind h2
      obtain ⟨p, t3, h5, h6⟩ := runs_bind h4
      exact (mapM_step (fun _ _ _ _ h => var_step h) h1).trans ((clause_step h3).trans
        ((relation_step h5).trans (pure_step h6)))
  | agg d =>
    simp only [item] at h
    obtain ⟨r, t1, h1, h2⟩ := runs_bind h
    exact (aggregation_step h1).trans (pure_step h2)
  | top d =>
    simp only [item] at h
    obtain ⟨r, t1, h1, h2⟩ := runs_bind h
    exact (aggregation_step h1).trans (pure_step h2)

theorem items_step : ∀ {its : List EF.Item} {acc acc' : ItemsAcc} {s t : St},
    Runs (items its acc) s acc' t → Step s t
  | [], acc, acc', s, t, h => by simp only [items] at h; exact pure_step h
  | it :: its, acc, acc', s, t, h => by
    simp only [items] at h
    obtain ⟨a, t1, h1, h2⟩ := runs_bind h
    exact (item_step h1).trans (items_step h2)

theorem excuses_step {env used : List String} : ∀ {f : EF.FE} {s t : St} {cs : List Core.Clause},
    Runs (excuses env used f) s cs t → Step s t
  | .and f g, s, t, cs, h => by
    simp only [excuses] at h
    obtain ⟨a, t1, h1, h2⟩ := runs_bind h
    obtain ⟨b, t2, h3, h4⟩ := runs_bind h2
    exact (excuses_step h1).trans ((excuses_step h3).trans (pure_step h4))
  | .not f, s, t, cs, h => by
    simp only [excuses] at h
    obtain ⟨a, t1, h1, h2⟩ := runs_bind h
    exact (clause_step h1).trans (pure_step h2)
  | .bool _, s, t, cs, h | .lookup .., s, t, cs, h | .cmp .., s, t, cs, h | .or .., s, t, cs, h => by
    simp only [excuses] at h; exact throw_step h

/-- The variables numbered by `mapM var` have numbers after it. -/
theorem mapM_var_found : ∀ {xs : List String} {s t : St} {ks : List Nat}, Runs (xs.mapM var) s ks t →
    Le s t ∧ ∀ x ∈ xs, ∃ k, t.vars.find x = some k
  | [], s, t, ks, h => by
    simp only [List.mapM_nil] at h; obtain ⟨-, rfl⟩ := runs_pure h
    exact ⟨Le.refl _, fun _ h => by cases h⟩
  | x :: xs, s, t, ks, h => by
    simp only [List.mapM_cons] at h
    obtain ⟨k, t1, h1, h2⟩ := runs_bind h
    obtain ⟨ks', t2, h3, h4⟩ := runs_bind h2
    obtain ⟨-, rfl⟩ := runs_pure h4
    obtain ⟨hle1, hk, -⟩ := var_le h1
    obtain ⟨hle2, hall⟩ := mapM_var_found h3
    refine ⟨hle1.trans hle2, fun y hy => ?_⟩
    rcases List.mem_cons.1 hy with rfl | hy
    · exact ⟨k, hle2.vars _ _ hk⟩
    · exact hall y hy

theorem ruleExcuse_step {r : EF.RuleDef} {trig : Core.Clause} {ex : Array (List Core.Clause)} {s t : St}
    {x : Nat × Array (List Core.Clause)} (h : Runs (ruleExcuse r trig ex) s x t) : Step s t := by
  unfold ruleExcuse at h
  split at h
  · split at h
    · obtain ⟨_, _, h0, _⟩ := runs_bind h; exact (runs_throw h0).elim
    obtain ⟨_, t0, h0, h⟩ := runs_bind h
    obtain ⟨-, rfl⟩ := runs_pure h0
    obtain ⟨cs, t1, h1, h2⟩ := runs_bind h
    obtain ⟨_, t2, h3, h4⟩ := runs_bind h2
    split at h4
    · obtain ⟨_, _, h0, _⟩ := runs_bind h4; exact (runs_throw h0).elim
    obtain ⟨_, t3, h5, h4⟩ := runs_bind h4
    obtain ⟨-, rfl⟩ := runs_pure h5
    exact (excuses_step h1).trans ((mapM_step (fun _ _ _ _ h => var_step h) h3).trans (pure_step h4))
  · exact pure_step h

theorem ruleWhen_step {r : EF.RuleDef} {e : Nat} {s t : St} {w : Core.When}
    (h : Runs (ruleWhen r e) s w t) : Step s t := by
  unfold ruleWhen at h
  obtain ⟨w', t1, h1, h2⟩ := runs_bind h
  obtain ⟨u, t2, h3, h4⟩ := runs_bind h2
  have s1 : Step s t1 := by
    unfold whenOf at h1
    split at h1 <;> first | exact pure_step h1 | exact throw_step h1
  have s2 : Step t1 t2 := by
    unfold checkWhen at h3
    split at h3 <;> (try split at h3) <;> first | exact pure_step h3 | exact throw_step h3
  exact s1.trans (s2.trans (pure_step h4))

theorem throw_not {α : Type} {msg : String} {s t : St} {a : α} : ¬ Runs (throw msg : LM α) s a t := by
  simp [Runs, throw, throwThe, MonadExceptOf.throw, StateT.run, StateT.lift, bind, Except.bind]

theorem ruleEventCheck_is {n : String} {s t : St} {u : Unit} (h : Runs (ruleEventCheck n) s u t) :
    s.orders.find n = none ∧ t = s := by
  unfold ruleEventCheck at h
  obtain ⟨s', t1, h1, h2⟩ := runs_bind h
  obtain ⟨rfl, rfl⟩ := runs_get h1
  split at h2
  · exact absurd h2 throw_not
  · rename_i hc
    obtain ⟨-, rfl⟩ := runs_pure h2
    exact ⟨by simpa using hc, rfl⟩

theorem rule_step {rules : Array EF.RuleDef} {ex ex' : Array (List Core.Clause)} {i : Nat}
    {s t : St} {r : Core.Rule} (h : Runs (rule rules ex i) s (r, ex') t) : Step s t := by
  unfold rule at h
  split at h
  swap
  · exact throw_step h
  obtain ⟨⟨trg, x⟩, t1, h1, h2⟩ := runs_bind h
  obtain ⟨⟨exc, exl⟩, t2, h3, h4⟩ := runs_bind h2
  obtain ⟨w, t3, h5, h6⟩ := runs_bind h4
  obtain ⟨ev, t4, h7, h8⟩ := runs_bind h6
  obtain ⟨_, t4', h7', h8'⟩ := runs_bind h8
  obtain ⟨-, rfl⟩ := ruleEventCheck_is h7'
  obtain ⟨as, t5, h9, h10⟩ := runs_bind h8'
  exact (clause_step h1).trans ((ruleExcuse_step h3).trans ((ruleWhen_step h5).trans
    ((number_step h7).trans ((mapM_step (fun _ _ _ _ h => term_step h) h9).trans (pure_step h10)))))

theorem ruleList_step {rules : Array EF.RuleDef} : ∀ {is : List Nat} {ex : Array (List Core.Clause)}
    {out : Array Core.Rule} {s t : St} {r : Array (List Core.Clause) × Array Core.Rule},
    Runs (ruleList rules is ex out) s r t → Step s t
  | [], ex, out, s, t, r, h => by simp only [ruleList] at h; exact pure_step h
  | i :: is, ex, out, s, t, r, h => by
    simp only [ruleList] at h
    obtain ⟨⟨rr, ex1⟩, t1, h1, h2⟩ := runs_bind h
    exact (rule_step h1).trans (ruleList_step h2)

theorem sectionList_step {rules : Array EF.RuleDef} : ∀ {secs : List (Bool × List Nat)}
    {ex : Array (List Core.Clause)} {acc : Array Core.Section} {s t : St}
    {r : Array (List Core.Clause) × Array Core.Section},
    Runs (sectionList rules secs ex acc) s r t → Step s t
  | [], ex, acc, s, t, r, h => by simp only [sectionList] at h; exact pure_step h
  | (fp, is) :: rest, ex, acc, s, t, r, h => by
    simp only [sectionList] at h
    obtain ⟨⟨ex1, out⟩, t1, h1, h2⟩ := runs_bind h
    exact (ruleList_step h1).trans (sectionList_step h2)

/-! ### What each item gives -/

/-- `cc` is the clause `c` loaded between `s0` and `sf`. -/
def LoadedIn (s0 sf : St) (c : EF.EClause) (params : List String) (cc : Core.Clause) : Prop :=
  ∃ reads rs s1 t1, Runs (Load.clause c params reads) s1 (cc, rs) t1 ∧ Step s0 s1 ∧ Step t1 sf

/-- The columns `cs` have the numbers `ks` in `sf`. -/
abbrev ColsIs (sf : St) (cs : List String) (ks : List Nat) : Prop :=
  List.Forall₂ (fun c k => sf.vars.find c = some k) cs ks

/-- The remove clause of a table, loaded. -/
def RmOf (s0 sf : St) : Option EF.EClause → Option Core.Clause → Prop
  | none, none => True
  | some c, some r => LoadedIn s0 sf c [] r
  | _, _ => False

/-- The definition `d` of the engine comes from the item `it`. -/
def DefOf (s0 sf : St) : EF.Item → Core.Def → Prop
  | .table td, .lagged p cols a b add =>
    td.lagged = true ∧ sf.numbers.find td.name = some p ∧ ColsIs sf (td.columns.map (·.1)) cols ∧
      LoadedIn s0 sf td.add [] add ∧ sf.orders.find td.name = none ∧
      a = (td.window.getD (0, none)).1.toNat ∧ b = (td.window.getD (0, none)).2.map Int.toNat
  | .table td, .table p cols add rm =>
    td.lagged = false ∧ sf.numbers.find td.name = some p ∧ ColsIs sf (td.columns.map (·.1)) cols ∧
      LoadedIn s0 sf td.add [] add ∧ sf.orders.find td.name = none ∧ RmOf s0 sf td.remove rm
  | .let_ d, .let_ p cols body =>
    d.isFilter = false ∧ sf.numbers.find d.name = some p ∧ ColsIs sf (d.params.map (·.1)) cols ∧
      LoadedIn s0 sf d.clause [] body
  | .agg d, .agg p _ _ _ vs body => sf.numbers.find d.name = some p ∧ LoadedIn s0 sf d.clause [] body ∧
    ∃ bv, (bv.all d.bodyVars.contains && d.bodyVars.all bv.contains) = true ∧ ColsIs sf bv vs
  | .top d, .agg p _ _ _ vs body => sf.numbers.find d.name = some p ∧ LoadedIn s0 sf d.clause [] body ∧
    ∃ bv, (bv.all d.bodyVars.contains && d.bodyVars.all bv.contains) = true ∧ ColsIs sf bv vs
  | _, _ => False

theorem vars_cols {α : Type} (g : α → String) : ∀ {cs : List α} {s t : St} {ks : List Nat},
    Runs (cs.mapM fun c => var (g c)) s ks t → Ok s → Step s t ∧ ColsIs t (cs.map g) ks
  | [], s, t, ks, h, hs => by
    simp only [List.mapM_nil] at h
    obtain ⟨rfl, rfl⟩ := runs_pure h
    exact ⟨Step.refl _, List.Forall₂.nil⟩
  | c :: cs, s, t, ks, h, hs => by
    simp only [List.mapM_cons] at h
    obtain ⟨k, t1, h1, h2⟩ := runs_bind h
    obtain ⟨ks', t2, h3, h4⟩ := runs_bind h2
    obtain ⟨rfl, rfl⟩ := runs_pure h4
    obtain ⟨_, hk, hok1, _⟩ := var_le h1
    obtain ⟨s2, hc⟩ := vars_cols g h3 (hok1 hs)
    exact ⟨(var_step h1).trans s2, List.Forall₂.cons ((s2 (hok1 hs)).1.vars _ _ hk) hc⟩

theorem vars_args {α : Type} (g : α → String) : ∀ {cs : List α} {s t : St} {as : List Core.Arg},
    Runs (cs.mapM fun c => Core.Arg.var <$> var (g c)) s as t → Ok s →
      ∃ ks, as = ks.map Core.Arg.var ∧ ColsIs t (cs.map g) ks
  | [], s, t, as, h, hs => by
    simp only [List.mapM_nil] at h
    obtain ⟨rfl, rfl⟩ := runs_pure h
    exact ⟨[], rfl, List.Forall₂.nil⟩
  | c :: cs, s, t, as, h, hs => by
    simp only [List.mapM_cons] at h
    obtain ⟨a, t1, h1, h2⟩ := runs_bind h
    obtain ⟨as', t2, h3, h4⟩ := runs_bind h2
    obtain ⟨rfl, rfl⟩ := runs_pure h4
    obtain ⟨k, h1', rfl⟩ := runs_map h1
    obtain ⟨_, hk, hok1, _⟩ := var_le h1'
    have s2 : Step t1 t2 := mapM_step (fun x _ _ _ h => by
      obtain ⟨k, hk, rfl⟩ := runs_map h; exact var_step hk) h3
    obtain ⟨ks, rfl, hc⟩ := vars_args g h3 (hok1 hs)
    exact ⟨k :: ks, rfl, List.Forall₂.cons ((s2 (hok1 hs)).1.vars _ _ hk) hc⟩

theorem cols_le {s t : St} (h : Le s t) {cs : List String} {ks : List Nat} (hc : ColsIs s cs ks) :
    ColsIs t cs ks := hc.imp fun _ _ h' => h.vars _ _ h'

theorem loadedIn_mono {s0 s0' sf sf' : St} (h0 : Step s0' s0) (hf : Step sf sf') {c : EF.EClause}
    {params : List String} {cc : Core.Clause} (h : LoadedIn s0 sf c params cc) :
    LoadedIn s0' sf' c params cc := by
  obtain ⟨reads, rs, s1, t1, hr, h1, h2⟩ := h
  exact ⟨reads, rs, s1, t1, hr, h0.trans h1, h2.trans hf⟩

/-- **A let that is not a filter is loaded into a definition** of its number, columns and clause. -/
theorem let_item_out {acc acc' : ItemsAcc} {d : EF.LetDef} {s t : St} (h : Runs (item acc (.let_ d)) s acc' t)
    (hs : Ok s) (hf : d.isFilter = false) :
    ∃ p cols body, acc'.defs = acc.defs.push (.let_ p cols body) ∧ t.numbers.find d.name = some p ∧
      ColsIs t (d.params.map (·.1)) cols ∧ LoadedIn s t d.clause [] body ∧ Step s t := by
  simp only [item, hf, Bool.false_eq_true, if_false] at h
  obtain ⟨cols, t1, h1, h2⟩ := runs_bind h
  obtain ⟨⟨body, reads⟩, t2, h3, h4⟩ := runs_bind h2
  obtain ⟨p, t3, h5, h6⟩ := runs_bind h4
  obtain ⟨rfl, rfl⟩ := runs_pure h6
  obtain ⟨s1, hcols⟩ := vars_cols (fun c : String × Efc.Ty => c.1) h1 hs
  have hok2 := ((clause_step h3) (s1 hs).2.1).2.1
  obtain ⟨hle, hp, _, _, _, _⟩ := relation_le h5 hok2
  have hle2 : Le t1 t3 := (((clause_step h3).trans (relation_step h5)) (s1 hs).2.1).1
  exact ⟨p, cols, body, rfl, hp, cols_le hle2 hcols, ⟨[], reads, t1, t2, h3, s1, relation_step h5⟩,
    s1.trans ((clause_step h3).trans (relation_step h5))⟩


/-- An item only adds definitions. -/
theorem item_prefix {acc acc' : ItemsAcc} {it : EF.Item} {s t : St}
    (h : Runs (item acc it) s acc' t) : acc.defs.toList <+: acc'.defs.toList := by
  cases it with
  | table td =>
    simp only [item] at h
    obtain ⟨s', t0, hg, hh⟩ := runs_bind h
    obtain ⟨rfl, rfl⟩ := runs_get hg
    split at hh
    · exact (runs_throw hh).elim
    obtain ⟨p, t1, h1, h2⟩ := runs_bind hh
    obtain ⟨cols, t2, h3, h4⟩ := runs_bind h2
    obtain ⟨ar, t3, h5, h6⟩ := runs_bind h4
    split at h6
    · split at h6
      · obtain ⟨u, t4, hu, _⟩ := runs_bind h6; exact (runs_throw hu).elim
      · obtain ⟨u, t4, hu, h7⟩ := runs_bind h6
        obtain ⟨rfl, rfl⟩ := runs_pure h7
        simp
    · split at h6
      · obtain ⟨rr, t4, h7, h8⟩ := runs_bind h6
        obtain ⟨rfl, rfl⟩ := runs_pure h8
        simp
      · obtain ⟨cr, t4, h7, h8⟩ := runs_bind h6
        obtain ⟨rr, t5, h9, h10⟩ := runs_bind h8
        obtain ⟨rfl, rfl⟩ := runs_pure h10
        simp
  | let_ d =>
    simp only [item] at h
    split at h
    · obtain ⟨args, t1, h1, h2⟩ := runs_bind h
      obtain ⟨br, t2, h3, h4⟩ := runs_bind h2
      obtain ⟨p, t3, h5, h6⟩ := runs_bind h4
      obtain ⟨u, t4, h7, h8⟩ := runs_bind h6
      obtain ⟨rfl, rfl⟩ := runs_pure h8
      exact List.prefix_refl _
    · obtain ⟨cols, t1, h1, h2⟩ := runs_bind h
      obtain ⟨br, t2, h3, h4⟩ := runs_bind h2
      obtain ⟨p, t3, h5, h6⟩ := runs_bind h4
      obtain ⟨rfl, rfl⟩ := runs_pure h6
      simp
  | agg d =>
    simp only [item] at h
    obtain ⟨r, t1, h1, h2⟩ := runs_bind h
    obtain ⟨rfl, rfl⟩ := runs_pure h2
    simp
  | top d =>
    simp only [item] at h
    obtain ⟨r, t1, h1, h2⟩ := runs_bind h
    obtain ⟨rfl, rfl⟩ := runs_pure h2
    simp

theorem items_prefix : ∀ {its : List EF.Item} {acc acc' : ItemsAcc} {s t : St},
    Runs (items its acc) s acc' t → acc.defs.toList <+: acc'.defs.toList
  | [], acc, acc', s, t, h => by
    simp only [items] at h; obtain ⟨rfl, rfl⟩ := runs_pure h; exact List.prefix_refl _
  | it :: its, acc, acc', s, t, h => by
    simp only [items] at h
    obtain ⟨a, t1, h1, h2⟩ := runs_bind h
    exact (item_prefix h1).trans (items_prefix h2)

/-- An item only adds operators. -/
theorem item_ops_prefix {acc acc' : ItemsAcc} {it : EF.Item} {s t : St}
    (h : Runs (item acc it) s acc' t) : acc.operators.toList <+: acc'.operators.toList := by
  cases it with
  | table td =>
    simp only [item] at h
    obtain ⟨s', t0, hg, hh⟩ := runs_bind h
    obtain ⟨rfl, rfl⟩ := runs_get hg
    split at hh
    · exact (runs_throw hh).elim
    obtain ⟨p, t1, h1, h2⟩ := runs_bind hh
    obtain ⟨cols, t2, h3, h4⟩ := runs_bind h2
    obtain ⟨ar, t3, h5, h6⟩ := runs_bind h4
    split at h6
    · split at h6
      · obtain ⟨u, t4, hu, _⟩ := runs_bind h6; exact (runs_throw hu).elim
      · obtain ⟨u, t4, hu, h7⟩ := runs_bind h6
        obtain ⟨rfl, rfl⟩ := runs_pure h7
        simp
    · split at h6
      · obtain ⟨rr, t4, h7, h8⟩ := runs_bind h6
        obtain ⟨rfl, rfl⟩ := runs_pure h8
        simp
      · obtain ⟨cr, t4, h7, h8⟩ := runs_bind h6
        obtain ⟨rr, t5, h9, h10⟩ := runs_bind h8
        obtain ⟨rfl, rfl⟩ := runs_pure h10
        simp
  | let_ d =>
    simp only [item] at h
    split at h
    · obtain ⟨args, t1, h1, h2⟩ := runs_bind h
      obtain ⟨br, t2, h3, h4⟩ := runs_bind h2
      obtain ⟨p, t3, h5, h6⟩ := runs_bind h4
      obtain ⟨u, t4, h7, h8⟩ := runs_bind h6
      obtain ⟨rfl, rfl⟩ := runs_pure h8
      exact List.prefix_refl _
    · obtain ⟨cols, t1, h1, h2⟩ := runs_bind h
      obtain ⟨br, t2, h3, h4⟩ := runs_bind h2
      obtain ⟨p, t3, h5, h6⟩ := runs_bind h4
      obtain ⟨rfl, rfl⟩ := runs_pure h6
      simp
  | agg d =>
    simp only [item] at h
    obtain ⟨r, t1, h1, h2⟩ := runs_bind h
    obtain ⟨rfl, rfl⟩ := runs_pure h2
    simp
  | top d =>
    simp only [item] at h
    obtain ⟨r, t1, h1, h2⟩ := runs_bind h
    obtain ⟨rfl, rfl⟩ := runs_pure h2
    simp

theorem items_ops_prefix : ∀ {its : List EF.Item} {acc acc' : ItemsAcc} {s t : St},
    Runs (items its acc) s acc' t → acc.operators.toList <+: acc'.operators.toList
  | [], acc, acc', s, t, h => by
    simp only [items] at h; obtain ⟨rfl, rfl⟩ := runs_pure h; exact List.prefix_refl _
  | it :: its, acc, acc', s, t, h => by
    simp only [items] at h
    obtain ⟨a, t1, h1, h2⟩ := runs_bind h
    exact (item_ops_prefix h1).trans (items_ops_prefix h2)

/-- **Every let of the items that is not a filter is loaded into a definition.** -/
theorem items_let_out : ∀ {its : List EF.Item} {acc acc' : ItemsAcc} {s t : St},
    Runs (items its acc) s acc' t → Ok s → ∀ d, EF.Item.let_ d ∈ its → d.isFilter = false →
      ∃ p cols body, Core.Def.let_ p cols body ∈ acc'.defs.toList ∧ t.numbers.find d.name = some p ∧
        ColsIs t (d.params.map (·.1)) cols ∧ LoadedIn s t d.clause [] body
  | [], _, _, _, _, _, _, d, hd, _ => by simp at hd
  | it :: its, acc, acc', s, t, h, hs, d, hd, hf => by
    simp only [items] at h
    obtain ⟨a, t1, h1, h2⟩ := runs_bind h
    have s1 := item_step h1
    have s2 := items_step h2
    rcases List.mem_cons.1 hd with rfl | hd
    · obtain ⟨p, cols, body, hdefs, hp, hc, hl, -⟩ := let_item_out h1 hs hf
      have hle := (s2 (s1 hs).2.1).1
      refine ⟨p, cols, body, (items_prefix h2).subset ?_, hle.numbers _ _ hp, cols_le hle hc,
        loadedIn_mono (Step.refl _) s2 hl⟩
      rw [hdefs]; simp
    · obtain ⟨p, cols, body, hm, hp, hc, hl⟩ := items_let_out h2 (s1 hs).2.1 d hd hf
      exact ⟨p, cols, body, hm, hp, hc, loadedIn_mono s1 (Step.refl _) hl⟩


theorem aggregation_out {name : String} {columns : List (String × Efc.Ty)} {f : Nat} {args : List EF.TE}
    {groups : List String} {results : List (String × Efc.Ty)} {body : EF.EClause} {reads : List Nat}
    {expected : List String} {s t : St} {d : Core.Def} {rs : List Nat}
    (h : Runs (aggregation name columns f args groups results body reads expected) s (d, rs) t) (hs : Ok s) :
    ∃ p f' as gs vs cb, d = .agg p f' as gs vs cb ∧ t.numbers.find name = some p ∧
      LoadedIn s t body [] cb ∧
      ∃ bv, (bv.all expected.contains && expected.all bv.contains) = true ∧ ColsIs t bv vs := by
  unfold aggregation at h
  obtain ⟨o, t1, h1, h2⟩ := runs_bind h
  obtain ⟨-, rfl⟩ := runs_lift h1
  obtain ⟨s', t2, hg, h3⟩ := runs_bind h2
  obtain ⟨rfl, rfl⟩ := runs_get hg
  dsimp only at h3
  split at h3
  · obtain ⟨u, t3, hu, _⟩ := runs_bind h3; exact (runs_throw hu).elim
  obtain ⟨u, t3, hu, h4⟩ := runs_bind h3
  obtain ⟨-, rfl⟩ := runs_pure hu
  obtain ⟨bv, t4, h5, h6⟩ := runs_bind h4
  obtain ⟨-, rfl⟩ := runs_lift h5
  split at h6
  · obtain ⟨u, t3, hu, _⟩ := runs_bind h6; exact (runs_throw hu).elim
  rename_i hbv
  obtain ⟨u', t4', hu', h6⟩ := runs_bind h6
  obtain ⟨-, rfl⟩ := runs_pure hu'
  obtain ⟨as, t5, h7, h8⟩ := runs_bind h6
  obtain ⟨gs, t6, h9, h10⟩ := runs_bind h8
  obtain ⟨vs, t7, h11, h12⟩ := runs_bind h10
  obtain ⟨br, t8, h13, h14⟩ := runs_bind h12
  obtain ⟨p, t9, h15, h16⟩ := runs_bind h14
  obtain ⟨he, rfl⟩ := runs_pure h16
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  have s6 := (mapM_step (fun _ _ _ _ h => term_step h) h7).trans
    (mapM_step (fun _ _ _ _ h => var_step h) h9)
  have s7 := s6.trans (mapM_step (fun _ _ _ _ h => var_step h) h11)
  have hok8 := ((s7.trans (clause_step h13)) hs).2.1
  obtain ⟨_, hp, _, _, _, _⟩ := relation_le h15 hok8
  obtain ⟨-, hcols⟩ := vars_cols (fun c : String => c) h11 (s6 hs).2.1
  have hle : Le t7 t9 := (((clause_step h13).trans (relation_step h15)) (s7 hs).2.1).1
  refine ⟨_, _, _, _, _, _, rfl, hp, ⟨_, _, t7, t8, h13, s7, relation_step h15⟩, bv, ?_, ?_⟩
  · simpa using hbv
  · simpa using cols_le hle hcols

/-- A filter let: its relation tests its body. -/
def FilterOf (s0 sf : St) : EF.Item → Prop
  | .let_ d => d.isFilter = true ∧ ∃ p args body, sf.numbers.find d.name = some p ∧
      sf.rels[p]? = some (.test args body) ∧ LoadedIn s0 sf d.clause (d.params.map (·.1)) body ∧
      ∃ ks, args = ks.map Core.Arg.var ∧ ColsIs sf (d.params.map (·.1)) ks
  | _ => False

theorem item_out {acc acc' : ItemsAcc} {it : EF.Item} {s t sf : St}
    (h : Runs (item acc it) s acc' t) (hs : Ok s) (hf : Step t sf) :
    (∃ d, acc'.defs.toList = acc.defs.toList ++ [d] ∧ DefOf s sf it d) ∨
      (acc'.defs = acc.defs ∧ FilterOf s sf it) := by
  have hst := item_step h
  have hokt := (hst hs).2.1
  have hle : Le t sf := (hf hokt).1
  cases it with
  | table td =>
    simp only [item] at h
    obtain ⟨s', t0, hg, hh⟩ := runs_bind h
    obtain ⟨hs', ht0⟩ := runs_get hg
    subst s' t0
    split at hh
    · exact (runs_throw hh).elim
    rename_i hnord
    have hordf : sf.orders.find td.name = none := by
      rw [((hst.trans hf) hs).2.2]; simpa using hnord
    obtain ⟨p, t1, h1, h2⟩ := runs_bind hh
    obtain ⟨ht1, hp⟩ := number_le h1
    subst t1
    obtain ⟨cols, t2, h3, h4⟩ := runs_bind h2
    obtain ⟨s2, hcols⟩ := vars_cols (fun c : String × Efc.Ty => c.1) h3 hs
    obtain ⟨ar, t3, h5, h6⟩ := runs_bind h4
    have s3 := clause_step h5
    have hok3 := (s3 (s2 hs).2.1).2.1
    -- what is read in `t3` stays so in `sf`
    have hrest : Step t3 t := by
      split at h6
      · split at h6
        · obtain ⟨u, t4, hu, _⟩ := runs_bind h6; exact (runs_throw hu).elim
        · obtain ⟨u, t4, hu, h7⟩ := runs_bind h6
          obtain ⟨-, rfl⟩ := runs_pure hu
          exact pure_step h7
      · split at h6
        · obtain ⟨rr, t4, h7, h8⟩ := runs_bind h6
          exact (pure_step h7).trans (pure_step h8)
        · obtain ⟨cr, t4, h7, h8⟩ := runs_bind h6
          obtain ⟨rr, t5, h9, h10⟩ := runs_bind h8
          exact (removeClause_step h7).trans ((pure_step h9).trans (pure_step h10))
    have h3f : Step t3 sf := hrest.trans hf
    have hcolsf : ColsIs sf (td.columns.map (·.1)) cols :=
      cols_le ((s3.trans h3f) (s2 hs).2.1).1 hcols
    have hpf : sf.numbers.find td.name = some p := ((s2.trans (s3.trans h3f)) hs).1.numbers _ _ hp
    have hadd : LoadedIn s sf td.add [] ar.1 := ⟨[], ar.2, t2, t3, h5, s2, h3f⟩
    left
    split at h6
    · rename_i hlag
      split at h6
      · obtain ⟨u, t4, hu, _⟩ := runs_bind h6; exact (runs_throw hu).elim
      · obtain ⟨u, t4, hu, h7⟩ := runs_bind h6
        obtain ⟨-, rfl⟩ := runs_pure hu
        obtain ⟨rfl, -⟩ := runs_pure h7
        exact ⟨_, Array.toList_push .., hlag, hpf, hcolsf, hadd, hordf, rfl, rfl⟩
    · rename_i hlag
      have hlag' : td.lagged = false := by simpa using hlag
      split at h6
      · rename_i hrm
        obtain ⟨rr, t4, h7, h8⟩ := runs_bind h6
        obtain ⟨rfl, -⟩ := runs_pure h7
        obtain ⟨rfl, -⟩ := runs_pure h8
        refine ⟨_, Array.toList_push .., hlag', hpf, hcolsf, hadd, hordf, ?_⟩
        simp only [hrm, RmOf]
      · rename_i c hrm
        obtain ⟨cr, t4, h7, h8⟩ := runs_bind h6
        obtain ⟨rr, t5, h9, h10⟩ := runs_bind h8
        obtain ⟨rfl, -⟩ := runs_pure h9
        obtain ⟨rfl, rfl⟩ := runs_pure h10
        refine ⟨_, Array.toList_push .., hlag', hpf, hcolsf, hadd, hordf, ?_⟩
        simp only [hrm, RmOf]
        unfold removeClause at h7
        split at h7
        · obtain ⟨u, t6, hu, _⟩ := runs_bind h7; exact (runs_throw hu).elim
        · obtain ⟨u, t6, hu, h11⟩ := runs_bind h7
          obtain ⟨-, rfl⟩ := runs_pure hu
          exact ⟨_, _, t3, t4, h11, s2.trans s3, (pure_step h9).trans hf⟩
  | let_ d =>
    simp only [item] at h
    split at h
    · rename_i hfil
      right
      obtain ⟨args, t1, h1, h2⟩ := runs_bind h
      obtain ⟨br, t2, h3, h4⟩ := runs_bind h2
      obtain ⟨p, t3, h5, h6⟩ := runs_bind h4
      obtain ⟨u, t4, h7, h8⟩ := runs_bind h6
      obtain ⟨rfl, rfl⟩ := runs_pure h8
      have s1 : Step s t1 := mapM_step (fun x _ _ _ h => by
        obtain ⟨k, hk, rfl⟩ := runs_map h; exact var_step hk) h1
      have s2 := clause_step h3
      have hok2 := ((s1.trans s2) hs).2.1
      obtain ⟨_, hp, hr, _, _, _⟩ := relation_le h5 hok2
      have s4 : Step t3 sf := (modify_step (fun _ => rfl) h7).trans hf
      have hok3 := ((s1.trans (s2.trans (relation_step h5))) hs).2.1
      have hle3 : Le t3 sf := (s4 hok3).1
      obtain ⟨ks, hks, hcs⟩ := vars_args (fun c : String × Efc.Ty => c.1) h1 hs
      have hle1 : Le t1 sf := ((s2.trans ((relation_step h5).trans s4)) (s1 hs).2.1).1
      exact ⟨rfl, hfil, p, args, br.1, hle3.numbers _ _ hp, hle3.rels _ _ hr,
        ⟨_, _, t1, t2, h3, s1, (relation_step h5).trans s4⟩, ks, hks, cols_le hle1 hcs⟩
    · rename_i hfil
      left
      obtain ⟨cols, t1, h1, h2⟩ := runs_bind h
      obtain ⟨s1, hcols⟩ := vars_cols (fun c : String × Efc.Ty => c.1) h1 hs
      obtain ⟨br, t2, h3, h4⟩ := runs_bind h2
      obtain ⟨p, t3, h5, h6⟩ := runs_bind h4
      obtain ⟨rfl, rfl⟩ := runs_pure h6
      have s2 := clause_step h3
      have hok2 := ((s1.trans s2) hs).2.1
      obtain ⟨_, hp, _, hok3, _, _⟩ := relation_le h5 hok2
      have hle3 : Le t3 sf := (hf hok3).1
      refine ⟨_, Array.toList_push .., by simpa using hfil, hle3.numbers _ _ hp,
        cols_le hle3 (cols_le ((s2.trans (relation_step h5)) (s1 hs).2.1).1 hcols), ?_⟩
      exact ⟨_, _, t1, t2, h3, s1, (relation_step h5).trans hf⟩
  | agg d =>
    simp only [item] at h
    left
    obtain ⟨⟨df, rs⟩, t1, h1, h2⟩ := runs_bind h
    obtain ⟨rfl, rfl⟩ := runs_pure h2
    obtain ⟨p, f', as, gs, vs, cb, rfl, hp, hl, bv, hbv, hcb⟩ := aggregation_out h1 hs
    exact ⟨_, Array.toList_push .., hle.numbers _ _ hp, loadedIn_mono (Step.refl _) hf hl,
      bv, hbv, cols_le hle hcb⟩
  | top d =>
    simp only [item] at h
    left
    obtain ⟨⟨df, rs⟩, t1, h1, h2⟩ := runs_bind h
    obtain ⟨rfl, rfl⟩ := runs_pure h2
    obtain ⟨p, f', as, gs, vs, cb, rfl, hp, hl, bv, hbv, hcb⟩ := aggregation_out h1 hs
    exact ⟨_, Array.toList_push .., hle.numbers _ _ hp, loadedIn_mono (Step.refl _) hf hl,
      bv, hbv, cols_le hle hcb⟩

theorem mapM_term_is : ∀ {es : List EF.TE} {s t sf : St} {r : List Core.Term}, Runs (es.mapM term) s r t →
    Ok s → Le t sf → TermIs.TermsIs sf es r
  | [], s, t, sf, r, h, _, _ => by
    simp only [List.mapM_nil] at h; obtain ⟨rfl, rfl⟩ := runs_pure h; trivial
  | e :: es, s, t, sf, r, h, hok, hle => by
    simp only [List.mapM_cons] at h
    obtain ⟨a, t1, ha, h2⟩ := runs_bind h
    obtain ⟨b, t2, hb, h3⟩ := runs_bind h2
    obtain ⟨rfl, rfl⟩ := runs_pure h3
    have s1 := term_step ha
    have s2 := mapM_step (fun _ _ _ _ h => term_step h) hb
    exact ⟨term_is ha hok ((s2 (s1 hok).2.1).1.trans hle), mapM_term_is hb (s1 hok).2.1 hle⟩

/-- `aggregation_out`, with its operator, term, groups and the order of its columns. -/
theorem aggregation_full {name : String} {columns : List (String × Efc.Ty)} {f : Nat} {args : List EF.TE}
    {groups : List String} {results : List (String × Efc.Ty)} {body : EF.EClause} {reads : List Nat}
    {expected : List String} {s t : St} {d : Core.Def} {rs : List Nat}
    (h : Runs (aggregation name columns f args groups results body reads expected) s (d, rs) t) (hs : Ok s) :
    ∃ p as gs vs cb o, d = .agg p f as gs vs cb ∧ t.numbers.find name = some p ∧
      LoadedIn s t body [] cb ∧
      (∃ bv, (bv.all expected.contains && expected.all bv.contains) = true ∧ ColsIs t bv vs) ∧
      (∀ sf, Le t sf → TermIs.TermsIs sf args as) ∧ ColsIs t groups gs ∧
      aggOrder name columns groups results = .ok o ∧ t.orders.find name = some o ∧
      t.rels[p]? = some (.rows columns.length false) := by
  unfold aggregation at h
  obtain ⟨o, t1, h1, h2⟩ := runs_bind h
  obtain ⟨ho, rfl⟩ := runs_lift h1
  obtain ⟨s', t2, hg, h3⟩ := runs_bind h2
  obtain ⟨rfl, rfl⟩ := runs_get hg
  dsimp only at h3
  split at h3
  · obtain ⟨u, t3, hu, _⟩ := runs_bind h3; exact (runs_throw hu).elim
  rename_i hof
  obtain ⟨u, t3, hu, h4⟩ := runs_bind h3
  obtain ⟨-, rfl⟩ := runs_pure hu
  obtain ⟨bv, t4, h5, h6⟩ := runs_bind h4
  obtain ⟨-, rfl⟩ := runs_lift h5
  split at h6
  · obtain ⟨u, t3, hu, _⟩ := runs_bind h6; exact (runs_throw hu).elim
  rename_i hbv
  obtain ⟨u', t4', hu', h6⟩ := runs_bind h6
  obtain ⟨-, rfl⟩ := runs_pure hu'
  obtain ⟨as, t5, h7, h8⟩ := runs_bind h6
  obtain ⟨gs, t6, h9, h10⟩ := runs_bind h8
  obtain ⟨vs, t7, h11, h12⟩ := runs_bind h10
  obtain ⟨br, t8, h13, h14⟩ := runs_bind h12
  obtain ⟨p, t9, h15, h16⟩ := runs_bind h14
  obtain ⟨he, rfl⟩ := runs_pure h16
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  have s5 := mapM_step (fun _ _ _ _ h => term_step h) h7
  have s6 := s5.trans (mapM_step (fun _ _ _ _ h => var_step h) h9)
  have s7 := s6.trans (mapM_step (fun _ _ _ _ h => var_step h) h11)
  have hok8 := ((s7.trans (clause_step h13)) hs).2.1
  obtain ⟨_, hp, hrel, _, _, _⟩ := relation_le h15 hok8
  obtain ⟨-, hcols⟩ := vars_cols (fun c : String => c) h11 (s6 hs).2.1
  obtain ⟨-, hgcols⟩ := vars_cols (fun c : String => c) h9 (s5 hs).2.1
  have hle : Le t7 t9 := (((clause_step h13).trans (relation_step h15)) (s7 hs).2.1).1
  have hall := (s7.trans ((clause_step h13).trans (relation_step h15))) hs
  refine ⟨_, _, _, _, _, o, rfl, hp, ⟨_, _, t7, t8, h13, s7, relation_step h15⟩, ⟨bv, ?_, ?_⟩,
    fun sf hsf => mapM_term_is h7 hs ((((mapM_step (fun _ _ _ _ h => var_step h) h9).trans
      ((mapM_step (fun _ _ _ _ h => var_step h) h11).trans ((clause_step h13).trans (relation_step h15))))
      (s5 hs).2.1).1.trans hsf), ?_, ho, ?_, ?_⟩
  · simpa using hbv
  · simpa using cols_le hle hcols
  · have hle6 : Le t6 t9 := (((mapM_step (fun _ _ _ _ h => var_step h) h11).trans
      ((clause_step h13).trans (relation_step h15))) (s6 hs).2.1).1
    simpa using cols_le hle6 hgcols
  · rw [hall.2.2]; simpa using hof
  · exact hrel

/-- An aggregation item and its definition: its number, its operator among `ops`, its clause, the
    variables of its body, its term and groups, and the order of its columns. -/
def AggOf (s0 sf : St) (ops : List Core.Operator) (d : EF.AggLet) : Core.Def → Prop
  | .agg p f as gs vs body => sf.numbers.find d.name = some p ∧ ops[f]? = some (.builtin d.op) ∧
      LoadedIn s0 sf d.clause [] body ∧
      (∃ bv, (bv.all d.bodyVars.contains && d.bodyVars.all bv.contains) = true ∧ ColsIs sf bv vs) ∧
      TermIs.TermsIs sf [d.term] as ∧ ColsIs sf d.groups gs ∧
      (∃ o, aggOrder d.name d.columns d.groups [d.result] = .ok o ∧ sf.orders.find d.name = some o) ∧
      sf.rels[p]? = some (.rows d.columns.length false)
  | _ => False

theorem aggOf_mono {s0 s0' sf : St} (h0 : Step s0' s0) {ops ops' : List Core.Operator}
    (hops : ops <+: ops') {d : EF.AggLet} {df : Core.Def} (h : AggOf s0 sf ops d df) : AggOf s0' sf ops' d df := by
  cases df <;> simp only [AggOf] at h ⊢
  obtain ⟨h1, h2, h3, h4⟩ := h
  obtain ⟨l, rfl⟩ := hops
  exact ⟨h1, by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 h2).1]; exact h2,
    loadedIn_mono h0 (Step.refl sf) h3, h4⟩

theorem item_agg_out {acc acc' : ItemsAcc} {d : EF.AggLet} {s t sf : St}
    (h : Runs (item acc (.agg d)) s acc' t) (hs : Ok s) (hf : Step t sf) :
    ∃ df, acc'.defs.toList = acc.defs.toList ++ [df] ∧ AggOf s sf acc'.operators.toList d df := by
  have hst := item_step h
  have hle : Le t sf := (hf (hst hs).2.1).1
  simp only [item] at h
  obtain ⟨⟨df, rs⟩, t1, h1, h2⟩ := runs_bind h
  obtain ⟨rfl, rfl⟩ := runs_pure h2
  obtain ⟨p, as, gs, vs, cb, o, rfl, hp, hl, ⟨bv, hbv, hcb⟩, has, hgs, ho, hof, hrel⟩ := aggregation_full h1 hs
  refine ⟨_, Array.toList_push .., hle.numbers _ _ hp, ?_, loadedIn_mono (Step.refl _) hf hl,
    ⟨bv, hbv, cols_le hle hcb⟩, has sf hle, cols_le hle hgs, ⟨o, ho, ?_⟩, hle.rels _ _ hrel⟩
  · simp
  · rw [(hf (hst hs).2.1).2.2]; exact hof

/-- **Every aggregation item is loaded into a definition with its operator.** -/
theorem items_agg_out : ∀ {its : List EF.Item} {acc acc' : ItemsAcc} {s t sf : St},
    Runs (items its acc) s acc' t → Ok s → Step t sf → ∀ d, EF.Item.agg d ∈ its →
      ∃ df ∈ acc'.defs.toList, AggOf s sf acc'.operators.toList d df
  | [], _, _, _, _, _, _, _, _, d, hd => by simp at hd
  | it :: its, acc, acc', s, t, sf, h, hs, hf, d, hd => by
    simp only [items] at h
    obtain ⟨a, t1, h1, h2⟩ := runs_bind h
    have s1 := item_step h1
    have s2 := items_step h2
    rcases List.mem_cons.1 hd with rfl | hd
    · obtain ⟨df, hdefs, hdo⟩ := item_agg_out h1 hs (s2.trans hf)
      refine ⟨df, (items_prefix h2).subset (by rw [hdefs]; simp), ?_⟩
      exact aggOf_mono (Step.refl _) (items_ops_prefix h2) hdo
    · obtain ⟨df, hm, hdo⟩ := items_agg_out h2 (s1 hs).2.1 hf d hd
      exact ⟨df, hm, aggOf_mono s1 (List.prefix_refl _) hdo⟩

/-- What the loader makes of a table operator `d` (`.top`): an aggregation of its clause over
    the Python operator of its function, with its terms, groups and results. -/
def TopOf (s0 sf : St) (ops : List Core.Operator) (d : EF.TopLet) : Core.Def → Prop
  | .agg p f as gs vs body => sf.numbers.find d.name = some p ∧ ops[f]? = some (.python d.fn) ∧
      LoadedIn s0 sf d.clause [] body ∧
      (∃ bv, (bv.all d.bodyVars.contains && d.bodyVars.all bv.contains) = true ∧ ColsIs sf bv vs) ∧
      TermIs.TermsIs sf d.args as ∧ ColsIs sf d.groups gs ∧
      (∃ o, aggOrder d.name d.columns d.groups d.results = .ok o ∧ sf.orders.find d.name = some o) ∧
      sf.rels[p]? = some (.rows d.columns.length false)
  | _ => False

theorem topOf_mono {s0 s0' sf : St} (h0 : Step s0' s0) {ops ops' : List Core.Operator}
    (hops : ops <+: ops') {d : EF.TopLet} {df : Core.Def} (h : TopOf s0 sf ops d df) : TopOf s0' sf ops' d df := by
  cases df <;> simp only [TopOf] at h ⊢
  obtain ⟨h1, h2, h3, h4⟩ := h
  obtain ⟨l, rfl⟩ := hops
  exact ⟨h1, by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 h2).1]; exact h2,
    loadedIn_mono h0 (Step.refl sf) h3, h4⟩

theorem item_top_out {acc acc' : ItemsAcc} {d : EF.TopLet} {s t sf : St}
    (h : Runs (item acc (.top d)) s acc' t) (hs : Ok s) (hf : Step t sf) :
    ∃ df, acc'.defs.toList = acc.defs.toList ++ [df] ∧ TopOf s sf acc'.operators.toList d df := by
  have hst := item_step h
  have hle : Le t sf := (hf (hst hs).2.1).1
  simp only [item] at h
  obtain ⟨⟨df, rs⟩, t1, h1, h2⟩ := runs_bind h
  obtain ⟨rfl, rfl⟩ := runs_pure h2
  obtain ⟨p, as, gs, vs, cb, o, rfl, hp, hl, ⟨bv, hbv, hcb⟩, has, hgs, ho, hof, hrel⟩ := aggregation_full h1 hs
  refine ⟨_, Array.toList_push .., hle.numbers _ _ hp, ?_, loadedIn_mono (Step.refl _) hf hl,
    ⟨bv, hbv, cols_le hle hcb⟩, has sf hle, cols_le hle hgs, ⟨o, ho, ?_⟩, hle.rels _ _ hrel⟩
  · simp
  · rw [(hf (hst hs).2.1).2.2]; exact hof

/-- **Every table operator item is loaded into a definition with its operator.** -/
theorem items_top_out : ∀ {its : List EF.Item} {acc acc' : ItemsAcc} {s t sf : St},
    Runs (items its acc) s acc' t → Ok s → Step t sf → ∀ d, EF.Item.top d ∈ its →
      ∃ df ∈ acc'.defs.toList, TopOf s sf acc'.operators.toList d df
  | [], _, _, _, _, _, _, _, _, d, hd => by simp at hd
  | it :: its, acc, acc', s, t, sf, h, hs, hf, d, hd => by
    simp only [items] at h
    obtain ⟨a, t1, h1, h2⟩ := runs_bind h
    have s1 := item_step h1
    have s2 := items_step h2
    rcases List.mem_cons.1 hd with rfl | hd
    · obtain ⟨df, hdefs, hdo⟩ := item_top_out h1 hs (s2.trans hf)
      refine ⟨df, (items_prefix h2).subset (by rw [hdefs]; simp), ?_⟩
      exact topOf_mono (Step.refl _) (items_ops_prefix h2) hdo
    · obtain ⟨df, hm, hdo⟩ := items_top_out h2 (s1 hs).2.1 hf d hd
      exact ⟨df, hm, topOf_mono s1 (List.prefix_refl _) hdo⟩

theorem rmOf_mono {s0 s0' sf : St} (h0 : Step s0' s0) (r : Option EF.EClause) (rm : Option Core.Clause)
    (h : RmOf s0 sf r rm) : RmOf s0' sf r rm := by
  cases r <;> cases rm <;> simp only [RmOf] at h ⊢
  exact loadedIn_mono h0 (Step.refl sf) h

theorem defOf_mono {s0 s0' sf : St} (h0 : Step s0' s0) {it : EF.Item} {d : Core.Def}
    (h : DefOf s0 sf it d) : DefOf s0' sf it d := by
  have m := fun {c params cc} (hl : LoadedIn s0 sf c params cc) => loadedIn_mono h0 (Step.refl sf) hl
  cases it <;> cases d <;> simp only [DefOf] at h ⊢ <;>
    first
    | exact h.elim
    | exact ⟨h.1, m h.2⟩
    | exact ⟨h.1, m h.2.1, h.2.2⟩
    | exact ⟨h.1, h.2.1, h.2.2.1, m h.2.2.2⟩
    | exact ⟨h.1, h.2.1, h.2.2.1, m h.2.2.2.1, h.2.2.2.2⟩
    | exact ⟨h.1, h.2.1, h.2.2.1, m h.2.2.2.1, h.2.2.2.2.1, rmOf_mono h0 _ _ h.2.2.2.2.2⟩

theorem filterOf_mono {s0 s0' sf : St} (h0 : Step s0' s0) {it : EF.Item} (h : FilterOf s0 sf it) :
    FilterOf s0' sf it := by
  cases it <;> simp only [FilterOf] at h ⊢ <;> try exact h.elim
  obtain ⟨h1, p, args, body, h2, h3, h4, h5⟩ := h
  exact ⟨h1, p, args, body, h2, h3, loadedIn_mono h0 (Step.refl sf) h4, h5⟩

/-- **Every definition of the loaded program comes from an item, and every item gives a
    definition or a filter let.** -/
theorem items_out : ∀ {its : List EF.Item} {acc acc' : ItemsAcc} {s t sf : St},
    Runs (items its acc) s acc' t → Ok s → Step t sf →
    (∀ d ∈ acc'.defs.toList, d ∈ acc.defs.toList ∨ ∃ it ∈ its, DefOf s sf it d) ∧
    (∀ it ∈ its, (∃ d ∈ acc'.defs.toList, DefOf s sf it d) ∨ FilterOf s sf it) ∧
    ∀ d ∈ acc.defs.toList, d ∈ acc'.defs.toList
  | [], acc, acc', s, t, sf, h, hs, hf => by
    simp only [items] at h
    obtain ⟨rfl, rfl⟩ := runs_pure h
    exact ⟨fun d hd => .inl hd, fun it h => (by cases h), fun d hd => hd⟩
  | it :: its, acc, acc', s, t, sf, h, hs, hf => by
    simp only [items] at h
    obtain ⟨a1, t1, h1, h2⟩ := runs_bind h
    have s1 := item_step h1
    have hok1 := (s1 hs).2.1
    have hst2 := items_step h2
    obtain ⟨ih1, ih2, ih3⟩ := items_out h2 hok1 hf
    have hio := item_out h1 hs (hst2.trans hf)
    refine ⟨fun d hd => ?_, fun it' hit => ?_, fun d hd => ?_⟩
    · rcases ih1 d hd with hd1 | ⟨it', hit', hdo⟩
      · rcases hio with ⟨d', he, hdo'⟩ | ⟨he, _⟩
        · rw [he] at hd1
          rcases List.mem_append.1 hd1 with hd1 | hd1
          · exact .inl hd1
          · rcases List.mem_singleton.1 hd1 with rfl
            exact .inr ⟨it, .head _, hdo'⟩
        · rw [he] at hd1; exact .inl hd1
      · exact .inr ⟨it', .tail _ hit', defOf_mono s1 hdo⟩
    · rcases List.mem_cons.1 hit with rfl | hit
      · rcases hio with ⟨d', he, hdo'⟩ | ⟨_, hfo⟩
        · exact .inl ⟨d', ih3 d' (by rw [he]; simp), hdo'⟩
        · exact .inr hfo
      · rcases ih2 it' hit with ⟨d, hd, hdo⟩ | hfo
        · exact .inl ⟨d, hd, defOf_mono s1 hdo⟩
        · exact .inr (filterOf_mono s1 hfo)
    · apply ih3
      rcases hio with ⟨d', he, _⟩ | ⟨he, _⟩
      · rw [he]; exact List.mem_append.2 (.inl hd)
      · rw [he]; exact hd

/-! ### The whole program -/

theorem ok_init : Ok ({} : St) := ⟨rfl, fun _ _ h => by simp [AMap.find] at h, by decide, by decide,
  fun _ _ _ h => by simp [AMap.find] at h, fun _ _ h => by simp [AMap.find] at h,
  fun _ _ _ h => by simp at h⟩

theorem setOrders_ok : ∀ {l : List (String × List Nat)} {s t : St} {u : Unit},
    Runs (setOrders l) s u t → Ok s → Ok t
  | [], s, t, u, h, hs => by simp only [setOrders] at h; obtain ⟨-, rfl⟩ := runs_pure h; exact hs
  | (n, o) :: rest, s, t, u, h, hs => by
    simp only [setOrders] at h
    obtain ⟨s', t1, hg, h2⟩ := runs_bind h
    obtain ⟨rfl, rfl⟩ := runs_get hg
    split at h2
    · obtain ⟨u, t2, hu, _⟩ := runs_bind h2; exact (runs_throw hu).elim
    · obtain ⟨u, t2, hu, h3⟩ := runs_bind h2
      obtain ⟨-, rfl⟩ := runs_pure hu
      obtain ⟨u', t3, hm, h4⟩ := runs_bind h3
      have := runs_modify hm
      subst this
      exact setOrders_ok h4 ⟨hs.names, hs.vars, hs.apart, hs.bound, hs.varsInj, hs.numName, hs.cmpNum⟩

theorem declare_step : ∀ {l : List (String × Core.Rel)} {s t : St} {u : Unit},
    Runs (declare l) s u t → Step s t
  | [], s, t, u, h => by simp only [declare] at h; exact pure_step h
  | (n, r) :: rest, s, t, u, h => by
    simp only [declare] at h
    obtain ⟨u1, t1, h1, h2⟩ := runs_bind h
    obtain ⟨p, hp, -⟩ := runs_map h1
    exact (relation_step hp).trans (declare_step h2)

theorem declareTests_step : ∀ {ops : List EF.Cmp} {s t : St} {u : Unit},
    Runs (declareTests ops) s u t → Step s t
  | [], s, t, u, h => by simp only [declareTests] at h; exact pure_step h
  | op :: ops, s, t, u, h => by
    simp only [declareTests] at h
    obtain ⟨u1, t2, h3, h4⟩ := runs_bind h
    obtain ⟨p, hp, -⟩ := runs_map h3
    exact (test_step hp).trans (declareTests_step h4)

theorem declareBuiltins_step : ∀ {l : List String} {s t : St} {u : Unit},
    Runs (declareBuiltins l) s u t → Step s t
  | [], s, t, u, h => by simp only [declareBuiltins] at h; exact declareTests_step h
  | n :: rest, s, t, u, h => by
    simp only [declareBuiltins] at h
    obtain ⟨s', t1, hg, h2⟩ := runs_bind h
    obtain ⟨rfl, rfl⟩ := runs_get hg
    split at h2
    · obtain ⟨u1, t2, h3, h4⟩ := runs_bind h2
      obtain ⟨p, hp, -⟩ := runs_map h3
      exact (relation_step hp).trans (declareBuiltins_step h4)
    · obtain ⟨u1, t2, h3, h4⟩ := runs_bind h2
      exact (pure_step h3).trans (declareBuiltins_step h4)

/-- **The loaded program and the final state of the loader.** -/
private theorem bind_ok'' {α β ε : Type} {x : Except ε α} {g : α → Except ε β} {b : β}
    (h : (x >>= g) = .ok b) : ∃ a, x = .ok a ∧ g a = .ok b := by
  cases x with
  | error e => cases h
  | ok a => exact ⟨a, rfl, h⟩

/-- The relations of aggregation items (the only ones with column orders). -/
def aggName : EF.Item → Option String
  | .agg d => some d.name
  | .top d => some d.name
  | _ => none

theorem setOrders_find : ∀ {l : List (String × List Nat)} {s t : St} {u : Unit},
    Runs (setOrders l) s u t → ∀ n o, t.orders.find n = some o → s.orders.find n = some o ∨ (n, o) ∈ l
  | [], s, t, u, h, n, o, hn => by
    simp only [setOrders] at h; obtain ⟨-, rfl⟩ := runs_pure h; exact .inl hn
  | (m, p) :: rest, s, t, u, h, n, o, hn => by
    simp only [setOrders] at h
    obtain ⟨s', t1, hg, h2⟩ := runs_bind h
    obtain ⟨rfl, rfl⟩ := runs_get hg
    split at h2
    · obtain ⟨u, t2, hu, _⟩ := runs_bind h2; exact (runs_throw hu).elim
    · obtain ⟨u, t2, hu, h3⟩ := runs_bind h2
      obtain ⟨-, rfl⟩ := runs_pure hu
      obtain ⟨u', t3, hm, h4⟩ := runs_bind h3
      have := runs_modify hm; subst this
      rcases setOrders_find h4 n o hn with h5 | h5
      · simp only at h5
        by_cases hnm : n = m
        · subst hnm; rw [find_set_self] at h5; cases h5; exact .inr (by simp)
        · rw [find_set_ne _ _ _ _ hnm] at h5; exact .inl h5
      · exact .inr (List.mem_cons_of_mem _ h5)

theorem aggOrders_mem : ∀ {its : List EF.Item} {os : List (String × List Nat)},
    aggOrders its = .ok os → ∀ n o, (n, o) ∈ os → ∃ it ∈ its, aggName it = some n
  | [], os, h, n, o, hm => by simp only [aggOrders, pure, Except.pure, Except.ok.injEq] at h; subst h; cases hm
  | it :: its, os, h, n, o, hm => by
    cases it with
    | agg d =>
      simp only [aggOrders] at h
      obtain ⟨a, -, h⟩ := bind_ok'' h
      obtain ⟨b, hb, h⟩ := bind_ok'' h
      simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
      rcases List.mem_cons.1 hm with he | he
      · cases he; exact ⟨_, List.mem_cons_self, rfl⟩
      · obtain ⟨it', hit', h'⟩ := aggOrders_mem hb n o he; exact ⟨it', List.mem_cons_of_mem _ hit', h'⟩
    | top d =>
      simp only [aggOrders] at h
      obtain ⟨a, -, h⟩ := bind_ok'' h
      obtain ⟨b, hb, h⟩ := bind_ok'' h
      simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
      rcases List.mem_cons.1 hm with he | he
      · cases he; exact ⟨_, List.mem_cons_self, rfl⟩
      · obtain ⟨it', hit', h'⟩ := aggOrders_mem hb n o he; exact ⟨it', List.mem_cons_of_mem _ hit', h'⟩
    | _ =>
      simp only [aggOrders] at h
      obtain ⟨it', hit', h'⟩ := aggOrders_mem h n o hm; exact ⟨it', List.mem_cons_of_mem _ hit', h'⟩

theorem load_out {pg : EF.Program} {l : Core.Loaded} (h : Load.load pg = .ok l) :
    ∃ s0 sf : St, Ok s0 ∧ Step s0 sf ∧ Ok sf ∧ l.rels = sf.rels.toList ∧
      (∀ d ∈ l.prog.defs, ∃ it ∈ pg.items, DefOf s0 sf it d) ∧
      (∀ it ∈ pg.items, (∃ d ∈ l.prog.defs, DefOf s0 sf it d) ∨ FilterOf s0 sf it) ∧
      (∀ n o, sf.orders.find n = some o → ∃ it ∈ pg.items, aggName it = some n) := by
  unfold load at h
  split at h
  · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  simp only [Except.map] at h
  split at h
  · cases h
  rename_i r hr
  simp only [Except.ok.injEq] at h
  subst h
  have hR : Runs _ {} r.1 r.2 := hr
  obtain ⟨os, t1, h1, h2⟩ := runs_bind hR
  obtain ⟨hos, rfl⟩ := runs_lift h1
  obtain ⟨u1, t2, h3, h4⟩ := runs_bind h2
  have hok2 := setOrders_ok h3 ok_init
  obtain ⟨u2, t3, h5, h6⟩ := runs_bind h4
  obtain ⟨u3, t4, h7, h8⟩ := runs_bind h6
  obtain ⟨u4, t5, h9, h10⟩ := runs_bind h8
  have s5 := (declare_step h5).trans ((declareBuiltins_step h7).trans (declare_step h9))
  have hok5 := (s5 hok2).2.1
  obtain ⟨acc, t6, h11, h12⟩ := runs_bind h10
  have s6 := items_step h11
  obtain ⟨⟨exl, secs⟩, t7, h13, h14⟩ := runs_bind h12
  have s7 := sectionList_step h13
  obtain ⟨sg, t8, hg, h15⟩ := runs_bind h14
  obtain ⟨hsg, ht8⟩ := runs_get hg
  subst sg; subst t8
  obtain ⟨hl, -⟩ := runs_pure h15
  have hok6 := (s6 hok5).2.1
  obtain ⟨o1, o2, -⟩ := items_out h11 hok5 s7
  have hord : t7.orders = t2.orders := by
    rw [((s6.trans s7) hok5).2.2, (s5 hok2).2.2]
  refine ⟨t5, t7, hok5, s6.trans s7, (s7 hok6).2.1, by rw [← hl], fun d hd => ?_, fun it hit => ?_,
    fun n o hn => ?_⟩
  · rw [← hl] at hd
    rcases o1 d hd with hd' | r'
    · simp at hd'
    · exact r'
  · rw [← hl]; exact o2 it hit
  · rw [hord] at hn
    rcases setOrders_find h3 n o hn with h | h
    · simp [AMap.find] at h
    · exact aggOrders_mem hos n o h

end EnfflashVerified.LoadProof

namespace EnfflashVerified.LoadProof
open Efc Efc.Load

/-- **An aggregation item's relation has a number.** -/
theorem agg_numbered {s0 sf : St} {pg : EF.Program} {l : Core.Loaded}
    (hout : ∀ it ∈ pg.items, (∃ d ∈ l.prog.defs, DefOf s0 sf it d) ∨ FilterOf s0 sf it)
    {it : EF.Item} (hit : it ∈ pg.items) {n : String} (hn : aggName it = some n) :
    (sf.numbers.find n).isSome := by
  cases it with
  | agg d =>
    simp only [aggName, Option.some.injEq] at hn; subst hn
    rcases hout _ hit with ⟨e, -, he⟩ | hf
    · cases e <;> simp only [DefOf] at he
      exact Option.isSome_iff_exists.2 ⟨_, he.1⟩
    · exact hf.elim
  | top d =>
    simp only [aggName, Option.some.injEq] at hn; subst hn
    rcases hout _ hit with ⟨e, -, he⟩ | hf
    · cases e <;> simp only [DefOf] at he
      exact Option.isSome_iff_exists.2 ⟨_, he.1⟩
    · exact hf.elim
  | _ => simp [aggName] at hn

end EnfflashVerified.LoadProof
