/-
  The loader on a whole program (`Load.items`, `sectionList`): every step only extends the
  state and keeps the column orders, which the loader sets before any clause (`aggOrders`).
-/
import Proof.Compiler.Load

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
    {s t : St} {r : Core.Def × List Nat}
    (h : Runs (aggregation name columns f args groups results body reads) s r t) : Step s t := by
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
    fun _ _ h => h, Nat.le_refl _⟩, ⟨hs.names, hs.vars, hs.apart, hs.bound⟩, rfl⟩

theorem item_step {acc acc' : ItemsAcc} {it : EF.Item} {s t : St}
    (h : Runs (item acc it) s acc' t) : Step s t := by
  cases it with
  | table td =>
    simp only [item] at h
    obtain ⟨p, t1, h1, h2⟩ := runs_bind h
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

theorem excuses_step {env : List String} : ∀ {f : EF.FE} {s t : St} {cs : List Core.Clause},
    Runs (excuses env f) s cs t → Step s t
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

theorem ruleExcuse_step {r : EF.RuleDef} {ex : Array (List Core.Clause)} {s t : St}
    {x : Nat × Array (List Core.Clause)} (h : Runs (ruleExcuse r ex) s x t) : Step s t := by
  unfold ruleExcuse at h
  split at h
  · obtain ⟨cs, t1, h1, h2⟩ := runs_bind h
    exact (excuses_step h1).trans (pure_step h2)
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

theorem rule_step {rules : Array EF.RuleDef} {ex ex' : Array (List Core.Clause)} {i : Nat}
    {s t : St} {r : Core.Rule} (h : Runs (rule rules ex i) s (r, ex') t) : Step s t := by
  unfold rule at h
  obtain ⟨⟨trg, x⟩, t1, h1, h2⟩ := runs_bind h
  obtain ⟨⟨exc, exl⟩, t2, h3, h4⟩ := runs_bind h2
  obtain ⟨w, t3, h5, h6⟩ := runs_bind h4
  obtain ⟨ev, t4, h7, h8⟩ := runs_bind h6
  obtain ⟨as, t5, h9, h10⟩ := runs_bind h8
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

end EnfflashVerified.LoadProof
