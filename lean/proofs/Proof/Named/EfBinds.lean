/-
  **The filters of a loaded `.ef` program read bound variables** (`binds_load`): the loader refuses the others
  (`clause_binds`). For policies the compiler checks this again (`Check.meaningOk`), together with the columns of the
  definitions, which a file may leave unbound: `let Q(x:int, y:int) := { A(x) }` has no rows.
-/
import Proof.Named.EfCalls
import Spec.Lift
import Proof.Basics

namespace EnfflashVerified.LoadProof
open Efc Efc.Load

variable {sf : St} {ord : AMap (List Nat)}

theorem ordList_mem {α : Type} {o : Option (List Nat)} {args out : List α} [Inhabited α]
    (h : OrdList o args out) (a : α) : a ∈ out ↔ a ∈ args := EnfflashVerified.Gen.Ef.EfProof.ord_mem h a

mutual
theorem te_num : ∀ {e : EF.TE} {ct : Core.Term}, TermIs sf e ct →
    ∀ n ∈ Check.termVars ct, ∃ x ∈ teVars e, sf.vars.find x = some n
  | .var x, .var k, h, n, hn => by
    simp only [Check.termVars, List.mem_singleton] at hn; subst hn; exact ⟨x, by simp [teVars], h⟩
  | .lit _, .const _, _, n, hn => by simp [Check.termVars] at hn
  | .app _ es, .app _ cts, ⟨_, h⟩, n, hn => by
    simp only [Check.termVars] at hn; exact tes_num h n hn
  | .var _, .const _, h, _, _ | .var _, .app .., h, _, _ | .lit _, .var _, h, _, _
  | .lit _, .app .., h, _, _ | .app .., .var _, h, _, _ | .app .., .const _, h, _, _ => h.elim
theorem tes_num : ∀ {es : List EF.TE} {cts : List Core.Term}, TermIs.TermsIs sf es cts →
    ∀ n ∈ Check.termsVars cts, ∃ x ∈ tesVars es, sf.vars.find x = some n
  | [], [], _, n, hn => by simp [Check.termsVars] at hn
  | _ :: _, ct :: cts, ⟨h1, h2⟩, n, hn => by
    simp only [Check.termsVars, List.mem_append] at hn
    simp only [tesVars, List.mem_append]
    rcases hn with hn | hn
    · obtain ⟨x, hx, h⟩ := te_num h1 n hn; exact ⟨x, .inl hx, h⟩
    · obtain ⟨x, hx, h⟩ := tes_num h2 n hn; exact ⟨x, .inr hx, h⟩
  | [], _ :: _, h, _, _ | _ :: _, [], h, _, _ => h.elim
end

theorem mem_tes (x : String) : ∀ ts : List EF.TE, x ∈ tesVars ts ↔ ∃ t ∈ ts, x ∈ teVars t
  | [] => by simp [tesVars]
  | t :: ts => by simp [tesVars, mem_tes x ts]

theorem fe_num : ∀ (φ : EF.FE) {cf : Core.Filter}, FilterIs sf ord φ cf →
    ∀ n ∈ Check.filterVars cf, ∃ x ∈ feVars φ, sf.vars.find x = some n
  | .bool b, cf, h, n, hn => by
    cases b <;> cases cf <;> first | exact h.elim | simp [Check.filterVars] at hn
  | .lookup q ts, cf, h, n, hn => by
    cases cf <;> first | exact h.elim | skip
    obtain ⟨_, out, ho, hts⟩ := h
    obtain ⟨x, hx, h⟩ := tes_num hts n hn
    obtain ⟨t, ht, hx⟩ := (mem_tes x out).1 hx
    exact ⟨x, (mem_tes x ts).2 ⟨t, (ordList_mem ho t).1 ht, hx⟩, h⟩
  | .cmp l op r, cf, h, n, hn => by
    cases cf <;> first | exact h.elim | skip
    rename_i p cts
    rcases cts with _ | ⟨cl, _ | ⟨cr, _ | ⟨_, _⟩⟩⟩ <;> first | exact h.elim | skip
    obtain ⟨_, h1, h2⟩ := h
    simp only [Check.filterVars, Check.termsVars, List.append_nil, List.mem_append] at hn
    simp only [feVars, List.mem_append]
    rcases hn with hn | hn
    · obtain ⟨x, hx, h⟩ := te_num h1 n hn; exact ⟨x, .inl hx, h⟩
    · obtain ⟨x, hx, h⟩ := te_num h2 n hn; exact ⟨x, .inr hx, h⟩
  | .and a b, cf, h, n, hn | .or a b, cf, h, n, hn => by
    cases cf <;> first | exact h.elim | skip
    obtain ⟨h1, h2⟩ := h
    simp only [Check.filterVars, List.mem_append] at hn
    simp only [feVars, List.mem_append]
    rcases hn with hn | hn
    · obtain ⟨x, hx, h⟩ := fe_num a h1 n hn; exact ⟨x, .inl hx, h⟩
    · obtain ⟨x, hx, h⟩ := fe_num b h2 n hn; exact ⟨x, .inr hx, h⟩
  | .not a, cf, h, n, hn => by
    cases cf <;> first | exact h.elim | skip
    exact fe_num a h n hn

theorem args_num' : ∀ {lo hi : Nat} {bs : List EF.PA} {cs : List Core.Arg}, ArgsIs sf lo hi bs cs →
    ∀ x, EF.PA.var x ∈ bs → ∀ n, sf.vars.find x = some n → n ∈ Check.argVars cs
  | _, _, [], [], _, x, hx, _, _ => by cases hx
  | lo, hi, a :: bs, c :: cs, ⟨mid, _, _, h1, h2⟩, x, hx, n, hn => by
    rcases List.mem_cons.1 hx with rfl | hx
    · cases c with
      | var k =>
        have h1 : sf.vars.find x = some k := h1
        rw [hn] at h1; cases h1; simp [Check.argVars]
      | val v => exact h1.elim
    · have := args_num' h2 x hx n hn
      cases c <;> simp [Check.argVars, this]
  | _, _, [], _ :: _, h, _, _, _, _ | _, _, _ :: _, [], h, _, _, _, _ => h.elim

theorem conj_num' : ∀ {lo hi : Nat} {g : List EF.GP} {bs : List Core.Atom}, ConjIs sf ord lo hi g bs →
    ∀ x ∈ guardVars g, ∀ n, sf.vars.find x = some n → n ∈ bs.flatMap Check.atomVars
  | _, _, [], [], _, x, hx, _, _ => by simp [guardVars] at hx
  | lo, hi, γ :: g, a :: bs, ⟨mid, _, _, h1, h2⟩, x, hx, n, hn => by
    have hx : x ∈ guardVars [γ] ∨ x ∈ guardVars g := by
      simpa [guardVars] using hx
    rw [List.flatMap_cons, List.mem_append]
    rcases hx with hx | hx
    · left
      cases γ with
      | eqConst y v =>
        cases a with
        | eq k w =>
          have : x = y := by simpa [guardVars] using hx
          subst this
          have h1 := h1.1
          rw [hn] at h1; cases h1; simp [Check.atomVars]
        | pred => exact h1.elim
      | event ep =>
        cases a with
        | eq k w => exact h1.elim
        | pred p cargs =>
          obtain ⟨_, out, ho, ha⟩ := h1
          have hv : EF.PA.var x ∈ ep.args := by
            simp only [guardVars, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_filterMap] at hx
            obtain ⟨b, hb, he⟩ := hx
            cases b <;> simp at he
            subst he; exact hb
          exact args_num' ha x ((ordList_mem ho _).2 hv) n hn
    · exact .inr (conj_num' h2 x hx n hn)
  | _, _, [], _ :: _, h, _, _, _, _ | _, _, _ :: _, [], h, _, _, _, _ => h.elim

theorem conjs_right : ∀ {ks : List (List EF.GP)} {gs : List (List Core.Atom)}, ConjsIs sf ord ks gs →
    ∀ a ∈ gs, ∃ g ∈ ks, ∃ lo hi, ConjIs sf ord lo hi g a
  | [], [], _, a, ha => by cases ha
  | g :: ks, b :: gs, ⟨⟨lo, hi, h, _⟩, h2⟩, a, ha => by
    rcases List.mem_cons.1 ha with rfl | ha
    · exact ⟨g, .head _, lo, hi, h⟩
    · obtain ⟨g', hg, r⟩ := conjs_right h2 a ha; exact ⟨g', .tail _ hg, r⟩
  | [], _ :: _, h, _, _ | _ :: _, [], h, _, _ => h.elim

/-- **The loader refuses a clause with a filter variable that is not bound.** -/
theorem clause_bound {c : EF.EClause} {params : List String} {rs : List Nat} {s t : St} {r : Core.Clause × List Nat}
    (h : Runs (Load.clause c params rs) s r t) :
    ∀ b ∈ (if ((guardFilterVariables c params).patterns.filter (!·.isEmpty)).isEmpty then [params]
      else ((guardFilterVariables c params).patterns.filter (!·.isEmpty)).map (params ++ guardVars ·)),
      ∀ x ∈ feVars (guardFilterVariables c params).filter, x ∈ b := by
  unfold Load.clause at h
  dsimp only at h
  split at h
  · obtain ⟨u, t1, hu, _⟩ := runs_bind h; exact (runs_throw hu).elim
  obtain ⟨u, t1, hu, h2⟩ := runs_bind h
  obtain ⟨-, rfl⟩ := runs_pure hu
  try dsimp only at h2
  split at h2
  · obtain ⟨u, t2, hu, _⟩ := runs_bind h2; exact (runs_throw hu).elim
  rename_i hn
  intro b hb x hx
  by_contra hx'
  refine hn (Classical.choose (Option.ne_none_iff_exists'.1 ?_)) (Classical.choose_spec (Option.ne_none_iff_exists'.1 ?_))
  all_goals
    intro hnone
    rw [List.findSome?_eq_none_iff] at hnone
    have := hnone b hb
    rw [List.find?_eq_none] at this
    exact this x hx (by simpa using hx')

theorem feVars_split : ∀ (f g : EF.FE), g ∈ split f → ∀ x ∈ feVars g, x ∈ feVars f
  | .and a b, g, hg, x, hx => by
    simp only [split, List.mem_append] at hg
    simp only [feVars, List.mem_append]
    exact hg.imp (fun h => feVars_split a g h x hx) (fun h => feVars_split b g h x hx)
  | .bool _, g, hg, x, hx | .lookup .., g, hg, x, hx | .cmp .., g, hg, x, hx | .or .., g, hg, x, hx | .not _, g, hg, x, hx => by
    simp only [split, List.mem_singleton] at hg; subst hg; exact hx

theorem feVars_moves (ps : List String) (x : String) : ∀ (parts : List EF.FE) (acc : List (List EF.GP) × EF.FE),
    x ∈ feVars (parts.foldl (moveStep ps) acc).2 → x ∈ feVars acc.2 ∨ ∃ p ∈ parts, x ∈ feVars p
  | [], _, h => .inl h
  | p :: parts, acc, h => by
    rcases feVars_moves ps x parts _ h with h | ⟨q, hq, h⟩
    · unfold moveStep at h
      split at h
      · exact .inl h
      · dsimp only at h
        split at h
        · exact .inr ⟨p, .head _, h⟩
        · simp only [feVars, List.mem_append] at h
          exact h.imp id fun h => ⟨p, .head _, h⟩
    · exact .inr ⟨q, .tail _ hq, h⟩

/-- Moving atoms into the guards adds no variable to the filter. -/
theorem feVars_guardFilter {c : EF.EClause} {ps : List String} {x : String} (h : x ∈ feVars (guardFilterVariables c ps).filter) :
    x ∈ feVars c.filter := by
  rcases feVars_moves ps x _ _ h with h | ⟨g, hg, h⟩
  · simp [feVars] at h
  · exact feVars_split _ g hg x h

/-- The variables of the filter of a loaded clause: each is a parameter, or in each conjunction of guards. -/
theorem clause_binds {c : EF.EClause} {params : List String} {rs : List Nat} {s t : St} {r : Core.Clause × List Nat}
    (h : Runs (Load.clause c params rs) s r t) (hok : Ok s) (hle : Le t sf) :
    ∀ n ∈ Check.filterVars r.1.filter,
      (r.1.guards = [] → ∃ x ∈ params, x ∈ feVars c.filter ∧ sf.vars.find x = some n) ∧
      ∀ k ∈ r.1.guards, (∃ x ∈ params, x ∈ feVars c.filter ∧ sf.vars.find x = some n) ∨ n ∈ k.flatMap Check.atomVars := by
  intro n hn
  obtain ⟨-, h2, h3⟩ := clause_is h hok hle
  have hb := clause_bound h
  obtain ⟨x, hx, hf⟩ := fe_num _ h3 n hn
  have hx0 := feVars_guardFilter hx
  by_cases he : ((guardFilterVariables c params).patterns.filter (!·.isEmpty)).isEmpty = true
  · rw [if_pos he] at hb
    have := hb _ (List.mem_singleton_self _) x hx
    exact ⟨fun _ => ⟨x, this, hx0, hf⟩, fun _ _ => .inl ⟨x, this, hx0, hf⟩⟩
  · rw [if_neg he] at hb
    refine ⟨fun hg => ?_, fun k hk => ?_⟩
    · exfalso
      rw [hg] at h2
      revert h2 he
      generalize (guardFilterVariables c params).patterns.filter (!·.isEmpty) = ks
      intro h2 he
      cases ks with
      | nil => exact he rfl
      | cons => exact h2
    · obtain ⟨g, hg, lo, hi, hc⟩ := conjs_right h2 k hk
      rcases List.mem_append.1 (hb _ (List.mem_map_of_mem hg) x hx) with h | h
      · exact .inl ⟨x, h, hx0, hf⟩
      · exact .inr (conj_num' hc x h n hf)

/-- What `clause_binds` says is what `bindsFilter` checks. -/
theorem bindsFilter_of {ps : List ℕ} {c : Core.Clause} (h : ∀ n ∈ Check.filterVars c.filter,
    (c.guards = [] → n ∈ ps) ∧ ∀ k ∈ c.guards, n ∈ ps ∨ n ∈ k.flatMap Check.atomVars) : Check.bindsFilter ps c = true := by
  unfold Check.bindsFilter
  split
  · rename_i he
    exact List.all_eq_true.2 fun n hn => List.contains_iff_mem.2 ((h n hn).1 (List.isEmpty_iff.1 he))
  · refine List.all_eq_true.2 fun k hk => List.all_eq_true.2 fun n hn => ?_
    simp only [Bool.or_eq_true, List.contains_iff_mem]
    exact (h n hn).2 k hk

/-- A clause without parameters, loaded. -/
theorem loadedIn_binds {s0 : St} {c : EF.EClause} {cc : Core.Clause} (h : LoadedIn s0 sf c [] cc) (h0 : Ok s0) :
    Check.bindsFilter [] cc = true := by
  obtain ⟨reads, rs, s1, t1, hr, a, b⟩ := h
  have ok1 := (a h0).2.1
  have hb := clause_binds hr ok1 (b (clause_step hr ok1).2.1).1
  exact bindsFilter_of fun n hn => ⟨fun h => let ⟨_, hx, _⟩ := (hb n hn).1 h; absurd hx List.not_mem_nil,
    fun k hk => ((hb n hn).2 k hk).imp (fun ⟨_, hx, _⟩ => absurd hx List.not_mem_nil) id⟩

/-- **The clauses of an excuse read variables that they or the trigger bind.** -/
theorem excuses_binds {env used : List String} : ∀ {f : EF.FE} {s t : St} {cs : List Core.Clause},
    Runs (excuses env used f) s cs t → Ok s → Le t sf → ∀ c ∈ cs,
      Check.bindsFilter ((env.filter fun x => decide (x ∈ feVars f)).filterMap sf.vars.find) c = true := by
  have key : ∀ {f : EF.FE} {s t : St} {cs : List Core.Clause}, Runs (excuses env used f) s cs t → Ok s → Le t sf →
      ∀ c ∈ cs, ∀ n ∈ Check.filterVars c.filter, (c.guards = [] → ∃ x ∈ env, x ∈ feVars f ∧ sf.vars.find x = some n) ∧
        ∀ k ∈ c.guards, (∃ x ∈ env, x ∈ feVars f ∧ sf.vars.find x = some n) ∨ n ∈ k.flatMap Check.atomVars := by
    intro f
    induction f with
    | and f g ihf ihg =>
      intro s t cs h hok hle c hc n hn
      simp only [excuses] at h
      obtain ⟨a, t1, h1, h2⟩ := runs_bind h
      obtain ⟨b, t2, h3, h4⟩ := runs_bind h2
      obtain ⟨rfl, rfl⟩ := runs_pure h4
      obtain ⟨-, k1, -⟩ := excuses_step h1 hok
      obtain ⟨l2, -, -⟩ := excuses_step h3 k1
      simp only [feVars, List.mem_append]
      rcases List.mem_append.1 hc with hc | hc
      · have := ihf h1 hok (l2.trans hle) c hc n hn
        exact ⟨fun h => let ⟨x, a, b, c⟩ := this.1 h; ⟨x, a, .inl b, c⟩, fun k hk => (this.2 k hk).imp (fun ⟨x, a, b, c⟩ => ⟨x, a, .inl b, c⟩) id⟩
      · have := ihg h3 k1 hle c hc n hn
        exact ⟨fun h => let ⟨x, a, b, c⟩ := this.1 h; ⟨x, a, .inr b, c⟩, fun k hk => (this.2 k hk).imp (fun ⟨x, a, b, c⟩ => ⟨x, a, .inr b, c⟩) id⟩
    | not f _ =>
      intro s t cs h hok hle c hc
      simp only [excuses] at h
      obtain ⟨⟨cc, rs⟩, t1, h1, h2⟩ := runs_bind h
      obtain ⟨rfl, rfl⟩ := runs_pure h2
      obtain rfl := List.mem_singleton.1 hc
      simp only [feVars]
      exact clause_binds h1 hok hle
    | _ => intro s t cs h; simp only [excuses] at h; exact (runs_throw h).elim
  intro f s t cs h hok hle c hc
  have hm : ∀ n, (∃ x ∈ env, x ∈ feVars f ∧ sf.vars.find x = some n) → n ∈ (env.filter fun x => decide (x ∈ feVars f)).filterMap sf.vars.find :=
    fun n ⟨x, a, b, c⟩ => List.mem_filterMap.2 ⟨x, List.mem_filter.2 ⟨a, decide_eq_true b⟩, c⟩
  exact bindsFilter_of fun n hn => ⟨fun h0 => hm n ((key h hok hle c hc n hn).1 h0), fun k hk => ((key h hok hle c hc n hn).2 k hk).imp (hm n) id⟩

/-- The variables of a filter let. -/
theorem argVars_vars : ∀ ks : List ℕ, Check.argVars (ks.map Core.Arg.var) = ks
  | [] => rfl
  | k :: ks => congrArg (k :: ·) (argVars_vars ks)

open LoadNums in
/-- One item: a filter let that is new reads bound variables. -/
theorem item_binds {acc acc' : ItemsAcc} {it : EF.Item} {s t : St} (h : Runs (item acc it) s acc' t) (hs : Ok s)
    (hi : ∀ r ∈ s.rels, Check.relBinds r = true) (hn : InvJ (fun _ => True) s) (hd : DBelow s.calls.size acc.defs) :
    ∀ r ∈ t.rels, Check.relBinds r = true := by
  by_cases hf : ∃ d, it = .let_ d ∧ d.isFilter = true
  · obtain ⟨d, rfl, hflt⟩ := hf
    simp only [item, hflt, if_true] at h
    obtain ⟨args, t1, h1, h2⟩ := runs_bind h
    obtain ⟨⟨body, reads⟩, t2, h3, h4⟩ := runs_bind h2
    obtain ⟨p, t3, h5, h6⟩ := runs_bind h4
    obtain ⟨u, t4, h7, h8⟩ := runs_bind h6
    obtain rfl := runs_modify h7
    obtain ⟨-, rfl⟩ := runs_pure h8
    have s1 : Step s t1 := mapM_step (fun _ _ _ _ h => by obtain ⟨k, hk, rfl⟩ := runs_map h; exact var_step hk) h1
    obtain ⟨ks, rfl, hks⟩ := vars_args (fun c : String × Efc.Ty => c.1) h1 hs
    have ok1 := (s1 hs).2.1
    have st2 := clause_step h3
    have hb := clause_binds h3 ok1 (Le.refl t2)
    have hks2 : ColsIs t2 (d.params.map (·.1)) ks := cols_le (st2 ok1).1 hks
    have hold : InvJ (fun r => Check.relBinds r = true) s := fun r hr => by
      have h1 := hn r hr
      have h2 := hi r hr
      cases r with
      | check k => exact h1
      | rows => trivial
      | test a c => exact ⟨h1.1, h2⟩
    obtain ⟨i1, l1, -⟩ := tr_mapM (P := Any) (fun _ _ _ _ _ => trivial) (fun _ _ => tr_map (tr_any (tr_var _))) _ _ _ _ _ h1 hold (Nat.zero_le _)
    obtain ⟨i2, l2, hcb⟩ := tr_clause _ _ _ 0 _ _ _ h3 i1 (Nat.zero_le _)
    have hnew : Check.relBinds (.test (ks.map Core.Arg.var) body) = true := by
      show Check.bindsFilter (Check.argVars _) body = true
      rw [argVars_vars]
      have hmem : ∀ n, (∃ x ∈ d.params.map (·.1), x ∈ feVars d.clause.filter ∧ t2.vars.find x = some n) → n ∈ ks := by
        rintro n ⟨x, hx, -, hf⟩
        obtain ⟨k, hk, hxk⟩ := forall₂_mem_left hks2 hx
        rw [hxk] at hf; cases hf; exact hk
      exact bindsFilter_of fun n hn => ⟨fun h => hmem n ((hb n hn).1 h), fun k hk => ((hb n hn).2 k hk).imp (hmem n) id⟩
    obtain ⟨i3, -, -⟩ := tr_relation (n := t2.calls.size) (J := fun r => Check.relBinds r = true) d.name (.test (ks.map Core.Arg.var) body) ⟨hcb, hnew⟩ _ _ _ h5 i2 le_rfl
    intro r hr
    have := i3 r hr
    cases r with
    | check k => rfl
    | rows => rfl
    | test a c => exact this.2
  · have hold : InvJ (fun r => Check.relBinds r = true) s := fun r hr => by
      have h1 := hn r hr
      have h2 := hi r hr
      cases r with
      | check k => exact h1
      | rows => trivial
      | test a c => exact ⟨h1.1, h2⟩
    obtain ⟨i, -, -⟩ := tr_item acc it _ (fun h => absurd h hf) hd _ _ _ h hold le_rfl
    intro r hr
    have := i r hr
    cases r with
    | check k => rfl
    | rows => rfl
    | test a c => exact this.2

open LoadNums in
theorem items_binds : ∀ {its : List EF.Item} {acc acc' : ItemsAcc} {s t : St}, Runs (items its acc) s acc' t → Ok s →
    (∀ r ∈ s.rels, Check.relBinds r = true) → InvJ (fun _ => True) s → DBelow s.calls.size acc.defs →
    (∀ r ∈ t.rels, Check.relBinds r = true)
  | [], _, _, _, _, h, _, hi, _, _ => by
    simp only [Load.items] at h
    obtain ⟨-, rfl⟩ := runs_pure h
    exact hi
  | it :: its, acc, acc', s, t, h, hs, hi, hn, hd => by
    simp only [Load.items] at h
    obtain ⟨a, t1, h1, h2⟩ := runs_bind h
    obtain ⟨i1, -, hd1⟩ := tr_item acc it _ (fun _ _ _ => trivial) hd _ _ _ h1 hn le_rfl
    exact items_binds h2 ((item_step h1) hs).2.1 (item_binds h1 hs hi hn hd) i1 hd1

open LoadNums in
/-- The filter lets of a loaded file read bound variables. -/
theorem rels_binds {pg : EF.Program} {l : Core.Loaded} (h : Load.load pg = .ok l) : ∀ r ∈ l.rels, Check.relBinds r = true := by
  obtain ⟨-, sf, -, -, -, -, -, -, -, -, -, -, -, -, -, hgo⟩ := load_full h
  have hR : Runs (loadGo pg) {} l sf := hgo
  unfold loadGo at hR
  obtain ⟨os, t1, h1, h2⟩ := runs_bind hR
  have i0 : InvJ (fun _ => False) ({} : St) := fun r hr => by simp at hr
  obtain ⟨hos, rfl⟩ := runs_lift h1
  obtain ⟨u1, t2, h3, h4⟩ := runs_bind h2
  have hok2 := setOrders_ok h3 ok_init
  obtain ⟨i2, -, -⟩ := tr_setOrders os 0 _ _ _ h3 i0 (Nat.zero_le _)
  obtain ⟨u2, t3, h5, h6⟩ := runs_bind h4
  obtain ⟨i3, -, -⟩ := tr_declare _ 0 (fun d hd => by obtain ⟨e, -, rfl⟩ := List.mem_map.1 hd; exact ⟨_, _, rfl⟩) _ _ _ h5 i2 (Nat.zero_le _)
  obtain ⟨u3, t4, h7, h8⟩ := runs_bind h6
  obtain ⟨i4, -, -⟩ := tr_declareBuiltins _ 0 _ _ _ h7 i3 (Nat.zero_le _)
  obtain ⟨u4, t5, h9, h10⟩ := runs_bind h8
  obtain ⟨i5, -, -⟩ := tr_declare _ 0 (fun d hd => by obtain ⟨e, -, rfl⟩ := List.mem_map.1 hd; exact ⟨_, _, rfl⟩) _ _ _ h9 i4 (Nat.zero_le _)
  have hok5 := (((declare_step h5).trans ((declareBuiltins_step h7).trans (declare_step h9))) hok2).2.1
  obtain ⟨acc, t6, h11, h12⟩ := runs_bind h10
  have i5' : InvJ (fun _ => True) t5 := fun r hr => by
    have := i5 r hr
    cases r with
    | check k => exact this
    | rows => trivial
    | test a c => exact this.2.elim
  have b6 := items_binds h11 hok5 (fun r hr => by
    have := i5 r hr
    cases r with
    | test a c => exact this.2.elim
    | _ => rfl) i5' fun d hd => by simp at hd
  obtain ⟨i6, -, hd⟩ := tr_items (fun _ _ => trivial) _ {} 0 (fun d hd => by simp at hd) _ _ _ h11 i5' (Nat.zero_le _)
  have i6' : InvJ (fun r => Check.relBinds r = true) t6 := fun r hr => by
    have h1 := i6 r hr
    have h2 := b6 r hr
    cases r with
    | check k => exact h1
    | rows => trivial
    | test a c => exact ⟨h1.1, h2⟩
  obtain ⟨⟨ex, secs⟩, t7, h13, h14⟩ := runs_bind h12
  obtain ⟨i7, -, -⟩ := tr_sectionList _ _ _ #[] 0 (fun cs hcs c hc => by simp at hcs; subst hcs; cases hc) (by simp) _ _ _ h13 i6' (Nat.zero_le _)
  obtain ⟨s, t8, h15, h16⟩ := runs_bind h14
  obtain ⟨rfl, rfl⟩ := runs_get h15
  obtain ⟨hl, rfl⟩ := runs_pure h16
  intro r hr
  have := i7 r (by rw [← hl] at hr; simpa using hr)
  cases r with
  | check k => rfl
  | rows => rfl
  | test a c => exact this.2

/-- **The filters of a loaded file read bound variables.** -/
theorem binds_load {pg : EF.Program} {l : Core.Loaded} (h : Load.load pg = .ok l) : BindsOk l := by
  refine ⟨?_, rels_binds h, ?_⟩
  · obtain ⟨s0, sf, ok0, -, -, -, hdef, -⟩ := load_full h
    intro d hd c hc
    obtain ⟨it, -, hof⟩ := hdef d hd
    cases it <;> cases d <;> simp only [DefOf] at hof <;> try exact hof.elim
    case table.table td p cols add rm =>
      obtain ⟨-, -, -, h1, -, h2⟩ := hof
      cases rm with
      | none => simp only [Check.defClauses, List.mem_singleton] at hc; subst hc; exact loadedIn_binds h1 ok0
      | some rc =>
        simp only [Check.defClauses, List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl
        · exact loadedIn_binds h1 ok0
        · cases hr : td.remove with
          | none => rw [hr] at h2; exact h2.elim
          | some c' => rw [hr] at h2; exact loadedIn_binds h2 ok0
    all_goals
      simp only [Check.defClauses, List.mem_singleton] at hc; subst hc
      first
      | exact loadedIn_binds hof.2.2.2.1 ok0
      | exact loadedIn_binds hof.2.2.2 ok0
      | exact loadedIn_binds hof.2.1 ok0
  · intro r hr
    obtain ⟨s0, sf, ok0, -, -, -, -, -, -, -, -, hsecs, -⟩ := load_full h
    obtain ⟨sec, hsec, hrs⟩ := List.mem_flatMap.1 hr
    obtain ⟨sd, -, -, hrules⟩ := forall₂_mem_right hsecs hsec
    obtain ⟨i, -, rd, -, hof, -⟩ := forall₂_mem_right hrules hrs
    exact loadedIn_binds hof.1 ok0

end EnfflashVerified.LoadProof
