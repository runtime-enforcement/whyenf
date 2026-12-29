import Proof.New.Checks.Static
import Proof.New.Checks.Events

/-!
  **Check 12 of `Fragment.checks`**, `RunCheck.tpOk` (`check12`): `_tp` has a number and its name, no rule and no definition writes
  it, and the program reads it if the held table of an effect is marked. For the last part: the rule of such an effect has the guard
  `_tp(_start)` (`compile_reads`), and the loader notes the relation of every guard as read (`load_reads`).
-/

namespace EnfflashVerified.Checks
open Efc Efc.Load LoadProof EnfflashVerified.NoCircle EnfflashVerified.FreshNames
open EnfflashVerified.Gen.Ef.EfProof (loadGo_out)

variable {n : String}

/-- A guard of the clause is an atom of `n`. -/
def Reads (n : String) (ps : List (List EF.GP)) : Prop := ∃ g ∈ ps, ∃ ep : EF.EP, .event ep ∈ g ∧ ep.name = n

/-! ### The compiler -/

theorem inlineConj_reads {a : EF.LetDef} {G : List EF.GP} (ha : a.name ≠ n) {ep : EF.EP} (hn : ep.name = n) : ∀ {g o : List EF.GP}
    {e : List EF.FE}, EF.inlineConj a G g = .ok (o, e) → .event ep ∈ g → .event ep ∈ o
  | [], _, _, _, h => nomatch h
  | x :: g, o, e, h, hm => by
    simp only [EF.inlineConj] at h
    obtain ⟨⟨o1, e1⟩, h1, h⟩ := bind_ok' h
    obtain ⟨⟨o2, e2⟩, h2, h⟩ := bind_ok' h
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    rcases List.mem_cons.1 hm with rfl | hm
    · have hb : (ep.name == a.name) = false := by simpa [hn] using Ne.symm ha
      simp only [EF.inlineGuard, hb, Bool.false_eq_true, if_false, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h1
      obtain ⟨rfl, -⟩ := h1
      simp
    · exact List.mem_append_right _ (inlineConj_reads ha hn h2 hm)

theorem inlinePats_reads {a : EF.LetDef} {G : List EF.GP} (ha : a.name ≠ n) : ∀ {ps os : List (List EF.GP)} {e : List EF.FE},
    EF.inlinePats a G ps = .ok (os, e) → Reads n ps → Reads n os
  | [], _, _, _, ⟨_, h, _⟩ => nomatch h
  | g :: ps, os, e, h, ⟨x, hx, ep, he, hn⟩ => by
    simp only [EF.inlinePats] at h
    obtain ⟨⟨o1, e1⟩, h1, h⟩ := bind_ok' h
    obtain ⟨⟨o2, e2⟩, h2, h⟩ := bind_ok' h
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨_, .head _, ep, inlineConj_reads ha hn h1 he, hn⟩
    · obtain ⟨y, hy, r⟩ := inlinePats_reads ha h2 ⟨x, hx, ep, he, hn⟩
      exact ⟨y, .tail _ hy, r⟩

theorem inline_reads {a : EF.LetDef} (ha : a.name ≠ n) {c c' : EF.EClause} (h : EF.inlineInClause a c = .ok c') (hr : Reads n c.patterns) :
    Reads n c'.patterns := by
  unfold EF.inlineInClause at h
  dsimp only at h
  split at h
  · simp only [pure, Except.pure, Except.ok.injEq] at h; exact h ▸ hr
  rw [pure_bind] at h
  split at h
  · exact absurd h (Front.throw_bind_ne _ _ _)
  rw [pure_bind] at h
  split at h
  · exact absurd h (Front.throw_bind_ne _ _ _)
  rw [pure_bind] at h
  split at h
  · exact absurd h (Front.throw_bind_ne _ _ _)
  rw [pure_bind] at h
  obtain ⟨⟨ps, ex⟩, h1, h⟩ := bind_ok' h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  exact inlinePats_reads ha h1 hr

theorem mapRules_reads {f : EF.EClause → Except String EF.EClause} (hf : ∀ c c', f c = .ok c' → Reads n c.patterns → Reads n c'.patterns) :
    ∀ {rs rs' : List EF.RuleDef}, EF.mapRules f rs = .ok rs' → (∃ r ∈ rs, Reads n r.trigger.patterns) → ∃ r ∈ rs', Reads n r.trigger.patterns
  | [], _, _, ⟨_, h, _⟩ => nomatch h
  | r :: rs, rs', h, ⟨x, hx, hr⟩ => by
    simp only [EF.mapRules] at h
    obtain ⟨t, h1, h⟩ := bind_ok' h
    obtain ⟨rest, h2, h⟩ := bind_ok' h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨_, .head _, hf _ _ h1 hr⟩
    · obtain ⟨y, hy, r⟩ := mapRules_reads hf h2 ⟨x, hx, hr⟩
      exact ⟨y, .tail _ hy, r⟩

theorem mapClauses_reads {f : EF.EClause → Except String EF.EClause} (hf : ∀ c c', f c = .ok c' → Reads n c.patterns → Reads n c'.patterns)
    {p q : EF.Program} {drop : String} (h : EF.mapClauses p f drop = .ok q) (hr : ∃ r ∈ p.rules, Reads n r.trigger.patterns) :
    ∃ r ∈ q.rules, Reads n r.trigger.patterns := by
  simp only [EF.mapClauses] at h
  obtain ⟨_, _, h⟩ := bind_ok' h
  obtain ⟨_, _, h⟩ := bind_ok' h
  obtain ⟨_, _, h⟩ := bind_ok' h
  obtain ⟨_, _, h⟩ := bind_ok' h
  obtain ⟨rules, h1, h⟩ := bind_ok' h
  obtain ⟨_, _, h⟩ := bind_ok' h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  exact mapRules_reads hf h1 hr

/-- Compression keeps the atoms of what is not a let. -/
theorem compressed_reads : ∀ {p q : EF.Program}, Compressed p q → n ∉ pnames p → (∃ r ∈ p.rules, Reads n r.trigger.patterns) →
    ∃ r ∈ q.rules, Reads n r.trigger.patterns
  | _, _, .refl _, _, h => h
  | _, _, .step _ ha _ hm hq, hn, h =>
    compressed_reads hq (fun h => hn ((mapClauses_decls hm).2.2 _ h)) (mapClauses_reads (fun _ _ => inline_reads fun e =>
      hn (List.mem_map.2 ⟨_, ha, e⟩)) hm h)

theorem reorder_reads {p : EF.Program} (h : ∃ r ∈ p.rules, Reads n r.trigger.patterns) :
    ∃ r ∈ (EF.reorderProgram p).rules, Reads n r.trigger.patterns := by
  unfold EF.reorderProgram
  split
  · rename_i q hq
    refine mapClauses_reads (fun c c' hc ⟨g, hg, ep, he, hn⟩ => ?_) hq h
    simp only [pure, Except.pure, Except.ok.injEq] at hc
    subst hc
    refine ⟨_, List.mem_map_of_mem hg, ep, ?_, hn⟩
    unfold EF.reorderConj
    simp only [List.mem_append, List.mem_filter, he, true_and, Bool.not_eq_true']
    exact (Bool.eq_false_or_eq_true _).symm
  · exact h

/-- **The rule of an effect whose held table is marked** has a guard of `_tp`. -/
theorem compile_reads {sg : Efc.Sig} {py : Option String} {tnf : Enf.TNFormula} {pg : EF.Program} (h : EF.compile sg py tnf = .ok pg)
    (hn : ∀ q ∈ tnf.letMap, ∀ e ∈ ends, "_tp" ≠ q.2.name ++ e) (hu : RunCheck.tpUsedB tnf = true) :
    ∃ r ∈ pg.rules, Reads "_tp" r.trigger.patterns := by
  obtain ⟨cl, hcl, hu⟩ := List.any_eq_true.1 hu
  obtain ⟨e, he, hu⟩ := List.any_eq_true.1 hu
  simp only [EF.compile] at h
  obtain ⟨_, -, h⟩ := bind_ok' h
  obtain ⟨lets, h1, h⟩ := bind_ok' h
  obtain ⟨items, h2, h⟩ := bind_ok' h
  split at h
  · exact absurd h (Front.throw_bind_ne _ _ _)
  obtain ⟨_, -, h⟩ := bind_ok' h
  split at h
  · exact absurd h (Front.throw_bind_ne _ _ _)
  obtain ⟨_, -, h⟩ := bind_ok' h
  split at h
  · exact absurd h (Front.throw_bind_ne _ _ _)
  obtain ⟨_, -, h⟩ := bind_ok' h
  obtain ⟨pc, hpc, h⟩ := bind_ok' h
  obtain ⟨q, hq, h⟩ := bind_ok' h
  split at h
  · exact absurd h (Front.throw_bind_ne _ _ _)
  obtain ⟨_, -, h⟩ := bind_ok' h
  split at h
  · exact absurd h (Front.throw_bind_ne _ _ _)
  obtain ⟨_, -, h⟩ := bind_ok' h
  obtain ⟨_, -, h⟩ := bind_ok' h
  obtain ⟨_, -, h⟩ := bind_ok' h
  split at h
  · cases h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  refine reorder_reads (compressed_reads (compress_chain hq) (fun hm => ?_) ?_)
  · obtain ⟨it, hit, e1⟩ := List.mem_map.1 hm
    obtain ⟨cl, hcl, e, he, hn'⟩ := compileLets_names h2 it hit
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hcl
    have hF := LetMapOrder.mapM_forall (R := fun x tl => EF.findLet tnf.letMap x = .ok tl) (fun _ _ h => h) h1
    obtain ⟨q, hq, -, e2⟩ := findLet_mem ((List.forall₂_iff_get.1 hF).2 j (hF.length_eq ▸ hj) hj)
    exact hn q hq e he (by rw [← e1, hn', e2]; rfl)
  · obtain ⟨rs, hrs, hrel⟩ := rule_in_flatten.forall₂_mem_left'' (mapM_except_forall₂ hpc) cl hcl
    obtain ⟨trig, lo, -, rfl⟩ := clauseRules_mem hrel
    obtain ⟨r, hr⟩ : ∃ r, EF.effectRule lo trig e = some r := by
      cases e <;> first | exact ⟨_, rfl⟩ | simp [EF.Effect.held] at hu
    refine ⟨_, rule_in_flatten hpc hcl (r := r) (fun rs' h' => ?_) _, ?_⟩
    · rw [hrel] at h'; cases h'; exact List.mem_filterMap.2 ⟨e, he, hr⟩
    · have hp : ∀ known, (EF.guardObligation known r).trigger.patterns = r.trigger.patterns := fun known => by
        unfold EF.guardObligation; dsimp only; split_ifs <;> rfl
      rw [hp, (effectRule_out hr).1, if_pos hu]
      unfold EF.addGuard
      dsimp only
      cases trig.patterns with
      | nil => exact ⟨_, .head _, ⟨"_tp", [.var "_start"]⟩, .head _, rfl⟩
      | cons g gs => exact ⟨_, .head _, ⟨"_tp", [.var "_start"]⟩, by simp [EF.outTp], rfl⟩

/-! ### The loader -/

/-- `n` has a number that is noted as read. -/
def Noted (n : String) (s : St) : Prop := ∃ p, s.numbers.find n = some p ∧ p ∈ s.used

/-- A step of the loader that keeps what is noted. -/
theorem Noted.mono {s t : St} (h : Noted n s) (hs : LoadProof.Ok s) (h1 : Step s t) (h2 : Keep (fun _ _ => True) s t) : Noted n t :=
  let ⟨p, a, b⟩ := h; ⟨p, (h1 hs).1.numbers _ _ a, h2.1.2 p b⟩

theorem cmps_true : Cmps fun _ _ => True := fun _ => trivial

theorem atom_reads {ep : EF.EP} {rs : List ℕ} {s t : St} {r} (h : Runs (Load.atom rs (.event ep)) s r t) (hs : LoadProof.Ok s) (hn : ep.name = n) :
    Noted n t := by
  simp only [Load.atom] at h
  obtain ⟨p, t1, h1, h2⟩ := runs_bind h
  obtain ⟨rfl, hp⟩ := number_le h1
  obtain ⟨s2, t2, h3, h4⟩ := runs_bind h2
  obtain ⟨rfl, rfl⟩ := runs_get h3
  have key : ∀ {s u}, Runs (do let reads ← Load.read p rs; pure (Core.Atom.pred p (← patArgs (← ordered ep.name ep.args)), reads)) s r u →
      LoadProof.Ok s → s.numbers.find ep.name = some p → Noted n u := fun {s u} h hs hp => by
    obtain ⟨_, t3, h5, h6⟩ := runs_bind h
    have hs3 := (read_step h5 hs).2.1
    have h7 : Noted n t3 := by
      unfold Load.read at h5
      obtain ⟨_, t4, h8, h9⟩ := runs_bind h5
      obtain ⟨-, rfl⟩ := runs_pure h9
      obtain rfl := runs_modify h8
      refine ⟨p, hn ▸ hp, ?_⟩
      dsimp only
      split
      · rename_i hc; exact List.contains_iff_mem.1 hc
      · exact .head _
    obtain ⟨_, t4, h8, h9⟩ := runs_bind h6
    obtain ⟨rfl, -⟩ := ordered_eq h8
    obtain ⟨_, t5, h10, h11⟩ := runs_bind h9
    obtain ⟨-, rfl⟩ := runs_pure h11
    exact h7.mono hs3 (patArgs_step h10) (k_patArgs _ _ _ _ h10)
  split at h4
  · exact key h4 hs hp
  · exact (throw_not (runs_bind h4).choose_spec.choose_spec.1).elim

theorem conjunction_reads {ep : EF.EP} (hn : ep.name = n) : ∀ {gs : List EF.GP} {rs : List ℕ} {s t : St} {r},
    Runs (Load.conjunction rs gs) s r t → LoadProof.Ok s → .event ep ∈ gs → Noted n t
  | [], _, _, _, _, _, _, h => nomatch h
  | g :: gs, rs, s, t, r, h, hs, hm => by
    simp only [Load.conjunction] at h
    obtain ⟨⟨a, rs1⟩, t1, h1, h2⟩ := runs_bind h
    obtain ⟨⟨cs, rs2⟩, t2, h3, h4⟩ := runs_bind h2
    obtain ⟨-, rfl⟩ := runs_pure h4
    have hs1 := (atom_step h1 hs).2.1
    rcases List.mem_cons.1 hm with rfl | hm
    · exact (atom_reads h1 hs hn).mono hs1 (conjunction_step h3) (k_conjunction _ _ _ _ _ h3)
    · exact conjunction_reads hn h3 hs1 hm

theorem conjunctions_reads : ∀ {gs : List (List EF.GP)} {rs : List ℕ} {s t : St} {r}, Runs (Load.conjunctions rs gs) s r t → LoadProof.Ok s →
    Reads n gs → Noted n t
  | [], _, _, _, _, _, _, ⟨_, h, _⟩ => nomatch h
  | g :: gs, rs, s, t, r, h, hs, ⟨x, hx, ep, he, hn⟩ => by
    simp only [Load.conjunctions] at h
    obtain ⟨⟨a, rs1⟩, t1, h1, h2⟩ := runs_bind h
    obtain ⟨⟨cs, rs2⟩, t2, h3, h4⟩ := runs_bind h2
    obtain ⟨-, rfl⟩ := runs_pure h4
    have hs1 := (conjunction_step h1 hs).2.1
    rcases List.mem_cons.1 hx with rfl | hx
    · exact (conjunction_reads hn h1 hs he).mono hs1 (conjunctions_step h3) (k_conjunctions _ _ _ _ _ h3)
    · exact conjunctions_reads h3 hs1 ⟨x, hx, ep, he, hn⟩

theorem move_reads {ps : List String} : ∀ (fs : List EF.FE) (acc : List (List EF.GP) × EF.FE), Reads n acc.1 →
    Reads n (fs.foldl (moveStep ps) acc).1
  | [], _, h => h
  | f :: fs, acc, h => by
    refine move_reads fs _ ?_
    unfold moveStep
    split
    · obtain ⟨g, hg, ep, he, hn⟩ := h
      exact ⟨_, List.mem_map_of_mem hg, ep, List.mem_append_left _ he, hn⟩
    · exact h

theorem clause_reads {c : EF.EClause} {ps : List String} {rs : List ℕ} {s t : St} {r} (h : Runs (Load.clause c ps rs) s r t) (hs : LoadProof.Ok s)
    (hr : Reads n c.patterns) : Noted n t := by
  have h0 : Reads n ((guardFilterVariables c ps).patterns.filter (!·.isEmpty)) := by
    have h1 : Reads n (if c.patterns.isEmpty then [[]] else c.patterns) := by
      split
      · rename_i e; obtain ⟨g, hg, -⟩ := hr; rw [List.isEmpty_iff.1 e] at hg; cases hg
      · exact hr
    have h2 := move_reads (ps := ps) (split c.filter) (_, .bool true) h1
    obtain ⟨g, hg, ep, he, hn⟩ := h2
    have hne : g.isEmpty = false := by cases g with
      | nil => cases he
      | cons => rfl
    unfold guardFilterVariables
    dsimp only
    have h3 : ∀ L : List (List EF.GP), g ∈ L → g ∈ if L.all (·.isEmpty) then [] else L := fun L hg => by
      split
      · rename_i hall; have := List.all_eq_true.1 hall g hg; simp [hne] at this
      · exact hg
    exact ⟨g, List.mem_filter.2 ⟨h3 _ hg, by simp [hne]⟩, ep, he, hn⟩
  unfold Load.clause at h
  dsimp only at h
  split at h
  · exact (throw_not (runs_bind h).choose_spec.choose_spec.1).elim
  obtain ⟨_, t0, h1, h⟩ := runs_bind h
  obtain ⟨-, rfl⟩ := runs_pure h1
  split at h
  · exact (throw_not (runs_bind h).choose_spec.choose_spec.1).elim
  obtain ⟨_, t0', h1, h⟩ := runs_bind h
  obtain ⟨-, rfl⟩ := runs_pure h1
  obtain ⟨⟨gs, r1⟩, t1, h2, h3⟩ := runs_bind h
  obtain ⟨⟨f, r2⟩, t2, h4, h5⟩ := runs_bind h3
  obtain ⟨-, rfl⟩ := runs_pure h5
  exact (conjunctions_reads h2 hs h0).mono (conjunctions_step h2 hs).2.1 (filter_step h4) (k_filter cmps_true _ _ _ _ _ h4)

theorem rule_reads {rules : Array EF.RuleDef} {ex : Array (List Core.Clause)} {i : ℕ} {s t : St} {r} (h : Runs (Load.rule rules ex i) s r t)
    (hs : LoadProof.Ok s) {rd : EF.RuleDef} (hi : rules[i]? = some rd) (hr : Reads n rd.trigger.patterns) : Noted n t := by
  unfold Load.rule at h
  rw [hi] at h
  dsimp only at h
  obtain ⟨⟨trg, x⟩, t1, h1, h2⟩ := runs_bind h
  have hs1 := (LoadProof.clause_step h1 hs).2.1
  refine (clause_reads h1 hs hr).mono hs1 ?_ ?_
  · obtain ⟨⟨exc, exl⟩, t2, h3, h4⟩ := runs_bind h2
    obtain ⟨w, t3, h5, h6⟩ := runs_bind h4
    obtain ⟨ev, t4, h7, h8⟩ := runs_bind h6
    obtain ⟨_, t4', h7', h8'⟩ := runs_bind h8
    obtain ⟨-, rfl⟩ := ruleEventCheck_is h7'
    obtain ⟨cs, t5, h9, h10⟩ := runs_bind h8'
    obtain ⟨-, rfl⟩ := runs_pure h10
    exact (ruleExcuse_step h3).trans ((ruleWhen_step h5).trans ((number_step h7).trans (mapM_step (fun _ _ _ _ h => term_step h) h9)))
  · have h2' := k_ruleExcuse cmps_true
    have h3 : ∀ r e, K (fun _ _ => True) (ruleWhen r e) := by intro r e; unfold ruleWhen whenOf checkWhen; walk
    have h4 : ∀ n, K (fun _ _ => True) (ruleEventCheck n) := by intro n; unfold ruleEventCheck; walk
    refine (?_ : K (fun _ _ => True) _) _ _ _ h2
    walk
    all_goals first | exact h2' _ _ _ | exact h3 _ _ | exact h4 _ | exact k_term _

theorem ruleList_reads {rules : Array EF.RuleDef} {i : ℕ} {rd : EF.RuleDef} (hi : rules[i]? = some rd) (hr : Reads n rd.trigger.patterns) :
    ∀ {is : List ℕ} {ex : Array (List Core.Clause)} {out : Array Core.Rule} {s t : St} {r}, Runs (ruleList rules is ex out) s r t → LoadProof.Ok s →
      i ∈ is → Noted n t
  | [], _, _, _, _, _, _, _, h => nomatch h
  | j :: is, ex, out, s, t, r, h, hs, hm => by
    simp only [ruleList] at h
    obtain ⟨⟨rr, ex1⟩, t1, h1, h2⟩ := runs_bind h
    have hs1 := (rule_step h1 hs).2.1
    rcases List.mem_cons.1 hm with rfl | hm
    · exact (rule_reads h1 hs hi hr).mono hs1 (ruleList_step h2) (k_ruleList cmps_true _ _ _ _ _ _ _ h2)
    · exact ruleList_reads hi hr h2 hs1 hm

theorem sectionList_reads {rules : Array EF.RuleDef} {i : ℕ} {rd : EF.RuleDef} (hi : rules[i]? = some rd) (hr : Reads n rd.trigger.patterns) :
    ∀ {ss : List (Bool × List ℕ)} {ex : Array (List Core.Clause)} {out : Array Core.Section} {s t : St} {r},
      Runs (sectionList rules ss ex out) s r t → LoadProof.Ok s → i ∈ ss.flatMap (·.2) → Noted n t
  | [], _, _, _, _, _, _, _, h => by simp at h
  | (b, is) :: ss, ex, out, s, t, r, h, hs, hm => by
    simp only [sectionList] at h
    obtain ⟨⟨ex1, o⟩, t1, h1, h2⟩ := runs_bind h
    have hs1 := (ruleList_step h1 hs).2.1
    rcases List.mem_append.1 (List.flatMap_cons ▸ hm) with hm | hm
    · exact (ruleList_reads hi hr h1 hs hm).mono hs1 (sectionList_step h2) (k_sectionList cmps_true _ _ _ _ _ _ _ h2)
    · exact sectionList_reads hi hr h2 hs1 hm

/-- **A guard of a rule is noted as read.** -/
theorem load_reads {pg : EF.Program} {l : Core.Loaded} {sf : St} (hl : Load.load pg = .ok l) (hgo : (loadGo pg).run {} = .ok (l, sf))
    (hr : ∃ r ∈ pg.rules, Reads n r.trigger.patterns) : Noted n sf := by
  obtain ⟨rd, hrd, hr⟩ := hr
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hrd
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hin, -⟩ := load_full hl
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
  have hok := (((declare_step h5).trans ((declareBuiltins_step h7).trans ((declare_step h9).trans (items_step h11)))) (setOrders_ok h3 ok_init)).2.1
  exact sectionList_reads (rd := pg.rules[i]) (by rw [List.getElem?_toArray, List.getElem?_eq_getElem hi]) hr h13 hok (hin i hi)

/-- The flag of `_tp` says whether it is noted. -/
theorem tp_flag {pg : EF.Program} {l : Core.Loaded} {sf : St} (hgo : (loadGo pg).run {} = .ok (l, sf)) (h : Noted "_tp" sf) :
    l.builtins.2.2 = true := by
  have hR : Runs (loadGo pg) {} l sf := hgo
  unfold loadGo at hR
  obtain ⟨os, t1, h1, h2⟩ := runs_bind hR
  obtain ⟨_, t2, h3, h4⟩ := runs_bind h2
  obtain ⟨_, t3, h5, h6⟩ := runs_bind h4
  obtain ⟨_, t4, h7, h8⟩ := runs_bind h6
  obtain ⟨_, t5, h9, h10⟩ := runs_bind h8
  obtain ⟨acc, t6, h11, h12⟩ := runs_bind h10
  obtain ⟨⟨ex, secs⟩, t7, h13, h14⟩ := runs_bind h12
  obtain ⟨s, t8, h15, h16⟩ := runs_bind h14
  obtain ⟨rfl, rfl⟩ := runs_get h15
  obtain ⟨rfl, rfl⟩ := runs_pure h16
  obtain ⟨p, a, b⟩ := h
  dsimp only
  rw [a]
  exact List.contains_iff_mem.2 b

/-! ### The check -/

variable {sg : Efc.Sig} {t' : Enf.TNFormula} {py : Option String} {pg : EF.Program} {l : Core.Loaded}

/-- **Check 12.** -/
theorem tpOk_of (E : Events sg t') (hc : EF.compile sg py t' = .ok pg) (hl : Load.load pg = .ok l) {sf : St}
    (hgo : (loadGo pg).run {} = .ok (l, sf)) (hef : Arity.effectsOk sg l = true) :
    RunCheck.tpOk sf l t' = true := by
  obtain ⟨s0, sf', -, -, hok, hrels, -, -, -, -, -, -, -, -, -, hgo'⟩ := load_full hl
  rw [hgo] at hgo'; cases hgo'
  have hev : Arity.isEvent sg "_tp" = false := by
    cases h : Arity.isEvent sg "_tp" with
    | false => rfl
    | true => exact absurd (E.own _ h) (by decide)
  have hd : "_tp" ∉ pg.eventDecls.map (·.name) := fun hd => by
    obtain ⟨p, hp, -⟩ := declared_sig E hc hd (by decide)
    exact absurd (isEvent_iff.2 ⟨p, hp⟩) (by simp [hev])
  obtain ⟨k, hk, hrow⟩ := (event_rel hgo (n := "_tp")).2 (by simp) hd
  have hname : l.names[k]? = some "_tp" := by
    rw [(loadGo_out hgo).1, Array.getElem?_toList]; exact hok.numName _ _ hk
  have hrow' : l.rels[k]? = some (.rows 1 false) := by rw [hrels, Array.getElem?_toList]; exact hrow
  unfold RunCheck.tpOk RunCheck.tpFree
  rw [hk]
  simp only [hname, Bool.and_eq_true, beq_self_eq_true, and_true, Bool.or_eq_true, Bool.not_eq_true']
  refine ⟨⟨⟨?_, ?_⟩, by simp [Check.width, hrow']⟩, ?_⟩
  · refine List.all_eq_true.2 fun s hs => List.all_eq_true.2 fun r hr => ?_
    rw [bne_iff_ne]
    rintro rfl
    have := List.all_eq_true.1 hef r (List.mem_flatMap.2 ⟨s, hs, hr⟩)
    rw [hname] at this
    have h1 : ∀ ok, Arity.sigEvWith sg "_tp" ok = false := fun ok => by
      cases h : Arity.sigEvWith sg "_tp" ok with
      | false => rfl
      | true => obtain ⟨p, hp, -⟩ := sigEv_out h; exact absurd (isEvent_iff.2 ⟨p, hp⟩) (by simp [hev])
    simp only [h1] at this
    split at this
    · exact absurd this (by decide)
    · cases this
  · exact List.all_eq_true.2 fun d hd => bne_iff_ne.2 (defs_apart E hc hl hgo (.inr rfl) hk d hd)
  · cases hu : RunCheck.tpUsedB t' with
    | false => exact .inl rfl
    | true => exact .inr (tp_flag hgo (load_reads hl hgo (compile_reads hc E.tp hu)))

/-- **Check 12, for what `front` gives.** -/
theorem check12 {ps : Efc.Pol.PSig} {φ : MFOTL} {f : Formula} {f0 : TyFormula} {nf : Enf.NFormula} {fs : Bool} {t : Enf.TNFormula}
    {o : Fragment.Out} (h : Efc.Pol.front ps φ = .ok (sg, f)) (hf : verifiedFront fs sg f = .ok (f0, nf)) (ht : Result nf t)
    (hb : Fragment.build fs sg f0 py t = .ok o) : RunCheck.tpOk o.sf o.l o.tnf' = true :=
  have ⟨_, h2, h3, h4, h5⟩ := build_parts hb
  tpOk_of (events_of h hf ht hb) (compile_of h2 h3) h5 h4 (effectsOk_build hb)

#print axioms check12
end EnfflashVerified.Checks
