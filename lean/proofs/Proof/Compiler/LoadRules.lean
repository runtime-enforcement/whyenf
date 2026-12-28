/-
  The rules of the loaded program (`rules_out`): every rule of a section comes from a rule of
  the `.ef` program, with its trigger, event, arguments, time and excuse loaded between the
  state after the declarations and the final one, its excuse clauses in the final list of
  excuses.
-/
import Proof.Compiler.LoadProg
import Proof.Compiler.LoadWindow

namespace EnfflashVerified.LoadProof
open Efc Efc.Load

/-- The arguments `as` are the terms `es`, loaded between `s0` and `sf`. -/
def ArgsIn (s0 sf : St) (es : List EF.TE) (as : List Core.Term) : Prop :=
  ∃ s1 t1, Runs (es.mapM term) s1 as t1 ∧ Step s0 s1 ∧ Step t1 sf

/-- The excuse clauses `cs` of the validation filter `f`, loaded between `s0` and `sf`. -/
def ExcusesIn (s0 sf : St) (env used : List String) (f : EF.FE) (cs : List Core.Clause) : Prop :=
  ∃ s1 t1, Runs (excuses env used f) s1 cs t1 ∧ Step s0 s1 ∧ Step t1 sf

/-- The time of the rule `rd`, with the excuse number `e`. -/
def WhenIs (rd : EF.RuleDef) (e : Nat) : Core.When → Prop
  | .now => rd.delay = none ∧ rd.tpOffset = none
  | .delay n x => x = e ∧ ∃ d, rd.delay = some d ∧ rd.tpOffset = none ∧ n = d.toNat
  | .next n x => x = e ∧ rd.delay = none ∧ rd.tpOffset = some n

/-- The excuse number `e` of the rule `rd`: `0` without a validation filter, else the clauses
    that make it false. -/
def ExcuseIs (s0 sf : St) (exs : List (List Core.Clause)) (rd : EF.RuleDef) (trig : Core.Clause) (e : Nat) : Prop :=
  match rd.validate with
  | none => e = 0
  | some f => 0 < e ∧ ∃ cs, exs[e]? = some cs ∧ ExcusesIn s0 sf (rd.trigger.patterns.flatMap guardVars) (feVars rd.trigger.filter) f cs ∧
      (∀ x ∈ feVars f, x = "_held" ∨ x ∈ rd.trigger.patterns.flatMap guardVars) ∧
      (∀ x ∈ feVars f, ∃ k, sf.vars.find x = some k) ∧
      ∀ x ∈ feVars f, x = "_held" ∨ ∃ k, sf.vars.find x = some k ∧ k ∈ firstNums trig

/-- The rule `r` of the engine comes from the rule `rd` of the `.ef` program. -/
def RuleOf (s0 sf : St) (exs : List (List Core.Clause)) (rd : EF.RuleDef) (r : Core.Rule) : Prop :=
  LoadedIn s0 sf rd.trigger [] r.trigger ∧
    (sf.numbers.find rd.event = some r.event ∧ sf.orders.find rd.event = none) ∧
    r.cause = (rd.action == .cause) ∧ ArgsIn s0 sf rd.params r.args ∧
    ∃ e, WhenIs rd e r.when ∧ ExcuseIs s0 sf exs rd r.trigger e

theorem prefix_getElem? {α : Type} {l l' : List α} (h : l <+: l') {i : Nat} {a : α} (hi : l[i]? = some a) :
    l'[i]? = some a := by
  obtain ⟨t, rfl⟩ := h
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 hi).1]; exact hi

theorem ruleOf_mono {s0 s0' sf sf' : St} {exs exs' : List (List Core.Clause)} (h0 : Step s0' s0)
    (hf : Step sf sf') (hx : exs <+: exs') (hokf : Ok sf) {rd : EF.RuleDef} {r : Core.Rule}
    (h : RuleOf s0 sf exs rd r) : RuleOf s0' sf' exs' rd r := by
  obtain ⟨ht, hn, hc, ⟨s1, t1, ha, ha0, haf⟩, e, hw, hx'⟩ := h
  refine ⟨loadedIn_mono h0 hf ht, ⟨(hf hokf).1.numbers _ _ hn.1, by rw [(hf hokf).2.2]; exact hn.2⟩, hc, ⟨s1, t1, ha, h0.trans ha0, haf.trans hf⟩,
    e, hw, ?_⟩
  unfold ExcuseIs at hx' ⊢
  split at hx'
  · exact hx'
  · obtain ⟨hp, cs, hcs, ⟨s1, t1, hr, h1, h2⟩, hv, hk, hn⟩ := hx'
    exact ⟨hp, cs, prefix_getElem? hx hcs, ⟨s1, t1, hr, h0.trans h1, h2.trans hf⟩, hv,
      fun x hx => let ⟨k, h⟩ := hk x hx; ⟨k, (hf hokf).1.vars _ _ h⟩,
      fun x hx => (hn x hx).imp id fun ⟨k, h, hk⟩ => ⟨k, (hf hokf).1.vars _ _ h, hk⟩⟩

theorem whenOf_is {rd : EF.RuleDef} {e : Nat} {s t : St} {w : Core.When} (h : Runs (whenOf rd e) s w t) :
    WhenIs rd e w ∧ t = s := by
  unfold whenOf at h
  split at h
  · obtain ⟨rfl, rfl⟩ := runs_pure h; rename_i hd ho; exact ⟨⟨hd, ho⟩, rfl⟩
  · obtain ⟨rfl, rfl⟩ := runs_pure h; rename_i n hd ho; exact ⟨⟨rfl, n, hd, ho, rfl⟩, rfl⟩
  · obtain ⟨rfl, rfl⟩ := runs_pure h; rename_i n hd ho; exact ⟨⟨rfl, hd, ho⟩, rfl⟩
  · exact absurd h (by simp [Runs, throw, throwThe, MonadExceptOf.throw, StateT.run, StateT.lift,
      bind, StateT.bind, Except.bind])

theorem ruleWhen_is {rd : EF.RuleDef} {e : Nat} {s t : St} {w : Core.When} (h : Runs (ruleWhen rd e) s w t) :
    WhenIs rd e w ∧ (0 < e → w ≠ .now) ∧ t = s := by
  unfold ruleWhen at h
  obtain ⟨w', t1, h1, h2⟩ := runs_bind h
  obtain ⟨hw, rfl⟩ := whenOf_is h1
  obtain ⟨u, t2, h3, h4⟩ := runs_bind h2
  obtain ⟨rfl, rfl⟩ := runs_pure h4
  unfold checkWhen at h3
  cases w' with
  | now =>
    simp only [Bool.and_true] at h3
    split at h3
    · exact absurd h3 throw_not
    · rename_i hc
      obtain ⟨-, rfl⟩ := runs_pure h3
      exact ⟨hw, fun he _ => hc (by simpa using he), rfl⟩
  | delay n x =>
    simp only [Bool.and_false] at h3
    obtain ⟨-, rfl⟩ := runs_pure h3
    exact ⟨hw, fun _ h => (by cases h), rfl⟩
  | next n x =>
    simp only [Bool.and_false] at h3
    obtain ⟨-, rfl⟩ := runs_pure h3
    exact ⟨hw, fun _ h => (by cases h), rfl⟩

theorem zip_all_found {f : String → Option Nat} {P : String × Nat → Bool} :
    ∀ {xs : List String} {ks : List Nat}, List.Forall₂ (fun x k => f x = some k) xs ks →
      (xs.zip ks).all P = true → ∀ x ∈ xs, ∃ k, f x = some k ∧ P (x, k) = true
  | [], [], .nil, _, x, hx => by cases hx
  | x' :: xs, k' :: ks, .cons h1 h2, hall, x, hx => by
    simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at hall
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨k', h1, hall.1⟩
    · exact zip_all_found h2 hall.2 x hx

theorem ruleExcuse_is {rd : EF.RuleDef} {trig : Core.Clause} {ex : Array (List Core.Clause)} {s t : St}
    {e : Nat} {ex' : Array (List Core.Clause)} (hok : Ok s) (hsz : 1 ≤ ex.size)
    (h : Runs (ruleExcuse rd trig ex) s (e, ex') t) :
    ex.toList <+: ex'.toList ∧ 1 ≤ ex'.size ∧ Step s t ∧ ExcuseIs s t ex'.toList rd trig e := by
  unfold ruleExcuse at h
  unfold ExcuseIs
  split at h
  · rename_i f hf
    split at h
    · obtain ⟨_, _, h0, _⟩ := runs_bind h; exact (runs_throw h0).elim
    rename_i hv
    obtain ⟨_, t0, h0, h⟩ := runs_bind h
    obtain ⟨-, rfl⟩ := runs_pure h0
    obtain ⟨cs, t1, h1, h2⟩ := runs_bind h
    obtain ⟨ks, t2, h3, h4⟩ := runs_bind h2
    split at h4
    · obtain ⟨_, _, h0, _⟩ := runs_bind h4; exact (runs_throw h0).elim
    rename_i hz
    obtain ⟨_, t3, h5, h4⟩ := runs_bind h4
    obtain ⟨-, rfl⟩ := runs_pure h5
    obtain ⟨he, rfl⟩ := runs_pure h4
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    rw [hf]
    have s3 := mapM_step (fun _ _ _ _ h => var_step h) h3
    obtain ⟨-, hfound⟩ := mapM_var_found h3
    have hok1 : Ok t1 := ((excuses_step h1) hok).2.1
    have hcols := (vars_cols id (by simpa using h3) hok1).2
    simp only [List.map_id] at hcols
    have hz' : ((feVars f).zip ks).all (fun (x, k) => x == "_held" || (firstNums trig).contains k) = true := by
      simp only [Bool.not_eq_true', Bool.not_eq_false] at hz
      exact hz
    refine ⟨⟨[cs], by simp⟩, by simp, (excuses_step h1).trans s3, by simp; omega, cs, ?_,
      ⟨s, t1, h1, Step.refl _, s3⟩, fun x hx => ?_, hfound, fun x hx => ?_⟩
    · simp
    rotate_left
    · obtain ⟨k, hk, hp⟩ := zip_all_found hcols hz' x hx
      simp only [Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem] at hp
      exact hp.imp id fun h => ⟨k, hk, h⟩
    · have hv' : ∀ x ∈ feVars f, ¬x = "_held" → ∃ a, a ∈ rd.trigger.patterns ∧ x ∈ guardVars a := by
        simpa using hv
      by_cases hh : x = "_held"
      · exact .inl hh
      · exact .inr (List.mem_flatMap.2 (hv' x hx hh))
  · rename_i hf
    obtain ⟨he, rfl⟩ := runs_pure h
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    rw [hf]
    exact ⟨List.prefix_refl _, hsz, Step.refl _, rfl⟩

/-- **A rule of the engine comes from the rule it names.** -/
theorem rule_out {rules : Array EF.RuleDef} {ex ex' : Array (List Core.Clause)} {i : Nat}
    {s t : St} {r : Core.Rule} (hok : Ok s) (hsz : 1 ≤ ex.size) (h : Runs (rule rules ex i) s (r, ex') t) :
    ∃ rd, rules[i]? = some rd ∧ ex.toList <+: ex'.toList ∧ 1 ≤ ex'.size ∧ Step s t ∧
      RuleOf s t ex'.toList rd r ∧ (r.when = .now → rd.validate = none) := by
  unfold rule at h
  split at h
  swap
  · exact absurd h throw_not
  rename_i rd hrd
  obtain ⟨⟨trg, x⟩, t1, h1, h2⟩ := runs_bind h
  obtain ⟨⟨exc, exl⟩, t2, h3, h4⟩ := runs_bind h2
  obtain ⟨w, t3, h5, h6⟩ := runs_bind h4
  obtain ⟨ev, t4, h7, h8⟩ := runs_bind h6
  obtain ⟨_, t4', h7', h8'⟩ := runs_bind h8
  obtain ⟨hord, rfl⟩ := ruleEventCheck_is h7'
  obtain ⟨as, t5, h9, h10⟩ := runs_bind h8'
  obtain ⟨heq, rfl⟩ := runs_pure h10
  simp only [Prod.mk.injEq] at heq
  obtain ⟨rfl, rfl⟩ := heq
  have s1 := clause_step h1
  obtain ⟨hpre, hsz', s2, hexc⟩ := ruleExcuse_is ((s1 hok).2.1) hsz h3
  obtain ⟨hw, hnow, rfl⟩ := ruleWhen_is h5
  obtain ⟨rfl, hnum⟩ := number_le h7
  have s5 := mapM_step (fun _ _ _ _ h => term_step h) h9
  refine ⟨rd, hrd, hpre, hsz', s1.trans (s2.trans s5), ⟨⟨[], x, s, t1, h1, Step.refl _, s2.trans s5⟩, ?_, rfl,
    ⟨_, _, h9, s1.trans s2, Step.refl _⟩, exc, hw, ?_⟩, fun hn => ?_⟩
  · have ok2 := ((s1.trans s2) hok).2.1
    refine ⟨(s5 ok2).1.numbers _ _ hnum, ?_⟩
    rw [(s5 ok2).2.2]; exact hord
  · unfold ExcuseIs at hexc ⊢
    split at hexc
    · exact hexc
    · obtain ⟨hp, cs, hcs, ⟨u1, u2, hr, h1', h2'⟩, hv, hk, hn⟩ := hexc
      have ok2 := ((s1.trans s2) hok).2.1
      exact ⟨hp, cs, hcs, ⟨u1, u2, hr, s1.trans h1', h2'.trans s5⟩, hv,
        fun x hx => let ⟨k, h⟩ := hk x hx; ⟨k, (s5 ok2).1.vars _ _ h⟩,
        fun x hx => (hn x hx).imp id fun ⟨k, h, hk⟩ => ⟨k, (s5 ok2).1.vars _ _ h, hk⟩⟩
  · cases hv : rd.validate with
    | none => rfl
    | some f =>
      unfold ExcuseIs at hexc
      rw [hv] at hexc
      exact absurd hn (hnow hexc.1)

/-- The loaded rules `l` are the rules numbered `is` of the `.ef` program. -/
def RulesOf (s0 sf : St) (exs : List (List Core.Clause)) (rules : Array EF.RuleDef) (is : List Nat)
    (l : List Core.Rule) : Prop :=
  List.Forall₂ (fun i x => ∃ rd, rules[i]? = some rd ∧ RuleOf s0 sf exs rd x ∧
    (x.when = .now → rd.validate = none)) is l

theorem rulesOf_mono {s0 s0' sf sf' : St} {exs exs' : List (List Core.Clause)} (h0 : Step s0' s0)
    (hf : Step sf sf') (hx : exs <+: exs') (hokf : Ok sf) {rules : Array EF.RuleDef} {is : List Nat}
    {l : List Core.Rule} (h : RulesOf s0 sf exs rules is l) : RulesOf s0' sf' exs' rules is l :=
  h.imp fun {_ _} ⟨rd, hrd, hr, hn⟩ => ⟨rd, hrd, ruleOf_mono h0 hf hx hokf hr, hn⟩

theorem ruleList_out {rules : Array EF.RuleDef} : ∀ {is : List Nat} {ex : Array (List Core.Clause)}
    {out : Array Core.Rule} {s t : St} {r : Array (List Core.Clause) × Array Core.Rule},
    Ok s → 1 ≤ ex.size → Runs (ruleList rules is ex out) s r t →
      ex.toList <+: r.1.toList ∧ 1 ≤ r.1.size ∧ Step s t ∧
        ∃ l, r.2.toList = out.toList ++ l ∧ RulesOf s t r.1.toList rules is l
  | [], ex, out, s, t, r, hok, hsz, h => by
    simp only [ruleList] at h
    obtain ⟨rfl, rfl⟩ := runs_pure h
    exact ⟨List.prefix_refl _, hsz, Step.refl _, [], by simp, .nil⟩
  | i :: is, ex, out, s, t, r, hok, hsz, h => by
    simp only [ruleList] at h
    obtain ⟨⟨rr, ex1⟩, t1, h1, h2⟩ := runs_bind h
    obtain ⟨rd, hrd, hp1, hsz1, st1, hof, hn⟩ := rule_out hok hsz h1
    have hok1 := (st1 hok).2.1
    obtain ⟨hp2, hsz2, st2, l, hl, hfrom⟩ := ruleList_out hok1 hsz1 h2
    refine ⟨hp1.trans hp2, hsz2, st1.trans st2, rr :: l, by rw [hl]; simp, ?_⟩
    exact .cons ⟨rd, hrd, ruleOf_mono (Step.refl _) st2 hp2 hok1 hof, hn⟩
      (rulesOf_mono st1 (Step.refl _) (List.prefix_refl _) ((st2 hok1).2.1) hfrom)

/-- The loaded sections are those of the `.ef` program, with their rules. -/
def SecsOf (s0 sf : St) (exs : List (List Core.Clause)) (rules : Array EF.RuleDef)
    (secs : List (Bool × List Nat)) (l : List Core.Section) : Prop :=
  List.Forall₂ (fun (sd : Bool × List Nat) (sec : Core.Section) => sec.fixpoint = sd.1 ∧
    RulesOf s0 sf exs rules sd.2 sec.rules) secs l

theorem secsOf_mono {s0 s0' sf sf' : St} {exs exs' : List (List Core.Clause)} (h0 : Step s0' s0)
    (hf : Step sf sf') (hx : exs <+: exs') (hokf : Ok sf) {rules : Array EF.RuleDef}
    {secs : List (Bool × List Nat)} {l : List Core.Section} (h : SecsOf s0 sf exs rules secs l) :
    SecsOf s0' sf' exs' rules secs l :=
  h.imp fun {_ _} ⟨h1, h2⟩ => ⟨h1, rulesOf_mono h0 hf hx hokf h2⟩

theorem sectionList_out {rules : Array EF.RuleDef} : ∀ {secs : List (Bool × List Nat)}
    {ex : Array (List Core.Clause)} {acc : Array Core.Section} {s t : St}
    {r : Array (List Core.Clause) × Array Core.Section},
    Ok s → 1 ≤ ex.size → Runs (sectionList rules secs ex acc) s r t →
      ex.toList <+: r.1.toList ∧ Step s t ∧
        ∃ l, r.2.toList = acc.toList ++ l ∧ SecsOf s t r.1.toList rules secs l
  | [], ex, acc, s, t, r, hok, hsz, h => by
    simp only [sectionList] at h
    obtain ⟨rfl, rfl⟩ := runs_pure h
    exact ⟨List.prefix_refl _, Step.refl _, [], by simp, .nil⟩
  | (fp, is) :: rest, ex, acc, s, t, r, hok, hsz, h => by
    simp only [sectionList] at h
    obtain ⟨⟨ex1, out⟩, t1, h1, h2⟩ := runs_bind h
    obtain ⟨hp1, hsz1, st1, l1, hl1, hf1⟩ := ruleList_out hok hsz h1
    have hok1 := (st1 hok).2.1
    obtain ⟨hp2, st2, l, hl, hfrom⟩ := sectionList_out hok1 hsz1 h2
    refine ⟨hp1.trans hp2, st1.trans st2, { fixpoint := fp, rules := out.toList } :: l, by rw [hl]; simp, ?_⟩
    simp only [Array.toList_empty, List.nil_append] at hl1
    refine .cons ⟨rfl, ?_⟩ (secsOf_mono st1 (Step.refl _) (List.prefix_refl _) ((st2 hok1).2.1) hfrom)
    rw [hl1]
    exact rulesOf_mono (Step.refl _) st2 hp2 hok1 hf1

/-- **The loaded program**: `load_out`, and its sections are those of the `.ef` program, each
    rule loaded from the rule it numbers between the same states, with its excuses in the
    program's list. -/
theorem load_full {pg : EF.Program} {l : Core.Loaded} (h : Load.load pg = .ok l) :
    ∃ s0 sf : St, Ok s0 ∧ Step s0 sf ∧ Ok sf ∧ l.rels = sf.rels.toList ∧
      (∀ d ∈ l.prog.defs, ∃ it ∈ pg.items, DefOf s0 sf it d) ∧
      (∀ it ∈ pg.items, (∃ d ∈ l.prog.defs, DefOf s0 sf it d) ∨ FilterOf s0 sf it) ∧
      (∀ n o, sf.orders.find n = some o → ∃ it ∈ pg.items, aggName it = some n) ∧
      (∀ d, EF.Item.agg d ∈ pg.items → ∃ df ∈ l.prog.defs, AggOf s0 sf l.operators d df) ∧
      (∀ d, EF.Item.top d ∈ pg.items → ∃ df ∈ l.prog.defs, TopOf s0 sf l.operators d df) ∧
      SecsOf s0 sf l.prog.excuses pg.rules.toArray pg.sections.flatten l.prog.sections ∧
      l.prog.excuses[0]? = some [] ∧
      (∀ i < pg.rules.length, i ∈ pg.sections.flatten.flatMap (·.2)) ∧
      l.windows = pg.items.flatMap (winEntries sf) ∧ (loadGo pg).run {} = .ok (l, sf) := by
  unfold load at h
  split at h
  · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
  rename_i hin
  have hin' : ∀ i < pg.rules.length, i ∈ pg.sections.flatten.flatMap (·.2) := by
    intro i hi
    simp only [Bool.not_eq_true, Bool.not_eq_false', List.all_eq_true, List.mem_range,
      List.contains_iff_mem] at hin
    exact hin i hi
  simp only [bind, Except.bind, pure, Except.pure] at h
  simp only [Except.map] at h
  split at h
  · cases h
  rename_i r hr
  simp only [Except.ok.injEq] at h
  subst h
  have hR : Runs (loadGo pg) {} r.1 r.2 := hr
  unfold loadGo at hR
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
  obtain ⟨hl, hsf⟩ := runs_pure h15
  have hok6 := (s6 hok5).2.1
  obtain ⟨o1, o2, -⟩ := items_out h11 hok5 s7
  have hord : t7.orders = t2.orders := by
    rw [((s6.trans s7) hok5).2.2, (s5 hok2).2.2]
  obtain ⟨hpre, -, l, hsecs, hfrom⟩ := sectionList_out hok6 (by simp) h13
  have hwin := items_windows h11 hok5 s7
  refine ⟨t5, t7, hok5, s6.trans s7, (s7 hok6).2.1, by rw [← hl], fun d hd => ?_, fun it hit => ?_,
    fun n o hn => ?_, fun d hd => ?_, fun d hd => ?_, ?_, ?_, hin', by rw [← hl]; simpa using hwin, by rw [hsf]; exact hr⟩
  · rw [← hl] at hd
    rcases o1 d hd with hd' | r'
    · simp at hd'
    · exact r'
  · rw [← hl]; exact o2 it hit
  · rw [hord] at hn
    rcases setOrders_find h3 n o hn with h | h
    · simp [AMap.find] at h
    · exact aggOrders_mem hos n o h
  · rw [← hl]
    exact items_agg_out h11 hok5 s7 d hd
  · rw [← hl]
    exact items_top_out h11 hok5 s7 d hd
  · rw [← hl]
    simp only [Array.toList_empty, List.nil_append] at hsecs
    simp only
    rw [hsecs]
    exact secsOf_mono s6 (Step.refl _) (List.prefix_refl _) ((s7 hok6).2.1) hfrom
  · rw [← hl]
    obtain ⟨k, hk⟩ := hpre
    simp only
    rw [← hk]
    rfl

theorem forall₂_mem_left' {α β : Type} {R : α → β → Prop} :
    ∀ {l : List α} {l' : List β}, List.Forall₂ R l l' → ∀ a ∈ l, ∃ b ∈ l', R a b
  | _, _, .nil, _, h => by cases h
  | _, _, .cons hab hs, a, h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact ⟨_, List.mem_cons_self, hab⟩
    · obtain ⟨b, hb, h⟩ := forall₂_mem_left' hs a h
      exact ⟨b, List.mem_cons_of_mem _ hb, h⟩

/-- **Each rule of the `.ef` program whose number is in the sections is loaded**, into a
    section of the loaded program. -/
theorem secsOf_rule {s0 sf : St} {exs : List (List Core.Clause)} {rules : Array EF.RuleDef} :
    ∀ {secs : List (Bool × List Nat)} {l : List Core.Section}, SecsOf s0 sf exs rules secs l →
      ∀ i ∈ secs.flatMap (·.2), ∀ rd, rules[i]? = some rd →
        ∃ sec ∈ l, ∃ cr ∈ sec.rules, RuleOf s0 sf exs rd cr ∧ (cr.when = .now → rd.validate = none)
  | [], [], .nil, i, hi, _, _ => by simp at hi
  | sd :: secs, sec :: l, .cons ⟨_, hr⟩ hs, i, hi, rd, hrd => by
    rw [List.flatMap_cons, List.mem_append] at hi
    rcases hi with hi | hi
    · obtain ⟨cr, hcr, rd', hrd', hof, hn⟩ := forall₂_mem_left' hr i hi
      rw [hrd] at hrd'; cases hrd'
      exact ⟨sec, List.mem_cons_self, cr, hcr, hof, hn⟩
    · obtain ⟨sec', hs', cr, hcr, hof⟩ := secsOf_rule hs i hi rd hrd
      exact ⟨sec', List.mem_cons_of_mem _ hs', cr, hcr, hof⟩
