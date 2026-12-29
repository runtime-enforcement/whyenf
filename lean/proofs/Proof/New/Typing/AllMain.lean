/-
  **`Enf.aux` and `replay` agree** (`exact`), the theorem; what it says is in AllExact.lean.
-/
import Proof.New.Typing.AllExact
import Proof.New.Typing.RuleExact
open Efc Efc.Enf

namespace AuxAll
open AuxRules (CC GoodC evC Good Pol Pol.neg Pol.cau Pol.sup In fixC sbind in_fix in_wrap in_filter in_label in_disj in_possible in_single in_leaf in_tensor of_tensor InT in_tensor' not_in_imp replay_all)
variable {cc : CC}
variable {ctx : Ctx} {m : LetMap} {Inv : St → Prop} {Q : Interval → TF → Prop}

local macro "stepC" ht:term : tactic => `(tactic| (unfold aux; simp only [($ht).cau.1, ($ht).cau.2, F.form]))
local macro "stepS" ht:term : tactic => `(tactic| (unfold aux; simp only [($ht).sup.1, ($ht).sup.2, F.form]))
local macro "backC" ht:term : tactic => `(tactic| (unfold replay; simp only [($ht).cau.1, ($ht).cau.2, F.form]))
local macro "backS" ht:term : tactic => `(tactic| (unfold replay; simp only [($ht).sup.1, ($ht).sup.2, F.form]))
local macro "peel" h:ident l:term : tactic => `(tactic| (replace $h := ($l).1 $h; obtain ⟨_, $h, e⟩ := $h; subst e))

/-- The solutions that a list function leaves, or an error if there are none. -/
def orErr (e : Err) : List Sol → Sols
  | [] => .impossible e
  | l => .possible l

theorem in_orErr {e l cs d} : In (orErr e l) cs d ↔ In (.possible l) cs d := by
  cases l with
  | nil => exact ⟨fun h => (not_in_imp h).elim, fun h => by obtain ⟨_, h, _⟩ := in_possible.1 h; cases h⟩
  | cons => rfl

/-- What EVENTUALLY and ALWAYS leave of the solutions. -/
def evList (i j : Interval) (held : Option Held) (c : Bool) (sols : List Sol) : List Sol :=
  (sols.map fun (cs, c, d) => (cs, c, Deriv.ev held d)).filterMap fun s => (evPart i j held c s.1).map (·, s.2)

theorem in_evList {i j held c sols cs d} : In (.possible (evList i j held c sols)) cs d ↔
    ∃ cs' d', In (.possible sols) cs' d' ∧ d = .ev held d' ∧ evPart i j held c cs' = some cs := by
  unfold evList
  rw [in_filterMap]
  have : ∀ cs', In (.possible (sols.map fun (cs, c, d) => (cs, c, Deriv.ev held d))) cs' d ↔ ∃ d', In (.possible sols) cs' d' ∧ d = .ev held d' :=
    fun cs' => in_wrap (v := .possible sols) (f := .ev held)
  simp only [this]
  exact ⟨fun ⟨a, ⟨b, h, h'⟩, h2⟩ => ⟨a, b, h, h', h2⟩, fun ⟨a, b, h, h', h2⟩ => ⟨a, ⟨b, h, h'⟩, h2⟩⟩

theorem imp_none {b t f H e} (h : ∀ d, ¬ By ctx m b f d) : Res ctx m b t f H (.impossible e) :=
  ⟨fun _ _ hi => (not_in_imp hi).elim, fun d hb => (h d hb).elim⟩

theorem exact_ev {g i inf} (hF : HeldFine ctx m Inv Q) (ih : Exact ctx m Inv g) (hQ : Q (setB ctx.b i) g)
    (hq : ∀ t, Pol true t → ∀ hl cs d, replay (At ctx hl) m t g d = some cs → ∀ held cls, evPart i (setB ctx.b i) held false cs = some cls → Quiet cls) :
    Exact ctx m Inv (.mk (.eventually i g) inf) := by
  intro b t ht st hI
  cases b
  · exact ⟨_, st, by stepS ht; rfl, hI, .refl _, imp_none fun d h => by cases h⟩
  obtain ⟨v, s1, h1, i1, e1, r1, r1'⟩ := ih true t ht st hI
  cases v with
  | impossible e =>
    refine ⟨_, s1, by stepC ht; rw [sbind h1]; rfl, i1, e1, imp_none fun d h => ?_⟩
    cases h with
    | evC h _ => obtain ⟨_, _, h, _⟩ := r1' _ h; exact not_in_imp h
  | possible sols =>
    obtain ⟨held, s2, h2, i2, e2, ok⟩ := hF.made hQ i1
    refine ⟨(orErr (.formula (some "eventually") g t) (evList i (setB ctx.b i) held false sols)).map (fixSols m), s2, ?_, i2, e1.trans e2, fun cs d h => ?_, fun d h => ?_⟩
    · stepC ht
      refine (sbind h1).trans ?_
      refine (sbind h2).trans ?_
      refine (sbind (liftE_ok (evSols_eq (i := i) (j := setB ctx.b i) (held := held) (c := false)
        (sols := sols.map fun (cs, c, d) => (cs, c, Deriv.ev held d))) s2)).trans ?_
      change (match evList i (setB ctx.b i) held false sols with | [] => _ | sols => _ : EM Sols) s2 = _
      cases evList i (setB ctx.b i) held false sols <;> rfl
    · peel h in_fix
      obtain ⟨cs', d', k, rfl, hp⟩ := in_evList.1 (in_orErr.1 h)
      refine ⟨fun hl hh => ?_, (hq t ht _ _ _ ((r1 _ _ k).1 _ (List.Subset.refl _)) _ _ hp).fix⟩
      backC ht
      rw [if_neg (by simp [show heldOk (At ctx hl) m hl (setB ctx.b i) g held = true from ok hl hh]), (r1 _ _ k).1 hl (e2.sub.trans hh)]
      change (evPart i (setB ctx.b i) held false cs').map _ = _
      rw [hp]; rfl
    · cases h with
      | evC h hc =>
        obtain ⟨cs, d', hi, he⟩ := r1' _ h
        obtain ⟨cls, hp⟩ := hc t ht _ _ _ he ((r1 _ _ hi.triv).1 _ (List.Subset.refl _)) held
        exact ⟨_, _, in_fix.2 ⟨_, in_orErr.2 (in_evList.2 ⟨_, _, hi, rfl, hp⟩), rfl⟩, by rw [er, he]⟩

theorem exact_alw {g i inf} (hF : HeldFine ctx m Inv Q) (ih : Exact ctx m Inv g) (hQ : Q (setB ctx.b i) (acSimplify (negF g))) :
    Exact ctx m Inv (.mk (.always i g) inf) := by
  intro b t ht st hI
  cases b
  swap
  · exact ⟨_, st, by stepC ht; rfl, hI, .refl _, imp_none fun d h => by cases h⟩
  obtain ⟨v, s1, h1, i1, e1, r1, r1'⟩ := ih false t ht st hI
  cases v with
  | impossible e =>
    refine ⟨_, s1, by stepS ht; rw [sbind h1]; rfl, i1, e1, imp_none fun d h => ?_⟩
    cases h with
    | alwS h _ => obtain ⟨_, _, h, _⟩ := r1' _ h; exact not_in_imp h
  | possible sols =>
    obtain ⟨held, s2, h2, i2, e2, ok⟩ := hF.made hQ i1
    refine ⟨(Verdict.possible (evList i (setB ctx.b i) held true sols)).map (fixSols m), s2, ?_, i2, e1.trans e2, fun cs d h => ?_, fun d h => ?_⟩
    · stepS ht
      refine (sbind h1).trans ?_
      refine (sbind h2).trans ?_
      refine (sbind (liftE_ok (evSols_eq (i := i) (j := setB ctx.b i) (held := held) (c := true)
        (sols := sols.map fun (cs, c, d) => (cs, c, Deriv.ev held d))) s2)).trans ?_
      rfl
    · peel h in_fix
      obtain ⟨cs', d', k, rfl, hp⟩ := in_evList.1 h
      refine ⟨fun hl hh => ?_, (quiet_evS hp).fix⟩
      backS ht
      rw [if_neg (by simp [show heldOk (At ctx hl) m hl (setB ctx.b i) (acSimplify (negF g)) held = true from ok hl hh]), (r1 _ _ k).1 hl (e2.sub.trans hh)]
      change (evPart i (setB ctx.b i) held true cs').map _ = _
      rw [hp]; rfl
    · cases h with
      | alwS h hc =>
        obtain ⟨cs, d', hi, he⟩ := r1' _ h
        obtain ⟨cls, hp⟩ := hc t ht _ _ _ he ((r1 _ _ hi.triv).1 _ (List.Subset.refl _)) held
        exact ⟨_, _, in_fix.2 ⟨_, in_evList.2 ⟨_, _, hi, rfl, hp⟩, rfl⟩, by rw [er, he]⟩

/-- What a NEXT leaves of the solutions. -/
def nextList (is : List Interval) (ok : Bool) (sols : List Sol) : List Sol :=
  (if !ok then [] else sols.map fun (cs, c, d) => (cs, c, Deriv.one d)).filterMap fun s => (nextCls is s.1).map (·, s.2)

theorem in_nextList {is ok sols cs d} : In (.possible (nextList is ok sols)) cs d ↔
    ok = true ∧ ∃ cs' d', In (.possible sols) cs' d' ∧ d = .one d' ∧ nextCls is cs' = some cs := by
  unfold nextList
  cases ok
  · simp [in_possible]
  rw [in_filterMap]
  have : ∀ cs', In (.possible (sols.map fun (cs, c, d) => (cs, c, Deriv.one d))) cs' d ↔ ∃ d', In (.possible sols) cs' d' ∧ d = .one d' :=
    fun cs' => in_wrap (v := .possible sols) (f := .one)
  simp only [Bool.not_true, Bool.false_eq_true, if_false, this, true_and]
  exact ⟨fun ⟨a, ⟨b, h, h'⟩, h2⟩ => ⟨a, b, h, h', h2⟩, fun ⟨a, b, h, h', h2⟩ => ⟨a, ⟨b, h, h'⟩, h2⟩⟩

theorem in_keep {l : List Sol} {cs d} : In (.possible (l.filter (!·.1.isEmpty))) cs d ↔ In (.possible l) cs d ∧ cs.isEmpty = false := by
  simp only [in_possible, List.mem_filter, Bool.not_eq_true']
  exact ⟨fun ⟨c, ⟨h, h'⟩, hC⟩ => ⟨⟨c, h, hC⟩, h'⟩, fun ⟨⟨c, h, hC⟩, h'⟩ => ⟨c, ⟨h, h'⟩, hC⟩⟩

theorem exact_next {g i inf} (ih : Exact ctx m Inv (lastNext g)) : Exact ctx m Inv (.mk (.next i g) inf) := by
  intro b t ht st hI
  by_cases hz : (!Interval.isZero i && i.hasZero) = true
  swap
  · cases b
    · exact ⟨_, st, by stepS ht; rw [if_neg hz]; rfl, hI, .refl _, imp_none fun d h => by cases h; contradiction⟩
    · exact ⟨_, st, by stepC ht; rw [if_neg hz]; rfl, hI, .refl _, imp_none fun d h => by cases h; contradiction⟩
  obtain ⟨v, s1, h1, i1, e1, r1, r1'⟩ := ih b t ht st hI
  cases v with
  | impossible e =>
    cases b
    · refine ⟨_, s1, by stepS ht; rw [if_pos hz]; refine (sbind h1).trans ?_; rfl, i1, e1, imp_none fun d h => ?_⟩
      cases h with
      | nextS _ _ h _ => obtain ⟨_, _, h, _⟩ := r1' _ h; exact not_in_imp h
    · refine ⟨_, s1, by stepC ht; rw [if_pos hz]; refine (sbind h1).trans ?_; rfl, i1, e1, imp_none fun d h => ?_⟩
      cases h with
      | nextC _ _ h _ => obtain ⟨_, _, h, _⟩ := r1' _ h; exact not_in_imp h
  | possible sols =>
    cases b
    · refine ⟨(orErr (.formula (some "next") (lastNext g) t) (nextList (nextIs ctx i g) (chainS i g) sols)).map (fixSols m), s1, ?_, i1, e1, fun cs d h => ?_, fun d h => ?_⟩
      · stepS ht
        rw [if_pos hz]
        refine (sbind h1).trans ?_
        refine (sbind (liftE_ok (nextSols_eq (is := nextIs ctx i g)
          (sols := if !chainS i g then [] else sols.map fun (cs, c, d) => (cs, c, Deriv.one d))) s1)).trans ?_
        change (match nextList (nextIs ctx i g) (chainS i g) sols with | [] => _ | sols => _ : EM Sols) s1 = _
        cases nextList (nextIs ctx i g) (chainS i g) sols <;> rfl
      · peel h in_fix
        obtain ⟨hc, cs', d', k, rfl, hp⟩ := in_nextList.1 (in_orErr.1 h)
        refine ⟨fun hl hh => ?_, (quiet_next hp).fix⟩
        backS ht
        rw [if_pos hz]
        change Option.map _ (if (!chainS i g) = true then none else (replay (At ctx hl) m t (lastNext g) d').bind (nextCls (nextIs ctx i g))) = _
        rw [hc, if_neg (by decide), (r1 _ _ k).1 hl hh, Option.bind_some, hp]; rfl
      · cases h with
        | nextS _ hc h hp =>
          obtain ⟨cs, d', hi, he⟩ := r1' _ h
          obtain ⟨cls, hp⟩ := hp t ht _ _ _ he ((r1 _ _ hi.triv).1 _ (List.Subset.refl _))
          exact ⟨_, _, in_fix.2 ⟨_, in_orErr.2 (in_nextList.2 ⟨hc, _, _, hi, rfl, hp⟩), rfl⟩, by rw [er, he]⟩
    · refine ⟨(orErr (.formula (some "next") (lastNext g) t) ((nextList (nextIs ctx i g) (chainC i g) sols).filter (!·.1.isEmpty))).map (fixSols m), s1, ?_, i1, e1, fun cs d h => ?_, fun d h => ?_⟩
      · stepC ht
        rw [if_pos hz]
        refine (sbind h1).trans ?_
        refine (sbind (liftE_ok (nextSols_eq (is := nextIs ctx i g)
          (sols := if !chainC i g then [] else sols.map fun (cs, c, d) => (cs, c, Deriv.one d))) s1)).trans ?_
        change (match (nextList (nextIs ctx i g) (chainC i g) sols).filter (!·.1.isEmpty) with | [] => _ | sols => _ : EM Sols) s1 = _
        cases (nextList (nextIs ctx i g) (chainC i g) sols).filter (!·.1.isEmpty) <;> rfl
      · peel h in_fix
        obtain ⟨h, hne⟩ := in_keep.1 (in_orErr.1 h)
        obtain ⟨hc, cs', d', k, rfl, hp⟩ := in_nextList.1 h
        refine ⟨fun hl hh => ?_, (quiet_next hp).fix⟩
        backC ht
        rw [if_pos hz]
        change Option.map _ (if (!chainC i g) = true then none else ((replay (At ctx hl) m t (lastNext g) d').bind (nextCls (nextIs ctx i g))).bind
          fun cls => if cls.isEmpty then none else some cls) = _
        rw [hc, if_neg (by decide), (r1 _ _ k).1 hl hh, Option.bind_some, hp, Option.bind_some, hne]; rfl
      · cases h with
        | nextC _ hc h hp =>
          obtain ⟨cs, d', hi, he⟩ := r1' _ h
          obtain ⟨cls, hp, hne⟩ := hp t ht _ _ _ he ((r1 _ _ hi.triv).1 _ (List.Subset.refl _))
          exact ⟨_, _, in_fix.2 ⟨_, in_orErr.2 (in_keep.2 ⟨in_nextList.2 ⟨hc, _, _, hi, rfl, hp⟩, hne⟩), rfl⟩, by rw [er, he]⟩

/-- A formula that is enforced by enforcing one other. -/
theorem res_one {b t f g H v} (h : Res ctx m b t g H v)
    (hr : ∀ hl d, replay (At ctx hl) m t f (.one d) = (replay (At ctx hl) m t g d).map (fixC m))
    (hb : ∀ d, By ctx m b f d → ∃ d', d = .one d' ∧ By ctx m b g d') : Res ctx m b t f H ((wrapS .one v).map (fixSols m)) := by
  refine ⟨fun cs d hi => ?_, fun d hd => ?_⟩
  · peel hi in_fix; peel hi in_wrap
    exact ⟨fun hl hh => by rw [hr, (h.1 _ _ hi).1 hl hh]; rfl, (h.1 _ _ hi).2.fix⟩
  · obtain ⟨d0, rfl, hd'⟩ := hb d hd
    obtain ⟨cs, d', hi, he⟩ := h.2 d0 hd'
    exact ⟨_, _, in_fix.2 ⟨_, in_wrap.2 ⟨_, hi, rfl⟩, rfl⟩, by rw [er, he]⟩

theorem exact_ex {x : TVar} {g g' i} (hs : subst [(x, dummyForVar x)] g = .ok g') (ih : Exact ctx m Inv g) (ih' : Exact ctx m Inv g') :
    Exact ctx m Inv (.mk (.exists x g) i) := by
  intro b t ht st hI
  cases b
  · obtain ⟨v, s1, h1, i1, e1, r1, r1'⟩ := ih false t ht st hI
    cases v with
    | impossible e =>
      refine ⟨_, s1, by stepS ht; refine (sbind h1).trans ?_; rfl, i1, e1, imp_none fun d h => ?_⟩
      cases h with
      | exS h _ => obtain ⟨_, _, h, _⟩ := r1' _ h; exact not_in_imp h
    | possible sols =>
      have hw : ∀ (cc : CC) cs d, In (.possible (sols.map fun (cs, c, d) => (cs, c, Deriv.one d))) cs d ↔ ∃ d', In (.possible sols) cs d' ∧ d = .one d' :=
        fun cc cs d => in_wrap (v := .possible sols) (f := .one)
      obtain ⟨w, h2, h3⟩ := quant_in (ctx := ctx) (m := m) (p := true) (x := x) (sols := sols.map fun (cs, c, d) => (cs, c, Deriv.one d)) fun s hs => by
        obtain ⟨⟨a, b, c⟩, hs', rfl⟩ := List.mem_map.1 hs
        exact (r1 a c (in_possible.2 ⟨b, hs', True.intro⟩)).2
      refine ⟨w.map (fixSols m), s1, ?_, i1, e1, fun cs d h => ?_, fun d h => ?_⟩
      · stepS ht
        refine (sbind h1).trans ?_
        refine (sbind (liftE_ok h2 s1)).trans ?_; rfl
      · peel h in_fix
        obtain ⟨cs', k', hq⟩ := (h3 _ _ _).1 h
        obtain ⟨d', k, rfl⟩ := (hw _ _ _).1 k'
        refine ⟨fun hl hh => ?_, ((r1 _ _ k).2.quant hq).fix⟩
        backS ht
        rw [(r1 _ _ k).1 hl hh]
        change (quantCls ctx m true x cs').map _ = _
        rw [hq]; rfl
      · cases h with
        | exS h hq =>
          obtain ⟨cs, d', hi, he⟩ := r1' _ h
          obtain ⟨cls, hq⟩ := hq t ht _ _ _ he ((r1 _ _ hi.triv).1 _ (List.Subset.refl _))
          exact ⟨_, _, in_fix.2 ⟨_, (h3 _ _ _).2 ⟨_, (hw _ _ _).2 ⟨_, hi, rfl⟩, hq⟩, rfl⟩, by rw [er, he]⟩
  · obtain ⟨v, s1, h1, i1, e1, r1⟩ := ih' true t ht st hI
    refine ⟨_, s1, ?_, i1, e1, res_one r1 (fun hl d => ?_) fun d h => ?_⟩
    · stepC ht
      revert hs
      generalize subst [(x, dummyForVar x)] g = q
      intro hs; subst hs
      · refine (sbind h1).trans ?_; rfl
    · generalize hR : replay _ m t g' d = R
      backC ht; rw [hs]; simp only [hR]; rfl
    · cases h with
      | exC h h' => rw [hs] at h; cases h; exact ⟨_, rfl, h'⟩

theorem exact_until {i g h inf} (ih1 : Exact ctx m Inv g) (ih2 : Exact ctx m Inv h)
    (ih3 : g.form = .TT → Exact ctx m Inv (.mk (.eventually i h) inf)) (ih4 : Exact ctx m Inv (.mk (.or .N [g, h]) inf)) :
    Exact ctx m Inv (.mk (.until .N i g h) inf) := by
  intro b t ht st hI
  cases b
  · by_cases hz : i.hasZero = true
    · obtain ⟨v, s1, h1, i1, e1, r1⟩ := ih4 false t ht st hI
      refine ⟨_, s1, ?_, i1, e1, res_one r1 (fun hl d => ?_) fun d h => ?_⟩
      · stepS ht
        rw [if_pos hz]
        refine (sbind h1).trans ?_; rfl
      · generalize hR : replay _ m t (.mk (.or .N [g, h]) inf) d = R
        backS ht; rw [if_pos hz]
        change Option.map _ (replay (At ctx hl) m t (.mk (.or .N [g, h]) inf) d) = _
        rw [hR]; rfl
      · cases h with
        | untilBoth _ h => exact ⟨_, rfl, h⟩
        | untilLeft h => rw [hz] at h; cases h
    · obtain ⟨v, s1, h1, i1, e1, r1⟩ := ih1 false t ht st hI
      refine ⟨_, s1, ?_, i1, e1, res_one r1 (fun hl d => ?_) fun d h => ?_⟩
      · stepS ht
        rw [if_neg hz]
        refine (sbind h1).trans ?_; rfl
      · generalize hR : replay _ m t g d = R
        backS ht; rw [if_neg hz, hR]; rfl
      · cases h with
        | untilBoth h => exact (hz h).elim
        | untilLeft _ h => exact ⟨_, rfl, h⟩
  · by_cases hg : g.form = .TT
    · obtain ⟨gf, gi⟩ := g
      change gf = .TT at hg
      subst hg
      obtain ⟨v, s1, h1, i1, e1, r1⟩ := ih3 rfl true t ht st hI
      refine ⟨_, s1, ?_, i1, e1, res_one r1 (fun hl d => ?_) fun d h => ?_⟩
      · stepC ht
        refine (sbind h1).trans ?_; rfl
      · generalize hR : replay _ m t (.mk (.eventually i h) inf) d = R
        backC ht
        change Option.map _ (replay (At ctx hl) m t (.mk (.eventually i h) inf) d) = _
        rw [hR]; rfl
      · cases h with
        | untilEv _ h => exact ⟨_, rfl, h⟩
        | untilNow h => exact (h rfl).elim
    · obtain ⟨gf, gi⟩ := g
      change ¬ gf = .TT at hg
      by_cases hz : i.hasZero = true
      · obtain ⟨v, s1, h1, i1, e1, r1⟩ := ih2 true t ht st hI
        refine ⟨_, s1, ?_, i1, e1, res_one r1 (fun hl d => ?_) fun d h => ?_⟩
        · stepC ht
          simp only [hz, if_true]
          refine (sbind h1).trans ?_; rfl
        · generalize hR : replay _ m t h d = R
          backC ht
          simp only [hz, if_true]
          rw [hR]; rfl
        · cases h with
          | untilEv h => exact (hg h).elim
          | untilNow _ _ h => exact ⟨_, rfl, h⟩
      · refine ⟨.impossible (.formula none (.mk (.until .N i (.mk gf gi) h) inf) t), st, ?_, hI, .refl _, imp_none fun d h => ?_⟩
        · stepC ht
          rw [if_neg hz]; rfl
        · cases h with
          | untilEv h => exact (hg h).elim
          | untilNow _ h => exact hz h

theorem erL_length : ∀ ds, (erL ds).length = ds.length
  | [] => rfl
  | _ :: ds => by rw [erL, List.length_cons, List.length_cons, erL_length ds]

/-- **`aux` never fails on a formula of `Total`; `replay` rebuilds its solutions; every derivation by the rules is among them.** -/
theorem exact (hF : HeldFine ctx m Inv Q) {f : TF} (h : Total ctx m Q f) :
    Exact ctx m Inv f := by
  induction h with
  | pred h => exact exact_pred h
  | ev _ hQ hq ih => exact exact_ev hF ih hQ hq
  | alw _ hQ ih => exact exact_alw hF ih hQ
  | next _ ih => exact exact_next ih
  | ex hg hs _ ih ih' => exact exact_ex hs ih ih'
  | «until» _ _ _ _ ih1 ih2 ih3 ih4 => exact exact_until ih1 ih2 ih3 ih4
  | tt =>
    intro b t ht st hI
    cases b
    · exact ⟨_, st, by stepS ht; rfl, hI, .refl _, imp_none fun d h => by cases h⟩
    · refine ⟨_, st, by stepC ht; rfl, hI, .refl _, fun _ _ h => ?_, fun _ h => ?_⟩
      · obtain ⟨rfl, rfl⟩ := in_leaf h; exact ⟨fun hl _ => by backC ht; rfl, quiet_none.fix⟩
      · cases h; exact ⟨_, _, in_fix.2 ⟨_, in_single.2 ⟨CC.tt, rfl, rfl⟩, rfl⟩, rfl⟩
  | ff =>
    intro b t ht st hI
    cases b
    · refine ⟨_, st, by stepS ht; rfl, hI, .refl _, fun _ _ h => ?_, fun _ h => ?_⟩
      · obtain ⟨rfl, rfl⟩ := in_leaf h; exact ⟨fun hl _ => by backS ht; rfl, quiet_none.fix⟩
      · cases h; exact ⟨_, _, in_fix.2 ⟨_, in_single.2 ⟨CC.tt, rfl, rfl⟩, rfl⟩, rfl⟩
    · exact ⟨_, st, by stepC ht; rfl, hI, .refl _, imp_none fun d h => by cases h⟩
  | eq | once | prev | since | historically =>
    intro b t ht st hI
    cases b
    · exact ⟨_, st, by stepS ht; rfl, hI, .refl _, imp_none fun d h => by cases h⟩
    · exact ⟨_, st, by stepC ht; rfl, hI, .refl _, imp_none fun d h => by cases h⟩
  | @neg f i _ ih =>
    intro b t ht st hI
    obtain ⟨v, s1, h1, i1, e1, r1⟩ := ih (!b) _ ht.neg st hI
    cases b
    · refine ⟨_, s1, by stepS ht; rw [sbind h1]; rfl, i1, e1, fun _ _ h => ?_, fun d h => ?_⟩
      · peel h in_fix; peel h in_wrap
        exact ⟨fun hl hh => by backS ht; rw [(r1.1 _ _ h).1 hl hh]; rfl, (r1.1 _ _ h).2.fix⟩
      · cases h with
        | neg h =>
          obtain ⟨cs, d', hi, he⟩ := r1.2 _ h
          exact ⟨_, _, in_fix.2 ⟨_, in_wrap.2 ⟨_, hi, rfl⟩, rfl⟩, by rw [er, he]⟩
    · refine ⟨_, s1, by stepC ht; rw [sbind h1]; rfl, i1, e1, fun _ _ h => ?_, fun d h => ?_⟩
      · peel h in_fix; peel h in_wrap
        exact ⟨fun hl hh => by backC ht; rw [(r1.1 _ _ h).1 hl hh]; rfl, (r1.1 _ _ h).2.fix⟩
      · cases h with
        | neg h =>
          obtain ⟨cs, d', hi, he⟩ := r1.2 _ h
          exact ⟨_, _, in_fix.2 ⟨_, in_wrap.2 ⟨_, hi, rfl⟩, rfl⟩, by rw [er, he]⟩
  | @label s f i _ ih =>
    intro b t ht st hI
    obtain ⟨v, s1, h1, i1, e1, r1⟩ := ih b _ ht st hI
    cases b
    · refine ⟨_, s1, by stepS ht; rw [sbind h1]; rfl, i1, e1, fun _ _ h => ?_, fun d h => ?_⟩
      · peel h in_fix; peel h in_label; peel h in_wrap
        exact ⟨fun hl hh => by backS ht; rw [(r1.1 _ _ h).1 hl hh]; rfl, (r1.1 _ _ h).2.label.fix⟩
      · cases h with
        | label h =>
          obtain ⟨cs, d', hi, he⟩ := r1.2 _ h
          exact ⟨_, _, in_fix.2 ⟨_, in_label.2 ⟨_, in_wrap.2 ⟨_, hi, rfl⟩, rfl⟩, rfl⟩, by rw [er, he]⟩
    · refine ⟨_, s1, by stepC ht; rw [sbind h1]; rfl, i1, e1, fun _ _ h => ?_, fun d h => ?_⟩
      · peel h in_fix; peel h in_label; peel h in_wrap
        exact ⟨fun hl hh => by backC ht; rw [(r1.1 _ _ h).1 hl hh]; rfl, (r1.1 _ _ h).2.label.fix⟩
      · cases h with
        | label h =>
          obtain ⟨cs, d', hi, he⟩ := r1.2 _ h
          exact ⟨_, _, in_fix.2 ⟨_, in_label.2 ⟨_, in_wrap.2 ⟨_, hi, rfl⟩, rfl⟩, rfl⟩, by rw [er, he]⟩
  | and _ ih =>
    intro b t ht st hI
    cases b
    · obtain ⟨v, s1, h1, i1, e1, h2, h3⟩ := exact_and [] ih t ht st hI
      refine ⟨_, s1, by stepS ht; rw [sbind h1]; rfl, i1, e1, fun _ _ h => ?_, fun d h => ?_⟩
      · peel h in_fix
        replace h := h2 _ _ h; obtain ⟨k, f, d', cs', a, rfl, c, q, rfl⟩ := h
        simp only [List.length_nil, Nat.zero_add, List.append_nil]
        exact ⟨fun hl hh => by backS ht; simp only [a, c hl hh]; rfl, q.filter.fix⟩
      · cases h with
        | andOne hk hb =>
          obtain ⟨cs, d', h, he⟩ := h3 _ _ _ hk hb
          exact ⟨_, _, in_fix.2 ⟨_, by simpa using h, rfl⟩, by rw [er, he]⟩
    · obtain ⟨vs, s1, h1, i1, e1, h2⟩ := exact_list ih true t ht st hI
      refine ⟨_, s1, by stepC ht; rw [sbind h1]; rfl, i1, e1, fun _ _ h => ?_, fun d h => ?_⟩
      · peel h in_fix
        replace h := of_tensor (in_tensor'.1 h); obtain ⟨ss, h, rfl, rfl⟩ := h
        obtain ⟨hl, q, h⟩ := pick_all h2 h
        exact ⟨fun hl' hh => by backC ht; rw [if_pos hl, replay_all (h hl' hh)]; rfl, q.fix⟩
      · cases h with
        | andAll h =>
          replace h := all_by h2 h; obtain ⟨ss, h, e⟩ := h
          exact ⟨_, _, in_fix.2 ⟨_, in_tensor'.2 (in_tensor ⟨ss, h, rfl, rfl⟩), rfl⟩, by rw [er, e]⟩
  | or _ ih =>
    intro b t ht st hI
    cases b
    · obtain ⟨vs, s1, h1, i1, e1, h2⟩ := exact_list ih false t ht st hI
      refine ⟨_, s1, by stepS ht; rw [sbind h1]; rfl, i1, e1, fun _ _ h => ?_, fun d h => ?_⟩
      · peel h in_fix
        replace h := of_tensor h; obtain ⟨ss, h, rfl, rfl⟩ := h
        obtain ⟨hl, q, h⟩ := pick_all h2 h
        exact ⟨fun hl' hh => by backS ht; rw [if_pos hl, replay_all (h hl' hh)]; rfl, q.fix⟩
      · cases h with
        | orAll h =>
          replace h := all_by h2 h; obtain ⟨ss, h, e⟩ := h
          exact ⟨_, _, in_fix.2 ⟨_, in_tensor ⟨ss, h, rfl, rfl⟩, rfl⟩, by rw [er, e]⟩
    · obtain ⟨v, s1, h1, i1, e1, h2, h3⟩ := exact_or [] ih t ht st hI
      refine ⟨_, s1, by stepC ht; rw [sbind h1]; rfl, i1, e1, fun _ _ h => ?_, fun d h => ?_⟩
      · peel h in_fix
        replace h := h2 _ _ h; obtain ⟨k, f, d', cs', a, rfl, c, q, rfl⟩ := h
        simp only [List.length_nil, Nat.zero_add, List.append_nil]
        exact ⟨fun hl hh => by backC ht; simp only [a, c hl hh]; rfl, q.filter.fix⟩
      · cases h with
        | orOne hk hb =>
          obtain ⟨cs, d', h, he⟩ := h3 _ _ _ hk hb
          exact ⟨_, _, in_fix.2 ⟨_, by simpa using h, rfl⟩, by rw [er, he]⟩
  | @imp f g i _ _ ih1 ih2 =>
    intro b t ht st hI
    cases b
    · obtain ⟨v, s1, h1, i1, e1, r1⟩ := ih1 true _ ht.neg st hI
      obtain ⟨w, s2, h3, i2, e2, r2⟩ := ih2 false _ ht s1 i1
      refine ⟨_, s2, by stepS ht; rw [sbind h1, sbind h3]; rfl, i2, e1.trans e2, fun _ _ h => ?_, fun d h => ?_⟩
      · peel h in_fix
        replace h := of_tensor h; obtain ⟨ss, h, rfl, rfl⟩ := h
        match ss, h with
        | [(c1, a1, d1), (c2, a2, d2)], .cons ⟨_, x1, m1, k1⟩ (.cons ⟨_, x2, m2, k2⟩ .nil) =>
          simp only [List.map_cons, List.map_nil]
          have a := r1.1 _ _ ⟨_, a1, x1, m1, k1⟩
          have b := r2.1 _ _ ⟨_, a2, x2, m2, k2⟩
          refine ⟨fun hl hh => by backS ht; rw [a.1 hl (e2.sub.trans hh), b.1 hl hh]; simp [fixC], Quiet.fix ?_⟩
          intro cl hc
          rcases List.mem_append.1 (by simpa using hc) with hc | hc
          · exact a.2 cl hc
          · exact b.2 cl hc
      · cases h with
        | impAll ha hb =>
          obtain ⟨c1, d1, ⟨s1, a1, x1, m1, k1⟩, y1⟩ := r1.2 _ ha
          obtain ⟨c2, d2, ⟨s2, a2, x2, m2, k2⟩, y2⟩ := r2.2 _ hb
          exact ⟨_, _, in_fix.2 ⟨_, in_tensor ⟨[(c1, a1, d1), (c2, a2, d2)], .cons ⟨_, x1, m1, k1⟩ (.cons ⟨_, x2, m2, k2⟩ .nil), rfl, rfl⟩, rfl⟩,
            by simp only [List.map_cons, List.map_nil, er, erL, y1, y2]⟩
    · obtain ⟨w, s1, h3, i1, e1, r2⟩ := ih2 true _ ht st hI
      obtain ⟨v, s2, h1, i2, e2, r1⟩ := ih1 false _ ht.neg s1 i1
      refine ⟨_, s2, by stepC ht; rw [sbind h3, sbind h1]; rfl, i2, e1.trans e2, fun _ _ h => ?_, fun d h => ?_⟩
      · peel h in_fix
        replace h := in_disj.1 h; rcases h with h | h
        · peel h in_filter; peel h in_wrap
          exact ⟨fun hl hh => by backC ht; rw [(r1.1 _ _ h).1 hl hh]; rfl, (r1.1 _ _ h).2.filter.fix⟩
        · peel h in_filter; peel h in_wrap
          exact ⟨fun hl hh => by backC ht; rw [(r2.1 _ _ h).1 hl (e2.sub.trans hh)]; rfl, (r2.1 _ _ h).2.filter.fix⟩
      · cases h with
        | impL h =>
          obtain ⟨cs, d', h, he⟩ := r1.2 _ h
          exact ⟨_, _, in_fix.2 ⟨_, in_disj.2 (.inl (in_filter.2 ⟨_, in_wrap.2 ⟨_, h, rfl⟩, rfl⟩)), rfl⟩, by rw [er, he]⟩
        | impR h =>
          obtain ⟨cs, d', h, he⟩ := r2.2 _ h
          exact ⟨_, _, in_fix.2 ⟨_, in_disj.2 (.inr (in_filter.2 ⟨_, in_wrap.2 ⟨_, h, rfl⟩, rfl⟩)), rfl⟩, by rw [er, he]⟩

end AuxAll
