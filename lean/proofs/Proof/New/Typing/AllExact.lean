/-
  **`Enf.aux` and `replay` agree, for all operators that reach `aux`** (`Total`; FORALL does not, `pullLets` writes it as NOT EXISTS NOT;
  SINCE, ONCE, PREVIOUS, HISTORICALLY and aggregations are lets there): `aux` never fails, all its solutions have the clauses that
  `replay` rebuilds from their derivations, and every derivation by the rules (`By`) is among them.
  The names of the held lets are left out of the derivations of `By` (`er`), since they depend on what was made before.
-/
import Proof.New.Typing.AllBase
open Efc Efc.Enf

namespace AuxAll
open AuxRules
variable {ctx : Ctx} {m : LetMap}

mutual
/-- The derivation without the names of held lets. -/
def er : Deriv → Deriv
  | .leaf => .leaf
  | .one d => .one (er d)
  | .all ds => .all (erL ds)
  | .pick k d => .pick k (er d)
  | .ev _ d => .ev none (er d)
def erL : List Deriv → List Deriv
  | [] => []
  | d :: ds => er d :: erL ds
end

/-- `P` holds of the clauses of each derivation that is `d` but for the names of held lets. -/
def Clauses (ctx : Ctx) (m : LetMap) (b : Bool) (g : TF) (d : Deriv) (P : List Clause → Prop) : Prop :=
  ∀ t, Pol b t → ∀ hl cs d', er d' = d → replay (At ctx hl) m t g d' = some cs → P cs

def chainC (i : Interval) (g : TF) : Bool :=
  let is := i :: (destructNexts g).1
  is.length ≤ 1 || is.all fun i => !Enf.Interval.isBounded i && i.hasZero
def chainS (i : Interval) (g : TF) : Bool :=
  let is := i :: (destructNexts g).1
  is.length ≤ 1 || !is.any Interval.isBounded
def nextIs (ctx : Ctx) (i : Interval) (g : TF) : List Interval := (i :: (destructNexts g).1).map (setB ctx.b)

/-- **The derivations of the rules**: `By b f d`: `d` causes (`b = true`) or suppresses `f`. -/
inductive By [CC] (ctx : Ctx) (m : LetMap) : Bool → TF → Deriv → Prop
  | tt {i} : By ctx m true (.mk .TT i) .leaf
  | ff {i} : By ctx m false (.mk .FF i) .leaf
  | cau {e ts i p} : m.find e = none → ctx.sg.find? e = some (.pred p) → p.enftype.isCausable = true → CC.C (evC e p.enftype Enftype.caubot) → By ctx m true (.mk (.pred e ts) i) .leaf
  | sup {e ts i p} : m.find e = none → ctx.sg.find? e = some (.pred p) → p.enftype.isSuppressable = true → CC.C (evC e p.enftype Enftype.sup) → By ctx m false (.mk (.pred e ts) i) .leaf
  | letCau {e ts i d} : m.find e = some d → GoodC d.cauSols → By ctx m true (.mk (.pred e ts) i) .leaf
  | letSup {e ts i d} : m.find e = some d → GoodC d.supSols → By ctx m false (.mk (.pred e ts) i) .leaf
  | neg {b f i d} : By ctx m (!b) f d → By ctx m b (.mk (.neg f) i) (.one d)
  | andAll {fs i ds} : List.Forall₂ (By ctx m true) fs ds → By ctx m true (.mk (.and .N fs) i) (.all ds)
  | orAll {fs i ds} : List.Forall₂ (By ctx m false) fs ds → By ctx m false (.mk (.or .N fs) i) (.all ds)
  | orOne {fs f i k d} : fs[k]? = some f → By ctx m true f d → By ctx m true (.mk (.or .N fs) i) (.pick k d)
  | andOne {fs f i k d} : fs[k]? = some f → By ctx m false f d → By ctx m false (.mk (.and .N fs) i) (.pick k d)
  | impL {f g i d} : By ctx m false f d → By ctx m true (.mk (.imp .N f g) i) (.pick 0 d)
  | impR {f g i d} : By ctx m true g d → By ctx m true (.mk (.imp .N f g) i) (.pick 1 d)
  | impAll {f g i d d'} : By ctx m true f d → By ctx m false g d' → By ctx m false (.mk (.imp .N f g) i) (.all [d, d'])
  | label {b s f i d} : By ctx m b f d → By ctx m b (.mk (.label s f) i) (.one d)
  /-- EXISTS caused: with the fixed value of the variable's type. -/
  | exC {x g g' i d} : subst [(x, dummyForVar x)] g = .ok g' → By ctx m true g' d → By ctx m true (.mk (.exists x g) i) (.one d)
  /-- EXISTS suppressed: each clause has a guard for its variables. -/
  | exS {x g i d} : By ctx m false g d → Clauses ctx m false g d (fun cs => ∃ cls, quantCls ctx m true x cs = some cls) →
      By ctx m false (.mk (.exists x g) i) (.one d)
  /-- EVENTUALLY caused: its clauses have no condition. -/
  | evC {i g inf d} : By ctx m true g d →
      Clauses ctx m true g d (fun cs => ∀ held, ∃ cls, evPart i (setB ctx.b i) held false cs = some cls) →
      By ctx m true (.mk (.eventually i g) inf) (.ev none d)
  | alwS {i g inf d} : By ctx m false g d →
      Clauses ctx m false g d (fun cs => ∀ held, ∃ cls, evPart i (setB ctx.b i) held true cs = some cls) →
      By ctx m false (.mk (.always i g) inf) (.ev none d)
  | nextC {i g inf d} : (!Interval.isZero i && i.hasZero) = true → chainC i g = true → By ctx m true (lastNext g) d →
      Clauses ctx m true (lastNext g) d (fun cs => ∃ cls, nextCls (nextIs ctx i g) cs = some cls ∧ cls.isEmpty = false) →
      By ctx m true (.mk (.next i g) inf) (.one d)
  | nextS {i g inf d} : (!Interval.isZero i && i.hasZero) = true → chainS i g = true → By ctx m false (lastNext g) d →
      Clauses ctx m false (lastNext g) d (fun cs => ∃ cls, nextCls (nextIs ctx i g) cs = some cls) →
      By ctx m false (.mk (.next i g) inf) (.one d)
  | untilEv {i g h inf d} : g.form = .TT → By ctx m true (.mk (.eventually i h) inf) d → By ctx m true (.mk (.until .N i g h) inf) (.one d)
  | untilNow {i g h inf d} : g.form ≠ .TT → i.hasZero = true → By ctx m true h d → By ctx m true (.mk (.until .N i g h) inf) (.one d)
  | untilBoth {i g h inf d} : i.hasZero = true → By ctx m false (.mk (.or .N [g, h]) inf) d → By ctx m false (.mk (.until .N i g h) inf) (.one d)
  | untilLeft {i g h inf d} : i.hasZero = false → By ctx m false g d → By ctx m false (.mk (.until .N i g h) inf) (.one d)

/-- The formulas of `aux`: each event is one, no side is given, and what is deferred to cause only causes.
    `Q i f`: a held let may be made for `f` in `i`. -/
inductive Total (ctx : Ctx) (m : LetMap) (Q : Interval → TF → Prop) : TF → Prop
  | tt {i} : Total ctx m Q (.mk .TT i)
  | ff {i} : Total ctx m Q (.mk .FF i)
  | eq {t c i} : Total ctx m Q (.mk (.eqConst t c) i)
  | pred {e ts i} : (m.find e = none → ∀ x, ctx.sg.find? e = some x → ∃ p, x = .pred p) → Total ctx m Q (.mk (.pred e ts) i)
  | neg {f i} : Total ctx m Q f → Total ctx m Q (.mk (.neg f) i)
  | and {fs i} : (∀ f ∈ fs, Total ctx m Q f) → Total ctx m Q (.mk (.and .N fs) i)
  | or {fs i} : (∀ f ∈ fs, Total ctx m Q f) → Total ctx m Q (.mk (.or .N fs) i)
  | imp {f g i} : Total ctx m Q f → Total ctx m Q g → Total ctx m Q (.mk (.imp .N f g) i)
  | label {s f i} : Total ctx m Q f → Total ctx m Q (.mk (.label s f) i)
  | ex {x g g' i} : Total ctx m Q g → subst [(x, dummyForVar x)] g = .ok g' → Total ctx m Q g' → Total ctx m Q (.mk (.exists x g) i)
  | ev {i g inf} : Total ctx m Q g → Q (setB ctx.b i) g →
      (∀ t, Pol true t → ∀ hl cs d, replay (At ctx hl) m t g d = some cs → ∀ held cls, evPart i (setB ctx.b i) held false cs = some cls → Quiet cls) →
      Total ctx m Q (.mk (.eventually i g) inf)
  | alw {i g inf} : Total ctx m Q g → Q (setB ctx.b i) (acSimplify (negF g)) → Total ctx m Q (.mk (.always i g) inf)
  | next {i g inf} : Total ctx m Q (lastNext g) → Total ctx m Q (.mk (.next i g) inf)
  | until {i g h inf} : Total ctx m Q g → Total ctx m Q h → (g.form = .TT → Total ctx m Q (.mk (.eventually i h) inf)) →
      Total ctx m Q (.mk (.or .N [g, h]) inf) → Total ctx m Q (.mk (.until .N i g h) inf)
  | once {I f i} : Total ctx m Q (.mk (.once I f) i)
  | prev {I f i} : Total ctx m Q (.mk (.prev I f) i)
  | since {s I f g i} : Total ctx m Q (.mk (.since s I f g) i)
  | historically {I f i} : Total ctx m Q (.mk (.historically I f) i)

/-! ## States -/

/-- `st'` has more held lets than `st`, else the same. -/
def Ext (st st' : St) : Prop := ∃ l, st' = { st with held := st.held ++ l }

theorem Ext.refl (st : St) : Ext st st := ⟨[], by simp⟩
theorem Ext.trans {a b c : St} (h : Ext a b) (h' : Ext b c) : Ext a c := by
  obtain ⟨l, rfl⟩ := h; obtain ⟨l', rfl⟩ := h'; exact ⟨l ++ l', by simp⟩
theorem Ext.sub {a b : St} (h : Ext a b) : a.held ⊆ b.held := by
  obtain ⟨l, rfl⟩ := h; exact List.subset_append_left _ _

/-- `heldOf` works for what `Q` allows, from a state of `Inv`; `heldOk` accepts what it makes. -/
structure HeldFine (ctx : Ctx) (m : LetMap) (Inv : St → Prop) (Q : Interval → TF → Prop) : Prop where
  made : ∀ {i f st}, Q i f → Inv st → ∃ h st', heldOf ctx m i f st = .ok (h, st') ∧ Inv st' ∧ Ext st st' ∧
    ∀ hl, st'.held ⊆ hl → heldOk ctx m hl i f h = true

/-- The solutions `v` for `f`: `replay` gives their clauses with any held lets that include `H`, and the rules' derivations are there. -/
def Res [CC] (ctx : Ctx) (m : LetMap) (b : Bool) (t : Enftype) (f : TF) (H : List LetD) (v : Sols) : Prop :=
  (∀ cs d, InT v cs d → (∀ hl, H ⊆ hl → replay (At ctx hl) m t f d = some cs) ∧ Quiet cs) ∧
  ∀ d, By ctx m b f d → ∃ cs d', In v cs d' ∧ er d' = d

variable {cc : CC}
theorem Res.mono {b t f H H' v} (h : Res ctx m b t f H v) (hs : H ⊆ H') : Res ctx m b t f H' v :=
  ⟨fun cs d hi => ⟨fun hl hh => (h.1 cs d hi).1 hl (hs.trans hh), (h.1 cs d hi).2⟩, h.2⟩

def Exact [CC] (ctx : Ctx) (m : LetMap) (Inv : St → Prop) (f : TF) : Prop :=
  ∀ b t, Pol b t → ∀ st, Inv st → ∃ v st', aux ctx m t f st = .ok (v, st') ∧ Inv st' ∧ Ext st st' ∧ Res ctx m b t f st'.held v

variable {Inv : St → Prop}

theorem exact_list : ∀ {fs : List TF}, (∀ f ∈ fs, Exact ctx m Inv f) → ∀ b t, Pol b t → ∀ st, Inv st → ∃ vs st',
    auxL ctx m t fs st = .ok (vs, st') ∧ Inv st' ∧ Ext st st' ∧ List.Forall₂ (fun f v => Res ctx m b t f st'.held v) fs vs
  | [], _, _, _, _, st, hI => ⟨[], st, by rw [auxL]; rfl, hI, .refl _, .nil⟩
  | f :: fs, h, b, t, ht, st, hI => by
    obtain ⟨v, s1, h1, i1, e1, h2⟩ := h f (by simp) b t ht st hI
    obtain ⟨vs, s2, h3, i2, e2, h4⟩ := exact_list (fs := fs) (fun g hg => h g (List.mem_cons_of_mem _ hg)) b t ht s1 i1
    exact ⟨v :: vs, s2, by rw [auxL, sbind h1, sbind h3]; rfl, i2, e1.trans e2, .cons (h2.mono e2.sub) h4⟩

local macro "stepC" ht:term : tactic => `(tactic| (unfold aux; simp only [($ht).cau.1, ($ht).cau.2, F.form]))
local macro "stepS" ht:term : tactic => `(tactic| (unfold aux; simp only [($ht).sup.1, ($ht).sup.2, F.form]))
local macro "backC" ht:term : tactic => `(tactic| (unfold replay; simp only [($ht).cau.1, ($ht).cau.2, F.form]))
local macro "backS" ht:term : tactic => `(tactic| (unfold replay; simp only [($ht).sup.1, ($ht).sup.2, F.form]))
local macro "peel" h:ident l:term : tactic => `(tactic| (replace $h := ($l).1 $h; obtain ⟨_, $h, e⟩ := $h; subst e))

theorem quiet_one {g : TF} {e : Effect} (h : evS e = false) : Quiet [{ trigger := Trigger.make g, effects := [e], labels := [] }] := by
  intro cl hc ef he
  obtain rfl := List.mem_singleton.1 hc
  obtain rfl := List.mem_singleton.1 he
  exact h
theorem quiet_none {g : TF} : Quiet [{ trigger := Trigger.make g, effects := [], labels := [] }] := by
  intro cl hc ef he
  obtain rfl := List.mem_singleton.1 hc
  cases he

theorem exact_pred {e ts i} (h : m.find e = none → ∀ x, ctx.sg.find? e = some x → ∃ p, x = .pred p) :
    Exact ctx m Inv (.mk (.pred e ts) i) := by
  intro b t ht st hI
  cases hm : m.find e with
  | some d => cases b with
    | true =>
      refine ⟨_, st, by stepC ht; simp only [hm]; rfl, hI, .refl _, fun cs d' hi => ?_, fun d' hb => ?_⟩
      · obtain ⟨cs', hj, rfl⟩ := in_fix.1 hi
        obtain ⟨-, rfl, rfl⟩ := in_let.1 hj
        exact ⟨fun hl _ => by backC ht; simp only [hm]; rfl, (quiet_one rfl).fix⟩
      · cases hb with
        | cau h1 => rw [hm] at h1; cases h1
        | letCau h1 h2 => rw [hm] at h1; cases h1; exact ⟨_, _, in_fix.2 ⟨_, in_let.2 ⟨h2, rfl, rfl⟩, rfl⟩, rfl⟩
    | false =>
      refine ⟨_, st, by stepS ht; simp only [hm]; rfl, hI, .refl _, fun cs d' hi => ?_, fun d' hb => ?_⟩
      · obtain ⟨cs', hj, rfl⟩ := in_fix.1 hi
        obtain ⟨-, rfl, rfl⟩ := in_let.1 hj
        exact ⟨fun hl _ => by backS ht; simp only [hm]; rfl, (quiet_one rfl).fix⟩
      · cases hb with
        | sup h1 => rw [hm] at h1; cases h1
        | letSup h1 h2 => rw [hm] at h1; cases h1; exact ⟨_, _, in_fix.2 ⟨_, in_let.2 ⟨h2, rfl, rfl⟩, rfl⟩, rfl⟩
  | none =>
    cases hs : ctx.sg.find? e with
    | none => cases b with
      | true =>
        refine ⟨_, st, by stepC ht; simp only [hm, hs]; rfl, hI, .refl _, fun cs d' hi => (not_in_imp hi).elim, fun d' hb => ?_⟩
        cases hb <;> simp_all
      | false =>
        refine ⟨_, st, by stepS ht; simp only [hm, hs]; rfl, hI, .refl _, fun cs d' hi => (not_in_imp hi).elim, fun d' hb => ?_⟩
        cases hb <;> simp_all
    | some x =>
      obtain ⟨p, rfl⟩ := h hm x hs
      have he : (liftE (sigEnftype ctx.sg e) : EM Enftype) st = .ok (p.enftype, st) := by
        show ((sigEnftype ctx.sg e) >>= fun a => pure (a, st) : Except String _) = _
        rw [sig_ok hs]; rfl
      cases b with
      | true =>
        cases hc : p.enftype.isCausable with
        | true =>
          refine ⟨_, st, by stepC ht; simp only [hm, hs, Option.isSome_some, if_true]; rw [sbind he]; simp only [hc, if_true]; rfl, hI, .refl _, fun cs d' hi => ?_, fun d' hb => ?_⟩
          · obtain ⟨cs', hj, rfl⟩ := in_fix.1 hi
            obtain ⟨-, rfl, rfl⟩ := in_single.1 hj
            exact ⟨fun hl _ => by backC ht; simp only [hm, sig_ok hs, hs, hc, Option.isSome_some, Bool.and_self, if_true]; rfl, (quiet_one rfl).fix⟩
          · cases hb with
            | cau ha hb _ hc' => rw [hs] at hb; cases hb; exact ⟨_, _, in_fix.2 ⟨_, in_single.2 ⟨hc', rfl, rfl⟩, rfl⟩, rfl⟩
            | letCau h1 => rw [hm] at h1; cases h1
        | false =>
          refine ⟨_, st, by stepC ht; simp only [hm, hs, Option.isSome_some, if_true]; rw [sbind he]; simp only [hc, Bool.false_eq_true, if_false]; rfl, hI, .refl _, fun cs d' hi => (not_in_imp hi).elim, fun d' hb => ?_⟩
          cases hb <;> simp_all
      | false =>
        cases hc : p.enftype.isSuppressable with
        | true =>
          refine ⟨_, st, by stepS ht; simp only [hm, hs, Option.isSome_some, if_true]; rw [sbind he]; simp only [hc, if_true]; rfl, hI, .refl _, fun cs d' hi => ?_, fun d' hb => ?_⟩
          · obtain ⟨cs', hj, rfl⟩ := in_fix.1 hi
            obtain ⟨-, rfl, rfl⟩ := in_single.1 hj
            exact ⟨fun hl _ => by backS ht; simp only [hm, sig_ok hs, hs, hc, Option.isSome_some, Bool.and_self, if_true]; rfl, (quiet_one rfl).fix⟩
          · cases hb with
            | sup ha hb _ hc' => rw [hs] at hb; cases hb; exact ⟨_, _, in_fix.2 ⟨_, in_single.2 ⟨hc', rfl, rfl⟩, rfl⟩, rfl⟩
            | letSup h1 => rw [hm] at h1; cases h1
        | false =>
          refine ⟨_, st, by stepS ht; simp only [hm, hs, Option.isSome_some, if_true]; rw [sbind he]; simp only [hc, Bool.false_eq_true, if_false]; rfl, hI, .refl _, fun cs d' hi => (not_in_imp hi).elim, fun d' hb => ?_⟩
          cases hb <;> simp_all

/-- The options of an OR: the `k`-th part, the parts before it in reverse. -/
theorem exact_or : ∀ {fs : List TF} (left : List TF), (∀ f ∈ fs, Exact ctx m Inv f) → ∀ t, Pol true t → ∀ st, Inv st →
    ∃ v st', runOr ctx m t left fs st = .ok (v, st') ∧ Inv st' ∧ Ext st st' ∧
      (∀ cs d, InT v cs d → ∃ k f d' cs', fs[k]? = some f ∧ d = .pick (left.length + k) d' ∧
        (∀ hl, st'.held ⊆ hl → replay (At ctx hl) m t f d' = some cs') ∧ Quiet cs' ∧
        cs = filterCls (fun flt => andN (flt :: ((fs.take k).reverse ++ left ++ fs.drop (k + 1)).map negF)) cs') ∧
      ∀ k f d, fs[k]? = some f → By ctx m true f d → ∃ cs d', In v cs (.pick (left.length + k) d') ∧ er d' = d
  | [], left, _, _, _, st, hI => ⟨_, st, by rw [runOr]; rfl, hI, .refl _, fun _ _ h => (not_in_imp h).elim, by simp⟩
  | f :: fs, left, h, t, ht, st, hI => by
    obtain ⟨w, s1, h3, i1, e1, h4, h4'⟩ := exact_or (fs := fs) (f :: left) (fun g hg => h g (List.mem_cons_of_mem _ hg)) t ht st hI
    obtain ⟨v, s2, h1, i2, e2, h2, h2'⟩ := h f (by simp) true t ht s1 i1
    refine ⟨_, s2, by rw [runOr, sbind h3, sbind h1]; rfl, i2, e1.trans e2, fun cs d hi => ?_, fun k g d hk hb => ?_⟩
    · rcases in_disj.1 hi with hi | hi
      · obtain ⟨cs', hj, rfl⟩ := in_filter.1 hi
        obtain ⟨d', hk, rfl⟩ := in_wrap.1 hj
        exact ⟨0, f, d', cs', rfl, rfl, (h2 _ _ hk).1, (h2 _ _ hk).2, by simp⟩
      · obtain ⟨k, g, d', cs', a, b, c, q, e⟩ := h4 cs d hi
        refine ⟨k + 1, g, d', cs', by simpa using a, by rw [b, List.length_cons]; congr 1; omega, fun hl hh => c hl (e2.sub.trans hh), q, ?_⟩
        rw [e]; simp
    · cases k with
      | zero =>
        cases hk
        obtain ⟨cs, d', hi, he⟩ := h2' d hb
        exact ⟨_, d', in_disj.2 (.inl (in_filter.2 ⟨_, in_wrap.2 ⟨_, hi, rfl⟩, rfl⟩)), he⟩
      | succ k =>
        obtain ⟨cs, d', hi, he⟩ := h4' k g d (by simpa using hk) hb
        refine ⟨cs, d', in_disj.2 (.inr ?_), he⟩
        rw [List.length_cons, show left.length + 1 + k = left.length + (k + 1) by omega] at hi
        exact hi

theorem exact_and : ∀ {fs : List TF} (left : List TF), (∀ f ∈ fs, Exact ctx m Inv f) → ∀ t, Pol false t → ∀ st, Inv st →
    ∃ v st', runAnd ctx m t left fs st = .ok (v, st') ∧ Inv st' ∧ Ext st st' ∧
      (∀ cs d, InT v cs d → ∃ k f d' cs', fs[k]? = some f ∧ d = .pick (left.length + k) d' ∧
        (∀ hl, st'.held ⊆ hl → replay (At ctx hl) m t f d' = some cs') ∧ Quiet cs' ∧
        cs = filterCls (fun flt => andN (flt :: ((fs.take k).reverse ++ left) ++ fs.drop (k + 1))) cs') ∧
      ∀ k f d, fs[k]? = some f → By ctx m false f d → ∃ cs d', In v cs (.pick (left.length + k) d') ∧ er d' = d
  | [], left, _, _, _, st, hI => ⟨_, st, by rw [runAnd]; rfl, hI, .refl _, fun _ _ h => (not_in_imp h).elim, by simp⟩
  | f :: fs, left, h, t, ht, st, hI => by
    obtain ⟨w, s1, h3, i1, e1, h4, h4'⟩ := exact_and (fs := fs) (f :: left) (fun g hg => h g (List.mem_cons_of_mem _ hg)) t ht st hI
    obtain ⟨v, s2, h1, i2, e2, h2, h2'⟩ := h f (by simp) false t ht s1 i1
    refine ⟨_, s2, by rw [runAnd, sbind h3, sbind h1]; rfl, i2, e1.trans e2, fun cs d hi => ?_, fun k g d hk hb => ?_⟩
    · rcases in_disj.1 hi with hi | hi
      · obtain ⟨cs', hj, rfl⟩ := in_filter.1 hi
        obtain ⟨d', hk, rfl⟩ := in_wrap.1 hj
        exact ⟨0, f, d', cs', rfl, rfl, (h2 _ _ hk).1, (h2 _ _ hk).2, by simp⟩
      · obtain ⟨k, g, d', cs', a, b, c, q, e⟩ := h4 cs d hi
        refine ⟨k + 1, g, d', cs', by simpa using a, by rw [b, List.length_cons]; congr 1; omega, fun hl hh => c hl (e2.sub.trans hh), q, ?_⟩
        rw [e]; simp
    · cases k with
      | zero =>
        cases hk
        obtain ⟨cs, d', hi, he⟩ := h2' d hb
        exact ⟨_, d', in_disj.2 (.inl (in_filter.2 ⟨_, in_wrap.2 ⟨_, hi, rfl⟩, rfl⟩)), he⟩
      | succ k =>
        obtain ⟨cs, d', hi, he⟩ := h4' k g d (by simpa using hk) hb
        refine ⟨cs, d', in_disj.2 (.inr ?_), he⟩
        rw [List.length_cons, show left.length + 1 + k = left.length + (k + 1) by omega] at hi
        exact hi

/-- One solution of each part: their derivations, and their clauses together. -/
theorem pick_all {b t H} : ∀ {fs : List TF} {vs : List Sols}, List.Forall₂ (fun f v => Res ctx m b t f H v) fs vs → ∀ {ss : List Sol},
    List.Forall₂ (@Pk CC.trivial) ss vs →
    fs.length = (ss.map (·.2.2)).length ∧ Quiet (ss.map (·.1)).flatten ∧ ∀ hl, H ⊆ hl →
      List.Forall₂ (fun (p : TF × Deriv) cs => replay (At ctx hl) m t p.1 p.2 = some cs) (fs.zip (ss.map (·.2.2))) (ss.map (·.1))
  | _, _, .nil, _, .nil => ⟨rfl, by simp [Quiet], fun _ _ => .nil⟩
  | _, _, .cons h hs, (cs, c, d) :: ss, .cons ⟨sols, h1, h2, hC⟩ h3 => by
    obtain ⟨h4, q, h5⟩ := pick_all hs h3
    obtain ⟨h6, q'⟩ := h.1 _ _ ⟨_, c, h1, h2, hC⟩
    refine ⟨by simpa using h4, ?_, fun hl hh => .cons (h6 hl hh) (h5 hl hh)⟩
    intro cl hc
    rw [List.map_cons, List.flatten_cons] at hc
    rcases List.mem_append.1 hc with hc | hc
    · exact q' cl hc
    · exact q cl hc

theorem all_by {b t H} : ∀ {fs : List TF} {vs : List Sols}, List.Forall₂ (fun f v => Res ctx m b t f H v) fs vs → ∀ {ds : List Deriv},
    List.Forall₂ (By ctx m b) fs ds →
    ∃ ss : List Sol, List.Forall₂ Pk ss vs ∧ erL (ss.map (·.2.2)) = ds
  | _, _, .nil, _, .nil => ⟨[], .nil, rfl⟩
  | _, _, .cons h hs, d :: ds, .cons h1 h2 => by
    obtain ⟨ss, h3, h4⟩ := all_by hs h2
    obtain ⟨cs, d', ⟨sols, c, h5, h6, hC⟩, he⟩ := h.2 d h1
    exact ⟨(cs, c, d') :: ss, .cons ⟨sols, h5, h6, hC⟩ h3, by rw [List.map_cons, erL, h4, he]⟩

theorem optM_mem {α β : Type} {f : α → Option β} : ∀ {l : List α} {l'}, l.mapM f = some l' → ∀ b ∈ l', ∃ a ∈ l, f a = some b
  | [], _, h, b, hb => by cases h; cases hb
  | a :: l, l', h, b, hb => by
    rw [List.mapM_cons] at h
    cases h1 : f a with
    | none => rw [h1] at h; cases h
    | some x =>
      cases h2 : l.mapM f with
      | none => rw [h1, h2] at h; cases h
      | some xs =>
        rw [h1, h2] at h; cases h
        rcases List.mem_cons.1 hb with rfl | hb
        · exact ⟨a, by simp, h1⟩
        · obtain ⟨y, hy, e⟩ := optM_mem h2 b hb
          exact ⟨y, List.mem_cons_of_mem _ hy, e⟩

theorem Quiet.quant {p x cs cls} (h : Quiet cs) (hq : quantCls ctx m p x cs = some cls) : Quiet cls := by
  intro cl hc
  obtain ⟨c, hc', e⟩ := optM_mem hq cl hc
  split at e
  · obtain ⟨t, -, rfl⟩ := Option.map_eq_some_iff.1 e
    exact h c hc'
  · cases e

theorem exM_mem {α β : Type} {f : α → Except String β} : ∀ {l : List α} {l'}, l.mapM f = .ok l' → ∀ b ∈ l', ∃ a ∈ l, f a = .ok b
  | [], _, h, b, hb => by cases h; cases hb
  | a :: l, l', h, b, hb => by
    rw [List.mapM_cons] at h
    cases h1 : f a with
    | error => rw [h1] at h; cases h
    | ok x =>
      cases h2 : l.mapM f with
      | error => rw [h1, h2] at h; cases h
      | ok xs =>
        rw [h1, h2] at h; cases h
        rcases List.mem_cons.1 hb with rfl | hb
        · exact ⟨a, by simp, h1⟩
        · obtain ⟨y, hy, e⟩ := exM_mem h2 b hb
          exact ⟨y, List.mem_cons_of_mem _ hy, e⟩

/-- An ALWAYS that is suppressed only causes. -/
theorem quiet_evS {i j held cs cls} (hq : evPart i j held true cs = some cls) : Quiet cls := by
  unfold evPart at hq
  obtain ⟨cls', h1, h2⟩ := Option.bind_eq_some_iff.1 hq
  split at h2
  · cases h2
    intro cl hc ef he
    obtain ⟨c, -, e⟩ := optM_mem (evCls_one ▸ h1) cl hc
    unfold evOne at e
    split at e
    · rename_i hb
      rw [Bool.and_eq_true] at hb
      split at e
      · rename_i es hes
        cases e
        obtain ⟨a, ha, e⟩ := exM_mem hes ef he
        have := List.all_eq_true.1 (show c.effects.all _ = true from hb.2) a ha
        cases a <;> simp at this
        cases e; rfl
      · cases e
    · cases e
  · cases h2

theorem quiet_next {is cs cls} (hq : nextCls is cs = some cls) : Quiet cls := by
  intro cl hc ef he
  have key : ∀ s : Sol, ∀ r : List Sol, nextClauses is true [s] = .ok r → ∀ t ∈ r, Quiet t.1 := by
    intro s r hr t ht cl hc ef he
    unfold nextClauses at hr
    rw [List.filterMapM_cons] at hr
    change ((s.1.mapM (nextC is) >>= fun cls => pure ((optAll cls).map (·, s.2)) : Except String (Option Sol)) >>= _) = _ at hr
    cases h1 : s.1.mapM (nextC is) with
    | error => rw [h1] at hr; cases hr
    | ok os =>
      rw [h1] at hr
      cases h2 : optAll os with
      | none =>
        simp only [bind, Except.bind, pure, Except.pure, h2, Option.map_none, List.filterMapM_nil] at hr
        cases hr; cases ht
      | some cls =>
        simp only [bind, Except.bind, pure, Except.pure, h2, Option.map_some, List.filterMapM_nil] at hr
        cases hr
        obtain rfl := List.mem_singleton.1 ht
        obtain ⟨o, ho, e⟩ := optM_mem h2 cl hc
        simp only [id] at e; subst e
        obtain ⟨c, -, e⟩ := exM_mem h1 _ ho
        unfold nextC at e
        split at e
        · cases h3 : c.effects.mapM (Effect.nextize is) with
          | error => rw [h3] at e; cases e
          | ok es =>
            rw [h3] at e; cases e
            obtain ⟨a, -, e⟩ := exM_mem h3 ef he
            cases a <;> cases e <;> rfl
        · cases e
  unfold nextCls at hq
  split at hq
  · rename_i h; cases hq; exact key _ _ h _ (List.mem_singleton.2 rfl) cl hc ef he
  · cases hq

/-- The last step of `aux`. -/
theorem fin {x : EM Sols} {w st st'} (h : x st = .ok (w, st')) : (x >>= fun r => pure (r.map (fixSols m))) st = .ok (w.map (fixSols m), st') := by
  rw [sbind h]; rfl

theorem liftE_ok {α} {x : Except String α} {a} (h : x = .ok a) (st : St) : (liftE x : EM α) st = .ok (a, st) := by
  subst h; rfl

end AuxAll
