/-
  C1, fourth step: what `Load.clause` gives, lifted to the engine (`Spec/Lift.lean`), means
  what its `.ef` clause means, with the numbers of the final state of the loader (`Agree`)
  and the arguments of each relation in the order of its columns (`feC`).
-/
import Proof.Compiler.Load
import Proof.Compiler.Guards
import Proof.Basics
import Proof.Meaning

namespace EnfflashVerified
open Draft (Vocabulary Program Item Clause Interpretation Tables REv Eval Interp rows window Col Sign SecKind DKind Term Atom Filter Val EGuard EGuards GArg Label Formula Str
  WorkingSet evalList? Enforcer DB DBOf InDB shown Event repeatUntilUnchanged)
open EnfflashVerified.EfNew (Trace Seq runA proLoop proRange iter)
open Efc Aeneas Aeneas.Std enfflash_core enfflash_core.eval EnfflashCore LoadProof

variable {V : Type} [Vals V]

variable {S : Sem V}

/-- The names of `M` are the numbers of the state `sf`. -/
structure Agree (M : EFNames V) (sf : Load.St) : Prop where
  rel : ∀ n p, sf.numbers.find n = some p → u32 p = some (M.rel n)
  var : ∀ x k, sf.vars.find x = some k → u32 k = some (M.var x)
  fn : ∀ f i, sf.calls.findIdx? (· == f) = some i → u32 i = some (M.fn f)
  cmp : ∀ op p, CmpIs sf op p → u32 p = some (M.cmp op)
  val : ∀ c, M.val c = Vals.of c

/-- The arguments in the order of the columns `o`. -/
def ordFn {α : Type} [Inhabited α] (o : Option (List Nat)) (args : List α) : List α :=
  match o with
  | none => args
  | some order => (List.range args.length).map fun j => args[order.idxOf j]!

theorem OrdList.eq {α : Type} [Inhabited α] {o : Option (List Nat)} {args out : List α}
    (h : OrdList o args out) : out = ordFn o args := by
  cases o with
  | none => exact h
  | some order => exact h.2.2

variable (M : EFNames V)

/-- The meaning of a filter whose lookups give their arguments in the order of the columns
    of their relations (`ord`). -/
def feC (ord : AMap (List Nat)) : EF.FE → UFormula S.voc
  | .bool true => .top
  | .bool false => UFormula.bot
  | .lookup n ts => .pred (M.rel n) (teTs M (ordFn (ord.find n) ts))
  | .cmp l op r => .pred (M.cmp op) [teT M l, teT M r]
  | .and a b => .and (feC ord a) (feC ord b)
  | .or a b => UFormula.or (feC ord a) (feC ord b)
  | .not a => .neg (feC ord a)

variable {M} {sf : Load.St} (hA : Agree M sf)
include hA

mutual
theorem lift_term : ∀ {e : EF.TE} {ct : Core.Term} {et : eval.Term V}, TermIs sf e ct →
    liftTerm ct = some et → Term.abs S et = teT M e
  | .var x, .var k, et, h, hl => by
    simp only [liftTerm, Option.map_eq_map, Option.map_eq_some_iff] at hl
    obtain ⟨y, hy, rfl⟩ := hl
    rw [hA.var x k h] at hy; cases hy; rfl
  | .lit v, .const w, et, h, hl => by
    simp only [liftTerm, Option.some.injEq] at hl; subst hl
    simp only [TermIs] at h; subst h
    simp [Term.abs, teT, hA.val]
  | .app f es, .app i cts, et, h, hl => by
    obtain ⟨hi, hts⟩ := h
    simp only [liftTerm, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hl
    obtain ⟨g, hg, ts, hts', rfl⟩ := hl
    rw [hA.fn f i hi] at hg; cases hg
    simp only [Term.abs, teT, lift_terms hts hts']
  | .var _, .const _, _, h, _ | .var _, .app .., _, h, _ | .lit _, .var _, _, h, _
  | .lit _, .app .., _, h, _ | .app .., .var _, _, h, _ | .app .., .const _, _, h, _ => h.elim

theorem lift_terms : ∀ {es : List EF.TE} {cts : List Core.Term} {ets : eval.Terms V},
    TermIs.TermsIs sf es cts → liftTerms cts = some ets → Terms.abs S ets = teTs M es
  | [], [], ets, _, hl => by
    simp only [liftTerms, Option.some.injEq] at hl; subst hl; rfl
  | e :: es, ct :: cts, ets, ⟨h1, h2⟩, hl => by
    simp only [liftTerms, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hl
    obtain ⟨a, ha, bs, hbs, rfl⟩ := hl
    simp only [Terms.abs, teTs, lift_term h1 ha, lift_terms h2 hbs]
  | [], _ :: _, _, h, _ | _ :: _, [], _, h, _ => h.elim
end

/-- **A filter of the loader, lifted, is its `.ef` filter.** -/
theorem lift_filter {ord : AMap (List Nat)} : ∀ (e : EF.FE) {cf : Core.Filter} {ef : eval.Filter V},
    FilterIs sf ord e cf → liftFilter cf = some ef → Mean.filterF (Filter.abs S ef) = feC M ord e
  | .bool b, cf, ef, h, hl => by
    cases b <;> cases cf <;> first | exact h.elim | skip
    · simp only [liftFilter, Option.some.injEq] at hl; subst hl; rfl
    · simp only [liftFilter, Option.some.injEq] at hl; subst hl; rfl
  | .lookup n args, cf, ef, h, hl => by
    cases cf <;> first | exact h.elim | skip
    rename_i p cts
    obtain ⟨hn, out, ho, hts⟩ := h
    simp only [liftFilter, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hl
    obtain ⟨q, hq, ts, hts', rfl⟩ := hl
    rw [hA.rel n p hn] at hq; cases hq
    simp only [Filter.abs, Mean.filterF, feC, lift_terms hA hts hts', OrdList.eq ho]
  | .cmp l op r, cf, ef, h, hl => by
    cases cf <;> first | exact h.elim | skip
    rename_i p cts
    rcases cts with _ | ⟨cl, _ | ⟨cr, _ | ⟨_, _⟩⟩⟩ <;> first | exact h.elim | skip
    obtain ⟨hc, h1, h2⟩ := h
    simp only [liftFilter, liftTerms, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hl
    obtain ⟨q, hq, ts, ⟨a, ha, cs, ⟨b, hb, bs, hbs, rfl⟩, rfl⟩, rfl⟩ := hl
    subst hbs
    rw [hA.cmp op p hc] at hq; cases hq
    simp only [Filter.abs, Terms.abs, Mean.filterF, feC, lift_term hA h1 ha, lift_term hA h2 hb]
  | .and a b, cf, ef, h, hl => by
    cases cf <;> first | exact h.elim | skip
    obtain ⟨h1, h2⟩ := h
    simp only [liftFilter, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hl
    obtain ⟨x, hx, y, hy, rfl⟩ := hl
    simp only [Filter.abs, Mean.filterF, feC, lift_filter a h1 hx, lift_filter b h2 hy]
  | .or a b, cf, ef, h, hl => by
    cases cf <;> first | exact h.elim | skip
    obtain ⟨h1, h2⟩ := h
    simp only [liftFilter, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hl
    obtain ⟨x, hx, y, hy, rfl⟩ := hl
    simp only [Filter.abs, Mean.filterF, feC, lift_filter a h1 hx, lift_filter b h2 hy]; rfl
  | .not a, cf, ef, h, hl => by
    cases cf <;> first | exact h.elim | skip
    simp only [liftFilter, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hl
    obtain ⟨x, hx, rfl⟩ := hl
    simp only [Filter.abs, Mean.filterF, feC, lift_filter a h hx]

omit hA in
mutual
theorem termIs_vars : ∀ {e : EF.TE} {ct : Core.Term}, TermIs sf e ct →
    ∀ n ∈ Efc.Check.termVars ct, ∃ x, sf.vars.find x = some n
  | .var x, .var k, h, n, hn => by
    simp only [Efc.Check.termVars, List.mem_singleton] at hn; subst hn; exact ⟨x, h⟩
  | .lit _, .const _, _, n, hn => by simp [Efc.Check.termVars] at hn
  | .app _ es, .app _ cts, ⟨_, h⟩, n, hn => by
    simp only [Efc.Check.termVars] at hn; exact termsIs_vars h n hn
  | .var _, .const _, h, _, _ | .var _, .app .., h, _, _ | .lit _, .var _, h, _, _
  | .lit _, .app .., h, _, _ | .app .., .var _, h, _, _ | .app .., .const _, h, _, _ => h.elim

theorem termsIs_vars : ∀ {es : List EF.TE} {cts : List Core.Term}, TermIs.TermsIs sf es cts →
    ∀ n ∈ Efc.Check.termsVars cts, ∃ x, sf.vars.find x = some n
  | [], [], _, n, hn => by simp [Efc.Check.termsVars] at hn
  | _ :: _, ct :: cts, ⟨h1, h2⟩, n, hn => by
    simp only [Efc.Check.termsVars, List.mem_append] at hn
    rcases hn with hn | hn
    · exact termIs_vars h1 n hn
    · exact termsIs_vars h2 n hn
  | [], _ :: _, h, _, _ | _ :: _, [], h, _, _ => h.elim
end

omit hA in
theorem filterIs_vars {ord : AMap (List Nat)} : ∀ (e : EF.FE) {cf : Core.Filter}, FilterIs sf ord e cf →
    ∀ n ∈ Efc.Check.filterVars cf, ∃ x, sf.vars.find x = some n
  | .bool b, cf, h, n, hn => by
    cases b <;> cases cf <;> first | exact h.elim | simp [Efc.Check.filterVars] at hn
  | .lookup _ _, cf, h, n, hn => by
    cases cf <;> first | exact h.elim | skip
    obtain ⟨_, _, _, hts⟩ := h
    exact termsIs_vars hts n hn
  | .cmp l op r, cf, h, n, hn => by
    cases cf <;> first | exact h.elim | skip
    rename_i p cts
    rcases cts with _ | ⟨cl, _ | ⟨cr, _ | ⟨_, _⟩⟩⟩ <;> first | exact h.elim | skip
    obtain ⟨_, h1, h2⟩ := h
    simp only [Efc.Check.filterVars, Efc.Check.termsVars, List.append_nil, List.mem_append] at hn
    rcases hn with hn | hn
    · exact termIs_vars h1 n hn
    · exact termIs_vars h2 n hn
  | .and a b, cf, h, n, hn | .or a b, cf, h, n, hn => by
    cases cf <;> first | exact h.elim | skip
    obtain ⟨h1, h2⟩ := h
    simp only [Efc.Check.filterVars, List.mem_append] at hn
    rcases hn with hn | hn
    · exact filterIs_vars a h1 n hn
    · exact filterIs_vars b h2 n hn
  | .not a, cf, h, n, hn => by
    cases cf <;> first | exact h.elim | skip
    exact filterIs_vars a h n hn

/-! ### Guards: a pattern that holds gives values to its wildcards -/

/-- A pattern holds, with its arguments in the order of the columns. -/
def GPHoldsC (ord : AMap (List Nat)) (σ : Draft.Str S.voc) (v : (S.voc.𝕍 → S.voc.𝔻)) (i : ℕ) : EF.GP → Prop
  | .event ep => ∃ ev ∈ σ.D i, ev.1 = M.rel ep.name ∧
      List.Forall₂ (PAMatch M v) (ordFn (ord.find ep.name) ep.args) ev.2
  | .eqConst x c => v (M.var x) = M.val c

/-- `w` is `v` below `hi`. -/
def Below (hi : Nat) (v w : (S.voc.𝕍 → S.voc.𝔻)) : Prop := ∀ y : U32, y.val < hi → w y = v y

/-- `v'` is `v` outside `[lo, hi)`. -/
def Off (lo hi : Nat) (v v' : (S.voc.𝕍 → S.voc.𝔻)) : Prop := ∀ y : U32, y.val < lo ∨ hi ≤ y.val → v' y = v y

omit hA in
theorem Below.mono {hi hi' : Nat} {v w : (S.voc.𝕍 → S.voc.𝔻)} (h : Below hi v w) (hh : hi' ≤ hi) : Below hi' v w :=
  fun y hy => h y (Nat.lt_of_lt_of_le hy hh)

omit hA in
theorem u32_of_lt {k : Nat} (h : k < 2 ^ 32) : ∃ y : U32, u32 k = some y ∧ y.val = k := by
  refine ⟨UScalar.ofNatCore k h, ?_, UScalar.ofNatCore_val_eq _⟩
  unfold u32; rw [dif_pos h]

omit hA in
theorem liftArg_var {k : Nat} {la : eval.Arg V} (h : liftArg (.var k) = some la) :
    ∃ y, u32 k = some y ∧ la = .Var y := by
  simp only [liftArg, Option.map_eq_map, Option.map_eq_some_iff] at h
  obtain ⟨y, hy, rfl⟩ := h
  exact ⟨y, hy, rfl⟩

/-- **Arguments.** If the `.ef` arguments match `ds` under `v`, a valuation `v'` that is `v`
    outside the numbers of the wildcards makes the arguments of the loader `ds`, and so does
    any valuation that is `v'` below `hi`. -/
theorem args_sem {v v0 : (S.voc.𝕍 → S.voc.𝔻)} {L : Nat} (hn : ∀ x k, sf.vars.find x = some k → k < L)
    (hv : ∀ y : U32, y.val < L → v y = v0 y) :
    ∀ {lo hi : Nat} {pas : List EF.PA} {cargs : List Core.Arg} {ds : List V}, L ≤ lo → hi ≤ 2 ^ 32 →
      ArgsIs sf lo hi pas cargs → List.Forall₂ (PAMatch M v0) pas ds →
      ∃ v', Off lo hi v v' ∧ ∀ w, Below hi v' w → ∀ las : List (eval.Arg V),
        List.Forall₂ (fun a b => liftArg a = some b) cargs las →
        List.Forall₂ (fun la d => argVal (fun y => some (w y)) la = some d) las ds
  | lo, hi, [], [], [], _, _, _, _ =>
    ⟨v, fun _ _ => rfl, fun w _ las hl => by cases hl; exact .nil⟩
  | lo, hi, a :: pas, c :: cs, d :: ds, hL, hhi, ⟨mid, h1, h2, ha, has⟩, .cons hd hds => by
    obtain ⟨v1, hoff1, hP1⟩ := args_sem hn hv hL (Nat.le_trans h2 hhi) has hds
    have hoff1' : Off lo hi v v1 := fun y hy => hoff1 y (hy.imp_right (Nat.le_trans h2))
    cases a <;> cases c <;> simp only [ArgIs] at ha
    · -- a variable
      rename_i x k
      refine ⟨v1, hoff1', fun w hw las hl => ?_⟩
      cases hl with
      | cons hla hl' =>
        rename_i la las'
        obtain ⟨y, hy, rfl⟩ := liftArg_var hla
        rw [hA.var x k ha] at hy; cases hy
        have hk := hn x k ha
        have hyv := (u32_some (hA.var x k ha)).1
        refine .cons ?_ (hP1 w (hw.mono h2) las' hl')
        simp only [argVal]
        rw [hw (M.var x) (by omega), hoff1 (M.var x) (.inl (by omega)), hv (M.var x) (by omega)]
        exact congrArg some hd
    · -- a constant
      rename_i c w0
      subst ha
      refine ⟨v1, hoff1', fun w hw las hl => ?_⟩
      cases hl with
      | cons hla hl' =>
        rename_i la las'
        simp only [liftArg, Option.some.injEq] at hla; subst hla
        refine .cons ?_ (hP1 w (hw.mono h2) las' hl')
        simp only [PAMatch] at hd
        simp [argVal, hd, hA.val]
    · -- a wildcard
      rename_i k
      obtain ⟨y0, hy0, hy0v⟩ := u32_of_lt (Nat.lt_of_lt_of_le ha.2 hhi)
      refine ⟨Function.update v1 y0 d, fun y hy => ?_, fun w hw las hl => ?_⟩
      · have : y ≠ y0 := by rintro rfl; omega
        rw [Function.update_of_ne this]; exact hoff1' y hy
      · cases hl with
        | cons hla hl' =>
          rename_i la las'
          obtain ⟨y, hy, rfl⟩ := liftArg_var hla
          rw [hy0] at hy; cases hy
          refine .cons ?_ (hP1 w (fun y hy => ?_) las' hl')
          · simp only [argVal]; rw [hw y0 (by omega), Function.update_self]
          · have : y ≠ y0 := by rintro rfl; omega
            rw [hw _ (by omega), Function.update_of_ne this]

omit hA in
theorem map_argVal {w : (S.voc.𝕍 → S.voc.𝔻)} : ∀ {las : List (eval.Arg V)} {ds : List V},
    List.Forall₂ (fun la d => argVal (fun y => some (w y)) la = some d) las ds →
      ((las.map (Arg.abs S)).map GArg.term).map (Term.eval S.voc w) = ds
  | [], [], _ => rfl
  | la :: las, d :: ds, .cons h hs => by
    simp only [List.map_cons, map_argVal hs]
    cases la <;> simp_all [Arg.abs, GArg.term, Term.eval, argVal]

/-- **Atoms.** -/
theorem atom_sem {σ : Draft.Str S.voc} {i : ℕ} {v v0 : (S.voc.𝕍 → S.voc.𝔻)} {L : Nat}
    (hn : ∀ x k, sf.vars.find x = some k → k < L) (hv : ∀ y : U32, y.val < L → v y = v0 y)
    {ord : AMap (List Nat)} {lo hi : Nat} {g : EF.GP} {ca : Core.Atom} (hL : L ≤ lo) (hhi : hi ≤ 2 ^ 32)
    (hlh : lo ≤ hi) (ha : AtomIs sf ord lo hi g ca) (hg : GPHoldsC (M := M) ord σ v0 i g) :
    ∃ v', Off lo hi v v' ∧ ∀ w, Below hi v' w → ∀ la, liftAtom ca = some la →
      (Mean.atomF (Atom.abs S la)).sat σ w i := by
  cases g <;> cases ca <;> simp only [AtomIs] at ha
  · -- an event
    rename_i ep p cargs
    obtain ⟨hnum, out, ho, hargs⟩ := ha
    obtain ⟨ev, hev, he, hm⟩ := hg
    rw [← OrdList.eq ho] at hm
    obtain ⟨v', hoff, hP⟩ := args_sem hA hn hv hL hhi hargs hm
    refine ⟨v', hoff, fun w hw la hla => ?_⟩
    simp only [liftAtom, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hla
    obtain ⟨q, hq, las, hlas, rfl⟩ := hla
    rw [hA.rel _ _ hnum] at hq; cases hq
    have hF := hP w hw las.val (liftList_some hlas)
    simp only [Atom.abs, Mean.atomF, Draft.Formula.sat]
    rw [map_argVal hF, ← he]; exact hev
  · -- a constant
    rename_i x c k c'
    obtain ⟨hx, rfl⟩ := ha
    refine ⟨v, fun _ _ => rfl, fun w hw la hla => ?_⟩
    simp only [liftAtom, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hla
    obtain ⟨y, hy, rfl⟩ := hla
    rw [hA.var x k hx] at hy; cases hy
    have hk := hn x k hx
    have hyv := (u32_some (hA.var x k hx)).1
    simp only [Atom.abs, Mean.atomF, Draft.Formula.sat, Term.eval]
    rw [hw _ (by omega), hv _ (by omega)]
    simp only [GPHoldsC] at hg; rw [hg, hA.val]; rfl

/-- **Conjunctions of guards.** -/
theorem conj_sem {σ : Draft.Str S.voc} {i : ℕ} {v0 : (S.voc.𝕍 → S.voc.𝔻)} {L : Nat}
    (hn : ∀ x k, sf.vars.find x = some k → k < L) {ord : AMap (List Nat)} :
    ∀ {v : (S.voc.𝕍 → S.voc.𝔻)} {lo hi : Nat} {gs : List EF.GP} {cas : List Core.Atom},
      (∀ y : U32, y.val < L → v y = v0 y) → L ≤ lo → hi ≤ 2 ^ 32 → ConjIs sf ord lo hi gs cas →
      (∀ g ∈ gs, GPHoldsC (M := M) ord σ v0 i g) →
      ∃ v', Off lo hi v v' ∧ ∀ w, Below hi v' w → ∀ las : List (eval.Atom V),
        List.Forall₂ (fun a b => liftAtom a = some b) cas las →
        ∀ la ∈ las, (Mean.atomF (Atom.abs S la)).sat σ w i
  | v, lo, hi, [], [], _, _, _, _, _ =>
    ⟨v, fun _ _ => rfl, fun w _ las hl la hla => by cases hl; cases hla⟩
  | v, lo, hi, g :: gs, a :: cas, hv, hL, hhi, ⟨mid, h1, h2, ha, hc⟩, hg => by
    obtain ⟨v1, hoff1, hP1⟩ := conj_sem hn hv hL (Nat.le_trans h2 hhi) hc
      (fun g' hg' => hg g' (.tail _ hg'))
    have hv1 : ∀ y : U32, y.val < L → v1 y = v0 y := fun y hy => by
      rw [hoff1 y (.inl (by omega)), hv y hy]
    obtain ⟨v', hoff', hP'⟩ := atom_sem hA hn hv1 (Nat.le_trans hL h1) hhi h2 ha (hg g (.head _))
    refine ⟨v', fun y hy => ?_, fun w hw las hl la hla => ?_⟩
    · rw [hoff' y (hy.imp (fun h => by omega) id), hoff1 y (hy.imp id (fun h => by omega))]
    · cases hl with
      | cons hb hl' =>
        rename_i b las'
        have hw1 : Below mid v1 w := fun y hy => by
          rw [hw y (by omega), hoff' y (.inl hy)]
        rcases List.mem_cons.1 hla with rfl | hla
        · exact hP' w hw _ hb
        · exact hP1 w hw1 las' hl' la hla
  | _, _, _, [], _ :: _, _, _, _, h, _ | _, _, _, _ :: _, [], _, _, _, h, _ => h.elim

/-- An `.ef` clause holds, with the arguments of patterns and lookups in column order. -/
def EHoldsC (ord : AMap (List Nat)) (σ : Draft.Str S.voc) (v : (S.voc.𝕍 → S.voc.𝔻)) (i : ℕ) (c : EF.EClause) :
    Prop :=
  (c.patterns = [] ∨ ∃ g ∈ c.patterns, ∀ p ∈ g, GPHoldsC (M := M) ord σ v i p) ∧
    (feC (S := S) M ord c.filter).sat σ v i

omit hA in
theorem conjsIs_mem {ord : AMap (List Nat)} : ∀ {ks : List (List EF.GP)} {gs : List (List Core.Atom)},
    ConjsIs sf ord ks gs → ∀ g ∈ ks, ∃ cas ∈ gs, ∃ lo hi, ConjIs sf ord lo hi g cas ∧ sf.fresh ≤ lo ∧
      hi < 2 ^ 32
  | [], [], _, g, hg => by cases hg
  | k :: ks, c :: gs, ⟨h1, h2⟩, g, hg => by
    rcases List.mem_cons.1 hg with rfl | hg
    · obtain ⟨lo, hi, h⟩ := h1; exact ⟨c, .head _, lo, hi, h⟩
    · obtain ⟨cas, hc, r⟩ := conjsIs_mem h2 g hg; exact ⟨cas, .tail _ hc, r⟩
  | [], _ :: _, h, _, _ | _ :: _, [], h, _, _ => h.elim

omit hA in
theorem conjsIs_nil {ord : AMap (List Nat)} {gs : List (List Core.Atom)} (h : ConjsIs sf ord [] gs) :
    gs = [] := by
  cases gs; rfl; exact h.elim

omit hA in
theorem conjIs_ne {ord : AMap (List Nat)} {lo hi : Nat} {g : List EF.GP} {cas : List Core.Atom}
    (h : ConjIs sf ord lo hi g cas) (hg : g ≠ []) : cas ≠ [] := by
  rintro rfl; cases g; exact hg rfl; exact h.elim

/-- **A clause of the loader holds when its `.ef` clause does.** For the clause `c'` that
    the loader takes (its binding lookups moved into guards), with `ks` its non-empty
    conjunctions, what `clause_is` says of the loader's clause `cc` gives: if `c'` holds under
    `v`, the lifted `cc` holds under a valuation that is `v` below the wildcard numbers. -/
theorem clause_sem {σ : Draft.Str S.voc} {i : ℕ} {v : (S.voc.𝕍 → S.voc.𝔻)} (hok : Ok sf)
    {ord : AMap (List Nat)} {c' : EF.EClause} {cc : Core.Clause} {ec : eval.Clause V}
    (hks : let ks := c'.patterns.filter (!·.isEmpty); ks = [] ∨ ks.length = c'.patterns.length)
    (hg : ConjsIs sf ord (c'.patterns.filter (!·.isEmpty)) cc.guards)
    (hf : FilterIs sf ord c'.filter cc.filter) (hl : liftClause cc = some ec)
    (hs : EHoldsC (M := M) ord σ v i c') :
    ∃ v', (∀ y : U32, y.val < sf.fresh → v' y = v y) ∧ (Mean.clauseF (clauseBack S ec)).sat σ v' i := by
  simp only [liftClause, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at hl
  obtain ⟨G, hG, ef, hef, rfl⟩ := hl
  have hfeq := lift_filter (S := S) hA c'.filter hf hef
  have hnamed : ∀ x k, sf.vars.find x = some k → k < sf.fresh := fun x k h =>
    Nat.lt_trans (hok.vars x k h) hok.apart
  -- the filter holds under any valuation that is `v` below the wildcards
  have hfil : ∀ w : (S.voc.𝕍 → S.voc.𝔻), (∀ y : U32, y.val < sf.fresh → w y = v y) →
      (Mean.filterF (Filter.abs S ef)).sat σ w i := by
    intro w hw
    rw [Draft.Formula.sat_congr _ σ w v i (fun x hx => ?_), hfeq]
    · exact hs.2
    · obtain ⟨n, hn, hx⟩ := filter_vars (S := S) hef x (Mean.fv_filterF _ ▸ hx)
      obtain ⟨y, hy⟩ := filterIs_vars c'.filter hf n hn
      have := (u32_some hx).1
      exact hw x (by rw [this]; exact hnamed y n hy)
  by_cases hk : c'.patterns.filter (!·.isEmpty) = []
  · -- no guards
    rw [hk] at hg
    have hgn := conjsIs_nil hg
    refine ⟨v, fun _ _ => rfl, ?_⟩
    unfold clauseBack
    rw [show G.val = [] from by
      rcases hG' : G.val with _ | ⟨a, l⟩
      · rfl
      · have := liftList_some hG; rw [hgn, hG'] at this; cases this]
    exact hfil v (fun _ _ => rfl)
  · have hlen := hks.resolve_left hk
    have hall : c'.patterns.filter (!·.isEmpty) = c'.patterns :=
      List.filter_eq_self.2 (by
        have := List.length_filter_eq_length_iff.1 hlen; exact this)
    obtain ⟨hgs, -⟩ := hs
    rcases hgs with hnil | ⟨g, hgm, hgh⟩
    · exact absurd (by rw [hall, hnil]) hk
    have hg' : g ∈ c'.patterns.filter (!·.isEmpty) := by rw [hall]; exact hgm
    have hgne : g ≠ [] := by
      have := (List.mem_filter.1 hg').2
      simpa using this
    obtain ⟨cas, hcas, lo, hi, hci, hlo, hhi⟩ := conjsIs_mem hg g hg'
    obtain ⟨v', hoff, hP⟩ := conj_sem hA hnamed (v0 := v) (σ := σ) (i := i) (fun _ _ => rfl) hlo
      (Nat.le_of_lt hhi) hci hgh
    have hagree : ∀ y : U32, y.val < sf.fresh → v' y = v y := fun y hy =>
      hoff y (.inl (Nat.lt_of_lt_of_le hy hlo))
    refine ⟨v', hagree, ?_⟩
    obtain ⟨G', hG'm, hG'⟩ := f2_left (liftList_some hG) cas hcas
    have hcasne := conjIs_ne hci hgne
    have hG'v := liftList_some hG'
    have hconj : ∀ γ ∈ G'.val.map (Atom.abs S), (Mean.atomF γ).sat σ v' i := by
      intro γ hγ
      obtain ⟨la, hla, rfl⟩ := List.mem_map.1 hγ
      exact hP v' (fun _ _ => rfl) G'.val hG'v la hla
    have hG'ne : G'.val ≠ [] := by
      intro h; rw [h] at hG'v; cases cas; exact hcasne rfl; cases hG'v
    unfold clauseBack
    split
    · rename_i heq
      have : nlist (.pred 0#u32 []) (G'.val.map (Atom.abs S)) ∈ ([] : List _) := by
        rw [← heq]; exact List.mem_map.2 ⟨G', hG'm, rfl⟩
      cases this
    · rename_i k ks heq
      simp only [Mean.clauseF, Draft.Formula.sat, Mean.optF]
      refine ⟨?_, hfil v' hagree⟩
      rw [Mean.disjF_sat]
      refine ⟨Mean.conjF (nlist (.pred 0#u32 []) (G'.val.map (Atom.abs S))).toList, ?_, ?_⟩
      · simp only [Draft.NList.toList, List.mem_map]
        refine ⟨nlist (.pred 0#u32 []) (G'.val.map (Atom.abs S)), ?_, rfl⟩
        have : nlist (.pred 0#u32 []) (G'.val.map (Atom.abs S)) ∈ k :: ks := by
          rw [← heq]; exact List.mem_map.2 ⟨G', hG'm, rfl⟩
        exact this
      · rw [Mean.conjF_sat]
        intro γ hγ
        apply hconj
        revert hγ
        rcases hv : G'.val.map (Atom.abs S) with _ | ⟨a, l⟩
        · exact absurd (List.map_eq_nil_iff.1 hv) hG'ne
        · intro hγ; simpa [nlist, Draft.NList.toList] using hγ

end EnfflashVerified
