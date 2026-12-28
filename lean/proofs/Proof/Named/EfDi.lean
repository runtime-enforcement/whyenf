import Spec.Tool
import Efc.ToSource
/-
  **From the program that the reader gives to the compiler's `Source` and back** (`toSource_di`): the loader works on `Source`,
  the statements are about `Draft.Program`. `toSource` gives nothing for what the tool does not support (a filter `t == c` that
  is no comparison, a `bool` column, a label, a float whose bits do not come back), and then the user gets a message. Whatever
  it gives, `di` gives back the program. (Alice's file.)
-/

namespace EfRead
open EnfflashVerified (Const)
open Draft Efc.EF.Src
open Efc.EF (Val Cmp)


/-! ## From `Source` to §3 (`di`, as in `check/ThmC.lean`, with the parser's constants) -/

/-- As in (c) (`check/genL2b.py`): an integer outside 64 bits is `0`; the reader refuses such literals. -/
def ofVal : Val → Const
  | .int i => .Int (if -2 ^ 63 ≤ i ∧ i < 2 ^ 63 then Int64.ofInt i else 0)
  | .bool b => .Bool b
  | .str s => .Str s
  | .float f => .Float f.toBits

def dt : TE → Term N
  | .var x => .var x
  | .lit d => .const (ofVal d)
  | .app f ts => .app f (ts.map dt)

def df : FE → Filter N
  | .bool true => .tt
  | .bool false => .ff
  | .lookup p ts => .pred p (ts.map dt)
  | .cmp l op r => .eq (.app (EnfflashVerified.opFn op) [dt l, dt r]) (.Int 1)
  | .and a b => .and (df a) (df b)
  | .or a b => .or (df a) (df b)
  | .not a => .not (df a)

def da : PA → GArg N
  | .var x => .var x
  | .lit d => .val (ofVal d)

def dg : GP → Atom N
  | .event p args => .pred p (args.map da)
  | .eqConst x d => .eq x (ofVal d)

def dk : List GP → EGuard N
  | [] => ⟨.eq "" (.Bool true), []⟩
  | γ :: γs => ⟨dg γ, γs.map dg⟩

def dc (c : EClause) : Clause N :=
  match c.patterns with
  | [] => .filter (df c.filter)
  | κ :: κs => .guarded ⟨dk κ, κs.map dk⟩ (some (df c.filter))

def dty : Efc.Ty → Draft.Ty
  | .int => .int | .str => .str | .float => .float

def dcol (c : String × Efc.Ty) : Col N := ⟨c.1, dty c.2⟩

/-- The name of an aggregation operator: a built-in's (`aggOps`), or the `tfun`'s. -/
def opName : Efc.Core.Operator → String
  | .builtin o => match o with
    | .sum => "SUM" | .avg => "AVG" | .med => "MED" | .cnt => "CNT" | .min => "MIN" | .max => "MAX" | .std => "STD"
  | .python f => f

def di : SrcItem → Item N
  | .table lagged p cols w a r => .table none lagged p (cols.map dcol) w (dc a) (r.map dc)
  | .let_ filter p cols c => .let_ none filter p (cols.map dcol) (dc c)
  | .agg p cols op ts gs rs c => .agg none p (cols.map dcol) (opName op) (ts.map dt) gs rs (dc c)
  | .rule cause p ts delay next c φ =>
      .rule none (if cause then .plus else .minus) p (ts.map dt) delay next (dc c) (df φ)
  | .sec fix => .sec (if fix then .fixpoint else .once)

/-! ## `toSource` gives back what `di` makes -/

theorem ofVal_toVal {c : Const} {v : Val} (h : toVal c = some v) : ofVal v = c := by
  cases c with
  | Int i =>
    simp only [toVal, Option.some.injEq] at h; subst h
    have h1 := Int64.le_toInt i
    have h2 := Int64.toInt_lt i
    simp only [ofVal]
    rw [if_pos ⟨by simpa using h1, by simpa using h2⟩]
    simp
  | Bool b => simp only [toVal, Option.some.injEq] at h; subst h; rfl
  | Str s => simp only [toVal, Option.some.injEq] at h; subst h; rfl
  | Float b =>
    simp only [toVal] at h
    split at h
    · next hb => simp only [Option.some.injEq] at h; subst h; simp only [ofVal, beq_iff_eq] at hb ⊢; rw [hb]
    · cases h

theorem mapM_some {α β : Type} {f : α → Option β} : ∀ {l : List α} {r : List β}, l.mapM f = some r →
    List.Forall₂ (fun a b => f a = some b) l r
  | [], r, h => by simp at h; subst h; exact .nil
  | a :: l, r, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, bind, pure,
      Option.some.injEq] at h
    obtain ⟨b, hb, bs, hbs, rfl⟩ := h
    exact .cons hb (mapM_some hbs)

theorem forall₂_map {α β : Type} {R : α → β → Prop} {g : β → α} (hR : ∀ a b, R a b → g b = a) :
    ∀ {l : List α} {r : List β}, List.Forall₂ R l r → r.map g = l
  | _, _, .nil => rfl
  | _, _, .cons h hs => by simp [hR _ _ h, forall₂_map hR hs]

mutual
theorem tTe_dt : ∀ (t : Term N) (u : TE), tTe t = some u → dt u = t
  | .var x, u, h => by simp only [tTe, Option.some.injEq] at h; subst h; simp [dt]
  | .const c, u, h => by
    simp only [tTe, Option.map_eq_some_iff] at h
    obtain ⟨v, hv, rfl⟩ := h; simp [dt, ofVal_toVal hv]
  | .app f ts, u, h => by
    simp only [tTe, Option.map_eq_some_iff] at h
    obtain ⟨us, hus, rfl⟩ := h; simp only [dt]; rw [tTes_dt ts us hus]
theorem tTes_dt : ∀ (ts : List (Term N)) (us : List TE), tTes ts = some us → us.map dt = ts
  | [], us, h => by simp only [tTes, Option.some.injEq] at h; subst h; rfl
  | t :: ts, us, h => by
    simp only [tTes, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, bind, pure,
      Option.some.injEq] at h
    obtain ⟨u, hu, us', hus', rfl⟩ := h
    simp [tTe_dt t u hu, tTes_dt ts us' hus']
end

theorem opOf_opFn {f : String} {op : Cmp} (h : opOf f = some op) : EnfflashVerified.opFn op = f := by
  unfold opOf at h; split at h <;> simp only [Option.some.injEq, reduceCtorEq] at h <;> subst h <;> rfl

theorem tFe_df : ∀ (φ : Filter N) (u : FE), tFe φ = some u → df u = φ
  | .tt, u, h => by simp only [tFe, Option.some.injEq] at h; subst h; rfl
  | .ff, u, h => by simp only [tFe, Option.some.injEq] at h; subst h; rfl
  | .pred p ts, u, h => by
    simp only [tFe, Option.map_eq_some_iff] at h
    obtain ⟨us, hus, rfl⟩ := h; simp only [df]; rw [tTes_dt ts us hus]
  | .eq t c, u, h => by
    simp only [tFe] at h
    unfold tEq at h
    split at h
    · next f l r k =>
      split at h
      · next hk =>
        have : k = 1 := by simpa using hk
        subst this
        simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, bind, pure,
          Option.some.injEq] at h
        obtain ⟨op, hop, a, ha, b, hb, rfl⟩ := h
        simp [df, opOf_opFn hop, tTe_dt l a ha, tTe_dt r b hb]
      · cases h
    · cases h
  | .and a b, u, h => by
    simp only [tFe, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, bind, pure,
      Option.some.injEq] at h
    obtain ⟨x, hx, y, hy, rfl⟩ := h; simp [df, tFe_df a x hx, tFe_df b y hy]
  | .or a b, u, h => by
    simp only [tFe, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, bind, pure,
      Option.some.injEq] at h
    obtain ⟨x, hx, y, hy, rfl⟩ := h; simp [df, tFe_df a x hx, tFe_df b y hy]
  | .not a, u, h => by
    simp only [tFe, Option.map_eq_some_iff] at h
    obtain ⟨x, hx, rfl⟩ := h; simp [df, tFe_df a x hx]

theorem tAt_dg {γ : Atom N} {g : GP} (h : tAt γ = some g) : dg g = γ := by
  cases γ with
  | pred p args =>
    simp only [tAt, Option.map_eq_some_iff] at h
    obtain ⟨args', has, rfl⟩ := h
    simp only [dg]
    rw [forall₂_map (g := da) (fun a b hab => by
      cases a with
      | var x => simp only [tGa, Option.some.injEq] at hab; subst hab; rfl
      | val c =>
        simp only [tGa, Option.map_eq_some_iff] at hab
        obtain ⟨v, hv, rfl⟩ := hab; simp [da, ofVal_toVal hv]) (mapM_some has)]
  | eq x c =>
    simp only [tAt, Option.map_eq_some_iff] at h
    obtain ⟨v, hv, rfl⟩ := h; simp [dg, ofVal_toVal hv]

theorem tK_dk {κ : EGuard N} {k : List GP} (h : tK κ = some k) : dk k = κ := by
  obtain ⟨γ, γs⟩ := κ
  simp only [tK, List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, bind, pure,
    Option.some.injEq] at h
  obtain ⟨g, hg, gs, hgs, rfl⟩ := h
  simp only [dk, tAt_dg hg]
  rw [forall₂_map (g := dg) (fun a b hab => tAt_dg hab) (mapM_some hgs)]

theorem tCl_dc {c : Clause N} {e : EClause} (h : tCl c = some e) : dc e = c := by
  cases c with
  | filter φ =>
    simp only [tCl, Option.map_eq_some_iff] at h
    obtain ⟨u, hu, rfl⟩ := h; simp [dc, tFe_df φ u hu]
  | guarded π φ =>
    cases φ with
    | none => cases h
    | some φ =>
      obtain ⟨κ, κs⟩ := π
      simp only [tCl, List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, bind, pure,
        Option.some.injEq] at h
      obtain ⟨ks, ⟨k, hk, ks', hks', rfl⟩, u, hu, rfl⟩ := h
      simp only [dc, tK_dk hk, tFe_df φ u hu]
      rw [forall₂_map (g := dk) (fun a b hab => tK_dk hab) (mapM_some hks')]

theorem tCol_dcol {c : Col N} {e : String × Efc.Ty} (h : tCol c = some e) : dcol e = c := by
  obtain ⟨x, t⟩ := c
  cases t <;> simp only [tCol, tTy, Option.map_some, Option.map_none, Option.some.injEq, reduceCtorEq] at h <;>
    subst h <;> rfl

theorem cols_dcol {cs : List (Col N)} {es : List (String × Efc.Ty)} (h : cs.mapM tCol = some es) :
    es.map dcol = cs :=
  forall₂_map (fun _ _ hab => tCol_dcol hab) (mapM_some h)

theorem opName_tOp (ω : String) : opName (tOp ω) = ω := by
  unfold tOp; split <;> rfl

theorem tIt_di {d : Item N} {e : SrcItem} (h : tIt d = some e) : di e = d := by
  cases d with
  | table ℓ lagged p cols w a r =>
    cases ℓ with
    | some _ => cases h
    | none =>
      simp only [tIt, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, bind, pure,
        Option.some.injEq] at h
      obtain ⟨cs, hcs, a', ha, r', hr, rfl⟩ := h
      simp only [di, cols_dcol hcs, tCl_dc ha]
      cases r with
      | none => simp only [tOptCl, Option.some.injEq] at hr; subst hr; rfl
      | some c =>
        simp only [tOptCl, Option.map_eq_some_iff] at hr
        obtain ⟨c', hc, rfl⟩ := hr
        simp [tCl_dc hc]
  | let_ ℓ filter p cols c =>
    cases ℓ with
    | some _ => cases h
    | none =>
      simp only [tIt, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, bind, pure,
        Option.some.injEq] at h
      obtain ⟨cs, hcs, c', hc, rfl⟩ := h
      simp only [di, cols_dcol hcs, tCl_dc hc]
  | agg ℓ p cols ω ts gs rs c =>
    cases ℓ with
    | some _ => cases h
    | none =>
      simp only [tIt, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, bind, pure,
        Option.some.injEq] at h
      obtain ⟨cs, hcs, us, hus, c', hc, rfl⟩ := h
      simp only [di, cols_dcol hcs, tCl_dc hc, tTes_dt ts us hus, opName_tOp]
  | rule ℓ sign p ts delay next c φ =>
    cases ℓ with
    | some _ => cases h
    | none =>
      simp only [tIt, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, bind, pure,
        Option.some.injEq] at h
      obtain ⟨us, hus, c', hc, u, hu, rfl⟩ := h
      simp only [di, tCl_dc hc, tTes_dt ts us hus, tFe_df φ u hu]
      cases sign <;> rfl
  | sec k => simp only [tIt, Option.some.injEq] at h; subst h; cases k <;> rfl

theorem tTy_dty {t : Draft.Ty} {u : Efc.Ty} (h : tTy t = some u) : dty u = t := by
  cases t <;> simp only [tTy, Option.some.injEq, reduceCtorEq] at h <;> subst h <;> rfl

theorem tys_dty {ts : List Draft.Ty} {us : List Efc.Ty} (h : ts.mapM tTy = some us) : us.map dty = ts :=
  forall₂_map (fun _ _ hab => tTy_dty hab) (mapM_some h)

/-- **`toSource` loses nothing**: the items of the program are `di` of the items it gives, and the events (with the
    types of their arguments), the functions (with the types of their arguments and result) and the stable functions
    are the same. -/
theorem toSource_di {P : Program N} {s : Source} (h : toSource P = some s) :
    s.items.map di = P.items ∧ s.events.map (fun e => (e.1, e.2.map dty)) = P.evdecls ∧
    s.funs.map (fun f => (f.1, f.2.1.map dty, dty f.2.2)) = P.funs.map (fun f => (f.1, f.2.1.map (·.ty), f.2.2.1)) ∧
    s.stable = (P.funs.filter (·.2.2.2)).map (·.1) := by
  simp only [toSource, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, bind, pure,
    Option.some.injEq] at h
  obtain ⟨events, hev, funs, hfu, items, hitems, rfl⟩ := h
  refine ⟨forall₂_map (fun _ _ hab => tIt_di hab) (mapM_some hitems), ?_, ?_, rfl⟩
  · refine forall₂_map (fun a b hab => ?_) (mapM_some hev)
    obtain ⟨p, tys⟩ := a
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, bind, pure, Option.some.injEq] at hab
    obtain ⟨us, hus, rfl⟩ := hab
    simp [tys_dty hus]
  · have := mapM_some hfu
    clear hfu hev hitems
    generalize P.funs = fs at this ⊢
    induction this with
    | nil => rfl
    | @cons a b l r hab _ ih =>
      obtain ⟨f, cols, rt, st⟩ := a
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, bind, pure,
        Option.some.injEq] at hab
      obtain ⟨us, hus, u, hu, rfl⟩ := hab
      simp only [List.map_cons, ih, List.cons.injEq, and_true]
      have h1 : us.map dty = cols.map (·.ty) := by
        have h2 := mapM_some hus
        clear hus
        induction h2 with
        | nil => rfl
        | cons hab _ ih => simp [ih, tTy_dty hab]
      simp [h1, tTy_dty hu]

end EfRead
