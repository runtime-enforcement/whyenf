/-
  The names of the program (`mkNames`): the loader's numbers, and numbers above them for the
  names it does not know (the dropped aliases, variables of clauses that it does not load, fresh
  variables). They agree with the loader (`mkNames_agree`), distinct names get distinct numbers
  (`mkNames_namesInj`, `mkNames_rel_unique`), the fresh variables have numbers of their own
  (`mkNames_fresh`), and the column order of a relation number is that of its name (`ordE_rel`).
-/
import Proof.Compiler.Unord
import Proof.Compiler.MkNames
namespace EnfflashVerified
open Draft (Vocabulary Program Item Clause Interpretation Tables REv Eval Interp rows window Col Sign SecKind DKind Term Atom Filter Val EGuard EGuards GArg Label Formula Str
  WorkingSet evalList? Enforcer DB DBOf InDB shown Event repeatUntilUnchanged)
open EnfflashVerified.EfNew (Trace Seq runA proLoop proRange iter)
open Efc LoadProof Aeneas.Std

variable {V : Type} [Vals V]

section
variable {sf : Load.St} (hok : Ok sf) {off : String → ℕ} {Xs : List String} {fnOff : String → ℕ}
include hok


theorem mkNames_namesInj (hvs : sf.nvars + Xs.length < sf.fresh) {N0 : List String}
    (hN0 : ∀ x ∈ N0, (sf.vars.find x).isSome ∨ x ∈ Xs) : NamesInj (mkNames (V := V) sf off Xs fnOff) N0 :=
  fun x hx y _ e => by
    by_contra hne
    exact mkNames_var_unique (V := V) (off := off) hok hvs (hN0 x hx) (Ne.symm hne) e.symm

/-- **The fresh variables below `B` have numbers of their own**, if each is the loader's or listed. -/
theorem mkNames_fresh (hvs : sf.nvars + Xs.length < sf.fresh) {B : ℕ}
    (hB : ∀ k < B, (sf.vars.find (fname k)).isSome ∨ fname k ∈ Xs) : FreshOk (mkNames (V := V) sf off Xs fnOff) B :=
  ⟨fun k hk s hne => mkNames_var_unique (V := V) (off := off) hok hvs (hB k hk) hne⟩

end

/-- The column order of the relation numbered `e`: that of its name in the loader. -/
def ordE (sf : Load.St) (e : U32) : Option (List Nat) :=
  if h : e.val < sf.names.size then sf.orders.find sf.names[e.val] else none

theorem ordE_rel {sf : Load.St} (hok : Ok sf) {off : String → ℕ} {Xs : List String}
    (hoff : ∀ s, sf.names.size ≤ off s) (hoffb : ∀ s, off s < 2 ^ 32)
    (horders : ∀ n o, sf.orders.find n = some o → (sf.numbers.find n).isSome) (n : String) :
    ordE sf ((mkNames (V := V) sf off Xs fnOff).rel n) = sf.orders.find n := by
  show ordE sf (toU32 (numOfF sf.numbers.find off n)) = _
  unfold ordE
  rw [toU32_val (numOfF_lt hok hoff hoffb n)]
  cases hn : sf.numbers.find n with
  | some p =>
    have hp := num_lt hok hn
    have hname := hok.numName n p hn
    simp only [numOfF, hn, dif_pos hp]
    rw [Array.getElem?_eq_getElem hp] at hname
    rw [Option.some.inj hname]
  | none =>
    have hge : ¬ (numOfF sf.numbers.find off n < sf.names.size) := by
      simp only [numOfF, hn]; have := hoff n; omega
    rw [dif_neg hge]
    cases ho : sf.orders.find n with
    | none => rfl
    | some o => have := horders n o ho; rw [hn] at this; cases this

theorem ordE_cmp {sf : Load.St} (hok : Ok sf) {off : String → ℕ} {Xs : List String}
    (hoff : ∀ s, sf.names.size ≤ off s) (hoffb : ∀ s, off s < 2 ^ 32)
    (horders : ∀ n o, sf.orders.find n = some o → (sf.numbers.find n).isSome)
    (hco : ∀ op, sf.orders.find (Load.cmpName op) = none) (op : EF.Cmp) :
    ordE sf ((mkNames (V := V) sf off Xs fnOff).cmp op) = none :=
  (ordE_rel (V := V) (Xs := Xs) (fnOff := fnOff) hok hoff hoffb horders (Load.cmpName op)).trans (hco op)

/-- **The compiler's names from the program's**: each name is the program's number of its
    sanitized form, an aggregation or a table operator that of the engine's operator of it among `ops`. -/
def namesOf (M : EFNames V) (ops : List Core.Operator := []) : Names Efc.TVar V where
  ev e := M.rel (EF.san e)
  fn := M.fn
  agg := aggNum ops
  op := topNum ops
  var x := M.var (EF.san x.1)
  dom d := M.val (EF.domToEf d)

theorem namesOf_compat (M : EFNames V) {ops : List Core.Operator} : Compat M (namesOf M ops) :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

/-- **An identifier is not the name of a comparison.** -/
theorem ident_ne_cmp {s : String} (h : EF.isIdent s = true) (op : EF.Cmp) : s ≠ Load.cmpName op := by
  rintro rfl
  cases op <;> simp [EF.isIdent, Load.cmpName] at h

end EnfflashVerified

