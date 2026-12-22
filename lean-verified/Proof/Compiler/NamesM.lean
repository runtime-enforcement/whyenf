/-
  The names of the program (`mkNames`): the loader's numbers, and numbers above them for the
  names it does not know (the dropped aliases, variables of clauses that it does not load, fresh
  variables). They agree with the loader (`mkNames_agree`), distinct names get distinct numbers
  (`mkNames_namesInj`, `mkNames_rel_unique`), the fresh variables have numbers of their own
  (`mkNames_fresh`), and the column order of a relation number is that of its name (`ordE_rel`).
-/
import Proof.Compiler.Unord
namespace EnfflashVerified
open Paper Efc LoadProof Aeneas.Std

/-- A number below `2³²` as a `U32` (`0` otherwise). -/
def toU32 (n : ℕ) : U32 := (u32 n).getD (UScalar.ofNatCore 0 (by decide))

theorem toU32_some {n : ℕ} (h : n < 2 ^ 32) : u32 n = some (toU32 n) := by
  unfold toU32 u32; rw [dif_pos h]; rfl

theorem toU32_inj {n m : ℕ} (hn : n < 2 ^ 32) (hm : m < 2 ^ 32) (h : toU32 n = toU32 m) : n = m :=
  (u32_inj (toU32_some hn) (toU32_some hm)).1 h

theorem toU32_val {n : ℕ} (h : n < 2 ^ 32) : (toU32 n).val = n := (u32_some (toU32_some h)).1

/-- The number of a name: the one `find` gives, else `base` plus its place in `extra` (so
    `base + extra.length` for all the other names). -/
def numOf (find : String → Option ℕ) (base : ℕ) (extra : List String) (s : String) : ℕ :=
  match find s with
  | some k => k
  | none => base + extra.idxOf s

theorem numOf_le {find : String → Option ℕ} {base : ℕ} {extra : List String}
    (hlt : ∀ s k, find s = some k → k < base) (s : String) : numOf find base extra s ≤ base + extra.length := by
  unfold numOf
  split
  · rename_i k hk; have := hlt s k hk; omega
  · have := List.idxOf_le_length (a := s) (l := extra); omega

/-- **A name that `find` knows, or in `extra`, has a number no other name has.** -/
theorem numOf_unique {find : String → Option ℕ} {base : ℕ} {extra : List String}
    (hlt : ∀ s k, find s = some k → k < base)
    (hinj : ∀ s s' k, find s = some k → find s' = some k → s = s')
    {s : String} (hs : (find s).isSome ∨ s ∈ extra) {s' : String} (hne : s' ≠ s) :
    numOf find base extra s' ≠ numOf find base extra s := by
  intro he
  have hse : (find s).isNone → s ∈ extra := fun hn => by
    rcases hs with hs | hs
    · simp [Option.isNone_iff_eq_none.1 hn] at hs
    · exact hs
  cases h1 : find s with
  | some k =>
    cases h2 : find s' with
    | some k' =>
      simp only [numOf, h1, h2] at he; subst he; exact hne (hinj _ _ _ h2 h1)
    | none => simp only [numOf, h1, h2] at he; have := hlt s k h1; omega
  | none =>
    have hse' := hse (by simp [h1])
    cases h2 : find s' with
    | some k' => simp only [numOf, h1, h2] at he; have := hlt s' k' h2; omega
    | none =>
      simp only [numOf, h1, h2] at he
      have hi : extra.idxOf s' = extra.idxOf s := by omega
      by_cases hs' : s' ∈ extra
      · exact hne ((List.idxOf_inj hs').1 hi)
      · rw [List.idxOf_eq_length hs'] at hi
        have := List.idxOf_lt_length_of_mem hse'; omega

/-- The number of a name: the one `find` gives, else `off`'s. -/
def numOfF (find : String → Option ℕ) (off : String → ℕ) (s : String) : ℕ :=
  match find s with
  | some k => k
  | none => off s

/-- **A name that `find` knows, or in `D`, has a number no other name has**, when `off` is
    above the numbers of `find` and keeps the names of `D` apart from all others. -/
theorem numOfF_unique {find : String → Option ℕ} {base : ℕ} {off : String → ℕ} {D : List String}
    (hlt : ∀ s k, find s = some k → k < base) (hoff : ∀ s, base ≤ off s)
    (hinj : ∀ s s' k, find s = some k → find s' = some k → s = s')
    (hD : ∀ s ∈ D, ∀ s', s' ≠ s → off s' ≠ off s)
    {s : String} (hs : (find s).isSome ∨ s ∈ D) {s' : String} (hne : s' ≠ s) :
    numOfF find off s' ≠ numOfF find off s := by
  intro he
  cases h1 : find s with
  | some k =>
    cases h2 : find s' with
    | some k' => simp only [numOfF, h1, h2] at he; subst he; exact hne (hinj _ _ _ h2 h1)
    | none => simp only [numOfF, h1, h2] at he; have := hlt s k h1; have := hoff s'; omega
  | none =>
    have hsD : s ∈ D := by
      rcases hs with hs | hs
      · simp [h1] at hs
      · exact hs
    cases h2 : find s' with
    | some k' => simp only [numOfF, h1, h2] at he; have := hlt s' k' h2; have := hoff s; omega
    | none => simp only [numOfF, h1, h2] at he; exact hD s hsD s' hne he

/-- The offsets of the names that the loader does not know: those of `D` in order, then one
    for all the others. -/
def offD (base : ℕ) (D : List String) (s : String) : ℕ := base + D.idxOf s

theorem offD_apart (base : ℕ) (D : List String) : ∀ s ∈ D, ∀ s', s' ≠ s → offD base D s' ≠ offD base D s := by
  intro s hs s' hne he
  simp only [offD] at he
  have hi : D.idxOf s' = D.idxOf s := by omega
  by_cases hs' : s' ∈ D
  · exact hne ((List.idxOf_inj hs').1 hi)
  · rw [List.idxOf_eq_length hs'] at hi; have := List.idxOf_lt_length_of_mem hs; omega

/-- **The names of the program**: the loader's numbers; for the relations it does not know,
    `off`'s; for the variables it does not know, numbers above its own (`Xs` in order, all
    others share one). -/
def mkNames (sf : Load.St) (off : String → ℕ) (Xs : List String) : EFNames V where
  rel n := toU32 (numOfF sf.numbers.find off n)
  var x := toU32 (numOf sf.vars.find sf.nvars Xs x)
  fn f := toU32 ((sf.calls.findIdx? (· == f)).getD 0)
  val c := c
  cmp op := toU32 (numOfF sf.numbers.find off (Load.cmpName op))

section
variable {sf : Load.St} (hok : Ok sf) {off : String → ℕ} {Xs : List String}
include hok

theorem num_lt {n : String} {p : ℕ} (h : sf.numbers.find n = some p) : p < sf.names.size := by
  have := hok.numName n p h
  exact (Array.getElem?_eq_some_iff.1 this).1

theorem num_inj : ∀ s s' k, sf.numbers.find s = some k → sf.numbers.find s' = some k → s = s' :=
  fun s s' k h1 h2 => by
    have a := hok.numName s k h1; have b := hok.numName s' k h2; rw [a] at b; exact Option.some.inj b

theorem mkNames_agree (hnb : sf.names.size < 2 ^ 32) (hvs : sf.nvars + Xs.length < sf.fresh)
    (hcalls : sf.calls.size < 2 ^ 32)
    (hcmp : ∀ op p, CmpIs sf op p → sf.numbers.find (Load.cmpName op) = some p) :
    Agree (mkNames sf off Xs) sf where
  rel n p h := by
    have hp := num_lt hok h
    have := hok.bound; have := hok.apart
    show u32 p = some (toU32 (numOfF sf.numbers.find off n))
    simp only [numOfF, h]; exact toU32_some (by omega)
  var x k h := by
    have hk := hok.vars x k h
    have := hok.apart; have := hok.bound
    show u32 k = some (toU32 (numOf sf.vars.find sf.nvars Xs x))
    simp only [numOf, h]; exact toU32_some (by omega)
  fn f i h := by
    show u32 i = some (toU32 ((sf.calls.findIdx? (· == f)).getD 0))
    rw [h]
    have : i < sf.calls.size := (Array.findIdx?_eq_some_iff_findIdx_eq.1 h).1
    exact toU32_some (by omega)
  cmp op p h := by
    have h' := hcmp op p h
    have hp := num_lt hok h'
    have := hok.bound; have := hok.apart
    show u32 p = some (toU32 (numOfF sf.numbers.find off (Load.cmpName op)))
    simp only [numOfF, h']; exact toU32_some (by omega)
  val _ := rfl

theorem mkNames_var_unique (hvs : sf.nvars + Xs.length < sf.fresh) {x : String}
    (hx : (sf.vars.find x).isSome ∨ x ∈ Xs) {y : String} (hne : y ≠ x) :
    (mkNames sf off Xs).var y ≠ (mkNames sf off Xs).var x := by
  intro e
  have hlt : ∀ s k, sf.vars.find s = some k → k < sf.nvars := hok.vars
  have b1 := numOf_le (extra := Xs) hlt y
  have b2 := numOf_le (extra := Xs) hlt x
  have := hok.apart; have := hok.bound
  exact numOf_unique hlt hok.varsInj hx hne (toU32_inj (by omega) (by omega) e)

theorem numOfF_lt (hoff : ∀ s, sf.names.size ≤ off s) (hoffb : ∀ s, off s < 2 ^ 32) (n : String) :
    numOfF sf.numbers.find off n < 2 ^ 32 := by
  unfold numOfF
  split
  · rename_i k hk; have := num_lt hok hk; have := hoff n; have := hoffb n; omega
  · exact hoffb n

theorem mkNames_rel_unique (hoff : ∀ s, sf.names.size ≤ off s) (hoffb : ∀ s, off s < 2 ^ 32)
    {D : List String} (hD : ∀ s ∈ D, ∀ s', s' ≠ s → off s' ≠ off s) {n : String}
    (hn : (sf.numbers.find n).isSome ∨ n ∈ D) {m : String} (hne : m ≠ n) :
    (mkNames sf off Xs).rel m ≠ (mkNames sf off Xs).rel n := by
  intro e
  have hlt : ∀ s k, sf.numbers.find s = some k → k < sf.names.size := fun s k h => num_lt hok h
  exact numOfF_unique hlt hoff (num_inj hok) hD hn hne
    (toU32_inj (numOfF_lt hok hoff hoffb m) (numOfF_lt hok hoff hoffb n) e)

/-- **Distinct names of the program have distinct numbers**, if each is the loader's or listed. -/
theorem mkNames_namesInj (hvs : sf.nvars + Xs.length < sf.fresh) {N0 : List String}
    (hN0 : ∀ x ∈ N0, (sf.vars.find x).isSome ∨ x ∈ Xs) : NamesInj (mkNames sf off Xs) N0 :=
  fun x hx y _ e => by
    by_contra hne
    exact mkNames_var_unique hok hvs (hN0 x hx) (Ne.symm hne) e.symm

/-- **The fresh variables below `B` have numbers of their own**, if each is the loader's or listed. -/
theorem mkNames_fresh (hvs : sf.nvars + Xs.length < sf.fresh) {B : ℕ}
    (hB : ∀ k < B, (sf.vars.find (fname k)).isSome ∨ fname k ∈ Xs) : FreshOk (mkNames sf off Xs) B :=
  ⟨fun k hk s hne => mkNames_var_unique hok hvs (hB k hk) hne⟩

end

/-- The column order of the relation numbered `e`: that of its name in the loader. -/
def ordE (sf : Load.St) (e : U32) : Option (List Nat) :=
  if h : e.val < sf.names.size then sf.orders.find sf.names[e.val] else none

theorem ordE_rel {sf : Load.St} (hok : Ok sf) {off : String → ℕ} {Xs : List String}
    (hoff : ∀ s, sf.names.size ≤ off s) (hoffb : ∀ s, off s < 2 ^ 32)
    (horders : ∀ n o, sf.orders.find n = some o → (sf.numbers.find n).isSome) (n : String) :
    ordE sf ((mkNames sf off Xs).rel n) = sf.orders.find n := by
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
    ordE sf ((mkNames sf off Xs).cmp op) = none :=
  (ordE_rel (Xs := Xs) hok hoff hoffb horders (Load.cmpName op)).trans (hco op)

/-- **The compiler's names from the program's**: each name is the program's number of its
    sanitized form (aggregation and table operators are not numbered here). -/
def namesOf (M : EFNames V) : Names Efc.TVar V where
  ev e := M.rel (EF.san e)
  fn := M.fn
  agg _ := toU32 0
  op _ := toU32 0
  var x := M.var (EF.san x.1)
  dom d := M.val (EF.domToEf d)

theorem namesOf_compat (M : EFNames V) : Compat M (namesOf M) :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

/-- **An identifier is not the name of a comparison.** -/
theorem ident_ne_cmp {s : String} (h : EF.isIdent s = true) (op : EF.Cmp) : s ≠ Load.cmpName op := by
  rintro rfl
  cases op <;> simp [EF.isIdent, Load.cmpName] at h

end EnfflashVerified

