import Efc.Sig
import Efc.Names
import Efc.Convert

/-! Typing (`MFOTL/ctxt.ml`, the checks of `src/sig.ml` and `src/formula.ml`, and
`src/tyformula.ml`). The context, its union-find included, is threaded as in OCaml. -/

namespace Efc

/-! ### Union-find over type variables (`Ctxt.UnionFind`) -/

inductive Root where
  | nil | named (s : String) | const (t : Ty)
  deriving Inhabited

inductive UEntry where
  | child (k : String) | root (r : Root)
  deriving Inhabited

namespace UF

/-- `k` is the end of a chain: a root, or not in the map. -/
def IsRoot (m : AMap UEntry) (k : String) : Prop := ∀ k', AMap.find m k ≠ some (.child k')

/-- The chain from `k` has `n` steps. -/
inductive Steps (m : AMap UEntry) : String → Nat → Prop where
  | root {k} : IsRoot m k → Steps m k 0
  | child {k k' n} : AMap.find m k = some (.child k') → Steps m k' n → Steps m k (n + 1)

/-- Every chain ends. -/
def Ends (m : AMap UEntry) : Prop := ∀ k, ∃ n, Steps m k n

theorem find_set (m : AMap UEntry) (k k' : String) (e : UEntry) :
    AMap.find (AMap.set m k e) k' = if k' = k then some e else AMap.find m k' := by
  unfold AMap.find AMap.set
  by_cases h : k' = k
  · simp [h]
  · have h' : (k == k') = false := by simpa using fun e => h e.symm
    simp only [List.find?_cons, h', if_neg h, List.find?_filter]
    congr 2
    funext a
    by_cases ha : a.1 = k'
    · simp [ha, h]
    · simp [ha]

theorem Steps.unique {m k n n'} (h : Steps m k n) (h' : Steps m k n') : n = n' := by
  induction h generalizing n' with
  | root r => cases h' with
    | root => rfl
    | child e _ => exact absurd e (r _)
  | child e _ ih => cases h' with
    | root r => exact absurd e (r _)
    | child e' s => rw [e] at e'; cases e'; rw [ih s]

theorem Steps.filter {m : AMap UEntry} {k : String} {n : Nat} (hk : Steps m k (n + 1)) {j : String} {i : Nat}
    (hs : Steps m j i) (hi : i ≤ n) : Steps (m.filter (·.1 != k)) j i := by
  have hf : ∀ {j i}, Steps m j i → i ≤ n → AMap.find (m.filter (·.1 != k)) j = AMap.find m j := by
    intro j i hs hi
    have : j ≠ k := by
      intro e
      subst e
      have := hs.unique hk
      omega
    unfold AMap.find
    rw [List.find?_filter]
    congr 2
    funext a
    by_cases ha : a.1 = j
    · simp [ha, this]
    · simp [ha]
  induction hs with
  | root r => exact .root fun k' => by rw [hf (.root r) hi]; exact r k'
  | child e' s' ih => exact .child (by rw [hf (.child e' s') hi]; exact e') (ih (by omega))

/-- A chain is no longer than the map, as it never comes back to a key. -/
theorem Steps.le {n : Nat} : ∀ {m : AMap UEntry} {k : String}, Steps m k n → n ≤ m.length := by
  induction n with
  | zero => intros; exact Nat.zero_le _
  | succ n ih =>
    intro m k h
    cases h with
    | child e s =>
      have h1 := ih ((Steps.child e s).filter s (Nat.le_refl _))
      have h2 : (m.filter (·.1 != k)).length < m.length := by
        unfold AMap.find at e
        cases hx : List.find? (·.1 == k) m with
        | none => rw [hx] at e; cases e
        | some x =>
          rcases Nat.lt_or_eq_of_le (List.length_filter_le (·.1 != k) m) with h | h
          · exact h
          · have h3 := List.length_filter_eq_length_iff.1 h x (List.mem_of_find?_eq_some hx)
            have h4 := List.find?_some hx
            simp_all
      omega

/-- Making a key the child of the end of another chain keeps all chains finite. -/
theorem Ends.link {m : AMap UEntry} (h : Ends m) {k r : String} (hr : IsRoot m r) (hk : k ≠ r) :
    Ends (AMap.set m k (.child r)) := by
  have h0 : Steps (AMap.set m k (.child r)) r 0 := .root fun k' => by
    rw [find_set, if_neg (Ne.symm hk)]; exact hr k'
  intro j
  obtain ⟨n, s⟩ := h j
  induction s with
  | @root j hj =>
    by_cases e : j = k
    · exact ⟨1, .child (by rw [find_set, if_pos e]) h0⟩
    · exact ⟨0, .root fun k' => by rw [find_set, if_neg e]; exact hj k'⟩
  | @child j _ _ e _ ih =>
    by_cases e' : j = k
    · exact ⟨1, .child (by rw [find_set, if_pos e']) h0⟩
    · obtain ⟨n, s⟩ := ih
      exact ⟨n + 1, .child (by rw [find_set, if_neg e']; exact e) s⟩

/-- So does making a key a root. -/
theorem Ends.setRoot {m : AMap UEntry} (h : Ends m) (k : String) (r : Root) : Ends (AMap.set m k (.root r)) := by
  have h0 : ∀ j, j = k → IsRoot (AMap.set m k (.root r)) j := fun j e k' => by rw [find_set, if_pos e]; simp
  intro j
  obtain ⟨n, s⟩ := h j
  induction s with
  | @root j hj =>
    by_cases e : j = k
    · exact ⟨0, .root (h0 j e)⟩
    · exact ⟨0, .root fun k' => by rw [find_set, if_neg e]; exact hj k'⟩
  | @child j _ _ e _ ih =>
    by_cases e' : j = k
    · exact ⟨0, .root (h0 j e')⟩
    · obtain ⟨n, s⟩ := ih
      exact ⟨n + 1, .child (by rw [find_set, if_neg e']; exact e) s⟩

end UF

/-- A union-find map, all chains of which end. -/
structure UF where
  map : AMap UEntry
  ends : UF.Ends map

instance : Inhabited UF := ⟨⟨[], fun _ => ⟨0, .root fun _ => by simp [AMap.find]⟩⟩⟩

namespace UF

def ttOfRoot (rkey : String) : Root → TTT
  | .nil => .tvar rkey | .named s => .named s | .const t => .const t

def rootOfTtt : TTT → Root
  | .named s => .named s | .const t => .const t | .tvar _ => .nil

def setRoot (uf : UF) (key : String) (r : Root) : UF := ⟨AMap.set uf.map key (.root r), uf.ends.setRoot key r⟩

def add (uf : UF) (key : String) (t : TTT) : UF :=
  if (AMap.find uf.map key).isSome then uf else uf.setRoot key (rootOfTtt t)

/-- `repr` with a bound on the steps. The length of the map is enough (`reprGo_spec`, `reprGo_enough`). -/
def reprGo : Nat → AMap UEntry → String → AMap UEntry × String
  | 0, m, key => (m, key)
  | fuel + 1, m, key =>
    match AMap.find m key with
    | some (.child k') =>
      let (m, root) := reprGo fuel m k'
      (AMap.set m key (.child root), root)
    | _ => (m, key)

theorem reprGo_root {m : AMap UEntry} {k : String} (r : IsRoot m k) (fuel : Nat) : reprGo fuel m k = (m, k) := by
  cases fuel with
  | zero => rfl
  | succ fuel =>
    unfold reprGo
    split
    · rename_i e; exact absurd e (r _)
    · rfl

theorem reprGo_child {m : AMap UEntry} {k k' : String} (e : AMap.find m k = some (.child k')) (fuel : Nat) :
    reprGo (fuel + 1) m k
      = (AMap.set (reprGo fuel m k').1 k (.child (reprGo fuel m k').2), (reprGo fuel m k').2) := by
  rw [reprGo, e]

theorem reprGo_spec {fuel : Nat} {m : AMap UEntry} {k : String} {n : Nat} (hm : Ends m) (h : Steps m k n)
    (hf : n ≤ fuel) :
    Ends (reprGo fuel m k).1 ∧ IsRoot (reprGo fuel m k).1 (reprGo fuel m k).2 ∧
      IsRoot m (reprGo fuel m k).2 ∧ ∀ j, IsRoot m j → IsRoot (reprGo fuel m k).1 j := by
  induction h generalizing fuel with
  | @root k r => rw [reprGo_root r]; exact ⟨hm, r, r, fun _ h => h⟩
  | @child k k' n e s ih =>
    obtain _ | fuel := fuel
    · omega
    obtain ⟨h1, h2, h3, h4⟩ := ih (fuel := fuel) (by omega)
    have hk : ¬ IsRoot m k := fun h => h _ e
    have hne : k ≠ (reprGo fuel m k').2 := fun e => hk (e ▸ h3)
    rw [reprGo_child e]
    refine ⟨h1.link h2 hne, fun j => ?_, h3, fun j hj i => ?_⟩
    · rw [find_set, if_neg (Ne.symm hne)]; exact h2 j
    · rw [find_set, if_neg (show ¬ j = k from fun e => hk (e ▸ hj))]; exact h4 j hj i

/-- More steps than the length of the map change nothing. -/
theorem reprGo_enough (uf : UF) (k : String) {fuel : Nat} (h : uf.map.length ≤ fuel) :
    reprGo fuel uf.map k = reprGo uf.map.length uf.map k := by
  have key : ∀ {m k n}, Steps m k n → ∀ {a b}, n ≤ a → n ≤ b → reprGo a m k = reprGo b m k := by
    intro m k n s
    induction s with
    | root r => intros; rw [reprGo_root r, reprGo_root r]
    | child e _ ih =>
      intro a b ha hb
      obtain _ | a := a
      · omega
      obtain _ | b := b
      · omega
      rw [reprGo_child e, reprGo_child e, ih (Nat.le_of_succ_le_succ ha) (Nat.le_of_succ_le_succ hb)]
  obtain ⟨_, s⟩ := uf.ends k
  exact key s (Nat.le_trans s.le h) s.le

theorem reprGo_ok (uf : UF) (k : String) : let r := reprGo uf.map.length uf.map k
    Ends r.1 ∧ IsRoot r.1 r.2 ∧ IsRoot uf.map r.2 ∧ ∀ j, IsRoot uf.map j → IsRoot r.1 j :=
  let ⟨_, s⟩ := uf.ends k
  reprGo_spec uf.ends s s.le

/-- The end of the chain from `key`; the keys on the way become its children. -/
def repr (uf : UF) (key : String) : UF × String :=
  let r := reprGo uf.map.length uf.map key
  (⟨r.1, (uf.reprGo_ok key).1⟩, r.2)

theorem repr_root (uf : UF) (k : String) : IsRoot (repr uf k).1.map (repr uf k).2 := (uf.reprGo_ok k).2.1
theorem repr_keeps (uf : UF) (k : String) {j : String} (h : IsRoot uf.map j) : IsRoot (repr uf k).1.map j :=
  (uf.reprGo_ok k).2.2.2 j h

def findT (uf : UF) (key : String) : UF × TTT :=
  let (uf, rkey) := repr uf key
  match AMap.find uf.map rkey with
  | some (.root r) => (uf, ttOfRoot rkey r)
  | _ => (uf, .tvar key)

def setT (uf : UF) (key : String) (t : TTT) : UF :=
  let (uf, rkey) := repr uf key
  uf.setRoot rkey (rootOfTtt t)

end UF

/-! ### Contexts (`Ctxt.t`) -/

structure Ctxt where
  types : AMap TTT := []
  tvs : UF := default
  nextVar : Nat := 0
  nextTv : Nat := 0
  /-- A type that is not known yet is no error (`Typing.convertVar`). -/
  lenient : Bool := false
  deriving Inhabited

abbrev TM := Except String

namespace Ctxt

def tttStr : TTT → String
  | .const .int => "int" | .const .str => "string" | .const .float => "float"
  | .named n => n | .tvar v => "'" ++ v

/-- `unify_tvs` of two types that are not variables. -/
def unifyConst (t t' : TTT) : TM TTT :=
  match t, t' with
  | .const a, .const b => if a == b then .ok t' else .error s!"type clash: found {tttStr t'}, expected {tttStr t}"
  | .named a, .named b => if a == b then .ok t' else .error s!"type clash: found {tttStr t'}, expected {tttStr t}"
  | _, _ => .error s!"type clash: found {tttStr t'}, expected {tttStr t}"

def union (uf : UF) (k1 k2 : String) : TM UF :=
  let p1 := UF.repr uf k1
  let p2 := UF.repr p1.1 k2
  if h : p1.2 = p2.2 then .ok p2.1
  else
    have h1 : UF.IsRoot p2.1.map p1.2 := UF.repr_keeps _ _ (UF.repr_root _ _)
    have h2 : UF.IsRoot p2.1.map p2.2 := UF.repr_root _ _
    match (UF.findT p2.1 p1.2).2, (UF.findT p2.1 p2.2).2 with
    | .tvar _, _ => .ok ⟨AMap.set p2.1.map p1.2 (.child p2.2), p2.1.ends.link h2 h⟩
    | _, .tvar _ => .ok ⟨AMap.set p2.1.map p2.2 (.child p1.2), p2.1.ends.link h1 (Ne.symm h)⟩
    | t, t' => do
      let t ← unifyConst t t'
      return UF.setRoot ⟨AMap.set p2.1.map p2.2 (.child p1.2), p2.1.ends.link h1 (Ne.symm h)⟩ p1.2 (UF.rootOfTtt t)

def mergeOneTvs (tv : String) (t' : TTT) (tvs : UF) : TM UF := do
  let (tvs, t) := UF.findT tvs tv
  match t, t' with
  | _, .tvar tv' => union tvs tv tv'
  | .tvar _, _ => return UF.setT tvs tv t'
  | _, _ => do let _ ← unifyConst t t'; return tvs

/-- `unify_tvs`, with the empty `meet`. -/
def unifyTvs (t t' : TTT) (tvs : UF) : TM (UF × TTT) :=
  match t, t' with
  | .tvar tv, _ => do return (← mergeOneTvs tv t' tvs, t')
  | _, .tvar tv' => do return (← mergeOneTvs tv' t tvs, t)
  | _, _ => do return (tvs, ← unifyConst t t')

def unify (t t' : TTT) (c : Ctxt) : TM (Ctxt × TTT) := do
  let (tvs, t) ← unifyTvs t t' c.tvs
  return ({ c with tvs }, t)

def mem (c : Ctxt) (v : String) : Bool := (c.types.find v).isSome

def freshVar (c : Ctxt) : Ctxt × String := ({ c with nextVar := c.nextVar + 1 }, s!"~v{c.nextVar}")

def addTv (tv : String) (c : Ctxt) : Ctxt := { c with tvs := UF.add c.tvs tv (.tvar tv) }

def freshTtt (c : Ctxt) : Ctxt × TTT :=
  let tv := s!"t{c.nextTv}"
  (addTv tv { c with nextTv := c.nextTv + 1 }, .tvar tv)

def getTtt (v : String) (c : Ctxt) (default : TTT) : TTT := (c.types.find v).getD default

def getTttExn (v : String) (c : Ctxt) : TM TTT :=
  match c.types.find v with | some t => .ok t | none => .error s!"Not_found: {v}"

def getTt (v : String) (c : Ctxt) (default : Ty) : Ty :=
  match c.types.find v with
  | some (.const t) => t
  | some (.tvar tv) => match (UF.findT c.tvs tv).2 with | .const t => t | _ => default
  | _ => default

def getTtExn (v : String) (c : Ctxt) : TM Ty :=
  match c.types.find v with
  | some (.const t) => .ok t
  | some (.tvar tv) => match (UF.findT c.tvs tv).2 with
    | .const t => .ok t
    | _ => .error s!"cannot find concrete type for variable {v}"
  | _ => .error s!"cannot find concrete type for variable {v}"

def Dom.ty : Dom → Ty | .int _ => .int | .str _ => .str | .float _ => .float

def typeConst (d : Dom) (t : TTT) (c : Ctxt) : TM (Ctxt × TTT) := unify t (.const (Dom.ty d)) c

def typeVar (v : String) (t : TTT) (c : Ctxt) : TM (Ctxt × TTT) :=
  match c.types.find v with
  | none =>
    let tvs := match t with | .tvar tv => UF.add c.tvs tv (.tvar tv) | _ => c.tvs
    .ok ({ c with types := c.types.set v t, tvs }, t)
  | some t' => unify t t' c

def tvsOf : TTT → List String | .tvar tv => [tv] | _ => []

def dedup (xs : List String) : List String :=
  (xs.foldl (fun seen x => if seen.contains x then seen else x :: seen) []).reverse

def convertWithFreshTtts (c : Ctxt) (ts : List TTT) : Ctxt × List TTT :=
  let old := dedup (ts.flatMap tvsOf)
  let (c, news) := old.foldl (fun (c, acc) _ => let (c, t) := freshTtt c; (c, acc ++ [t])) (c, [])
  let ts := (old.zip news).foldl (fun ts (o, n) => ts.map fun t => if t == .tvar o then n else t) ts
  (c, ts)

end Ctxt

/-! ### Checking terms (`Sig.check_*`) -/

namespace Check
open Ctxt

def fold2 {α β γ} (xs : List α) (ys : List β) (init : γ) (f : γ → α → β → TM γ) : TM γ := do
  if xs.length != ys.length then throw "List.fold2_exn: lengths differ"
  (xs.zip ys).foldlM (fun acc (x, y) => f acc x y) init

mutual
def checkTerm (s : Sig) (c : Ctxt) (t : TTT) : Term String → TM (Ctxt × TTT)
  | .var x => typeVar x t c
  | .const d => typeConst d t c
  | .app f trms => do
    let fn ← Sig.unfunc (← s.findExn f)
    let (c, ts) := convertWithFreshTtts c (fn.retTtts ++ fn.argTtts.map (·.2))
    let (ret, args) := (ts.head!, ts.tail)
    let (c, retVar) := freshVar c
    let (c, _) ← typeVar retVar ret c
    if trms.length != args.length then throw "List.fold2_exn: lengths differ"
    let c ← checkArgs s c trms args
    typeVar retVar t c

/-- The arguments of a function, with their types. -/
def checkArgs (s : Sig) (c : Ctxt) : List (Term String) → List TTT → TM Ctxt
  | trm :: trms, t :: ts => do checkArgs s (← checkTerm s c t trm).1 trms ts
  | _, _ => pure c
end

def checkTerms (s : Sig) (c : Ctxt) (p : String) (trms : List (Term String)) : TM (Ctxt × List TTT) := do
  let e ← s.findExn p
  if trms.length == Sig.arity e then
    let ttts := (← Sig.unpred e).argTtts.map (·.2)
    fold2 trms ttts (c, []) fun (c, acc) trm tt => do
      let (c, t) ← checkTerm s c tt trm
      return (c, acc ++ [t])
  else throw s!"arity of {p} is {Sig.arity e}"

def checkTermsTtts (s : Sig) (c : Ctxt) (p : String) (ttts : List TTT) (trms : List (Term String)) :
    TM (Ctxt × List TTT) := do
  if trms.length == ttts.length then
    fold2 trms ttts (c, []) fun (c, acc) trm tt => do
      let (c, t) ← checkTerm s c tt trm
      return (c, acc ++ [t])
  else throw s!"arity of let-bound predicate {p} is {ttts.length}"

def ttOfTermExn (s : Sig) (c : Ctxt) (trm : Term String) : TM Ty := do
  let (c, t) := freshTtt c
  let (c, t) ← checkTerm s c t trm
  match t with
  | .const tt => return tt
  | .tvar tv => match (UF.findT c.tvs tv).2 with
    | .const tt => return tt
    | _ => throw "cannot determine concrete type"
  | _ => throw "cannot determine concrete type"

def AggOp.retTt : AggOp → Ty → Option Ty
  | .sum, .int => some .int | .sum, .float => some .float
  | .avg, .int => some .int | .avg, .float => some .float
  | .med, .int => some .int | .med, .float => some .float
  | .cnt, _ => some .int
  | .min, .int => some .int | .min, .float => some .float
  | .max, .int => some .int | .max, .float => some .float
  | .std, .float => some .float
  | .assign, x => some x
  | _, _ => none

/-- `Formula.check_agg`. -/
def checkAgg (sg : Sig) (c : Ctxt) (s : String) (op : AggOp) (x : Term String) (y : List String)
    (f : Formula) : TM (Ctxt × Ty) := do
  let xt ← ttOfTermExn sg c x
  match AggOp.retTt op xt with
  | none => throw "type clash for aggregation operator"
  | some st =>
    let (c, _) ← typeVar s (.const st) c
    let fvf := fv f
    for v in Term.fvList [x] ++ y do
      if !fvf.contains v then throw s!"variable {v} is used in aggregation, but not free"
    return (c, st)

def unconst : TTT → TM Ty
  | .const t => .ok t
  | _ => .error "unconst is undefined"

/-- `Formula.check_top`. -/
def checkTop (sg : Sig) (c : Ctxt) (s : List String) (op : String) (x : List (Term String))
    (y : List String) (f : Formula) : TM (Ctxt × List Ty) := do
  for t in x do let _ ← ttOfTermExn sg c t
  let fn ← Sig.unfunc (← sg.findExn op)
  let c ← fold2 (fn.argTtts.map (·.2)) x c fun c ttt trm => do return (← checkTerm sg c ttt trm).1
  let c ← fold2 fn.retTtts s c fun c ttt v => do return (← typeVar v ttt c).1
  let fvf := fv f
  for v in Term.fvList x ++ y do
    if !fvf.contains v then throw s!"variable {v} is used in aggregation, but not free"
  return (c, ← fn.retTtts.mapM unconst)

end Check

/-! ### Typed formulas (`Tyformula`) -/

/-- `Tterm.TypedVar`. -/
abbrev TVar := String × Ty

def Ty.idx : Ty → Nat | .int => 0 | .str => 1 | .float => 2

instance : VarLike TVar where
  ident := Prod.fst
  lt a b := a.1 < b.1 || (a.1 == b.1 && a.2.idx < b.2.idx)
  toSexp := fun (x, t) => .list [.atom x, ToSexp.toSexp t]
  beq a b := a.1 == b.1 && a.2 == b.2
  ofIdent x := (x, .int)
  replace z x := (z.1, x.2)

abbrev TyFormula := F TVar Unit

/-- The names that the compiler's own must not have: the events, and the names of the formula `f0`. -/
def Sig.usedNames (sg : Sig) (f0 : TyFormula) : List String := sg.eventNames ++ fNames f0

namespace Typing
open Ctxt Check

def convertVar (c : Ctxt) (x : String) : TM TVar :=
  match getTtExn x c with
  | .ok t => .ok (x, t)
  | .error e => if c.lenient then .ok (x, .int) else .error e

mutual
def convert (c : Ctxt) : Term String → TM (Term TVar)
  | .var v => .var <$> convertVar c v
  | .const d => .ok (.const d)
  | .app f ts => .app f <$> convertL c ts

/-- `ts.mapM (convert c)`. -/
def convertL (c : Ctxt) : List (Term String) → TM (List (Term TVar))
  | [] => pure []
  | t :: ts => do return (← convert c t) :: (← convertL c ts)
end

abbrev LetTypes := AMap (List TTT)

mutual
def ofFormula (sg : Sig) (lt : LetTypes) (c : Ctxt) : Formula → TM (Ctxt × TyFormula)
  | .mk form _ => do let (c, form) ← ofForm sg lt c form; return (c, mk form)

def ofForm (sg : Sig) (lt : LetTypes) (c : Ctxt) : Form String Unit → TM (Ctxt × Form TVar Unit)
  | .TT => pure (c, .TT)
  | .FF => pure (c, .FF)
  | .eqConst trm d => do
    let (c, _) ← checkTerm sg c (.const (Dom.ty d)) trm
    pure (c, .eqConst (← convert c trm) d)
  | .pred e trms => do
    match lt.find e with
    | some ttts =>
      let (c, _) ← checkTermsTtts sg c e ttts trms
      pure (c, .pred e (← convertL c trms))
    | none =>
      let kind := (← Sig.unpred (← sg.findExn e)).kind
      if kind != .Predicate then
        let (c, _) ← checkTerms sg c e trms
        pure (c, .pred e (← convertL c trms))
      else
        let (c, _) ← checkTerms sg c e trms
        pure (c, .eqConst (.app e (← convertL c trms)) (.int 1))
  | .pred' e trms g => do
    let (c, mg) ← ofFormula sg lt c g
    pure (c, .pred' e (← convertL c trms) mg)
  | .flet r e vars g h => do
    let (c, mg) ← ofFormula sg lt c g
    for (v, tt) in vars do
      match tt with
      | some tt =>
        if c.mem v then
          let tt' ← getTtExn v c
          if tt != tt' then throw s!"Variable {v} in let-bound predicate has a wrong type"
      | none =>
        if !c.mem v then throw s!"Variable {v} in let-bound predicate {r} is unused"
    let varTypes ← vars.mapM fun (v, tt) => match tt with
      | none => getTttExn v c
      | some tt => pure (getTtt v c (.const tt))
    if (lt.find r).isSome then throw s!"the LET {r} has the name of an earlier LET; rename it"
    let (c, mh) ← ofFormula sg (lt.set r varTypes) c h
    let vars' ← vars.mapM fun (v, tt) => match tt with
      | none => do return ((← convertVar c v), none)
      | some tt => pure ((v, getTt v c tt), some tt)
    pure (c, .flet r e vars' mg mh)
  | .flet' r e vars g h => do
    let (c, mg) ← ofFormula sg lt c g
    let (c, mh) ← ofFormula sg lt c h
    let vars' ← vars.mapM fun (x, tt) => do return ((← convertVar c x), tt)
    pure (c, .flet' r e vars' mg mh)
  | .agg s op x y g => do
    let (c, mg) ← ofFormula sg lt c g
    let (c, st) ← checkAgg sg c s op x y g
    pure (c, .agg (s, st) op (← convert c x) (← y.mapM (convertVar c)) mg)
  | .top s op x y g => do
    let (c, mg) ← ofFormula sg lt c g
    let (c, sts) ← checkTop sg c s op x y g
    if s.length != sts.length then throw "List.zip_exn"
    pure (c, .top (s.zip sts) op (← convertL c x) (← y.mapM (convertVar c)) mg)
  | .neg g => do let (c, mg) ← ofFormula sg lt c g; pure (c, .neg mg)
  | .and s fs => do
    let (c, mfs) ← ofFormulas sg lt c fs
    pure (c, .and s mfs)
  | .or s fs => do
    let (c, mfs) ← ofFormulas sg lt c fs
    pure (c, .or s mfs)
  | .imp s g h => do let (c, mg) ← ofFormula sg lt c g; let (c, mh) ← ofFormula sg lt c h; pure (c, .imp s mg mh)
  | .exists x g => do let (c, mg) ← ofFormula sg lt c g; pure (c, .exists (← convertVar c x) mg)
  | .forall x g => do let (c, mg) ← ofFormula sg lt c g; pure (c, .forall (← convertVar c x) mg)
  | .prev i g => do let (c, mg) ← ofFormula sg lt c g; pure (c, .prev i mg)
  | .next i g => do let (c, mg) ← ofFormula sg lt c g; pure (c, .next i mg)
  | .once i g => do let (c, mg) ← ofFormula sg lt c g; pure (c, .once i mg)
  | .eventually i g => do let (c, mg) ← ofFormula sg lt c g; pure (c, .eventually i mg)
  | .historically i g => do let (c, mg) ← ofFormula sg lt c g; pure (c, .historically i mg)
  | .always i g => do let (c, mg) ← ofFormula sg lt c g; pure (c, .always i mg)
  | .since s i g h => do let (c, mg) ← ofFormula sg lt c g; let (c, mh) ← ofFormula sg lt c h; pure (c, .since s i mg mh)
  | .until s i g h => do let (c, mg) ← ofFormula sg lt c g; let (c, mh) ← ofFormula sg lt c h; pure (c, .until s i mg mh)
  | .type g ty => do let (c, mg) ← ofFormula sg lt c g; pure (c, .type mg ty)
  | .label s g => do let (c, mg) ← ofFormula sg lt c g; pure (c, .label s mg)

/-- The formulas from left to right, the context threaded. -/
def ofFormulas (sg : Sig) (lt : LetTypes) (c : Ctxt) : List Formula → TM (Ctxt × List TyFormula)
  | [] => pure (c, [])
  | f :: fs => do
    let (c, mf) ← ofFormula sg lt c f
    let (c, mfs) ← ofFormulas sg lt c fs
    return (c, mf :: mfs)
end

end Typing

/-- `Tyformula.of_formula'`. In `x < y AND h(x) AND h(y)` the types of `x` and `y` are not known yet at `x < y`. So if the
    typing fails, it runs a second time, with the types that all atoms together give (from a `lenient` run). -/
def typeFormula (sg : Sig) (f : Formula) : Except String TyFormula :=
  match Typing.ofFormula sg [] {} f with
  | .ok r => .ok r.2
  | .error e =>
    match Typing.ofFormula sg [] { lenient := true } f with
    | .error _ => .error e
    | .ok (c, _) => match Typing.ofFormula sg [] { c with lenient := false } f with
      | .ok r => .ok r.2
      | .error _ => .error e

/-- The formula with its variables renamed, and typed. If that fails, the aggregations' own variables get new names too:
    in `(n <- SUM(y; ; h(y))) AND (EXISTS y. w(y))` the two `y` may have two types. -/
def typedCopy (sg : Sig) (f : Formula) : Except String TyFormula :=
  match convertVars f >>= typeFormula sg with
  | .ok f0 => .ok f0
  | .error e => match convertVarsOwn f >>= typeFormula sg with
    | .ok f0 => .ok f0
    | .error _ => .error e

end Efc
