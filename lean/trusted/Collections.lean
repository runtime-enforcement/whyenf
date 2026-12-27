/-
  **Models of the Rust collections: the functions** of `enfflash/core/src/coll.rs`, by hand.
  `cargo test` in `enfflash/core` compares the Rust functions with copies of these models, in Rust, on random
  operations.
-/
import Aeneas
import EnfflashCore.Extracted.Types
open Aeneas Aeneas.Std Result
open EnfflashCore enfflash_core
open Classical

noncomputable section
variable {R V : Type}

def coll.dup (_ : coll.Key R) (r : R) : Result R := ok r

def coll.eq (_ : coll.Key V) (v w : V) : Result Bool := ok (decide (v = w))

def coll.Set.new (_ : coll.Key R) : Result (coll.Set R) := ok ∅
def coll.Set.insert (_ : coll.Key R) (s : coll.Set R) (r : R) : Result (Bool × coll.Set R) :=
  ok (decide (r ∉ s), Insert.insert r s)
def coll.Set.remove (_ : coll.Key R) (s : coll.Set R) (r : R) : Result (Bool × coll.Set R) :=
  ok (decide (r ∈ s), s \ {r})
def coll.Set.clear (_ : coll.Key R) (_ : coll.Set R) : Result (coll.Set R) := ok ∅

def coll.Counts.new (_ : coll.Key R) : Result (coll.Counts R) := ok fun _ => none
def coll.Counts.get (_ : coll.Key R) (c : coll.Counts R) (r : R) : Result (Option Std.U64) := ok (c r)
def coll.Counts.set (_ : coll.Key R) (c : coll.Counts R) (r : R) (n : Std.U64) : Result (coll.Counts R) :=
  ok (Function.update c r (some n))
def coll.Counts.remove (_ : coll.Key R) (c : coll.Counts R) (r : R) :
    Result (Option Std.U64 × coll.Counts R) :=
  ok (c r, Function.update c r none)
def coll.Counts.clear (_ : coll.Key R) (_ : coll.Counts R) : Result (coll.Counts R) := ok fun _ => none

def coll.Schedule.new (_ : coll.Key R) : Result (coll.Schedule R) := ok fun _ => []
def coll.Schedule.push (_ : coll.Key R) (s : coll.Schedule R) (time : Std.U64) (r : R) :
    Result (coll.Schedule R) :=
  ok (Model.Schedule.push s time r)
/-- Fails if the rows do not fit in a vector, which cannot happen in Rust. -/
def coll.Schedule.pop_until (_ : coll.Key R) (s : coll.Schedule R) (until_ : Std.U64) :
    Result (Option (alloc.vec.Vec R) × coll.Schedule R) :=
  match Model.Schedule.first s until_ with
  | none => ok (none, s)
  | some k =>
    if h : (s k).length ≤ Usize.max then ok (some (.from (s k) h), Function.update s k [])
    else fail .maximumSizeExceeded
def coll.Schedule.unpush (_ : coll.Key R) (s : coll.Schedule R) (time : Std.U64) (r : R) :
    Result (coll.Schedule R) :=
  ok (Model.Schedule.unpush s time r)
def coll.Schedule.purge (_ : coll.Key R) (s : coll.Schedule R) (r : R) :
    Result (coll.Purged × coll.Schedule R) :=
  ok (Model.Schedule.purge s r)
def coll.Schedule.restore (_ : coll.Key R) (s : coll.Schedule R) (r : R) (p : coll.Purged) :
    Result (coll.Schedule R) :=
  ok (Model.Schedule.restore s r p)
def coll.Schedule.clear (_ : coll.Key R) (_ : coll.Schedule R) : Result (coll.Schedule R) := ok fun _ => []

def coll.Changes.push {R : Type} (c : coll.Changes R) (active : Bool) (r : R) :
    Result (coll.Changes R) :=
  ok (c ++ [(active, r)])

def coll.Changes.new (R : Type) : Result (coll.Changes R) := ok []
def coll.Changes.next {R : Type} (c : coll.Changes R) :
    Result (Option (Bool × R) × coll.Changes R) :=
  ok (c.head?, c.tail)
def coll.Changes.too_many {R : Type} (c : coll.Changes R) (rows : coll.Rows R) : Result Bool :=
  ok (decide (64 + rows.card < c.length))

def coll.Rows.new (_ : coll.Key R) : Result (coll.Rows R) := ok ∅
def coll.Rows.insert (_ : coll.Key R) (s : coll.Rows R) (r : R) : Result (Bool × coll.Rows R) :=
  ok (decide (r ∉ s), Insert.insert r s)
def coll.Rows.remove (_ : coll.Key R) (s : coll.Rows R) (r : R) : Result (Bool × coll.Rows R) :=
  ok (decide (r ∈ s), s.erase r)
def coll.Rows.clear (_ : coll.Key R) (_ : coll.Rows R) : Result (coll.Rows R) := ok ∅
def coll.Rows.contains (_ : coll.Key R) (s : coll.Rows R) (r : R) : Result Bool :=
  ok (decide (r ∈ s))
def coll.Rows.exceed (_ : coll.Key R) (s : coll.Rows R) (n : Std.Usize) : Result Bool :=
  ok (decide (n.val < s.card))
/-- Here equal sets give the same list; in Rust the order can differ. Fails if the rows do not fit in
    a vector, which cannot happen in Rust. -/
def coll.Rows.to_vec (_ : coll.Key R) (s : coll.Rows R) : Result (alloc.vec.Vec R) :=
  if h : s.toList.length ≤ Usize.max then ok (.from s.toList h) else fail .maximumSizeExceeded
/-- As `to_vec`, of the rows not in `o`. -/
def coll.Rows.minus (_ : coll.Key R) (s o : coll.Rows R) : Result (alloc.vec.Vec R) :=
  if h : (s \ o).toList.length ≤ Usize.max then ok (.from (s \ o).toList h) else fail .maximumSizeExceeded

def coll.Buckets.new (_ : coll.Key V) (_ : coll.Key R) : Result (coll.Buckets V R) :=
  ok fun _ => ∅
def coll.Buckets.add (_ : coll.Key V) (_ : coll.Key R) (b : coll.Buckets V R) (v : V) (r : R) :
    Result (coll.Buckets V R) :=
  ok (Function.update b v (Insert.insert r (b v)))
def coll.Buckets.remove (_ : coll.Key V) (_ : coll.Key R) (b : coll.Buckets V R) (v : V) (r : R) :
    Result (coll.Buckets V R) :=
  ok (Function.update b v (b v \ {r}))
def coll.Buckets.get (_ : coll.Key V) (_ : coll.Key R) (b : coll.Buckets V R) (v : V) :
    Result (Option (coll.Set R)) :=
  ok (if b v = ∅ then none else some (b v))
/-- Here equal sets give the same list; in Rust the order can differ. Fails if the rows do not fit in
    a vector, which cannot happen in Rust. -/
def coll.Set.to_vec (_ : coll.Key R) (s : coll.Set R) : Result (alloc.vec.Vec R) :=
  if hf : s.Finite then
    if h : hf.toFinset.toList.length ≤ Usize.max then ok (.from hf.toFinset.toList h)
    else fail .maximumSizeExceeded
  else fail .panic
def coll.Set.smaller {R : Type} (s t : coll.Set R) : Result Bool :=
  ok (decide (s.ncard < t.ncard))

def coll.Stack.new (T : Type) : Result (coll.Stack T) := ok []
def coll.Stack.push {T : Type} (s : coll.Stack T) (x : T) : Result (coll.Stack T) := ok (x :: s)
def coll.Stack.pop {T : Type} (s : coll.Stack T) : Result (Option T × coll.Stack T) :=
  ok (s.head?, s.tail)

def coll.Groups.new {R : Type} (T : Type) (_ : coll.Key R) : Result (coll.Groups R T) := ok []
def coll.Groups.push {T : Type} (_ : coll.Key R) (g : coll.Groups R T) (key : R) (x : T) :
    Result (coll.Groups R T) :=
  ok (if key ∈ g.map Prod.fst then
      g.map fun p => if p.1 = key then (p.1, p.2 ++ [x]) else p
    else g ++ [(key, [x])])
/-- Takes out the group with the least key in Rust, and the first one here. -/
def coll.Groups.next {T : Type} (_ : coll.Key R) (g : coll.Groups R T) :
    Result (Option (R × alloc.vec.Vec T) × coll.Groups R T) :=
  match g with
  | [] => ok (none, [])
  | (key, xs) :: g =>
    if h : xs.length ≤ Usize.max then ok (some (key, .from xs h), g) else fail .maximumSizeExceeded

def coll.Map.new {K : Type} (T : Type) (_ : coll.Key K) : Result (coll.Map K T) := ok []
/-- Returns the previous value. -/
def coll.Map.insert {K T : Type} (_ : coll.Key K) (m : coll.Map K T) (k : K) (x : T) :
    Result (Option T × coll.Map K T) :=
  ok ((m.lookup k), (m.filter (·.1 ≠ k)) ++ [(k, x)])
def coll.Map.remove {K T : Type} (_ : coll.Key K) (m : coll.Map K T) (k : K) :
    Result (Option T × coll.Map K T) :=
  ok (m.lookup k, m.filter (·.1 ≠ k))

def coll.Agenda.new (T : Type) : Result (coll.Agenda T) := ok fun _ => []
def coll.Agenda.push {T : Type} (a : coll.Agenda T) (time : Std.U64) (x : T) :
    Result (coll.Agenda T) :=
  ok (Function.update a time (a time ++ [x]))
def coll.Agenda.take {T : Type} (a : coll.Agenda T) (time : Std.U64) :
    Result (alloc.vec.Vec T × coll.Agenda T) :=
  if h : (a time).length ≤ Usize.max then ok (.from (a time) h, Function.update a time [])
  else fail .maximumSizeExceeded

/-! ### For the state file (`save.rs`): the contents as lists

The elements of the collection, each once, in some order: the Rust functions sort them, which only
makes the file the same for the same state; no theorem uses the order. -/

/-- `l` as a vector, if it is not too long. -/
def ofList {T : Type} (l : List T) : Result (alloc.vec.Vec T) :=
  if h : l.length ≤ Usize.max then ok (.from l h) else fail .maximumSizeExceeded

/-- A finite set as a list; a panic if it is infinite (the collections are finite). -/
def listOf {T : Type} (s : _root_.Set T) : Result (alloc.vec.Vec T) :=
  if hf : s.Finite then ofList hf.toFinset.toList else fail .panic

def coll.Rows.sorted (_ : coll.Key R) (s : coll.Rows R) : Result (alloc.vec.Vec R) := ofList s.toList
def coll.Set.sorted (_ : coll.Key R) (s : coll.Set R) : Result (alloc.vec.Vec R) := listOf s
/-- The rows with a number, and the number. -/
def coll.Counts.sorted (_ : coll.Key R) (c : coll.Counts R) : Result (alloc.vec.Vec (R × Std.U64)) :=
  listOf {p | c p.1 = some p.2}
/-- The times with rows, each with its rows in order. -/
def coll.Schedule.entries (_ : coll.Key R) (s : coll.Schedule R) :
    Result (alloc.vec.Vec (Std.U64 × alloc.vec.Vec R)) :=
  if hf : {t | s t ≠ []}.Finite then
    if h : ∀ t, (s t).length ≤ Usize.max then
      ofList (hf.toFinset.toList.map fun t => (t, alloc.vec.Vec.from (s t) (h t)))
    else fail .maximumSizeExceeded
  else fail .panic
/-- The times with something planned. -/
def coll.Agenda.times {T : Type} (a : coll.Agenda T) : Result (alloc.vec.Vec Std.U64) := listOf {t | a t ≠ []}
def coll.Agenda.at {T : Type} (a : coll.Agenda T) (time : Std.U64) : Result (Slice T) :=
  if h : (a time).length ≤ Usize.max then ok (.from (a time) h) else fail .maximumSizeExceeded
def coll.Map.sorted_keys {K T : Type} (_ : coll.Key K) (m : coll.Map K T) : Result (alloc.vec.Vec K) :=
  ofList (m.map (·.1))
def coll.Map.find {K T : Type} (_ : coll.Key K) (_ : core.clone.Clone T) (m : coll.Map K T) (k : K) :
    Result (Option T) := ok (m.lookup k)
def coll.MapKRows.rows_at {K : Type} (_ : coll.Key K) (_ : coll.Key R) (m : coll.Map K (coll.Rows R)) (k : K) :
    Result (alloc.vec.Vec R) := ofList (((m.lookup k).map Finset.toList).getD [])
/-- The rows of `v`, in some order (the Rust function sorts them, so that equal rows are together;
`save.rs` is right in either case). -/
def coll.sorted_rows (_ : coll.Key R) (v : alloc.vec.Vec R) : Result (alloc.vec.Vec R) := ok v
def coll.MapKVec.vec_at {K : Type} (_ : coll.Key K) (_ : core.clone.Clone R) (m : coll.Map K (alloc.vec.Vec R))
    (k : K) : Result (alloc.vec.Vec R) := ok ((m.lookup k).getD (alloc.vec.Vec.new R))

/-- `Rc::new`: shares the value; as a value, the value itself. -/
def alloc.rc.Rc.new {T : Type} (x : T) : Result (alloc.rc.Rc T) := ok x
/-- `*` on an `Rc` (`deref`): the shared value. -/
def alloc.rc.Rc.Insts.CoreOpsDerefDeref.deref {T : Type} (_A : Type) (x : alloc.rc.Rc T) : Result T := ok x
/-- `clone` of an `Rc`: shares the same value once more; as a value, the value itself. -/
def alloc.rc.Rc.Insts.CoreCloneClone.clone {T A : Type} (_ : core.alloc.AllocatorClone A) (x : alloc.rc.Rc T) :
    Result (alloc.rc.Rc T) := ok x

end
