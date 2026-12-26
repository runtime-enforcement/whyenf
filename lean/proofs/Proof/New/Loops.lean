/-
  **The small loops of the tool** (`enfflash/core/src/tool.rs`): copying names and values, naming the commands of a step,
  the events of an entry, and the names of the program's tests and aggregations.
-/
import EnfflashCore.Extracted.Funs
import EnfflashCore.Eval
import EnfflashCore.TableParts
import Proof.New.Total
import Proof.New.Value

namespace EnfflashVerified.New
open Aeneas Aeneas.Std Result ControlFlow enfflash_core EnfflashCore

theorem slen {α : Type} (s : Slice α) (i : Usize) : i < Slice.len s ↔ i.val < s.val.length := by
  constructor <;> intro h <;> scalar_tac

theorem sidx {α : Type} (s : Slice α) (i : Usize) (h : i.val < s.val.length) : Slice.index_usize s i = ok s.val[i.val] := by
  unfold Slice.index_usize; simp [h]

/-- What an index beyond the end gives. -/
theorem index_out {α : Type} (v : alloc.vec.Vec α) (i : Usize) (h : ¬ i.val < v.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = .fail .arrayOutOfBounds := by
  rw [alloc.vec.Vec.index_slice_index]
  unfold alloc.vec.Vec.index_usize
  have : v.val[i.val]? = none := List.getElem?_eq_none (by omega)
  simp [this]

theorem copy_tot (s : Slice U8) : Tot (tool.copy s) fun v => v.val = s.val := by
  have hl : s.val.length ≤ Usize.max := s.property
  unfold tool.copy tool.copy_loop
  refine tot_push_loop s.val (fun v i h hv => ?_) fun v i h => ?_
  · unfold tool.copy_loop.body
    simp only [(slen s i).2 h, if_true]
    exact tgo (sidx s i h) (tot_step hl h hv rfl)
  · unfold tool.copy_loop.body
    simp only [(slen s i).not.2 (by omega), if_false]
    exact tot_ok rfl

theorem vcopy_tot (s : Slice U8) : Tot (value.copy s) fun v => v.val = s.val := by
  have hl : s.val.length ≤ Usize.max := s.property
  unfold value.copy value.copy_loop
  refine tot_push_loop s.val (fun v i h hv => ?_) fun v i h => ?_
  · unfold value.copy_loop.body
    simp only [(slen s i).2 h, if_true]
    exact tgo (sidx s i h) (tot_step hl h hv rfl)
  · unfold value.copy_loop.body
    simp only [(slen s i).not.2 (by omega), if_false]
    exact tot_ok rfl

theorem vcopy_ret (s : Slice U8) : Ret (value.copy s) fun v => v.val = s.val := (vcopy_tot s).ret

theorem word_tot (s : Slice U8) : Tot (tool.word s) fun v => v.val = s.val := by
  have hl : s.val.length ≤ Usize.max := s.property
  unfold tool.word tool.word_loop
  refine tot_push_loop s.val (fun v i h hv => ?_) fun v i h => ?_
  · unfold tool.word_loop.body
    simp only [(slen s i).2 h, if_true]
    exact tgo (sidx s i h) (tot_step hl h hv rfl)
  · unfold tool.word_loop.body
    simp only [(slen s i).not.2 (by omega), if_false]
    exact tot_ok rfl

theorem word_ret (s : Slice U8) : Ret (tool.word s) fun v => v.val = s.val := (word_tot s).ret

/-- The rows of the tool: vectors of values. -/
abbrev Rows : coll.Tuple value.Row value.Value := value.Row.Insts.Enfflash_coreCollTupleValue

theorem cells_tot (r : value.Row) : Tot (tool.cells Rows r) fun v => v = r := by
  unfold tool.cells tool.cells_loop
  have hl : (alloc.vec.Vec.deref r).val.length ≤ Usize.max := (alloc.vec.Vec.deref r).property
  refine tgo (x := alloc.vec.Vec.deref r) rfl (Tot.mono (p := fun v => v.val = (alloc.vec.Vec.deref r).val) ?_ fun v hv => alloc.vec.Vec.ext _ _ (hv.trans (deref_val r)))
  refine tot_push_loop (alloc.vec.Vec.deref r).val (fun v i h hv => ?_) fun v i h => ?_
  · unfold tool.cells_loop.body
    simp only [(slen (alloc.vec.Vec.deref r) i).2 h, if_true]
    exact tgo (sidx _ i h) (tgo rfl (tot_step hl h hv rfl))
  · unfold tool.cells_loop.body
    simp only [(slen (alloc.vec.Vec.deref r) i).not.2 (by omega), if_false]
    exact tot_ok rfl

/-- The commands of a step, by names. -/
theorem named_tot (names : alloc.vec.Vec (alloc.vec.Vec U8)) (xs : alloc.vec.Vec (U32 × value.Row))
    (h : ∀ x ∈ xs.val, x.1.val < names.val.length) :
    Tot (tool.named Rows names xs) fun out => out.val = xs.val.map fun x => (names.val.getD x.1.val (alloc.vec.Vec.new U8), x.2) := by
  unfold tool.named tool.named_loop
  have hl : (xs.val.map fun x => (names.val.getD x.1.val (alloc.vec.Vec.new U8), x.2)).length ≤ Usize.max := by
    rw [List.length_map]; exact xs.property
  refine tot_push_loop _ (fun v i hi hv => ?_) fun v i hi => ?_
  · have hi0 := hi
    rw [List.length_map] at hi
    unfold tool.named_loop.body
    simp only [(lt_len xs i).2 hi, if_true]
    refine tgo (index_eq xs i hi) ?_
    have hx := h _ (List.getElem_mem hi)
    rcases hp : xs.val[i.val] with ⟨p, r⟩
    rw [hp] at hx
    dsimp only at hx ⊢
    have hc : (UScalar.cast .Usize p).val = p.val := by scalar_tac
    refine tgo (x := UScalar.cast .Usize p) rfl (tgo (index_eq names _ (by rw [hc]; exact hx)) ?_)
    refine (copy_tot _).bind fun v1 hv1 => (cells_tot r).bind fun v2 hv2 => ?_
    refine tot_step hl hi0 hv ?_
    have : v1 = names.val[p.val] := alloc.vec.Vec.ext _ _ (by rw [hv1, deref_val]; simp only [hc])
    rw [List.getElem_map, hp, hv2, this]
    dsimp only
    rw [List.getD_eq_getElem _ _ hx]
  · rw [List.length_map] at hi
    unfold tool.named_loop.body
    simp only [(lt_len xs i).not.2 (by omega), if_false]
    exact tot_ok rfl

/-- If it returns, all numbers are in the table. -/
theorem named_may (names : alloc.vec.Vec (alloc.vec.Vec U8)) (xs : alloc.vec.Vec (U32 × value.Row)) :
    May (tool.named Rows names xs) fun _ => ∀ x ∈ xs.val, x.1.val < names.val.length := by
  unfold tool.named tool.named_loop
  refine May.loop (fun x => ∀ j (h : j < xs.val.length), j < x.2.val → xs.val[j].1.val < names.val.length) _ ?_ (by intro j _ h; simp at h)
  rintro ⟨out, i⟩ hI
  dsimp only at hI
  unfold tool.named_loop.body
  dsimp only
  by_cases hi : i.val < xs.val.length
  · simp only [(lt_len _ i).2 hi, if_true]
    refine mgo (index_eq xs i hi) ?_
    rcases hp : xs.val[i.val] with ⟨p, r⟩
    have hc : (UScalar.cast .Usize p).val = p.val := by scalar_tac
    refine mgo (x := UScalar.cast .Usize p) rfl ?_
    refine May.bind (p := fun _ => p.val < names.val.length) (may_of_eq_ok fun v hv => ?_) fun v hv => ?_
    · by_contra hn
      rw [index_out names _ (by rw [hc]; exact hn)] at hv; simp at hv
    refine (may_true _).bind fun _ _ => (may_true _).bind fun _ _ => (may_true _).bind fun _ _ => ?_
    refine (tot_succ i (by have := xs.property; omega)).ret.may.bind fun j hj => may_ok.2 ?_
    intro k hk hkj
    dsimp only at hkj
    rcases Nat.lt_or_ge k i.val with h | h
    · exact hI k hk h
    · obtain rfl : k = i.val := by omega
      rw [hp]; exact hv
  · simp only [(lt_len _ i).not.2 hi, if_false]
    refine may_ok.2 fun x hx => ?_
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
    exact hI j hj (by omega)

/-- The events of an entry, taken out of its vector. -/
theorem begin_tot (evs : alloc.vec.Vec (alloc.vec.Vec U8 × alloc.vec.Vec value.Value)) :
    Tot (tool.Tool.begin_loop Rows evs (alloc.vec.Vec.new (tool.Entered value.Row)) 0#usize) fun out => out.val = evs.val := by
  unfold tool.Tool.begin_loop
  refine Tot.loop (fun x => x.2.2.val ≤ evs.val.length ∧ x.1.val.drop x.2.2.val = evs.val.drop x.2.2.val ∧ x.1.val.length = evs.val.length ∧
    x.2.1.val = evs.val.take x.2.2.val) (fun x => evs.val.length - x.2.2.val) _ ?_ ⟨by simp, by simp, rfl, rfl⟩
  rintro ⟨es, out, i⟩ ⟨hi, hd, hl, ho⟩
  dsimp only at hi hd hl ho
  unfold tool.Tool.begin_loop.body
  dsimp only
  by_cases h : i.val < evs.val.length
  · have h' : i.val < es.val.length := by omega
    have hol : out.val.length = i.val := (congrArg List.length ho).trans ((List.length_take (l := evs.val)).trans (by omega))
    have hget : es.val[i.val] = evs.val[i.val] := by
      have := congrArg (fun l => l[0]?) hd
      simpa [List.getElem?_drop, h, h'] using this
    simp only [(lt_len _ i).2 h', if_true]
    refine tgo (index_mut_eq es i h') ?_
    rcases hp : es.val[i.val] with ⟨n, a⟩
    dsimp only [core.mem.replace]
    have h2 : i.val < (es.set i (alloc.vec.Vec.new U8, a)).val.length := by simpa using h'
    refine tgo (index_mut_eq _ i h2) ?_
    have hp2 : (es.set i (alloc.vec.Vec.new U8, a)).val[i.val] = (alloc.vec.Vec.new U8, a) := by simp
    rw [hp2]
    refine tgo (x := a) rfl ((tot_push _ _ (by have := evs.property; omega)).bind fun v' hv' => (tot_succ i (by have := evs.property; omega)).bind fun j hj => tot_ok ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩)
    · dsimp only; omega
    · dsimp only
      rw [hj]
      have h3 : ∀ (l : List (alloc.vec.Vec U8 × alloc.vec.Vec value.Value)) x y, ((l.set i.val x).set i.val y).drop (i.val + 1) = l.drop (i.val + 1) := by
        intro l x y; simp [List.drop_set]
      rw [alloc.vec.Vec.set_val_eq, alloc.vec.Vec.set_val_eq, h3]
      have := congrArg (List.drop 1) hd
      simpa [List.drop_drop] using this
    · simp [hl]
    · dsimp only
      rw [hv', ho, hj, ← List.take_append_getElem h, ← hget, hp]
      rfl
    · dsimp only; omega
  · simp only [(lt_len _ i).not.2 (show ¬ i.val < es.val.length by omega), if_false]
    refine tot_ok ?_
    show out.val = evs.val
    rw [ho, List.take_of_length_le (by omega)]

/-- The names of the comparisons. -/
def cmpName : load.Cmp → String
  | .Eq => "eq" | .Neq => "neq" | .Lt => "lt" | .Le => "leq" | .Gt => "gt" | .Ge => "geq"

theorem cmp_tot (c : load.Cmp) : Tot (tool.cmp_name c) fun v => v.val = Named.utf8 (cmpName c) := by
  cases c <;> exact tgo rfl ((word_tot _).mono fun v hv => hv.trans (by decide))

/-- The names of the built-in aggregations. -/
def aggName : load.AggOp → String
  | .Sum => "SUM" | .Avg => "AVG" | .Med => "MED" | .Cnt => "CNT" | .Min => "MIN" | .Max => "MAX" | .Std => "STD"

theorem agg_tot (c : load.AggOp) : Tot (tool.agg_name c) fun v => v.val = Named.utf8 (aggName c) := by
  cases c <;> exact tgo rfl ((word_tot _).mono fun v hv => hv.trans (by decide))

/-- The name of an operator, as bytes. -/
def opBytes : load.Operator → List U8
  | .Builtin a => Named.utf8 (aggName a)
  | .Python n => n.val

/-- The names of the tests and of the operators, by number. -/
theorem names_tot (t : load.Tables) : Tot (tool.names_of t) fun n =>
    n.tests.val.map (·.val) = t.tests.val.map (fun c => Named.utf8 (cmpName c)) ∧
    n.ops.val.map (·.val) = t.operators.val.map fun o => opBytes o.1 := by
  have key : ∀ {α : Type} (xs : alloc.vec.Vec α) (g : α → List U8) {γ : Type} (post : γ → Prop)
      {body : alloc.vec.Vec (alloc.vec.Vec U8) × Usize → Result (ControlFlow (alloc.vec.Vec (alloc.vec.Vec U8) × Usize) γ)}
      (_ : ∀ (s : alloc.vec.Vec (alloc.vec.Vec U8)) (i : Usize) (h : i.val < xs.val.length), s.val.length = i.val →
        Tot (body (s, i)) fun r => ∃ s' j v, r = .cont (s', j) ∧ j.val = i.val + 1 ∧ s'.val = s.val ++ [v] ∧ v.val = g xs.val[i.val])
      (_ : ∀ (s : alloc.vec.Vec (alloc.vec.Vec U8)) (i : Usize), i.val = xs.val.length → s.val.map (·.val) = xs.val.map g →
        Tot (body (s, i)) fun r => ∃ y, r = .done y ∧ post y),
      Tot (Std.loop body (alloc.vec.Vec.new (alloc.vec.Vec U8), 0#usize)) post := by
    intro α xs g γ post body hs he
    refine Tot.loop (fun x => x.2.val ≤ xs.val.length ∧ x.1.val.map (·.val) = (xs.val.take x.2.val).map g)
      (fun x => xs.val.length - x.2.val) _ ?_ ⟨by simp, by simp⟩
    rintro ⟨s, i⟩ ⟨hi, hI⟩
    dsimp only at hi hI
    by_cases h : i.val < xs.val.length
    · have hl := congrArg List.length hI
      simp only [List.length_map, List.length_take] at hl
      refine (hs s i h (by omega)).mono ?_
      rintro r ⟨s', j, v, rfl, hj, hs', hv⟩
      refine ⟨⟨by dsimp only; omega, ?_⟩, by dsimp only; omega⟩
      dsimp only
      rw [hs', List.map_append, hI, hj, ← List.take_append_getElem h, List.map_append, List.map_singleton, List.map_singleton, hv]
    · have : i.val = xs.val.length := by omega
      refine (he s i this (by rw [hI, this, List.take_length])).mono ?_
      rintro r ⟨y, rfl, hy⟩; exact hy
  unfold tool.names_of
  refine Tot.bind (p := fun x => x.1 = t.operators ∧ x.2.val.map (·.val) = t.tests.val.map fun c => Named.utf8 (cmpName c)) ?_ ?_
  · unfold tool.names_of_loop0
    refine key t.tests (fun c => Named.utf8 (cmpName c)) _ (fun s i h hl => ?_) fun s i h hm => ?_
    · unfold tool.names_of_loop0.body
      simp only [(lt_len t.tests i).2 h, if_true]
      have hm : t.tests.val.length ≤ Usize.max := t.tests.property
      refine tgo (index_eq _ i h) ((cmp_tot _).bind fun v hv => ?_)
      exact (tot_push s v (by omega)).bind fun s' hs' => (tot_succ i (by omega)).bind fun j hj => tot_ok ⟨_, _, _, rfl, hj, hs', hv⟩
    · unfold tool.names_of_loop0.body
      simp only [(lt_len t.tests i).not.2 (by omega), if_false]
      exact tot_ok ⟨_, rfl, rfl, hm⟩
  rintro ⟨ops, tests⟩ ⟨h1, h2⟩
  dsimp only at h1 h2
  subst h1
  refine Tot.bind (p := fun x => x.val.map (·.val) = t.operators.val.map fun o => opBytes o.1) ?_ fun x hx => tot_ok ⟨h2, hx⟩
  unfold tool.names_of_loop1
  refine key t.operators (fun o => opBytes o.1) _ (fun s i h hl => ?_) fun s i h hm => ?_
  · unfold tool.names_of_loop1.body
    simp only [(lt_len t.operators i).2 h, if_true]
    have hm : t.operators.val.length ≤ Usize.max := t.operators.property
    refine tgo (index_eq _ i h) ?_
    rcases hp : t.operators.val[i.val] with ⟨o, a, b⟩
    dsimp only
    refine Tot.bind (p := fun s' => ∃ v, s'.val = s.val ++ [v] ∧ v.val = opBytes o) ?_ fun s' ⟨v, hs', hv⟩ =>
      (tot_succ i (by omega)).bind fun j hj => tot_ok ⟨_, _, v, rfl, hj, hs', hv⟩
    cases o with
    | Builtin a => exact (agg_tot a).bind fun v hv => (tot_push s v (by omega)).mono fun s' hs' => ⟨v, hs', hv⟩
    | Python n => exact (word_tot _).bind fun v hv => (tot_push s v (by omega)).mono fun s' hs' => ⟨v, hs', hv.trans (deref_val n)⟩
  · unfold tool.names_of_loop1.body
    simp only [(lt_len t.operators i).not.2 (by omega), if_false]
    exact tot_ok ⟨_, rfl, hm⟩

/-- The rows with `w` values. -/
theorem of_width_ret (rows : alloc.vec.Vec (alloc.vec.Vec value.Value)) (w : Usize) :
    Ret (tool.of_width rows w) fun out => ∀ r, r ∈ out.val ↔ r ∈ rows.val ∧ r.val.length = w.val := by
  unfold tool.of_width tool.of_width_loop
  refine Ret.loop (fun x => x.2.2.val ≤ rows.val.length ∧ x.1.val.length = rows.val.length ∧
    x.1.val.drop x.2.2.val = rows.val.drop x.2.2.val ∧ ∀ r, r ∈ x.2.1.val ↔ r ∈ rows.val.take x.2.2.val ∧ r.val.length = w.val)
    (fun x => rows.val.length - x.2.2.val) _ ?_ ⟨by simp, rfl, rfl, by simp [alloc.vec.Vec.new]⟩
  rintro ⟨rs, kept, i⟩ ⟨hi, hl, hd, hk⟩
  dsimp only at hi hl hd hk
  unfold tool.of_width_loop.body
  by_cases h : i.val < rows.val.length
  · have h' : i.val < rs.val.length := by omega
    have hget : rs.val[i.val] = rows.val[i.val] := by
      have := congrArg (fun l => l[0]?) hd
      simpa [List.getElem?_drop, h, h'] using this
    simp only [(lt_len _ i).2 h', if_true]
    refine rgo (index_mut_eq rs i h') ?_
    simp only [core.mem.replace]
    refine Ret.bind (p := fun x : alloc.vec.Vec (alloc.vec.Vec value.Value) × alloc.vec.Vec (alloc.vec.Vec value.Value) =>
      x.1 = rs.set i (alloc.vec.Vec.new value.Value) ∧
        ∀ r, r ∈ x.2.val ↔ r ∈ rows.val.take (i.val + 1) ∧ r.val.length = w.val) ?_ ?_
    · have hlen : alloc.vec.Vec.len rs.val[i.val] = w ↔ rows.val[i.val].val.length = w.val := by
        rw [← hget]
        constructor
        · intro e; rw [← e]; simp
        · intro e; exact UScalar.eq_of_val_eq (by simpa using e)
      refine rgo_if (fun hw => ?_) (fun hw => ?_)
      · refine (ret_push _ _).bind fun k hk' => ret_ok.2 ⟨rfl, fun r => ?_⟩
        have hw := hlen.1 hw
        rw [hk', ← List.take_append_getElem h, List.mem_append, List.mem_append, hk, hget, List.mem_singleton]
        constructor
        · rintro (⟨a, b⟩ | rfl)
          · exact ⟨.inl a, b⟩
          · exact ⟨.inr rfl, hw⟩
        · rintro ⟨a | rfl, b⟩
          · exact .inl ⟨a, b⟩
          · exact .inr rfl
      · refine ret_ok.2 ⟨rfl, fun r => ?_⟩
        have hw := fun e => hw (hlen.2 e)
        rw [← List.take_append_getElem h, List.mem_append, hk, List.mem_singleton]
        constructor
        · rintro ⟨a, b⟩; exact ⟨.inl a, b⟩
        · rintro ⟨a | rfl, b⟩
          · exact ⟨a, b⟩
          · exact absurd b hw
    · rintro ⟨rs', k'⟩ ⟨rfl, hk'⟩
      refine (ret_succ i).bind fun j hj => ret_ok.2 ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
      · dsimp only; omega
      · simp [hl]
      · dsimp only
        rw [hj]
        rw [alloc.vec.Vec.set_val_eq, List.drop_set_of_lt (by omega)]
        have := congrArg (List.drop 1) hd
        simpa [List.drop_drop] using this
      · dsimp only; rw [hj]; exact hk'
      · dsimp only; omega
  · simp only [(lt_len _ i).not.2 (show ¬ i.val < rs.val.length by omega), if_false]
    refine ret_ok.2 fun r => ?_
    rw [hk, List.take_of_length_le (by omega)]

end EnfflashVerified.New
