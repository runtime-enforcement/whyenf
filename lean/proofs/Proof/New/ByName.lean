/-
  **The functions by name** (`tool.ByName`): the functions of the engine, which are called by number, give what the functions
  called by name give, and fail only if these do.
-/
import Proof.New.Loops
import Spec.OnLoaded
import Proof.Named.Monotone

namespace EnfflashVerified.New
open Aeneas Aeneas.Std Result ControlFlow enfflash_core EnfflashCore Gen
open Named (utf8 Same SameOp)
open value (Value)

/-- What the functions and aggregations by name give: `fn` and `agg`. -/
structure Gives {F : Type} (I : tool.Funs F) (funs : F) (fn : alloc.vec.Vec U8 → List Value → Value)
    (agg : alloc.vec.Vec U8 → ℕ → Multiset (List Value) → Finset (List Value)) : Prop where
  call : ∀ f args r, I.call funs f args = .ok r → r = fn f args.val
  aggregate : ∀ op m rows out, I.aggregate funs op m rows = .ok out →
    ∀ r, (∃ r' ∈ out.val, r'.val = r) ↔ r ∈ agg op m.val (rows.val.map (·.val) : List _)

/-- The name of an operator of the compiler. -/
def opName : Efc.Core.Operator → String
  | .builtin a => match a with
    | .sum => "SUM" | .avg => "AVG" | .med => "MED" | .cnt => "CNT" | .min => "MIN" | .max => "MAX" | .std => "STD"
  | .python s => s

open Classical in
/-- The meaning that they give, for the engine's proofs. -/
noncomputable def meaning (ar : String → ℕ) (fn : alloc.vec.Vec U8 → List Value → Value)
    (agg : alloc.vec.Vec U8 → ℕ → Multiset (List Value) → Finset (List Value)) : Meaning Value where
  arity := ar
  fn g xs := fn (vecIf (utf8 g)) xs
  agg op _ m X := (agg (vecIf (utf8 (opName op))) m (X.map List.ofFn)).preimage List.ofFn List.ofFn_injective.injOn

/-- Comparison and hashing of values. -/
abbrev valueKey : coll.Key Value :=
  coll.Key.Blanket value.Value.Insts.CoreCloneClone value.Value.Insts.CoreCmpOrd value.Value.Insts.CoreHashHash

/-- What the tool gives the engine. -/
def host {F : Type} (I : tool.Funs F) (funs : F) (t : load.Tables) (n : tool.Names) : Host Value where
  F := tool.ByName F
  funs := ⟨funs, t, n⟩
  key := valueKey
  rowKey := Rows.KeyInst
  calls := tool.ByName.Insts.Enfflash_coreCollFunctionsValue I
  const := value.Value.Insts.Enfflash_coreLoadConstant
  insp := value.Value.Insts.Enfflash_coreSaveInspect

theorem host_row {F : Type} (I : tool.Funs F) (funs : F) (t : load.Tables) (n : tool.Names) : (host I funs t n).row = Rows := rfl

theorem entered_event : tool.Entered.Insts.Enfflash_coreEnforcerEvent Rows.KeyInst = logEvent := rfl

theorem u8s_inj {a b : alloc.vec.Vec U8} (h : a.val = b.val) : a = b := alloc.vec.Vec.ext _ _ h

theorem eq_vecIf {v : alloc.vec.Vec U8} {s : String} (h : v.val = utf8 s) : v = vecIf (utf8 s) :=
  u8s_inj (by rw [vecIf_val (by rw [← h]; exact v.property)]; exact h)

theorem constOk : ConstOk value.Value.Insts.Enfflash_coreLoadConstant where
  int i := by
    show ok (Value.Int i) = ok (Value.Int (i64 i.val))
    congr 2
    exact (IScalar.eq_of_val_eq (i64_val ⟨by scalar_tac, by scalar_tac⟩)).symm
  bool _ := rfl
  float u f h := by
    show ok (some (Value.Float u)) = ok (some (Value.Float _))
    congr 3
    exact UScalar.eq_of_val_eq (by simpa using h)
  str v s h := by
    show value.Value.Insts.Enfflash_coreLoadConstant.str v = ok (some (Value.Str (vecIf (utf8 s))))
    unfold value.Value.Insts.Enfflash_coreLoadConstant.str
    obtain ⟨w, hw, hv⟩ := vcopy_tot (alloc.vec.Vec.deref v)
    have : w = vecIf (utf8 s) := (u8s_inj (b := v) (hv.trans (deref_val v))).trans (eq_vecIf h)
    exact ego hw (ego (x := w) rfl (by rw [this]))

theorem inspOk : InspOk value.Value.Insts.Enfflash_coreLoadConstant value.Value.Insts.Enfflash_coreSaveInspect := by
  intro v
  cases v with
  | Int i => exact ret_ok.2 rfl
  | Bool b => exact ret_ok.2 rfl
  | Float u => exact ret_ok.2 rfl
  | Str s =>
    -- (`Rc` is the identity: its `deref` and `new` are `ok`)
    refine rgo (x := s) rfl ((vcopy_ret (alloc.vec.Vec.deref s)).bind fun w hw => ret_ok.2 ?_)
    obtain rfl : w = s := u8s_inj (hw.trans (deref_val s))
    show value.Value.Insts.Enfflash_coreLoadConstant.str w = _
    unfold value.Value.Insts.Enfflash_coreLoadConstant.str
    obtain ⟨x, hx, hv⟩ := vcopy_tot (alloc.vec.Vec.deref w)
    have hv : x = w := u8s_inj (hv.trans (deref_val w))
    exact ego hx (ego (x := x) rfl (by rw [hv]))

theorem host_ok {F : Type} (I : tool.Funs F) (funs : F) (t : load.Tables) (n : tool.Names) : (host I funs t n).Ok := ⟨constOk, inspOk⟩

/-- The names `n` are those of the tests and the operators of `t`. -/
def NamesOf (t : load.Tables) (n : tool.Names) : Prop :=
  n.tests.val.map (·.val) = t.tests.val.map (fun c => utf8 (cmpName c)) ∧ n.ops.val.map (·.val) = t.operators.val.map fun o => opBytes o.1

theorem cmpName_eq (o : load.Cmp) : cmpName o = opFn (Named.readCmp o) := by cases o <;> rfl

theorem opBytes_eq {o : load.Operator} {o' : Efc.Core.Operator} (h : SameOp o o') : opBytes o = utf8 (opName o') := by
  cases o <;> cases o' <;> simp only [SameOp] at h
  · subst h; rename_i a; cases a <;> rfl
  · exact h

section
variable {F : Type} {I : tool.Funs F} {funs : F} {t : load.Tables} {n : tool.Names} {c : Efc.Core.Compiled}

theorem cast_u (f : U32) : (UScalar.cast .Usize f).val = f.val := by scalar_tac

theorem at_u {α : Type} (v : alloc.vec.Vec α) (f : U32) (hf : f.val < v.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v (UScalar.cast .Usize f) = ok v.val[f.val] :=
  (index_eq v (UScalar.cast .Usize f) (by rw [cast_u]; exact hf)).trans (by simp only [cast_u])

theorem at_out {α : Type} (v : alloc.vec.Vec α) (f : U32) (hf : ¬ f.val < v.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v (UScalar.cast .Usize f) = .fail .arrayOutOfBounds :=
  index_out v _ (by rw [cast_u]; exact hf)

theorem ulen {α : Type} (v : alloc.vec.Vec α) (n : Usize) : alloc.vec.Vec.len v = n ↔ v.val.length = n.val := by
  constructor
  · intro e; rw [← e]; simp
  · intro e; exact UScalar.eq_of_val_eq (by simpa using e)

theorem bne_len {α : Type} (v : alloc.vec.Vec α) (n : Usize) : (alloc.vec.Vec.len v != n) = true ↔ ¬ v.val.length = n.val := by
  rw [bne_iff_ne, ne_eq, ulen]

theorem two : (2#usize : Usize).val = 2 := by simp

theorem ebind {α β : Type} {m : Result α} {k k' : α → Result β} (h : ∀ x, k x = k' x) :
    (do let y ← m; k y) = (do let y ← m; k' y) := by have e : k = k' := funext h; subst e; rfl

theorem call_eq {f : U32} (args : Row Value) (hf : f.val < t.calls.val.length) :
    (host I funs t n).calls.call (host I funs t n).funs f args =
      if args.val.length = t.calls.val[f.val].2.val then (do let v ← I.call funs t.calls.val[f.val].1 args; ok (some v)) else ok none := by
  show tool.ByName.Insts.Enfflash_coreCollFunctionsValue.call I ⟨funs, t, n⟩ f args = _
  unfold tool.ByName.Insts.Enfflash_coreCollFunctionsValue.call
  refine ego rfl (ego (at_u t.calls f hf) ?_)
  generalize t.calls.val[f.val] = p
  obtain ⟨g, arity⟩ := p
  show (if (alloc.vec.Vec.len args != arity) = true then ok none else (do let v ← I.call funs g args; ok (some v))) = _
  dsimp only
  by_cases hl : args.val.length = arity.val
  · rw [if_pos hl, if_neg (fun e => (bne_len args arity).1 e hl)]
  · rw [if_neg hl, if_pos ((bne_len args arity).2 hl)]

open Classical in
theorem check_eq {f : U32} (args : Row Value) (hf : f.val < n.tests.val.length) :
    (host I funs t n).calls.check (host I funs t n).funs f args =
      if args.val.length = 2 then (do let v ← I.call funs n.tests.val[f.val] args; ok (decide (v = .Int 1#i64))) else ok false := by
  show tool.ByName.Insts.Enfflash_coreCollFunctionsValue.check I ⟨funs, t, n⟩ f args = _
  unfold tool.ByName.Insts.Enfflash_coreCollFunctionsValue.check
  dsimp only
  by_cases hl : args.val.length = 2
  · rw [if_pos hl, if_neg (fun e => (bne_len args 2#usize).1 e (hl.trans two.symm))]
    refine ego rfl (ego (at_u n.tests f hf) ?_)
    refine ebind fun v => ?_
    cases v with
    | Int i =>
      dsimp only
      split
      · have : (1#64#iscalar : I64) = 1#i64 := by first | rfl | exact IScalar.eq_of_val_eq (by decide)
        simp [this]
      · rename_i hne
        rw [decide_eq_false]
        intro e; cases e; exact hne rfl
    | Bool _ => simp
    | Float _ => simp
    | Str _ => simp
  · rw [if_neg hl, if_pos ((bne_len args 2#usize).2 fun e => hl (e.trans two))]

theorem aggregate_eq {f : U32} (rows : alloc.vec.Vec (Row Value)) (hf : f.val < t.operators.val.length)
    (hn : f.val < n.ops.val.length) :
    (host I funs t n).calls.aggregate (host I funs t n).funs f rows =
      (do let v ← I.aggregate funs n.ops.val[f.val] t.operators.val[f.val].2.2 rows; tool.of_width v t.operators.val[f.val].2.2) := by
  show tool.ByName.Insts.Enfflash_coreCollFunctionsValue.aggregate I ⟨funs, t, n⟩ f rows = _
  unfold tool.ByName.Insts.Enfflash_coreCollFunctionsValue.aggregate
  refine ego rfl (ego (at_u t.operators f hf) ?_)
  exact ego rfl (ego (at_u n.ops f hn) rfl)

theorem of_one : (Vals.of (.int 1) : Value) = .Int 1#i64 := by
  show Value.Int (i64 1) = _
  congr 1

theorem same_calls (h : Same t c) {f : ℕ} (hf : f < t.calls.val.length) :
    ∃ x, c.calls[f]? = some x ∧ t.calls.val[f].1 = vecIf (utf8 x.1) ∧ t.calls.val[f].2.val = x.2 := by
  have e := congrArg (·[f]?) h.calls
  simp only [List.getElem?_map, List.getElem?_eq_getElem hf, Option.map_some] at e
  obtain ⟨x, hx, h2⟩ := Option.map_eq_some_iff.1 e.symm
  simp only [Prod.mk.injEq] at h2
  exact ⟨x, hx, eq_vecIf h2.1.symm, h2.2.symm⟩

theorem same_tests (h : Same t c) (hn : NamesOf t n) {f : ℕ} (hf : f < n.tests.val.length) :
    ∃ op, c.tests[f]? = some op ∧ n.tests.val[f] = vecIf (utf8 (opFn op)) := by
  have hl := congrArg List.length hn.1
  simp only [List.length_map] at hl
  have e := congrArg (·[f]?) hn.1
  simp only [List.getElem?_map, List.getElem?_eq_getElem hf, List.getElem?_eq_getElem (hl ▸ hf : f < t.tests.val.length),
    Option.map_some, Option.some.injEq] at e
  refine ⟨Named.readCmp t.tests.val[f], ?_, eq_vecIf (by rw [e, cmpName_eq])⟩
  rw [← h.tests, List.getElem?_map, List.getElem?_eq_getElem (hl ▸ hf : f < t.tests.val.length)]; rfl

theorem same_ops (h : Same t c) (hn : NamesOf t n) {f : ℕ} (hf : f < t.operators.val.length) :
    ∃ x, c.operators[f]? = some x ∧ ∃ hf' : f < n.ops.val.length, n.ops.val[f] = vecIf (utf8 (opName x.1)) ∧
      t.operators.val[f].2.1.val = x.2.1 ∧ t.operators.val[f].2.2.val = x.2.2 := by
  have hl := congrArg List.length hn.2
  simp only [List.length_map] at hl
  have hf' : f < n.ops.val.length := by omega
  have e := congrArg (·[f]?) hn.2
  simp only [List.getElem?_map, List.getElem?_eq_getElem hf, List.getElem?_eq_getElem hf', Option.map_some, Option.some.injEq] at e
  have hlc := h.operators.length_eq
  have h2 := (List.forall₂_iff_get.1 h.operators).2 f hf (by omega)
  exact ⟨c.operators[f], List.getElem?_eq_getElem _, hf', eq_vecIf (e.trans (opBytes_eq h2.1)), h2.2.1, h2.2.2⟩

theorem toVec_ofFn_eq {α : Type} {m : ℕ} {l : List α} {a : Fin m → α} (h : Paper.toVec m l = some a) : List.ofFn a = l := by
  unfold Paper.toVec at h
  split at h
  · rename_i hl; subst hl; cases h; exact List.ofFn_getElem
  · cases h

open Classical in
/-- **The functions by number behave as the functions by name say.** -/
theorem byName_behaves {fn : alloc.vec.Vec U8 → List Value → Value} {agg : alloc.vec.Vec U8 → ℕ → Multiset (List Value) → Finset (List Value)}
    (hG : Gives I funs fn agg) (ar : String → ℕ) (h : Same t c) (hn : NamesOf t n) {num : Named.Numbers} (hnum : num.Of c) :
    Behaves (meaning ar fn agg) (host I funs t n) c num where
  call f args r hr := by
    by_cases hf : f.val < t.calls.val.length
    · rw [call_eq args hf] at hr
      obtain ⟨x, hx, h1, h2⟩ := same_calls h hf
      rw [hnum.fn _ _ hx, ← h2]
      split at hr
      · rename_i hl
        rw [if_pos hl]
        rcases HostMono.res_cases (I.call funs t.calls.val[f.val].1 args) with ⟨v, hc⟩ | ⟨e, hc⟩ | hc
        · have hr : ok (some v) = ok r := by rw [← hr]; exact (ego (k := fun v => ok (some v)) hc rfl).symm
          cases Result.ok_injective hr
          rw [hG.call _ _ _ hc, h1]; rfl
        · rw [hc] at hr; simp at hr
        · rw [hc] at hr; simp at hr
      · rename_i hl
        rw [if_neg hl]
        exact (Result.ok_injective hr).symm
    · exfalso
      have hr : tool.ByName.Insts.Enfflash_coreCollFunctionsValue.call I ⟨funs, t, n⟩ f args = ok r := hr
      unfold tool.ByName.Insts.Enfflash_coreCollFunctionsValue.call at hr
      have e := hr.symm.trans (ego (r := .fail .arrayOutOfBounds) rfl (ebad (at_out t.calls f hf))); simp at e
  check f args b hb := by
    by_cases hl : args.val.length = 2
    swap
    · have hb : tool.ByName.Insts.Enfflash_coreCollFunctionsValue.check I ⟨funs, t, n⟩ f args = ok b := hb
      unfold tool.ByName.Insts.Enfflash_coreCollFunctionsValue.check at hb
      dsimp only at hb
      rw [if_pos ((bne_len args 2#usize).2 fun e => hl (e.trans two))] at hb
      cases Result.ok_injective hb
      simp only [Bool.false_eq_true, false_iff, not_exists, not_and]
      intro op x y _ e; rw [e] at hl; exact absurd rfl hl
    by_cases hf : f.val < n.tests.val.length
    · rw [check_eq args hf, if_pos hl] at hb
      obtain ⟨op, hop, h1⟩ := same_tests h hn hf
      rcases HostMono.res_cases (I.call funs n.tests.val[f.val] args) with ⟨v, hc⟩ | ⟨e, hc⟩ | hc
      · have hb : ok (decide (v = Value.Int 1#i64)) = ok b := by rw [← hb]; exact (ego (k := fun v => ok (decide (v = EnfflashVerified.Value.Int 1#i64))) hc rfl).symm
        cases Result.ok_injective hb
        rw [decide_eq_true_iff, hG.call _ _ _ hc, h1, of_one]
        obtain ⟨x, y, hxy⟩ := List.length_eq_two.1 hl
        constructor
        · intro e; exact ⟨op, x, y, hop, hxy, by rw [← hxy]; exact e⟩
        · rintro ⟨op', x', y', h2, h3, h4⟩
          cases hop.symm.trans h2
          rw [h3]; exact h4
      · rw [hc] at hb; simp at hb
      · rw [hc] at hb; simp at hb
    · exfalso
      have hb : tool.ByName.Insts.Enfflash_coreCollFunctionsValue.check I ⟨funs, t, n⟩ f args = ok b := hb
      unfold tool.ByName.Insts.Enfflash_coreCollFunctionsValue.check at hb
      dsimp only at hb
      rw [if_neg (fun e => (bne_len args 2#usize).1 e (hl.trans two.symm))] at hb
      have e := hb.symm.trans (ego (r := .fail .arrayOutOfBounds) rfl (ebad (at_out n.tests f hf))); simp at e
  aggregate f rows X hX out ho r := by
    by_cases hf : f.val < t.operators.val.length
    · obtain ⟨⟨op, k, m⟩, hx, hf', h1, h2, h3⟩ := same_ops h hn hf
      rw [aggregate_eq rows hf hf'] at ho
      have hop := hnum.op _ _ hx
      dsimp only at h1 h2 h3 hop
      generalize num.op f.val = q at X hX hop ⊢
      subst hop
      dsimp only at X hX ⊢
      have hrows : X.map List.ofFn = ((rows.val.map (·.val) : List _) : Multiset (List Value)) := by
        have hb := congrArg (Multiset.map fun o : Option (Fin k → Value) => (o.map List.ofFn).getD []) hX
        rw [Multiset.map_map, Multiset.map_coe, List.map_map] at hb
        rw [show X.map List.ofFn = X.map ((fun o : Option (Fin k → Value) => (o.map List.ofFn).getD []) ∘ some) from rfl, hb]
        congr 1
        refine List.map_congr_left fun x hx => ?_
        have : Paper.toVec k x.val ∈ X.map some := by
          rw [hX]; exact Multiset.mem_coe.2 (List.mem_map.2 ⟨x, hx, rfl⟩)
        obtain ⟨a, -, ha⟩ := Multiset.mem_map.1 this
        simp only [Function.comp, ← ha, Option.map_some, Option.getD_some]
        exact toVec_ofFn_eq ha.symm
      rcases HostMono.res_cases (I.aggregate funs n.ops.val[f.val] t.operators.val[f.val].2.2 rows) with ⟨v, hc⟩ | ⟨e, hc⟩ | hc
      · have ho : tool.of_width v t.operators.val[f.val].2.2 = ok out := by rw [← ho]; exact (ego (k := fun v => tool.of_width v t.operators.val[f.val].2.2) hc rfl).symm
        have hw := (of_width_ret v t.operators.val[f.val].2.2).may.eq_ok ho
        have hv := hG.aggregate _ _ _ _ hc
        rw [h1, h3] at hv
        have key : (∃ r' ∈ out.val, r'.val = r) ↔ r ∈ agg (vecIf (utf8 (opName op))) m (X.map List.ofFn) ∧ r.length = m := by
          rw [hrows, ← hv r]
          constructor
          · rintro ⟨r', h4, rfl⟩
            obtain ⟨h5, h6⟩ := (hw r').1 h4
            exact ⟨⟨r', h5, rfl⟩, h6.trans h3⟩
          · rintro ⟨⟨r', h4, rfl⟩, h5⟩
            exact ⟨r', (hw r').2 ⟨h4, h5.trans h3.symm⟩, rfl⟩
        rw [key]
        constructor
        · rintro ⟨h4, h5⟩
          refine ⟨op, ⟨_, hx⟩, ?_⟩
          subst h5
          exact ⟨fun i => r[i.val], (Finset.mem_preimage (hf := List.ofFn_injective.injOn)).2 (by rw [List.ofFn_getElem]; exact h4), (List.ofFn_getElem).symm⟩
        · rintro ⟨op', ⟨a, h4⟩, w, h5, rfl⟩
          cases hx.symm.trans h4
          exact ⟨(Finset.mem_preimage (hf := List.ofFn_injective.injOn)).1 h5, by simp⟩
      · rw [hc] at ho; simp at ho
      · rw [hc] at ho; simp at ho
    · exfalso
      have ho : tool.ByName.Insts.Enfflash_coreCollFunctionsValue.aggregate I ⟨funs, t, n⟩ f rows = ok out := ho
      unfold tool.ByName.Insts.Enfflash_coreCollFunctionsValue.aggregate at ho
      have e := ho.symm.trans (ego (r := .fail .arrayOutOfBounds) rfl (ebad (at_out t.operators f hf))); simp at e

/-- Each error of a function by number is one of a function by name, or a size beyond 64 bits. -/
theorem byName_reports (h : Same t c) (hn : NamesOf t n)
    (hends : (∀ f args, I.call funs f args ≠ .div) ∧ ∀ op m rows, I.aggregate funs op m rows ≠ .div) :
    Reports (host I funs t n) (Dom.ofC c)
      {e | (∃ f args, I.call funs f args = .fail e) ∨ (∃ op m rows, I.aggregate funs op m rows = .fail e) ∨ Stop e} where
  call f a hd := by
    have hf : f.val < t.calls.val.length := by
      have := congrArg List.length h.calls; simp only [List.length_map] at this; have hd : f.val < c.calls.length := hd; omega
    rw [call_eq a hf]
    split
    · rcases HostMono.res_cases (I.call funs t.calls.val[f.val].1 a) with ⟨v, hc⟩ | ⟨e, hc⟩ | hc
      · exact .inl ⟨some v, ego hc rfl⟩
      · exact .inr ⟨e, .inl ⟨_, _, hc⟩, ebad hc⟩
      · exact absurd hc (hends.1 _ _)
    · exact .inl ⟨none, rfl⟩
  check f a hd := by
    have hf : f.val < n.tests.val.length := by
      have h1 := congrArg List.length h.tests; have h2 := congrArg List.length hn.1
      simp only [List.length_map] at h1 h2; have hd : f.val < c.tests.length := hd; omega
    rw [check_eq a hf]
    split
    · rcases HostMono.res_cases (I.call funs n.tests.val[f.val] a) with ⟨v, hc⟩ | ⟨e, hc⟩ | hc
      · exact .inl ⟨_, ego hc rfl⟩
      · exact .inr ⟨e, .inl ⟨_, _, hc⟩, ebad hc⟩
      · exact absurd hc (hends.1 _ _)
    · exact .inl ⟨false, rfl⟩
  aggregate f a hd := by
    have hf : f.val < t.operators.val.length := by
      rw [h.operators.length_eq]; exact hd
    obtain ⟨-, -, hf', -⟩ := same_ops h hn hf
    rw [aggregate_eq a hf hf']
    rcases HostMono.res_cases (I.aggregate funs n.ops.val[f.val] t.operators.val[f.val].2.2 a) with ⟨v, hc⟩ | ⟨e, hc⟩ | hc
    · rcases ret_iff.1 (of_width_ret v t.operators.val[f.val].2.2) with ⟨x, hx, -⟩ | ⟨e, he, hs⟩
      · exact .inl ⟨x, ego hc hx⟩
      · exact .inr ⟨e, .inr (.inr hs), ego hc he⟩
    · exact .inr ⟨e, .inr (.inl ⟨_, _, _, hc⟩), ebad hc⟩
    · exact absurd hc (hends.2 _ _ _)

end

end EnfflashVerified.New
