/-
  The assumptions of the theorems can hold together (`example_ok`). There are finitely many values (`finite_value`).
-/
import Proof.New.Bridge.Traces

namespace EnfflashVerified.Bridge
open Aeneas Aeneas.Std
open Classical
open Named (utf8)

theorem small {n : ℕ} (h : n ≤ 4294967295) : n ≤ Usize.max := by scalar_tac

theorem str_ne {s s' : String} (h : (utf8 s).length ≤ 4294967295) (h' : (utf8 s').length ≤ 4294967295) (hn : s ≠ s') :
    str s ≠ str s' := fun e => hn (utf8_inj (by rw [← str_val (small h), ← str_val (small h'), e]))

/-! ## The values -/

theorem finite_vec {α : Type} [Finite α] : Finite (alloc.vec.Vec α) := by
  have : Finite {l : List α // l.length ≤ Usize.max} := (List.finite_length_le α Usize.max).to_subtype
  exact Finite.of_injective (fun v : alloc.vec.Vec α => (⟨v.val, v.property⟩ : {l : List α // l.length ≤ Usize.max}))
    fun a b h => (alloc.vec.Vec.eq_iff _ _).2 (congrArg Subtype.val h)

theorem finite_u8 : Finite U8 := Finite.of_injective (fun x : U8 => x.bv) fun a b h => by cases a; cases b; simp_all
theorem finite_u64 : Finite U64 := Finite.of_injective (fun x : U64 => x.bv) fun a b h => by cases a; cases b; simp_all
theorem finite_i64 : Finite I64 := Finite.of_injective (fun x : I64 => x.bv) fun a b h => by cases a; cases b; simp_all

/-- **There are finitely many values.** -/
theorem finite_value : Finite Value := by
  have := finite_u8; have := finite_u64; have := finite_i64; have := finite_vec (α := U8)
  refine Finite.of_injective (β := I64 ⊕ Bool ⊕ U64 ⊕ alloc.vec.Vec U8) (fun
    | .Int i => .inl i | .Bool b => .inr (.inl b) | .Float u => .inr (.inr (.inl u)) | .Str s => .inr (.inr (.inr s))) ?_
  intro a b h
  cases a <;> cases b <;> simp_all

/-! ## An example -/

/-- `eq`, `geq`; every other function gives its first argument. Aggregations say whether there is a row. -/
noncomputable def exM : Meaning where
  fn f args :=
    if f = str "eq" then match args with | [x, y] => if x = y then .Int 1#i64 else .Int 0#i64 | _ => .Int 0#i64
    else if f = str "geq" then
      match args with | [.Int a, .Int b] => if b.val ≤ a.val then .Int 1#i64 else .Int 0#i64 | _ => .Int 0#i64
    else args.headD (.Int 0#i64)
  agg _ m rows := if m = 1 ∧ rows ≠ 0 then {[.Bool true]} else ∅

theorem exM_eq_geq : (∀ x y, exM.fn (str "eq") [x, y] = .Int 1#i64 ↔ x = y) ∧
    ∀ a b : I64, exM.fn (str "geq") [.Int a, .Int b] = .Int 1#i64 → b.val ≤ a.val := by
  have h1 : str "geq" ≠ str "eq" := str_ne (by decide +kernel) (by decide +kernel) (by decide)
  have h01 : (0#i64 : I64) ≠ 1#i64 := by decide
  refine ⟨fun x y => ?_, fun a b h => ?_⟩
  · by_cases h : x = y <;> simp [exM, h, h01]
  · by_contra hc; simp [exM, h1, hc, h01] at h

theorem exM_ok : exM.Ok := ⟨exM_eq_geq.1, fun a b _ _ => exM_eq_geq.2 a b⟩

noncomputable def exI : Funs Unit where
  call _ f args := .ok (exM.fn f args.val)
  aggregate _ _ m rows := .ok (if m.val = 1 ∧ rows.val ≠ [] then
    alloc.vec.Vec.from [alloc.vec.Vec.from [.Bool true] (small (by simp))] (small (by simp)) else alloc.vec.Vec.new _)

/-- The event `a()` at each time. -/
def exLog (n : ℕ) : Entry := ⟨n, alloc.vec.Vec.from [(str "a", alloc.vec.Vec.new Value)] (small (by simp))⟩

/-- **The assumptions on the functions and on the log can hold together.** -/
theorem example_ok : exM.Ok ∧ exI.Give () exM ∧ ∀ t, ∃ n, ¬ (exLog n).isTick ∧ t < timeAt exLog n := by
  have h4 : str "a" ≠ str "tick" := str_ne (by decide +kernel) (by decide +kernel) (by decide)
  refine ⟨exM_ok, ⟨?_, ?_, ?_⟩, ?_⟩
  · exact ⟨fun _ _ => by simp [exI], fun _ _ _ => by simp [exI]⟩
  · intro f args r h; simpa [exI] using h.symm
  · intro op m rows out h r
    simp only [exI, Result.ok.injEq] at h
    subst h
    by_cases hc : m.val = 1 ∧ rows.val ≠ []
    · have : (rows.val.map (·.val) : Multiset (List Value)) ≠ 0 := by simpa using hc.2
      simp only [hc, exM, ne_eq, not_false_eq_true, and_self, if_true, alloc.vec.Vec.from_val]
      have h5 : ∀ x : List Value, r = x ↔ x = r := fun _ => eq_comm
      simp [this, h5]
    · have : ¬ (m.val = 1 ∧ (rows.val.map (·.val) : Multiset (List Value)) ≠ 0) := by simpa using hc
      simp only [exM, this, hc, if_false]; simp
  · refine fun t => ⟨t + 1, fun h => h4 ?_, (Nat.lt_succ_self t).trans_le (ts_le_timeAt exLog (t + 1))⟩
    simpa [Entry.isTick, exLog] using h

end EnfflashVerified.Bridge
#print axioms EnfflashVerified.Bridge.example_ok
#print axioms EnfflashVerified.Bridge.exM_ok
