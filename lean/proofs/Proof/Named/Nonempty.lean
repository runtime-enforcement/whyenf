/-
  **The assumptions of `Enforces` and `RunsEF` can hold**, for the values of the compiler: for a signature whose strict
  functions have arguments (`StrictArgs`) there is a `Meaning` with `Meaning.Ok` and `Meaning.Geq` (`meaning_exists`);
  for every meaning, program and numbers there is a host whose functions behave as it says and end, and whose constants
  are read as asked (`host_exists`); and there is a log in which time passes every bound (`log_exists`).
  `host_exists` still assumes that Lean's floats with the same bits are equal (`Float` is opaque in Lean).
-/
import Proof.Named.IdealHost
import Proof.Named.Bytes.Reads
import Proof.Nonvacuous
import Proof.AlgRun

namespace EnfflashVerified.Gen
open Named Aeneas Aeneas.Std enfflash_core

/-- The constants of the program: an integer, a truth value, the float with these bits, the string with these bytes. -/
noncomputable def constant : load.Constant V where
  int i := .ok (.int i.val)
  bool b := .ok (.bool b)
  float u := .ok ((the fun x : Float => x.toBits.toNat = u.val).map .float)
  str v := .ok ((the fun s : String => utf8 s = v.val).map .str)

/-- What a value is in the state file (`impl Inspect for Value`): the inverse of `constant`. The Rust code has no
    integers beyond 64 bits. -/
noncomputable def inspect : save.Inspect V where
  view
    | .int i => do let i ← IScalar.tryMk .I64 i; .ok (.Int i)
    | .bool b => .ok (.Bool b)
    | .float x => do let u ← u64Of x.toBits.toNat; .ok (.Float u)
    | .str s => do let v ← vecOf (utf8 s); .ok (.Str v)

end EnfflashVerified.Gen

namespace EnfflashVerified.Gen.OnLoaded
open Named Aeneas Aeneas.Std EnfflashCore
open Classical

theorem meaning_exists {sg : Efc.Sig} (h : Nonvacuous.StrictArgs sg) : ∃ M : Meaning V, M.Ok sg ∧ M.Geq := by
  have hI := Nonvacuous.interpOk_std h
  refine ⟨⟨fun g => match sg.find? g with | some (.func fn) => fn.arity | _ => 0, Nonvacuous.fnV, fun _ _ _ _ => ∅⟩,
    ⟨fun g fn hg => by simp only [hg], fun x y => ?_, hI.stable⟩, fun a b hab => ?_⟩
  · exact (hI.cmp .eq x y).symm.trans (hI.eq x y)
  · exact Nonvacuous.std_ge a b ((hI.cmp .ge _ _).2 hab)

theorem host_exists (M : Meaning V) (l : Efc.Core.Loaded) (num : Numbers) :
    ∃ H : Host V, Ideal.Behaves M H l num ∧ H.const = constant ∧ H.insp = inspect := by
  let Agg (f : U32) (rows out : alloc.vec.Vec (Row V)) : Prop :=
    ∀ r, (∃ r' ∈ out.val, r'.val = r) ↔ ∃ op, l.operators[f.val]? = some op ∧
      r ∈ M.agg op (num.op f.val).1 (num.op f.val).2 (rows.val.map (·.val) : List (List V)) ∧ r.length = (num.op f.val).2
  let J : enfflash_core.coll.Functions Unit V :=
    { call := fun _ f args => .ok (if args.val.length = (num.fn f.val).2 then some (M.fn (num.fn f.val).1 args.val) else none)
      check := fun _ f args => .ok (decide (∃ op x y, l.tests[f.val]? = some op ∧ args.val = [x, y] ∧ M.fn (opFn op) [x, y] = Vals.of (.int 1)))
      aggregate := fun _ f rows => if h : ∃ out, Agg f rows out then .ok h.choose else .fail .maximumSizeExceeded }
  refine ⟨⟨Unit, (), Nonvacuous.key _, Nonvacuous.key _, J, constant, inspect⟩,
    ⟨fun _ _ _ => rfl, fun _ _ _ => ⟨_, rfl, decide_eq_true_iff⟩, fun f rows _ => ?_, fun f rows _ => ?_⟩, rfl, rfl⟩
  · refine fun out hout => May.eq_ok (p := Agg f rows) ?_ hout
    show May (if h : ∃ out, Agg f rows out then .ok h.choose else .fail .maximumSizeExceeded) _
    split
    · rename_i h; exact may_ok.2 h.choose_spec
    · exact may_fail
  · show Ret (if h : ∃ out, Agg f rows out then .ok h.choose else .fail .maximumSizeExceeded) _
    split
    · exact ret_ok.2 trivial
    · exact ret_fail

end EnfflashVerified.Gen.OnLoaded

namespace EnfflashVerified.Gen
open Named Aeneas Aeneas.Std enfflash_core

/-- If floats with the same bits are equal, equal constants have one value. -/
theorem consts_ok (hf : ∀ a b : Float, a.toBits = b.toBits → a = b) : ConstsOk V := by
  intro a b h
  cases a <;> cases b <;> simp only [Efc.Dom.beq, beq_iff_eq, Bool.false_eq_true] at h
  · subst h; rfl
  · subst h; rfl
  · rw [hf _ _ h]

/-- Today's constants and state file are as asked. -/
theorem host_ok (hf : ∀ a b : Float, a.toBits = b.toBits → a = b) {H : Host V}
    (h1 : H.const = constant) (h2 : H.insp = inspect) : H.Ok := by
  have hc : ConstOk constant := by
    refine ⟨fun _ => rfl, fun _ => rfl, fun u f hu => ?_, fun v s hv => ?_⟩
    · show Result.ok ((the fun x : Float => x.toBits.toNat = u.val).map _) = _
      rw [hu, Bytes.the_float hf f]; rfl
    · show Result.ok ((the fun x : String => utf8 x = v.val).map _) = _
      rw [hv]
      exact congrArg (fun o : Option String => Result.ok (o.map Efc.EF.Val.str)) (Bytes.the_str s)
  refine ⟨h1 ▸ hc, ?_⟩
  rw [h1, h2]
  intro v
  cases v with
  | int i =>
    refine EnfflashCore.Ret.bind (p := fun j : I64 => j.val = i) ?_ fun j hj => EnfflashCore.ret_ok.2 ?_
    · unfold IScalar.tryMk Result.ofOption
      have := IScalar.tryMkOpt_eq .I64 i
      split at this
      · rename_i y h; rw [h]; exact EnfflashCore.ret_ok.2 this.1
      · rename_i h; rw [h]; exact EnfflashCore.ret_fail
    · show Result.ok (Efc.EF.Val.int j.val) = _
      rw [hj]
  | bool b => exact EnfflashCore.ret_ok.2 rfl
  | float f => exact (ret_u64Of _).bind fun u hu => EnfflashCore.ret_ok.2 (hc.float u f hu)
  | str s => exact (ret_vecOf _).bind fun v hv => EnfflashCore.ret_ok.2 (hc.str v s hv)

/-- For what the compiler gives, there is a host as `Enforces` asks, and each call of its functions returns or
    fails for lack of size. -/
theorem host_exists (hf : ∀ a b : Float, a.toBits = b.toBits → a = b) (M : Meaning V) (c : Efc.Core.Compiled) (num : Numbers) :
    ∃ H : Host V, Behaves M H c num ∧ H.Ok ∧ Reports H {} {.integerOverflow, .maximumSizeExceeded} := by
  let l : Efc.Core.Loaded := ⟨⟨[], [], [], []⟩, [], [], c.names, [], c.tests, c.operators.map (·.1), c.builtins⟩
  obtain ⟨H, h, h1, h2⟩ := OnLoaded.host_exists M l ⟨num.fn, num.op, {}⟩
  have hw := h.weaken rfl
  refine ⟨H, ⟨hw.call, hw.check, fun f rows hX out ho r => (hw.aggregate f rows hX out ho r).trans ?_⟩, host_ok hf h1 h2,
    fun f a _ => .inl ⟨_, h.call f a trivial⟩, fun f a _ => ?_, fun f a _ => ?_⟩
  · refine exists_congr fun op => and_congr_left fun _ => ?_
    show (c.operators.map (·.1))[f.val]? = some op ↔ _
    simp only [List.getElem?_map, Option.map_eq_some_iff]
    exact ⟨fun ⟨⟨_, a⟩, h, e⟩ => ⟨a, by subst e; exact h⟩, fun ⟨a, h⟩ => ⟨_, h, rfl⟩⟩
  · obtain ⟨b, hb, _⟩ := h.check f a trivial; exact .inl ⟨b, hb⟩
  · rcases EnfflashCore.ret_iff.1 (h.returns f a trivial) with ⟨r, hr, _⟩ | ⟨e, he, hs⟩
    · exact .inl ⟨r, hr⟩
    · refine .inr ⟨e, ?_, he⟩
      cases e <;> simp_all [EnfflashCore.Stop]

/-- A log as `Enforces` asks: entry `n`, at time `n`, has no events. -/
theorem log_exists : ∃ inp : ℕ → Entry V, ∀ t, ∃ n, ¬ (inp n).isTick ∧ t < timeAt inp n :=
  ⟨fun n => ⟨n, []⟩, fun t => ⟨t + 1, by simp [Entry.isTick],
    lt_of_lt_of_le (Nat.lt_succ_self t) (Finset.le_sup (f := fun m => m) (Finset.self_mem_range_succ (t + 1)))⟩⟩

end EnfflashVerified.Gen
