/-
  **The hypotheses of `Enforces` can hold**: for every signature that the compiler accepts there is a `Meaning` with
  `Meaning.Ok` (`meaning_exists`); for every meaning, program and numbers there is a host whose functions behave as it
  says and end (`host_exists`); and there is a log in which time passes every bound (`log_exists`).
-/
import Proof.Named.IdealHost
import Spec.Final
import Spec.Algorithm
import Proof.Named.Old
import Proof.Nonvacuous

namespace EnfflashVerified.Named.OnLoaded
open Gen Gen.OnLoaded Paper Aeneas Aeneas.Std EnfflashCore
open Classical

theorem meaning_exists {sg : Efc.Sig} (h : Nonvacuous.StrictArgs sg) : ∃ M : Meaning, M.Ok sg := by
  have hI := Nonvacuous.interpOk_std h
  refine ⟨⟨fun g => match sg.find? g with | some (.func fn) => fn.arity | _ => 0, Nonvacuous.fnV, fun _ _ _ _ => ∅⟩,
    fun g fn hg => by simp only [hg], fun x y => ?_, fun a b hab => ?_, hI.stable⟩
  · exact (hI.cmp .eq x y).symm.trans (hI.eq x y)
  · exact Nonvacuous.std_ge a b ((hI.cmp .ge _ _).2 hab)

theorem host_exists (M : Meaning) (l : Efc.Core.Loaded) (num : Gen.OnLoaded.Numbers) :
    ∃ H : Named.Host, Ideal.Behaves M.gen H.gen l num := by
  let Agg (f : U32) (rows out : alloc.vec.Vec Row) : Prop := ∀ X : Multiset (Fin (num.op f.val).1 → V),
    X.map some = ((rows.val.map fun r => toVec (num.op f.val).1 r.val : List _) : Multiset _) →
    ∀ r, (∃ r' ∈ out.val, r'.val = r) ↔
      ∃ op, l.operators[f.val]? = some op ∧ ∃ w ∈ M.agg op _ (num.op f.val).2 X, r = List.ofFn w
  let J : enfflash_core.coll.Functions Unit V :=
    { call := fun _ f args => .ok (if args.val.length = (num.fn f.val).2 then some (M.fn (num.fn f.val).1 args.val) else none)
      check := fun _ f args => .ok (decide (∃ op x y, l.tests[f.val]? = some op ∧ args.val = [x, y] ∧ M.fn (opFn op) [x, y] = .int 1))
      aggregate := fun _ f rows => if h : ∃ out, Agg f rows out then .ok h.choose else .fail .maximumSizeExceeded }
  refine ⟨⟨Unit, (), Nonvacuous.key _, Nonvacuous.key _, J⟩, fun _ _ _ => rfl, fun _ _ _ => ⟨_, rfl, decide_eq_true_iff⟩,
    fun f rows X hX => ?_, fun f rows _ => ?_⟩
  · refine fun out hout => May.eq_ok (p := fun out => ∀ r, (∃ r' ∈ out.val, r'.val = r) ↔
    ∃ op, l.operators[f.val]? = some op ∧ ∃ w ∈ M.agg op _ (num.op f.val).2 X, r = List.ofFn w) ?_ hout
    show May (if h : ∃ out, Agg f rows out then .ok h.choose else .fail .maximumSizeExceeded) _
    split
    · rename_i h; exact may_ok.2 (h.choose_spec X hX)
    · exact may_fail
  · show Ret (if h : ∃ out, Agg f rows out then .ok h.choose else .fail .maximumSizeExceeded) _
    split
    · exact ret_ok.2 trivial
    · exact ret_fail

end EnfflashVerified.Named.OnLoaded

namespace EnfflashVerified.Named
open Paper Aeneas Aeneas.Std enfflash_core

/-- For what the compiler gives, there is a host as `Enforces` asks, and each call of its functions returns or
    fails for lack of size. -/
theorem host_exists (M : Meaning) (c : Efc.Core.Compiled) (num : Numbers) :
    ∃ H : Host, Behaves M H c num ∧ Reports H {.integerOverflow, .maximumSizeExceeded} := by
  let l : Efc.Core.Loaded := ⟨⟨[], [], [], []⟩, [], [], c.names, [], c.tests, c.operators.map (·.1), c.builtins⟩
  obtain ⟨H, h⟩ := OnLoaded.host_exists M l ⟨num.fn, num.op, {}⟩
  have hw := h.weaken rfl
  refine ⟨H, ⟨hw.call, hw.check, fun f rows X hX out ho r => (hw.aggregate f rows X hX out ho r).trans ?_⟩,
    fun f a => .inl ⟨_, h.call f a trivial⟩, fun f a => ?_, fun f a => ?_⟩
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
theorem log_exists : ∃ inp : ℕ → Entry, ∀ t, ∃ n, ¬ (inp n).isTick ∧ t < timeAt inp n :=
  ⟨fun n => ⟨n, []⟩, fun t => ⟨t + 1, by simp [Entry.isTick],
    lt_of_lt_of_le (Nat.lt_succ_self t) (Finset.le_sup (f := fun m => m) (Finset.self_mem_range_succ (t + 1)))⟩⟩

end EnfflashVerified.Named
