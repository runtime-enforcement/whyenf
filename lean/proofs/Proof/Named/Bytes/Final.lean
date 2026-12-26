/-
  **The compiler and the engine enforce the policy** for every trace (`enforces_traces`, stated in `Spec/Algorithm.lean`),
  from the former theorem (`OnLoaded.enforces`), in which the engine does not start from bytes, and `load_encode`.
-/
import Proof.Named.Bytes.Tables
import Proof.Named.Final

namespace EnfflashVerified.Gen
open Named Paper Aeneas Aeneas.Std enfflash_core EnfflashCore Efc
open Bytes (load_encode load_tables small)

variable {V : Type} [Vals V]

/-- What `checked` checks. -/
theorem checked_ok {sg : Sig} {l : Core.Loaded} {c : Core.Compiled} (h : Encode.checked sg l = .ok c) :
    c = Encode.compiled sg l ∧ Fits.loaded l = true ∧ (∀ x ∈ c.calls, x.2 < 2 ^ 32) ∧
      (∀ x ∈ c.operators, x.2.1 < 2 ^ 32 ∧ x.2.2 < 2 ^ 32) ∧
      (∀ x ∈ c.declared, x.2 < 2 ^ 32) ∧ small c.program = true ∧ small c.tables = true := by
  unfold Encode.checked at h
  simp only at h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  rename_i h1 h2 h3
  simp only [Except.ok.injEq] at h
  subst h
  simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true, List.all_eq_true, Encode.below, decide_eq_true_eq] at h1 h2 h3
  exact ⟨rfl, h1, h2.1.1, h2.1.2, h2.2, decide_eq_true h3.1, decide_eq_true h3.2⟩

/-- The engine started in the state `s`. -/
noncomputable def startIn (M : Meaning V) (E : Finset (String × ℕ)) (H : Host V) (sg : Sig) (l : Core.Loaded)
    (ord : ℕ → DB (voc M E).toSignature → List (Paper.Event (voc M E).toSignature)) (s : State V) :
    Enforcer (voc M E).toSignature (Causable M E sg) (Suppressable M E sg) :=
  ⟨(State V), s, (OnLoaded.enforcer M E H sg l ord).μ, (OnLoaded.enforcer M E H sg l ord).ν⟩

/-- The state that `create` gives. -/
noncomputable def startOf (r : Result (engine.Program V × engine.Engine V (Row V))) : (State V) :=
  match value? r with
  | some (prog, e) => .running prog e
  | none => .stopped

/-- **The engine loaded from the bytes differs from today's only in how the initial state is computed.** -/
theorem enforcer_new (M : Meaning V) (E : Finset (String × ℕ)) (H : Host V) (sg : Sig) (l : Core.Loaded) (ord) :
    enforcer M E H sg (Encode.compiled sg l) ord = startIn M E H sg l ord (startOf (create H (Encode.compiled sg l))) := rfl
theorem enforcer_old (M : Meaning V) (E : Finset (String × ℕ)) (H : Host V) (sg : Sig) (l : Core.Loaded) (ord) :
    OnLoaded.enforcer M E H sg l ord = startIn M E H sg l ord (startOf (OnLoaded.create H l)) := rfl

/-- What the checks of an accepted program give here. -/
theorem compiles_checks {py : Option String} {fs : Bool} {sg : Sig} {f : Formula} {l : Core.Loaded}
    (h : OnLoaded.Compiles py fs sg f l) :
    Check.ok l = true ∧ LiftExists.sizesOk l = true ∧ Sizes.callsOk sg l = true := by
  obtain ⟨f0, -, t, o, -, hbuild, rfl⟩ := OnLoaded.compiles_iff.1 h
  obtain ⟨-, -, -, -, hin, hb, -, -⟩ := verifiedBuild_parts hbuild
  unfold Fragment.inFragment at hin
  rw [hb] at hin
  simp only [Fragment.checks, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hin
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, hsizes, -, -, -, hcalls, -, -, -, -, -, ⟨⟨hok, -⟩, -⟩, -⟩ := hin
  exact ⟨hok, hsizes, hcalls⟩

/-- The compiler gives the bytes of the program that it gave before, if they pass `checked`. -/
theorem compiles_checked {py : Option String} {fs : Bool} {sg : Sig} {f : Formula} {c : Core.Compiled} :
    Compiles py fs sg f c ↔ ∃ l, OnLoaded.Compiles py fs sg f l ∧ Encode.checked sg l = .ok c := by
  simp only [OnLoaded.compiles_iff]
  unfold Compiles compileWith
  constructor
  · rintro ⟨t, o, h⟩
    split at h
    · cases h
    · rename_i f0 nf h1
      cases t with
      | error e => cases h
      | ok t =>
        replace h : (do let o ← verifiedBuild fs sg f f0 py t; let c ← Encode.checked sg o.l; pure (o, c)) = Except.ok (o, c) := h
        cases h2 : verifiedBuild fs sg f f0 py t with
        | error e => rw [h2] at h; cases h
        | ok o' =>
          rw [h2] at h
          cases h3 : Encode.checked sg o'.l with
          | error e => replace h : (do let c ← Encode.checked sg o'.l; pure (o', c)) = Except.ok (o, c) := h; rw [h3] at h; cases h
          | ok c' =>
            replace h : (do let c ← Encode.checked sg o'.l; pure (o', c)) = Except.ok (o, c) := h
            rw [h3] at h; cases h
            exact ⟨_, ⟨f0, nf, t, _, h1, h2, rfl⟩, h3⟩
  · rintro ⟨l, ⟨f0, nf, t, o, h1, h2, rfl⟩, h3⟩
    refine ⟨.ok t, o, ?_⟩
    rw [h1]
    show (do let o ← verifiedBuild fs sg f f0 py t; let c ← Encode.checked sg o.l; pure (o, c)) = Except.ok (o, c)
    rw [h2]
    show (do let c ← Encode.checked sg o.l; pure (o, c)) = Except.ok (o, c)
    rw [h3]; rfl
/-- **The compiler and the engine enforce the policy**, the engine being loaded from the compiler's bytes. -/
theorem enforces_traces : EnforcesTraces V := by
  intro py fs sg f c h
  obtain ⟨l, hl, hc⟩ := compiles_checked.1 h
  obtain ⟨rfl, hv, h1, h2, h2', h3, h4⟩ := checked_ok hc
  obtain ⟨hok, hsizes, hcalls⟩ := compiles_checks hl
  refine ⟨load_tables h1 h2 h2' rfl h4, fun M hM hge hf => ?_⟩
  obtain ⟨E, hE, φ, hφ, hcl, num, hnum, hrun⟩ := OnLoaded.enforces py fs sg f l hl M hM hge hf
  refine ⟨E, hE, φ, hφ, hcl, ⟨num.fn, num.op⟩, ⟨?_, ?_⟩, fun H hB hH ord hord ρ hρ hsig => ?_⟩
  · intro k x hk
    simp only [Encode.compiled, List.getElem?_map, Option.map_eq_some_iff] at hk
    obtain ⟨n, hn, rfl⟩ := hk
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 (List.all_eq_true.1 hcalls n (List.mem_of_getElem? hn))
    obtain ⟨fn, hfn, rfl⟩ := sigArity_some ha
    show num.fn k = _
    rw [hnum.fn k n hn, ha, hM.arity n fn hfn]; rfl
  · intro k x hk
    simp only [Encode.compiled, List.getElem?_map, Option.map_eq_some_iff] at hk
    obtain ⟨op, hn, rfl⟩ := hk
    exact hnum.opOf k op hn
  · have hB' : OnLoaded.Behaves M H l num := ⟨hB.call, hB.check, fun f rows X hX out ho r => by
      rw [hB.aggregate f rows X hX out ho r]
      refine exists_congr fun op => and_congr_left fun _ => ?_
      simp only [Encode.compiled, List.getElem?_map, Option.map_eq_some_iff, Prod.mk.injEq]
      constructor
      · rintro ⟨a, op', h, rfl, rfl⟩; exact h
      · intro h; exact ⟨_, op, h, rfl, rfl⟩⟩
    have := hrun H hB' ord hord ρ hρ hsig
    have key : ∀ r, r = OnLoaded.create H l → ∃ σ' : Trace (voc M E).toSignature, (∀ i, φ.satTr σ' Val.empty i) ∧
        ∀ k, ∃ (s : State V) (σ : _), (startIn M E H sg l ord (startOf r)).run ρ k = some (s, σ) ∧ s ≠ .illegal ∧
          (s ≠ .stopped → ∀ i x, σ.seq.get? i = some x → σ'.seq.get? i = some x) := by
      rintro _ rfl; exact this
    exact key _ (load_encode H hH.const rfl hok hsizes hv h3)

/-- The columns of an operator in the tables are those of every aggregation that uses it. -/
theorem op_columns {py : Option String} {fs : Bool} {sg : Sig} {f : Formula} {l : Core.Loaded} (h : OnLoaded.Compiles py fs sg f l)
    {p k : ℕ} {args : List Core.Term} {groups vars : List ℕ} {b : Core.Clause}
    (hd : Core.Def.agg p k args groups vars b ∈ l.prog.defs) :
    ∃ op, (Encode.compiled sg l).operators[k]? = some (op, args.length, (Check.width l.rels p).getD 0 - groups.length) := by
  obtain ⟨f0, -, t, o, -, hbuild, rfl⟩ := OnLoaded.compiles_iff.1 h
  obtain ⟨-, -, -, -, hin, hb, -, -⟩ := verifiedBuild_parts hbuild
  unfold Fragment.inFragment at hin
  rw [hb] at hin
  simp only [Fragment.checks, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hin
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, -, -, -, -, hfnok, -, -⟩ := hin
  have hP := fnParts hfnok
  have hlt := hP.aggs p k args groups vars b hd
  have e := List.getElem?_eq_getElem hlt
  refine ⟨o.l.operators[k], ?_⟩
  have : Arity.opOf o.l o.l.operators[k] = (args.length, (Check.width o.l.rels p).getD 0 - groups.length) :=
    opArity_some hP (List.mem_filterMap.2 ⟨_, hd, by simp [e]⟩)
  simp only [Encode.compiled, List.getElem?_map, e, Option.map_some, this]
end EnfflashVerified.Gen
