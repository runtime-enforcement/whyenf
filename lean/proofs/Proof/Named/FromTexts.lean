/-
  **From the texts of the policy and the signature** (`enforces_texts`), as a corollary of `Enforces`; and
  **the former statement follows from the present one** (`before_of_enforces`). `Before.Enforces` is the
  statement as it was in `Spec/Enforces.lean` until 25 Dec 2026 (commit 43e6d3c6), word for word, with
  the definitions that have changed since: it started from the texts of the policy and the signature,
  held for all results `t` of the extraction, and had longer definitions of `snoc?`, `input` and `Behaves`,
  whose calls of functions and tests all returned.
  The definitions are copied, not tidied up. What differs from the old files: `σ.snoc?` is written
  `snoc? σ`, `E.proLoop`, `E.iter` and `E.run` are written `proLoop E`, `iter E` and `run E`, with the
  variables of the old files as arguments, so that the definitions of this file are meant.
  (`Enforces` is here the one of `Spec/OnLoaded.lean`.) Nothing uses this file: it shows that the shorter statement is not weaker.
-/
import Proof.Named.Final

namespace EnfflashVerified.Named.OnLoaded.Before
open Paper Aeneas Aeneas.Std enfflash_core EnfflashCore
open Paper.Enforcer (proRange)

/-! ### The former definitions -/

/-- `σ · (τ, D)` as a partial operation: defined iff the result is a trace. -/
noncomputable def snoc? {Sig : Signature} (σ : Trace Sig) (τ : ℕ) (D : DB Sig) : Option (Trace Sig) :=
  open Classical in if h : σ.CanSnoc τ D then some (σ.snoc τ D h) else none

/-- Line 4: `for t ∈ {τ_i, …, τ_{i+1} − 1}: (s, C') ← ν(s, σ, t);
    if C' ≠ ⊥ then σ ← σ · (t, C')`. -/
noncomputable def proLoop {Sig : Signature} {Cau Sup : Set Sig.ℰ} (E : Enforcer Sig Cau Sup) : List ℕ → E.𝒮 × Trace Sig → Option (E.𝒮 × Trace Sig)
  | [], st => some st
  | t :: ts, (s, σ) =>
    match E.ν s σ t with
    | (s', none) => proLoop E ts (s', σ)
    | (s', some C') => (snoc? σ t C'.1).bind fun σ' => proLoop E ts (s', σ')

/-- One iteration `i ∈ {0, …, |ρ| − 1}` of the outer loop of Algorithm 1:
    `(s, C, S) ← μ(s, σ, τᵢ, Dᵢ); σ ← σ · (τᵢ, (Dᵢ ∖ S) ∪ C)`, then line 4. -/
noncomputable def iter {Sig : Signature} {Cau Sup : Set Sig.ℰ} (E : Enforcer Sig Cau Sup) (ρ : Trace Sig) (i : ℕ) : E.𝒮 × Trace Sig → Option (E.𝒮 × Trace Sig)
  | (s, σ) =>
    match E.μ s σ (ρ.τ i) (ρ.D i) with
    | (s', C, S) => (snoc? σ (ρ.τ i) ((ρ.D i \ S.1) ∪ C.1)).bind fun σ' =>
        proLoop E (proRange ρ i) (s', σ')

/-- The state of Algorithm 1 after the first `k` iterations of the outer loop,
    starting from `s ← s₀; σ ← ε`. -/
noncomputable def run {Sig : Signature} {Cau Sup : Set Sig.ℰ} (E : Enforcer Sig Cau Sup) (ρ : Trace Sig) : ℕ → Option (E.𝒮 × Trace Sig)
  | 0 => some (E.s₀, Trace.empty)
  | k + 1 => (run E ρ k).bind (iter E ρ k)

/-- The compiler: the program of the policy `f`, for any result `t` of its extraction. -/
def compile (fixSince : Bool) (sg : Efc.Sig) (f : Efc.Formula) (py : Option String) (t : Efc.Enf.TNFormula) :
    Except String Efc.Core.Loaded := do
  let (f0, _) ← Efc.verifiedFront fixSince sg f
  let o ← Efc.verifiedBuild fixSince sg f f0 py t
  pure o.l

variable (M : Meaning) (E : Finset (String × ℕ)) (H : Host) (sg : Efc.Sig) (l : Efc.Core.Loaded)

/-- The events that the engine gets: those of `evs` that the program knows and, if it reads `_tp`,
    the number `n` of time-points output so far. -/
def input (n : ℕ) (evs : List (Event (voc M E).toSignature)) : Result (alloc.vec.Vec (U32 × Row)) := do
  let xs := evs.filterMap fun ev => (EnfflashVerified.number l ev.e.1.1).map (·, ev.args)
  let rs ← EnfflashVerified.rows H.row (xs ++ EnfflashVerified.outTpEv l n)
  vecOf rs

/-- `react` and `act` of the engine, at time `τ`, after `n` time-points of the output. -/
noncomputable def react (prog : engine.Program V) (e : engine.Engine V Row) (n τ : ℕ) (evs : List (Event (voc M E).toSignature)) :
    Result (engine.Engine V Row) := do
  let now ← u64Of τ
  let D ← input M E H l n evs
  engine.Engine.react H.key H.row H.calls e prog H.funs now D

noncomputable def act (prog : engine.Program V) (e : engine.Engine V Row) (n τ : ℕ) : Result (Bool × engine.Engine V Row) := do
  let now ← u64Of τ
  let D ← input M E H l n []
  engine.Engine.act H.key H.row H.calls e prog H.funs now D

open Classical in
/-- **The engine as an enforcer** `(𝒮, s₀, μ, ν)`: `μ` is `react`, `ν` is `act`. The events of a
    time-point reach the engine in any order (`ord`). -/
noncomputable def enforcer (ord : ℕ → DB (voc M E).toSignature → List (Event (voc M E).toSignature)) :
    Enforcer (voc M E).toSignature (Causable M E sg) (Suppressable M E sg) where
  𝒮 := State
  s₀ := match value? (create H l) with
    | some (prog, e) => .running prog e
    | none => .stopped
  μ s σ τ D :=
    match s with
    | .running prog e =>
      match value? (react M E H l prog e σ.len τ (ord σ.len D)) with
      | some e' =>
        let C := evSet (·.val) e'.caused.val
        let S := evSet (·.val) e'.suppressed.val
        if Legal M E l (Causable M E sg) C ∧ Legal M E l (Suppressable M E sg) S
        then (.running prog e', visible M E l _ C, visible M E l _ S)
        else (.illegal, visible M E l _ ∅, visible M E l _ ∅)
      | none => (.stopped, visible M E l _ ∅, visible M E l _ ∅)
    | s => (s, visible M E l _ ∅, visible M E l _ ∅)
  ν s σ t :=
    match s with
    | .running prog e =>
      match value? (act M E H l prog e σ.len t) with
      | some (true, e') =>
        let C := evSet (·.val) e'.caused.val
        if Legal M E l (Causable M E sg) C then (.running prog e', some (visible M E l _ C)) else (.illegal, none)
      | some (false, e') => (.running prog e', none)
      | none => (.stopped, none)
    | s => (s, none)

/-- The functions that the engine calls behave as `M` says. -/
structure Behaves (num : Numbers) : Prop where
  /-- A function gives its value (`None` on a wrong number of arguments). -/
  call : ∀ f (args : Row), H.calls.call H.funs f args =
    .ok (if args.val.length = (num.fn f.val).2 then some (M.fn (num.fn f.val).1 args.val) else none)
  /-- A test holds if its comparison gives `1` on its two arguments. -/
  check : ∀ f (args : Row), ∃ b, H.calls.check H.funs f args = .ok b ∧
    (b = true ↔ ∃ op x y, l.tests[f.val]? = some op ∧ args.val = [x, y] ∧ M.fn (opFn op) [x, y] = .int 1)
  /-- An aggregation, if it returns, gives the rows of its value, in any order. -/
  aggregate : ∀ f (rows : alloc.vec.Vec Row) (X : Multiset (Fin (num.op f.val).1 → V)),
    X.map some = ((rows.val.map fun r => toVec (num.op f.val).1 r.val : List _) : Multiset _) →
    May (H.calls.aggregate H.funs f rows) fun out => ∀ r, (∃ r' ∈ out.val, r'.val = r) ↔
      ∃ op, l.operators[f.val]? = some op ∧ ∃ w ∈ M.agg op _ (num.op f.val).2 X, r = List.ofFn w

/-- **The compiler and the engine enforce the policy.** -/
def Enforces : Prop :=
  ∀ (text sig : String) (py : Option String) (fixSince : Bool) (sg : Efc.Sig) (f : Efc.Formula)
    (t : Efc.Enf.TNFormula) (l : Efc.Core.Loaded),
  -- the texts parse, and the compiler accepts the policy
  Efc.parseSig sig = .ok sg → (Efc.parseFormula text >>= Efc.Formula.init) = .ok f →
  compile fixSince sg f py t = .ok l →
  -- the user's functions; Lean's floats with the same bits are equal (`Float` is opaque in Lean)
  ∀ M : Meaning, M.Ok sg → (∀ a b : Float, a.toBits = b.toBits → a = b) →
  -- the policy is a closed formula `φ`, over events `E` that include the signature's
  ∃ E : Finset (String × ℕ), (∀ n p, sg.find? n = some (.pred p) → (n, p.arity) ∈ E) ∧
  ∃ φ : UFormula (voc M E), formula M E f = some φ ∧ φ.fv = ∅ ∧
  -- the numbers by which the engine calls the user's functions
  ∃ num : Numbers, num.Of M l ∧
  ∀ H : Host, Behaves M H l num →
  ∀ ord : ℕ → DB (voc M E).toSignature → List (Event (voc M E).toSignature),
    (∀ n D, D.Finite → ∀ ev, ev ∈ ord n D ↔ ev ∈ D) →
  -- every infinite input trace of events of the signature
  ∀ ρ : Trace (voc M E).toSignature, ρ.length = ⊤ →
    (∀ i, ∀ ev ∈ ρ.D i, ∃ p, sg.find? ev.e.1.1 = some (.pred p) ∧ p.arity = ev.e.1.2) →
  -- Algorithm 1, as long as the engine's calls return, outputs a prefix of a trace that satisfies `φ`
  -- at every time-point
  ∃ σ' : Trace (voc M E).toSignature, (∀ i, φ.satTr σ' Val.empty i) ∧
    ∀ k, ∃ s σ, run (enforcer M E H sg l ord) ρ k = some (s, σ) ∧ s ≠ .illegal ∧
      (s ≠ .stopped → ∀ i x, σ.seq.get? i = some x → σ'.seq.get? i = some x)

/-! ### They agree with the present ones -/

theorem snoc?_eq {Sig : Signature} (σ : Trace Sig) (τ : ℕ) (D : DB Sig) : snoc? σ τ D = σ.snoc? τ D := by
  rw [Trace.snoc?_eq]; rfl

section
variable {Sig : Signature} {Cau Sup : Set Sig.ℰ} (E : Enforcer Sig Cau Sup)

theorem proLoop_eq : ∀ ts st, proLoop E ts st = E.proLoop ts st
  | [], _ => rfl
  | t :: ts, (s, σ) => by
    unfold proLoop Enforcer.proLoop
    split <;> rename_i h <;> simp only [h, proLoop_eq ts, snoc?_eq]

theorem run_eq (ρ : Trace Sig) : ∀ k, run E ρ k = E.run ρ k
  | 0 => rfl
  | k + 1 => by
    unfold run Enforcer.run
    rw [run_eq ρ k]
    congr 1; funext ⟨s, σ⟩
    unfold iter Enforcer.iter
    simp only [proLoop_eq, snoc?_eq]
end

theorem input_eq (n : ℕ) (evs : List (Event (voc M E).toSignature)) : input M E H l n evs = OnLoaded.input M E l n evs := by
  unfold input OnLoaded.input
  simp only [mapM_rows H]

theorem run_congr {Sig : Signature} {Cau Sup : Set Sig.ℰ} {𝒮 : Type} {s s' : 𝒮}
    {μ μ' : 𝒮 → Trace Sig → ℕ → DB Sig → 𝒮 × DBOf Sig Cau × DBOf Sig Sup}
    {ν ν' : 𝒮 → Trace Sig → ℕ → 𝒮 × Option (DBOf Sig Cau)} {ρ : Trace Sig} {k : ℕ}
    (hs : s = s') (hμ : μ = μ') (hν : ν = ν') :
    (Enforcer.mk 𝒮 s μ ν).run ρ k = (Enforcer.mk 𝒮 s' μ' ν').run ρ k := by
  subst hs; subst hμ; subst hν; rfl

theorem enforcer_run (ord : ℕ → DB (voc M E).toSignature → List (Event (voc M E).toSignature))
    (ρ : Trace (voc M E).toSignature) (k : ℕ) :
    (enforcer M E H sg l ord).run ρ k = ((OnLoaded.enforcer M E H sg l ord).run ρ k : Option (State × _)) := by
  have h1 : react M E H l = OnLoaded.react M E H l := by
    funext prog e n τ evs; unfold react OnLoaded.react; simp only [input_eq]
  have h2 : act M E H l = OnLoaded.act M E H l := by
    funext prog e n τ; unfold act OnLoaded.act; simp only [input_eq]
  have hμ : (enforcer M E H sg l ord).μ = (OnLoaded.enforcer M E H sg l ord).μ := by
    unfold enforcer OnLoaded.enforcer; rw [h1]; rfl
  have hν : (enforcer M E H sg l ord).ν = (OnLoaded.enforcer M E H sg l ord).ν := by
    unfold enforcer OnLoaded.enforcer; rw [h2]; rfl
  exact run_congr rfl hμ hν

theorem behaves (num : Numbers) (h : Behaves M H l num) : OnLoaded.Behaves M H l num :=
  ⟨fun f args r hr => (Result.ok_injective ((h.call f args).symm.trans hr)).symm, fun f args b hb => by
    obtain ⟨b', h1, h2⟩ := h.check f args
    cases Result.ok_injective (h1.symm.trans hb); exact h2,
   fun f rows X hX _ hout => (h.aggregate f rows X hX).eq_ok hout⟩

open Efc in
/-- **For all results of the extraction, or for some**: the two forms say the same. -/
theorem compiles_iff_compile {py : Option String} {fs : Bool} {sg : Efc.Sig} {f : Efc.Formula} {l : Efc.Core.Loaded} :
    Compiles py fs sg f l ↔ ∃ t, compile fs sg f py t = .ok l := by
  rw [compiles_iff]
  constructor
  · rintro ⟨f0, nf, t, o, h1, h2, hl⟩
    refine ⟨t, ?_⟩
    unfold compile; rw [h1]
    show (verifiedBuild fs sg f f0 py t >>= fun o => pure o.l) = _
    rw [h2]; exact congrArg _ hl
  · rintro ⟨t, h⟩
    unfold compile at h
    cases h1 : verifiedFront fs sg f with
    | error e => simp [h1, Bind.bind, Except.bind] at h
    | ok r =>
      obtain ⟨f0, nf⟩ := r
      cases h2 : verifiedBuild fs sg f f0 py t with
      | error e => simp [h1, h2, Bind.bind, Except.bind] at h
      | ok o =>
        simp only [h1, h2, Bind.bind, Except.bind, Pure.pure, Except.pure, Except.ok.injEq] at h
        exact ⟨f0, nf, t, o, rfl, h2, h⟩

/-- **The present statement implies the former one.** -/
theorem before_of_enforces (h : OnLoaded.Enforces) : Enforces := by
  intro text sig py fs sg f t l _ _ hc M hM hfl
  obtain ⟨E, hE, φ, hφ, hcl, num, hnum, h⟩ := h py fs sg f l (compiles_iff_compile.2 ⟨t, hc⟩) M hM hfl
  refine ⟨E, hE, φ, hφ, hcl, num, hnum, fun H hB ord hord ρ hρ hsig => ?_⟩
  obtain ⟨σ', hσ', hk⟩ := h H (behaves M H l num hB) ord hord ρ hρ hsig
  refine ⟨σ', hσ', fun k => ?_⟩
  obtain ⟨s, σ, h1, h2, h3⟩ := hk k
  exact ⟨s, σ, (run_eq _ _ _).trans ((enforcer_run M E H sg l ord ρ k).trans h1), h2, h3⟩

/-- **From the texts**: that the parsers read them as their author means is trusted. -/
theorem enforces_texts : Enforces := before_of_enforces enforces

end EnfflashVerified.Named.OnLoaded.Before
