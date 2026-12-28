/-
  **The main theorems, in one file.** Open the root folder of the repository in VS Code and start here.

  * For policies: `enforces` (what the tool puts out satisfies the policy) and `keeps_running` (the tool does not stop without
    a reason). They are about the compiler in Lean (`lean/compiler`) and the tool in Rust (`enfflash/core/src/tool.rs`), as
    Aeneas translates it (`lean/engine/EnfflashCore/Extracted`).
  * For `.ef` programs (`--program`): `runs_ef` (the output is that of Algorithm 1 with EF's enforcer of the file) and
    `keeps_running_ef` (the tool does not stop without a reason). Their statements are `RunsEF` and `KeepsRunningEF` of
    `lean/trusted/Ef/RunsEF.lean`, written out here word for word; they are about the reader of `.ef` files
    (`lean/trusted/Ef/ReadEF.lean`), the loader in Lean and the tool in Rust, as for policies.
  * The paper's results come last: Theorems 4.1, 4.3 and A.2, Lemmas 4.2 and A.1. They are about **the paper's
    algorithms** (`lean/paper/Paper`), not about the tool.

  Each statement is written out in full here, and each proof is the existing theorem, so Lean checks that both are the same. The
  definitions used by the first four are in `lean/trusted` (`README.md` there says what to read, and in which order); those of
  the paper's results are in `lean/paper/Paper`, with their statements in `Paper/Claims.lean`.
  The `#print axioms` lines at the end must show only `propext`, `Classical.choice` and `Quot.sound`.
-/
import Proof.New.Final
import Proof.New.RunsEF
import Paper.Proof.Main
import Paper.Proof.LetNormal
import Paper.Proof.Guards
import Paper.Proof.TypeSystem

namespace Theorems

/-! ## Policies -/

section
open EnfflashVerified Aeneas Aeneas.Std

/-- **1. The output of the tool satisfies the policy** (`Enforces`, `lean/trusted/Spec/Tool.lean`): for any
    policy that the compiler accepts, any functions as `Funs.Give` says and any log in which time passes every bound
    (`Setting`). -/
theorem enforces :
  ∀ py fixSince sg φ P M (F : Type) (I : Funs F) (funs : F) log, Setting py fixSince sg φ P M I funs log →
  φ.fv = ∅ ∧ ∃ σ : Trace, (∀ v i, φ.sat M σ v i) ∧
  ∀ label stops n t out, run I funs sg P label stops log n = .ok (some (t, out)) →
    (∀ i p, out[i]? = some p → σ.τ i = p.time ∧ σ.D i = p.events) ∧
    -- the tool causes and suppresses only what the signature allows
    (∀ p ∈ out, (∀ e ∈ p.cause, ∃ d ∈ sg.events, str d.event = e.1 ∧ d.arity = e.2.val.length ∧ d.causable) ∧
      ∀ e ∈ p.suppress, ∃ d ∈ sg.events, str d.event = e.1 ∧ d.arity = e.2.val.length ∧ d.suppressable) ∧
    -- it inserts at most one time-point for each time unit
    (out.filter (·.inserted)).Pairwise (·.time < ·.time) ∧
    -- it has refused every entry in which an event of the signature has a wrong number of arguments
    ∀ m < n, ∀ e ∈ (log m).events.val, (∃ d ∈ sg.events, str d.event = e.1) → sg.has e :=
  New.enforces

/-- **2. The tool does not stop without a reason** (`KeepsRunning`, `lean/trusted/Spec/Tool.lean`). -/
theorem keeps_running :
  ∀ py fixSince sg φ P M (F : Type) (I : Funs F) (funs : F) log, Setting py fixSince sg φ P M I funs log → ∀ label stops,
  let run := run I funs sg P label stops log
  -- it starts
  (∃ s, run 0 = .ok (some s)) ∧
  -- after `n` entries it takes the next one, unless …
  ∀ n t out, run n = .ok (some (t, out)) → (∃ s, run (n + 1) = .ok (some s)) ∨
    -- … it refuses the entry, which has an event that the signature does not declare with this number of arguments,
    (run (n + 1) = .ok none ∧ ∃ e ∈ (log n).events.val, ¬ sg.has e) ∨
    -- it stops (not while it is started again) with an error that some function gives for some arguments,
    ((∃ t', restart P label (stops n) t = .ok t') ∧ ∃ e, run (n + 1) = .fail e ∧
      ((∃ f args, I.call funs f args = .fail e) ∨ ∃ op m rows, I.aggregate funs op m rows = .fail e)) ∨
    -- a time or the number of time-points is beyond 63 bits,
    2 ^ 63 ≤ timeAt log n + n + 1 ∨
    -- or a number or a size is too large for the machine
    run (n + 1) = .fail .integerOverflow ∨ run (n + 1) = .fail .maximumSizeExceeded :=
  New.keepsRunning

end

/-! ## `.ef` programs (`--program`) -/

section
open EnfflashVerified EnfflashVerified.EfNew Aeneas Aeneas.Std

/-- **3. The output is that of Algorithm 1 with EF's enforcer of the file** (`RunsEF`, `lean/trusted/Ef/RunsEF.lean`), on
    the log without the entries that are `tick()` alone: with or without `--label`, however often the tool is stopped and
    started again. For all arities `ιF`, `ι'` of functions and aggregations: EF does not read them. -/
theorem runs_ef :
  ∀ (P : Prog) (B : Program) (M : Meaning) (F : Type) (I : Funs F) (funs : F) (log : ℕ → Entry)
    (ιF : String → ℕ) (ι' : String → ℕ × ℕ),
  EfSetting P B M I funs log →
  -- `ρ` is the log without the entries that are `tick()` alone, with the events that `seen` gives
  ∃ ρ : Trace (vocOf M P ιF ι').toSignature, (∃ f : ℕ → ℕ, StrictMono f ∧ (∀ n, (∃ j, f j = n) ↔ ¬ (log n).isTick) ∧
    ∀ j, ∃ D, ρ.seq.get? j = some (timeAt log (f j), D) ∧
      (f j < 2 ^ 63 → timeAt log (f j) < 2 ^ 63 → undb D = seen (sigOf P) log (f j))) ∧
  -- `σ'` is the output of Algorithm 1 on `ρ`: it goes on from what each number `k` of iterations gives. None fails.
  ∃ σ' : Trace (vocOf M P ιF ι').toSignature,
    (∀ k, ∃ st l σ, runA (enforcerOf M P ιF ι') ρ k = some (some st, σ) ∧ σ.seq = .fin l ∧
      k ≤ l.length ∧ ∀ i x, l[i]? = some x → σ'.seq.get? i = some x) ∧
  ∀ label stops n t out, run I funs (sigOf P) B label stops log n = .ok (some (t, out)) →
    -- the output of the tool is a beginning of `σ'`
    (∀ i p, out[i]? = some p → ∃ D, σ'.seq.get? i = some (p.time, D) ∧ undb D = p.events) ∧
    -- and as for policies
    (∀ p ∈ out, (∀ e ∈ p.cause, ∃ d ∈ (sigOf P).events, str d.event = e.1 ∧ d.arity = e.2.val.length ∧ d.causable) ∧
      ∀ e ∈ p.suppress, ∃ d ∈ (sigOf P).events, str d.event = e.1 ∧ d.arity = e.2.val.length ∧ d.suppressable) ∧
    (out.filter (·.inserted)).Pairwise (·.time < ·.time) ∧
    ∀ m < n, ∀ e ∈ (log m).events.val, (∃ d ∈ (sigOf P).events, str d.event = e.1) → (sigOf P).has e :=
  EnfflashVerified.New.EfText.runsEF

/-- **4. The tool does not stop without a reason** (`KeepsRunningEF`, `lean/trusted/Ef/RunsEF.lean`). -/
theorem keeps_running_ef :
  ∀ (P : Prog) (B : Program) (M : Meaning) (F : Type) (I : Funs F) (funs : F) (log : ℕ → Entry),
  EfSetting P B M I funs log → ∀ label stops,
  let run := run I funs (sigOf P) B label stops log
  (∃ s, run 0 = .ok (some s)) ∧
  ∀ n t out, run n = .ok (some (t, out)) → (∃ s, run (n + 1) = .ok (some s)) ∨
    -- it refuses the entry, which has an event that the file does not declare with this number of arguments,
    (run (n + 1) = .ok none ∧ ∃ e ∈ (log n).events.val, ¬ (sigOf P).has e) ∨
    -- it stops (not while it is started again) with an error that some function gives for some arguments,
    ((∃ t', restart B label (stops n) t = .ok t') ∧ ∃ e, run (n + 1) = .fail e ∧
      ((∃ f args, I.call funs f args = .fail e) ∨ ∃ op m rows, I.aggregate funs op m rows = .fail e)) ∨
    -- a time or the number of time-points is beyond 63 bits,
    2 ^ 63 ≤ timeAt log n + n + 1 ∨
    -- or a number or a size is too large for the machine
    run (n + 1) = .fail .integerOverflow ∨ run (n + 1) = .fail .maximumSizeExceeded :=
  EnfflashVerified.New.EfText.keepsRunningEF

end

/-! ## The paper's results, about the paper's algorithms (statements: `Paper/Claims.lean`) -/

open Paper
open Draft (Signature Vocabulary Names Term Formula Interval Str Event DB DBOf Enforcer Val)
open EnfflashVerified.EfNew (Seq Trace runA)

/-- **Theorem 4.1** (l.1142–1145): for any formula `□φ` in MFOTL, there exists an equivalent `ψ` in let-normal form.
    The lets of `ψ` bind fresh names, each with as many parameters as its arity: `ψ` is over `ℰ ⊎ L` for a finite set `L` of let names, and the equivalence is
    over the traces of the original signature, for every valuation. -/
theorem theorem_4_1 (Voc : Vocabulary) :
  ∀ φ : Formula Voc, φ.IsMFOTL →
    ∃ (L : Type) (_ : Finite L) (ιL : L → ℕ) (N : LNF (Voc.ext L ιL)),
      N.Valid ∧ N.FreshLets ∧ N.LetArity ∧
      ∀ σ v i, ((Formula.Always φ).sat σ v i ↔ N.toFormula.sat (Str.embed σ) v i) :=
  Paper.theorem_4_1 (Voc := Voc)

/-- **Lemma 4.2** (l.1230–1233): if `Guards^m_X(Φ) = (π, φ)`, then every `κ ∈ π` binds every `x ∈ X`, and
    `⋁_{κ ∈ π} κ ∧ φ ≡ Φ`. -/
theorem lemma_4_2 (Voc : Vocabulary) :
  ∀ {m : Set Voc.ℰ} {X : Set Voc.𝕍} {Φ φ : Formula Voc} {π : GDisj Voc},
    Guards m X Φ = some (π, φ) → (∀ κ ∈ π, ∀ x ∈ X, κ.Binds x) ∧ Equiv (.and π.toFormula φ) Φ :=
  Paper.lemma_4_2_holds (Voc := Voc)

/-- **Theorem 4.3** (Compilation correctness, l.1646–1654): let `R ∈ Generate(□φ)` be a candidate clause set
    accepted by the two checks of §4.5, and assume that `P = Compile(ℒ, Γ, R, ≺)` is defined; then `P` is a sound
    enforcer for `□φ` with causable events `ℂ ∪ {Cau_p, Sup_p}`, on system traces without let-bound or obligation
    events. (Spelled out in `Paper/Claims.lean`.) -/
theorem theorem_4_3 (Voc : Vocabulary) [Finite Voc.ℰ] :
  ∀ (Ξ : RwSetting Voc) (LetNormalForm : Formula Voc → LNF Voc) (φ : Formula Voc),
    φ.IsMFOTL → φ.fv = ∅ →
    let L := LetNormalForm (Formula.Always φ)
    L.Valid → WF Ξ φ L →
    (∀ σ : Trace Voc.toSignature, σ.length = ⊤ → Admissible {e | IsLet L.lets e} σ →
      ∀ v, ((Formula.Always φ).satTr σ v 0 ↔ L.toFormula.satTr σ v 0)) →
    ∀ T, TypeLets Ξ L.lets = some T →
    ∀ R, (∃ 𝒞, Rw Ξ T.Γ .C (bigAnd L.chis) 𝒞 ∧ ∃ C ∈ 𝒞, R ∈ Realizations Ξ T C) →
    ConflictCheck L.lets R → (∃ O, DFGCheck O L.lets R) →
    ∀ rk, TopoOrder L.lets R rk →
    ∀ rs : List (EClause Voc), (∀ c, c ∈ rs ↔ c ∈ R) →
    ∀ evTys colTy P, Compile Ξ L.lets T.Γ rs rk evTys colTy = some P →
      P.SoundEnforcer (Ξ.Cau ∪ Set.range Ξ.cauN ∪ Set.range Ξ.supN) Ξ.Sup
        (Admissible (NewNames Ξ L.lets)) (Formula.Always φ) :=
  Paper.theorem_4_3 (Voc := Voc)

/-- **Lemma A.1** (l.2142–2150).
    1. `m_Γ ⊢ (π, ψ) ⇝^p_x (π', ψ')` holds for some `(π', ψ')` iff every `κ ∈ π` binds `x` or `Γ ⊢ ψ : GRD(x)^p`;
       in particular, a guard for `x` can be extracted from a trigger iff the trigger guards `x`.
    2. `Guards^{m_Γ}_X(Φ) ≠ ⊥` iff `Γ ⊢ Φ : 𝔾⁺_X`. -/
theorem lemma_A_1 (Voc : Vocabulary) :
  (∀ (Ξ : RwSetting Voc) (Γ : ACtx Voc) (p : Pol) (x : Voc.𝕍) (π : GDisj Voc) (ψ : Formula Voc),
    (∃ π' ψ', TGX (Γ.m Ξ) p x π ψ π' ψ') ↔ (∀ κ ∈ π, κ.Binds x) ∨ Γ.Grd Ξ x p ψ) ∧
  (∀ (Ξ : RwSetting Voc) (Γ : ACtx Voc) (x : Voc.𝕍) (π : GDisj Voc) (ψ : Formula Voc),
    (∃ π' ψ', TGX (Γ.m Ξ) .pos x π ψ π' ψ') ↔ Γ.TrigGuards Ξ π ψ x) ∧
  (∀ (Ξ : RwSetting Voc) (Γ : ACtx Voc) (X : Set Voc.𝕍) (Φ : Formula Voc),
    Guards (Γ.m Ξ) X Φ ≠ none ↔ Γ.GSet Ξ .pos X Φ) :=
  Paper.lemma_A_1 (Voc := Voc)

/-- **Theorem A.2** (l.2232–2237): `□φ`, with let-normal form `L`, is in EF-MFOTL with clause set `Δ` iff the
    compilation of §4 succeeds on `□φ` with candidate clause set `Δ`: `TypeLet` accepts all lets, and
    `Γ ⊢ χ ↪^ℂ 𝒞` for the resulting `Γ` and some `𝒞 ∋ Δ`. The let-normal form is well formed (`LNF.WFA`). -/
theorem theorem_A_2 (Voc : Vocabulary) :
  ∀ (Ξ : RwSetting Voc) (L : LNF Voc), L.Valid → L.WFA → ∀ Δ : Set (EClause Voc),
    EFMFOTL Ξ L Δ ↔
      ∃ T, TypeLets Ξ L.lets = some T ∧ ∃ 𝒞, Rw Ξ T.Γ .C (bigAnd L.chis) 𝒞 ∧ Δ ∈ 𝒞 :=
  Paper.theorem_A_2 (Voc := Voc)

end Theorems

#print axioms Theorems.enforces
#print axioms Theorems.keeps_running
#print axioms Theorems.runs_ef
#print axioms Theorems.keeps_running_ef
#print axioms Theorems.theorem_4_1
#print axioms Theorems.lemma_4_2
#print axioms Theorems.theorem_4_3
#print axioms Theorems.lemma_A_1
#print axioms Theorems.theorem_A_2
