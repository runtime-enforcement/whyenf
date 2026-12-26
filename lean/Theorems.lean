/-
  **The main theorems, in one file.** Open the root folder of the repository in VS Code and start here.

  * `Theorems.enforces` (in the namespace `EnfflashVerified.Named`) is **the end-to-end guarantee**. If the compiler
    accepts a policy, then for every log the output of the tool is at any moment a beginning of an infinite trace that
    satisfies the policy at every time-point. It is about the tool as it runs: the compiler in Lean (`lean/compiler`),
    the engine in Rust as Aeneas translates it (`lean/engine/EnfflashCore/Extracted`), and the loop of the tool
    (`lean/trusted/Engine.lean`).
  * `Theorems.enforces_texts` is the same, starting from the texts of the policy and the signature.
  * `Theorems.enforces_traces` is about the engine inside Algorithm 1 of the paper, for every infinite trace of
    events.
  * `Theorems.runs_ef` is about `.ef` programs (`--program`): for every log, the tool gives the output of Algorithm 1
    with `μ` and `ν` as Algorithm 2 defines them for the program.
  * The paper's results come last: Theorems 4.1, 4.3 and A.2, Lemmas 4.2 and A.1. They are about **the paper's
    algorithms** (`lean/paper/Paper`), not about the tool.

  Each statement is written out in full here, and each proof is the existing theorem. The definitions used by the
  first four are in `lean/trusted` (`README.md` there says in which order to read them); those of the paper's
  results are in `lean/paper/Paper`, with their statements in `Paper/Claims.lean`.
  The `#print axioms` lines at the end must show only `propext`, `Classical.choice` and `Quot.sound`.
-/
import Proof.Main
import Paper.Proof.Main
import Paper.Proof.LetNormal
import Paper.Proof.Guards
import Paper.Proof.TypeSystem

namespace EnfflashVerified.Named.Theorems
open Paper Aeneas Aeneas.Std enfflash_core

/-! ## The tool -/

/-- **The compiler and the tool enforce the policy** (the end-to-end guarantee; `Enforces`,
    `lean/trusted/Enforces.lean`). -/
theorem enforces :
  ∀ (py : Option String) (fixSince : Bool) (sg : Efc.Sig) (f : Efc.Formula) (c : Efc.Core.Compiled),
  -- the compiler accepts the policy `f` and gives `c`
  Efc.Compiles py fixSince sg f c →
  -- the tool reads from the bytes `c.tables` what `c` says of the numbers in the program
  (∃ v t, vecOf (bytes c.tables) = .ok v ∧ load.tables v.slice = .ok (some t) ∧ Same t c) ∧
  -- the functions; Lean's floats with the same bits are equal (`Float` is opaque in Lean)
  ∀ M : Meaning, M.Ok sg → (∀ a b : Float, a.toBits = b.toBits → a = b) →
  -- the policy is a closed formula `φ`, over events `E` that include those of the log
  ∃ E : Finset (String × ℕ), (∀ n k, IsEvent sg n k → (n, k) ∈ E) ∧
  ∃ φ : UFormula (voc M E), formula M E f = some φ ∧ φ.fv = ∅ ∧
  -- the numbers by which the engine calls the user's functions
  ∃ num : Numbers, num.Of c ∧
  ∀ H : Host, Behaves M H c num →
  -- every infinite log in which time passes every bound at some entry other than `tick()`
  ∀ inp : ℕ → Entry, (∀ t, ∃ n, ¬ (inp n).isTick ∧ t < timeAt inp n) →
  -- one trace that satisfies `φ` at every time-point, and that all runs of the tool give
  ∃ σ' : Trace (voc M E).toSignature, (∀ i, φ.satTr σ' Val.empty i) ∧ Runs M E H sg c inp σ' :=
  EnfflashVerified.Named.enforces

/-- **From the texts of the policy and the signature** (`CompilesTexts`, `Proof/Named/Tool/Texts.lean`: the texts
    parse as `sg` and `f`, and the compiler accepts `f`). The conclusion is that of `enforces`. That the parsers read
    the texts as their author means them is trusted. -/
theorem enforces_texts (text sig : String) (py : Option String) (fixSince : Bool) (sg : Efc.Sig) (f : Efc.Formula)
    (c : Efc.Core.Compiled) (h : CompilesTexts text sig py fixSince sg f c) :
  -- the tool reads from the bytes `c.tables` what `c` says of the numbers in the program
  (∃ v t, vecOf (bytes c.tables) = .ok v ∧ load.tables v.slice = .ok (some t) ∧ Same t c) ∧
  -- the functions; Lean's floats with the same bits are equal (`Float` is opaque in Lean)
  ∀ M : Meaning, M.Ok sg → (∀ a b : Float, a.toBits = b.toBits → a = b) →
  -- the policy is a closed formula `φ`, over events `E` that include those of the log
  ∃ E : Finset (String × ℕ), (∀ n k, IsEvent sg n k → (n, k) ∈ E) ∧
  ∃ φ : UFormula (voc M E), formula M E f = some φ ∧ φ.fv = ∅ ∧
  -- the numbers by which the engine calls the user's functions
  ∃ num : Numbers, num.Of c ∧
  ∀ H : Host, Behaves M H c num →
  -- every infinite log in which time passes every bound at some entry other than `tick()`
  ∀ inp : ℕ → Entry, (∀ t, ∃ n, ¬ (inp n).isTick ∧ t < timeAt inp n) →
  -- one trace that satisfies `φ` at every time-point, and that all runs of the tool give
  ∃ σ' : Trace (voc M E).toSignature, (∀ i, φ.satTr σ' Val.empty i) ∧ Runs M E H sg c inp σ' :=
  EnfflashVerified.Named.enforces_texts text sig py fixSince sg f c h

/-- **The compiler and the engine enforce the policy, for every trace** (`EnforcesTraces`,
    `lean/proofs/Spec/Algorithm.lean`): Algorithm 1 of the paper with the engine's `react` as `μ` and `act` as `ν`. -/
theorem enforces_traces :
  ∀ (py : Option String) (fixSince : Bool) (sg : Efc.Sig) (f : Efc.Formula) (c : Efc.Core.Compiled),
  -- the compiler accepts the policy `f` and gives `c`
  Efc.Compiles py fixSince sg f c →
  -- the tool reads from the bytes `c.tables` what `c` says of the numbers in the program
  (∃ v t, vecOf (bytes c.tables) = .ok v ∧ load.tables v.slice = .ok (some t) ∧ Same t c) ∧
  -- the functions; Lean's floats with the same bits are equal (`Float` is opaque in Lean)
  ∀ M : Meaning, M.Ok sg → (∀ a b : Float, a.toBits = b.toBits → a = b) →
  -- the policy is a closed formula `φ`, over events `E` that include the signature's
  ∃ E : Finset (String × ℕ), (∀ n p, sg.find? n = some (.pred p) → (n, p.arity) ∈ E) ∧
  ∃ φ : UFormula (voc M E), formula M E f = some φ ∧ φ.fv = ∅ ∧
  -- the numbers by which the engine calls the user's functions
  ∃ num : Numbers, num.Of c ∧
  ∀ H : Host, Behaves M H c num →
  ∀ ord : ℕ → DB (voc M E).toSignature → List (Paper.Event (voc M E).toSignature),
    (∀ n D, D.Finite → ∀ ev, ev ∈ ord n D ↔ ev ∈ D) →
  -- every infinite input trace of events that the signature declares, with that number of arguments
  ∀ ρ : Trace (voc M E).toSignature, ρ.length = ⊤ →
    (∀ i, ∀ ev ∈ ρ.D i, ∃ p, sg.find? ev.e.1.1 = some (.pred p) ∧ p.arity = ev.e.1.2) →
  -- Algorithm 1, as long as the engine's calls return, outputs a prefix of a trace that satisfies `φ`
  -- at every time-point
  ∃ σ' : Trace (voc M E).toSignature, (∀ i, φ.satTr σ' Val.empty i) ∧
    ∀ k, ∃ s σ, (enforcer M E H sg c ord).run ρ k = some (s, σ) ∧ s ≠ .illegal ∧
      (s ≠ .stopped → ∀ i x, σ.seq.get? i = some x → σ'.seq.get? i = some x) :=
  EnfflashVerified.Named.enforces_traces

open Efc.EF.Src Efc.EfLoad in
/-- **The tool runs `.ef` programs as Algorithms 1 and 2 say** (`RunsEF`, `lean/trusted/RunsEF.lean`; the header of
    `lean/trusted/EF.lean` lists where its Algorithm 2 differs from the paper's). `s` is what the reader
    (`lean/trusted/ReadEF.lean`) makes of the file; that it reads the file as its author means it is trusted. -/
theorem runs_ef :
  ∀ (s : Source) (c : Efc.Core.Compiled), Loads s c →
  -- as in `Enforces`: the bytes, the functions, the events, the numbers, the log
  (∃ v t, vecOf (bytes c.tables) = .ok v ∧ load.tables v.slice = .ok (some t) ∧ Same t c) ∧
  ∀ M : Meaning, M.Ok (sigOf s) → (∀ a b : Float, a.toBits = b.toBits → a = b) →
  ∃ E : Finset (String × ℕ), (∀ n k, IsEvent (sigOf s) n k → (n, k) ∈ E) ∧
  ∃ num : Numbers, num.Of c ∧
  ∀ H : Host, Behaves M H c num →
  ∀ inp : ℕ → Entry, (∀ t, ∃ n, ¬ (inp n).isTick ∧ t < timeAt inp n) →
  -- `ρ` is the log without the entries that are `tick()` alone
  ∃ ρ : Trace (voc M E).toSignature, (∃ f : ℕ → ℕ, StrictMono f ∧ (∀ n, (∃ j, f j = n) ↔ ¬ (inp n).isTick) ∧
    ∀ j, ρ.seq.get? j = some (timeAt inp (f j), dbAt M E (sigOf s) inp (f j))) ∧
  -- `σ'` is the output of Algorithm 1 on `ρ`: it goes on from what each number `k` of iterations gives. None fails.
  ∃ σ' : Trace (voc M E).toSignature, (∀ k, ∃ st l σ, (efEnforcer M E s).run ρ k = some (some st, σ) ∧ σ.seq = .fin l ∧
    k ≤ l.length ∧ ∀ i x, l[i]? = some x → σ'.seq.get? i = some x) ∧
  -- and what holds of all runs of the tool in `Enforces` holds here, for this `σ'`
  Runs M E H (sigOf s) c inp σ' :=
  EnfflashVerified.Named.EfProof.runsEF

/-! ## The paper's results, about the paper's algorithms (statements: `Paper/Claims.lean`) -/

/-- **Theorem 4.1** (l.1142–1145): for any formula `□φ` in MFOTL, there exists an equivalent `ψ` in let-normal form.
    The lets of `ψ` bind fresh names: `ψ` is over `ℰ ⊎ L` for a finite set `L` of let names, and the equivalence is
    over the traces of the original signature. The equivalence is for valuations defined on the free variables. -/
theorem theorem_4_1 (Voc : Vocabulary) :
  ∀ φ : Formula Voc, φ.IsMFOTL →
    ∃ (L : Type) (_ : Finite L) (ιL : L → ℕ) (N : LNF (Voc.ext L ιL)),
      N.Valid ∧ N.FreshLets ∧
      ∀ σ v i, v.Covers φ.fv →
        ((Formula.Always φ).sat σ v i ↔ N.toFormula.sat (Str.embed σ) v i) :=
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
theorem theorem_4_3 (Voc : Vocabulary) :
  ∀ (Ξ : RwSetting Voc) (LetNormalForm : Formula Voc → LNF Voc) (φ : Formula Voc),
    φ.IsMFOTL → φ.fv = ∅ →
    let L := LetNormalForm (Formula.Always φ)
    L.Valid → WF Ξ φ L →
    (∀ σ : Trace Voc.toSignature, σ.length = ⊤ → Admissible {e | IsLet L.lets e} σ →
      ((Formula.Always φ).satTr σ Val.empty 0 ↔ L.toFormula.satTr σ Val.empty 0)) →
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

end EnfflashVerified.Named.Theorems

#print axioms EnfflashVerified.Named.Theorems.enforces
#print axioms EnfflashVerified.Named.Theorems.enforces_texts
#print axioms EnfflashVerified.Named.Theorems.enforces_traces
#print axioms EnfflashVerified.Named.Theorems.runs_ef
#print axioms EnfflashVerified.Named.Theorems.theorem_4_1
#print axioms EnfflashVerified.Named.Theorems.lemma_4_2
#print axioms EnfflashVerified.Named.Theorems.theorem_4_3
#print axioms EnfflashVerified.Named.Theorems.lemma_A_1
#print axioms EnfflashVerified.Named.Theorems.theorem_A_2
