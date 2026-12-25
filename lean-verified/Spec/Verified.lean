/-
  **The end-to-end theorem's statement** (`Verified`, proved in `Proof/Verified.lean`).

  From the texts of a policy (`formula`), a signature (`sig`) and the Python functions (`py`)
  to the output of the engine's run: if the signature and the formula parse (`parseSig`,
  `parseFormula`, `Formula.init`, trusted definitions of the compiler) into `sg` and `f`, and
  the verified mode of `compileExport` gives the program `o` (`verifiedFront`, then, with any
  result `t` of the extraction, which runs in `IO`, `verifiedBuild`), then for every meaning
  `I` of the functions, operators and comparisons:

  * `f` has a meaning `φ`, a closed MFOTL formula, for a numbering `N` of its names that means
    what `NamesOk` says (on `f0`, the compiler's typed copy of `f`, with the same names) and
    numbers `f`'s variables apart;
  * for the engine started on `o` by the driver loop (`Spec/Driver.lean`, trusted) — with
    the Rust functions that behave as `I` says (`Lawful`), the rows of `coll.rs` (`Rowlike`,
    `mk`), the program copied into the engine's types (`EngineOf`, new tables) — and every
    input `inp` that the driver sees as an infinite trace `ρ` over the signature (`Sees`,
    `AdmOk`): there is an infinite trace `σ'` that satisfies `φ`, and after any `k`
    time-points of the input (with timestamps and sizes that fit the engine's integers),
    every call of the engine returns and the driver's output is a prefix of `σ'`, with at
    least `k` time-points.

  `NoTick` (a time-point is never exactly `tick()`) is an assumption of this draft, kept
  apart: the driver does not call the engine on such a time-point.
-/
import Spec.Driver
import Spec.Engine
import Efc.Export

namespace EnfflashVerified
open Paper Efc Aeneas Aeneas.Std enfflash_core enfflash_core.eval enfflash_core.engine EnfflashCore

/-- No time-point of the input is exactly `tick()`. -/
def NoTick (inp : ℕ → TimePoint) : Prop := ∀ i, isTick (inp i) = false

/-- The first `k` time-points of the input fit the engine's integers. -/
def Fits (inp : ℕ → TimePoint) (k : ℕ) : Prop :=
  ∀ i < k, (inp i).ts < 2 ^ 64 ∧ (inp i).events.length + 3 ≤ Usize.max

/-- `outs` is a prefix of `σ'`: its time-points, with their events as pairs. -/
def PrefixOf {S : Sem V} (outs : List OutTP) (σ' : Trace S.voc.toSignature) : Prop :=
  ∀ j (h : j < outs.length), σ'.τ j = outs[j].ts ∧ Event.raw '' σ'.D j = outs[j].db

/-- **The end-to-end theorem.** (The floats hypothesis is one on Lean's model of `Float`, which
    is opaque.) -/
def Verified : Prop :=
  ∀ (text sig : String) (py : Option String) (fixSince : Bool) (sg : Sig) (f : Efc.Formula)
    (f0 : TyFormula) (nf : Enf.NFormula) (t : Enf.TNFormula) (o : Fragment.Out),
    parseSig sig = .ok sg → (parseFormula text >>= Formula.init) = .ok f →
    verifiedFront fixSince sg f = .ok (f0, nf) → verifiedBuild fixSince sg f f0 py t = .ok o →
  ∀ (I : Interp), let S := semOf sg f0 o I;
  ∃ N : Names String V, NamesOk sg f0 o I N ∧
    (∀ x ∈ F.allVars f, ∀ y ∈ F.allVars f, N.var x = N.var y → x = y) ∧
  ∃ φ : UFormula S.voc, formula N f = some φ ∧ φ.fv = ∅ ∧
  -- the engine and the driver
  ∀ {R F : Type} (K : coll.Key V) (Tup : coll.Tuple R V) (J : coll.Functions F V)
    (cells : R → List V) (mk : List V → R) (funs : F),
    Rowlike Tup cells → (∀ vs, cells (mk vs) = vs) → Lawful J funs S →
  ∀ (table : ℕ → table.Table V R) (prog : engine.Program V) (kinds : List (eval.Relation V R))
    (ws : List (U32 × U64 × Option U64)),
    EngineOf table o.l prog kinds ws →
    (∀ p < o.l.rels.length, Blank cells (table p) ∧ (table p).width.val = (Efc.Check.width o.l.rels p).getD 0) →
  ∀ (rels : alloc.vec.Vec (eval.Relation V R)) (windows : alloc.vec.Vec (U32 × U64 × Option U64)),
    rels.val = kinds → windows.val = ws →
  -- the input
  ∀ (Cau Sup : Set U32) (Adm : Trace S.voc.toSignature → Prop),
    InterpOk sg I (fun n => EF.domToEf (.int n)) → AdmOk S sg o Adm → CauSup o.l Cau Sup →
    (∀ p ∈ Cau, SigEvent sg o p) → (∀ a b : Float, a.toBits = b.toBits → a = b) →
  ∀ (inp : ℕ → TimePoint) (ρ : Trace S.voc.toSignature), ρ.length = ⊤ → Adm ρ → Sees o.l inp ρ →
    NoTick inp →
  ∃ σ' : Trace S.voc.toSignature, σ'.length = ⊤ ∧ φ.satTr σ' Val.empty 0 ∧
    ∀ k, Fits inp k →
      Ret (driverRun K Tup J cells mk o.l prog funs rels windows inp k) fun outs =>
        k ≤ outs.length ∧ PrefixOf outs σ'

end EnfflashVerified
