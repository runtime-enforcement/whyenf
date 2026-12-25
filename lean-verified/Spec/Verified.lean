/-
  **The end-to-end theorem's statement** (`Verified`, proved in `Proof/Verified.lean`).

  From the texts of a policy (`text`), a signature (`sig`) and the Python functions (`py`) to
  the output of the engine's run: if the signature and the formula parse (`parseSig`,
  `parseFormula`, `Formula.init`, trusted definitions of the compiler) into `sg` and `f`, and
  the verified mode of `compileExport` gives the program `o` (`verifiedFront`, then, with any
  result `t` of the extraction, which runs in `IO`, `verifiedBuild`), then for every meaning
  `I` of the functions, operators and comparisons:

  * `f` has a meaning `φ`, a closed MFOTL formula, for a numbering `N` of its names that means
    what `NamesOk` says (stated on `f0`, the compiler's typed copy of `f`, which has the same
    names), numbers `f`'s variables apart, and gives each event of the signature in `f` the
    number the driver gives its name;
  * for the engine started on `o` by the driver loop (`Spec/Driver.lean`, trusted), with
    Rust functions that behave as `I` says (`Lawful`), rows as `coll.rs` makes them
    (`Rowlike`), the program copied into the engine's types (`EngineOf`, new tables), causable
    events of the signature or obligations (`Cau`, as Theorem 4.3 of the paper), and every
    input `inp` that the driver sees as an infinite trace `ρ` over the signature (`Sees`, which
    leaves out the time-points that are exactly `tick()`; `AdmOk`): there is an infinite trace
    `σ'` that satisfies `φ`, such that the driver's output after any `k` time-points of the
    input, if the run returns, is a prefix of `σ'` with at least as many time-points as the
    input had that are not `tick()`.

  This is partial correctness (`Ret`: a run that fails, such as on a timestamp beyond `u64`,
  or does not end, satisfies it) and soundness only: no claim of transparency or termination.
-/
import Spec.Driver
import Spec.Engine
import Efc.Export

namespace EnfflashVerified
open Paper Efc Aeneas Aeneas.Std enfflash_core enfflash_core.eval enfflash_core.engine EnfflashCore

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
    (∀ e, e ∈ fNames f ↔ e ∈ fNames f0) ∧
    (∀ e ∈ fNames f, Arity.isEvent sg e = true → number o.l e = some (N.ev e)) ∧
  ∃ φ : UFormula S.voc, formula N f = some φ ∧ φ.fv = ∅ ∧
  -- the engine and the driver
  ∀ {R F : Type} (K : coll.Key V) (Tup : coll.Tuple R V) (J : coll.Functions F V)
    (cells : R → List V) (funs : F),
    Rowlike Tup cells → Lawful J funs S →
  ∀ (table : ℕ → table.Table V R) (prog : engine.Program V) (kinds : List (eval.Relation V R))
    (ws : List (U32 × U64 × Option U64)),
    EngineOf table o.l prog kinds ws →
    (∀ p < o.l.rels.length, Blank cells (table p) ∧ (table p).width.val = (Efc.Check.width o.l.rels p).getD 0) →
  ∀ (rels : alloc.vec.Vec (eval.Relation V R)) (windows : alloc.vec.Vec (U32 × U64 × Option U64)),
    rels.val = kinds → windows.val = ws →
  -- the input
  ∀ (Cau Sup : Set U32) (Adm : Trace S.voc.toSignature → Prop),
    InterpOk sg I (fun n => EF.domToEf (.int n)) → AdmOk S sg o Adm → CauSup o.l Cau Sup →
    (∀ p ∈ Cau, SigEvent sg o p ∨ Internal o p) → (∀ a b : Float, a.toBits = b.toBits → a = b) →
  ∀ (inp : ℕ → TimePoint) (ρ : Trace S.voc.toSignature), ρ.length = ⊤ → Adm ρ → Sees o.l inp ρ →
  ∃ σ' : Trace S.voc.toSignature, σ'.length = ⊤ ∧ φ.satTr σ' Val.empty 0 ∧
    ∀ k, Ret (driverRun K Tup J cells o.l prog funs rels windows inp k) fun outs =>
        k ≤ outs.length ∧ PrefixOf outs σ'

end EnfflashVerified
