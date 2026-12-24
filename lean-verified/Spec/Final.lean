/-
  **The end theorem's statement** (`EndToEnd`, proved in `Proof/EndFinal.lean`).

  For a typed formula `f0` with the signature `sg`, the functions `py` and the enforcement
  result `tnf`, that the compiler compiles (with `-fix-since` or not: `fixSince`) and loads
  into `o` (`Fragment.build`) and that is in
  the verified fragment (`Fragment.inFragment`, the only hypothesis on the compiler): the
  engine, given the loaded program (`EngineOf`), is a sound enforcer of the formula, for every
  semantics `S` that types the program's names (`VocOk`), comparisons that mean what the
  engine's tests do (`CmpsOk`), causable and suppressable events that cover the rules'
  (`CauSup`), and admissible inputs with no events of the program's own names (`AdmOk`).
-/
import Spec.Env
import Spec.Enforce
import Efc.Fragment

namespace EnfflashVerified
open Paper Efc Aeneas Aeneas.Std enfflash_core enfflash_core.eval enfflash_core.engine EnfflashCore

/-- The numbers the compiler gives the names of the program (`f0` compiled into `o`). -/
def fragNames (sg : Sig) (f0 : TyFormula) (o : Fragment.Out) : EFNames V :=
  mkNames o.sf (StaticCheck.staticOff o.sf sg o.tnf' o.pg f0) (StaticCheck.staticYs o.sf sg o.tnf' o.lf f0)

/-- The engine's input: the loaded program `l`, lifted. -/
structure EngineOf {R : Type} (table : ℕ → table.Table V R) (l : Core.Loaded) (prog : engine.Program V)
    (kinds : List (eval.Relation V R)) (ws : List (U32 × U64 × Option U64)) : Prop where
  prog : liftProgram l.prog = some prog
  rels : liftRels table l.rels = some kinds
  windows : l.windows.mapM liftWindow = some ws

/-- **The semantics `S` types the names of the program**: relations have the widths of the
    program, filter lets that of their parameters, comparisons are binary, lets and their
    obligations have the arities of their arguments; functions and aggregations have the
    arities they are used with, and equal operators mean the same; the functions declared stable
    are. -/
structure VocOk (S : Sem V) (sg : Sig) (f0 : TyFormula) (o : Fragment.Out) : Prop where
  typed : Typed S o.l
  agg : AggArity S o.l
  fns : FunTyped S o.l
  tests : ∀ (p : U32) args c, o.l.rels[p.val]? = some (.test args c) → S.voc.ι p = args.length
  checks : ∀ (p : U32) f, o.l.rels[p.val]? = some (.check f) → S.voc.ι p = 2
  lets : ∀ d ∈ o.lf.lets,
    S.voc.ι ((strNames (fragNames sg f0 o) o.l.operators).ev d.name) = d.args.length
  /-- The lets of the formula the front end pulls (those it inlines and those it keeps) have the
      arities of their parameters. -/
  inl : ∀ p ∈ Efc.frontLets false f0, S.voc.ι ((strNames (fragNames sg f0 o) o.l.operators).ev p.1) = p.2
  /-- The functions applied in the arguments of the instances of these lets take as many
      arguments as they are applied to. -/
  funs : ∀ p ∈ Efc.frontFuns false f0, S.voc.ιF ((strNames (fragNames sg f0 o) o.l.operators).fn p.1) = p.2
  obls : ∀ x ∈ o.tnf'.letNames, ∀ b : Bool,
    S.voc.ι ((strNames (fragNames sg f0 o) o.l.operators).ev ((if b then "Cau_" else "Sup_") ++ x)) =
      S.voc.ι ((strNames (fragNames sg f0 o) o.l.operators).ev x)
  dropped : ∀ items perClause known, EF.compileStages sg o.tnf' = .ok (items, perClause, known) →
    ∀ a, Dropped (o.pg.items.map EF.Item.defName) items a →
      S.voc.ι (toU32 (StaticCheck.staticOff o.sf sg o.tnf' o.pg f0 a.name)) = a.params.length
  stable : ∃ O : Paper.StabOrder S.voc, ∀ f ∈ stabOf (Check.stableOf sg o.l), Paper.Stable O f
  /-- Equal operators of the program mean the same. -/
  ops : ∀ k k' : U32, o.l.operators[k.val]? = o.l.operators[k'.val]? → (o.l.operators[k.val]?).isSome →
    S.ι' k = S.ι' k' ∧ HEq (S.ωhat k) (S.ωhat k')

/-- **The comparisons `T`**: `==` is equality, each is the function of the formulas that stands
    for it and the engine's test of it, and `≥` on the values of time-points orders them. -/
structure CmpsOk (S : Sem V) (sg : Sig) (f0 : TyFormula) (o : Fragment.Out) (tpv : ℕ → V)
    (T : EF.Cmp → V → V → Prop) : Prop where
  eq : ∀ x y, T .eq x y ↔ x = y
  fn : ∀ op x y (v : Val S.voc), T op x y ↔
    Term.eval v (.app ((fragNames sg f0 o).fn (opFn op)) [.const x, .const y]) =
      some ((fragNames sg f0 o).val (EF.domToEf (.int 1)))
  test : ∀ (f' : U32) op, o.l.tests[f'.val]? = some op → ∀ ds, ds ∈ S.test f' ↔ ∃ x y, ds = [x, y] ∧ T op x y
  tp : ∀ a b, T .ge (tpv a) (tpv b) → b ≤ a

/-- **The admissible inputs** have events of the program's relations only, and none of its
    lets, their obligations, its checks or `_tp`. -/
structure AdmOk (S : Sem V) (sg : Sig) (f0 : TyFormula) (o : Fragment.Out)
    (Adm : Paper.Trace S.voc.toSignature → Prop) : Prop where
  rels : ∀ ρ, Adm ρ → ∀ k, ∀ ev ∈ ρ.D k, ev.e.val < o.l.rels.length
  lets : ∀ ρ, Adm ρ → ∀ k, ∀ ev ∈ ρ.D k, ∀ d ∈ o.lf.lets, ev.e ≠ (strNames (fragNames sg f0 o) o.l.operators).ev d.name
  /-- nor of the lets the front end pulls (those it inlines included) -/
  inl : ∀ ρ, Adm ρ → ∀ k, ∀ ev ∈ ρ.D k, ∀ p ∈ Efc.frontLets false f0,
    ev.e ≠ (strNames (fragNames sg f0 o) o.l.operators).ev p.1
  obls : ∀ ρ, Adm ρ → ∀ k, ∀ ev ∈ ρ.D k, ∀ x ∈ o.tnf'.letNames, ∀ b : Bool,
    ev.e ≠ (fragNames sg f0 o).rel (Never.oblName x b)
  checks : ∀ ρ, Adm ρ → ∀ k, ∀ ev ∈ ρ.D k, ∀ f, o.l.rels[ev.e.val]? ≠ some (.check f)
  tp : ∀ ρ, Adm ρ → ∀ k, ∀ ev ∈ ρ.D k, ev.e ≠ (fragNames sg f0 o).rel "_tp"

/-- **The end theorem.** (The floats hypothesis is one on Lean's model of `Float`, which is
    opaque.) -/
def EndToEnd : Prop :=
  ∀ (fixSince : Bool) (sg : Sig) (f0 : TyFormula) (py : Option String) (tnf : Enf.TNFormula)
    (o : Fragment.Out),
    Fragment.build fixSince sg f0 py tnf = .ok o → Fragment.inFragment fixSince sg f0 py tnf = true →
  ∀ {R : Type} (S : Sem V) (table : ℕ → table.Table V R) (prog : engine.Program V)
    (kinds : List (eval.Relation V R)) (ws : List (U32 × U64 × Option U64)) (tpv : ℕ → V),
    EngineOf table o.l prog kinds ws →
  ∀ (Cau Sup : Set U32) (Adm : Paper.Trace S.voc.toSignature → Prop) (T : EF.Cmp → V → V → Prop),
    VocOk S sg f0 o → CmpsOk S sg f0 o tpv T → AdmOk S sg f0 o Adm →
    CauSup o.l Cau Sup → (∀ d ∈ o.lf.lets, (strNames (fragNames sg f0 o) o.l.operators).ev d.name ∉ Cau) →
    (∀ p ∈ Efc.frontLets false f0, (strNames (fragNames sg f0 o) o.l.operators).ev p.1 ∉ Cau) →
    (∀ a b : Float, a.toBits = b.toBits → a = b) →
  ∀ φ : UFormula S.voc, formula (Front.liftN (strNames (fragNames sg f0 o) o.l.operators)) f0 = some φ →
    SoundEnforcer (readback S o.l prog kinds ws tpv) Cau Sup Adm φ

end EnfflashVerified
