/-
  **The end theorem's statement** (`EndToEnd`, proved in `Proof/EndFinal.lean`).

  For a typed formula `f0` with the signature `sg`, the functions `py` and the enforcement
  result `tnf`, that the compiler compiles (with `-fix-since` or not: `fixSince`) and loads
  into `o` (`Fragment.build`) and that is in
  the verified fragment (`Fragment.inFragment`, the only hypothesis on the compiler): the
  engine, given the loaded program (`EngineOf`), is a sound enforcer of the formula, for every
  semantics `S` with the program's arities (`withArities`) whose functions are typed (`VocOk`), comparisons that mean what the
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

/-- **The arities of the program's names**: `S` with each number given the arity the compiler
    gives it (`Efc.Arity.of`: the widths of the relations, the parameters of the lets, and for an
    obligation that of its let; `Fragment.inFragment` checks that they are one per number). The
    end theorem is about `S` with these arities: the names of the input and of the formula are
    the signature's events, whose arities are their widths in the program. -/
def withArities (sg : Sig) (f0 : TyFormula) (o : Fragment.Out) (S : Sem V) : Sem V :=
  { S with ι := fun p => Efc.Arity.of sg f0 o.sf o.l o.pg o.tnf' o.lf p.val }

/-- **The functions of `S`**: they and the aggregations have the arities they are used with,
    equal operators mean the same, and the functions declared stable are. -/
structure VocOk (S : Sem V) (sg : Sig) (f0 : TyFormula) (o : Fragment.Out) : Prop where
  agg : AggArity S o.l
  fns : FunTyped S o.l
  /-- The functions applied in the arguments of the instances of the lets the front end inlines
      take as many arguments as they are applied to. -/
  funs : ∀ p ∈ Efc.frontFuns false f0, S.voc.ιF ((strNames (fragNames sg f0 o) o.l.operators).fn p.1) = p.2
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
  ∀ {R : Type} (S0 : Sem V), let S := withArities sg f0 o S0; ∀ (table : ℕ → table.Table V R) (prog : engine.Program V)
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
