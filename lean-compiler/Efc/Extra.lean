import Efc.Compile

/-! Checks run by `efc in-fragment` that are not in `compileChecked` (a leaf module: changing it
    rebuilds only the proofs that read it). -/

namespace Efc.EF

/-- The lets whose obligations the revalidated `tnf'` raises have no enforcement type and their
    bodies' free variables are parameters. -/
def extraOk (lf : LFormula TVar) (tnf' : Enf.TNFormula) : Bool :=
  (oblPols tnf').all fun xb => lf.lets.all fun d =>
    d.name != xb.1 || (d.enftype.isNone && (fv d.body).all fun z => d.args.any (·.1 == z))

end Efc.EF
