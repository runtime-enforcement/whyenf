/-
  **The item of a let** (`stages_let_item`): `compileStages` compiles each let of the formula
  that has a switch into an item of its kind (`KindOf`), named by the let (`compileLet_name`),
  a table marked if it is a marked held one.
-/
import Proof.Compiler.HeldItem
import Proof.Compiler.HeldProv

namespace EnfflashVerified
open Draft (Vocabulary Program Item Clause Interpretation Tables REv Eval Interp rows window Col Sign SecKind DKind Term Atom Filter Val EGuard EGuards GArg Label Formula Str
  WorkingSet evalList? Enforcer DB DBOf InDB shown Event repeatUntilUnchanged)
open EnfflashVerified.EfNew (Trace Seq runA proLoop proRange iter)
open Efc LoadProof

/-- The item of `compileLet` has the (sanitized) name of the let. -/
theorem compileLet_name {sg : Efc.Sig} {letMap : Efc.AMap Efc.Enf.TLet} {nm : String}
    {label : Option String} {args : List (Efc.TVar × Option Efc.Ty)} {ff pf held ex : Bool}
    {sw : Efc.Enf.Switch} {it : EF.Item} {n n' : ℕ}
    (h : (EF.compileLet sg letMap nm label args ff pf sw held ex).run n = .ok (it, n')) :
    it.defName = EF.san nm := by
  cases sw with
  | now t => obtain ⟨d, rfl, hd⟩ := compileLet_now_name h; exact hd
  | once iv t => obtain ⟨d, rfl, hd⟩ := compileLet_once_name h; exact hd
  | since iv l r =>
    simp only [EF.compileLet] at h
    split at h
    · exact (cm_throw_bind h).elim
    obtain ⟨_, n1, -, h⟩ := cm_bind h
    split at h
    · exact (cm_throw_bind h).elim
    obtain ⟨_, n1', -, h⟩ := cm_bind h
    split at h
    · exact (cm_throw_bind h).elim
    obtain ⟨_, n1'', -, h⟩ := cm_bind h
    obtain ⟨rm, n2, -, h⟩ := cm_bind h
    obtain ⟨ad, n3, -, h⟩ := cm_bind h
    obtain ⟨rfl, -⟩ := cm_pure h
    rfl
  | prev iv t =>
    simp only [EF.compileLet] at h
    obtain ⟨y, n2, -, h⟩ := cm_bind h
    obtain ⟨rfl, -⟩ := cm_pure h
    rfl
  | agg ai t =>
    simp only [EF.compileLet] at h
    split at h
    · exact (cm_throw_bind h).elim
    obtain ⟨_, n1, -, h⟩ := cm_bind h
    obtain ⟨y, n2, -, h⟩ := cm_bind h
    split at h
    · obtain ⟨bv, n3, hbv, h⟩ := cm_bind h
      obtain ⟨rfl, -⟩ := cm_pure hbv
      obtain ⟨rfl, -⟩ := cm_pure h
      rfl
    · exact (cm_throw_bind h).elim
  | top ti t =>
    simp only [EF.compileLet] at h
    split at h
    · exact (cm_throw_bind h).elim
    obtain ⟨_, n1, -, h⟩ := cm_bind h
    obtain ⟨y, n2, -, h⟩ := cm_bind h
    split at h
    · obtain ⟨bv, n3, hbv, h⟩ := cm_bind h
      obtain ⟨rfl, -⟩ := cm_pure hbv
      obtain ⟨rfl, -⟩ := cm_pure h
      rfl
    · exact (cm_throw_bind h).elim

/-- **The item of a let**: `compileStages` compiles each let of the formula with a switch
    into an item of its kind, named by the let (a table marked if it is a marked held one). -/
theorem stages_let_item {sg : Efc.Sig} {tnf : Efc.Enf.TNFormula} {items : List EF.Item}
    {pc : List (List EF.RuleDef)} {known : List String}
    (hst : EF.compileStages sg tnf = .ok (items, pc, known))
    {x : String} (hmem : x ∈ tnf.letNames) {tl : Enf.TLet} (htl : AMap.find tnf.letMap x = some tl)
    (hname : tl.name = x) {sw : Enf.Switch} (hsw : tl.switchPos = some sw) :
    ∃ (ff held ex : Bool) (it0 : EF.Item) (mh : Bool), KindOf sg tnf.letMap tl.args ff held ex sw it0 ∧ it0.defName = EF.san x ∧
      ff = tl.forceFilter ∧ ex = tl.exactClause ∧
      (match it0 with
        | .table td => if mh then EF.Item.table (EF.markHeld td) else .table td
        | it0 => it0) ∈ items := by
  unfold EF.compileStages at hst
  obtain ⟨lets, hlets, hst⟩ := bind_ok' hst
  obtain ⟨its, hits, hst⟩ := bind_ok' hst
  obtain ⟨_, -, hst⟩ := bind_ok' hst
  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hst
  obtain ⟨rfl, -, -⟩ := hst
  have htlm : tl ∈ lets := mapM_except_mem hlets _ hmem tl (by simp [EF.findLet, htl, pure, Except.pure])
  obtain ⟨c, it, c', hv, hit⟩ := compileLets_has hits tl htlm
  rw [hsw, hname] at hv
  obtain ⟨it0, n1, hrun, rfl⟩ := compileVariant_run hv
  exact ⟨_, _, _, it0, _, compileLet_kind hrun, compileLet_name hrun, rfl, rfl, hit⟩

end EnfflashVerified
