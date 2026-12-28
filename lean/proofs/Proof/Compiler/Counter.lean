/-
  **The fresh variables of the lets' clauses** are below a bound (`letsMax`): the largest
  counter a let's `compileVariant` reaches (`compileLets_has_le`); the snow clause of a `.now` let
  ends at its `compileLet`'s counter (`compileLet_now_snow`).
-/
import Proof.Compiler.StagesLet
import Proof.Compiler.SnowExactW

namespace EnfflashVerified
open Draft (Vocabulary Program Item Clause Interpretation Tables REv Eval Interp rows window Col Sign SecKind DKind Term Atom Filter Val EGuard EGuards GArg Label Formula Str
  WorkingSet evalList? Enforcer DB DBOf InDB shown Event repeatUntilUnchanged)
open EnfflashVerified.EfNew (Trace Seq runA proLoop proRange iter)
open Efc LoadProof

/-- The largest counter the first variants of `compileLets` reach. -/
def letsMax (sg : Efc.Sig) (letMap : Efc.AMap Enf.TLet) (mh en : List String) :
    List Enf.TLet → ℕ → ℕ
  | [], c => c
  | cl :: rest, c =>
    match EF.compileVariants sg letMap mh en cl (EF.parseLabelName cl.name).1 (EF.letVariants cl) c with
    | .ok (_, c') =>
      max (match EF.compileVariant sg letMap mh en cl (EF.parseLabelName cl.name).1 cl.name cl.switchPos c with
        | .ok (_, c1) => c1 | .error _ => 0) (max c' (letsMax sg letMap mh en rest c'))
    | .error _ => c

/-- `compileLets_has`, with the counter below `letsMax`. -/
theorem compileLets_has_le {sg : Efc.Sig} {letMap : Efc.AMap Efc.Enf.TLet} {mh en : List String} :
    ∀ {lets : List Efc.Enf.TLet} {n : ℕ} {items : List EF.Item},
    EF.compileLets sg letMap mh en lets n = .ok items → ∀ cl ∈ lets,
    ∃ c it c', EF.compileVariant sg letMap mh en cl (EF.parseLabelName cl.name).1 cl.name cl.switchPos c
      = .ok (it, c') ∧ it ∈ items ∧ c' ≤ letsMax sg letMap mh en lets n
  | [], n, items, h, cl, hcl => by cases hcl
  | cl0 :: lets, n, items, h, cl, hcl => by
    simp only [EF.compileLets] at h
    obtain ⟨⟨its, c⟩, h1, h⟩ := bind_ok' h
    obtain ⟨rest, h2, h⟩ := bind_ok' h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    rcases List.mem_cons.1 hcl with rfl | hcl
    · have hv : ∃ vs, EF.letVariants cl = (cl.name, cl.switchPos) :: vs := by
        unfold EF.letVariants; split <;> exact ⟨_, rfl⟩
      obtain ⟨vs, hv⟩ := hv
      have h1' := h1
      rw [hv] at h1'
      simp only [EF.compileVariants] at h1'
      obtain ⟨⟨a, c1⟩, h1a, h1'⟩ := bind_ok' h1'
      obtain ⟨⟨r, c2⟩, -, h1'⟩ := bind_ok' h1'
      simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h1'
      obtain ⟨rfl, -⟩ := h1'
      refine ⟨n, a, c1, h1a, List.mem_append_left _ (.head _), ?_⟩
      simp only [letsMax, h1, h1a]
      exact le_max_left _ _
    · obtain ⟨c0, it, c', h3, hit, hle⟩ := compileLets_has_le h2 cl hcl
      refine ⟨c0, it, c', h3, List.mem_append_right _ hit, ?_⟩
      simp only [letsMax, h1]
      exact le_trans hle (le_trans (le_max_right _ _) (le_max_right _ _))

/-- **The `_neg` variant of a let with a negative body** is compiled from its negative switch,
    its counter below `letsMax`. -/
theorem compileLets_has_neg {sg : Efc.Sig} {letMap : Efc.AMap Efc.Enf.TLet} {mh en : List String} :
    ∀ {lets : List Efc.Enf.TLet} {n : ℕ} {items : List EF.Item},
    EF.compileLets sg letMap mh en lets n = .ok items → ∀ cl ∈ lets, ∀ b, cl.bodyNeg = some b →
    ∃ c it c', EF.compileVariant sg letMap mh en cl (EF.parseLabelName cl.name).1 (cl.name ++ "_neg")
      cl.switchNeg c = .ok (it, c') ∧ it ∈ items ∧ c' ≤ letsMax sg letMap mh en lets n
  | [], n, items, h, cl, hcl, _, _ => by cases hcl
  | cl0 :: lets, n, items, h, cl, hcl, b, hb => by
    simp only [EF.compileLets] at h
    obtain ⟨⟨its, c⟩, h1, h⟩ := bind_ok' h
    obtain ⟨rest, h2, h⟩ := bind_ok' h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    rcases List.mem_cons.1 hcl with rfl | hcl
    · have hv : EF.letVariants cl = [(cl.name, cl.switchPos), (cl.name ++ "_pos", cl.switchPos),
          (cl.name ++ "_neg", cl.switchNeg)] := by
        unfold EF.letVariants; rw [hb]
      have h1' := h1
      rw [hv] at h1'
      simp only [EF.compileVariants] at h1'
      obtain ⟨⟨a, c1⟩, -, h1'⟩ := bind_ok' h1'
      obtain ⟨⟨r, c2⟩, h1b, h1'⟩ := bind_ok' h1'
      simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h1'
      obtain ⟨rfl, rfl⟩ := h1'
      obtain ⟨⟨a2, c3⟩, -, h1b⟩ := bind_ok' h1b
      obtain ⟨⟨r2, c4⟩, h2b, h1b⟩ := bind_ok' h1b
      simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h1b
      obtain ⟨rfl, rfl⟩ := h1b
      obtain ⟨⟨a3, c5⟩, h3a, h2b⟩ := bind_ok' h2b
      obtain ⟨⟨r3, c6⟩, h3b, h2b⟩ := bind_ok' h2b
      simp only [EF.compileVariants, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h3b h2b
      obtain ⟨rfl, rfl⟩ := h3b
      obtain ⟨rfl, rfl⟩ := h2b
      refine ⟨c3, a3, c5, h3a, List.mem_append_left _ (by simp), ?_⟩
      simp only [letsMax, h1]
      exact le_trans (le_max_left _ _) (le_max_right _ _)
    · obtain ⟨c0, it, c', h3, hit, hle⟩ := compileLets_has_neg h2 cl hcl b hb
      refine ⟨c0, it, c', h3, List.mem_append_right _ hit, ?_⟩
      simp only [letsMax, h1]
      exact le_trans hle (le_trans (le_max_right _ _) (le_max_right _ _))

/-- The snow clause of a `.now` let (neither forced to be a filter nor exact) ends at the
    counter of its `compileLet`. -/
theorem compileLet_now_snow {sg : Efc.Sig} {letMap : Efc.AMap Efc.Enf.TLet} {nm : String}
    {label : Option String} {args : List (Efc.TVar × Option Efc.Ty)} {pf held ex : Bool}
    {t : Efc.Enf.Trigger} {it : EF.Item} {n n' : ℕ}
    (h : (EF.compileLet sg letMap nm label args false pf (.now t) held ex).run n = .ok (it, n')) :
    ∃ d n0, it = .let_ d ∧ (snowC sg letMap ex t).run n0 = .ok (d.clause, n') := by
  simp only [EF.compileLet] at h
  split at h
  · exact (cm_throw_bind h).elim
  obtain ⟨_, n0, -, h⟩ := cm_bind h
  split at h
  · exact (cm_throw_bind h).elim
  obtain ⟨_, n1, -, h⟩ := cm_bind h
  cases ex <;> simp only [Bool.false_eq_true, ↓reduceIte] at h <;>
  · obtain ⟨y, n2, hy, h⟩ := cm_bind h
    split at h
    · split at h
      · exact (cm_throw_bind h).elim
      · obtain ⟨_, n3, h3, h⟩ := cm_bind h
        obtain ⟨-, rfl⟩ := cm_pure h3
        obtain ⟨rfl, rfl⟩ := cm_pure h
        exact ⟨_, n1, rfl, hy⟩
    · obtain ⟨_, n3, h3, h⟩ := cm_bind h
      obtain ⟨-, rfl⟩ := cm_pure h3
      obtain ⟨rfl, rfl⟩ := cm_pure h
      exact ⟨_, n1, rfl, hy⟩


/-- `compileVariant_run`, with the counter. -/
theorem compileVariant_run' {sg : Efc.Sig} {letMap : Efc.AMap Efc.Enf.TLet} {mh en : List String}
    {cl : Efc.Enf.TLet} {label : Option String} {vname : String} {sw : Efc.Enf.Switch}
    {n n' : ℕ} {it : EF.Item}
    (h : EF.compileVariant sg letMap mh en cl label vname (some sw) n = .ok (it, n')) :
    ∃ it0, (EF.compileLet sg letMap vname label cl.args cl.forceFilter cl.probeFilter sw
        (en.contains vname) cl.exactClause).run n = .ok (it0, n') ∧
      it = (match it0 with
        | .table td => if mh.contains vname then .table (EF.markHeld td) else .table td
        | it0 => it0) := by
  simp only [EF.compileVariant] at h
  have tail : ∀ {x : Except String Unit}, x = .ok () →
      (do x
          let d ← StateT.run (EF.compileLet sg letMap vname label cl.args cl.forceFilter cl.probeFilter sw
            (en.contains vname) cl.exactClause) n
          pure (match d.1 with
            | EF.Item.table td => if mh.contains vname = true then EF.Item.table (EF.markHeld td) else EF.Item.table td
            | it => it, d.2) : Except String (EF.Item × ℕ)) = .ok (it, n') →
      ∃ it0, (EF.compileLet sg letMap vname label cl.args cl.forceFilter cl.probeFilter sw
          (en.contains vname) cl.exactClause).run n = .ok (it0, n') ∧
        it = (match it0 with
          | .table td => if mh.contains vname then .table (EF.markHeld td) else .table td
          | it0 => it0) := by
    intro x hx h
    subst hx
    obtain ⟨_, -, h⟩ := bind_ok' h
    obtain ⟨⟨a, b⟩, hr, h⟩ := bind_ok' h
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨a, hr, rfl⟩
  split at h
  · split at h
    · exact tail rfl h
    · obtain ⟨_, he, -⟩ := bind_ok' h
      simp [throw, throwThe, MonadExceptOf.throw] at he
  · exact tail rfl h

/-- The lets marked held in the effects (`compileStages`). -/
def stagesMarked (tnf : Enf.TNFormula) : List String :=
  tnf.clauses.flatMap fun c =>
    (c.effects.filterMap EF.Effect.held).filterMap fun h => if h.marker then some h.name else none

/-- The held lets of the effects (`compileStages`). -/
def stagesExcuses (tnf : Enf.TNFormula) : List String :=
  tnf.clauses.flatMap fun c => (c.effects.filterMap EF.Effect.held).map (·.name)

/-- The largest counter of the lets' clauses in `compileStages`: the fresh variables of the
    lets are `fname k` for `k` below it. -/
def stagesMax (sg : Efc.Sig) (tnf : Enf.TNFormula) : ℕ :=
  match tnf.letNames.mapM (EF.findLet tnf.letMap) with
  | .ok lets => letsMax sg tnf.letMap (stagesMarked tnf) (stagesExcuses tnf) lets 0
  | .error _ => 0

/-- **The run of a let's `compileLet`** in `compileStages`, its counter below `stagesMax`. -/
theorem stages_let_run {sg : Efc.Sig} {tnf : Efc.Enf.TNFormula} {items : List EF.Item}
    {pc : List (List EF.RuleDef)} {known : List String}
    (hst : EF.compileStages sg tnf = .ok (items, pc, known))
    {x : String} (hmem : x ∈ tnf.letNames) {tl : Enf.TLet} (htl : AMap.find tnf.letMap x = some tl)
    (hname : tl.name = x) {sw : Enf.Switch} (hsw : tl.switchPos = some sw) :
    ∃ label n n' it0, (EF.compileLet sg tnf.letMap x label tl.args tl.forceFilter tl.probeFilter sw
        ((stagesExcuses tnf).contains x) tl.exactClause).run n = .ok (it0, n') ∧ n' ≤ stagesMax sg tnf ∧
      (match it0 with
        | .table td => if (stagesMarked tnf).contains x then EF.Item.table (EF.markHeld td) else .table td
        | it0 => it0) ∈ items := by
  unfold EF.compileStages at hst
  obtain ⟨lets, hlets, hst⟩ := bind_ok' hst
  obtain ⟨its, hits, hst⟩ := bind_ok' hst
  obtain ⟨_, -, hst⟩ := bind_ok' hst
  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hst
  obtain ⟨rfl, -, -⟩ := hst
  have htlm : tl ∈ lets := mapM_except_mem hlets _ hmem tl (by simp [EF.findLet, htl, pure, Except.pure])
  obtain ⟨c, it, c', hv, hit, hle⟩ := compileLets_has_le hits tl htlm
  rw [hsw, hname] at hv
  obtain ⟨it0, hrun, rfl⟩ := compileVariant_run' hv
  refine ⟨_, c, c', it0, hrun, ?_, hit⟩
  unfold stagesMax; rw [hlets]; exact hle

/-- **The run of the `_neg` variant of a let with a negative body** in `compileStages`, its
    counter below `stagesMax`. -/
theorem stages_neg_run {sg : Efc.Sig} {tnf : Efc.Enf.TNFormula} {items : List EF.Item}
    {pc : List (List EF.RuleDef)} {known : List String}
    (hst : EF.compileStages sg tnf = .ok (items, pc, known))
    {x : String} (hmem : x ∈ tnf.letNames) {tl : Efc.Enf.TLet} (htl : AMap.find tnf.letMap x = some tl)
    (hname : tl.name = x) {b : Enf.TF} (hb : tl.bodyNeg = some b) {sw : Enf.Switch} (hsw : tl.switchNeg = some sw) :
    ∃ label n n' it0, (EF.compileLet sg tnf.letMap (x ++ "_neg") label tl.args tl.forceFilter tl.probeFilter sw
        ((stagesExcuses tnf).contains (x ++ "_neg")) tl.exactClause).run n = .ok (it0, n') ∧ n' ≤ stagesMax sg tnf ∧
      (match it0 with
        | .table td => if (stagesMarked tnf).contains (x ++ "_neg") then EF.Item.table (EF.markHeld td) else .table td
        | it0 => it0) ∈ items := by
  unfold EF.compileStages at hst
  obtain ⟨lets, hlets, hst⟩ := bind_ok' hst
  obtain ⟨its, hits, hst⟩ := bind_ok' hst
  obtain ⟨_, -, hst⟩ := bind_ok' hst
  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hst
  obtain ⟨rfl, -, -⟩ := hst
  have htlm : tl ∈ lets := mapM_except_mem hlets _ hmem tl (by simp [EF.findLet, htl, pure, Except.pure])
  obtain ⟨c, it, c', hv, hit, hle⟩ := compileLets_has_neg hits tl htlm b hb
  rw [hsw, hname] at hv
  obtain ⟨it0, hrun, rfl⟩ := compileVariant_run' hv
  refine ⟨_, c, c', it0, hrun, ?_, hit⟩
  unfold stagesMax; rw [hlets]; exact hle

end EnfflashVerified
