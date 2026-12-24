/-
  `compileChecked`: the formula's clauses that `compile` gets are those `replay` rebuilds from
  the solution's derivation (`checked_main`), so `replay_sound` covers them.
-/
import Proof.Compiler.CompileRef
import Proof.Compiler.PastOnly

namespace EnfflashVerified
open Efc

theorem checked_main {sg : Efc.Sig} {py : Option String} {tnf : Enf.TNFormula} {prog : EF.Program}
    (h : EF.compileChecked sg py tnf (strict := true) = .ok prog) :
    ∃ tnf' : Enf.TNFormula, EF.revalidate sg tnf true = .ok tnf' ∧ EF.compile sg py tnf' = .ok prog ∧
      EF.droppedPlain sg tnf' prog = true ∧
      EF.heldObl tnf' = false ∧
      EF.nowRecipesOk tnf' = true ∧ EF.heldNamesOk tnf' = true ∧
      (∃ lm, tnf.letMap.mapM (fun (k, tl) => do
        let tl ← EF.rebuildAgg sg tnf.aggReplays (true && (EF.letPols tnf).any (·.1 == tl.name)) tl
        let tl ← EF.rebuildTable sg tnf.tableReplays (EF.letCaused tnf tl.name || true &&
          (EF.letSuppressed tnf tl.name || true && (EF.letPols tnf).any (·.1 == tl.name))) tl
        pure (k, ← EF.rebuildNow sg tnf.nowReplays (EF.letCaused tnf)
        (EF.letSuppressed tnf) tl true (fun x => true && (EF.letPols tnf).any (·.1 == x))
        (fun x => true && (EF.letPols tnf).contains (x, true))
        (fun x => true && (EF.letPols tnf).contains (x, false)))) = .ok lm ∧
        tnf'.letMap = (match tnf.mainReplay with
          | some ((_, _, held), _) => lm.map fun (k, tl) => (k, EF.heldFix held k tl)
          | none => lm)) ∧
      tnf'.mainReplay = tnf.mainReplay ∧
      tnf'.letNames = tnf.letNames ∧
      (∃ b allowTable held m f d, tnf.mainReplay = some ((b, allowTable, held), m, f, d) ∧
        Enf.replay { sg, b, allowTable, held } m .cau f d = some (tnf'.clauses.take tnf'.mainCount)) ∧
      EF.letsOrdered tnf' = true ∧ EF.oblNamesOk tnf' = true ∧
      EF.replayBodiesOk tnf' = true ∧ EF.switchReservedOk tnf' = true ∧ EF.oblRecipesOk tnf' = true ∧ EF.recipeBodiesOk tnf' = true ∧ tnf'.nowReplays = tnf.nowReplays ∧ tnf'.tableReplays = tnf.tableReplays ∧
      tnf'.letChecks = tnf.letChecks ∧
      ∃ lcs, tnf.letChecks.mapM (fun (r, d) => Enf.rebuildLet sg (EF.mainHeld tnf) r d) = some lcs ∧
        tnf'.clauses.drop tnf'.mainCount = lcs.flatten.reverse := by
  simp only [EF.compileChecked] at h
  obtain ⟨tnf', hv, hc⟩ := bind_ok' h
  have hho : EF.heldObl tnf' = false := by
    cases hh : EF.heldObl tnf'
    · rfl
    · rw [hh] at hc; simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hc
  rw [hho] at hc
  simp only [Bool.false_eq_true, if_false, pure, Except.pure, bind, Except.bind] at hc
  have hhn : EF.heldNamesOk tnf' = true := by
    cases hh : EF.heldNamesOk tnf'
    · rw [hh] at hc; simp [throw, throwThe, MonadExceptOf.throw, Except.bind] at hc
    · rfl
  rw [hhn] at hc
  simp only [Bool.not_true, Bool.true_and, Bool.false_eq_true, if_false] at hc
  have hnr : EF.nowRecipesOk tnf' = true := by
    cases hh : EF.nowRecipesOk tnf'
    · rw [hh] at hc; simp [throw, throwThe, MonadExceptOf.throw] at hc
    · rfl
  rw [hnr] at hc
  simp only [Bool.not_true, Bool.true_and, Bool.false_eq_true, if_false] at hc
  have hlo : EF.letsOrdered tnf' = true := by
    cases hh : EF.letsOrdered tnf'
    · rw [hh] at hc; simp [throw, throwThe, MonadExceptOf.throw] at hc
    · rfl
  rw [hlo] at hc
  simp only [Bool.not_true, Bool.true_and, Bool.false_eq_true, if_false] at hc
  have hon : EF.oblNamesOk tnf' = true := by
    cases hh : EF.oblNamesOk tnf'
    · rw [hh] at hc; simp [throw, throwThe, MonadExceptOf.throw] at hc
    · rfl
  rw [hon] at hc
  simp only [Bool.not_true, Bool.true_and, Bool.false_eq_true, if_false] at hc
  have hrb : EF.replayBodiesOk tnf' = true := by
    cases hh : EF.replayBodiesOk tnf'
    · rw [hh] at hc; simp [throw, throwThe, MonadExceptOf.throw] at hc
    · rfl
  rw [hrb] at hc
  simp only [Bool.not_true, Bool.true_and, Bool.false_eq_true, if_false] at hc
  have hsr : EF.switchReservedOk tnf' = true := by
    cases hh : EF.switchReservedOk tnf'
    · rw [hh] at hc; simp [throw, throwThe, MonadExceptOf.throw] at hc
    · rfl
  rw [hsr] at hc
  simp only [Bool.not_true, Bool.true_and, Bool.false_eq_true, if_false] at hc
  have hob : EF.oblRecipesOk tnf' = true := by
    cases hh : EF.oblRecipesOk tnf'
    · rw [hh] at hc; simp [throw, throwThe, MonadExceptOf.throw] at hc
    · rfl
  rw [hob] at hc
  simp only [Bool.not_true, Bool.true_and, Bool.false_eq_true, if_false] at hc
  have hrbd : EF.recipeBodiesOk tnf' = true := by
    cases hh : EF.recipeBodiesOk tnf'
    · rw [hh] at hc; simp [throw, throwThe, MonadExceptOf.throw] at hc
    · rfl
  rw [hrbd] at hc
  simp only [Bool.not_true, Bool.true_and, Bool.false_eq_true, if_false] at hc
  cases hcp : EF.compile sg py tnf' with
  | error e => rw [hcp] at hc; cases hc
  | ok pg =>
  rw [hcp] at hc
  simp only at hc
  have hdp : EF.droppedPlain sg tnf' pg = true := by
    cases hh : EF.droppedPlain sg tnf' pg
    · rw [hh] at hc; simp [throw, throwThe, MonadExceptOf.throw] at hc
    · rfl
  rw [hdp] at hc
  simp only [Bool.not_true, Bool.false_eq_true, if_false, Except.ok.injEq] at hc
  subst hc
  have hc := hcp
  refine ⟨tnf', hv, hc, hdp, hho, hnr, hhn, ?_⟩
  unfold EF.revalidate at hv
  obtain ⟨lm, hlm, hv⟩ := bind_ok' hv
  cases hmr : tnf.mainReplay with
  | none =>
    unfold EF.revalidateClauses at hv
    simp [hmr, throw, throwThe, MonadExceptOf.throw] at hv
  | some val =>
    obtain ⟨⟨b, allowTable, held⟩, m, f, d⟩ := val
    simp only [hmr] at hv
    unfold EF.revalidateClauses at hv
    simp only [hmr] at hv
    split at hv
    · rename_i cs lcs hcs hlcs
      simp only [pure, Except.pure, Except.ok.injEq] at hv
      subst hv
      exact ⟨⟨lm, hlm, rfl⟩, rfl, hmr ▸ rfl, ⟨b, allowTable, held, m, f, d, rfl, by simp [hcs]⟩, hlo, hon, hrb, hsr, hob, hrbd, rfl, rfl, rfl,
        lcs, by simpa [EF.mainHeld, hmr] using hlcs, by simp⟩
    all_goals simp [throw, throwThe, MonadExceptOf.throw] at hv

/-- Each let clause of the checked program is a clause that `rebuildLet` rebuilds. -/
theorem checked_let {sg : Efc.Sig} {checks : List (Enf.LetRecipe × Enf.Deriv)} {lcs : List (List Enf.Clause)}
    {Hd : List Enf.LetD} (h : checks.mapM (fun (r, d) => Enf.rebuildLet sg Hd r d) = some lcs) {cl : Enf.Clause}
    (hcl : cl ∈ lcs.flatten.reverse) :
    ∃ r d cs, (r, d) ∈ checks ∧ Enf.rebuildLet sg Hd r d = some cs ∧ cl ∈ cs := by
  rw [List.mem_reverse, List.mem_flatten] at hcl
  obtain ⟨cs, hcs, hcl⟩ := hcl
  induction checks generalizing lcs with
  | nil => simp at h; subst h; simp at hcs
  | cons x xs ih =>
    obtain ⟨r, d⟩ := x
    simp only [List.mapM_cons] at h
    cases h0 : Enf.rebuildLet sg Hd r d with
    | none => simp [h0] at h
    | some c0 =>
    cases hrest : List.mapM (fun x => Enf.rebuildLet sg Hd x.1 x.2) xs with
    | none => simp [h0, hrest] at h
    | some rest =>
    simp [h0, hrest] at h; subst h
    rcases List.mem_cons.1 hcs with rfl | hcs
    · exact ⟨r, d, _, .head _, h0, hcl⟩
    · obtain ⟨r', d', cs', hm, hr, hc⟩ := ih hrest hcs
      exact ⟨r', d', cs', .tail _ hm, hr, hc⟩

end EnfflashVerified

namespace EnfflashVerified
open Efc

/-- **A `.now` let of the checked program has its switch made from its body** by `typeLet`'s
    steps; if it is caused, suppressed or occurs (`need`), that switch's filter is past-only
    before `makePastOnly`; if it is suppressed or occurs positively (`needMinus`), it is exact. -/
theorem rebuildNow_now {sg : Efc.Sig} {reps : List Enf.NowReplay} {caused suppressed need needMinus needPlus : String → Bool}
    {tl tl' : Enf.TLet} (h : EF.rebuildNow sg reps caused suppressed tl true need needMinus needPlus = .ok tl')
    {pos : Enf.Trigger} (hs : tl'.switchPos = some (.now pos)) :
    tl'.name = tl.name ∧ tl'.args = tl.args ∧
    ((∃ b allowTable held m vars body tr,
      AMap.find reps tl.name = some ((b, allowTable, held), m, vars, body) ∧
      Enf.normalizeTrigger { sg, b, allowTable, held } m vars (Enf.Trigger.make (Enf.stripExists body)) true
        = .possible [tr] ∧
      (caused tl.name = true ∨ suppressed tl.name = true ∨ need tl.name = true → Enf.isPast tr.filter = true) ∧
      ∃ f', Enf.makePastOnly true tr.filter = .ok f' ∧ pos = { tr with filter := f' } ∧
        (suppressed tl.name = true ∨ needMinus tl.name = true → tl.forceFilter = false →
          EF.filterWeaker false pos.filter = true ∧
          (pos.guards.all (·.all EF.exactGuard) = true ∨ tl'.exactClause = true)) ∧
        (suppressed tl.name = true ∨ needMinus tl.name = true → tl.forceFilter = true →
          EF.filterWeaker false (EF.triggerFormula pos) = true) ∧
        (suppressed tl.name = true ∨ needMinus tl.name = true → EF.switchBinds tl.args pos = true) ∧
        (tl'.exactClause = true → suppressed tl.name = true ∧ caused tl.name = false ∧
          tl.forceFilter = false ∧ tl.probeFilter = true ∧ tl.bodyNeg = none ∧ pos.guards.length = 1 ∧
          needPlus tl.name = false) ∧ tl'.future = false) ∨
     (caused tl.name = false ∧ suppressed tl.name = false ∧ need tl.name = false ∧
       tl' = { tl with exactClause := false, future := false }) ∨
     (suppressed tl.name = true ∧ caused tl.name = false ∧ tl'.future = true ∧ tl'.exactClause = false ∧
      ∃ b allowTable held m vars body tr f' fb,
      AMap.find reps tl.name = some ((b, allowTable, held), m, vars, body) ∧
      Enf.normalizeTrigger { sg, b, allowTable, held } m vars (Enf.Trigger.make (Enf.stripExists body)) true
        = .possible [tr] ∧
      Enf.pastUnder false tr.filter = .ok fb ∧ Efc.F.beq f' fb = true ∧ f'.plain = true ∧
      pos = { tr with filter := f' } ∧
      ((tl.switchNeg = none ∧ tl'.switchNeg = none) ∨
       (tl.switchNeg.isSome = true ∧ tl'.switchNeg = some (.now { tr with filter := f' }))))) := by
  unfold EF.rebuildNow at h
  split at h
  · rename_i p0 hsp
    split at h
    · rename_i b allowTable held m vars body hf
      split at h
      · rename_i tr htr
        split at h
        · rename_i hfut
          simp only [Bool.true_and, Bool.and_eq_true, Bool.not_eq_true'] at hfut
          obtain ⟨⟨hsu, hca⟩, -⟩ := hfut
          split at h
          · rename_i hsn
            split at h
            · rename_i f' fb hmp hpu
              split at h
              · rename_i hbp
                simp only [Bool.and_eq_true] at hbp
                simp only [pure, Except.pure, Except.ok.injEq] at h
                subst h
                simp only [Option.some.injEq, Enf.Switch.now.injEq] at hs
                exact ⟨rfl, rfl, .inr (.inr ⟨hsu, hca, rfl, rfl, b, allowTable, held, m, vars, body, tr, f', fb, hf, htr,
                  hpu, hbp.1, hbp.2, hs.symm, .inl ⟨hsn, hsn⟩⟩)⟩
              · simp [throw, throwThe, MonadExceptOf.throw] at h
            · simp [throw, throwThe, MonadExceptOf.throw] at h
          · rename_i sn0 hsn
            split at h
            · rename_i fn fb hmn hpu
              split at h
              · rename_i hbp
                simp only [Bool.and_eq_true] at hbp
                simp only [pure, Except.pure, Except.ok.injEq] at h
                subst h
                simp only [Option.some.injEq, Enf.Switch.now.injEq] at hs
                exact ⟨rfl, rfl, .inr (.inr ⟨hsu, hca, rfl, rfl, b, allowTable, held, m, vars, body, tr, fn, fb, hf, htr,
                  hpu, hbp.1, hbp.2, hs.symm, .inr ⟨by simp [hsn], rfl⟩⟩)⟩
              · simp [throw, throwThe, MonadExceptOf.throw] at h
            · simp [throw, throwThe, MonadExceptOf.throw] at h
        split at h
        · simp [throw, throwThe, MonadExceptOf.throw] at h
        rename_i hc
        obtain ⟨f', hf', h⟩ := bind_ok' h
        simp only at h
        generalize hE : (suppressed tl.name && !tl.forceFilter && tl.probeFilter && !caused tl.name &&
          tl.bodyNeg.isNone && !tr.guards.all (·.all EF.exactGuard) && tr.guards.length == 1) = E at h
        split at h
        · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
        rename_i hx
        split at h
        · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
        rename_i hx'
        split at h
        · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
        rename_i hy
        split at h
        · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
        rename_i hz
        simp only [pure, Except.pure, Except.ok.injEq, bind, Except.bind] at h
        subst h
        simp only [Option.some.injEq, Enf.Switch.now.injEq] at hs
        have hm : suppressed tl.name = true ∨ needMinus tl.name = true →
            (suppressed tl.name || needMinus tl.name) = true := by
          rintro (h0 | h0) <;> simp [h0]
        refine ⟨rfl, rfl, .inl ⟨b, allowTable, held, m, vars, body, tr, hf, htr, ?_, f', hf', hs.symm, ?_, ?_, ?_, ?_, ?_⟩⟩
        · intro hct; revert hc; rcases hct with h0 | h0 | h0 <;> simp [h0]
        · intro hsu hff
          subst hs
          simp only [hm hsu, hff, Bool.not_false, Bool.true_and] at hx
          show _ ∧ (_ ∨ E = true)
          revert hx
          cases EF.filterWeaker false f' <;> cases tr.guards.all (·.all EF.exactGuard) <;> cases E <;> simp
        · intro hsu hff
          subst hs
          simp only [hm hsu, hff, Bool.true_and, Bool.not_eq_true'] at hx'
          simpa using hx'
        · intro hsu
          subst hs
          simp only [hm hsu, Bool.true_and, Bool.not_eq_true'] at hy
          simpa using hy
        · intro hE'
          subst hs
          simp only at hE'
          rw [hE'] at hE
          simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, Option.isNone_iff_eq_none] at hE
          obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, -⟩, h7⟩ := hE
          refine ⟨h1, h4, h2, h3, h5, h7, ?_⟩
          rw [← hE'] at hz; exact (by simpa using hz : E = true ∧ _).2
        · subst hs; rfl
      all_goals simp [throw, throwThe, MonadExceptOf.throw] at h
    · split at h
      · simp [throw, throwThe, MonadExceptOf.throw] at h
      rename_i hc
      simp only [pure, Except.pure, Except.ok.injEq] at h
      subst h
      refine ⟨rfl, rfl, .inr (.inl ⟨?_, ?_, ?_, rfl⟩)⟩ <;> revert hc <;>
        cases caused tl.name <;> cases suppressed tl.name <;> cases need tl.name <;> simp
  · rename_i sw hne hsw
    split at h
    · simp [throw, throwThe, MonadExceptOf.throw] at h
    split at h
    · simp [throw, throwThe, MonadExceptOf.throw] at h
    split at h
    · simp [throw, throwThe, MonadExceptOf.throw] at h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    simp only [hsw, Option.some.injEq] at hs
    exact absurd hs (hne pos)
  · split at h
    · repeat' (split at h <;> try simp only [bind, Except.bind, pure, Except.pure, throw, throwThe,
        MonadExceptOf.throw] at h)
      all_goals first | (cases h; done) | (injection h with h; subst h; simp_all)
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    rename_i hsw _
    simp [hsw] at hs

/-- **A table of the checked program** that is suppressed or occurs positively has an exact add
    trigger that binds its variables (`rebuildNow`), and one with an obligation or that occurs is a
    `once` or `since` table. -/
theorem rebuildNow_table {sg : Efc.Sig} {reps : List Enf.NowReplay} {caused suppressed need needMinus needPlus : String → Bool}
    {tl tl' : Enf.TLet} (h : EF.rebuildNow sg reps caused suppressed tl true need needMinus needPlus = .ok tl')
    {sw : Enf.Switch} (hs : tl'.switchPos = some sw) (hnow : ∀ t, sw ≠ .now t) :
    tl'.name = tl.name ∧ tl'.args = tl.args ∧ tl.switchPos = some sw ∧
      (suppressed tl.name = true ∨ needMinus tl.name = true →
        EF.tableExact sw = true ∧ EF.tableBinds tl.args sw = true) ∧
      (caused tl.name = true ∨ suppressed tl.name = true ∨ (need tl.name = true ∧ EF.switchIsAgg sw = false) →
        EF.oblSwitch sw = true) := by
  unfold EF.rebuildNow at h
  split at h
  · rename_i t0 hsp
    split at h
    · split at h
      · split at h
        · split at h <;> split at h <;> (try split at h) <;>
            first
            | (simp only [pure, Except.pure, Except.ok.injEq] at h
               subst h
               simp only [Option.some.injEq] at hs
               exact absurd hs.symm (hnow _))
            | simp [throw, throwThe, MonadExceptOf.throw] at h
        split at h
        · simp [throw, throwThe, MonadExceptOf.throw] at h
        · obtain ⟨f', -, h⟩ := bind_ok' h
          simp only at h
          split at h
          · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
          split at h
          · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
          split at h
          · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
          split at h
          · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
          simp only [pure, Except.pure, Except.ok.injEq] at h
          subst h
          simp only [Option.some.injEq] at hs
          exact absurd hs.symm (hnow _)
      all_goals simp [throw, throwThe, MonadExceptOf.throw] at h
    · split at h
      · simp [throw, throwThe, MonadExceptOf.throw] at h
      · simp only [pure, Except.pure, Except.ok.injEq] at h
        subst h
        simp only [hsp, Option.some.injEq] at hs
        exact absurd hs.symm (hnow _)
  · rename_i sw' hne hsw
    split at h
    · simp [throw, throwThe, MonadExceptOf.throw] at h
    rename_i ho
    split at h
    · simp [throw, throwThe, MonadExceptOf.throw] at h
    rename_i hx
    split at h
    · simp [throw, throwThe, MonadExceptOf.throw] at h
    rename_i hy
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    simp only [hsw, Option.some.injEq] at hs
    subst hs
    refine ⟨rfl, rfl, hsw, fun hsu => ⟨?_, ?_⟩, fun hc => ?_⟩
    · revert hx; rcases hsu with h0 | h0 <;> simp [h0]
    · revert hy; rcases hsu with h0 | h0 <;> simp [h0]
    · revert ho; rcases hc with h0 | h0 | ⟨h0, h1⟩
      · simp [h0]
      · simp [h0]
      · simp [h0, h1]
  · split at h
    · repeat' (split at h <;> try simp only [bind, Except.bind, pure, Except.pure, throw, throwThe,
        MonadExceptOf.throw] at h)
      all_goals first | (cases h; done) | (injection h with h; subst h; simp_all)
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    rename_i hsw _
    simp [hsw] at hs

end EnfflashVerified

namespace EnfflashVerified
open Efc

/-- A let that reads the future has a `.now` switch (`rebuildNow`'s `future` case). -/
theorem rebuildNow_future {sg : Efc.Sig} {reps : List Enf.NowReplay}
    {caused suppressed need needMinus needPlus : String → Bool}
    {tl tl' : Enf.TLet} (h : EF.rebuildNow sg reps caused suppressed tl true need needMinus needPlus = .ok tl')
    (hf : tl'.future = true) : ∃ pos, tl'.switchPos = some (.now pos) := by
  unfold EF.rebuildNow at h
  split at h
  · split at h
    · split at h
      · split at h
        · split at h <;> split at h <;> (try split at h) <;>
            first
            | (simp only [pure, Except.pure, Except.ok.injEq] at h; subst h; exact ⟨_, rfl⟩)
            | simp [throw, throwThe, MonadExceptOf.throw] at h
        split at h
        · simp [throw, throwThe, MonadExceptOf.throw] at h
        · obtain ⟨f', -, h⟩ := bind_ok' h
          simp only at h
          split at h
          · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
          split at h
          · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
          split at h
          · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
          split at h
          · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
          simp only [pure, Except.pure, Except.ok.injEq] at h
          subst h; simp at hf
      all_goals simp [throw, throwThe, MonadExceptOf.throw] at h
    · split at h
      · simp [throw, throwThe, MonadExceptOf.throw] at h
      simp only [pure, Except.pure, Except.ok.injEq] at h
      subst h; simp at hf
  · split at h
    · simp [throw, throwThe, MonadExceptOf.throw] at h
    split at h
    · simp [throw, throwThe, MonadExceptOf.throw] at h
    split at h
    · simp [throw, throwThe, MonadExceptOf.throw] at h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h; simp at hf
  · split at h
    · repeat' (split at h <;> try simp only [bind, Except.bind, pure, Except.pure, throw, throwThe,
        MonadExceptOf.throw] at h)
      all_goals first | (cases h; done) | (injection h with h; subst h; simp_all)
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h; simp at hf

/-- **A `.now` let's switch** that is caused, suppressed or occurs: the normalization of its
    recorded body, past-only, and `makePastOnly`'s (identity) result. -/
theorem caused_now_switch {sg : Efc.Sig} {reps : List Enf.NowReplay}
    {caused suppressed need needMinus needPlus : String → Bool}
    {tl tl' : Enf.TLet} (h : EF.rebuildNow sg reps caused suppressed tl true need needMinus needPlus = .ok tl')
    {pos : Enf.Trigger} (hs : tl'.switchPos = some (.now pos))
    (hc : caused tl.name = true ∨ suppressed tl.name = true ∨ need tl.name = true) (hfut : tl'.future = false) :
    ∃ b allowTable held m vars body tr f',
      AMap.find reps tl.name = some ((b, allowTable, held), m, vars, body) ∧
      Enf.normalizeTrigger { sg, b, allowTable, held } m vars (Enf.Trigger.make (Enf.stripExists body)) true
        = .possible [tr] ∧
      Past tr.filter = true ∧ Enf.makePastOnly true tr.filter = .ok f' ∧ pos = { tr with filter := f' } := by
  rcases (rebuildNow_now h hs).2.2 with h | ⟨hnc, hns, hnn, -⟩ | ⟨-, -, hf', -⟩
  · obtain ⟨b, a, hd, m, vars, body, tr, hf, hn, hp, f', hmp, hpos, -, -, -⟩ := h
    exact ⟨b, a, hd, m, vars, body, tr, f', hf, hn, hp hc, hmp, hpos⟩
  · rcases hc with hc | hc | hc
    · rw [hc] at hnc; cases hnc
    · rw [hc] at hns; cases hns
    · rw [hc] at hnn; cases hnn
  · rw [hfut] at hf'; cases hf'

end EnfflashVerified
