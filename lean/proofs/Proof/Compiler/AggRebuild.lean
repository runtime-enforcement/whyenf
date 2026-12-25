/-
  **The switch of an aggregation let after `revalidate`** (`rebuildAgg`, then `rebuildTable` and
  `rebuildNow`, which leave it as it is): the normalized trigger of the aggregation of its
  replayed body, which reads only the past (`rebuildAgg_agg`).
-/
import Proof.Compiler.Rebuilt
import Proof.Compiler.PastOnly
import Proof.Compiler.LetAssembly

namespace EnfflashVerified
open Efc

theorem rebuildAgg_name {sg : Efc.Sig} {reps : List Enf.NowReplay} {need : Bool} {tl tl' : Enf.TLet}
    (h : EF.rebuildAgg sg reps need tl = .ok tl') : tl'.name = tl.name ∧ tl'.args = tl.args := by
  unfold EF.rebuildAgg at h
  repeat' (split at h <;> try simp only [bind, Except.bind, pure, Except.pure, throw, throwThe,
    MonadExceptOf.throw] at h)
  all_goals first
    | (cases h; done)
    | (injection h with h; subst h; exact ⟨rfl, rfl⟩)
    | (split at h <;> first | (cases h; done) | (injection h with h; subst h; exact ⟨rfl, rfl⟩))

/-- A switch that is not an aggregation's is left as it is. -/
theorem rebuildAgg_other {sg : Efc.Sig} {reps : List Enf.NowReplay} {need : Bool} {tl tl' : Enf.TLet}
    (h : EF.rebuildAgg sg reps need tl = .ok tl') (h1 : ∀ ai t, tl.switchPos ≠ some (.agg ai t))
    (h2 : ∀ ti t, tl.switchPos ≠ some (.top ti t)) : tl' = tl := by
  unfold EF.rebuildAgg at h
  cases hs0 : tl.switchPos with
  | none => rw [hs0] at h; simp only [pure, Except.pure, Except.ok.injEq] at h; exact h.symm
  | some sw =>
    cases sw with
    | agg ai t => exact absurd hs0 (h1 ai t)
    | top ti t => exact absurd hs0 (h2 ti t)
    | _ => rw [hs0] at h; simp only [pure, Except.pure, Except.ok.injEq] at h; exact h.symm

/-- **An aggregation's switch, when it occurs**: the normalized trigger of the aggregation of its
    replayed body, which reads only the past. -/
theorem rebuildAgg_agg {sg : Efc.Sig} {reps : List Enf.NowReplay} {tl tl' : Enf.TLet}
    (h : EF.rebuildAgg sg reps true tl = .ok tl') {ai : Enf.AggInfo} {t : Enf.Trigger}
    (hs : tl'.switchPos = some (.agg ai t)) :
    tl'.name = tl.name ∧ tl'.args = tl.args ∧
    ∃ ai0 p0 b at' held m vs body rv op term groups f,
      tl.switchPos = some (.agg ai0 p0) ∧ AMap.find reps tl.name = some ((b, at', held), m, vs, body) ∧
      (Enf.stripExists body).form = .agg rv op term groups f ∧
      Enf.normalizeTrigger { sg, b, allowTable := at', held } m none (Enf.Trigger.make f) true = .possible [t] ∧
      Enf.isPast t.filter = true := by
  have hna := rebuildAgg_name h
  refine ⟨hna.1, hna.2, ?_⟩
  unfold EF.rebuildAgg at h
  cases hsp : tl.switchPos with
  | none => rw [hsp] at h; simp only [pure, Except.pure, Except.ok.injEq] at h; subst h; rw [hsp] at hs; cases hs
  | some sw =>
    rw [hsp] at h
    cases sw with
    | agg ai0 p0 =>
      simp only at h
      cases hf : AMap.find reps tl.name with
      | none => rw [hf] at h; simp [throw, throwThe, MonadExceptOf.throw] at h
      | some r =>
        obtain ⟨⟨b, at', held⟩, m, vs, body⟩ := r
        rw [hf] at h; simp only at h
        cases hform : (Enf.stripExists body).form with
        | agg rv op term groups f =>
          rw [hform] at h; simp only at h
          cases hn : Enf.normalizeTrigger { sg, b, allowTable := at', held } m none (Enf.Trigger.make f) true with
          | impossible e => rw [hn] at h; simp [throw, throwThe, MonadExceptOf.throw] at h
          | possible trs =>
            rw [hn] at h
            match trs, h, hn with
            | [tr], h, hn =>
              simp only at h
              split at h
              · simp [throw, throwThe, MonadExceptOf.throw] at h
              rename_i hpast
              replace hpast : Enf.isPast tr.filter = true := by simpa using hpast
              rw [makePastOnly_past _ hpast] at h
              simp only [bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h
              subst h
              simp only [Option.some.injEq, Enf.Switch.agg.injEq] at hs
              obtain ⟨-, rfl⟩ := hs
              have htr : ({ tr with filter := tr.filter } : Enf.Trigger) = tr := rfl
              rw [htr] at hn ⊢
              exact ⟨ai0, p0, b, at', held, m, vs, body, rv, op, term, groups, f, rfl, rfl, hform, hn, hpast⟩
            | [], h, _ => simp [throw, throwThe, MonadExceptOf.throw] at h
            | _ :: _ :: _, h, _ => simp [throw, throwThe, MonadExceptOf.throw] at h
        | _ => rw [hform] at h; simp [throw, throwThe, MonadExceptOf.throw] at h
    | top ti t0 =>
      simp only at h
      repeat' (split at h <;> try simp only [bind, Except.bind, pure, Except.pure, throw, throwThe,
        MonadExceptOf.throw] at h)
      all_goals first
        | (cases h; done)
        | (injection h with h; subst h; rw [hsp] at hs; cases hs)
        | (injection h with h; subst h; simp at hs)
        | (split at h <;> first | (cases h; done) | (injection h with h; subst h; simp at hs))
    | _ => simp only [pure, Except.pure, Except.ok.injEq] at h; subst h; rw [hsp] at hs; cases hs

/-- `rebuildTable` leaves an aggregation's switch as it is. -/
theorem rebuildTable_agg {sg : Efc.Sig} {reps : List Enf.NowReplay} {obl : Bool} {tl tl' : Enf.TLet}
    (h : EF.rebuildTable sg reps obl tl = .ok tl') {ai : Enf.AggInfo} {t : Enf.Trigger}
    (hs : tl'.switchPos = some (.agg ai t)) : tl' = tl := by
  cases hs0 : tl.switchPos with
  | none => exact rebuildTable_other h (by simp [hs0]) (by simp [hs0]) (by simp [hs0])
  | some sw =>
    cases sw with
    | once i0 t0 =>
      rcases rebuildTable_once h hs0 with hx | ⟨-, -, rfl⟩
      · obtain ⟨_, _, _, _, _, _, _, _, _, _, -, -, -, -, -, hx⟩ := hx
        rw [hx] at hs; simp at hs
      · rfl
    | since i0 l0 r0 =>
      rcases rebuildTable_since h hs0 with hx | ⟨-, -, rfl⟩
      · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, -, -, -, -, -, -, -, hx⟩ := hx
        rw [hx] at hs; simp at hs
      · rfl
    | prev i0 t0 =>
      rcases rebuildTable_prev h hs0 with hx | ⟨-, -, rfl⟩
      · obtain ⟨_, _, _, _, _, _, _, _, _, _, -, -, -, -, -, hx⟩ := hx
        rw [hx] at hs; simp at hs
      · rfl
    | _ => exact rebuildTable_other h (by simp [hs0]) (by simp [hs0]) (by simp [hs0])

end EnfflashVerified
