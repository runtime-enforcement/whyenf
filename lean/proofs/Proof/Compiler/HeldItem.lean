/-
  **The table of a held let** (`stages_held_item`): for an effect excused by a held let of the
  replay, `compileLets` gives a table from the held let's switch, with its name, columns and
  exact clause (marked where the effect is).
-/
import Proof.Compiler.Kinds

namespace EnfflashVerified
open Draft (Vocabulary Program Item Clause Interpretation Tables REv Eval Interp rows window Col Sign SecKind DKind Term Atom Filter Val EGuard EGuards GArg Label Formula Str
  WorkingSet evalList? Enforcer DB DBOf InDB shown Event repeatUntilUnchanged)
open EnfflashVerified.EfNew (Trace Seq runA proLoop proRange iter)
open Efc LoadProof

/-- The item of a `.once` let is a table with its (sanitized) name. -/
theorem compileLet_once_name {sg : Efc.Sig} {letMap : Efc.AMap Efc.Enf.TLet} {nm : String}
    {label : Option String} {args : List (Efc.TVar × Option Efc.Ty)} {ff pf held ex : Bool}
    {iv : Efc.Interval} {t : Efc.Enf.Trigger} {it : EF.Item} {n n' : ℕ}
    (h : (EF.compileLet sg letMap nm label args ff pf (.once iv t) held ex).run n = .ok (it, n')) :
    ∃ d, it = .table d ∧ d.name = EF.san nm := by
  simp only [EF.compileLet] at h
  split at h
  · exact (cm_throw_bind h).elim
  obtain ⟨_, n0, -, h⟩ := cm_bind h
  split at h <;>
  · obtain ⟨_, n1, -, h⟩ := cm_bind h
    obtain ⟨rfl, -⟩ := cm_pure h
    exact ⟨_, rfl, rfl⟩

theorem mapM_except_mem {α β : Type} {f : α → Except String β} :
    ∀ {xs : List α} {ys : List β}, xs.mapM f = .ok ys → ∀ x ∈ xs, ∀ y, f x = .ok y → y ∈ ys
  | [], ys, h, x, hx, _, _ => by cases hx
  | x0 :: xs, ys, h, x, hx, y, hy => by
    simp only [List.mapM_cons] at h
    obtain ⟨y0, h0, h⟩ := bind_ok' h
    obtain ⟨rest, h1, h⟩ := bind_ok' h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    rcases List.mem_cons.1 hx with rfl | hx
    · rw [hy] at h0; cases h0; exact .head _
    · exact .tail _ (mapM_except_mem h1 x hx y hy)

/-- The `compileLet` run of a variant with a switch. -/
theorem compileVariant_run {sg : Efc.Sig} {letMap : Efc.AMap Efc.Enf.TLet} {mh en : List String}
    {cl : Efc.Enf.TLet} {label : Option String} {vname : String} {sw : Efc.Enf.Switch}
    {n n' : ℕ} {it : EF.Item}
    (h : EF.compileVariant sg letMap mh en cl label vname (some sw) n = .ok (it, n')) :
    ∃ it0 n1, (EF.compileLet sg letMap vname label cl.args cl.forceFilter cl.probeFilter sw
        (en.contains vname) cl.exactClause).run n = .ok (it0, n1) ∧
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
      ∃ it0 n1, (EF.compileLet sg letMap vname label cl.args cl.forceFilter cl.probeFilter sw
          (en.contains vname) cl.exactClause).run n = .ok (it0, n1) ∧
        it = (match it0 with
          | .table td => if mh.contains vname then .table (EF.markHeld td) else .table td
          | it0 => it0) := by
    intro x hx h
    subst hx
    obtain ⟨_, -, h⟩ := bind_ok' h
    obtain ⟨⟨a, b⟩, hr, h⟩ := bind_ok' h
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    exact ⟨a, b, hr, rfl⟩
  split at h
  · split at h
    · exact tail rfl h
    · obtain ⟨_, he, -⟩ := bind_ok' h
      simp [throw, throwThe, MonadExceptOf.throw] at he
  · exact tail rfl h

/-- **The table of a held let**: the let `tl` of the held table of an effect, with a `.once`
    switch, gives a table of `compileLets` with its name, columns and exact clause, marked if
    the effect is. -/
theorem stages_held_item {sg : Efc.Sig} {tnf : Efc.Enf.TNFormula} {items : List EF.Item}
    {pc : List (List EF.RuleDef)} {known : List String}
    (hst : EF.compileStages sg tnf = .ok (items, pc, known))
    {cl : Enf.Clause} (hcl : cl ∈ tnf.clauses) {e : Enf.Effect} (he : e ∈ cl.effects) {hh : Enf.Held}
    (hhe : EF.Effect.held e = some hh) (hmem : hh.name ∈ tnf.letNames)
    (hmark : ∀ cl' ∈ tnf.clauses, ∀ e' ∈ cl'.effects, ∀ hh', EF.Effect.held e' = some hh' →
      hh'.name = hh.name → hh'.marker = hh.marker)
    {tl : Enf.TLet} (htl : AMap.find tnf.letMap hh.name = some tl) (hname : tl.name = hh.name)
    {iv : Efc.Interval} {tr : Enf.Trigger} (hsw : tl.switchPos = some (.once iv tr)) :
    ∃ d0, EF.Item.table (if hh.marker then EF.markHeld d0 else d0) ∈ items ∧ d0.name = EF.san hh.name ∧
      d0.remove = none ∧ d0.lagged = false ∧ d0.window = EF.intervalToWindow iv ∧
      d0.columns = tl.args.map (fun a => (EF.san a.1.1, a.2.getD a.1.2)) ∧
      EF.filterWeaker false tr.filter = true ∧ ∃ n n', (EF.exactTriggerToClause tr).run n = .ok (d0.add, n') := by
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
  have hen : (tnf.clauses.flatMap fun c => (c.effects.filterMap EF.Effect.held).map (·.name)).contains hh.name
      = true := by
    rw [List.contains_iff_mem]
    exact List.mem_flatMap.2 ⟨cl, hcl, List.mem_map.2 ⟨hh, List.mem_filterMap.2 ⟨e, he, hhe⟩, rfl⟩⟩
  have hk := compileLet_kind hrun
  obtain ⟨d, rfl, hdn⟩ := compileLet_once_name hrun
  rw [hen] at hk
  simp only [KindOf, if_true] at hk
  obtain ⟨hrm, hlag, hwin, hcols, hfw, hex⟩ := hk
  have hmh : (tnf.clauses.flatMap fun c => (c.effects.filterMap EF.Effect.held).filterMap
      fun h => if h.marker then some h.name else none).contains hh.name = hh.marker := by
    cases hmk : hh.marker
    · rw [Bool.eq_false_iff]
      intro hc
      rw [List.contains_iff_mem] at hc
      obtain ⟨cl', hcl', hc⟩ := List.mem_flatMap.1 hc
      obtain ⟨hh', hh'm, hc⟩ := List.mem_filterMap.1 hc
      obtain ⟨e', he', he'h⟩ := List.mem_filterMap.1 hh'm
      split at hc
      · rename_i hm'
        simp only [Option.some.injEq] at hc
        have := hmark cl' hcl' e' he' hh' he'h hc
        rw [hm', hmk] at this; cases this
      · cases hc
    · rw [List.contains_iff_mem]
      exact List.mem_flatMap.2 ⟨cl, hcl, List.mem_filterMap.2 ⟨hh, List.mem_filterMap.2 ⟨e, he, hhe⟩,
        by simp [hmk]⟩⟩
  refine ⟨d, ?_, hdn, hrm, hlag, hwin, hcols, hfw, hex⟩
  simp only [hmh] at hit
  cases hmk : hh.marker <;> simp only [hmk, if_true, if_false, Bool.false_eq_true] at hit ⊢ <;> exact hit

/-- **The let of a held table is the replay's held let** (`heldFix`). -/
theorem held_tlet {held : List Enf.LetD} {lm m' : Efc.AMap Enf.TLet}
    (hlm : m' = lm.map fun (k, tl) => (k, EF.heldFix held k tl)) (hnd : (held.map (·.name)).Nodup)
    {ld : Enf.LetD} (hld : ld ∈ held) {tl : Enf.TLet} (hf : AMap.find m' ld.name = some tl) :
    tl.name = ld.name ∧ tl.switchPos = ld.switchPos ∧ tl.args = ld.args := by
  subst hlm
  unfold AMap.find at hf
  rw [List.find?_map] at hf
  simp only [Option.map_map, Option.map_eq_some_iff] at hf
  obtain ⟨⟨k, tl0⟩, hfd, rfl⟩ := hf
  have hk : k = ld.name := by
    have := List.find?_some hfd
    simpa [Function.comp_def] using this
  subst hk
  simp only [Function.comp_apply, EF.heldFix]
  cases hfl : held.find? (·.name == ld.name) with
  | none =>
    have := List.find?_eq_none.1 hfl ld hld
    simp at this
  | some ld' =>
    have hm' := List.mem_of_find?_eq_some hfl
    have hn' : ld'.name = ld.name := by simpa using List.find?_some hfl
    have : ld' = ld := List.inj_on_of_nodup_map hnd hm' hld hn'
    subst this
    exact ⟨rfl, rfl, rfl⟩

/-- What `heldNamesOk` checks. -/
theorem heldNamesOk_spec {tnf : Enf.TNFormula} (h : EF.heldNamesOk tnf = true)
    {b : Efc.Span} {at' : Bool} {held : List Enf.LetD} {m : Enf.LetMap} {f : Enf.TF} {d : Enf.Deriv}
    (hmr : tnf.mainReplay = some ((b, at', held), m, f, d)) :
    (held.map (·.name)).Nodup ∧ ∀ cl ∈ tnf.clauses, ∀ e ∈ cl.effects, ∀ hh, EF.Effect.held e = some hh →
      (∃ ld ∈ held, ld.name = hh.name) ∧ hh.name ∈ tnf.letNames ∧
      ∀ cl' ∈ tnf.clauses, ∀ e' ∈ cl'.effects, ∀ hh', EF.Effect.held e' = some hh' →
        hh'.name = hh.name → hh'.marker = hh.marker := by
  unfold EF.heldNamesOk at h
  rw [hmr] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.any_eq_true, beq_iff_eq,
    List.contains_iff_mem, Bool.or_eq_true, bne_iff_ne, ne_eq] at h
  obtain ⟨hnd, hall⟩ := h
  refine ⟨hnd, fun cl hcl e he hh hhe => ?_⟩
  have hm : hh ∈ tnf.clauses.flatMap fun c => c.effects.filterMap EF.Effect.held :=
    List.mem_flatMap.2 ⟨cl, hcl, List.mem_filterMap.2 ⟨e, he, hhe⟩⟩
  obtain ⟨⟨hex, hln⟩, hcons⟩ := hall hh hm
  refine ⟨hex, hln, fun cl' hcl' e' he' hh' hhe' hn => ?_⟩
  have hm' : hh' ∈ tnf.clauses.flatMap fun c => c.effects.filterMap EF.Effect.held :=
    List.mem_flatMap.2 ⟨cl', hcl', List.mem_filterMap.2 ⟨e', he', hhe'⟩⟩
  rcases hcons hh' hm' with h1 | h1
  · exact absurd hn h1
  · exact h1

end EnfflashVerified
