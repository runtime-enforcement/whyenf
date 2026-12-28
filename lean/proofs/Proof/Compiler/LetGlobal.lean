/-
  **Every let of the user's formula means its body on the run** (`lets_mean`): the per-let
  assembly (`now_let_compiled`, `once_let_compiled`, `since_let_compiled`) instantiated from
  the compiler's exported facts (`compileFront_spec`, `checked_main`) and the run's
  placement facts (`c2_global`).
-/
import Proof.Compiler.LetAssembly
import Proof.Compiler.HeldProv
import Proof.Front.Link
import Proof.Compiler.AggLet
import Proof.Compiler.TopLet
import Proof.Compiler.PrevLet
import Proof.Compiler.BestKept

deriving instance DecidableEq for Draft.Sign

namespace EnfflashVerified
open Efc

variable {V : Type} [Vals V]

/-- `switchReservedOk` on a `prev` table. -/
theorem switchReservedOk_prev {tnf : Enf.TNFormula} (h : EF.switchReservedOk tnf = true) {x : String}
    {tl : Enf.TLet} (hf : AMap.find tnf.letMap x = some tl) :
    ∀ i t, tl.switchPos = some (.prev i t) → EF.trigNamesOk true t = true := by
  have hm := amap_find_mem hf
  unfold EF.switchReservedOk at h
  have := (Bool.and_eq_true_iff.1 (List.all_eq_true.1 h _ hm)).2
  simp only at this
  intro i t ht; rw [ht] at this; simpa using this

/-- `switchReservedOk` on the best-effort trigger of a let without a switch. -/
theorem switchReservedOk_none {tnf : Enf.TNFormula} (h : EF.switchReservedOk tnf = true) {x : String}
    {tl : Enf.TLet} (hf : AMap.find tnf.letMap x = some tl) (hs : tl.switchPos = none) {t : Enf.Trigger}
    (ht : tl.filterTrigger = some t) : EF.trigNamesOk true t = true := by
  have hm := amap_find_mem hf
  unfold EF.switchReservedOk at h
  have := (Bool.and_eq_true_iff.1 (List.all_eq_true.1 h _ hm)).2
  simp only at this
  rw [hs, ht] at this; simpa using this

/-- `rebuildTable` keeps the let's name and parameters. -/
theorem rebuildTable_name {sg : Efc.Sig} {reps : List Enf.NowReplay} {obl : Bool} {tl tl' : Enf.TLet}
    (h : EF.rebuildTable sg reps obl tl = .ok tl') : tl'.name = tl.name ∧ tl'.args = tl.args := by
  cases hs0 : tl.switchPos with
  | none => rw [rebuildTable_other h (by simp [hs0]) (by simp [hs0]) (by simp [hs0])]; exact ⟨rfl, rfl⟩
  | some sw =>
    cases sw with
    | once i0 t0 =>
      rcases rebuildTable_once h hs0 with hx | ⟨-, -, rfl⟩
      · obtain ⟨_, _, _, _, _, _, _, _, _, _, hx⟩ := hx
        rw [hx.2.2.2.2.2]; exact ⟨rfl, rfl⟩
      · exact ⟨rfl, rfl⟩
    | since i0 l0 r0 =>
      rcases rebuildTable_since h hs0 with hx | ⟨-, -, rfl⟩
      · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hx⟩ := hx
        rw [hx.2.2.2.2.2.2.2]; exact ⟨rfl, rfl⟩
      · exact ⟨rfl, rfl⟩
    | prev i0 t0 =>
      rcases rebuildTable_prev h hs0 with hx | ⟨-, -, rfl⟩
      · obtain ⟨_, _, _, _, _, _, _, _, _, _, hx⟩ := hx
        rw [hx.2.2.2.2.2]; exact ⟨rfl, rfl⟩
      · exact ⟨rfl, rfl⟩
    | _ => rw [rebuildTable_other h (by simp [hs0]) (by simp [hs0]) (by simp [hs0])]; exact ⟨rfl, rfl⟩

/-- What `droppedPlain` checks: a filter let of the items is kept. -/
theorem droppedPlain_spec {sg : Efc.Sig} {tnf : Enf.TNFormula} {pg : EF.Program}
    (h : EF.droppedPlain sg tnf pg = true) {items : List EF.Item} {pc : List (List EF.RuleDef)}
    {known : List String} (hst : EF.compileStages sg tnf = .ok (items, pc, known))
    {d : EF.LetDef} (hd : EF.Item.let_ d ∈ items) (hf : d.isFilter = true) :
    d.name ∈ pg.items.map EF.Item.defName := by
  unfold EF.droppedPlain at h
  rw [hst] at h
  have := List.all_eq_true.1 h _ hd
  simp only [hf, Bool.not_true, Bool.false_or, List.contains_iff_mem] at this
  simpa using this

/-- A name that no held let has is neither excused nor marked by the effects. -/
theorem not_excused {tnf : Enf.TNFormula} (hhok : EF.heldNamesOk tnf = true)
    {b : Efc.Span} {at' : Bool} {held : List Enf.LetD} {m : Enf.LetMap} {f : Enf.TF} {d : Enf.Deriv}
    (hmr : tnf.mainReplay = some ((b, at', held), m, f, d)) {x : String} (hx : ∀ ld ∈ held, ld.name ≠ x) :
    (stagesExcuses tnf).contains x = false ∧ (stagesMarked tnf).contains x = false := by
  obtain ⟨-, hspec⟩ := heldNamesOk_spec hhok hmr
  have key : ∀ cl ∈ tnf.clauses, ∀ e ∈ cl.effects, ∀ hh, EF.Effect.held e = some hh → hh.name ≠ x := by
    intro cl hcl e he hh hhe hn
    obtain ⟨⟨ld, hld, hln⟩, -⟩ := hspec cl hcl e he hh hhe
    exact hx ld hld (hln.trans hn)
  constructor
  · apply Bool.eq_false_iff.2; intro hc
    have hm : x ∈ stagesExcuses tnf := by simpa using hc
    unfold stagesExcuses at hm
    simp only [List.mem_flatMap, List.mem_map, List.mem_filterMap] at hm
    obtain ⟨cl, hcl, hh, ⟨e, he, hhe⟩, rfl⟩ := hm
    exact key cl hcl e he hh hhe rfl
  · apply Bool.eq_false_iff.2; intro hc
    have hm : x ∈ stagesMarked tnf := by simpa using hc
    unfold stagesMarked at hm
    simp only [List.mem_flatMap, List.mem_filterMap] at hm
    obtain ⟨cl, hcl, hh, ⟨e, he, hhe⟩, hif⟩ := hm
    split at hif
    · cases hif; exact key cl hcl e he hh hhe rfl
    · cases hif

/-- A let that occurs has a switch after `rebuildNow`. -/
theorem rebuildNow_some {sg : Efc.Sig} {reps : List Enf.NowReplay} {caused suppressed need needMinus needPlus : String → Bool}
    {tl tl' : Enf.TLet} (h : EF.rebuildNow sg reps caused suppressed tl true need needMinus needPlus = .ok tl')
    (hneed : need tl.name = true) (h0 : ¬ tl.switchPos = none) : ∃ sw, tl'.switchPos = some sw := by
  unfold EF.rebuildNow at h
  repeat' (split at h <;> try simp only [bind, Except.bind, pure, Except.pure, throw, throwThe,
    MonadExceptOf.throw] at h)
  all_goals first
    | (cases h; done)
    | (injection h with h; subst h; exact ⟨_, rfl⟩)
    | (injection h with h; subst h; simp_all)
    | (simp_all; done)

/-- A let the loader loads (as a definition or a filter) is numbered. -/
theorem let_numbered {s0 sf : Load.St} {l : Efc.Core.Loaded} {d' : EF.LetDef}
    (h : (∃ cd ∈ l.prog.defs, LoadProof.DefOf s0 sf (.let_ d') cd) ∨ LoadProof.FilterOf s0 sf (.let_ d')) :
    (sf.numbers.find d'.name).isSome := by
  rcases h with ⟨cd, -, hdef⟩ | hfo
  · cases cd <;> simp only [LoadProof.DefOf] at hdef
    rw [hdef.2.1]; rfl
  · obtain ⟨-, p, -, -, hn, -⟩ := hfo
    rw [hn]; rfl

/-- What `oblNamesOk` checks: a let's name is not the name of an obligation of a let. -/
theorem oblNamesOk_apart {tnf : Enf.TNFormula} (h : EF.oblNamesOk tnf = true) {x y : String}
    (hx : x ∈ tnf.letNames) (hy : y ∈ tnf.letNames) :
    EF.san x ≠ EF.san ("Cau_" ++ y) ∧ EF.san x ≠ EF.san ("Sup_" ++ y) := by
  have hnd := of_decide_eq_true h
  rw [List.nodup_flatMap] at hnd
  obtain ⟨h1, h2⟩ := hnd
  by_cases hxy : x = y
  · subst hxy
    have := h1 x hx
    simp only [List.nodup_cons, List.mem_cons, List.mem_singleton, not_or, List.not_mem_nil,
      not_false_eq_true, List.nodup_nil, and_true] at this
    exact ⟨this.1.1, this.1.2⟩
  · haveI : Std.Symm (Function.onFun List.Disjoint fun x : String =>
        [EF.san x, EF.san ("Cau_" ++ x), EF.san ("Sup_" ++ x)]) := ⟨fun a b hab => List.Disjoint.symm hab⟩
    have hd := h2.forall hx hy hxy
    refine ⟨fun e => hd (List.mem_cons_self) (by rw [e]; simp), fun e => hd (List.mem_cons_self) (by rw [e]; simp)⟩

/-- An item of the program that is not an aggregation has no order. -/
theorem order_none_of_item {pg : EF.Program} {sf : Load.St}
    (hord : ∀ n o, sf.orders.find n = some o → ∃ it ∈ pg.items, LoadProof.aggName it = some n)
    (hndp : (pg.items.map EF.Item.defName).Nodup) {it' : EF.Item} (hit : it' ∈ pg.items)
    (hna : LoadProof.aggName it' = none) : sf.orders.find it'.defName = none := by
  cases h : sf.orders.find it'.defName with
  | none => rfl
  | some o =>
    obtain ⟨it, hit2, ha⟩ := hord _ o h
    have hdn : it.defName = it'.defName := by
      cases it <;> simp only [LoadProof.aggName, Option.some.injEq, reduceCtorEq] at ha <;>
        simp [EF.Item.defName, ha]
    have := List.inj_on_of_nodup_map hndp hit2 hit hdn
    subst this; rw [hna] at ha; cases ha

section glue
open Draft (Vocabulary Program Item Clause Interpretation Tables REv Eval Interp rows window Col Sign SecKind DKind Term Atom Filter Val EGuard EGuards GArg Label Formula Str
  WorkingSet evalList? Enforcer DB DBOf InDB shown Event repeatUntilUnchanged)
open EnfflashVerified.EfNew (Trace Seq runA proLoop proRange iter)
open LoadProof Aeneas.Std enfflash_core enfflash_core.eval EnfflashCore Trace Front

variable {R : Type} (S : Sem V) {M : EFNames V} {N : Names String V} {l : Efc.Core.Loaded}
  {prog : engine.Program V} {kinds : List (eval.Relation V R)} {ws : List (U32 × U64 × Option U64)} {tpv : Ext.Place → V}
  {Cau Sup : Set S.voc.ℰ} {ρ : Trace S.voc.toSignature} {hρ : ρ.length = ⊤}
  {hall : ∀ k, ∃ st σ, runA (enforcer (readback S l prog kinds ws tpv) Cau Sup) ρ k = some (some st, σ)}

/-- **A let of the user's formula means its body on the run**, in the direction of each of its
    polarities. -/
theorem let_means (table : ℕ → table.Table V R) (hok : Efc.Check.ok l = true) (hA : AggArity S l)
    (hp : liftProgram l.prog = some prog) (hk : liftRels table l.rels = some kinds)
    (stable : ℕ → Bool) (hflow : Efc.Check.flowOk l stable = true) (hm : Efc.Check.meaningOk l = true)
    (hN : DomOk (liftN N)) (hC : Compat M (liftN N)) (hNev : ∀ x, N.ev x = M.rel (EF.san x))
    {σA σP : Draft.Str S.voc} (hσ : CmpOk M (liftN N) σA)
    -- the compiler
    {sg : Efc.Sig} {lf : LFormula TVar} {tnf tnf' : Enf.TNFormula} {pg : EF.Program}
    (hlk : EF.linkOk lf tnf = true) (hlv : EF.letVarsOk sg lf tnf = true)
    (hrv : EF.revalidate sg tnf true = .ok tnf') (hdpl : EF.droppedPlain sg tnf' pg = true)
    (hhok : EF.heldNamesOk tnf' = true) {lm : Efc.AMap Enf.TLet}
    (hlm : tnf.letMap.mapM (fun (k, tl) => do
        let tl ← EF.rebuildAgg sg tnf.aggReplays (true && (EF.letPols tnf).any (·.1 == tl.name)) tl
        let tl ← EF.rebuildTable sg tnf.tableReplays (EF.letCaused tnf tl.name || true &&
          (EF.letSuppressed tnf tl.name || true && (EF.letPols tnf).any (·.1 == tl.name))) tl
        pure (k, ← EF.rebuildNow sg tnf.nowReplays (EF.letCaused tnf)
        (EF.letSuppressed tnf) tl true (fun x => true && (EF.letPols tnf).any (·.1 == x))
        (fun x => true && (EF.letPols tnf).contains (x, true))
        (fun x => true && (EF.letPols tnf).contains (x, false)))) = .ok lm)
    (hlm' : tnf'.letMap = (match tnf.mainReplay with
          | some ((_, _, held), _) => lm.map fun (k, tl) => (k, EF.heldFix held k tl)
          | none => lm))
    (hmr' : tnf'.mainReplay = tnf.mainReplay) (hln : tnf'.letNames = tnf.letNames)
    (hrbo : EF.replayBodiesOk tnf' = true) (hsr : EF.switchReservedOk tnf' = true)
    (hnr : tnf'.nowReplays = tnf.nowReplays) (htr : tnf'.tableReplays = tnf.tableReplays)
    {items : List EF.Item} {pc : List (List EF.RuleDef)} {known : List String}
    (hst : EF.compileStages sg tnf' = .ok (items, pc, known)) (hnd : (items.map EF.Item.defName).Nodup)
    (hkeep : ∀ it ∈ items, (∀ d, it ≠ .let_ d) → it.defName ∈ pg.items.map EF.Item.defName)
    (hndp : (pg.items.map EF.Item.defName).Nodup)
    -- the run
    (hF : FreshOk M (stagesMax sg tnf')) {s0 sf : Load.St} (hok0 : LoadProof.Ok s0) (hoksf : LoadProof.Ok sf)
    (hAg : Agree M sf) (hR : Reord M s0.orders σP (OS (readback S l prog kinds ws tpv) Cau Sup hρ hall))
    (hrels : l.rels = sf.rels.toList)
    (hitems : ∀ it ∈ pg.items, (∃ d ∈ l.prog.defs, DefOf s0 sf it d) ∨ FilterOf s0 sf it)
    (hwl : l.windows = pg.items.flatMap (winEntries sf)) (hw : l.windows.mapM liftWindow = some ws)
    (hiref : ∀ it' ∈ pg.items, ∃ it ∈ items, ItemRef M σA it it')
    (hSame : ∀ it' ∈ pg.items, ∀ c ∈ it'.clauses, ∀ i, SameAt M σA σP i (EF.clauseNames c))
    (hrows : ∀ a0, EF.Item.let_ a0 ∈ items → a0.name ∉ pg.items.map EF.Item.defName →
        ∀ i, RowsOut M σA i a0 ∧ RowsIn M σA i a0)
    (hnum : ∀ n, (sf.numbers.find n).isSome → sf.orders.find n = none →
        ∀ i (ev : Draft.REv S.voc), ev.1 = M.rel n →
          (ev ∈ (OS (readback S l prog kinds ws tpv) Cau Sup hρ hall).D i ↔ ev ∈ σA.D i))
    (hτ : (OS (readback S l prog kinds ws tpv) Cau Sup hρ hall).τ = σP.τ) (hτA : σA.τ = σP.τ)
    (hord : ∀ n o, sf.orders.find n = some o → ∃ it ∈ pg.items, LoadProof.aggName it = some n)
    {Γ : Set (Logic.Obl S.voc)}
    {Xs : Set String} (hΓ : ∀ o ∈ Γ, ∃ x ∈ Xs, o.2.1 = N.ev ("Cau_" ++ x) ∨ o.2.1 = N.ev ("Sup_" ++ x))
    (hinj : ∀ a, ∀ x ∈ Xs, a ≠ EF.san ("Cau_" ++ x) → M.rel a ≠ M.rel (EF.san ("Cau_" ++ x)))
    (hinj' : ∀ a, ∀ x ∈ Xs, a ≠ EF.san ("Sup_" ++ x) → M.rel a ≠ M.rel (EF.san ("Sup_" ++ x)))
    -- the aggregations
    (hNagg : ∀ op, N.agg op = toU32 (l.operators.idxOf (.builtin (EF.aggOpOf op))))
    (hNtop : ∀ fn, N.op fn = toU32 (l.operators.idxOf (.python fn)))
    (hops : ∀ k k' : U32, l.operators[k.val]? = l.operators[k'.val]? → (l.operators[k.val]?).isSome →
      S.ι' k = S.ι' k' ∧ HEq (S.ωhat k) (S.ωhat k'))
    (hagl : ∀ d ∈ lf.lets, ∀ tl, AMap.find tnf'.letMap d.name = some tl → EF.aggLetOk d tl = true)
    (haggl : ∀ d, EF.Item.agg d ∈ pg.items → ∃ df ∈ l.prog.defs, AggOf s0 sf l.operators d df)
    (htopl : ∀ d, EF.Item.top d ∈ pg.items → ∃ df ∈ l.prog.defs, TopOf s0 sf l.operators d df)
    (hnumO : ∀ n o, (sf.numbers.find n).isSome → sf.orders.find n = some o → ∀ i (ds : List V),
      (M.rel n, ds) ∈ σA.D i ↔
        (M.rel n, ordFn (some o) ds) ∈ (OS (readback S l prog kinds ws tpv) Cau Sup hρ hall).D i)
    -- the let
    {d : Efc.LetDef TVar} (hd : d ∈ lf.lets) {B : UFormula S.voc} (hBd : formula (liftN N) d.body = some B)
    (hvj : ∀ x ∈ F.allVars d.body, ∀ z ∈ F.allVars d.body, N.var x.1 = N.var z.1 → x.1 = z.1)
    (hun : ∀ a ∈ d.args, ∀ y : String, EF.san y ≠ EF.san a.1.1 → N.var y ≠ N.var a.1.1)
    (hxo : ∀ o ∈ Γ, N.ev d.name ≠ o.2.1)
    (sgn : Sign) (hpol : (d.name, sgn == .minus) ∈ EF.letPols tnf)
    (hnf : ∀ tl, AMap.find tnf'.letMap d.name = some tl → tl.future = false) :
    Logic.LetMeansFor (Logic.withObl σA Γ) sgn (N.ev d.name) (d.args.map fun a => (liftN N).var a.1) B := by
  obtain ⟨⟨b, at', held⟩, m, f, dv, hmr, -, -, -, -, hlets⟩ := linkOk_spec hlk
  obtain ⟨ld, hld, hbeq, hdp, -, hmemN, hnh, tlA, htlA, htlAn, htlAa⟩ := hlets d hd
  have hmem' : d.name ∈ tnf'.letNames := hln ▸ hmemN
  obtain ⟨tl, htl⟩ := stages_find hst hmem'
  have hmr2 : tnf'.mainReplay = some ((b, at', held), m, f, dv) := hmr'.trans hmr
  have hlm2 : tnf'.letMap = lm.map fun (k, tl) => (k, EF.heldFix held k tl) := by rw [hlm', hmr]
  obtain ⟨tlo, tl0, tl1, htlo, hra, hrt, hrb⟩ := rebuilt_let hlm hlm2 (fun ld hl => hnh ld hl) htl
  rw [htlA] at htlo; cases htlo
  have htl0n : tl0.name = d.name := (rebuildAgg_name hra).1.trans htlAn
  have htl0a : tl0.args = d.args := (rebuildAgg_name hra).2.trans htlAa
  have hany : (EF.letPols tnf).any (·.1 == d.name) = true :=
    List.any_eq_true.2 ⟨_, hpol, by simp⟩
  have hobl : (EF.letCaused tnf tl0.name || true && (EF.letSuppressed tnf tl0.name ||
      true && (EF.letPols tnf).any (·.1 == tl0.name))) = true := by simp [htl0n, hany]
  rw [hobl] at hrt
  obtain ⟨hn1, ha1⟩ := rebuildTable_name hrt
  have hneed : (true && (EF.letPols tnf).any (·.1 == tl1.name)) = true := by simp [hn1, htl0n, hany]
  have hsm : sgn = .minus → (true && (EF.letPols tnf).contains (tl1.name, true)) = true := by
    intro hs; subst hs; simp only [hn1, htl0n, Bool.true_and]; exact List.contains_iff_mem.2 hpol
  have hsp : sgn = .plus → (true && (EF.letPols tnf).contains (tl1.name, false)) = true := by
    intro hs; subst hs; simp only [hn1, htl0n, Bool.true_and]; exact List.contains_iff_mem.2 hpol
  obtain ⟨hnx, hmx⟩ := not_excused hhok hmr2 (fun ld hl => hnh ld hl)
  -- the replayed bodies
  have hrep : ∀ (reps : List Enf.NowReplay), (reps = tnf.nowReplays ∨ reps = tnf.tableReplays) →
      ∀ r, AMap.find reps tl0.name = some r → ∃ g : Enf.TF, F.beq d.body g = true ∧ g.plain = true ∧
        F.beq g r.2.2.2 = true ∧ (Enf.stripExists r.2.2.2).plain = true ∧
        EF.letVarsOne d.args r.2.2.2 tl = true := by
    intro reps hreps r hr
    rw [htl0n] at hr
    obtain ⟨ld', hld', hb', hp', -, hsp'⟩ := replayBodiesOk_spec hrbo hmr2
      (by rw [hnr, htr]; exact hreps) hr
    rw [hld] at hld'; cases hld'
    have hmemr : (d.name, r) ∈ tnf.nowReplays ++ tnf.tableReplays := by
      rcases hreps with rfl | rfl
      · exact List.mem_append_left _ (amap_find_mem hr)
      · exact List.mem_append_right _ (amap_find_mem hr)
    exact ⟨ld.body, hbeq, hp', hb', hsp', letVarsOk_spec hlv hrv hd htl hmemr rfl⟩
  -- the switch
  have hrep' : ∀ (reps : List Enf.NowReplay), (reps = tnf.nowReplays ∨ reps = tnf.tableReplays) →
      ∀ r, AMap.find reps tl1.name = some r → ∃ g : Enf.TF, F.beq d.body g = true ∧ g.plain = true ∧
        F.beq g r.2.2.2 = true ∧ (Enf.stripExists r.2.2.2).plain = true ∧
        EF.letVarsOne d.args r.2.2.2 tl = true := fun reps h r hr => hrep reps h r (by rw [← hn1]; exact hr)
  have hev : ∀ it' ∈ pg.items, LoadProof.aggName it' = none → it'.defName = EF.san d.name →
      (sf.numbers.find it'.defName).isSome →
      ∀ i (ev : Draft.REv S.voc), ev.1 = N.ev d.name →
        (ev ∈ (OS (readback S l prog kinds ws tpv) Cau Sup hρ hall).D i ↔ ev ∈ σA.D i) := by
    intro it' hit' hna hn hs i ev he
    rw [hn] at hs
    have ho := order_none_of_item hord hndp hit' hna
    rw [hn] at ho
    exact hnum _ hs ho i ev (by rw [he, hNev])
  obtain ⟨hres1, hres2, hres3⟩ := switchReservedOk_spec hsr htl
  by_cases hs0 : tl1.switchPos = none
  · -- a let with only a best-effort trigger
    obtain ⟨htn1, hta1, hsn, -, -, b, a, hd0, mm, vars, fb, ft, hf, hn, hft, hmin⟩ :=
      rebuildNow_none hrb hneed hs0
    have htn : tl.name = d.name := by rw [htn1, hn1, htl0n]
    obtain ⟨label, ft', c, hft', hta, hit⟩ := stages_let_none hst hmem' htl htn hsn
    rw [hft] at hft'; cases hft'
    obtain ⟨g, hg1, hgp, hg2, hsp0, hlv⟩ := hrep' _ (.inl rfl) _ hf
    simp only at hg2 hsp0 hlv
    have hfb : formula (S := S) (liftN N) fb = some B := by
      rw [← formula_beq hN g fb hg2 hgp, ← formula_beq_body hN hg1 hdp, hBd]
    obtain ⟨φ0, hφ0, -⟩ := strip_sat (S := S) (N := liftN N) fb hfb
    have hokf : Ok (S := S) (liftN N) (Enf.stripExists fb) := ⟨hsp0, φ0, hφ0⟩
    obtain ⟨hv1, hv2, -, -⟩ := letVarsOne_spec hlv
    have hz := letVarsOne_none hlv hsn hft
    have htargs : tl.args = d.args := hta1.trans (ha1.trans htl0a)
    rw [htargs] at hit
    have hkd : EF.san d.name ∈ pg.items.map EF.Item.defName :=
      droppedPlain_spec hdpl hst hit rfl
    obtain ⟨d', hd', hir⟩ := kept_let_ref hnd hiref hit hkd
    have hname' : d'.name = EF.san d.name := by
      have := congrArg EF.LetDef.name (hir.1 c); simpa using this
    have hfil : d'.isFilter = true := by
      have := congrArg EF.LetDef.isFilter (hir.1 c); simpa using this
    have hload := hitems _ hd'
    have hfo : FilterOf s0 sf (.let_ d') := by
      rcases hload with ⟨cd, -, hcd⟩ | hfo
      · cases cd <;> simp only [DefOf] at hcd
        rw [hfil] at hcd; exact absurd hcd.1 (by simp)
      · exact hfo
    refine best_let_body_means S table hok hA hp hk stable hflow hm hN (fun x y e => by
        show N.var x.1 = N.var y.1; rw [e]) hC hσ (x := d.name)
      (fun n hn => trigNamesOk_spec (switchReservedOk_none hsr htl hsn hft) n hn) (closed_disj hun hz)
      hfb hokf hn (fv_args hfb hv1) (args_disj hun hv2) (Classical.arbitrary _) (d0 := EF.LetDef.mk label
        true (EF.san d.name) (d.args.map fun (v, t) => (EF.san v.1, t.getD v.2)) c) hta rfl rfl sgn ?_ hir
      hok0 hoksf hAg hR hrels hfo (fun i => hSame _ hd' _ (by simp [EF.Item.clauses]) i) hΓ hinj hinj'
      (hev _ hd' rfl (by simp [EF.Item.defName, hname'])
        (by simpa [EF.Item.defName] using let_numbered hload)) hxo
    intro hs
    obtain ⟨h1, h2, h3⟩ := hmin (by rw [hn1, htl0n] at hsm ⊢; exact hsm hs)
    rw [ha1, htl0a] at h3
    exact ⟨h3, h1, h2⟩
  obtain ⟨sw, hsw⟩ := rebuildNow_some hrb hneed hs0
  cases sw with
  | now pos =>
    have htn : tl.name = d.name := by rw [(rebuildNow_now hrb hsw).1, hn1, htl0n]
    obtain ⟨label, n, n', it0, hrun, hn', hit⟩ := stages_let_run hst hmem' htl htn hsw
    obtain ⟨d0, rfl, hd0n⟩ := compileLet_now_name hrun
    simp only at hit
    refine now_let_compiled S table hok hA hp hk stable hflow hm hN hC hσ hF hBd hdp hun hrb hneed hsw
      (hnf tl htl)
      (hrep' _ (.inl rfl)) (ha1.trans htl0a) (hres1 _ hsw) hrun hn' sgn hsm hsp hok0 hoksf hAg hR hrels ?_
      hΓ hinj hinj' hxo
    intro d1 hd1
    cases hd1
    by_cases hkd : d0.name ∈ pg.items.map EF.Item.defName
    · obtain ⟨d', hd', hir⟩ := kept_let_ref hnd hiref hit hkd
      have hname' : d'.name = d0.name := by
        have := congrArg EF.LetDef.name (hir.1 d0.clause); simpa using this
      have hload := hitems _ hd'
      refine .inl ⟨d', hir, hload, fun i => hSame _ hd' _ (by simp [EF.Item.clauses]) i,
        hev _ hd' rfl (by simp [EF.Item.defName, hname', hd0n])
          (by simpa [EF.Item.defName] using let_numbered hload)⟩
    · refine .inr ⟨?_, hrows d0 hit hkd⟩
      cases hf : d0.isFilter
      · rfl
      · exact absurd (droppedPlain_spec hdpl hst hit hf) hkd
  | once iv t =>
    have htn : tl.name = d.name := by rw [(rebuildNow_table hrb hsw (fun _ h => by cases h)).1, hn1, htl0n]
    obtain ⟨label, n, n', it0, hrun, hn', hit⟩ := stages_let_run hst hmem' htl htn hsw
    rw [hnx] at hrun
    have hkind := compileLet_kind hrun
    cases it0 with
    | table d0 =>
      rw [hmx] at hit
      simp only [Bool.false_eq_true, if_false] at hit
      have hd0n : d0.name = EF.san d.name := by simpa [EF.Item.defName] using compileLet_name hrun
      obtain ⟨-, hlag0, -⟩ := hkind
      obtain ⟨d', hd', hir⟩ := kept_table_ref hnd hiref hkeep hit
      have hsame := hir.1 d0.add d0.remove
      have hname' : d'.name = d0.name := by have := congrArg EF.TableDef.name hsame; simpa using this
      have hlag' : d'.lagged = false := by
        have := congrArg EF.TableDef.lagged hsame; simp only at this; rw [this, hlag0]
      obtain ⟨p, cols, add, rm, hdl, hdef⟩ := table_loaded hitems hd' hlag'
      have hnump : sf.numbers.find d'.name = some p := hdef.2.1
      exact once_let_compiled S table hok hA hp hk stable hflow hm hN hC hσ hBd hdp hun hrt hrb
        (hrep _ (.inr rfl)) htl0a hsw (hres2 _ _ hsw) hrun sgn hsm hok0 hoksf hAg hR hir hdl hdef
        (fun i => hSame _ hd' _ (by simp [EF.Item.clauses]) i) hτ hτA
        (fun p' hp' => winOf_table hoksf hndp hwl hw hd' hlag' hnump hp') hΓ hinj hinj'
        (hev _ hd' rfl (by simp [EF.Item.defName, hname', hd0n])
          (by simp [EF.Item.defName, hnump])) hxo
    | _ => simp [KindOf] at hkind
  | since iv lt rt =>
    have htn : tl.name = d.name := by rw [(rebuildNow_table hrb hsw (fun _ h => by cases h)).1, hn1, htl0n]
    obtain ⟨label, n, n', it0, hrun, hn', hit⟩ := stages_let_run hst hmem' htl htn hsw
    have hkind := compileLet_kind hrun
    cases it0 with
    | table d0 =>
      rw [hmx] at hit
      simp only [Bool.false_eq_true, if_false] at hit
      have hd0n : d0.name = EF.san d.name := by simpa [EF.Item.defName] using compileLet_name hrun
      obtain ⟨hlag0, -⟩ := hkind
      obtain ⟨d', hd', hir⟩ := kept_table_ref hnd hiref hkeep hit
      have hsame := hir.1 d0.add d0.remove
      have hname' : d'.name = d0.name := by have := congrArg EF.TableDef.name hsame; simpa using this
      have hlag' : d'.lagged = false := by
        have := congrArg EF.TableDef.lagged hsame; simp only at this; rw [this, hlag0]
      obtain ⟨p, cols, add, rm, hdl, hdef⟩ := table_loaded hitems hd' hlag'
      have hnump : sf.numbers.find d'.name = some p := hdef.2.1
      exact since_let_compiled S table hok hA hp hk stable hflow hm hN hC hσ hBd hdp hun hrt hrb
        (hrep _ (.inr rfl)) htl0a hsw (hres3 _ _ _ hsw) hrun sgn hsm hok0 hoksf hAg hR hir hdl hdef
        (fun i => hSame _ hd' _ (by simp [EF.Item.clauses]) i)
        (fun rm' hrm i => hSame _ hd' rm' (by simp [EF.Item.clauses, hrm]) i) hτ hτA
        (fun p' hp' => winOf_table hoksf hndp hwl hw hd' hlag' hnump hp') hΓ hinj hinj'
        (hev _ hd' rfl (by simp [EF.Item.defName, hname', hd0n])
          (by simp [EF.Item.defName, hnump])) hxo
    | _ => simp [KindOf] at hkind
  | agg ai tr =>
    obtain ⟨htn1, hta1, hs1, -, -⟩ := rebuildNow_table hrb hsw (fun _ h => by cases h)
    have htl10 := rebuildTable_agg hrt hs1
    subst htl10
    have hneedA : (true && (EF.letPols tnf).any (·.1 == tlA.name)) = true := by simp [htlAn, hany]
    rw [hneedA] at hra
    obtain ⟨-, -, ai0, p0, b', at'', held', m', vs', body', rv, op', term', groups', f', -, hrep0, hsx, hnt, -⟩ :=
      rebuildAgg_agg hra hs1
    rw [htlAn, ← revalidate_aggReplays hrv] at hrep0
    obtain ⟨ld', hld', hbeq', hldp, hbp⟩ := replayBodiesOk_agg hrbo hmr2 hrep0
    rw [hld] at hld'; cases hld'
    have hrB : formula (liftN N) body' = some B := by
      rw [← formula_beq_agg hN _ _ hbeq' hldp, ← formula_beq_body hN hbeq hdp, hBd]
    have htn : tl.name = d.name := by rw [htn1, htl0n]
    obtain ⟨label, n, n', it0, hrun, hn', hit⟩ := stages_let_run hst hmem' htl htn hsw
    obtain ⟨a, rfl, han, hacols, haop, haterm, hagr, hares, hwf, hex, htc, hbv0⟩ := compileLet_agg hrun
    simp only at hit
    obtain ⟨d', hd', hir⟩ := kept_agg_ref hnd hiref hkeep hit
    obtain ⟨df, hdf, hAO⟩ := haggl d' hd'
    have hnumd : (sf.numbers.find d'.name).isSome := by
      cases df with
      | agg p _ _ _ _ _ => rw [hAO.1]; rfl
      | _ => exact hAO.elim
    refine agg_let_compiled S table hok hA hp hk stable hflow hm hN hC hσ hNagg hops hBd hdp hvj
      hrB hbp hsx hnt hsw (hagl d hd tl htl) han ?_ haop haterm hagr hares hwf hex htc hbv0
      hok0 hoksf hAg hR hrels hir hdf hAO (fun i => hSame _ hd' _ (by simp [EF.Item.clauses]) i)
      (fun o ho => hnumO _ o hnumd ho) hΓ hinj hinj' hxo sgn
    rw [hacols, hta1, htl0a]
  | top ti tr =>
    obtain ⟨htn1, hta1, hs1, -, -⟩ := rebuildNow_table hrb hsw (fun _ h => by cases h)
    have htl10 := rebuildTable_top hrt hs1
    subst htl10
    have hneedA : (true && (EF.letPols tnf).any (·.1 == tlA.name)) = true := by simp [htlAn, hany]
    rw [hneedA] at hra
    obtain ⟨-, -, ti0, p0, b', at'', held', m', vs', body', ys', fn', ts', groups', f', -, hrep0, hsx, hnt, -, -⟩ :=
      rebuildAgg_top hra hs1
    rw [htlAn, ← revalidate_aggReplays hrv] at hrep0
    obtain ⟨ld', hld', hbeq', hldp, hbp⟩ := replayBodiesOk_agg hrbo hmr2 hrep0
    rw [hld] at hld'; cases hld'
    have hrB : formula (liftN N) body' = some B := by
      rw [← formula_beq_agg hN _ _ hbeq' hldp, ← formula_beq_body hN hbeq hdp, hBd]
    have htn : tl.name = d.name := by rw [htn1, htl0n]
    obtain ⟨label, n, n', it0, hrun, hn', hit⟩ := stages_let_run hst hmem' htl htn hsw
    obtain ⟨a, rfl, han, hacols, hafn, haargs, hagr, hares, hwf, hex, htc, hbv0⟩ := compileLet_top hrun
    simp only at hit
    obtain ⟨d', hd', hir⟩ := kept_top_ref hnd hiref hkeep hit
    obtain ⟨df, hdf, hAO⟩ := htopl d' hd'
    have hnumd : (sf.numbers.find d'.name).isSome := by
      cases df with
      | agg p _ _ _ _ _ => rw [hAO.1]; rfl
      | _ => exact hAO.elim
    refine top_let_compiled S table hok hA hp hk stable hflow hm hN hC hσ hNtop hops hBd hdp hvj
      hrB hbp hsx hnt hsw (hagl d hd tl htl) han ?_ hafn haargs hagr hares hwf hex htc hbv0
      hok0 hoksf hAg hR hrels hir hdf hAO (fun i => hSame _ hd' _ (by simp [EF.Item.clauses]) i)
      (fun o ho => hnumO _ o hnumd ho) hΓ hinj hinj' hxo sgn
    rw [hacols, hta1, htl0a]
  | prev iv t =>
    have htn : tl.name = d.name := by rw [(rebuildNow_table hrb hsw (fun _ h => by cases h)).1, hn1, htl0n]
    obtain ⟨label, n, n', it0, hrun, hn', hit⟩ := stages_let_run hst hmem' htl htn hsw
    rw [hnx] at hrun
    have hkind := compileLet_kind hrun
    cases it0 with
    | table d0 =>
      rw [hmx] at hit
      simp only [Bool.false_eq_true, if_false] at hit
      have hd0n : d0.name = EF.san d.name := by simpa [EF.Item.defName] using compileLet_name hrun
      obtain ⟨-, hlag0, -⟩ := hkind
      obtain ⟨d', hd', hir⟩ := kept_table_ref hnd hiref hkeep hit
      have hsame := hir.1 d0.add d0.remove
      have hname' : d'.name = d0.name := by have := congrArg EF.TableDef.name hsame; simpa using this
      have hlag' : d'.lagged = true := by
        have := congrArg EF.TableDef.lagged hsame; simp only at this; rw [this, hlag0]
      obtain ⟨p, cols, a, b, add, hdl, hdef⟩ := lagged_loaded hitems hd' hlag'
      have hnump : sf.numbers.find d'.name = some p := hdef.2.1
      exact prev_let_compiled S table hok hA hp hk stable hflow hm hN hC hσ hBd hdp hun hrt hrb
        (hrep _ (.inr rfl)) htl0a hsw (switchReservedOk_prev hsr htl _ _ hsw) hrun sgn hsm hok0 hoksf hAg hR
        hir hdl hdef (fun i => hSame _ hd' _ (by simp [EF.Item.clauses]) i) hτ hτA hΓ hinj hinj'
        (hev _ hd' rfl (by simp [EF.Item.defName, hname', hd0n])
          (by simp [EF.Item.defName, hnump])) hxo
    | _ => simp [KindOf] at hkind

end glue

end EnfflashVerified
