/-
  **A table operator let means its body** (`top_let_compiled`), as an aggregation let does
  (`Proof.Compiler.AggLet`): its switch is the table operator of the normalized trigger of its
  replayed body (`rebuildAgg_top`), with the body's function, terms, groups and results, whose
  guards bind the free variables of the body's formula (`aggLetOk`); the engine aggregates its
  clause over the Python operator of the function (`topNum`, `VocOk.ops`), in the order of its
  columns (`agg_cols`).
-/
import Proof.Compiler.AggLet

namespace EnfflashVerified
open Efc

variable {V : Type} [Vals V]

/-! ### The switch and the item -/

/-- **A table operator's switch, when it occurs**: the normalized trigger of the table operator of
    its replayed body, which reads only the past. -/
theorem rebuildAgg_top {sg : Efc.Sig} {reps : List Enf.NowReplay} {tl tl' : Enf.TLet}
    (h : EF.rebuildAgg sg reps true tl = .ok tl') {ti : Enf.TopInfo} {t : Enf.Trigger}
    (hs : tl'.switchPos = some (.top ti t)) :
    tl'.name = tl.name ∧ tl'.args = tl.args ∧
    ∃ ti0 p0 b at' held m vs body ys fn ts groups f,
      tl.switchPos = some (.top ti0 p0) ∧ AMap.find reps tl.name = some ((b, at', held), m, vs, body) ∧
      (Enf.stripExists body).form = .top ys fn ts groups f ∧
      Enf.normalizeTrigger { sg, b, allowTable := at', held } m none (Enf.Trigger.make f) true = .possible [t] ∧
      Enf.isPast t.filter = true ∧
      ti = { fn, args := ts, groups, results := ys.map fun v => (v, v.2) } := by
  have hna := rebuildAgg_name h
  refine ⟨hna.1, hna.2, ?_⟩
  unfold EF.rebuildAgg at h
  cases hsp : tl.switchPos with
  | none => rw [hsp] at h; simp only [pure, Except.pure, Except.ok.injEq] at h; subst h; rw [hsp] at hs; cases hs
  | some sw =>
    rw [hsp] at h
    cases sw with
    | top ti0 p0 =>
      simp only at h
      cases hf : AMap.find reps tl.name with
      | none => rw [hf] at h; simp [throw, throwThe, MonadExceptOf.throw] at h
      | some r =>
        obtain ⟨⟨b, at', held⟩, m, vs, body⟩ := r
        rw [hf] at h; simp only at h
        cases hform : (Enf.stripExists body).form with
        | top ys fn ts groups f =>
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
              simp only [Option.some.injEq, Enf.Switch.top.injEq] at hs
              obtain ⟨rfl, rfl⟩ := hs
              have htr : ({ tr with filter := tr.filter } : Enf.Trigger) = tr := rfl
              rw [htr] at hn ⊢
              exact ⟨ti0, p0, b, at', held, m, vs, body, ys, fn, ts, groups, f, rfl, rfl, hform, hn, hpast, rfl⟩
            | [], h, _ => simp [throw, throwThe, MonadExceptOf.throw] at h
            | _ :: _ :: _, h, _ => simp [throw, throwThe, MonadExceptOf.throw] at h
        | _ => rw [hform] at h; simp [throw, throwThe, MonadExceptOf.throw] at h
    | agg ai t0 =>
      simp only at h
      repeat' (split at h <;> try simp only [bind, Except.bind, pure, Except.pure, throw, throwThe,
        MonadExceptOf.throw] at h)
      all_goals first
        | (cases h; done)
        | (injection h with h; subst h; rw [hsp] at hs; cases hs)
        | (injection h with h; subst h; simp at hs)
        | (split at h <;> first | (cases h; done) | (injection h with h; subst h; simp at hs))
    | _ => simp only [pure, Except.pure, Except.ok.injEq] at h; subst h; rw [hsp] at hs; cases hs

/-- `rebuildTable` leaves a table operator's switch as it is. -/
theorem rebuildTable_top {sg : Efc.Sig} {reps : List Enf.NowReplay} {obl : Bool} {tl tl' : Enf.TLet}
    (h : EF.rebuildTable sg reps obl tl = .ok tl') {ti : Enf.TopInfo} {t : Enf.Trigger}
    (hs : tl'.switchPos = some (.top ti t)) : tl' = tl := by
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

/-- The item of a table operator let: its name, columns, function, terms, groups and results. -/
theorem compileLet_top {sg : Efc.Sig} {letMap : Efc.AMap Efc.Enf.TLet} {nm : String} {label : Option String}
    {args : List (Efc.TVar × Option Efc.Ty)} {ff pf held ex : Bool} {ti : Efc.Enf.TopInfo} {t : Efc.Enf.Trigger}
    {it : EF.Item} {n n' : ℕ}
    (h : (EF.compileLet sg letMap nm label args ff pf (.top ti t) held ex).run n = .ok (it, n')) :
    ∃ a : EF.TopLet, it = .top a ∧ a.name = EF.san nm ∧
      a.columns = args.map (fun (v, t) => (EF.san v.1, t.getD v.2)) ∧ a.fn = ti.fn ∧
      a.args = ti.args.map EF.termToEf ∧ a.groups = ti.groups.map (EF.san ·.1) ∧
      a.results = ti.results.map (fun (v, tt) => (EF.san v.1, tt)) ∧
      EF.filterWeaker false t.filter = true ∧ t.guards.all (·.all EF.exactGuard) = true ∧
      EF.triggerToClause t = .ok a.clause ∧ EF.aggBodyVars t = some a.bodyVars := by
  simp only [EF.compileLet] at h
  split at h
  · exact (cm_throw_bind h).elim
  rename_i hchk
  simp only [Bool.not_eq_true, Bool.not_eq_false', Bool.and_eq_true] at hchk
  obtain ⟨_, n1, -, h⟩ := cm_bind h
  obtain ⟨y, n2, hy, h⟩ := cm_bind h
  have hy' := (cm_liftM hy).1
  split at h
  · rename_i vs hvs
    obtain ⟨bv, n3, hbv, h⟩ := cm_bind h
    obtain ⟨rfl, -⟩ := cm_pure hbv
    obtain ⟨rfl, -⟩ := cm_pure h
    exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hchk.1, hchk.2, hy', hvs⟩
  · exact (cm_throw_bind h).elim

/-- A table operator of the compiled items is one of the program. -/
theorem kept_top_ref {S : EnfflashCore.Sem V} {M : EFNames V} {σ : Draft.Str S.voc} {items : List EF.Item}
    {prog : EF.Program} (hnd : (items.map EF.Item.defName).Nodup)
    (href : ∀ it' ∈ prog.items, ∃ it ∈ items, ItemRef (S := S) M σ it it')
    (hkeep : ∀ it ∈ items, (∀ d, it ≠ .let_ d) → it.defName ∈ prog.items.map EF.Item.defName)
    {a : EF.TopLet} (ha : EF.Item.top a ∈ items) :
    ∃ d', EF.Item.top d' ∈ prog.items ∧ ItemRef (S := S) M σ (.top a) (.top d') := by
  obtain ⟨it', hit', hn'⟩ := List.mem_map.1 (hkeep _ ha (fun d h => by cases h))
  obtain ⟨it, hit, hr⟩ := href it' hit'
  have hn : it.defName = a.name := by rw [← itemRef_name hr, hn']; rfl
  have heq : it = .top a := List.inj_on_of_nodup_map hnd hit ha (by simpa [EF.Item.defName] using hn)
  subst heq
  cases it' with
  | top d' => exact ⟨d', hit', hr⟩
  | _ => exact hr.elim

/-! ### The theorem -/

section
open Draft (Vocabulary Program Item Clause Interpretation Tables REv Eval Interp rows window Col Sign SecKind DKind Term Atom Filter Val EGuard EGuards GArg Label Formula Str
  WorkingSet evalList? Enforcer DB DBOf InDB shown Event repeatUntilUnchanged)
open EnfflashVerified.EfNew (Trace Seq runA proLoop proRange iter)
open Aeneas.Std LoadProof enfflash_core enfflash_core.eval EnfflashCore Trace Front
variable {R : Type} (S : Sem V) {M : EFNames V} {N : Names String V} {l : Efc.Core.Loaded}
  {prog : engine.Program V} {kinds : List (eval.Relation V R)} {ws : List (U32 × U64 × Option U64)} {tpv : Ext.Place → V}
  {Cau Sup : Set S.voc.ℰ} {ρ : Trace S.voc.toSignature} {hρ : ρ.length = ⊤}
  {hall : ∀ k, ∃ st σ, runA (enforcer (readback S l prog kinds ws tpv) Cau Sup) ρ k = some (some st, σ)}

/-- **A table operator let of the formula means its body**, from the compiler's facts about it. -/
theorem top_let_compiled (table : ℕ → table.Table V R) (hok : Efc.Check.ok l = true) (hA : AggArity S l)
    (hp : liftProgram l.prog = some prog) (hk : liftRels table l.rels = some kinds)
    (stable : ℕ → Bool) (hflow : Efc.Check.flowOk l stable = true) (hm : Efc.Check.meaningOk l = true)
    (hN : DomOk (liftN N)) (hC : Compat M (liftN N)) {σA σP : Draft.Str S.voc} (hσ : CmpOk M (liftN N) σA)
    (hNtop : ∀ fn, N.op fn = toU32 (l.operators.idxOf (.python fn)))
    (hops : ∀ k k' : U32, l.operators[k.val]? = l.operators[k'.val]? → (l.operators[k.val]?).isSome →
      S.ι' k = S.ι' k' ∧ HEq (S.ωhat k) (S.ωhat k'))
    -- the let
    {d : Efc.LetDef TVar} {B : UFormula S.voc} (hBd : formula (liftN N) d.body = some B)
    (hdp : d.body.plain = true ∨ d.body.aggPlain = true)
    (hvj : ∀ x ∈ F.allVars d.body, ∀ z ∈ F.allVars d.body, N.var x.1 = N.var z.1 → x.1 = z.1)
    -- its replayed body and switch
    {rb : Enf.TF} (hrB : formula (liftN N) rb = some B) (hrp : rb.aggPlain = true)
    {ti : Enf.TopInfo} {tr : Enf.Trigger} {ctx : Enf.Ctx} {mm : Enf.LetMap}
    {ys' : List TVar} {fn' : String} {ts' : List (Efc.Term TVar)} {groups' : List TVar} {f' : Enf.TF}
    (hsx : (Enf.stripExists rb).form = .top ys' fn' ts' groups' f')
    (hnt : Enf.normalizeTrigger ctx mm none (Enf.Trigger.make f') true = .possible [tr])
    {tl : Enf.TLet} (hsw : tl.switchPos = some (.top ti tr)) (hlo : EF.aggLetOk d tl = true)
    -- its item
    {a : EF.TopLet} (han : a.name = EF.san d.name)
    (hacols : a.columns = d.args.map (fun (v, t) => (EF.san v.1, t.getD v.2))) (hafn : a.fn = ti.fn)
    (haargs : a.args = ti.args.map EF.termToEf) (hagr : a.groups = ti.groups.map (EF.san ·.1))
    (hares : a.results = ti.results.map (fun (v, tt) => (EF.san v.1, tt)))
    (hwf : EF.filterWeaker false tr.filter = true) (hex : tr.guards.all (·.all EF.exactGuard) = true)
    (htc : EF.triggerToClause tr = .ok a.clause) (hbv0 : EF.aggBodyVars tr = some a.bodyVars)
    -- the run
    {s0 sf : Load.St} (hok0 : LoadProof.Ok s0) (hoksf : LoadProof.Ok sf) (hAg : Agree M sf)
    (hR : Reord M s0.orders σP (OS (readback S l prog kinds ws tpv) Cau Sup hρ hall))
    (hrels : l.rels = sf.rels.toList)
    {d' : EF.TopLet} (href : ItemRef M σA (.top a) (.top d')) {df : Efc.Core.Def} (hdf : df ∈ l.prog.defs)
    (hAO : TopOf s0 sf l.operators d' df)
    (hS : ∀ i, SameAt M σA σP i (EF.clauseNames d'.clause))
    (hagE : ∀ o, sf.orders.find d'.name = some o → ∀ i (ds : List V),
      (M.rel d'.name, ds) ∈ σA.D i ↔
        (M.rel d'.name, ordFn (some o) ds) ∈ (OS (readback S l prog kinds ws tpv) Cau Sup hρ hall).D i)
    {Γ : Set (Logic.Obl S.voc)}
    {Xs : Set String} (hΓ : ∀ o ∈ Γ, ∃ x ∈ Xs, o.2.1 = N.ev ("Cau_" ++ x) ∨ o.2.1 = N.ev ("Sup_" ++ x))
    (hinj : ∀ a, ∀ x ∈ Xs, a ≠ EF.san ("Cau_" ++ x) → M.rel a ≠ M.rel (EF.san ("Cau_" ++ x)))
    (hinj' : ∀ a, ∀ x ∈ Xs, a ≠ EF.san ("Sup_" ++ x) → M.rel a ≠ M.rel (EF.san ("Sup_" ++ x)))
    (hxo : ∀ o ∈ Γ, N.ev d.name ≠ o.2.1) (sgn : Sign) :
    Logic.LetMeansFor (Logic.withObl σA Γ) sgn (N.ev d.name) (d.args.map fun a => (liftN N).var a.1) B := by
  -- the shapes of the body and of its replay
  rcases hdb : d.body with ⟨fm, u⟩
  rw [hdb] at hBd hvj
  unfold EF.aggLetOk at hlo
  rw [hdb, hsw] at hlo
  simp only [F.form] at hlo
  cases fm with
  | top ys fn ts gs f => ?_
  | _ => simp at hlo
  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, decide_eq_true_eq] at hlo
  rw [hdb] at hdp
  replace hdp : f.plain = true := by
    rcases hdp with h | h
    · simp [F.plain, Form.plain] at h
    · simpa [F.aggPlain] using h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hnp, hres⟩, hone⟩, hfn⟩, htb⟩, hgr⟩, hry⟩, hgy⟩, hnd⟩, hlen⟩, hbvs⟩ := hlo
  rw [hbv0] at hbvs
  simp only [Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem,
    List.mem_map] at hbvs
  simp only [formula, form, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hBd
  obtain ⟨φ, hφ, rfl⟩ := hBd
  -- the replayed body
  rcases rb with ⟨fm', u'⟩
  cases fm' with
  | top ys0 fn0 ts0 gs0 f0 => ?_
  | agg => rw [stripExists_agg] at hsx; simp [F.form] at hsx
  | _ => simp [F.aggPlain] at hrp
  simp only [stripExists_top, F.form, Form.top.injEq] at hsx
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hsx
  simp only [F.aggPlain] at hrp
  simp only [formula, form, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hrB
  obtain ⟨φ0, hφ0, hB0⟩ := hrB
  have hφeq : φ0 = φ := by simp only [Draft.Formula.agg.injEq] at hB0; exact hB0.2.2.2.2
  have hφ' : formula (liftN N) f0 = some φ := hφeq ▸ hφ0
  -- the trigger
  have hmk : TOk (S := S) (liftN N) (Enf.Trigger.make f0) := ⟨by simp [Enf.Trigger.make, GOk], hrp, φ, hφ'⟩
  obtain ⟨htok, htiff⟩ := normalize_iff hN hmk hnt
  obtain ⟨φt, hφt⟩ := trig_formula_some htok
  have hsem : ∀ σ w i, φt.sat σ w i ↔ φ.sat σ w i := fun σ w i =>
    (ts_trig_iff hφt σ w i).symm.trans ((htiff σ w i).trans (ts_make_iff hφ' σ w i))
  -- its variables
  have hmemf : ∀ x ∈ F.allVars f, x ∈ F.allVars (F.mk (Form.top ys fn ts gs f) u) := fun x hx => by
    simp [F.allVars, Form.allVars, hx]
  have hmemy : ∀ x ∈ ys, x ∈ F.allVars (F.mk (Form.top ys fn ts gs f) u) := fun x hx => by
    simp [F.allVars, Form.allVars, hx]
  have hmemg : ∀ x ∈ gs, x ∈ F.allVars (F.mk (Form.top ys fn ts gs f) u) := fun x hx => by
    simp [F.allVars, Form.allVars, hx]
  have hcorr := fv_corr (S := S) (N := liftN N) (fun x z e => congrArg N.var e)
    {x | x ∈ F.allVars f} (fun x hx z hz e => oneType hone (hmemf x hx) (hmemf z hz)
      (hvj x (hmemf x hx) z (hmemf z hz) e)) hnp (fun x hx => hx) hφ
  have hFv := aggVars_fv hC hbv0 hφt
  have hfveq : φt.fv = φ.fv := by
    ext z
    rw [hFv z, hcorr]
    simp only [Set.mem_setOf_eq]
    constructor
    · rintro ⟨s', hs, rfl⟩
      obtain ⟨x, hx, rfl⟩ := hbvs.1 s' hs
      exact ⟨x, hx, (hC.var x).symm⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨_, hbvs.2 _ ⟨x, hx, rfl⟩, (hC.var x).symm⟩
  -- the item of the program
  have hfd := href.1 a.clause
  have hd'n : d'.name = a.name := by have := congrArg EF.TopLet.name hfd; simpa using this
  have hd'c : d'.columns = a.columns := by have := congrArg EF.TopLet.columns hfd; simpa using this
  have hd'f : d'.fn = a.fn := by have := congrArg EF.TopLet.fn hfd; simpa using this
  have hd'a : d'.args = a.args := by have := congrArg EF.TopLet.args hfd; simpa using this
  have hd'g : d'.groups = a.groups := by have := congrArg EF.TopLet.groups hfd; simpa using this
  have hd'r : d'.results = a.results := by have := congrArg EF.TopLet.results hfd; simpa using this
  have hd'b : d'.bodyVars = a.bodyVars := by have := congrArg EF.TopLet.bodyVars hfd; simpa using this
  cases df with
  | agg p fo ast gsn vsn body => ?_
  | _ => exact hAO.elim
  obtain ⟨hnum, hopf, hin, ⟨bv, hset, hcolsb⟩, hterms, hcolsg, ⟨o, hord, hof⟩, hrelp⟩ := hAO
  obtain ⟨p', fe, args', groups'', vars', ec, hp', hfe, hargs', hgroups', -, hec, hAB, hrows⟩ :=
    engine_agg_rows S table hok hA hp hk stable hflow hm hρ hall hdf
  obtain rfl : p' = M.rel d'.name := Option.some.inj (hp'.symm.trans (hAg.rel d'.name p hnum))
  have hgv : groups''.val = d'.groups.map M.var := cols_vals hAg hcolsg (liftList_some hgroups')
  have hgv' : groups''.val = gs.map (liftN N).var := by
    rw [hgv, hd'g, hagr, hgr, List.map_map]
    exact List.map_congr_left fun g _ => hC.var g
  have hlenc : d'.columns.length = d.args.length := by rw [hd'c, hacols, List.length_map]
  have hleng : d'.groups.length = gs.length := by rw [hd'g, hagr, hgr, List.length_map]
  have hresv : d'.results.map (·.1) = ys.map (EF.san ·.1) := by
    rw [hd'r, hares, ← hry, List.map_map, List.map_map]; rfl
  have hlenr : d'.results.length = ys.length := by
    have := congrArg List.length hresv; simpa using this
  -- the result columns
  set yv : List U32 := ys.map (liftN N).var with hyv
  have hys1 : yv.Nodup :=
    (List.Nodup.of_map _ hnd).map_on fun x hx z hz e =>
      oneType hone (hmemy x hx) (hmemy z hz) (hvj x (hmemy x hx) z (hmemy z hz) e)
  have hys2 : ∀ z ∈ yv, z ∉ groups''.val := by
    intro z hz hzg
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hz
    rw [hgv'] at hzg
    obtain ⟨g, hg, he⟩ := List.mem_map.1 hzg
    have h1 := hvj g (hmemg g hg) y (hmemy y hy) he
    have : (gs.any fun g => ys.any fun y => EF.san g.1 == EF.san y.1) = true :=
      List.any_eq_true.2 ⟨g, hg, List.any_eq_true.2 ⟨y, hy, by rw [h1]; exact beq_self_eq_true _⟩⟩
    rw [hgy] at this; cases this
  have hys3 : yv.length = (S.voc.ι' fe).2 := by
    have h := hA.1 p fo ast gsn vsn body hdf fe hfe
    have hw : Efc.Check.width l.rels p = some d'.columns.length := by
      simp only [Efc.Check.width, hrels, Array.getElem?_toList, hrelp]
    show yv.length = (S.ι' fe).2
    rw [h, hw]
    simp only [Option.getD_some]
    rw [← hcolsg.length_eq, hleng, hlenc, hlen, hyv, List.length_map]
    omega
  -- the terms
  have hss : Terms.abs S args' = terms (liftN N) ts := by
    rw [lift_terms hAg hterms hargs', hd'a, haargs, teTs_map hC, terms_beq hN ti.args ts htb]
  -- the operator
  obtain ⟨hω1, hω2⟩ := agg_omega hops hfe hopf
  have hωN : (liftN N).op fn = toU32 (l.operators.idxOf (.python d'.fn)) := by
    show N.op fn = _
    rw [hNtop, hd'f, hafn, hfn]
  -- the clause aggregated is the trigger's formula
  obtain ⟨φf, hφf⟩ := htok.2.2
  have hset' : (bv.all a.bodyVars.contains && a.bodyVars.all bv.contains) = true := by rw [← hd'b]; exact hset
  obtain ⟨hfvc, hlt⟩ := agg_fv_eq hC hoksf hAg hbv0 hφt hset' hcolsb (Mean.fv_clauseF _ _ hAB)
  have hagg : ∀ v i, (Draft.Formula.agg yv fe (Terms.abs S args') groups''.val
      (Mean.clauseF (clauseBack S ec))).sat (OS (readback S l prog kinds ws tpv) Cau Sup hρ hall) v i ↔
      (Draft.Formula.agg (ys.map (liftN N).var) ((liftN N).op fn) (terms (liftN N) ts)
        (gs.map (liftN N).var) φ).sat σA v i := by
    intro v i
    rw [top_def_means hC hσ htc hwf hex hφf hφt href hok0 hoksf hAg hR hin hec hS hfvc hlt yv fe _ _ v i,
      agg_congr hfveq (fun w => hsem σA w i) yv fe _ _ v, hss, hgv', hωN]
    exact agg_sat_omega hω2.symm _ _ _ _ _ v i
  -- the obligations do not change the let or its body
  have hNe : N.ev d.name = M.rel d'.name := by rw [hd'n, han]; exact (hC.rel d.name).symm
  have hresf : ∀ n ∈ fNames f, !(EF.isPrefix (EF.san n) "Cau_" || EF.isPrefix (EF.san n) "Sup_") = true :=
    fun n hn => by simpa using List.all_eq_true.1 hres n (by simpa [fNames, formNames] using hn)
  have hbody : ∀ v i, (Draft.Formula.agg (ys.map (liftN N).var) ((liftN N).op fn) (terms (liftN N) ts)
      (gs.map (liftN N).var) φ).sat (Logic.withObl σA Γ) v i ↔
      (Draft.Formula.agg (ys.map (liftN N).var) ((liftN N).op fn) (terms (liftN N) ts)
        (gs.map (liftN N).var) φ).sat σA v i := fun v i =>
    agg_congr rfl (fun w => main_trigger_withObl hC hφ hresf hΓ hinj hinj' w i) _ _ _ _ v
  -- the columns
  have hcolv : ∀ (v : (S.voc.𝕍 → S.voc.𝔻)) (ds : List V), ds.length = d.args.length →
      ((groups''.val ++ yv).map v = ordFn (some o) ds ↔
        (d.args.map fun a => (liftN N).var a.1).map v = ds) := by
    intro v ds hds
    have hc := agg_cols hord (by rw [hlenc, hleng, hlenr, hlen]) (fun c => some (v (M.var c))) ds (by rw [hds, hlenc])
    have e1 : d'.columns.map (fun c => some (v (M.var c.1))) =
        ((d.args.map fun a => (liftN N).var a.1).map v).map some := by
      rw [hd'c, hacols, List.map_map, List.map_map, List.map_map]
      exact List.map_congr_left fun x _ => by simp only [Function.comp_apply]; rw [hC.var x.1]
    have e2 : (d'.groups ++ d'.results.map (·.1)).map (fun c => some (v (M.var c))) = ((groups''.val ++ yv).map v).map some := by
      rw [hgv, hyv, hresv]
      simp only [List.map_append, List.map_map, Function.comp_def, hC.var]
    rw [e1, e2] at hc
    have hinjs := (Option.some_injective V).list_map
    exact (hinjs.eq_iff.symm.trans hc.symm).trans hinjs.eq_iff
  have hlenv : (groups''.val ++ yv).length = d.args.length := by
    rw [List.length_append, hgv, List.length_map, hleng, hyv, List.length_map, hlen]
  refine Logic.LetMeans.for (fun i ds => ?_) sgn
  constructor
  · intro hev
    have hev' : (N.ev d.name, ds) ∈ σA.D i := (Logic.withObl_agree (fun o ho => hxo o ho)).1 hev
    rw [hNe] at hev'
    obtain ⟨v, hv, hs⟩ := (hrows yv hys1 hys2 hys3 i _).1 ⟨_, (hagE o hof i ds).1 hev', rfl, rfl⟩
    have hlen' : ds.length = d.args.length := by
      have := congrArg List.length hv
      simp only [List.length_map, ordFn, List.length_range] at this
      rw [← this, hlenv]
    exact ⟨v, (hcolv v _ hlen').1 hv, (hbody v i).2 ((hagg v i).1 hs)⟩
  · rintro ⟨v, hv, hs⟩
    have hlen' : ds.length = d.args.length := by
      have := congrArg List.length hv
      simp only [List.length_map] at this
      exact this.symm
    obtain ⟨ev', hev'', he', ha'⟩ := (hrows yv hys1 hys2 hys3 i _).2
      ⟨v, (hcolv v ds hlen').2 hv, (hagg v i).2 ((hbody v i).1 hs)⟩
    have hev := (hagE o hof i ds).2 (by rw [← he', ← ha']; exact hev'')
    rw [← hNe] at hev
    exact (Logic.withObl_agree (fun o ho => hxo o ho)).2 hev

end

end EnfflashVerified
