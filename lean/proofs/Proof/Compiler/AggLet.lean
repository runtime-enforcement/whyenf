/-
  **An aggregation let means its body** (`agg_let_compiled`). The compiler's facts: its switch
  is the aggregation of the normalized trigger of its replayed body (`rebuildAgg_agg`), with the
  body's operator, term, groups and result and whose guards bind the free variables of the
  body's formula (`aggLetOk`); the engine aggregates its clause, which translates the trigger
  exactly (`agg_def_means`), over the operator of the program that is the body's (`VocOk.ops`:
  equal operators mean the same, `agg_sat_omega`), in the order of its columns (`agg_cols`).
-/
import Proof.Compiler.AggRebuild
import Proof.Compiler.AggOrder
import Proof.Compiler.Assembly
import Proof.Compiler.C2
import Proof.Compiler.KeptLet
import Proof.Front.PullMain
import Proof.Front.Pass
import Proof.EngineLet

namespace EnfflashVerified
open Paper Efc Aeneas.Std

variable {V : Type} [Vals V]

/-! ### The operator of an aggregation -/

/-- **Equal operators give the same aggregations.** -/
theorem agg_sat_omega {S : EnfflashCore.Sem V} {ω ω' : U32} (h1 : S.ι' ω = S.ι' ω')
    (h2 : HEq (S.ωhat ω) (S.ωhat ω')) (ys : List U32) (ss : List (Paper.Term S.voc)) (gs : List U32)
    (φ : UFormula S.voc) (σ : Str S.voc.toSignature) (v : Val S.voc) (i : ℕ) :
    (UFormula.agg ys ω ss gs φ).sat σ v i ↔ (UFormula.agg ys ω' ss gs φ).sat σ v i := by
  have key : (⟨S.ι' ω, S.ωhat ω⟩ : Σ a : ℕ × ℕ, Multiset (Fin a.1 → V) → Finset (Fin a.2 → V)) =
      ⟨S.ι' ω', S.ωhat ω'⟩ := Sigma.ext h1 h2
  let P : (Σ a : ℕ × ℕ, Multiset (Fin a.1 → V) → Finset (Fin a.2 → V)) → Prop := fun x =>
    let 𝒢 := {v' : Val S.voc | (∀ x, (v' x).isSome ↔ x ∈ φ.fv) ∧ gs.map v' = gs.map v ∧ φ.sat σ v' i}
    𝒢.Nonempty ∧ ∃ h𝒢 : 𝒢.Finite, ∃ M : Multiset (Fin x.1.1 → V),
      M.map some = h𝒢.toFinset.val.map (fun v' => (Term.evalList v' ss).bind (toVec _)) ∧
      ∃ y, ((ys.map v).mapM id).bind (toVec _) = some y ∧ y ∈ x.2 M
  show P ⟨_, _⟩ ↔ P ⟨_, _⟩
  rw [key]

/-! ### Triggers -/

section
variable {S : EnfflashCore.Sem V} {N : Names Efc.TVar V}

theorem trig_formula_some {t : Enf.Trigger} (h : TOk (S := S) N t) :
    ∃ φ : UFormula S.voc, formula N (EF.triggerFormula t) = some φ := by
  obtain ⟨hg, -, φf, hφf⟩ := h
  by_cases hne : t.guards = []
  · rw [triggerFormula_nil hne]; exact ⟨φf, hφf⟩
  · rw [triggerFormula_cons hne]
    have hc : ∀ l ∈ t.guards, ∃ ψ : UFormula S.voc, formula N (Enf.mkF (.and .N l)) = some ψ := by
      intro l hl
      obtain ⟨ψ, hψ⟩ := conj_some (S := S) (N := N) l fun g hg' => (hg l hl g hg').2
      exact ⟨ψ, by simp only [Enf.mkF, formula, form]; exact hψ⟩
    obtain ⟨δ, hδ⟩ := disj_some (S := S) (N := N) (t.guards.map fun fs => Enf.mkF (.and .N fs))
      (fun f hf => by obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hf; exact hc l hl)
    refine ⟨UFormula.and δ φf, ?_⟩
    simp only [guardF, Enf.mkF, formula, form, conj] at hδ ⊢
    simp only [hδ, hφf, Option.bind_eq_bind, Option.bind_some]

theorem ts_tholds {t : Enf.Trigger} {σ : Str S.voc.toSignature} {w : Val S.voc} {i : ℕ} :
    TS (S := S) N t σ w i ↔ THolds N σ w i t := Iff.rfl

/-- **A trigger holds where its formula does.** -/
theorem ts_trig_iff {t : Enf.Trigger} {φ : UFormula S.voc} (hφ : formula N (EF.triggerFormula t) = some φ)
    (σ : Str S.voc.toSignature) (w : Val S.voc) (i : ℕ) : TS (S := S) N t σ w i ↔ φ.sat σ w i :=
  ts_tholds.trans ⟨fun h => triggerFormula_sat hφ h, fun h => trigger_of_formula (S := S) (N := N) (σ := σ) (v := w) (i := i) hφ h⟩

theorem ts_make_iff {f : Enf.TF} {φ : UFormula S.voc} (hφ : formula N f = some φ)
    (σ : Str S.voc.toSignature) (w : Val S.voc) (i : ℕ) : TS (S := S) N (Enf.Trigger.make f) σ w i ↔ φ.sat σ w i := by
  simp only [TS, Enf.Trigger.make, true_or, true_and]
  exact T_of hφ

theorem stripExists_agg {y : Efc.TVar} {op : Efc.AggOp} {t : Efc.Term Efc.TVar} {gs : List Efc.TVar}
    {f : Enf.TF} {u : Unit} : Enf.stripExists (.mk (.agg y op t gs f) u) = .mk (.agg y op t gs f) u := rfl

theorem stripExists_top {ys : List Efc.TVar} {fn : String} {ts : List (Efc.Term Efc.TVar)} {gs : List Efc.TVar}
  {f : Enf.TF} {u : Unit} : Enf.stripExists (.mk (.top ys fn ts gs f) u) = .mk (.top ys fn ts gs f) u := rfl

end

/-! ### Small facts -/

theorem cols_vals {M : EFNames V} {sf : Load.St} (hAg : Agree M sf) {cs : List String} {ks : List ℕ}
    (hc : LoadProof.ColsIs sf cs ks) : ∀ {gl : List U32}, List.Forall₂ (fun a b => u32 a = some b) ks gl →
      gl = cs.map M.var := by
  induction hc with
  | nil => intro gl hg; cases hg; rfl
  | @cons c k cs ks h1 _ ih =>
    intro gl hg
    cases hg with
    | cons h3 h4 =>
      rw [List.map_cons, ih h4]
      have := hAg.var c k h1; rw [h3] at this; cases this; rfl

theorem idxOf_first {α : Type} [BEq α] [LawfulBEq α] {l : List α} {a : α} {j : ℕ} (h : l[j]? = some a) :
    l.idxOf a ≤ j ∧ l[l.idxOf a]? = some a := by
  have hmem : a ∈ l := List.mem_of_getElem? h
  refine ⟨?_, List.getElem?_idxOf hmem⟩
  by_contra hlt
  push_neg at hlt
  have hj : j < l.length := (List.getElem?_eq_some_iff.1 h).1
  have := List.not_of_lt_findIdx (p := (· == a)) (xs := l) (i := j) hlt
  have he : l[j] = a := by
    rw [List.getElem?_eq_some_iff] at h; exact h.2
  simp at this; exact this he

/-- **The same operator**: the program's operator of the aggregation, the first with its name. -/
theorem agg_omega {S : EnfflashCore.Sem V} {ops : List Core.Operator}
    (hops : ∀ k k' : U32, ops[k.val]? = ops[k'.val]? → (ops[k.val]?).isSome →
      S.ι' k = S.ι' k' ∧ HEq (S.ωhat k) (S.ωhat k'))
    {fo : ℕ} {f' : U32} (hf : u32 fo = some f') {x : Core.Operator} (hx : ops[fo]? = some x) :
    S.ι' (toU32 (ops.idxOf x)) = S.ι' f' ∧ HEq (S.ωhat (toU32 (ops.idxOf x))) (S.ωhat f') := by
  obtain ⟨hle, hk⟩ := idxOf_first hx
  obtain ⟨hv, hlt⟩ := u32_some hf
  have hkv : (toU32 (ops.idxOf x)).val = ops.idxOf x := toU32_val (by omega)
  refine hops _ _ ?_ ?_
  · rw [hkv, hv, hk, hx]
  · rw [hkv, hk]; rfl

/-- Revalidating keeps the aggregations' replays. -/
theorem revalidate_aggReplays {sg : Efc.Sig} {tnf tnf' : Enf.TNFormula}
    (hv : EF.revalidate sg tnf true = .ok tnf') : tnf'.aggReplays = tnf.aggReplays := by
  unfold EF.revalidate at hv
  obtain ⟨lm, -, hv⟩ := bind_ok' hv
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
    · simp only [pure, Except.pure, Except.ok.injEq] at hv
      subst hv; rfl
    all_goals simp [throw, throwThe, MonadExceptOf.throw] at hv

/-- An aggregation of the compiled items is one of the program. -/
theorem kept_agg_ref {M : EFNames V} {σ : Str S.voc.toSignature} {items : List EF.Item} {prog : EF.Program}
    (hnd : (items.map EF.Item.defName).Nodup)
    (href : ∀ it' ∈ prog.items, ∃ it ∈ items, ItemRef (S := S) M σ it it')
    (hkeep : ∀ it ∈ items, (∀ d, it ≠ .let_ d) → it.defName ∈ prog.items.map EF.Item.defName)
    {a : EF.AggLet} (ha : EF.Item.agg a ∈ items) :
    ∃ d', EF.Item.agg d' ∈ prog.items ∧ ItemRef (S := S) M σ (.agg a) (.agg d') := by
  obtain ⟨it', hit', hn'⟩ := List.mem_map.1 (hkeep _ ha (fun d h => by cases h))
  obtain ⟨it, hit, hr⟩ := href it' hit'
  have hn : it.defName = a.name := by rw [← itemRef_name hr, hn']; rfl
  have heq : it = .agg a := List.inj_on_of_nodup_map hnd hit ha (by simpa [EF.Item.defName] using hn)
  subst heq
  cases it' with
  | agg d' => exact ⟨d', hit', hr⟩
  | _ => exact hr.elim

/-! ### The theorem -/

section
open LoadProof enfflash_core enfflash_core.eval EnfflashCore Trace Front
variable {R : Type} (S : Sem V) {M : EFNames V} {N : Names String V} {l : Efc.Core.Loaded}
  {prog : engine.Program V} {kinds : List (eval.Relation V R)} {ws : List (U32 × U64 × Option U64)} {tpv : Ext.Place → V}
  {Cau Sup : Set S.voc.ℰ} {ρ : Paper.Trace S.voc.toSignature} {hρ : ρ.length = ⊤}
  {hall : ∀ k, ∃ st σ, (enforcer (readback S l prog kinds ws tpv) Cau Sup).run ρ k = some (some st, σ)}

/-- **An aggregation let of the formula means its body**, from the compiler's facts about it. -/
theorem agg_let_compiled (table : ℕ → table.Table V R) (hok : Efc.Check.ok l = true) (hA : AggArity S l)
    (hp : liftProgram l.prog = some prog) (hk : liftRels table l.rels = some kinds)
    (stable : ℕ → Bool) (hflow : Efc.Check.flowOk l stable = true) (hm : Efc.Check.meaningOk l = true)
    (hAr : Mean.Arity (readback S l prog kinds ws tpv) (τI _ Cau Sup hρ hall) (DI _ Cau Sup hρ hall)
      (CI _ Cau Sup hρ hall) (NI _ Cau Sup hρ hall))
    (hN : DomOk (liftN N)) (hC : Compat M (liftN N)) {σA σP : Str S.voc.toSignature} (hσ : CmpOk M (liftN N) σA)
    (hNagg : ∀ op, N.agg op = toU32 (l.operators.idxOf (.builtin (EF.aggOpOf op))))
    (hops : ∀ k k' : U32, l.operators[k.val]? = l.operators[k'.val]? → (l.operators[k.val]?).isSome →
      S.ι' k = S.ι' k' ∧ HEq (S.ωhat k) (S.ωhat k'))
    -- the let
    {d : Efc.LetDef TVar} {B : UFormula S.voc} (hBd : formula (liftN N) d.body = some B)
    (hdp : d.body.plain = true ∨ d.body.aggPlain = true)
    (hvj : ∀ x ∈ F.allVars d.body, ∀ z ∈ F.allVars d.body, N.var x.1 = N.var z.1 → x.1 = z.1)
    -- its replayed body and switch
    {rb : Enf.TF} (hrB : formula (liftN N) rb = some B) (hrp : rb.aggPlain = true)
    {ai : Enf.AggInfo} {tr : Enf.Trigger} {ctx : Enf.Ctx} {mm : Enf.LetMap}
    {rv : TVar} {op' : Efc.AggOp} {term' : Efc.Term TVar} {groups' : List TVar} {f' : Enf.TF}
    (hsx : (Enf.stripExists rb).form = .agg rv op' term' groups' f')
    (hnt : Enf.normalizeTrigger ctx mm none (Enf.Trigger.make f') true = .possible [tr])
    {tl : Enf.TLet} (hsw : tl.switchPos = some (.agg ai tr)) (hlo : EF.aggLetOk d tl = true)
    -- its item
    {a : EF.AggLet} (han : a.name = EF.san d.name)
    (hacols : a.columns = d.args.map (fun (v, t) => (EF.san v.1, t.getD v.2))) (haop : a.op = EF.aggOpOf ai.op)
    (haterm : a.term = EF.termToEf ai.term) (hagr : a.groups = ai.groups.map (EF.san ·.1))
    (hares : a.result = (EF.san ai.result.1.1, ai.result.2))
    (hwf : EF.filterWeaker false tr.filter = true) (hex : tr.guards.all (·.all EF.exactGuard) = true)
    (htc : EF.triggerToClause tr = .ok a.clause) (hbv0 : EF.aggBodyVars tr = some a.bodyVars)
    -- the run
    {s0 sf : Load.St} (hok0 : LoadProof.Ok s0) (hoksf : LoadProof.Ok sf) (hAg : Agree M sf)
    (hR : Reord M s0.orders σP (OS (readback S l prog kinds ws tpv) Cau Sup hρ hall))
    (hrels : l.rels = sf.rels.toList)
    {d' : EF.AggLet} (href : ItemRef M σA (.agg a) (.agg d')) {df : Efc.Core.Def} (hdf : df ∈ l.prog.defs)
    (hAO : AggOf s0 sf l.operators d' df)
    (hS : ∀ i, SameAt M σA σP i (EF.clauseNames d'.clause))
    (hagE : ∀ o, sf.orders.find d'.name = some o → ∀ i (ds : List V),
      (∃ ev ∈ σA.D i, ev.e = M.rel d'.name ∧ ev.args = ds) ↔
        ∃ ev ∈ (OS (readback S l prog kinds ws tpv) Cau Sup hρ hall).D i, ev.e = M.rel d'.name ∧
          ev.args = ordFn (some o) ds)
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
  | agg y op t gs f => ?_
  | _ => simp at hlo
  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hlo
  rw [hdb] at hdp
  replace hdp : f.plain = true := by
    rcases hdp with h | h
    · simp [F.plain, Form.plain] at h
    · simpa [F.aggPlain] using h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hnp, hres⟩, hone⟩, rfl⟩, htb⟩, rfl⟩, hry⟩, hgy⟩, hlen⟩, hbvs⟩ := hlo
  rw [hbv0] at hbvs
  simp only [Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem,
    List.mem_map] at hbvs
  simp only [formula, form, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hBd
  obtain ⟨φ, hφ, rfl⟩ := hBd
  -- the replayed body
  rcases rb with ⟨fm', u'⟩
  cases fm' with
  | agg rv0 op0 t0 gs0 f0 => ?_
  | top => rw [stripExists_top] at hsx; simp [F.form] at hsx
  | _ => simp [F.aggPlain] at hrp
  simp only [stripExists_agg, F.form, Form.agg.injEq] at hsx
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hsx
  simp only [F.aggPlain] at hrp
  simp only [formula, form, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hrB
  obtain ⟨φ0, hφ0, hB0⟩ := hrB
  have hφeq : φ0 = φ := by simp only [UFormula.agg.injEq] at hB0; exact hB0.2.2.2.2
  have hφ' : formula (liftN N) f0 = some φ := hφeq ▸ hφ0
  -- the trigger
  have hmk : TOk (S := S) (liftN N) (Enf.Trigger.make f0) := ⟨by simp [Enf.Trigger.make, GOk], hrp, φ, hφ'⟩
  obtain ⟨htok, htiff⟩ := normalize_iff hN hmk hnt
  obtain ⟨φt, hφt⟩ := trig_formula_some htok
  have hsem : ∀ σ w i, φt.sat σ w i ↔ φ.sat σ w i := fun σ w i =>
    (ts_trig_iff hφt σ w i).symm.trans ((htiff σ w i).trans (ts_make_iff hφ' σ w i))
  -- its free variables
  have hmemf : ∀ x ∈ F.allVars f, x ∈ F.allVars (F.mk (Form.agg y ai.op t ai.groups f) u) := fun x hx => by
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
  have hd'n : d'.name = a.name := by have := congrArg EF.AggLet.name hfd; simpa using this
  have hd'c : d'.columns = a.columns := by have := congrArg EF.AggLet.columns hfd; simpa using this
  have hd'o : d'.op = a.op := by have := congrArg EF.AggLet.op hfd; simpa using this
  have hd't : d'.term = a.term := by have := congrArg EF.AggLet.term hfd; simpa using this
  have hd'g : d'.groups = a.groups := by have := congrArg EF.AggLet.groups hfd; simpa using this
  have hd'r : d'.result = a.result := by have := congrArg EF.AggLet.result hfd; simpa using this
  have hd'b : d'.bodyVars = a.bodyVars := by have := congrArg EF.AggLet.bodyVars hfd; simpa using this
  cases df with
  | agg p fo ast gsn vsn body => ?_
  | _ => exact hAO.elim
  obtain ⟨hnum, hopf, hin, ⟨bv, hset, hcolsb⟩, hterms, hcolsg, ⟨o, hord, hof⟩, hrelp⟩ := hAO
  obtain ⟨p', fe, args', groups'', vars', ec, hp', hfe, hargs', hgroups', -, hec, hAB, hrows⟩ :=
    engine_agg_rows S table hok hA hp hk stable hflow hm hρ hall hAr hdf
  obtain rfl : p' = M.rel d'.name := Option.some.inj (hp'.symm.trans (hAg.rel d'.name p hnum))
  have hgv : groups''.val = d'.groups.map M.var := cols_vals hAg hcolsg (liftList_some hgroups')
  have hgv' : groups''.val = ai.groups.map (liftN N).var := by
    rw [hgv, hd'g, hagr, List.map_map]
    exact List.map_congr_left fun g _ => hC.var g
  have hlenc : d'.columns.length = d.args.length := by rw [hd'c, hacols, List.length_map]
  have hleng : d'.groups.length = ai.groups.length := by rw [hd'g, hagr, List.length_map]
  -- the result column
  set ys : List U32 := [(liftN N).var y] with hys
  have hys1 : ys.Nodup := List.nodup_singleton _
  have hys2 : ∀ z ∈ ys, z ∉ groups''.val := by
    intro z hz hzg
    rw [hys, List.mem_singleton] at hz
    subst hz
    rw [hgv'] at hzg
    obtain ⟨g, hg, he⟩ := List.mem_map.1 hzg
    have hgm : g ∈ F.allVars (F.mk (Form.agg y ai.op t ai.groups f) u) := by
      simp [F.allVars, Form.allVars, hg]
    have hym : y ∈ F.allVars (F.mk (Form.agg y ai.op t ai.groups f) u) := by
      simp [F.allVars, Form.allVars]
    have h1 := hvj g hgm y hym he
    have : (ai.groups.any fun g => EF.san g.1 == EF.san y.1) = true :=
      List.any_eq_true.2 ⟨g, hg, by rw [h1]; exact beq_self_eq_true _⟩
    rw [hgy] at this; cases this
  have hys3 : ys.length = (S.voc.ι' fe).2 := by
    have h := hA.1 p fo ast gsn vsn body hdf fe hfe
    have hw : Efc.Check.width l.rels p = some d'.columns.length := by
      simp only [Efc.Check.width, hrels, Array.getElem?_toList, hrelp]
    show 1 = (S.ι' fe).2
    rw [h, hw]
    simp only [Option.getD_some]
    rw [← hcolsg.length_eq, hleng, hlenc, hlen]
    omega
  -- the term
  have hss : Terms.abs S args' = [term (liftN N) t] := by
    rw [lift_terms hAg hterms hargs']
    simp only [teTs, hd't, haterm, teT_term hC, term_beq hN ai.term t htb]
  -- the operator
  obtain ⟨hω1, hω2⟩ := agg_omega hops hfe hopf
  have hωN : (liftN N).agg ai.op = toU32 (l.operators.idxOf (.builtin d'.op)) := by
    show N.agg ai.op = _
    rw [hNagg, hd'o, haop]
  -- the clause aggregated is the trigger's formula
  obtain ⟨φf, hφf⟩ := htok.2.2
  have hset' : (bv.all a.bodyVars.contains && a.bodyVars.all bv.contains) = true := by rw [← hd'b]; exact hset
  obtain ⟨hfvc, hlt⟩ := agg_fv_eq hC hoksf hAg hbv0 hφt hset' hcolsb (Mean.fv_clauseF _ _ hAB)
  have hagg : ∀ v i, (UFormula.agg ys fe (Terms.abs S args') groups''.val
      (Mean.clauseF (clauseBack S ec))).sat (OS (readback S l prog kinds ws tpv) Cau Sup hρ hall) v i ↔
      (UFormula.agg [(liftN N).var y] ((liftN N).agg ai.op) [term (liftN N) t]
        (ai.groups.map (liftN N).var) φ).sat σA v i := by
    intro v i
    rw [agg_def_means hC hσ htc hwf hex hφf hφt href hok0 hoksf hAg hR hin hec hS hfvc hlt ys fe _ _ v i,
      agg_congr hfveq (fun w => hsem σA w i) ys fe _ _ v, hss, hgv', hωN]
    exact agg_sat_omega hω1.symm hω2.symm _ _ _ _ _ v i
  -- the obligations do not change the let or its body
  have hNe : N.ev d.name = M.rel d'.name := by rw [hd'n, han]; exact (hC.rel d.name).symm
  have hresf : ∀ n ∈ fNames f, !(EF.isPrefix (EF.san n) "Cau_" || EF.isPrefix (EF.san n) "Sup_") = true :=
    fun n hn => by simpa using List.all_eq_true.1 hres n (by simpa [fNames, formNames] using hn)
  have hbody : ∀ v i, (UFormula.agg [(liftN N).var y] ((liftN N).agg ai.op) [term (liftN N) t]
      (ai.groups.map (liftN N).var) φ).sat (Logic.withObl σA Γ) v i ↔
      (UFormula.agg [(liftN N).var y] ((liftN N).agg ai.op) [term (liftN N) t]
        (ai.groups.map (liftN N).var) φ).sat σA v i := fun v i =>
    agg_congr rfl (fun w => main_trigger_withObl hC hφ hresf hΓ hinj hinj' w i) _ _ _ _ v
  -- the columns
  have hres1 : d'.result.1 = EF.san y.1 := by rw [hd'r, hares, hry]
  have hcolv : ∀ (v : Val S.voc) (ds : List V), ds.length = d.args.length →
      ((groups''.val ++ ys).map v = (ordFn (some o) ds).map some ↔
        (d.args.map fun a => (liftN N).var a.1).map v = ds.map some) := by
    intro v ds hds
    have hc := agg_cols hord (by rw [hlenc, hleng, hlen]; rfl) (fun c => v (M.var c)) ds (by rw [hds, hlenc])
    have e1 : d'.columns.map (fun c => v (M.var c.1)) = (d.args.map fun a => (liftN N).var a.1).map v := by
      rw [hd'c, hacols, List.map_map, List.map_map]
      exact List.map_congr_left fun x _ => by simp only [Function.comp_apply]; rw [hC.var x.1]
    have e2 : (d'.groups ++ [d'.result].map (·.1)).map (fun c => v (M.var c)) = (groups''.val ++ ys).map v := by
      rw [hgv, hys]
      simp only [List.map_append, List.map_map, List.map_cons, List.map_nil, Function.comp_def, hres1,
        hC.var y]
    rw [← e1, ← e2]
    exact hc.symm
  refine Logic.LetMeans.for (fun i ds => ?_) sgn
  constructor
  · rintro ⟨ev, hev, he, rfl⟩
    have hev' : ev ∈ σA.D i := (Logic.withObl_agree (fun o ho => by rw [he]; exact hxo o ho)).1 hev
    obtain ⟨ev', hev'', he', ha'⟩ := (hagE o hof i ev.args).1 ⟨ev, hev', he.trans hNe, rfl⟩
    obtain ⟨v, hv, hs⟩ := (hrows ys hys1 hys2 hys3 i _).1 ⟨ev', hev'', he', ha'⟩
    have hlen' : ev.args.length = d.args.length := by
      have := congrArg List.length hv
      simp only [List.length_map, List.length_append, ordFn, List.length_range] at this
      rw [← this, hgv, List.length_map, hleng, hlen]; rfl
    exact ⟨v, (hcolv v _ hlen').1 hv, (hbody v i).2 ((hagg v i).1 hs)⟩
  · rintro ⟨v, hv, hs⟩
    have hlen' : ds.length = d.args.length := by
      have := congrArg List.length hv
      simp only [List.length_map] at this
      exact this.symm
    obtain ⟨ev', hev'', he', ha'⟩ := (hrows ys hys1 hys2 hys3 i _).2
      ⟨v, (hcolv v ds hlen').2 hv, (hagg v i).2 ((hbody v i).1 hs)⟩
    obtain ⟨ev, hev, he, rfl⟩ := (hagE o hof i ds).2 ⟨ev', hev'', he', ha'⟩
    exact ⟨ev, (Logic.withObl_agree (fun o ho => by rw [he, ← hNe]; exact hxo o ho)).2 hev,
      he.trans hNe.symm, rfl⟩

end

end EnfflashVerified
