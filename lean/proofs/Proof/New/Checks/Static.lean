import Proof.New.Checks.NameOk

/-! **Check 5 of `Fragment.checks`**, `StaticCheck.staticOk` (`check5`): after `front`, for every program the compiler builds, it can
fail only on a size (`SizesStatic`: the numbers of functions, names and variables, and the bounds of the windows). -/

namespace EnfflashVerified.Checks
open Efc Efc.Load LoadProof
open Efc.Pol (renameLets resugar lets names builtins)
open EnfflashVerified.NoCircle EnfflashVerified.EnfNames EnfflashVerified.FrontNames EnfflashVerified.FreshNames
open EnfflashVerified.LetMapOrder (heldName types_inv)
open EnfflashVerified.FreeNames (Fr fr IsEv)
open Efc.EF (startAt san stems reservedName isEnding)

/-! ### The names of the compiled items -/

theorem ending_bar {e : String} (h : isEnding e.toList = true) : ∃ t, e = "_" ++ t := by
  cases hl : e.toList with
  | nil => rw [hl] at h; simp [isEnding] at h
  | cons c l =>
    by_cases hc : c = '_'
    · subst hc
      exact ⟨String.ofList l, String.toList_inj.1 (by simp [hl, String.toList_append])⟩
    · exfalso
      rw [hl] at h
      unfold isEnding at h
      have h1 : (match c :: l with | '_' :: c :: t => if c.isDigit then t.dropWhile Char.isDigit else c :: l | _ => c :: l) = c :: l := by
        split
        · rename_i heq; cases heq; exact absurd rfl hc
        · rfl
      revert h
      simp [hc, List.isPrefixOf, Ne.symm hc]

/-- Where the name of an item comes from: a let of the policy, a let `pullLets` makes, or a deadline table, with an ending. -/
def ItemName (sg : Efc.Sig) (f0 : TyFormula) (n : String) : Prop :=
  ∃ x, ∃ e ∈ ends, n = x ++ e ∧ ((∃ r ∈ lNames f0, Of r x) ∨
    ∃ a ∈ stems, ∃ k U, startAt U ≤ k ∧ (∀ y ∈ sg.eventNames, y ∈ U) ∧ x = a ++ toString k)

variable {evs : List String} {sg : Efc.Sig} {φ φ' : MFOTL} {f : Formula} {f0 : TyFormula} {nf : Enf.NFormula} {fs : Bool}
  {t : Enf.TNFormula} {py : Option String} {o : Fragment.Out}

theorem item_name {m : Bool} {ctx : Enf.Ctx} {lf : LFormula TVar} {t' : Enf.TNFormula} {b : Bool}
    (h1 : lformulaChecked m false f0 (ctx.sg.usedNames f0) = .ok lf) (hty : Enf.types ctx lf = .ok (.possible [nf])) (ht : Result nf t)
    (hv : EF.revalidate ctx.sg t b = .ok t') {mh en : List String} {lets : List Enf.TLet} {items : List EF.Item}
    (k1 : t'.letNames.mapM (EF.findLet t'.letMap) = .ok lets) (k2 : EF.compileLets ctx.sg t'.letMap mh en lets 0 = .ok items)
    {it : EF.Item} (hit : it ∈ items) : ItemName ctx.sg f0 it.defName := by
  obtain ⟨cl, hcl, e0, he0, hn0⟩ := compileLets_names k2 it hit
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hcl
  have hF := LetMapOrder.mapM_forall (R := fun x tl => EF.findLet t'.letMap x = .ok tl) (fun _ _ h => h) k1
  obtain ⟨q', hq', -, e2⟩ := findLet_mem ((List.forall₂_iff_get.1 hF).2 j (hF.length_eq ▸ hj) hj)
  have e4 := revalidate_named (result_named hty ht) hv q' hq'
  obtain ⟨q2, hq2, e5⟩ := revalidate_keys hv q' hq'
  refine ⟨q2.1, e0, he0, by rw [hn0, e5, e4, e2]; rfl, ?_⟩
  rcases result_names hty ht hq2 with ⟨d, hd, e6⟩ | ⟨i, hi, e6⟩ <;> rw [e6]
  · rcases front_lets' h1 hd with h | ⟨a, ha, k, U, hk, -, hU, h⟩
    · exact .inl h
    · exact .inr ⟨a, ha, k, U, hk, hU, h⟩
  · exact .inr ⟨"Held", by simp [stems], i, _, hi, fun _ h => h, rfl⟩

section
variable (hr : renameLets evs φ = some φ') (hs : resugar φ' = .ok f) {m : Bool} (h1 : typedCopy sg (firstPass m f) = .ok f0)
  (hnl : ∀ r ∈ lets φ', r ∉ evs)
include hr hs h1

include hnl in
/-- No item has the name of an event of the signature. -/
theorem item_no_event (hsub : ∀ n, IsEv sg n → n ∈ evs) {n : String} (h : ItemName sg f0 n) : ¬ IsEv sg n := by
  rintro ⟨p, hp⟩
  have hev := hsub n ⟨p, hp⟩
  obtain ⟨x, e, he, hx, ⟨r, hr', ho⟩ | ⟨a, ha, k, U, hk, hU, rfl⟩⟩ := h
  · have hl := (TypeNames.front0_names hs h1).2 r hr'
    rcases of_ending ho e he with rfl | ⟨u, hu, hi⟩
    · rcases ended he with rfl | hi
      · rw [String.append_empty] at hx; exact hnl _ hl (hx ▸ hev)
      · exact renameLets_apart hr hl (List.mem_append_left _ hev) hi hx
    · exact renameLets_apart hr hl (List.mem_append_left _ hev) hi (show n = san r ++ u by rw [hx]; exact hu)
  · exact startAt_fresh ha hk he (hU _ (TypeNames.event_of (x := .pred p) (p := p) (by unfold Efc.Sig.findExn; rw [hp]) rfl)) hx

include hnl in
/-- No item is called `tp`, `ts` or `_tp`. -/
theorem item_no_builtin (hb : ∀ b ∈ builtins, b ∈ evs) {n : String} (h : ItemName sg f0 n) : n ∉ ["tp", "ts", "_tp"] := by
  intro hn
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
  obtain ⟨x, e, he, hx, ⟨r, hr', ho⟩ | ⟨a, ha, k, U, -, -, rfl⟩⟩ := h
  · have hl := (TypeNames.front0_names hs h1).2 r hr'
    have main : n ∈ evs → False := fun hev => by
      rcases of_ending ho e he with rfl | ⟨u, hu, hi⟩
      · rcases ended he with rfl | hi
        · rw [String.append_empty] at hx; exact hnl _ hl (hx ▸ hev)
        · exact renameLets_apart hr hl (List.mem_append_left _ hev) hi hx
      · exact renameLets_apart hr hl (List.mem_append_left _ hev) hi (show n = san r ++ u by rw [hx]; exact hu)
    rcases hn with rfl | rfl | rfl
    · exact main (hb _ (by simp [builtins]))
    · exact main (hb _ (by simp [builtins]))
    · exact let_own hr hl (let_p ho he (by decide) hx ▸ by simp [Efc.Pol.ownNames])
  · have := congrArg (fun s => s.toList.head?) hx
    simp only [stems, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases hn with rfl | rfl | rfl <;> rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [String.toList_append] at this

/-- No item has the name of an obligation. -/
theorem item_plain {n : String} (h : ItemName sg f0 n) : reservedName n = false := by
  obtain ⟨x, e, he, rfl, ⟨r, hr', ho⟩ | ⟨a, ha, k, U, -, -, rfl⟩⟩ := h
  · have hl := lets_stem hr ((TypeNames.front0_names hs h1).2 r hr')
    have key : ∀ u : String, isEnding u.toList = true → reservedName (r ++ u) = false := fun u hu => by
      obtain ⟨t, rfl⟩ := ending_bar hu; exact reserved_stem hl
    rcases of_ending ho e he with rfl | ⟨u, hu, hi⟩
    · rcases ended he with rfl | hi
      · rw [String.append_empty]; exact reserved_self hl
      · exact key e hi
    · rw [show x ++ e = r ++ u from hu]; exact key u hi
  · simp only [stems, List.mem_cons, List.not_mem_nil, or_false] at ha
    rw [reserved_iff]
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [String.toList_append, List.cons_prefix_cons]
end

/-- `compile_decls`, with the stages. -/
theorem compile_decls' {sg : Efc.Sig} {py : Option String} {tnf : Enf.TNFormula} {pg : EF.Program} (h : EF.compile sg py tnf = .ok pg) :
    ∃ mh en lets items pc known, tnf.letNames.mapM (EF.findLet tnf.letMap) = .ok lets ∧ EF.compileLets sg tnf.letMap mh en lets 0 = .ok items ∧
      pg.eventDecls = EF.eventDecls sg ++ EF.syntheticDecls (EF.eventDecls sg) tnf.clauses ∧
      pg.tables.map (·.name) = (items.filterMap EF.Item.table?).map (·.name) ∧ (∀ n ∈ pnames pg, n ∈ items.map EF.Item.defName) ∧
      (items.map EF.Item.defName).Nodup ∧ EF.namesIdent items = true ∧ EF.namesIdent pg.items = true ∧
      EF.compileStages sg tnf = .ok (items, pc, known) := by
  simp only [EF.compile] at h
  obtain ⟨_, -, h⟩ := bind_ok' h
  obtain ⟨lets, hlets, h⟩ := bind_ok' h
  obtain ⟨items, hitems, h⟩ := bind_ok' h
  split at h
  · obtain ⟨_, he, -⟩ := bind_ok' h
    simp [throw, throwThe, MonadExceptOf.throw] at he
  rename_i hord
  obtain ⟨_, -, h⟩ := bind_ok' h
  split at h
  · obtain ⟨_, he, -⟩ := bind_ok' h
    simp [throw, throwThe, MonadExceptOf.throw] at he
  rename_i hnd
  obtain ⟨_, -, h⟩ := bind_ok' h
  split at h
  · obtain ⟨_, he, -⟩ := bind_ok' h
    simp [throw, throwThe, MonadExceptOf.throw] at he
  rename_i hid
  obtain ⟨_, -, h⟩ := bind_ok' h
  obtain ⟨perClause, hpc, h⟩ := bind_ok' h
  obtain ⟨q, hq, h⟩ := bind_ok' h
  split at h
  · obtain ⟨_, he, -⟩ := bind_ok' h
    simp [throw, throwThe, MonadExceptOf.throw] at he
  rename_i hk
  obtain ⟨_, -, h⟩ := bind_ok' h
  split at h
  · obtain ⟨_, he, -⟩ := bind_ok' h
    simp [throw, throwThe, MonadExceptOf.throw] at he
  rename_i hid2
  obtain ⟨_, -, h⟩ := bind_ok' h
  obtain ⟨_, -, h⟩ := bind_ok' h
  obtain ⟨_, -, h⟩ := bind_ok' h
  split at h
  · simp [throw, throwThe, MonadExceptOf.throw] at h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  have d1 := compressed_decls (compress_chain hq)
  have d2 := reorder_decls q
  simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, not_or, Bool.not_eq_true] at hnd
  exact ⟨_, _, lets, items, perClause, _, hlets, hitems, d2.1.trans d1.1, d2.2.1.trans d1.2.1, fun n h => d1.2.2 n (d2.2.2 n h),
    by simpa using hnd.1, by simpa using hid, by simpa using hid2,
    by simp only [EF.compileStages, hlets, hitems, hpc, bind, Except.bind, pure, Except.pure]; rfl⟩

/-! ### Check 5 -/

/-- The sizes in `StaticCheck.staticOk`. -/
def SizesStatic (o : Fragment.Out) (sg : Efc.Sig) (f0 : TyFormula) : Bool :=
  StaticCheck.callsOk o.sf && StaticCheck.windowsOk o.l &&
    decide (o.sf.names.size + (StaticCheck.relD o.sf sg o.tnf' o.pg f0).length < 2 ^ 32) && StaticCheck.varsOk o.sf sg o.tnf' o.lf f0

/-- **Check 5** is its sizes. -/
theorem check5 (hr : renameLets evs φ = some φ') (hs : resugar φ' = .ok f) (hf : verifiedFront fs sg f = .ok (f0, nf))
    (hkind : ∀ n p, sg.find? n = some (.pred p) → (p.kind = .Trace ∧ n ≠ "~tp") ∨ n ∈ builtins)
    (hsub : ∀ n, IsEv sg n → n ∈ evs) (hnl : ∀ r ∈ lets φ', r ∉ evs) (htick : "tick" ∉ names φ') (hb : ∀ b ∈ builtins, b ∈ evs)
    (hE : Enforceable sg) (ht : Result nf t) (h : Fragment.build fs sg f0 py t = .ok o) :
    StaticCheck.staticOk o.sf o.l o.pg sg o.tnf' o.lf f0 fs = SizesStatic o sg f0 := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := build_parts h
  obtain ⟨m, lf, c1, c3, c4⟩ := front_of hf
  rw [h1] at c3; cases c3
  obtain ⟨ctx, rfl, hty⟩ := types_of c4
  have hfree := FreeNames.front0_free hs c1
  have hcomp := compile_of h2 h3
  obtain ⟨s0, sf', -, -, hokf, hrels, hdefs, -, hord, hagg, htop, -, -, -, -, hgo⟩ := load_full h5
  rw [h4] at hgo; cases hgo
  obtain ⟨mh, en, lets, items, pc, known, k1, k2, k3, k4, k5, hnd, hid, hid2, hst⟩ := compile_decls' hcomp
  have hE' := effectsNamed hE h2 h3
  -- an ordered name is an item's
  have ho : ∀ n o', o.sf.orders.find n = some o' → ItemName ctx.sg f0 n ∧ (o.sf.numbers.find n).isSome ∧ EF.isIdent n = true := by
    intro n o' hn
    obtain ⟨it, hit, ha⟩ := hord n o' hn
    have hdn : it.defName = n := by cases it <;> simp only [aggName, Option.some.injEq, reduceCtorEq] at ha <;> exact ha
    obtain ⟨it', hit', e'⟩ := List.mem_map.1 (k5 _ (List.mem_map_of_mem hit))
    refine ⟨hdn ▸ e' ▸ item_name h1 hty ht h3 k1 k2 hit', ?_, ?_⟩
    · cases it <;> simp only [aggName, Option.some.injEq, reduceCtorEq] at ha
      · obtain ⟨df, -, hd⟩ := hagg _ hit
        cases df <;> simp only [AggOf] at hd
        rw [← ha, hd.1]; rfl
      · obtain ⟨df, -, hd⟩ := htop _ hit
        cases df <;> simp only [TopOf] at hd
        rw [← ha, hd.1]; rfl
    · unfold EF.namesIdent at hid2
      have := List.all_eq_true.1 hid2 it hit
      rw [Bool.and_eq_true] at this
      exact hdn ▸ this.1
  have hno : ∀ n, ¬ ItemName ctx.sg f0 n → (o.sf.orders.find n).isNone = true := fun n hn => by
    cases e : o.sf.orders.find n with
    | none => rfl
    | some o' => exact absurd (ho n o' e).1 hn
  -- the parts that always hold
  have p1 : StaticCheck.ordersOk o.sf = true := by
    unfold StaticCheck.ordersOk
    refine List.all_eq_true.2 fun p hp => ?_
    obtain ⟨o', hf⟩ : ∃ o', o.sf.orders.find p.1 = some o' := by
      unfold AMap.find
      cases e : List.find? (fun q => q.1 == p.1) o.sf.orders with
      | none => exact absurd (List.find?_eq_none.1 e p hp) (by simp)
      | some q => exact ⟨q.2, rfl⟩
    obtain ⟨-, a, b⟩ := ho _ _ hf
    rw [a, b]; rfl
  have p2 : StaticCheck.tpOk o.sf = true := by
    obtain ⟨p, w, b, hp, -⟩ := events_rows h4 (n := "_tp") (.inr (by simp))
    unfold StaticCheck.tpOk
    rw [hp, hno _ fun hi => item_no_builtin hr hs c1 hnl hb hi (by simp)]; rfl
  have p3 : StaticCheck.eventsOk o.sf ctx.sg o.lf f0 fs = true := by
    unfold StaticCheck.eventsOk
    refine List.all_eq_true.2 fun n hn => ?_
    simp only [Bool.or_eq_true, Bool.and_eq_true]
    rcases LetKept.split f0 n hn with hn' | hn'
    swap
    · obtain ⟨p, hp, e⟩ := LetKept.lets_listed (FreeNames.noprime hfree) h1 hn'
      exact .inl (.inr (List.any_eq_true.2 ⟨p, hp, by simpa using e⟩))
    obtain ⟨q, hq⟩ := hfree.2 n hn'
    obtain ⟨p, w, b, hp, -⟩ := free_row hcomp h4 hkind hq fun e => htick (e ▸ ((TypeNames.front0_names hs c1).1 n hn).1)
    refine .inr ⟨by rw [show san n = n from rfl, hp]; rfl, hno _ fun hi => item_no_event hr hs c1 hnl hsub hi ⟨q, hq⟩⟩
  have p4 : (match EF.compileStages ctx.sg o.tnf' with
    | .ok (items, _, _) => StaticCheck.droppedOk o.sf o.pg items
    | .error _ => true) = true := by
    rw [hst]
    dsimp only
    unfold StaticCheck.droppedOk
    refine List.all_eq_true.2 fun it hit => ?_
    cases it <;> try rfl
    rename_i a
    dsimp only
    by_cases hin : a.name ∈ o.pg.items.map EF.Item.defName
    · rw [List.contains_iff_mem.2 hin]; rfl
    rw [Bool.or_eq_true]
    refine .inr ?_
    cases e : o.sf.numbers.find a.name with
    | none => rfl
    | some k =>
      exfalso
      have hI := item_name h1 hty ht h3 k1 k2 hit
      have hm : a.name ∈ o.l.names := by
        rw [(Gen.Ef.EfProof.loadGo_out h4).1]
        exact List.mem_of_getElem? (by rw [Array.getElem?_toList]; exact hokf.numName _ _ e)
      rcases names_load h5 _ hm with hm | hm | hm | hm | ⟨op, hm⟩
      · obtain ⟨d, hd, hd'⟩ := List.mem_map.1 hm
        have ev : ∀ d ∈ EF.eventDecls ctx.sg, d.name ≠ a.name := fun d hd e => by
          obtain ⟨p, hp, -⟩ := Gen.mem_declared.1 (List.mem_map_of_mem (f := fun e : EF.EventDecl => (e.name, e.types.length)) hd)
          exact item_no_event hr hs c1 hnl hsub hI ⟨p, by rw [show (EF.Item.let_ a).defName = d.name from e.symm]; exact hp⟩
        have rs : reservedName a.name ≠ true := by rw [show a.name = (EF.Item.let_ a).defName from rfl, item_plain hr hs c1 hI]; simp
        rw [k3] at hd
        rcases List.mem_append.1 hd with hd | hd
        · exact ev d hd hd'
        · rcases (synth_names d hd).2 with h | ⟨c, hc, e, he, h⟩
          · exact rs (hd' ▸ h)
          · exact (hE' c hc e he _ h).elim (fun ⟨d1, hd1, e⟩ => ev d1 hd1 (e.trans hd')) fun h => rs (hd' ▸ h)
      · exact item_no_builtin hr hs c1 hnl hb hI hm
      · rw [k4] at hm
        obtain ⟨d, hd, hd'⟩ := List.mem_map.1 hm
        obtain ⟨it, hit2, hd⟩ := List.mem_filterMap.1 hd
        cases it <;> simp only [EF.Item.table?, Option.some.injEq, reduceCtorEq] at hd
        subst hd
        exact nomatch List.inj_on_of_nodup_map hnd hit2 hit hd'
      · exact hin hm
      · have h7 := List.all_eq_true.1 (by unfold EF.namesIdent at hid; exact hid) _ hit
        rw [Bool.and_eq_true] at h7
        have h8 := h7.1
        rw [show (EF.Item.let_ a).defName = a.name from rfl, hm] at h8
        cases op <;> exact absurd h8 (by decide)
  unfold StaticCheck.staticOk StaticCheck.stagesOk SizesStatic
  rw [hst] at p4 ⊢
  dsimp only at p4 ⊢
  rw [p1, p2, p3, p4]
  simp only [Bool.true_and, Bool.and_true, Bool.and_assoc]

/-- **Check 5, for what `front` gives.** -/
theorem front_check5 {ps : Efc.Pol.PSig} {ψ : MFOTL} (h0 : Efc.Pol.front ps ψ = .ok (sg, f)) (hf : verifiedFront fs sg f = .ok (f0, nf))
    (ht : Result nf t) (h : Fragment.build fs sg f0 py t = .ok o) :
    StaticCheck.staticOk o.sf o.l o.pg sg o.tnf' o.lf f0 fs = SizesStatic o sg f0 := by
  obtain ⟨evs, φ1, hr, hs, a, b, c, d, e⟩ := front_facts h0
  exact check5 hr hs hf a b c d e (enforceable_of (front_sigOk h0)) ht h

#print axioms check5
#print axioms front_check5
end EnfflashVerified.Checks
