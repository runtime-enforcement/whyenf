import Proof.New.Checks.Static

/-! **Checks 7 and 14 of `Fragment.checks`**: `Never.neverOk` (`check7`), and `Arity.ownOk` up to the sizes of check 5 (`check14`): after
`front`, true of every program the compiler builds. -/

namespace EnfflashVerified.Checks
open Efc Efc.Load LoadProof
open Efc.Pol (renameLets resugar lets names builtins)
open EnfflashVerified.NoCircle EnfflashVerified.EnfNames EnfflashVerified.FrontNames EnfflashVerified.FreshNames
open EnfflashVerified.FreeNames (Fr fr IsEv)
open Efc.EF (startAt san stems reservedName)

section
open Efc.Enf
/-- Each rule of a compiled program is an effect's. -/
theorem compile_events {py : Option String} {tnf : TNFormula} {pg : EF.Program} (h : EF.compile sg py tnf = .ok pg) :
    ∀ r ∈ pg.rules, ∃ cl ∈ tnf.clauses, ∃ e ∈ cl.effects, EF.effRuleName? e = some r.event := by
  simp only [EF.compile] at h
  obtain ⟨_, -, h⟩ := bind_ok' h
  obtain ⟨lets, -, h⟩ := bind_ok' h
  obtain ⟨items, -, h⟩ := bind_ok' h
  split at h
  · obtain ⟨_, he, -⟩ := bind_ok' h
    simp [throw, throwThe, MonadExceptOf.throw] at he
  obtain ⟨_, -, h⟩ := bind_ok' h
  split at h
  · obtain ⟨_, he, -⟩ := bind_ok' h
    simp [throw, throwThe, MonadExceptOf.throw] at he
  obtain ⟨_, -, h⟩ := bind_ok' h
  split at h
  · obtain ⟨_, he, -⟩ := bind_ok' h
    simp [throw, throwThe, MonadExceptOf.throw] at he
  obtain ⟨_, -, h⟩ := bind_ok' h
  obtain ⟨perClause, hpc, h⟩ := bind_ok' h
  obtain ⟨q, hq, h⟩ := bind_ok' h
  split at h
  · obtain ⟨_, he, -⟩ := bind_ok' h
    simp [throw, throwThe, MonadExceptOf.throw] at he
  obtain ⟨_, -, h⟩ := bind_ok' h
  split at h
  · obtain ⟨_, he, -⟩ := bind_ok' h
    simp [throw, throwThe, MonadExceptOf.throw] at he
  obtain ⟨_, -, h⟩ := bind_ok' h
  obtain ⟨_, -, h⟩ := bind_ok' h
  obtain ⟨_, -, h⟩ := bind_ok' h
  split at h
  · simp [throw, throwThe, MonadExceptOf.throw] at h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  intro r hr
  obtain ⟨r1, hr1, e1, a1⟩ := reorder_rules q r hr
  obtain ⟨r2, hr2, e2, a2⟩ := compressed_rules (compress_chain hq) r1 hr1
  obtain ⟨r3, hr3, rfl⟩ := List.mem_map.1 hr2
  obtain ⟨rs, hrs, hr3⟩ := List.mem_flatten.1 hr3
  obtain ⟨cl, hcl, h1⟩ := except_mapM_mem hpc hrs
  obtain ⟨trig, labelOf, -, rfl⟩ := clauseRules_mem h1
  obtain ⟨e, he, h2⟩ := List.mem_filterMap.1 hr3
  obtain ⟨g1, -⟩ := guard_head _ r3
  refine ⟨cl, hcl, e, he, ?_⟩
  rw [e1, e2, g1]
  unfold EF.effectRule at h2
  cases e <;> simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq, Option.bind_none, reduceCtorEq] at h2 <;>
    (subst h2; rfl)
end

variable {evs : List String} {sg : Efc.Sig} {φ φ' : MFOTL} {f : Formula} {f0 : TyFormula} {nf : Enf.NFormula} {fs : Bool}
  {t : Enf.TNFormula} {py : Option String} {o : Fragment.Out}

/-- What the names of a program that is built are. -/
structure Named (sg : Efc.Sig) (f0 : TyFormula) (o : Fragment.Out) : Prop where
  items : ∃ its pc known, EF.compileStages sg o.tnf' = .ok (its, pc, known) ∧ (∀ it ∈ its, ItemName sg f0 it.defName) ∧
    ∀ it ∈ o.pg.items, ItemName sg f0 it.defName
  events : ∀ n ∈ o.pg.eventDecls.map (·.name), (IsEv sg n ∧ n ≠ "tick") ∨ reservedName n = true
  tables : ∀ n ∈ o.pg.tables.map (·.name), ItemName sg f0 n
  loaded : Load.load o.pg = .ok o.l
  run : (loadGo o.pg).run {} = .ok (o.l, o.sf)
  comp : EF.compile sg py o.tnf' = .ok o.pg

theorem named_of (hs : resugar φ' = .ok f) (hf : verifiedFront fs sg f = .ok (f0, nf))
    (hE : Enforceable sg) (ht : Result nf t) (h : Fragment.build fs sg f0 py t = .ok o) : Named (py := py) sg f0 o := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := build_parts h
  obtain ⟨m, lf, c1, c3, c4⟩ := front_of hf
  rw [h1] at c3; cases c3
  obtain ⟨ctx, rfl, hty⟩ := types_of c4
  have hcomp := compile_of h2 h3
  obtain ⟨mh, en, lets, items, pc, known, k1, k2, k3, k4, k5, hnd, hid, hid2, hst⟩ := compile_decls' hcomp
  have hE' := effectsNamed hE h2 h3
  have hI : ∀ it ∈ items, ItemName ctx.sg f0 it.defName := fun it hit => item_name h1 hty ht h3 k1 k2 hit
  have ev : ∀ d ∈ EF.eventDecls ctx.sg, IsEv ctx.sg d.name ∧ d.name ≠ "tick" := fun d hd => by
    obtain ⟨p, hp, -, -, -, h⟩ := Gen.mem_declared.1 (List.mem_map_of_mem (f := fun e : EF.EventDecl => (e.name, e.types.length)) hd)
    exact ⟨⟨p, hp⟩, h⟩
  refine ⟨⟨items, pc, known, hst, hI, fun it hit => ?_⟩, fun n hn => ?_, fun n hn => ?_, h5, h4, hcomp⟩
  · obtain ⟨it', hit', e⟩ := List.mem_map.1 (k5 _ (List.mem_map_of_mem hit))
    exact e ▸ hI it' hit'
  · obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hn
    rw [k3] at hd
    rcases List.mem_append.1 hd with hd | hd
    · exact .inl (ev d hd)
    · rcases (synth_names d hd).2 with h | ⟨c, hc, e, he, h⟩
      · exact .inr h
      · exact (hE' c hc e he _ h).imp (fun ⟨d1, hd1, e⟩ => e ▸ ev d1 hd1) id
  · rw [k4] at hn
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hn
    obtain ⟨it, hit, hd⟩ := List.mem_filterMap.1 hd
    have := hI it hit
    cases it <;> simp only [EF.Item.table?, Option.some.injEq, reduceCtorEq] at hd
    subst hd; exact this

/-! ### Check 7 -/

/-- **Check 7.** -/
theorem check7 (hr : renameLets evs φ = some φ') (hs : resugar φ' = .ok f) (hf : verifiedFront fs sg f = .ok (f0, nf))
    (hE : Enforceable sg) (ht : Result nf t) (h : Fragment.build fs sg f0 py t = .ok o) : Never.neverOk o.sf o.l sg o.tnf' = true := by
  have hN := named_of hs hf hE ht h
  obtain ⟨m, lf, c1, -, -⟩ := front_of hf
  obtain ⟨⟨items, pc, known, hst, hI, hI2⟩, hev, htab, hl, hgo, hcomp⟩ := hN
  obtain ⟨s0, sf', -, -, hokf, hrels, hdefs, -, hord, -, -, hsecs, -, -, -, hgo'⟩ := load_full hl
  rw [hgo] at hgo'; cases hgo'
  have hnames := (Gen.Ef.EfProof.loadGo_out hgo).1
  have pl : ∀ n, ItemName sg f0 n → reservedName n = false := fun n hn => item_plain hr hs c1 hn
  unfold Never.neverOk
  dsimp only
  refine List.all_eq_true.2 fun x hx => List.all_eq_true.2 fun b hb => ?_
  rw [Bool.or_eq_true]
  by_cases hrb : Never.raisedB o.tnf' x b = true
  · exact .inl hrb
  refine .inr ?_
  have hres : reservedName (Never.oblName x b) = true := by
    unfold Never.oblName; cases b
    · exact reserved_app (.inr rfl) x
    · exact reserved_app (.inl rfl) x
  have hno : ∀ it : EF.Item, ItemName sg f0 it.defName → it.defName ≠ Never.oblName x b := fun it hi e => by
    have := pl _ hi; rw [e, hres] at this; cases this
  unfold Never.neverNameAt
  rw [hst]
  simp only [Bool.and_eq_true]
  refine ⟨⟨?_, List.all_eq_true.2 fun it hit => by simpa using hno it (hI it hit)⟩, ?_⟩
  · cases e : o.sf.orders.find (Never.oblName x b) with
    | none => rfl
    | some o' =>
      obtain ⟨it, hit, ha⟩ := hord _ o' e
      refine absurd ?_ (hno it (hI2 it hit))
      cases it <;> simp only [aggName, Option.some.injEq, reduceCtorEq] at ha <;> exact ha
  cases e : o.sf.numbers.find (Never.oblName x b) with
  | none => rfl
  | some k =>
    have hk := hokf.numName _ _ e
    have inj : ∀ n, o.sf.numbers.find n = some k → n = Never.oblName x b := fun n hn => by
      have := hokf.numName _ _ hn; rw [hk] at this; exact (Option.some.inj this).symm
    have hm : Never.oblName x b ∈ o.l.names := by
      rw [hnames]; exact List.mem_of_getElem? (by rw [Array.getElem?_toList]; exact hk)
    dsimp only
    unfold Never.freeNum
    simp only [Bool.and_eq_true]
    refine ⟨⟨⟨List.all_eq_true.2 fun sec hsec => List.all_eq_true.2 fun r hr' => ?_, List.all_eq_true.2 fun df hdf => ?_⟩, ?_⟩, ?_⟩
    · rw [bne_iff_ne]
      intro hrk
      unfold LoadProof.SecsOf at hsecs
      obtain ⟨sd, -, -, h2⟩ := effectsOk_build.f2_right hsecs sec hsec
      obtain ⟨i, -, rd, h3, h4, -⟩ := effectsOk_build.f2_right h2 r hr'
      have hrd : rd ∈ o.pg.rules := List.mem_of_getElem? (by simpa using h3)
      have h5 := inj _ (hrk ▸ h4.2.1.1)
      obtain ⟨cl, hcl, ef, hef, h6⟩ := compile_events hcomp rd hrd
      refine hrb ?_
      unfold Never.raisedB
      refine List.any_eq_true.2 ⟨cl, hcl, List.any_eq_true.2 ⟨ef, hef, ?_⟩⟩
      rw [h6]
      exact beq_iff_eq.2 h5
    · rw [bne_iff_ne]
      intro hd
      obtain ⟨it, hit, hd'⟩ := hdefs df hdf
      have h7 := Gen.Ef.EfProof.defOf_num hd'
      rw [show Efc.Check.defName df = k by rw [← hd]; cases df <;> rfl] at h7
      exact hno it (hI2 it hit) (inj _ h7)
    · have hrow : Row o.sf (Never.oblName x b) := by
        refine events_rows hgo ?_
        rcases names_load hl _ hm with hm | hm | hm | hm | ⟨op, hm⟩
        · exact .inl hm
        · exact .inr hm
        · have := pl _ (htab _ hm); rw [hres] at this; cases this
        · obtain ⟨it, hit, e⟩ := List.mem_map.1 hm; exact absurd e (hno it (hI2 it hit))
        · rw [hm] at hres; cases op <;> exact absurd hres (by decide)
      obtain ⟨p, w, b', hp, hr'⟩ := hrow
      rw [e] at hp; cases hp
      rw [hrels, Array.getElem?_toList, hr']
    · rw [hnames, Array.getElem?_toList, hk, bne_iff_ne]
      intro e'
      rw [Option.some.inj e'] at hres
      exact absurd hres (by decide)

/-! ### Check 14 -/

theorem num_name {sf : St} (hok : LoadProof.Ok sf) {off : String → ℕ} {s n : String}
    (h : sf.names[Arity.numOfF sf.numbers.find (fun n => sf.names.size + off n) s]? = some n) : n = s := by
  unfold Arity.numOfF at h
  split at h
  · rename_i k hk
    have := hok.numName _ _ hk; rw [h] at this; exact Option.some.inj this
  · obtain ⟨hlt, -⟩ := Array.getElem?_eq_some_iff.1 h; dsimp only at hlt; omega

theorem num_lt {sf : St} (hok : LoadProof.Ok sf) {D : List String} {s : String} (h : sf.names.size + D.length < 2 ^ 32) :
    Arity.numOfF sf.numbers.find (fun n => sf.names.size + D.idxOf n) s < 4294967296 := by
  unfold Arity.numOfF
  split
  · rename_i k hk
    obtain ⟨hlt, -⟩ := Array.getElem?_eq_some_iff.1 (hok.numName _ _ hk); omega
  · have := List.idxOf_le_length (a := s) (l := D); dsimp only; omega

/-- **Check 14** holds if check 5 does. -/
theorem check14 (hr : renameLets evs φ = some φ') (hs : resugar φ' = .ok f) (hf : verifiedFront fs sg f = .ok (f0, nf))
    (hsub : ∀ n, IsEv sg n → n ∈ evs) (hnl : ∀ r ∈ lets φ', r ∉ evs)
    (hev : ∀ e ∈ sg.eventNames, reservedName e = false) (hev' : ∀ e ∈ sg.eventNames, e ≠ "~tp" → Efc.Pol.ownNames.contains e = false)
    (hE : Enforceable sg) (ht : Result nf t) (h : Fragment.build fs sg f0 py t = .ok o) (hsz : SizesStatic o sg f0 = true) :
    Arity.ownOk sg f0 o.sf o.l o.pg o.tnf' o.lf = true := by
  have hN := named_of hs hf hE ht h
  obtain ⟨h1, -⟩ := build_parts h
  obtain ⟨m, lf, c1, c3, -⟩ := front_of hf
  rw [h1] at c3; cases c3
  obtain ⟨⟨items, pc, known, hst, hI, hI2⟩, hevd, htab, hl, hgo, hcomp⟩ := hN
  obtain ⟨s0, sf', -, -, hokf, hrels, -, -, -, -, -, -, -, -, -, hgo'⟩ := load_full hl
  rw [hgo] at hgo'; cases hgo'
  have hnames := (Gen.Ef.EfProof.loadGo_out hgo).1
  have hsz : o.sf.names.size + (StaticCheck.relD o.sf sg o.tnf' o.pg f0).length < 2 ^ 32 := by
    unfold SizesStatic at hsz
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hsz
    exact hsz.1.2
  have isev : ∀ {n}, Arity.isEvent sg n = true → IsEv sg n := fun {n} hn => by
    unfold Arity.isEvent at hn
    split at hn
    · exact ⟨_, ‹_›⟩
    · cases hn
  have noev : ∀ {n}, ItemName sg f0 n → Arity.isEvent sg n = false := fun hi =>
    Bool.eq_false_iff.2 fun e => item_no_event hr hs c1 hnl hsub hi (isev e)
  have key : ∀ s, Arity.isEvent sg s = false → ∀ k,
      k = Arity.numOfF o.sf.numbers.find (fun n => o.sf.names.size + (StaticCheck.relD o.sf sg o.tnf' o.pg f0).idxOf n) s →
      (decide (k < 4294967296) && match o.l.names[k]? with
        | some n => !Arity.isEvent sg n
        | none => true) = true := by
    rintro s hns k rfl
    rw [Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨num_lt hokf hsz, ?_⟩
    split
    · rename_i n hn
      rw [hnames, Array.getElem?_toList] at hn
      rw [num_name hokf hn, hns]; rfl
    · rfl
  have obl : ∀ s, reservedName s = true → Arity.isEvent sg s = false := fun s h => Bool.eq_false_iff.2 fun e => by
    have := hev s (isEvent_mem e); rw [h] at this; cases this
  have ofr : ∀ {x r}, r ∈ lNames f0 → Of r x → ItemName sg f0 x := fun {x r} hr' ho =>
    ⟨x, "", by simp [ends], String.append_empty.symm, .inl ⟨r, hr', ho⟩⟩
  unfold Arity.ownOk Arity.ownOkD
  refine List.all_eq_true.2 fun k hk => ?_
  unfold Arity.ownNumsD at hk
  simp only [List.mem_append, List.mem_map, List.mem_flatMap, List.mem_filterMap, List.mem_cons,
    List.not_mem_nil, or_false] at hk
  rcases hk with (((⟨d, hd, rfl⟩ | ⟨p, hp, rfl⟩) | ⟨x, -, rfl | rfl⟩) | ⟨⟨r, i⟩, hri, hk⟩) | rfl
  · refine key d.name (noev ?_) _ rfl
    rcases front_lets' h1 hd with ⟨r, hr', ho⟩ | ⟨a, ha, k, U, hk, -, hU, h⟩
    · exact ofr hr' ho
    · exact ⟨d.name, "", by simp [ends], String.append_empty.symm, .inr ⟨a, ha, k, U, hk, hU, h⟩⟩
  · refine key p.1 (noev ?_) _ rfl
    unfold frontLets at hp
    obtain ⟨r, hr', ho⟩ := (List.mem_append.1 hp).elim (frontLetsAt_of _) (frontLetsAt_of _)
    exact ofr hr' ho
  · exact key _ (obl _ (reserved_app (.inl rfl) x)) _ rfl
  · exact key _ (obl _ (reserved_app (.inr rfl) x)) _ rfl
  · dsimp only at hk
    split at hk
    swap
    · cases hk
    rename_i c
    cases hk
    rw [List.mem_zipIdx_iff_getElem?, hrels, Array.getElem?_toList] at hri
    obtain ⟨hlt, -⟩ := Array.getElem?_eq_some_iff.1 hri
    rw [Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨by have := hokf.names; omega, ?_⟩
    split
    swap
    · rfl
    rename_i n hn
    rw [Bool.not_eq_true']
    refine Bool.eq_false_iff.2 fun e => ?_
    have hm : n ∈ o.l.names := List.mem_of_getElem? hn
    rw [hnames, Array.getElem?_toList] at hn
    have hrow : Row o.sf n := by
      refine events_rows hgo ?_
      rcases names_load hl _ hm with hm | hm | hm | hm | ⟨op, hm⟩
      · exact .inl hm
      · exact .inr hm
      · rw [noev (htab _ hm)] at e; cases e
      · obtain ⟨it, hit, e'⟩ := List.mem_map.1 hm
        rw [← e', noev (hI2 it hit)] at e; cases e
      · have := hev' n (isEvent_mem e) (by rw [hm]; cases op <;> decide)
        rw [hm] at this; cases op <;> exact absurd this (by decide)
    obtain ⟨p, w, b, hp, hr'⟩ := hrow
    have hpl : Placed o.sf := (keep_load hgo).2.2 (fun p n h => by simp at h)
    rw [hpl _ _ hn] at hp; cases hp
    rw [hri] at hr'; cases hr'
  · refine key "_tp" (Bool.eq_false_iff.2 fun e => ?_) _ rfl
    have := hev' _ (isEvent_mem e) (by decide)
    exact absurd this (by decide)

/-- **Checks 7 and 14, for what `front` gives.** -/
theorem front_check7 {ps : Efc.Pol.PSig} {ψ : MFOTL} (h0 : Efc.Pol.front ps ψ = .ok (sg, f)) (hf : verifiedFront fs sg f = .ok (f0, nf))
    (ht : Result nf t) (h : Fragment.build fs sg f0 py t = .ok o) : Never.neverOk o.sf o.l sg o.tnf' = true ∧
      (SizesStatic o sg f0 = true → Arity.ownOk sg f0 o.sf o.l o.pg o.tnf' o.lf = true) := by
  obtain ⟨hev, hev', -⟩ := front_events h0
  obtain ⟨evs, φ1, hr, hs, -, b, c, -, -⟩ := front_facts h0
  have hE := enforceable_of (front_sigOk h0)
  exact ⟨check7 hr hs hf hE ht h, check14 hr hs hf b c hev hev' hE ht h⟩

#print axioms check7
#print axioms check14
#print axioms front_check7
end EnfflashVerified.Checks
