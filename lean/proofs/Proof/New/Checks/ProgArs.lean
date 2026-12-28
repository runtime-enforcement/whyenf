import Proof.New.Checks.AllArs
import Proof.New.Checks.ItemArs
import Proof.New.Checks.Never

/-!
  **Check 13 of `Fragment.checks`, for what `front` gives** (`check13_of`), if every obligation is declared with as many columns as
  its let has (`OblAr`).
-/
namespace EnfflashVerified.Checks
open Efc LoadProof
open Efc.Load (loadGo cmpName)
open Efc.Pol (renameLets resugar lets names builtins)
open EnfflashVerified.NoCircle EnfflashVerified.EnfNames EnfflashVerified.FrontNames EnfflashVerified.FreshNames
open EnfflashVerified.LetMapOrder (allRead frontMade types_main heldName)
open EnfflashVerified.FreeNames (Fr fr IsEv)
open Efc.EF (startAt san stems madeNum reservedName)

/-! ### Every let has its item, and compression drops only lets -/

theorem first_item {sg : Efc.Sig} {letMap : AMap Enf.TLet} {mh en : List String} {cl : Enf.TLet} {label : Option String}
    {v : String × Option Enf.Switch} {vs : List (String × Option Enf.Switch)} {n : ℕ} {its : List EF.Item} {n' : ℕ}
    (h : EF.compileVariants sg letMap mh en cl label (v :: vs) n = .ok (its, n')) : ∃ it ∈ its, it.defName = v.1 := by
  obtain ⟨vname, sw⟩ := v
  simp only [EF.compileVariants] at h
  obtain ⟨⟨a, c⟩, h1, h⟩ := bind_ok' h
  obtain ⟨⟨rest, c2⟩, h2, h⟩ := bind_ok' h
  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, -⟩ := h
  refine ⟨a, .head _, ?_⟩
  have h3 : EF.compileVariants sg letMap mh en cl label [(vname, sw)] n = .ok ([a], c) := by
    simp only [EF.compileVariants, h1, bind, Except.bind, pure, Except.pure]
  obtain ⟨v, hv, e⟩ := compileVariants_names h3 a (.head _)
  rw [List.mem_singleton] at hv; rw [e, hv]

theorem let_item {sg : Efc.Sig} {letMap : AMap Enf.TLet} {mh en : List String} :
    ∀ {lets : List Enf.TLet} {n : ℕ} {items : List EF.Item}, EF.compileLets sg letMap mh en lets n = .ok items →
      ∀ cl ∈ lets, ∃ it ∈ items, it.defName = cl.name
  | [], _, _, _, _, hcl => by cases hcl
  | cl :: lets, n, _, h, c0, hcl => by
    simp only [EF.compileLets] at h
    obtain ⟨⟨its, c⟩, h1, h⟩ := bind_ok' h
    obtain ⟨rest, h2, h⟩ := bind_ok' h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    rcases List.mem_cons.1 hcl with rfl | hcl
    · unfold EF.letVariants at h1
      split at h1 <;> (obtain ⟨it, hit, e⟩ := first_item h1; exact ⟨it, List.mem_append_left _ hit, e⟩)
    · obtain ⟨it, hit, e⟩ := let_item h2 c0 hcl
      exact ⟨it, List.mem_append_right _ hit, e⟩

/-- **Compression drops only lets.** -/
theorem compile_kept {sg : Efc.Sig} {py : Option String} {tnf : Enf.TNFormula} {pg : EF.Program} (h : EF.compile sg py tnf = .ok pg) :
    ∃ items pc known, EF.compileStages sg tnf = .ok (items, pc, known) ∧
      ∀ it ∈ items, (∀ a, it ≠ .let_ a) → it.defName ∈ pg.items.map EF.Item.defName := by
  simp only [EF.compile] at h
  obtain ⟨_, -, h⟩ := bind_ok' h
  obtain ⟨lets, hlets, h⟩ := bind_ok' h
  obtain ⟨items, hitems, h⟩ := bind_ok' h
  split at h
  · obtain ⟨_, he, -⟩ := bind_ok' h
    simp [throw, throwThe, MonadExceptOf.throw] at he
  obtain ⟨_, -, h⟩ := bind_ok' h
  split at h
  · obtain ⟨_, he, -⟩ := bind_ok' h
    simp [throw, throwThe, MonadExceptOf.throw] at he
  rename_i hnd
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
  simp only [Bool.or_eq_true, not_or, Bool.not_eq_true', decide_eq_false_iff_not, not_not, List.contains_iff_mem] at hnd
  have hs := (compressed_decls (compress_chain hq)).2.2
  refine ⟨items, _, _, by simp only [EF.compileStages, hlets, hitems, hpc, bind, Except.bind]; rfl, fun it hit hnl => ?_⟩
  have h1 : it.defName ∈ pnames q := by
    refine chain_nonlet (compress_chain hq) _ (List.mem_map_of_mem (f := EF.Item.defName) hit) fun it' hit' he d hd => ?_
    have := List.inj_on_of_nodup_map hnd.1 hit' hit he
    exact hnl d (this ▸ hd)
  show it.defName ∈ pnames (EF.reorderProgram q)
  rw [reorder_names (p := q) fun h => hnd.2 (hs _ h)]; exact h1

section
variable {evs : List String} {sg : Efc.Sig} {φ φ' : MFOTL} {f : Formula} {f0 : TyFormula} {nf : Enf.NFormula} {fs m : Bool}
  {t : Enf.TNFormula} {py : Option String} {o : Fragment.Out}

/-- No item is called like a comparison. -/
theorem item_no_cmp (hr : renameLets evs φ = some φ') (hs : resugar φ' = .ok f) (h1 : typedCopy sg (firstPass m f) = .ok f0) {n : String}
    (h : ItemName sg f0 n) (op : EF.Cmp) : n ≠ cmpName op := by
  intro hn
  have bar : ∀ a b : String, n ≠ a ++ ("_" ++ b) := fun a b e => by
    have : '_' ∈ (cmpName op).toList := by rw [← hn, e]; simp [String.toList_append]
    revert this; cases op <;> decide
  obtain ⟨x, e, he, hx, ⟨r, hr', ho⟩ | ⟨a, ha, k, U, -, -, rfl⟩⟩ := h
  · have hl := (TypeNames.front0_names hs h1).2 r hr'
    rcases of_ending ho e he with rfl | ⟨u, hu, hi⟩
    · rcases ended he with rfl | hi
      · rw [String.append_empty] at hx
        refine let_own hr hl ?_
        rw [← hx, hn]; cases op <;> decide
      · obtain ⟨b, rfl⟩ := ending_bar hi; exact bar _ _ hx
    · obtain ⟨b, rfl⟩ := ending_bar hi; exact bar _ _ (hx.trans hu)
  · have := congrArg (fun s => s.toList.head?) (hn ▸ hx)
    simp only [stems, List.mem_cons, List.not_mem_nil, or_false] at ha
    cases op <;> rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [String.toList_append, cmpName] at this

/-- **Every obligation of a let is declared with as many columns as the let has.** Not proved: with it, `check13_of` gives check 13 from its sizes. -/
def OblAr (sg : Efc.Sig) (o : Fragment.Out) : Prop :=
  ∀ items pc known, EF.compileStages sg o.tnf' = .ok (items, pc, known) → ∀ e ∈ o.pg.eventDecls, ∀ x ∈ o.tnf'.letNames,
    ∀ p, p = "Cau_" ∨ p = "Sup_" → e.name = p ++ x → ∀ it ∈ items, it.defName = x → e.types.length = itemAr it

/-- **Check 13 comes down to its sizes and `OblAr`.** -/
theorem check13_of {ps : Efc.Pol.PSig} {ψ : MFOTL} (h0 : Efc.Pol.front ps ψ = .ok (sg, f)) (hf : verifiedFront fs sg f = .ok (f0, nf))
    (ht : Result nf t) (h : Fragment.build fs sg f0 py t = .ok o) (hsz : SizesStatic o sg f0 = true) (hob : OblAr sg o) :
    Arity.ok sg f0 o.sf o.l o.pg o.tnf' o.lf = true := by
  obtain ⟨hev, hev', -⟩ := front_events h0
  obtain ⟨evs, φ1, hr, hs, -, hsub, hnl, -, hb⟩ := front_facts h0
  have hE := enforceable_of (front_sigOk h0)
  have hN := named_of hs hf hE ht h
  obtain ⟨b1, b2, b3, -, -⟩ := build_parts h
  obtain ⟨m, lf, c1, c3, c4⟩ := front_of hf
  rw [b1] at c3; cases c3
  have hA := policy_apart hr hs c1
  obtain ⟨hchk, hlf, -, -⟩ := Front.lformulaChecked_eq b1
  obtain ⟨⟨items, pc, known, hst, hI, hI2⟩, hevd, htab, hl, hgo, hcomp⟩ := hN
  obtain ⟨s0, sf', -, -, hokf, hrels, -, hits, -, -, -, -, -, -, -, hgo'⟩ := load_full hl
  rw [hgo] at hgo'; cases hgo'
  obtain ⟨it1, _, _, e1, hnd, hcols, htabs⟩ := compile_cols hcomp
  rw [hst] at e1; cases e1
  obtain ⟨it2, _, _, e2, hkept⟩ := compile_kept hcomp
  rw [hst] at e2; cases e2
  obtain ⟨_, _, _, it3, _, _, -, -, -, htn, -, -, -, -, e3⟩ := compile_decls' hcomp
  rw [hst] at e3; cases e3
  obtain ⟨ls', hls', hcl'⟩ := stages_lets hst
  have ofr : ∀ {x r}, r ∈ lNames f0 → Of r x → ItemName sg f0 x := fun {x r} hr' ho =>
    ⟨x, "", by simp [ends], String.append_empty.symm, .inl ⟨r, hr', ho⟩⟩
  have hfront := items_front hr hs hf ht b1 b2 b3 hst
  refine arity_ok (F := o.lf.lets.map (fun d => (d.name, d.args.length)) ++ frontLets false f0 (sg.usedNames f0)) (items := items)
    (N := ItemName sg f0) ?_ rfl
  exact
    { ho := hokf
      go := hgo
      rels := hrels
      stages := ⟨_, _, hst⟩
      nodup := hnd
      cols := hcols
      tabs := htabs
      tabNames := by
        intro tb htb
        obtain ⟨it, hit, h1, h2⟩ := htabs tb htb
        have h3 : tb.name ∈ (items.filterMap EF.Item.table?).map (·.name) := htn ▸ List.mem_map_of_mem htb
        obtain ⟨d, hd, h4⟩ := List.mem_map.1 h3
        obtain ⟨j, hj, h5⟩ := List.mem_filterMap.1 hd
        cases j <;> simp only [EF.Item.table?, Option.some.injEq, reduceCtorEq] at h5
        subst h5; exact ⟨_, hj, h4⟩
      kept := by
        intro it hit
        rcases hits it hit with ⟨d, -, hd⟩ | hd
        · rw [Gen.Ef.EfProof.defOf_num hd]; rfl
        · cases it with
          | let_ a => obtain ⟨-, p, _, _, hp, -⟩ := hd; show (o.sf.numbers.find a.name).isSome = true; rw [hp]; rfl
          | _ => exact hd.elim
      frt := hfront
      one := front_one hA b1
      has := front_has hlf
      itemN := hI
      frontN := by
        intro c hc
        rcases List.mem_append.1 hc with hc | hc
        · obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hc
          rcases front_lets' b1 hd with ⟨r, hr', ho⟩ | ⟨a, ha, k, U, hk, -, hU, h⟩
          · exact ofr hr' ho
          · exact ⟨d.name, "", by simp [ends], String.append_empty.symm, .inr ⟨a, ha, k, U, hk, hU, h⟩⟩
        · unfold frontLets at hc
          obtain ⟨r, hr', ho⟩ := (List.mem_append.1 hc).elim (frontLetsAt_of _) (frontLetsAt_of _)
          exact ofr hr' ho
      plain := by
        intro n hn
        have hp := item_plain hr hs c1 hn
        refine ⟨fun e he h => ?_, item_no_builtin hr hs c1 hnl hb hn, item_no_cmp hr hs c1 hn, hp⟩
        rcases hevd _ (List.mem_map_of_mem he) with ⟨h1, -⟩ | h1
        · exact item_no_event hr hs c1 hnl hsub hn (h ▸ h1)
        · rw [h, hp] at h1; cases h1
      tabKept := hkept
      lets := by
        intro x hx
        obtain ⟨cl, hcl0, hfl⟩ : ∃ cl ∈ ls', EF.findLet o.tnf'.letMap x = .ok cl := by
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
          have hF := LetMapOrder.mapM_forall (R := fun x tl => EF.findLet o.tnf'.letMap x = .ok tl) (fun _ _ h => h) hls'
          exact ⟨_, List.getElem_mem (hF.length_eq ▸ hj), (List.forall₂_iff_get.1 hF).2 j hj (hF.length_eq ▸ hj)⟩
        obtain ⟨q, hq, hq1, hq2⟩ := findLet_mem hfl
        obtain ⟨ctx, rfl, hty⟩ := types_of c4
        obtain ⟨it, hit, e⟩ := let_item hcl' cl hcl0
        exact ⟨it, hit, by rw [e, ← hq2, ← hq1]; exact (revalidate_named (result_named hty ht) b3 q hq).symm⟩
      res := fun p hp x => reserved_app hp x
      obl := hob _ _ _ hst
      size := by
        unfold SizesStatic at hsz
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hsz
        exact hsz.1.2 }
end

#print axioms compile_kept
#print axioms check13_of
end EnfflashVerified.Checks
