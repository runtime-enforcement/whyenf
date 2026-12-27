/-
  **The static facts of the end theorem** (`readback_sound_c2`): the hypotheses on the loader's
  final state `sf` and on the numbering of the names the loader does not number, from the
  decidable checks of `Efc/StaticCheck.lean` (`staticOk`), with that numbering fixed:
  `off := staticOff sf sg tnf' pg f0` and `Ys := staticYs sf sg tnf' lf f0`.
-/
import Efc.StaticCheck
import Proof.Compiler.C2
import Proof.Compiler.Counter
import Proof.Compiler.RuleRef
import Proof.Compiler.CompressRef
import Proof.Compiler.FormNames
import Proof.Compiler.NoNeg
import Proof.Front.Erase
import Proof.Compiler.NamesM
import Proof.Compiler.Snow
import Proof.Compiler.Inline
import Proof.Compiler.Ext

namespace EnfflashVerified
open Paper Efc LoadProof Aeneas.Std Front

variable {V : Type} [Vals V]

namespace StaticFacts
open Efc.StaticCheck (staticOff staticYs ysCand relD)

/-! ### The copies of `StaticCheck` are the proofs' definitions -/

theorem hostVars_eq (c : EF.EClause) : StaticCheck.hostVars c = hostVars c := rfl

theorem itemNames_eq (it : EF.Item) : StaticCheck.itemNames it = itemNames it := by
  cases it <;> rfl

theorem ruleOut_eq (r : EF.RuleDef) : StaticCheck.ruleOut r = ruleOut r := rfl

theorem itemRelNames_eq (its : List EF.Item) : StaticCheck.itemRelNames its = itemRelNames its := rfl

theorem fname_eq (k : ℕ) : StaticCheck.fname k = fname k := rfl

theorem letsMax_eq (sg : Efc.Sig) (letMap : Efc.AMap Enf.TLet) (mh en : List String) :
    ∀ (lets : List Enf.TLet) (c : ℕ), StaticCheck.letsMax sg letMap mh en lets c = letsMax sg letMap mh en lets c
  | [], c => rfl
  | cl :: rest, c => by
    simp only [StaticCheck.letsMax, letsMax, letsMax_eq sg letMap mh en rest]
    rfl

theorem stagesMarked_eq (tnf : Enf.TNFormula) : StaticCheck.stagesMarked tnf = stagesMarked tnf := rfl
theorem stagesExcuses_eq (tnf : Enf.TNFormula) : StaticCheck.stagesExcuses tnf = stagesExcuses tnf := rfl

theorem stagesMax_eq (sg : Efc.Sig) (tnf : Enf.TNFormula) : StaticCheck.stagesMax sg tnf = stagesMax sg tnf := by
  unfold StaticCheck.stagesMax stagesMax
  cases h : tnf.letNames.mapM (EF.findLet tnf.letMap) with
  | error e => rfl
  | ok lets => simp only [letsMax_eq, stagesMarked_eq, stagesExcuses_eq]

/-! ### Membership -/

theorem mem_ys {sf : Load.St} {sg : Efc.Sig} {tnf' : Enf.TNFormula} {lf : Efc.LFormula Efc.TVar} {f0 : Efc.TyFormula} {x : String}
    (hx : x ∈ ysCand sg tnf' lf f0) : (sf.vars.find x).isSome ∨ x ∈ staticYs sf sg tnf' lf f0 := by
  by_cases h : (sf.vars.find x).isSome
  · exact .inl h
  · refine .inr (List.mem_filter.2 ⟨List.mem_eraseDups.2 hx, ?_⟩)
    simpa using h

theorem mem_cand_start {sg : Efc.Sig} {tnf' : Enf.TNFormula} {lf : Efc.LFormula Efc.TVar} {f0 : Efc.TyFormula} :
    "_start" ∈ ysCand sg tnf' lf f0 := by
  unfold StaticCheck.ysCand; simp

theorem mem_cand_fresh {sg : Efc.Sig} {tnf' : Enf.TNFormula} {lf : Efc.LFormula Efc.TVar} {f0 : Efc.TyFormula} {k : ℕ}
    (hk : k < stagesMax sg tnf') : fname k ∈ ysCand sg tnf' lf f0 := by
  have : fname k ∈ (List.range (StaticCheck.stagesMax sg tnf')).map StaticCheck.fname :=
    List.mem_map.2 ⟨k, List.mem_range.2 (by rw [stagesMax_eq]; exact hk), rfl⟩
  unfold StaticCheck.ysCand
  simp only [List.mem_append]
  exact .inl (.inl (.inl (.inr this)))

theorem mem_cand_arg {sg : Efc.Sig} {tnf' : Enf.TNFormula} {lf : Efc.LFormula Efc.TVar} {f0 : Efc.TyFormula} {d : Efc.LetDef Efc.TVar}
    (hd : d ∈ lf.lets) {a : Efc.TVar × Option Efc.Ty} (ha : a ∈ d.args) : EF.san a.1.1 ∈ ysCand sg tnf' lf f0 := by
  have : EF.san a.1.1 ∈ lf.lets.flatMap (fun d => d.args.map fun a => EF.san a.1.1) :=
    List.mem_flatMap.2 ⟨d, hd, List.mem_map.2 ⟨a, ha, rfl⟩⟩
  unfold StaticCheck.ysCand
  simp only [List.mem_append]
  exact .inl (.inl (.inr this))

theorem mem_cand_front {sg : Efc.Sig} {tnf' : Enf.TNFormula} {lf : Efc.LFormula Efc.TVar} {f0 : Efc.TyFormula}
    {x : String} (hx : x ∈ (Efc.frontNames false f0 (sg.usedNames f0)).1) : EF.san x ∈ ysCand sg tnf' lf f0 := by
  unfold StaticCheck.ysCand
  simp only [List.mem_append]
  exact .inl (.inr (List.mem_map.2 ⟨x, hx, rfl⟩))

theorem mem_cand_stages {sg : Efc.Sig} {tnf' : Enf.TNFormula} {lf : Efc.LFormula Efc.TVar} {f0 : Efc.TyFormula} {items : List EF.Item}
    {pc : List (List EF.RuleDef)} {known : List String}
    (hst : EF.compileStages sg tnf' = .ok (items, pc, known)) {x : String}
    (hx : x ∈ items.flatMap StaticCheck.itemNames ++ (pc.flatten.map (EF.guardObligation known)).flatMap
      fun r => StaticCheck.ruleOut r ++ StaticCheck.hostVars r.trigger) : x ∈ ysCand sg tnf' lf f0 := by
  unfold StaticCheck.ysCand
  rw [hst]
  exact List.mem_append_right _ hx

theorem relD_eq {sf : Load.St} {sg : Efc.Sig} {tnf' : Enf.TNFormula} {pg : EF.Program} {f0 : Efc.TyFormula} {items : List EF.Item}
    {pc : List (List EF.RuleDef)} {known : List String}
    (hst : EF.compileStages sg tnf' = .ok (items, pc, known)) :
    relD sf sg tnf' pg f0 =
      (itemRelNames items ++ itemRelNames pg.items ++ StaticCheck.csNames tnf' ++
        (Efc.frontNames false f0 (sg.usedNames f0)).2.map EF.san).filter
        fun n => (sf.numbers.find n).isNone := by
  unfold StaticCheck.relD; rw [hst]; rfl

theorem mem_relD_cs {sf : Load.St} {sg : Efc.Sig} {tnf' : Enf.TNFormula} {pg : EF.Program} {f0 : Efc.TyFormula} {n : String}
    (hn : n ∈ StaticCheck.csNames tnf') : (sf.numbers.find n).isSome ∨ n ∈ relD sf sg tnf' pg f0 := by
  by_cases h : (sf.numbers.find n).isSome
  · exact .inl h
  · refine .inr ?_
    unfold StaticCheck.relD
    exact List.mem_filter.2 ⟨List.mem_append_left _ (List.mem_append_right _ hn), by simpa using h⟩

/-- The event names of the front end are numbered by the loader or listed. -/
theorem mem_relD_front {sf : Load.St} {sg : Efc.Sig} {tnf' : Enf.TNFormula} {pg : EF.Program} {f0 : Efc.TyFormula}
    {n : String} (hn : n ∈ (Efc.frontNames false f0 (sg.usedNames f0)).2) :
    (sf.numbers.find (EF.san n)).isSome ∨ EF.san n ∈ relD sf sg tnf' pg f0 := by
  by_cases h : (sf.numbers.find (EF.san n)).isSome
  · exact .inl h
  · refine .inr ?_
    unfold StaticCheck.relD
    exact List.mem_filter.2 ⟨List.mem_append_right _ (List.mem_map_of_mem hn), by simpa using h⟩

/-! ### Windows -/

theorem mapM_some {α β : Type} (f : α → Option β) :
    ∀ l : List α, (∀ a ∈ l, (f a).isSome) → ∃ r, l.mapM f = some r
  | [], _ => ⟨[], rfl⟩
  | a :: l, h => by
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 (h a List.mem_cons_self)
    obtain ⟨r, hr⟩ := mapM_some f l (fun x hx => h x (List.mem_cons_of_mem _ hx))
    exact ⟨b :: r, by simp [List.mapM_cons, hb, hr]⟩

theorem windows_some {l : Efc.Core.Loaded} (h : StaticCheck.windowsOk l = true) :
    ∃ ws, l.windows.mapM liftWindow = some ws := by
  refine mapM_some _ _ fun w hw => ?_
  have h' := List.all_eq_true.1 h w hw
  obtain ⟨p, a, b⟩ := w
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h'
  obtain ⟨⟨h1, h2⟩, h3⟩ := h'
  cases b with
  | none => simp [liftWindow, u32, u64?, liftOpt, h1, h2]
  | some b =>
    simp only [decide_eq_true_eq] at h3
    simp [liftWindow, u32, u64?, liftOpt, h1, h2, h3]

/-! ### The bundle -/

/-- **The static facts**, in the shapes of `readback_sound_c2`'s hypotheses, from `staticOk`,
    with `off := staticOff sf sg tnf' pg f0` and `Ys := staticYs sf sg tnf' lf f0`. -/
theorem static_facts {pg : EF.Program} {l : Efc.Core.Loaded} {sf : Load.St} {sg : Efc.Sig}
    {tnf' : Enf.TNFormula} {lf : Efc.LFormula Efc.TVar} {f0 : Efc.TyFormula}
    {fs : Bool} (hc : StaticCheck.staticOk sf l pg sg tnf' lf f0 fs = true) :
    (∀ n o, sf.orders.find n = some o → (sf.numbers.find n).isSome ∧ EF.isIdent n = true) ∧
    sf.calls.size < 2 ^ 32 ∧ (∀ s, sf.names.size ≤ staticOff sf sg tnf' pg f0 s) ∧
    (∀ s, staticOff sf sg tnf' pg f0 s < 2 ^ 32) ∧
    sf.nvars + (staticYs sf sg tnf' lf f0).length < sf.fresh ∧
    ((sf.vars.find "_start").isSome ∨ "_start" ∈ staticYs sf sg tnf' lf f0) ∧
    (sf.numbers.find "_tp").isSome ∧ sf.orders.find "_tp" = none ∧
    (∃ ws, l.windows.mapM liftWindow = some ws) ∧
    (∀ s ∈ relD sf sg tnf' pg f0, ∀ s', s' ≠ s → staticOff sf sg tnf' pg f0 s' ≠ staticOff sf sg tnf' pg f0 s) ∧
    (∀ x ∈ tnf'.letNames,
      ((sf.numbers.find (EF.san ("Cau_" ++ x))).isSome ∨ EF.san ("Cau_" ++ x) ∈ relD sf sg tnf' pg f0) ∧
      ((sf.numbers.find (EF.san ("Sup_" ++ x))).isSome ∨ EF.san ("Sup_" ++ x) ∈ relD sf sg tnf' pg f0)) ∧
    (∀ items perClause known, EF.compileStages sg tnf' = .ok (items, perClause, known) →
      (∀ s ∈ (itemRelNames items ++ itemRelNames pg.items).filter (fun n => (sf.numbers.find n).isNone),
        ∀ s', s' ≠ s → staticOff sf sg tnf' pg f0 s' ≠ staticOff sf sg tnf' pg f0 s) ∧
      (∀ a, Dropped (pg.items.map EF.Item.defName) items a → sf.numbers.find a.name = none) ∧
      (∀ it ∈ items, ∀ x ∈ itemNames it, (sf.vars.find x).isSome ∨ x ∈ staticYs sf sg tnf' lf f0) ∧
      ∀ r ∈ perClause.flatten.map (EF.guardObligation known),
        ∀ x ∈ ruleOut r ++ hostVars r.trigger, (sf.vars.find x).isSome ∨ x ∈ staticYs sf sg tnf' lf f0) ∧
    (∀ k < stagesMax sg tnf', (sf.vars.find (fname k)).isSome ∨ fname k ∈ staticYs sf sg tnf' lf f0) ∧
    (∀ d ∈ lf.lets, ∀ a ∈ d.args, (sf.vars.find (EF.san a.1.1)).isSome ∨
      EF.san a.1.1 ∈ staticYs sf sg tnf' lf f0) := by
  simp only [StaticCheck.staticOk, Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨⟨hord, hcalls⟩, htp⟩, -⟩, hwin⟩, hstg⟩, hvars⟩ := hc
  simp only [StaticCheck.stagesOk, Bool.and_eq_true, decide_eq_true_eq] at hstg
  obtain ⟨hdrop, hbound⟩ := hstg
  simp only [StaticCheck.tpOk, Bool.and_eq_true, Option.isNone_iff_eq_none] at htp
  refine ⟨fun n o h => ?_, by simpa [StaticCheck.callsOk] using hcalls, fun s => Nat.le_add_right _ _,
    fun s => ?_, by simpa [StaticCheck.varsOk] using hvars, mem_ys mem_cand_start, htp.1, htp.2,
    windows_some hwin, offD_apart sf.names.size (relD sf sg tnf' pg f0), fun x hx => ⟨mem_relD_cs ?_, mem_relD_cs ?_⟩, fun items perClause known hst => ⟨?_, ?_, ?_, ?_⟩,
    fun k hk => mem_ys (mem_cand_fresh hk), fun d hd a ha => mem_ys (mem_cand_arg hd ha)⟩
  · have := List.all_eq_true.1 hord _ (amap_find_mem h)
    simpa using this
  · have := List.idxOf_le_length (a := s) (l := relD sf sg tnf' pg f0)
    show sf.names.size + (relD sf sg tnf' pg f0).idxOf s < 2 ^ 32
    omega
  · exact List.mem_flatMap.2 ⟨x, hx, by simp⟩
  · exact List.mem_flatMap.2 ⟨x, hx, by simp⟩
  · intro s hs s' hne
    refine offD_apart sf.names.size (relD sf sg tnf' pg f0) s ?_ s' hne
    rw [relD_eq hst]
    obtain ⟨h1, h2⟩ := List.mem_filter.1 hs
    exact List.mem_filter.2 ⟨List.mem_append_left _ (List.mem_append_left _ h1), h2⟩
  · intro a ⟨ha, hk⟩
    rw [hst] at hdrop
    have := List.all_eq_true.1 hdrop _ ha
    simp only [Bool.or_eq_true, List.contains_iff_mem] at this
    rcases this with h | h
    · exact absurd h hk
    · simpa using h
  · intro it hit x hx
    refine mem_ys (mem_cand_stages hst (List.mem_append_left _ (List.mem_flatMap.2 ⟨it, hit, ?_⟩)))
    rw [itemNames_eq]; exact hx
  · intro r hr x hx
    exact mem_ys (mem_cand_stages hst (List.mem_append_right _ (List.mem_flatMap.2 ⟨r, hr, hx⟩)))

/-- **`hevn`**: the event names of the formula that are not lets' are numbered by the loader and
    have no column order, from `eventsOk`, for the numbering `N` of the names of formulas that
    `strNames (mkNames (V := V) sf off Ys)` is (`hN`). -/
theorem static_events {S : EnfflashCore.Sem V} {sf : Load.St} {sg : Efc.Sig} {lf : Efc.LFormula Efc.TVar} {f0 : Efc.TyFormula}
    {fs : Bool} (hc : StaticCheck.eventsOk sf sg lf f0 fs = true) {off : String → ℕ} {Ys : List String}
    {N : Names String V} (hN : ∀ x, N.ev x = (mkNames (V := V) sf off Ys).rel (EF.san x))
    {φ : UFormula S.voc} (hφ : formula (liftN N) f0 = some φ) :
    ∀ e ∈ φ.names, (∀ d ∈ lf.lets, N.ev d.name ≠ e) → (∀ p ∈ Efc.frontLetsAt fs false f0 (sg.usedNames f0), N.ev p.1 ≠ e) →
      ∃ n, (sf.numbers.find n).isSome ∧ sf.orders.find n = none ∧ e = (mkNames (V := V) sf off Ys).rel n := by
  intro e he hne hne'
  obtain ⟨n, hn, rfl⟩ := formula_names f0 hφ e he
  have h := List.all_eq_true.1 hc n hn
  simp only [Bool.or_eq_true, List.any_eq_true, beq_iff_eq, Bool.and_eq_true,
    Option.isNone_iff_eq_none] at h
  rcases h with (⟨d, hd, rfl⟩ | ⟨p, hp, rfl⟩) | ⟨h1, h2⟩
  · exact absurd rfl (hne d hd)
  · exact absurd rfl (hne' p hp)
  · exact ⟨EF.san n, h1, h2, hN n⟩

/-- **`hstage`** with the arities of the dropped lets (`hι`, an assumption on `S`). -/
theorem static_stage {S : EnfflashCore.Sem V} {pg : EF.Program} {l : Efc.Core.Loaded} {sf : Load.St} {sg : Efc.Sig}
    {tnf' : Enf.TNFormula} {lf : Efc.LFormula Efc.TVar} {f0 : Efc.TyFormula}
    {fs : Bool} (hc : StaticCheck.staticOk sf l pg sg tnf' lf f0 fs = true)
    (hι : ∀ items perClause known, EF.compileStages sg tnf' = .ok (items, perClause, known) →
      ∀ a, Dropped (pg.items.map EF.Item.defName) items a →
        S.voc.ι (toU32 (staticOff sf sg tnf' pg f0 a.name)) = a.params.length) :
    ∀ items perClause known, EF.compileStages sg tnf' = .ok (items, perClause, known) →
      (∀ s ∈ (itemRelNames items ++ itemRelNames pg.items).filter (fun n => (sf.numbers.find n).isNone),
        ∀ s', s' ≠ s → staticOff sf sg tnf' pg f0 s' ≠ staticOff sf sg tnf' pg f0 s) ∧
      (∀ a, Dropped (pg.items.map EF.Item.defName) items a → sf.numbers.find a.name = none) ∧
      (∀ a, Dropped (pg.items.map EF.Item.defName) items a →
        S.voc.ι (toU32 (staticOff sf sg tnf' pg f0 a.name)) = a.params.length) ∧
      (∀ it ∈ items, ∀ x ∈ itemNames it, (sf.vars.find x).isSome ∨ x ∈ staticYs sf sg tnf' lf f0) ∧
      ∀ r ∈ perClause.flatten.map (EF.guardObligation known),
        ∀ x ∈ ruleOut r ++ hostVars r.trigger, (sf.vars.find x).isSome ∨ x ∈ staticYs sf sg tnf' lf f0 :=
  fun items perClause known hst =>
    let h := (static_facts hc).2.2.2.2.2.2.2.2.2.2.2.1 items perClause known hst
    ⟨h.1, h.2.1, hι items perClause known hst, h.2.2.1, h.2.2.2⟩

end StaticFacts
end EnfflashVerified
