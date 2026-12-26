/-
  C2, the global facts: the names, structures and bounds that the per-kind theorems of
  `Assembly.lean` take, chosen from the compiled program and the loader's final state.
-/
import Proof.Compiler.Assembly
import Proof.Compiler.AggVars

namespace EnfflashVerified
open Paper Efc LoadProof Aeneas.Std

variable {V : Type} [Vals V]

/-- The relation names of items: their own and those their clauses mention. -/
def itemRelNames (its : List EF.Item) : List String :=
  its.map EF.Item.defName ++ its.flatMap fun it => it.clauses.flatMap EF.clauseNames

theorem namesIdent_mem {its : List EF.Item} (h : EF.namesIdent its = true) {n : String}
    (hn : n ∈ itemRelNames its) : EF.isIdent n = true := by
  simp only [EF.namesIdent, List.all_eq_true, Bool.and_eq_true] at h
  simp only [itemRelNames, List.mem_append, List.mem_map, List.mem_flatMap] at hn
  rcases hn with ⟨it, hit, rfl⟩ | ⟨it, hit, c, hc, hn⟩
  · exact (h it hit).1
  · exact (h it hit).2 c hc n hn

section
variable {S : EnfflashCore.Sem V} {sf : Load.St} (hok : Ok sf) {off : String → ℕ} {Xs : List String}
  (hoff : ∀ s, sf.names.size ≤ off s) (hoffb : ∀ s, off s < 2 ^ 32)
  {Nm : List String} (hD : ∀ s ∈ Nm.filter (fun n => (sf.numbers.find n).isNone),
    ∀ s', s' ≠ s → off s' ≠ off s)
include hok hoff hoffb hD

theorem known_or_D {n : String} (hn : n ∈ Nm) :
    (sf.numbers.find n).isSome ∨ n ∈ Nm.filter (fun n => (sf.numbers.find n).isNone) := by
  cases h : sf.numbers.find n
  · right; simp [hn, h]
  · left; rfl

/-- Distinct names of `Nm` have distinct numbers. -/
theorem rel_inj_Nm {fnOff : String → ℕ} : ∀ n ∈ Nm, ∀ m ∈ Nm, (mkNames (V := V) sf off Xs fnOff).rel n = (mkNames (V := V) sf off Xs fnOff).rel m → n = m :=
  fun n hn m _ e => by
    by_contra hne
    exact mkNames_rel_unique (V := V) (Xs := Xs) hok hoff hoffb hD (known_or_D hok hoff hoffb hD hn) (Ne.symm hne) e.symm

/-- No identifier of `Nm` has the number of a comparison. -/
theorem rel_cmp_Nm {fnOff : String → ℕ} (hid : ∀ n ∈ Nm, EF.isIdent n = true) :
    ∀ n ∈ Nm, ∀ op, (mkNames (V := V) sf off Xs fnOff).rel n ≠ (mkNames (V := V) sf off Xs fnOff).cmp op :=
  fun n hn op e =>
    mkNames_rel_unique (V := V) (Xs := Xs) hok hoff hoffb hD (known_or_D hok hoff hoffb hD hn)
      (fun h => ident_ne_cmp (hid n hn) op h.symm) e.symm

end

theorem mem_itemRelNames_name {its : List EF.Item} {it : EF.Item} (h : it ∈ its) :
    it.defName ∈ itemRelNames its := List.mem_append_left _ (List.mem_map_of_mem h)

theorem mem_itemRelNames_clause {its : List EF.Item} {it : EF.Item} (h : it ∈ its) {c : EF.EClause}
    (hc : c ∈ it.clauses) {n : String} (hn : n ∈ EF.clauseNames c) : n ∈ itemRelNames its :=
  List.mem_append_right _ (List.mem_flatMap.2 ⟨it, h, List.mem_flatMap.2 ⟨c, hc, hn⟩⟩)

/-- **C2, the global facts.** For the program `prog` that the compiler gives from the items
    `items` of its lets, loaded into the final state `sf`, and the engine's structure `σC`:
    the names `M` of `mkNames` agree with the loader, `σP` (`unord`) is `σC` with the columns
    of aggregations in program order, `σA` (`extItems`) adds the rows of the dropped lets, the
    comparisons hold as their functions say, the fresh variables below `B` are apart, every
    item of the program refines an item of the lets, and `σA` is `σP` on the names that the
    program's clauses mention. Assumed: the numbers `off` of the names the loader does not
    know fit and have the arities of the dropped lets; the variables fit below the loader's
    wildcards; the events of `σC` are of the loaded relations; its comparisons hold of the
    pairs that `T` says, and the comparison functions say the same. -/
theorem c2_global {S : EnfflashCore.Sem V} {prog : EF.Program} {items : List EF.Item}
    (hord : EF.itemsOrdered items = true) (hnd : (items.map EF.Item.defName).Nodup)
    (hk : EF.refsKept (items.map EF.Item.defName) prog = true)
    (hid : EF.namesIdent items = true) (hid2 : EF.namesIdent prog.items = true)
    (hcore : ∀ {M : EFNames V} {σ : Str S.voc.toSignature} {N0 : List String},
      (∀ it ∈ items, ∀ x ∈ itemNames it, x ∈ N0) → NamesInj M N0 →
      (∀ a0, EF.Item.let_ a0 ∈ items → a0.name ∉ prog.items.map EF.Item.defName → ∀ i, RowsOut M σ i a0) →
      (∀ a0, EF.Item.let_ a0 ∈ items → a0.name ∉ prog.items.map EF.Item.defName → ∀ i, RowsIn M σ i a0) →
      ∀ it' ∈ prog.items, ∃ it ∈ items, ItemRef M σ it it')
    {s0 sf : Load.St} (hok0 : Ok s0) (hstep : Step s0 sf) (hoksf : Ok sf)
    (horders : ∀ n o, sf.orders.find n = some o → (sf.numbers.find n).isSome ∧ EF.isIdent n = true)
    (hcalls : sf.calls.size < 2 ^ 32)
    {off : String → ℕ} (hoff : ∀ s, sf.names.size ≤ off s) (hoffb : ∀ s, off s < 2 ^ 32)
    (hD : ∀ s ∈ (itemRelNames items ++ itemRelNames prog.items).filter (fun n => (sf.numbers.find n).isNone),
      ∀ s', s' ≠ s → off s' ≠ off s)
    (hdk : ∀ a, Dropped (prog.items.map EF.Item.defName) items a → sf.numbers.find a.name = none)
    (harity : ∀ a, Dropped (prog.items.map EF.Item.defName) items a → S.voc.ι (toU32 (off a.name)) = a.params.length)
    {Xs : List String} {fnOff : String → ℕ} (hvs : sf.nvars + Xs.length < sf.fresh)
    (hXs : ∀ it ∈ items, ∀ x ∈ itemNames it, (sf.vars.find x).isSome ∨ x ∈ Xs)
    {B : ℕ} (hB : ∀ k < B, (sf.vars.find (fname k)).isSome ∨ fname k ∈ Xs)
    {σC : Str S.voc.toSignature} (hσC : ∀ i, ∀ ev ∈ σC.D i, ev.e.val < sf.names.size)
    (T : EF.Cmp → V → V → Prop)
    (hTC : ∀ op i ds, (∃ ev ∈ σC.D i, ev.e = (mkNames (V := V) sf off Xs fnOff).cmp op ∧ ev.args = ds) ↔
      ∃ x y, ds = [x, y] ∧ T op x y)
    (hfn : ∀ op x y (v : Val S.voc), T op x y ↔
      Term.eval v (.app ((mkNames (V := V) sf off Xs fnOff).fn (opFn op)) [.const x, .const y]) =
        some ((mkNames (V := V) sf off Xs fnOff).val (EF.domToEf (.int 1))))
    (heq : ∀ x y, T .eq x y ↔ x = y) :
    let M := mkNames (V := V) sf off Xs fnOff
    let kept := prog.items.map EF.Item.defName
    let σP := unord (ordE sf) σC
    let σA := extItems M kept σP items
    Agree M sf ∧ Reord M s0.orders σP σC ∧ σC.τ = σP.τ ∧ FreshOk M B ∧ (∀ ops : List Core.Operator, CmpOk M (namesOf M ops) σA) ∧
      (∀ it' ∈ prog.items, ∃ it ∈ items, ItemRef M σA it it') ∧
      (∀ it' ∈ prog.items, ∀ c ∈ it'.clauses, ∀ i, SameAt M σA σP i (EF.clauseNames c)) ∧
      (∀ r ∈ prog.rules, ∀ i, SameAt M σA σP i (EF.clauseNames r.trigger)) ∧
      (∀ N0 : List String, (∀ x ∈ N0, (sf.vars.find x).isSome ∨ x ∈ Xs) → NamesInj M N0) ∧
      (∀ a0, EF.Item.let_ a0 ∈ items → a0.name ∉ prog.items.map EF.Item.defName →
        ∀ i, RowsOut M σA i a0 ∧ RowsIn M σA i a0) ∧
      (∀ n, (sf.numbers.find n).isSome → sf.orders.find n = none →
        ∀ i (ev : Paper.Event S.voc.toSignature), ev.e = M.rel n → (ev ∈ σC.D i ↔ ev ∈ σA.D i)) ∧
      (∀ n o, (sf.numbers.find n).isSome → sf.orders.find n = some o → ∀ i (ds : List V),
        (∃ ev ∈ σA.D i, ev.e = M.rel n ∧ ev.args = ds) ↔
          ∃ ev ∈ σC.D i, ev.e = M.rel n ∧ ev.args = ordFn (some o) ds) := by
  intro M kept σP σA
  set Nm := itemRelNames items ++ itemRelNames prog.items with hNm
  have hid' : ∀ n ∈ Nm, EF.isIdent n = true := by
    intro n hn
    rcases List.mem_append.1 hn with h | h
    · exact namesIdent_mem hid h
    · exact namesIdent_mem hid2 h
  have hinj := rel_inj_Nm (V := V) (Xs := Xs) (fnOff := fnOff) hoksf hoff hoffb hD
  have hcmpNm := rel_cmp_Nm (V := V) (Xs := Xs) (fnOff := fnOff) hoksf hoff hoffb hD hid'
  have hnb : sf.names.size < 2 ^ 32 := lt_of_le_of_lt (hoff "") (hoffb "")
  have hdropNm : ∀ a, Dropped kept items a → a.name ∈ Nm ∧ a.name ∈ items.map EF.Item.defName :=
    fun a ha => ⟨List.mem_append_left _ (mem_itemRelNames_name ha.1),
      List.mem_map_of_mem (f := EF.Item.defName) ha.1⟩
  have hrelD : ∀ a, Dropped kept items a → M.rel a.name = toU32 (off a.name) := by
    intro a ha; show toU32 (numOfF _ _ _) = _; simp only [numOfF, hdk a ha]
  have hspec : ExtSpec (M := M) kept σP σA items := by
    refine extItems_spec kept (items.map EF.Item.defName) Nm hinj hcmpNm
      (fun n hn => List.mem_append_left _ (List.mem_append_left _ hn)) items [] σP hord hnd
      (fun it hit => ⟨List.mem_map_of_mem hit, by simp⟩)
      (fun it hit c hc n hn => List.mem_append_left _ (mem_itemRelNames_clause hit hc hn))
      (fun a ha => by rw [hrelD a ha]; exact harity a ha) ?_
    intro a ha i ev hev he
    obtain ⟨ev', hev', he', -⟩ := hev
    have h1 := hσC i ev' hev'
    rw [he', he, hrelD a ha, toU32_val (hoffb _)] at h1
    have := hoff a.name; omega
  have hco : ∀ op, sf.orders.find (Load.cmpName op) = none := by
    intro op
    cases ho : sf.orders.find (Load.cmpName op) with
    | none => rfl
    | some o => exact absurd rfl (ident_ne_cmp (horders _ o ho).2 op)
  have hordE : ∀ n o, sf.orders.find n = some o → (sf.numbers.find n).isSome := fun n o h => (horders n o h).1
  have hcmpE : ∀ op, ordE sf (M.cmp op) = none := ordE_cmp (V := V) hoksf hoff hoffb hordE hco
  have hso : sf.orders = s0.orders := (hstep hok0).2.2
  refine ⟨mkNames_agree (V := V) hoksf hnb hvs hcalls (fun op p h => ?_), ?_, rfl, mkNames_fresh (V := V) hoksf hvs hB, ?_, ?_, ?_, ?_,
    fun N0 hN0 => mkNames_namesInj (V := V) hoksf hvs hN0, fun a0 ha hn i => hspec.2.1 a0 ⟨ha, hn⟩ i,
    fun n hsome hno i ev he => ?_, fun n o hsome ho i ds => ?_⟩
  · obtain ⟨q, hq⟩ := h; exact hoksf.cmpNum op q p hq
  · rw [← hso]
    exact unord_reord (ordE_rel (V := V) hoksf hoff hoffb hordE) hcmpE σC
  · intro ops
    exact cmpOk_of M (namesOf_compat M) T
      (fun op i ds => (cmp_events_ext hcmpE hspec (fun a ha => hcmpNm a.name (hdropNm a ha).1) op i ds).trans
        (hTC op i ds)) hfn heq
  · refine hcore (N0 := items.flatMap itemNames) (fun it hit x hx => List.mem_flatMap.2 ⟨it, hit, hx⟩)
      (mkNames_namesInj (V := V) hoksf hvs fun x hx => ?_) (fun a0 ha hn i => (hspec.2.1 a0 ⟨ha, hn⟩ i).1)
      (fun a0 ha hn i => (hspec.2.1 a0 ⟨ha, hn⟩ i).2)
    obtain ⟨it, hit, hx⟩ := List.mem_flatMap.1 hx
    exact hXs it hit x hx
  · intro it' hit' c hc i
    exact sameAt_ext hspec hinj hcmpNm hdropNm
      (fun n hn => ⟨List.mem_append_right _ (mem_itemRelNames_clause hit' hc hn),
        fun ho => refsKept_items hk hit' hc hn ho⟩) i
  · intro r hr i
    refine sameAt_ext' hspec (fun a ha => hcmpNm a.name (hdropNm a ha).1) (fun n hn a ha e => ?_) i
    have hne : n ≠ a.name := fun h => by
      subst h
      exact ha.2 (refsKept_rules hk hr hn (hdropNm a ha).2)
    exact mkNames_rel_unique (V := V) (Xs := Xs) hoksf hoff hoffb hD (known_or_D hoksf hoff hoffb hD (hdropNm a ha).1) hne e
  · have hsame : SameAt M σA σP i [n] := by
      refine sameAt_ext' hspec (fun a ha => hcmpNm a.name (hdropNm a ha).1) (fun n' hn' a ha e => ?_) i
      rw [List.mem_singleton] at hn'; subst hn'
      have hne : a.name ≠ n' := fun h => by rw [← h, hdk a ha] at hsome; cases hsome
      exact mkNames_rel_unique (V := V) (Xs := Xs) (D := []) hoksf hoff hoffb (by simp) (.inl hsome) hne e.symm
    rw [hsame ev (.inl ⟨n, List.mem_singleton_self n, he⟩)]
    have hord : ordE sf ev.e = none := by rw [he, ordE_rel hoksf hoff hoffb hordE n]; exact hno
    show ev ∈ σC.D i ↔ ∃ ev' ∈ σC.D i, ev'.e = ev.e ∧ ev'.args = ordFn (ordE sf ev.e) ev.args
    rw [hord]
    constructor
    · intro h; exact ⟨ev, h, rfl, rfl⟩
    · rintro ⟨ev', hev', h1, h2⟩
      have : ev' = ev := Paper.Event.ext h1 h2
      exact this ▸ hev'
  · have hsame : SameAt M σA σP i [n] := by
      refine sameAt_ext' hspec (fun a ha => hcmpNm a.name (hdropNm a ha).1) (fun n' hn' a ha e => ?_) i
      rw [List.mem_singleton] at hn'; subst hn'
      have hne : a.name ≠ n' := fun h => by rw [← h, hdk a ha] at hsome; cases hsome
      exact mkNames_rel_unique (V := V) (Xs := Xs) (D := []) hoksf hoff hoffb (by simp) (.inl hsome) hne e.symm
    have hord : ordE sf (M.rel n) = some o := by rw [ordE_rel hoksf hoff hoffb hordE n]; exact ho
    constructor
    · rintro ⟨ev, hev, he, rfl⟩
      have hP := (hsame ev (.inl ⟨n, List.mem_singleton_self n, he⟩)).1 hev
      obtain ⟨ev', hev', he', ha'⟩ := hP
      rw [he, hord] at ha'
      exact ⟨ev', hev', he'.trans he, ha'⟩
    · rintro ⟨ev', hev', he', ha'⟩
      have hlen : ds.length = S.voc.ι (M.rel n) := by
        rw [← he', ← ev'.arity, ha']; simp [ordFn]
      refine ⟨⟨M.rel n, ds, hlen⟩, (hsame _ (.inl ⟨n, List.mem_singleton_self n, rfl⟩)).2 ?_, rfl, rfl⟩
      exact ⟨ev', hev', he', by rw [ha']; show _ = ordFn (ordE sf (M.rel n)) ds; rw [hord]⟩

/-- The free variables of an aggregation are the same on both sides: those its trigger's guards
    bind (`aggVars_fv`), recorded in the item, and those of the engine's clause, which its check
    makes the loader's numbers of the same names. -/
theorem agg_fv_eq {S : EnfflashCore.Sem V} {M : EFNames V} {N : Names Efc.TVar V} (hC : Compat M N)
    {sf : Load.St} (hoksf : Ok sf) (hAg : Agree M sf) {t : Efc.Enf.Trigger} {bv0 : List String}
    (hbv0 : EF.aggBodyVars t = some bv0) {φ : UFormula S.voc} (hφ : formula N (EF.triggerFormula t) = some φ)
    {bv : List String} (hset : (bv.all bv0.contains && bv0.all bv.contains) = true)
    {vs : List Nat} (hcols : ColsIs sf bv vs) {ec : enfflash_core.eval.Clause V}
    (hfvE : (Mean.clauseF (clauseBack S ec)).fv = {y | ∃ n ∈ vs, u32 n = some y}) :
    (Mean.clauseF (clauseBack S ec)).fv = φ.fv ∧ ∀ y ∈ φ.fv, y.val < sf.fresh := by
  have hfv := aggVars_fv hC hbv0 hφ
  simp only [Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at hset
  have key : ∀ y, (∃ n ∈ vs, u32 n = some y) ↔ ∃ s ∈ bv0, y = M.var s := by
    intro y
    constructor
    · rintro ⟨n, hn, hy⟩
      obtain ⟨s, hs, hsn⟩ := f2_right hcols n hn
      exact ⟨s, hset.1 s hs, Option.some.inj (hy.symm.trans (hAg.var s n hsn))⟩
    · rintro ⟨s, hs, rfl⟩
      obtain ⟨n, hn, hsn⟩ := f2_left hcols s (hset.2 s hs)
      exact ⟨n, hn, hAg.var s n hsn⟩
  refine ⟨?_, fun y hy => ?_⟩
  · ext y; rw [hfvE, hfv y]; exact key y
  · obtain ⟨s, hs, rfl⟩ := (hfv y).1 hy
    obtain ⟨n, hn, hsn⟩ := f2_left hcols s (hset.2 s hs)
    have := (u32_some (hAg.var s n hsn)).1
    have := hoksf.vars s n hsn; have := hoksf.apart
    omega

end EnfflashVerified
