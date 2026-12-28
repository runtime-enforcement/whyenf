/-
  Compression needs the rows of only the lets it drops (`compile_ref_dropped`): each step drops
  the let it inlines (`step_drops`, with distinct names), and reordering keeps all items.
-/
import Proof.Compiler.Same
import Proof.Compiler.CompileRef
namespace EnfflashVerified
open Draft (Vocabulary Program Item Clause Interpretation Tables REv Eval Interp rows window Col Sign SecKind DKind Term Atom Filter Val EGuard EGuards GArg Label Formula Str
  WorkingSet evalList? Enforcer DB DBOf InDB shown Event repeatUntilUnchanged)
open EnfflashVerified.EfNew (Trace Seq runA proLoop proRange iter)
open Efc

/-- The names of the items of a program. -/
def pnames (p : EF.Program) : List String := p.items.map EF.Item.defName

theorem mapItem_name {f : EF.EClause → Except String EF.EClause} {drop : String} {it it' : EF.Item}
    (h : EF.mapItem f drop it = .ok (some it')) :
    it'.defName = it.defName ∧ ∀ d, it = .let_ d → d.name ≠ drop := by
  cases it with
  | let_ d =>
    simp only [EF.mapItem] at h
    split at h
    · simp [pure, Except.pure] at h
    rename_i hne
    obtain ⟨c, -, h⟩ := bind_ok' h
    simp only [pure, Except.pure, Except.ok.injEq, Option.some.injEq] at h; subst h
    refine ⟨rfl, fun d' hd' => ?_⟩
    cases hd'; simpa using hne
  | table d =>
    simp only [EF.mapItem] at h
    obtain ⟨td, h1, h⟩ := bind_ok' h
    simp only [pure, Except.pure, Except.ok.injEq, Option.some.injEq] at h; subst h
    simp only [EF.mapTable] at h1
    obtain ⟨_, -, h1⟩ := bind_ok' h1
    obtain ⟨_, -, h1⟩ := bind_ok' h1
    simp only [pure, Except.pure, Except.ok.injEq] at h1; subst h1
    exact ⟨rfl, fun _ h => by cases h⟩
  | agg d =>
    simp only [EF.mapItem] at h
    obtain ⟨c, -, h⟩ := bind_ok' h
    simp only [pure, Except.pure, Except.ok.injEq, Option.some.injEq] at h; subst h
    exact ⟨rfl, fun _ h => by cases h⟩
  | top d =>
    simp only [EF.mapItem] at h
    obtain ⟨c, -, h⟩ := bind_ok' h
    simp only [pure, Except.pure, Except.ok.injEq, Option.some.injEq] at h; subst h
    exact ⟨rfl, fun _ h => by cases h⟩

theorem mapItems_names {f : EF.EClause → Except String EF.EClause} {drop : String} :
    ∀ {its its' : List EF.Item}, EF.mapItems f drop its = .ok its' →
      (its'.map EF.Item.defName).Sublist (its.map EF.Item.defName) ∧
      ∀ it' ∈ its', ∃ it ∈ its, EF.mapItem f drop it = .ok (some it') ∧ ∀ d, it = .let_ d → d.name ≠ drop
  | [], its', h => by
    simp only [EF.mapItems, pure, Except.pure, Except.ok.injEq] at h; subst h; simp
  | it :: its, its', h => by
    simp only [EF.mapItems] at h
    obtain ⟨o, h1, h⟩ := bind_ok' h
    obtain ⟨rest, h2, h⟩ := bind_ok' h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    obtain ⟨hs, hm⟩ := mapItems_names h2
    cases o with
    | none =>
      refine ⟨hs.cons _, fun it' hit' => ?_⟩
      obtain ⟨x, hx, hx'⟩ := hm it' hit'
      exact ⟨x, .tail _ hx, hx'⟩
    | some i0 =>
      obtain ⟨hn, hd⟩ := mapItem_name h1
      refine ⟨by simpa [hn] using hs.cons₂ it.defName, fun it' hit' => ?_⟩
      rcases List.mem_cons.1 hit' with rfl | hit'
      · exact ⟨it, .head _, h1, hd⟩
      · obtain ⟨x, hx, hx'⟩ := hm it' hit'
        exact ⟨x, .tail _ hx, hx'⟩

theorem mapClauses_items {p q : EF.Program} {f : EF.EClause → Except String EF.EClause} {drop : String}
    (h : EF.mapClauses p f drop = .ok q) : EF.mapItems f drop p.items = .ok q.items := by
  simp only [EF.mapClauses] at h
  obtain ⟨_, _, h⟩ := bind_ok' h
  obtain ⟨_, _, h⟩ := bind_ok' h
  obtain ⟨_, _, h⟩ := bind_ok' h
  obtain ⟨_, _, h⟩ := bind_ok' h
  obtain ⟨rules, hr, h⟩ := bind_ok' h
  obtain ⟨items, hi, h⟩ := bind_ok' h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h; exact hi

/-- **A step drops the let it inlines**, if the names are distinct. -/
theorem step_drops {p q : EF.Program} {a : EF.LetDef} (ha : EF.Item.let_ a ∈ p.items)
    (hnd : (pnames p).Nodup) (h : EF.mapClauses p (EF.inlineInClause a) a.name = .ok q) :
    (pnames q).Sublist (pnames p) ∧ a.name ∉ pnames q := by
  obtain ⟨hs, hm⟩ := mapItems_names (mapClauses_items h)
  refine ⟨hs, fun hn => ?_⟩
  obtain ⟨it', hit', hn'⟩ := List.mem_map.1 hn
  obtain ⟨it, hit, h1, hd⟩ := hm it' hit'
  have hname : it.defName = a.name := (mapItem_name h1).1 ▸ hn'
  -- `it` and `.let_ a` have the same name: they are the same item
  have : it = .let_ a := by
    unfold pnames at hnd
    exact List.inj_on_of_nodup_map hnd hit ha (by rw [hname]; rfl)
  exact hd a this rfl

theorem chain_names : ∀ {p q : EF.Program}, Compressed p q → (pnames p).Nodup →
    (pnames q).Sublist (pnames p)
  | _, _, .refl _, _ => List.Sublist.refl _
  | _, _, .step a ha _ hm hq, hnd => by
    have h1 := (step_drops ha hnd hm).1
    exact (chain_names hq (h1.nodup hnd)).trans h1

variable {V : Type} {S : EnfflashCore.Sem V} {M : EFNames V} {σ : Draft.Str S.voc}

theorem inv_chain_dropped {N0 : List String} (hinj : NamesInj M N0) {p0 q : EF.Program}
    (hrows0 : ∀ a0, EF.Item.let_ a0 ∈ p0.items → a0.name ∉ pnames q → ∀ i, RowsOut M σ i a0)
    (hrowsIn0 : ∀ a0, EF.Item.let_ a0 ∈ p0.items → a0.name ∉ pnames q → ∀ i, RowsIn M σ i a0) :
    ∀ {pk : EF.Program}, Compressed pk q → (pnames pk).Nodup → Inv M σ N0 p0 pk → Inv M σ N0 p0 q
  | _, .refl _, _, h => h
  | _, .step a ha hs hm hq, hnd, h => by
    obtain ⟨hsub, hna⟩ := step_drops ha hnd hm
    have hnd' := hsub.nodup hnd
    have hnq : a.name ∉ pnames q := fun hn => hna ((chain_names hq hnd').subset hn)
    exact inv_chain_dropped hinj hrows0 hrowsIn0 hq hnd'
      (inv_step hinj h ha hs hm (fun a0 h0 he => hrows0 a0 h0 (he ▸ hnq))
        (fun a0 h0 he => hrowsIn0 a0 h0 (he ▸ hnq)))

/-- **Compression refines**, if the rows of each let that it drops come from its clause. -/
theorem compress_ref_dropped {p q : EF.Program} (h : EF.compressAliasLets p = .ok q)
    (hnd : (pnames p).Nodup) {N0 : List String}
    (hN : ∀ it ∈ p.items, ∀ x ∈ itemNames it, x ∈ N0) (hinj : NamesInj M N0)
    (hrows0 : ∀ a0, EF.Item.let_ a0 ∈ p.items → a0.name ∉ pnames q → ∀ i, RowsOut M σ i a0)
    (hrowsIn0 : ∀ a0, EF.Item.let_ a0 ∈ p.items → a0.name ∉ pnames q → ∀ i, RowsIn M σ i a0) :
    ∀ it' ∈ q.items, ∃ it ∈ p.items, ItemRef M σ it it' := fun it' hit' =>
  (inv_chain_dropped hinj hrows0 hrowsIn0 (compress_chain h) hnd
    (fun it hit => ⟨⟨it, hit, itemRef_refl it⟩, hN it hit⟩) it' hit').1

theorem mapItems_keep {f : EF.EClause → Except String EF.EClause} {drop : String} :
    ∀ {its its' : List EF.Item}, drop ∉ its.map EF.Item.defName → EF.mapItems f drop its = .ok its' →
      its'.map EF.Item.defName = its.map EF.Item.defName
  | [], its', _, h => by
    simp only [EF.mapItems, pure, Except.pure, Except.ok.injEq] at h; subst h; rfl
  | it :: its, its', hd, h => by
    simp only [EF.mapItems] at h
    obtain ⟨o, h1, h⟩ := bind_ok' h
    obtain ⟨rest, h2, h⟩ := bind_ok' h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    simp only [List.map_cons, List.mem_cons, not_or] at hd
    have ih := mapItems_keep hd.2 h2
    cases o with
    | some i0 => simp [ih, (mapItem_name h1).1]
    | none =>
      exfalso
      cases it with
      | let_ d =>
        simp only [EF.mapItem] at h1
        split at h1
        · rename_i heq; exact hd.1 (by simpa [EF.Item.defName] using (beq_iff_eq.1 heq).symm)
        · obtain ⟨_, -, h1⟩ := bind_ok' h1; simp [pure, Except.pure] at h1
      | table d =>
        simp only [EF.mapItem] at h1
        obtain ⟨_, -, h1⟩ := bind_ok' h1; simp [pure, Except.pure] at h1
      | agg d =>
        simp only [EF.mapItem] at h1
        obtain ⟨_, -, h1⟩ := bind_ok' h1; simp [pure, Except.pure] at h1
      | top d =>
        simp only [EF.mapItem] at h1
        obtain ⟨_, -, h1⟩ := bind_ok' h1; simp [pure, Except.pure] at h1

/-- **`mapItems` keeps the name of every item that is not a let.** -/
theorem mapItems_nonlet {f : EF.EClause → Except String EF.EClause} {drop : String} :
    ∀ {its its' : List EF.Item}, EF.mapItems f drop its = .ok its' →
      ∀ it ∈ its, (∀ d, it ≠ .let_ d) → it.defName ∈ its'.map EF.Item.defName
  | [], _, _, it, hit, _ => by cases hit
  | it :: its, its', h, it0, hit0, hnl => by
    simp only [EF.mapItems] at h
    obtain ⟨o, h1, h⟩ := bind_ok' h
    obtain ⟨rest, h2, h⟩ := bind_ok' h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    rcases List.mem_cons.1 hit0 with rfl | hit0
    · cases o with
      | some i0 => exact List.mem_cons.2 (.inl (mapItem_name h1).1.symm)
      | none =>
        exfalso
        cases it0 with
        | let_ d => exact hnl d rfl
        | table d =>
          simp only [EF.mapItem] at h1
          obtain ⟨_, -, h1⟩ := bind_ok' h1; simp [pure, Except.pure] at h1
        | agg d =>
          simp only [EF.mapItem] at h1
          obtain ⟨_, -, h1⟩ := bind_ok' h1; simp [pure, Except.pure] at h1
        | top d =>
          simp only [EF.mapItem] at h1
          obtain ⟨_, -, h1⟩ := bind_ok' h1; simp [pure, Except.pure] at h1
    · have := mapItems_nonlet h2 it0 hit0 hnl
      cases o with
      | some i0 => exact List.mem_cons_of_mem _ this
      | none => exact this

theorem chain_nonlet : ∀ {p q : EF.Program}, Compressed p q →
    ∀ n ∈ pnames p, (∀ it ∈ p.items, it.defName = n → ∀ d, it ≠ .let_ d) → n ∈ pnames q
  | _, _, .refl _, n, hn, _ => hn
  | _, _, .step a ha _ hm hq, n, hn, hnl => by
    have hi := mapClauses_items hm
    obtain ⟨it, hit, rfl⟩ := List.mem_map.1 hn
    have h1 := mapItems_nonlet hi it hit (hnl it hit rfl)
    refine chain_nonlet hq _ h1 fun it' hit' he d hd => ?_
    obtain ⟨-, hm'⟩ := mapItems_names hi
    obtain ⟨it0, hit0, hmi, -⟩ := hm' it' hit'
    subst hd
    cases it0 with
    | let_ d0 =>
      have := (mapItem_name hmi).1
      exact (hnl _ hit0 (by rw [← this]; exact he)) d0 rfl
    | table d0 =>
      simp only [EF.mapItem] at hmi
      obtain ⟨_, -, hmi⟩ := bind_ok' hmi; simp [pure, Except.pure] at hmi
    | agg d0 =>
      simp only [EF.mapItem] at hmi
      obtain ⟨_, -, hmi⟩ := bind_ok' hmi; simp [pure, Except.pure] at hmi
    | top d0 =>
      simp only [EF.mapItem] at hmi
      obtain ⟨_, -, hmi⟩ := bind_ok' hmi; simp [pure, Except.pure] at hmi

theorem reorder_names {p : EF.Program} (h : "" ∉ pnames p) : pnames (EF.reorderProgram p) = pnames p := by
  unfold EF.reorderProgram
  split
  · rename_i q hq; exact mapItems_keep h (mapClauses_items hq)
  · rfl

/-- **The items of a compiled program refine those of `compileLets`**, if the rows of each let
    that compression drops (no item of the program has its name) come from its clause. -/
theorem compile_ref_dropped {sg : Efc.Sig} {py : Option String} {tnf : Efc.Enf.TNFormula}
    {prog : EF.Program} (h : EF.compile sg py tnf = .ok prog) :
    ∃ mh en lets items, EF.compileLets sg tnf.letMap mh en lets 0 = .ok items ∧
      EF.itemsOrdered items = true ∧ (items.map EF.Item.defName).Nodup ∧
      EF.refsKept (items.map EF.Item.defName) prog = true ∧
      EF.namesIdent items = true ∧ EF.namesIdent prog.items = true ∧
      (∀ n ∈ prog.items.map EF.Item.defName, n ∈ items.map EF.Item.defName) ∧
      (∃ pc known, EF.compileStages sg tnf = .ok (items, pc, known)) ∧
      (∀ it ∈ items, (∀ d, it ≠ .let_ d) → it.defName ∈ prog.items.map EF.Item.defName) ∧
      (prog.items.map EF.Item.defName).Nodup ∧
      ∀ {M : EFNames V} {σ : Draft.Str S.voc} {N0 : List String}, (∀ it ∈ items, ∀ x ∈ itemNames it, x ∈ N0) → NamesInj M N0 →
      (∀ a0, EF.Item.let_ a0 ∈ items → a0.name ∉ prog.items.map EF.Item.defName → ∀ i, RowsOut M σ i a0) →
      (∀ a0, EF.Item.let_ a0 ∈ items → a0.name ∉ prog.items.map EF.Item.defName → ∀ i, RowsIn M σ i a0) →
      ∀ it' ∈ prog.items, ∃ it ∈ items, ItemRef M σ it it' := by
  obtain ⟨mh, en, lets, items, hitems, hord, hnd, hne, hid, hst, p0, q, hp0, hq, hprog, hrules, hk, hid2⟩ :=
    compile_items h
  have hk' : EF.refsKept (items.map EF.Item.defName) prog = true := by
    unfold EF.refsKept at hk ⊢; rw [hprog, hrules]; exact hk
  subst hp0
  have hsub : (pnames q).Sublist (pnames p0) := chain_names (compress_chain hq) hnd
  have hnq : pnames q = prog.items.map EF.Item.defName := by
    rw [hprog]; exact (reorder_names fun h => hne (hsub.subset h)).symm
  refine ⟨mh, en, lets, p0.items, hitems, hord, hnd, hk', hid, by rw [hprog]; exact hid2,
    fun n hn => hsub.subset (hnq ▸ hn), hst, fun it hit hnl => ?_, hnq ▸ hsub.nodup hnd, @fun M σ N0 hN hinj hrows hrowsIn it' hit' => ?_⟩
  · rw [← hnq]
    refine chain_nonlet (compress_chain hq) _ (List.mem_map_of_mem (f := EF.Item.defName) hit) fun it' hit' he d hd => ?_
    have := List.inj_on_of_nodup_map hnd hit' hit he
    subst this; exact hnl d hd
  rw [hprog] at hit'
  obtain ⟨itq, hitq, h2⟩ := reorder_ref (M := M) (σ := σ) q it' hit'
  obtain ⟨it, hit, h1⟩ := compress_ref_dropped hq hnd hN hinj
    (fun a0 ha hn => hrows a0 ha (hnq ▸ hn)) (fun a0 ha hn => hrowsIn a0 ha (hnq ▸ hn)) itq hitq
  exact ⟨it, hit, h1.trans h2⟩

end EnfflashVerified
