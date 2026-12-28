import Proof.New.Checks.OneArity
import Proof.New.Checks.Widths

/-!
  **Check 13 of `Fragment.checks`, all its claims** (`arity_ok`). It holds if the lets of the front end (`F`) and the compiler's items
  agree (`frt`), and an obligation is declared with as many columns as its let has (`obl`).
-/
namespace EnfflashVerified.Checks
open Efc Efc.Load LoadProof
open Efc.EF (reservedName)

/-- The premises. `N`: the names that are neither events of the program nor its own. -/
structure Facts (sg : Efc.Sig) (f0 : TyFormula) (sf : St) (l : Core.Loaded) (pg : EF.Program) (tnf' : Enf.TNFormula)
    (F : List (String × ℕ)) (items : List EF.Item) (N : String → Prop) : Prop where
  ho : LoadProof.Ok sf
  go : (loadGo pg).run {} = .ok (l, sf)
  rels : l.rels = sf.rels.toList
  stages : ∃ pc known, EF.compileStages sg tnf' = .ok (items, pc, known)
  nodup : (items.map EF.Item.defName).Nodup
  cols : SameCols items pg.items
  tabs : ∀ t ∈ pg.tables, ∃ it ∈ items, t.name = it.defName ∧ t.columns.length = itemAr it
  tabNames : ∀ t ∈ pg.tables, ∃ d, EF.Item.table d ∈ items ∧ d.name = t.name
  kept : ∀ it ∈ pg.items, (sf.numbers.find it.defName).isSome
  frt : ∀ c ∈ F, ∀ it ∈ items, it.defName = c.1 → itemAr it = c.2
  one : ∀ c ∈ F, ∀ d ∈ F, c.1 = d.1 → c.2 = d.2
  has : ∀ c ∈ F, (sf.numbers.find c.1).isSome ∨ c.1 ∈ StaticCheck.relD sf sg tnf' pg f0
  itemN : ∀ it ∈ items, N it.defName
  frontN : ∀ c ∈ F, N c.1
  plain : ∀ n, N n → (∀ e ∈ pg.eventDecls, e.name ≠ n) ∧ n ∉ ["tp", "ts", "_tp"] ∧ (∀ op, n ≠ cmpName op) ∧ reservedName n = false
  tabKept : ∀ it ∈ items, (∀ a, it ≠ .let_ a) → it.defName ∈ pg.items.map EF.Item.defName
  lets : ∀ x ∈ tnf'.letNames, ∃ it ∈ items, it.defName = x
  res : ∀ p, p = "Cau_" ∨ p = "Sup_" → ∀ x, reservedName (p ++ x) = true
  obl : ∀ e ∈ pg.eventDecls, ∀ x ∈ tnf'.letNames, ∀ p, p = "Cau_" ∨ p = "Sup_" → e.name = p ++ x →
    ∀ it ∈ items, it.defName = x → e.types.length = itemAr it
  size : sf.names.size + (StaticCheck.relD sf sg tnf' pg f0).length < 4294967296

/-- The dropped lets, by names (`Arity.droppedClaimsD`). -/
def dropped (pg : EF.Program) (items : List EF.Item) : List (String × ℕ) := items.filterMap fun
  | .let_ a => if (pg.items.map EF.Item.defName).contains a.name then none else some (a.name, a.params.length)
  | _ => none

theorem lookup_mem {L : List (ℕ × ℕ)} {k a : ℕ} (h : L.lookup k = some a) : (k, a) ∈ L := by
  induction L with
  | nil => cases h
  | cons p L ih =>
    obtain ⟨q, b⟩ := p
    rw [List.lookup_cons] at h
    split at h
    · rename_i e; cases h; rw [beq_iff_eq.1 e]; exact .head _
    · exact .tail _ (ih h)

theorem mem_lookup {L : List (ℕ × ℕ)} {k a : ℕ} (h : (k, a) ∈ L) : ∃ b, L.lookup k = some b := by
  cases e : L.lookup k with
  | some b => exact ⟨b, rfl⟩
  | none =>
    have := List.lookup_eq_none_iff.1 e _ h
    simp at this

theorem functional_lookup {L : List (ℕ × ℕ)} (hf : Arity.functional L = true) {k a : ℕ} (h : (k, a) ∈ L) : L.lookup k = some a := by
  obtain ⟨b, hb⟩ := mem_lookup h
  have := List.all_eq_true.1 (List.all_eq_true.1 hf _ (lookup_mem hb)) _ h
  simp only [bne_self_eq_false, Bool.false_or, beq_iff_eq] at this
  rw [hb, this]

variable {sg : Efc.Sig} {f0 : TyFormula} {sf : St} {l : Core.Loaded} {pg : EF.Program} {tnf' : Enf.TNFormula} {lf : LFormula TVar}
  {F : List (String × ℕ)} {items : List EF.Item} {N : String → Prop}

theorem same_name (H : Facts sg f0 sf l pg tnf' F items N) {i j : EF.Item} (hi : i ∈ items) (hj : j ∈ items) (e : i.defName = j.defName) : i = j :=
  List.inj_on_of_nodup_map H.nodup hi hj e

/-- What the program declares, defines or tests under a name of `N` is an item. -/
theorem src (H : Facts sg f0 sf l pg tnf' F items N) {n : String} (hn : N n) {a : ℕ} (h : SourceAr pg n a) :
    ∃ it ∈ items, it.defName = n ∧ itemAr it = a := by
  obtain ⟨p1, p2, p3, -⟩ := H.plain n hn
  rcases h with ⟨e, he, h, -⟩ | ⟨h, -⟩ | ⟨t, ht, h, h'⟩ | ⟨i, hi, h, h'⟩ | ⟨op, h, -⟩
  · exact absurd h (p1 e he)
  · exact absurd h p2
  · obtain ⟨it, hit, h1, h2⟩ := H.tabs t ht; exact ⟨it, hit, h1 ▸ h, h2 ▸ h'⟩
  · obtain ⟨it, hit, h1, h2⟩ := H.cols i hi; exact ⟨it, hit, h1 ▸ h, h2 ▸ h'⟩
  · exact absurd h (p3 op)

theorem dropped_mem {c : String × ℕ} (hc : c ∈ dropped pg items) :
    ∃ it ∈ items, it.defName = c.1 ∧ itemAr it = c.2 ∧ c.1 ∉ pg.items.map EF.Item.defName := by
  obtain ⟨it, hit, h⟩ := List.mem_filterMap.1 hc
  cases it with
  | let_ a =>
    dsimp only at h
    split at h
    · cases h
    · rename_i hk; cases h; exact ⟨_, hit, rfl, rfl, by simpa using hk⟩
  | _ => cases h

theorem item_has (H : Facts sg f0 sf l pg tnf' F items N) {it : EF.Item} (hit : it ∈ items) :
    (sf.numbers.find it.defName).isSome ∨ it.defName ∈ StaticCheck.relD sf sg tnf' pg f0 := by
  cases e : sf.numbers.find it.defName with
  | some k => exact .inl rfl
  | none =>
    obtain ⟨pc, known, hst⟩ := H.stages
    refine .inr (List.mem_filter.2 ⟨?_, by simp [e]⟩)
    rw [hst]
    refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem hit))))

/-- A dropped let has no number of the loader. -/
theorem dropped_new (H : Facts sg f0 sf l pg tnf' F items N) {a : EF.LetDef} (hit : EF.Item.let_ a ∈ items)
    (hk : a.name ∉ pg.items.map EF.Item.defName) : sf.numbers.find a.name = none := by
  cases e : sf.numbers.find a.name with
  | none => rfl
  | some p =>
    exfalso
    have hn := H.ho.numName _ _ e
    have hlt : p < sf.rels.size := H.ho.names ▸ (Array.getElem?_eq_some_iff.1 hn).1
    obtain ⟨p1, p2, p3, -⟩ := H.plain a.name (H.itemN _ hit)
    rcases widths_load H.go hn (Array.getElem?_eq_getElem hlt) with ⟨e, he, h, -⟩ | ⟨h, -⟩ | ⟨t, ht, h, -⟩ | ⟨i, hi, h, -⟩ | ⟨op, h, -⟩
    · exact p1 e he h
    · exact p2 h
    · obtain ⟨d, hd, h'⟩ := H.tabNames t ht
      have := same_name H hd hit (show d.name = a.name from h'.trans h)
      cases this
    · exact hk (List.mem_map.2 ⟨i, hi, h⟩)
    · exact p3 op h

local notation "ev" => Arity.evNumD sf (StaticCheck.relD sf sg tnf' pg f0)
local notation "B" => Arity.baseClaimsD sg f0 sf l pg tnf' lf (StaticCheck.relD sf sg tnf' pg f0)

/-- The names of the first claims, besides those of the relations. -/
def C0 (F : List (String × ℕ)) (pg : EF.Program) (items : List EF.Item) : List (String × ℕ) := F ++ dropped pg items

theorem c0_N (H : Facts sg f0 sf l pg tnf' F items N) {c : String × ℕ} (hc : c ∈ C0 F pg items) : N c.1 := by
  rcases List.mem_append.1 hc with hc | hc
  · exact H.frontN c hc
  · obtain ⟨it, hit, h, -⟩ := dropped_mem hc; exact h ▸ H.itemN it hit

theorem c0_item (H : Facts sg f0 sf l pg tnf' F items N) {c : String × ℕ} (hc : c ∈ C0 F pg items) {it : EF.Item} (hit : it ∈ items)
    (h : it.defName = c.1) : itemAr it = c.2 := by
  rcases List.mem_append.1 hc with hc | hc
  · exact H.frt c hc it hit h
  · obtain ⟨j, hj, h1, h2, -⟩ := dropped_mem hc
    rw [same_name H hit hj (h.trans h1.symm)]; exact h2

theorem c0_one (H : Facts sg f0 sf l pg tnf' F items N) : ∀ c ∈ C0 F pg items, ∀ d ∈ C0 F pg items, c.1 = d.1 → c.2 = d.2 := by
  intro c hc d hd h
  rcases List.mem_append.1 hc with hc' | hc'
  · rcases List.mem_append.1 hd with hd' | hd'
    · exact H.one c hc' d hd' h
    · obtain ⟨j, hj, h1, h2, -⟩ := dropped_mem hd'
      rw [← h2]; exact (c0_item H hc hj (h1.trans h.symm)).symm
  · obtain ⟨j, hj, h1, h2, -⟩ := dropped_mem hc'
    rw [← h2]; exact c0_item H hd hj (h1.trans h)

theorem c0_has (H : Facts sg f0 sf l pg tnf' F items N) : ∀ c ∈ C0 F pg items, (sf.numbers.find c.1).isSome ∨
    c.1 ∈ StaticCheck.relD sf sg tnf' pg f0 := by
  intro c hc
  rcases List.mem_append.1 hc with hc | hc
  · exact H.has c hc
  · obtain ⟨it, hit, h, -⟩ := dropped_mem hc; exact h ▸ item_has H hit

theorem c0_same (H : Facts sg f0 sf l pg tnf' F items N) : ∀ c ∈ C0 F pg items, ∀ a, SourceAr pg c.1 a → c.2 = a := by
  intro c hc a h
  obtain ⟨it, hit, h1, h2⟩ := src H (c0_N H hc) h
  rw [← h2]; exact (c0_item H hc hit h1).symm

/-- The first claims are those of the relations and of `C0`. -/
theorem base_mem (H : Facts sg f0 sf l pg tnf' F items N)
    (hF : F = lf.lets.map (fun d => (d.name, d.args.length)) ++ frontLets false f0 (sg.usedNames f0)) {p : ℕ × ℕ} :
    p ∈ B ↔ p ∈ Arity.relClaims l ∨ ∃ c ∈ C0 F pg items, p = (ev c.1, c.2) := by
  obtain ⟨pc, known, hst⟩ := H.stages
  have hdr : p ∈ Arity.droppedClaimsD sg sf pg tnf' (StaticCheck.relD sf sg tnf' pg f0) ↔ ∃ c ∈ dropped pg items, p = (ev c.1, c.2) := by
    unfold Arity.droppedClaimsD dropped
    rw [hst]
    dsimp only
    constructor
    · intro h
      obtain ⟨it, hit, h⟩ := List.mem_filterMap.1 h
      cases it with
      | let_ a =>
        dsimp only at h
        split at h
        · cases h
        rename_i hk; cases h
        refine ⟨(a.name, a.params.length), List.mem_filterMap.2 ⟨_, hit, by dsimp only; rw [if_neg hk]⟩, ?_⟩
        have := dropped_new H hit (by simpa using hk)
        simp only [Arity.evNumD, Arity.numOfF, EF.san, this]
      | _ => cases h
    · rintro ⟨c, hc, rfl⟩
      obtain ⟨it, hit, h⟩ := List.mem_filterMap.1 hc
      cases it with
      | let_ a =>
        dsimp only at h
        split at h
        · cases h
        rename_i hk; cases h
        refine List.mem_filterMap.2 ⟨_, hit, ?_⟩
        have := dropped_new H hit (by simpa using hk)
        dsimp only
        rw [if_neg hk]
        simp only [Arity.evNumD, Arity.numOfF, EF.san, this]
      | _ => cases h
  unfold Arity.baseClaimsD
  rw [List.mem_append, List.mem_append, List.mem_append, hdr, hF]
  unfold C0
  constructor
  · rintro (((h | h) | h) | ⟨c, hc, h⟩)
    · exact .inl h
    · obtain ⟨d, hd, rfl⟩ := List.mem_map.1 h
      exact .inr ⟨(d.name, d.args.length), List.mem_append_left _ (List.mem_append_left _ (List.mem_map.2 ⟨d, hd, rfl⟩)), rfl⟩
    · obtain ⟨d, hd, rfl⟩ := List.mem_map.1 h
      exact .inr ⟨d, List.mem_append_left _ (List.mem_append_right _ hd), rfl⟩
    · exact .inr ⟨c, List.mem_append_right _ hc, h⟩
  · rintro (h | ⟨c, hc, rfl⟩)
    · exact .inl (.inl (.inl h))
    · rcases List.mem_append.1 hc with hc | hc
      · rcases List.mem_append.1 hc with hc | hc
        · obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hc; exact .inl (.inl (.inr (List.mem_map.2 ⟨d, hd, rfl⟩)))
        · exact .inl (.inr (List.mem_map.2 ⟨c, hc, rfl⟩))
      · exact .inr ⟨c, hc, rfl⟩

theorem rel_claim (H : Facts sg f0 sf l pg tnf' F items N) {p : ℕ × ℕ} (hp : p ∈ Arity.relClaims l) :
    ∃ r, sf.rels[p.1]? = some r ∧ p.2 = relAr r := by
  obtain ⟨⟨r, i⟩, hx, hc⟩ := List.mem_filterMap.1 hp
  rw [List.mem_zipIdx_iff_getElem?, H.rels, Array.getElem?_toList] at hx
  cases r <;> (cases hc; exact ⟨_, hx, rfl⟩)

theorem num_some {s : String} {p : ℕ} (h : sf.numbers.find s = some p) : ev s = p := by
  simp only [Arity.evNumD, Arity.numOfF, EF.san, h]

/-- **A let of the program has a claim, and each is that of its item.** -/
theorem let_claim (H : Facts sg f0 sf l pg tnf' F items N)
    (hF : F = lf.lets.map (fun d => (d.name, d.args.length)) ++ frontLets false f0 (sg.usedNames f0)) {it : EF.Item} (hit : it ∈ items) :
    (∃ a, (ev it.defName, a) ∈ B) ∧ ∀ a, (ev it.defName, a) ∈ B → a = itemAr it := by
  constructor
  · by_cases hs : (sf.numbers.find it.defName).isSome
    · obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 hs
      have hn := H.ho.numName _ _ hp
      have hlt : p < sf.rels.size := H.ho.names ▸ (Array.getElem?_eq_some_iff.1 hn).1
      refine ⟨relAr sf.rels[p], (base_mem H hF).2 (.inl (List.mem_filterMap.2 ⟨(sf.rels[p], p), ?_, ?_⟩))⟩
      · rw [List.mem_zipIdx_iff_getElem?, H.rels, Array.getElem?_toList]; exact Array.getElem?_eq_getElem hlt
      · rw [num_some hp]; cases sf.rels[p] <;> rfl
    · have hk : it.defName ∉ pg.items.map EF.Item.defName := fun h => by
        obtain ⟨j, hj, e⟩ := List.mem_map.1 h; exact hs (e ▸ H.kept j hj)
      cases it with
      | let_ a =>
        exact ⟨a.params.length, (base_mem H hF).2 (.inr ⟨(a.name, a.params.length),
          List.mem_append_right _ (List.mem_filterMap.2 ⟨_, hit, by dsimp only; rw [if_neg (by simpa [EF.Item.defName] using hk)]⟩), rfl⟩)⟩
      | _ => exact absurd (H.tabKept _ hit (fun _ h => by cases h)) hk
  · intro a ha
    rcases (base_mem H hF).1 ha with h | ⟨c, hc, h⟩
    · obtain ⟨r, h1, h2⟩ := rel_claim H h
      dsimp only at h1 h2
      cases hs : sf.numbers.find it.defName with
      | some p =>
        rw [num_some hs] at h1
        obtain ⟨j, hj, e1, e2⟩ := src H (H.itemN _ hit) (widths_load H.go (H.ho.numName _ _ hs) h1)
        rw [h2, ← e2, same_name H hj hit e1]
      | none =>
        have hlt := H.ho.names ▸ (Array.getElem?_eq_some_iff.1 h1).1
        simp only [Arity.evNumD, Arity.numOfF, EF.san, hs] at hlt; omega
    · simp only [Prod.mk.injEq] at h
      rw [h.2]
      exact (c0_item H hc hit (evNum_inj H.ho (item_has H hit) (c0_has H c hc) h.1)).symm

theorem base_functional (H : Facts sg f0 sf l pg tnf' F items N)
    (hF : F = lf.lets.map (fun d => (d.name, d.args.length)) ++ frontLets false f0 (sg.usedNames f0)) : Arity.functional B = true :=
  functional_of H.ho H.go H.rels (fun _ hp => (base_mem H hF).1 hp) (c0_one H) (c0_same H) (c0_has H)

/-- The obligations' claims, by names. -/
def obls (sg : Efc.Sig) (f0 : TyFormula) (sf : St) (l : Core.Loaded) (pg : EF.Program) (tnf' : Enf.TNFormula) (lf : LFormula TVar) : List (String × ℕ) :=
  let D := StaticCheck.relD sf sg tnf' pg f0
  tnf'.letNames.flatMap fun x => [true, false].filterMap fun b =>
    (List.lookup (Arity.evNumD sf D x) (Arity.baseClaimsD sg f0 sf l pg tnf' lf D)).map fun a => ((if b then "Cau_" else "Sup_") ++ x, a)

theorem obls_mem {c : String × ℕ} : c ∈ obls sg f0 sf l pg tnf' lf ↔
    ∃ x ∈ tnf'.letNames, ∃ b : Bool, ∃ a, List.lookup (ev x) B = some a ∧ c = ((if b then "Cau_" else "Sup_") ++ x, a) := by
  unfold obls
  dsimp only
  simp only [List.mem_flatMap, List.mem_filterMap, Option.map_eq_some_iff, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro ⟨x, hx, b, -, a, h, rfl⟩; exact ⟨x, hx, b, a, h, rfl⟩
  · rintro ⟨x, hx, b, a, h, rfl⟩; exact ⟨x, hx, b, by cases b <;> simp, a, h, rfl⟩

theorem pre (b : Bool) : (if b then "Cau_" else "Sup_") = "Cau_" ∨ (if b then "Cau_" else "Sup_") = "Sup_" := by cases b <;> simp

theorem pre_inj {b b' : Bool} {x x' : String} (h : (if b then "Cau_" else "Sup_") ++ x = (if b' then "Cau_" else "Sup_") ++ x') : x = x' := by
  have := congrArg String.toList h
  cases b <;> cases b' <;> simp [String.toList_append] at this <;> exact String.ext this

/-- **Check 13.** -/
theorem arity_ok (H : Facts sg f0 sf l pg tnf' F items N)
    (hF : F = lf.lets.map (fun d => (d.name, d.args.length)) ++ frontLets false f0 (sg.usedNames f0)) : Arity.ok sg f0 sf l pg tnf' lf = true := by
  have hB := base_functional (lf := lf) H hF
  have oN : ∀ {c}, c ∈ obls sg f0 sf l pg tnf' lf → reservedName c.1 = true := fun hc => by
    obtain ⟨x, -, b, a, -, rfl⟩ := obls_mem.1 hc; exact H.res _ (pre b) x
  have hL : ∀ p, p ∈ Arity.claimsD sg f0 sf l pg tnf' lf (StaticCheck.relD sf sg tnf' pg f0) ↔ p ∈ Arity.relClaims l ∨
      ∃ c ∈ C0 F pg items ++ obls sg f0 sf l pg tnf' lf, p = (ev c.1, c.2) := by
    intro p
    unfold Arity.claimsD
    dsimp only
    rw [List.mem_append, base_mem H hF]
    have : (p ∈ tnf'.letNames.flatMap fun x => [true, false].filterMap fun b => (List.lookup (ev x) B).map fun a =>
        (ev ((if b then "Cau_" else "Sup_") ++ x), a)) ↔ ∃ c ∈ obls sg f0 sf l pg tnf' lf, p = (ev c.1, c.2) := by
      simp only [List.mem_flatMap, List.mem_filterMap, Option.map_eq_some_iff, List.mem_cons, List.not_mem_nil, or_false]
      constructor
      · rintro ⟨x, hx, b, -, a, h, rfl⟩; exact ⟨_, obls_mem.2 ⟨x, hx, b, a, h, rfl⟩, rfl⟩
      · rintro ⟨c, hc, rfl⟩
        obtain ⟨x, hx, b, a, h, rfl⟩ := obls_mem.1 hc
        exact ⟨x, hx, b, by cases b <;> simp, a, h, rfl⟩
    rw [this]
    constructor
    · rintro ((h | ⟨c, hc, h⟩) | ⟨c, hc, h⟩)
      · exact .inl h
      · exact .inr ⟨c, List.mem_append_left _ hc, h⟩
      · exact .inr ⟨c, List.mem_append_right _ hc, h⟩
    · rintro (h | ⟨c, hc, h⟩)
      · exact .inl (.inl h)
      · exact (List.mem_append.1 hc).elim (fun hc => .inl (.inr ⟨c, hc, h⟩)) fun hc => .inr ⟨c, hc, h⟩
  have has : ∀ c ∈ C0 F pg items ++ obls sg f0 sf l pg tnf' lf, (sf.numbers.find c.1).isSome ∨ c.1 ∈ StaticCheck.relD sf sg tnf' pg f0 := by
    intro c hc
    rcases List.mem_append.1 hc with hc | hc
    · exact c0_has H c hc
    · obtain ⟨x, hx, b, a, -, rfl⟩ := obls_mem.1 hc
      cases e : sf.numbers.find ((if b then "Cau_" else "Sup_") ++ x) with
      | some k => exact .inl rfl
      | none =>
        refine .inr (List.mem_filter.2 ⟨List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨x, hx, ?_⟩)), by simp [e]⟩)
        cases b <;> simp [EF.san]
  have hfun : Arity.functional (Arity.claimsD sg f0 sf l pg tnf' lf (StaticCheck.relD sf sg tnf' pg f0)) = true := by
    refine functional_of H.ho H.go H.rels (fun p hp => (hL p).1 hp) ?_ ?_ has
    · intro c hc d hd h
      rcases List.mem_append.1 hc with hc | hc <;> rcases List.mem_append.1 hd with hd | hd
      · exact c0_one H c hc d hd h
      · have := (H.plain _ (c0_N H hc)).2.2.2; rw [h, oN hd] at this; cases this
      · have := (H.plain _ (c0_N H hd)).2.2.2; rw [← h, oN hc] at this; cases this
      · obtain ⟨x, -, b, a, h1, rfl⟩ := obls_mem.1 hc
        obtain ⟨x', -, b', a', h2, rfl⟩ := obls_mem.1 hd
        cases pre_inj h
        rw [h1] at h2; exact Option.some.inj h2
    · intro c hc a h
      rcases List.mem_append.1 hc with hc | hc
      · exact c0_same H c hc a h
      · have hr := oN hc
        obtain ⟨x, hx, b, a1, h1, rfl⟩ := obls_mem.1 hc
        obtain ⟨it, hit, e⟩ := H.lets x hx
        have h2 := (let_claim (lf := lf) H hF hit).2 a1 (by rw [e]; exact lookup_mem h1)
        dsimp only at h hr ⊢
        have no : ∀ j ∈ items, j.defName ≠ (if b then "Cau_" else "Sup_") ++ x := fun j hj e' => by
          have := (H.plain _ (H.itemN j hj)).2.2.2; rw [e', hr] at this; cases this
        rcases h with ⟨e', he', h, h'⟩ | ⟨h, -⟩ | ⟨t, ht, h, h'⟩ | ⟨i, hi, h, h'⟩ | ⟨op, h, -⟩
        · rw [h2, ← h']; exact (H.obl e' he' x hx _ (pre b) h it hit e).symm
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
          rcases h with h | h | h <;> rw [h] at hr <;> exact absurd hr (by decide)
        · obtain ⟨j, hj, h1, -⟩ := H.tabs t ht; exact absurd (h1 ▸ h) (no j hj)
        · obtain ⟨j, hj, h1, -⟩ := H.cols i hi; exact absurd (h1 ▸ h) (no j hj)
        · rw [h] at hr; cases op <;> exact absurd hr (by decide)
  have lt : ∀ s, ev s < 4294967296 := fun s => by
    have := H.size
    unfold Arity.evNumD Arity.numOfF
    split
    · rename_i k hk
      obtain ⟨hlt, -⟩ := Array.getElem?_eq_some_iff.1 (H.ho.numName _ _ hk); omega
    · have := List.idxOf_le_length (a := EF.san s) (l := StaticCheck.relD sf sg tnf' pg f0); dsimp only; omega
  unfold Arity.ok Arity.okD
  dsimp only
  rw [Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨hfun, List.all_eq_true.2 fun p hp => ?_⟩, List.all_eq_true.2 fun x hx => List.all_eq_true.2 fun b _ => ?_⟩
  · rw [decide_eq_true_eq]
    rcases (hL p).1 hp with h | ⟨c, -, rfl⟩
    · obtain ⟨r, h1, -⟩ := rel_claim H h
      have := H.size; have := H.ho.names; have := (Array.getElem?_eq_some_iff.1 h1).1; omega
    · exact lt _
  · obtain ⟨it, hit, e⟩ := H.lets x hx
    obtain ⟨⟨a, ha⟩, -⟩ := let_claim (lf := lf) H hF hit
    rw [e] at ha
    have h1 := functional_lookup hB ha
    have h2 := functional_lookup hfun ((hL _).2 ((base_mem H hF).1 ha |>.imp id fun ⟨c, hc, h⟩ => ⟨c, List.mem_append_left _ hc, h⟩))
    have h3 := functional_lookup hfun ((hL (ev ((if b then "Cau_" else "Sup_") ++ x), a)).2
      (.inr ⟨_, List.mem_append_right _ (obls_mem.2 ⟨x, hx, b, a, h1, rfl⟩), rfl⟩))
    rw [h2, h3]
    simp [lt]

#print axioms arity_ok
end EnfflashVerified.Checks
