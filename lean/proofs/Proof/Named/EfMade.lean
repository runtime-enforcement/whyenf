/-
  **A file that the tool accepts, continued**: the numbers, the events and the windows of its program.
-/
import Proof.Named.EfLoaded
import Proof.Named.EfCalls

namespace EnfflashVerified.Gen.Ef.EfProof
open Paper Named Efc.EF.Src Efc.EfLoad Aeneas Aeneas.Std enfflash_core enfflash_core.eval enfflash_core.engine EnfflashCore LoadProof
open Efc (Load.St Core.Arg Core.Atom Core.Filter Core.Clause)

variable {V : Type} [Vals V]

/-! ### Which item an expanded item comes from -/

theorem expand_agg {lets : List (String × FLet)} {d : SrcItem} {p cols op ts gs rs c}
    (h : expandItem lets d = .agg p cols op ts gs rs c) : d = .agg p cols op ts gs rs c := by
  cases d with
  | let_ f => cases f <;> cases h
  | agg => exact h
  | _ => cases h

theorem expand_table {lets : List (String × FLet)} {d : SrcItem} {l p cols w a r} (h : expandItem lets d = .table l p cols w a r) :
    ∃ a' r', d = .table l p cols w a' r' := by
  cases d with
  | let_ f => cases f <;> cases h
  | table => simp only [expandItem, SrcItem.table.injEq] at h; obtain ⟨rfl, rfl, rfl, rfl, -⟩ := h; exact ⟨_, _, rfl⟩
  | _ => cases h

theorem defOf_table {d : SrcItem} {td : Efc.EF.TableDef} (h : defOf d = .ok (some (.table td))) :
    ∃ l p cols w a r, d = .table l p cols w a r ∧ td.lagged = l ∧ td.name = p ∧
      td.window = w.map fun (a, b) => ((a : Int), b.map Int.ofNat) := by
  unfold defOf at h
  split at h
  · cases h; exact ⟨_, _, _, _, _, _, rfl, rfl, rfl, rfl⟩
  · cases h
  · split at h <;> cases h
  · cases h
  · cases h

theorem defOf_agg {d : SrcItem} {it : Efc.EF.Item} {n : String} (h : defOf d = .ok (some it)) (ha : aggName it = some n) :
    ∃ cols op ts gs rs c, d = .agg n cols op ts gs rs c := by
  unfold defOf at h
  split at h
  · cases h; cases ha
  · cases h; cases ha
  · split at h
    · cases h; cases ha; exact ⟨_, _, _, _, _, _, rfl⟩
    · cases h
  · cases h; cases ha; exact ⟨_, _, _, _, _, _, rfl⟩
  · cases h

theorem idxOf_num {l : List String} (hn : l.Nodup) {n : String} {p : ℕ} (h : l[p]? = some n) : l.idxOf n = p := by
  obtain ⟨hp, rfl⟩ := List.getElem?_eq_some_iff.1 h
  exact hn.idxOf_getElem p hp

/-- The names of events, `tp`, `ts` and `_tp` that the program can read. -/
def EvOf (s : Source) (l : Efc.Core.Loaded) (n : String) : Prop := n ∈ eventNames s l

theorem mem_eventNames {s : Source} {l : Efc.Core.Loaded} {n : String} : n ∈ eventNames s l ↔ n ∈ s.events.map (·.1) ∨
    (n = "tp" ∧ l.builtins.1 = true) ∨ (n = "ts" ∧ l.builtins.2.1 = true) ∨ (n = "_tp" ∧ l.builtins.2.2 = true) := by
  unfold eventNames
  cases l.builtins.1 <;> cases l.builtins.2.1 <;> cases l.builtins.2.2 <;> simp [or_assoc]

section
variable {M : Meaning V} {s : Source} {l : Efc.Core.Loaded}

theorem Facts.not_def (F : Facts s l) {n : String} (h : EvOf s l n) : n ∉ s.items.filterMap nameOf := by
  intro hd
  rcases mem_eventNames.1 h with h | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩
  · exact (List.nodup_append.1 F.nodup).2.2 n (List.mem_append_left _ h) n hd rfl
  all_goals exact F.reserved _ (List.mem_append_right _ hd) (by simp)

theorem Facts.known (F : Facts s l) {n : String} (hr : n ∈ allReads s)
    (h : n ∈ s.events.map (·.1) ++ s.items.filterMap nameOf ++ ["tp", "ts", "_tp"]) : Known (EvOf s l) s.items n := by
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with (h | h) | rfl | rfl | rfl
  · exact .inl (mem_eventNames.2 (.inl h))
  · exact .inr h
  · exact .inl (mem_eventNames.2 (.inr (.inl ⟨rfl, F.readTp hr⟩)))
  · exact .inl (mem_eventNames.2 (.inr (.inr (.inl ⟨rfl, F.readTs hr⟩))))
  · exact .inl (mem_eventNames.2 (.inr (.inr (.inr ⟨rfl, F.readOut hr⟩))))

theorem Facts.reads (F : Facts s l) {d : SrcItem} (hd : d ∈ s.items) {n : String} (hn : n ∈ (clausesOf d).flatMap reads) :
    Known (EvOf s l) s.items n := by
  refine F.known (List.mem_flatMap.2 ⟨d, hd, List.mem_append_left _ hn⟩) ?_
  have h := F.declared d hd
  unfold Efc.EfLoad.declared at h
  rw [Bool.and_eq_true] at h
  exact List.contains_iff_mem.1 (List.all_eq_true.1 h.1 n hn)

theorem Facts.rule (F : Facts s l) {cause p ts delay next c φ} (hd : SrcItem.rule cause p ts delay next c φ ∈ s.items) :
    p ∈ s.events.map (·.1) ∧ ∀ n ∈ reads.go φ, Known (EvOf s l) s.items n := by
  have h := F.declared _ hd
  unfold Efc.EfLoad.declared at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  exact ⟨List.contains_iff_mem.1 h.2.1, fun n hn => F.known
    (List.mem_flatMap.2 ⟨_, hd, List.mem_append_right _ hn⟩) (List.contains_iff_mem.1 (h.2.2 n hn))⟩

/-! ### The numbers -/

theorem agree_of (F : Facts s l) {sf : Load.St} (hok : LoadProof.Ok sf) (hn : l.names = sf.names.toList) (hc : l.calls = sf.calls.toList) :
    Agree (efNames (V := V) sf) sf := by
  refine mkNames_agree (V := V) hok (by have := F.names32; rw [hn] at this; simpa using this) (by simpa using hok.apart)
    (by have := F.calls32; rw [hc] at this; simpa using this) ?_
  rintro op p ⟨q, h⟩
  exact hok.cmpNum op q p h

theorem nums_of (F : Facts s l) (hM : M.Ok (sig s)) {sf : Load.St} (hok : LoadProof.Ok sf) (hn : l.names = sf.names.toList)
    (hc : l.calls = sf.calls.toList) : Nums M (efSem M (sig s) l) (efNames (V := V) sf) sf := by
  have hA := agree_of (V := V) F hok hn hc
  refine ⟨hA, hok, fun f i h ds => ?_⟩
  have hv := (u32_some (hA.fn f i h)).1
  have hi : l.calls[i]? = some f := by
    obtain ⟨hlt, heq, -⟩ := Array.findIdx?_eq_some_iff_getElem.1 h
    rw [hc, Array.getElem?_toList, Array.getElem?_eq_getElem hlt]
    simpa using heq
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 (List.all_eq_true.1 (fns_parts F.fns).1 f (List.mem_of_getElem? hi))
  have h1 : (efSem M (sig s) l).ιF ((efNames (V := V) sf).fn f) = M.arity f := by
    show ((l.calls[((efNames (V := V) sf).fn f).val]?).bind _).getD 0 = _
    rw [hv, hi, sigArity_ok hM ha]; simp [ha]
  have h2 : l.calls.getD ((efNames (V := V) sf).fn f).val "" = f := by rw [hv, List.getD_eq_getElem?_getD, hi]; rfl
  show (toVec _ ds).map (fun a => M.fn (l.calls.getD ((efNames (V := V) sf).fn f).val "") (List.ofFn a)) = _
  rw [Gen.toVec_map, Gen.toVec_map, h1, h2]

theorem Facts.ev_row (F : Facts s l) {sf : Load.St} (hok : LoadProof.Ok sf) (hn : l.names = sf.names.toList) {n : String} {p : ℕ}
    (h : EvOf s l n) (hp : sf.numbers.find n = some p) : ∃ w b, l.rels[p]? = some (.rows w b) := by
  have hi : l.names.idxOf n = p := idxOf_num F.apart (by rw [hn, Array.getElem?_toList]; exact hok.numName n p hp)
  have h := F.events n h
  unfold eventOk at h
  rw [hi, Bool.and_eq_true] at h
  obtain ⟨h, -⟩ := h
  split at h
  · rename_i w b h'; exact ⟨w, b, h'⟩
  · cases h

theorem Facts.cmp_row (F : Facts s l) {sf : Load.St} (hok : LoadProof.Ok sf) (hn : l.names = sf.names.toList) {op : Efc.EF.Cmp} {p : ℕ}
    (h : CmpIs sf op p) : ∃ f, l.rels[p]? = some (.check f) ∧ l.tests[f]? = some op := by
  obtain ⟨q, h⟩ := h
  have hp := hok.cmpNum op q p h
  have hi : l.names.idxOf (Efc.Load.cmpName op) = p :=
    idxOf_num F.apart (by rw [hn, Array.getElem?_toList]; exact hok.numName _ p hp)
  have h := F.cmps op
  unfold cmpOk at h
  rw [hi] at h
  split at h
  · rename_i f h'
    refine ⟨f, h', ?_⟩
    cases ht : l.tests[f]? with
    | none => rw [ht] at h; cases h
    | some o => rw [ht] at h; cases o <;> cases op <;> first | rfl | exact absurd h (by decide)
  · cases h

/-! ### The windows -/

theorem mapM_some {α β : Type} {f : α → Option β} : ∀ {L : List α} {r : List β}, L.mapM f = some r →
    List.Forall₂ (fun a b => f a = some b) L r
  | [], r, h => by cases h; exact .nil
  | a :: L, r, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨b, hb, bs, hbs, rfl⟩ := h
    exact .cons hb (mapM_some hbs)

theorem window_of {sf : Load.St} {pg : Efc.EF.Program} (F : Facts s l) (hC : Converted s pg) (hok : LoadProof.Ok sf)
    (hA : Agree (efNames (V := V) sf) sf) (hw : l.windows = pg.items.flatMap (winEntries sf)) {ws : List (U32 × U64 × Option U64)}
    (hws : l.windows.mapM liftWindow = some ws) {n : String} {p : ℕ} (hp : sf.numbers.find n = some p) {cols w a r}
    (hd : SrcItem.table false n cols w a r ∈ s.items) : winOf ws ((efNames (V := V) sf).rel n) = winE w := by
  have hq := hA.rel n p hp
  have hf2 := mapM_some hws
  -- the entries for `p`
  have h1 : ∀ x ∈ l.windows, x.1 = p → ∃ a b, w = some (a, b) ∧ x = (p, a, b) := by
    intro x hx hxp
    rw [hw] at hx
    obtain ⟨it, hit, hx⟩ := List.mem_flatMap.1 hx
    obtain ⟨d1, hd1, hdi⟩ := hC.mem_def hit
    cases it with
    | table td =>
      obtain ⟨l1, p1, cols1, w1, a1, r1, rfl, e1, e2, e3⟩ := defOf_table hdi
      obtain ⟨lets, d0, -, hd0, he⟩ := expand_mem hd1
      obtain ⟨a2, r2, rfl⟩ := expand_table he.symm
      simp only [winEntries] at hx
      split at hx
      · cases hx
      split at hx
      · rename_i a3 b3 p3 hw3 hp3
        rw [List.mem_singleton] at hx
        subst hx
        dsimp only at hxp
        subst hxp
        have hnn : n = p1 := by
          have h1 := hok.numName _ _ hp
          have h2 := hok.numName _ _ hp3
          rw [h1] at h2; rw [← e2]; exact Option.some.inj h2
        subst hnn
        have := names_inj (List.nodup_append.1 F.nodup).2.1 hd hd0 rfl rfl
        simp only [SrcItem.table.injEq] at this
        obtain ⟨-, -, -, rfl, -⟩ := this
        rw [e3] at hw3
        cases w with
        | none => cases hw3
        | some ab =>
          obtain ⟨a4, b4⟩ := ab
          simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hw3
          obtain ⟨rfl, rfl⟩ := hw3
          refine ⟨a4, b4, rfl, ?_⟩
          cases b4 <;> simp
      · cases hx
    | _ => simp [winEntries] at hx
  have h2 : ∀ a b, w = some (a, b) → (p, a, b) ∈ l.windows := by
    rintro a b rfl
    obtain ⟨lets, hm⟩ := mem_expand hd
    have hit := hC.def_mem hm rfl
    rw [hw]
    refine List.mem_flatMap.2 ⟨_, hit, ?_⟩
    simp only [winEntries, hp, Bool.false_eq_true, if_false, Option.map_some, List.mem_singleton, Prod.mk.injEq, Int.toNat_natCast,
      true_and]
    cases b <;> simp
  unfold winOf
  cases hfd : ws.find? (·.1 == (efNames (V := V) sf).rel n) with
  | none =>
    simp only
    cases w with
    | none => rfl
    | some ab =>
      obtain ⟨a, b⟩ := ab
      obtain ⟨w', hw', hl⟩ := forall₂_mem_left hf2 (h2 a b rfl)
      simp only [liftWindow, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hl
      obtain ⟨q', hq', _, -, _, -, rfl⟩ := hl
      rw [hq] at hq'; cases hq'
      have := List.find?_eq_none.1 hfd _ hw'
      simp at this
  | some w' =>
    simp only
    have hm := List.mem_of_find?_eq_some hfd
    have he : w'.1 = (efNames (V := V) sf).rel n := by simpa using List.find?_some hfd
    obtain ⟨⟨p', a', b'⟩, hx, hl⟩ := forall₂_mem_right hf2 hm
    simp only [liftWindow, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hl
    obtain ⟨q', hq', x1, hx1, x2, hx2, rfl⟩ := hl
    dsimp only at he
    subst he
    obtain ⟨a, b, rfl, he⟩ := h1 _ hx ((u32_some hq').1.symm.trans (u32_some hq).1)
    cases he
    simp only [winE, Prod.mk.injEq]
    refine ⟨u64_some hx1, ?_⟩
    cases b' with
    | none => simp only [liftOpt, Option.some.injEq] at hx2; subst hx2; rfl
    | some b =>
      simp only [liftOpt, Option.map_eq_map, Option.map_eq_some_iff] at hx2
      obtain ⟨y, hy, rfl⟩ := hx2
      simp only [u64_some hy]

/-- **What the loader made of the items** of a file that the tool accepts. -/
theorem made_of {T : Type} (hM : M.Ok (sig s)) (h : Checked s l) {table : ℕ → table.Table V T} {prog : engine.Program V}
    {kinds : List (eval.Relation V T)} {ws : List (U32 × U64 × Option U64)} (hp : liftProgram l.prog = some prog)
    (hk : liftRels table l.rels = some kinds) (hws : l.windows.mapM liftWindow = some ws) :
    ∃ s0 sf pg, Made M (efSem M (sig s) l) (efNames (V := V) sf) (EvOf s l) s.items s0 sf l table prog kinds ws ∧ Converted s pg ∧ Step s0 sf ∧
      SecsOf s0 sf l.prog.excuses pg.rules.toArray pg.sections.flatten l.prog.sections ∧ l.prog.excuses[0]? = some [] ∧
      (∀ i < pg.rules.length, i ∈ pg.sections.flatten.flatMap (·.2)) ∧ l.names = sf.names.toList := by
  have F := h.facts
  obtain ⟨pg, hcv, hld⟩ := h.load
  have hC := converted hcv
  obtain ⟨s0, sf, ok0, hst, hok, hrels, hd1, hd2, hord, hagg, htop, hsecs, hex, hin, hwin, hgo⟩ := load_full hld
  obtain ⟨hn, hc, -⟩ := loadGo_out hgo
  have hN := nums_of F hM hok hn hc
  have hnd := (List.nodup_append.1 F.nodup).2.1
  refine ⟨s0, sf, pg, ⟨hN, ok0, F.hok, efAgg F.fns (LoadNums.nums_load hld), hp, hk, hrels, hnd, F.order, fun n hn => F.not_def hn,
    fun d hd n hn => F.reads hd hn, fun d hd it hi => hd2 it (hC.def_mem hd hi), fun d hd a ha => hagg a (hC.def_mem hd ha),
    fun d hd a ha => htop a (hC.def_mem hd ha), fun d hd => ?_, fun n o ho => ?_, fun f g op hf hg X => ?_,
    fun p cols w a r hd => ?_, fun df hdf => ?_, fun n p he hp => F.ev_row hok hn he hp, fun op p hc => ?_,
    fun op p f g hc hf hg a b => ?_, fun p cols a r hd => ?_⟩, hC, hst, hsecs, hex, hin, hn⟩
  · obtain ⟨ds, h1, -⟩ := hC.items
    obtain ⟨x, -, hx⟩ := forall₂_mem_left h1 hd
    exact ⟨x, hx⟩
  · obtain ⟨it, hit, ha⟩ := hord n o ho
    obtain ⟨d, hd, hdi⟩ := hC.mem_def hit
    obtain ⟨cols, op, ts, gs, rs, c, rfl⟩ := defOf_agg hdi ha
    obtain ⟨lets, d0, -, hd0, he⟩ := expand_mem hd
    exact ⟨_, _, _, _, _, _, expand_agg he.symm ▸ hd0⟩
  · have e : l.operators[g.val]? = some op := by rw [(u32_some hg).1, hf]
    revert X
    show ∀ X : Multiset (Fin (opArity l l.operators[g.val]?).1 → V),
      opMeaning l (Gen.OnLoaded.interpOf M l) l.operators[g.val]? X = M.agg op (opArity l l.operators[g.val]?).1 _ X
    rw [e]
    exact fun X => Gen.OnLoaded.opMeaning_interp M l op X
  · obtain ⟨lets, hm⟩ := mem_expand hd
    have hit := hC.def_mem hm rfl
    have : ∃ p', sf.numbers.find p = some p' := by
      rcases hd2 _ hit with ⟨df, -, h⟩ | h
      · exact ⟨_, defOf_num h⟩
      · simp [FilterOf] at h
    obtain ⟨p', hp'⟩ := this
    exact window_of F hC hok hN.agree hwin hws hp' hd
  · obtain ⟨it, hit, h⟩ := hd1 df hdf
    obtain ⟨d, hd, hdi⟩ := hC.mem_def hit
    obtain ⟨lets, d0, -, hd0, rfl⟩ := expand_mem hd
    exact ⟨it.defName, List.mem_filterMap.2 ⟨d0, hd0, by rw [← nameOf_expand lets, defOf_name hdi]⟩, defOf_num h⟩
  · obtain ⟨f, h1, -⟩ := F.cmp_row hok hn hc; exact ⟨f, h1⟩
  · obtain ⟨f', h1, h2⟩ := F.cmp_row hok hn hc
    rw [hf] at h1; cases h1
    show (∃ op', l.tests[g.val]? = some op' ∧ ∃ x y, [a, b] = [x, y] ∧ _) ↔ _
    rw [(u32_some hg).1, h2]
    constructor
    · rintro ⟨op', h, x, y, he, h3⟩; cases h; cases he; exact h3
    · intro h; exact ⟨op, rfl, a, b, rfl, h⟩
  · obtain ⟨it, hit, h⟩ := hd1 _ hd
    obtain ⟨d, hdm, hdi⟩ := hC.mem_def hit
    cases it with
    | table td =>
      obtain ⟨l1, p1, cols1, w1, a1, r1, rfl, e1, e2, e3⟩ := defOf_table hdi
      obtain ⟨lets, d0, -, hd0, he⟩ := expand_mem hdm
      obtain ⟨a2, r2, rfl⟩ := expand_table he.symm
      have hf := defOf_num h
      cases l1 with
      | true => simp [DefOf, e1] at h
      | false => exact ⟨p1, cols1, w1, a2, r2, hd0, by simpa [Efc.EF.Item.defName, e2, Efc.Check.defName] using hf⟩
    | _ => simp [DefOf] at h

end

end EnfflashVerified.Gen.Ef.EfProof
