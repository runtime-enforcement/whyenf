/-
  Receiving the events of a time-point, fulfilling duties, and the duties that are not
  excused (`enfflash/core/src/engine.rs`).
-/
import EnfflashCore.EngineStart

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace EnfflashCore
open Aeneas Aeneas.Std Result ControlFlow
open enfflash_core enfflash_core.eval enfflash_core.table enfflash_core.engine
open Classical

variable {R V F : Type}

/-- An event with the right number of arguments. -/
def EventOk (G : Setup R V) (x : U32 × R) : Prop := IsEvent G x.1 ∧ (G.cells x.2).length = G.ar x.1

/-- The events of the semantics that a list stands for. -/
def evsOf (cells : R → List V) (l : List (U32 × R)) : Set (U32 × List V) :=
  {x | ∃ y ∈ l, (y.1, cells y.2) = x}

section
variable (K : coll.Key V) (I : coll.Tuple R V) {G : Setup R V}
  (hR : Rowlike I G.cells) (hG : Good G)
include hR hG

theorem receive_one_spec {e : engine.Engine V R} {τ : ℕ} {T : U32 → Set (ℕ × List V)}
    (h : Run G τ T (evSet G.cells e.input.val) e ∅ ∅) (hil : e.input.val.length = G.kinds.length) (x : U32 × R) (hx : EventOk G x) :
    Ret (engine.Engine.receive_one K I e G.prog x.1 x.2) fun e' => SamePlans e e' ∧
      e'.input.val.length = e.input.val.length ∧
      evSet G.cells e'.input.val = evSet G.cells e.input.val ∪ {(x.1, G.cells x.2)} ∧
      Run G τ T (evSet G.cells e'.input.val) e' ∅ ∅ := by
  obtain ⟨p, r⟩ := x
  obtain ⟨hp, hw⟩ := hx
  dsimp only at hp hw ⊢
  obtain ⟨t, ht, hP, hwd⟩ := h.mid.eventTable hp
  unfold engine.Engine.receive_one
  refine rgo (x := UScalar.cast .Usize p) rfl ?_
  refine (index_mut_ret e.input _ (by rw [cast_val, hil]; exact hp.lt)).bind ?_
  rintro ⟨s, back⟩ ⟨hs, hback⟩
  rw [cast_val] at hs hback
  dsimp only at hs hback
  refine rgo (x := r) rfl ?_
  refine rgo (x := (decide (r ∉ s), insert r s)) rfl ?_
  have hmem := mem_evSet hR.inj hs r
  have hI : evSet G.cells (back (insert r s)).val = evSet G.cells e.input.val ∪ {(p, G.cells r)} := by
    rw [hback, evSet_insert hs]
  have hlen : (back (insert r s)).val.length = e.input.val.length := by rw [hback, List.length_set]
  refine rgo_if (fun hn => ?_) (fun hn => ?_)
  · refine (ret_push e.eventful p).bind fun ev hev_ => ?_
    have hrange := inRange_push h.inRange hev_ hp.lt
    have hlist : ∀ x ∈ evSet G.cells (back (insert r s)).val ∪ ∅ ∪ ∅, x.1 ∈ ev.val :=
      listed_add h.listed hev_ fun x hx => by
        rw [hI] at hx; simp only [Set.mem_union, Set.mem_singleton_iff] at hx ⊢; tauto
    refine (table_mut_ret e.rels p ⟨t, ht⟩).bind ?_
    rintro ⟨t₁, back₁⟩ ⟨ht₁, hback₁⟩
    rw [ht] at ht₁
    have ht₁ : t = t₁ := by simpa using ht₁
    subst ht₁
    dsimp only at hback₁
    refine (plain_add K I hR hP r (hw.trans hwd.symm)).bind ?_
    rintro ⟨b, t₂⟩ ⟨hP₂, hw₂, hsame⟩
    dsimp only at hP₂ hw₂ hsame
    have hP₃ : Plain G.cells t₂ (evRows (evSet G.cells e.input.val ∪ {(p, G.cells r)}) ∅ ∅ p) := by
      convert hP₂ using 1
      ext l
      unfold evRows
      simp
    have hE : ∀ q, q ≠ p → evRows (evSet G.cells e.input.val ∪ {(p, G.cells r)}) ∅ ∅ q =
        evRows (evSet G.cells e.input.val) ∅ ∅ q := by
      intro q hq; ext l; unfold evRows
      simp [hq]
    refine rgo_if (fun hb => ?_) (fun hb => ?_)
    · refine (index_ret G.prog.readers _ (by rw [cast_val, hG.readersLen]; exact hp.lt)).bind fun rs hrs => ?_
      rw [cast_val] at hrs
      refine (mark_spec e.dirty rs (by rw [h.mid.dirtyLen]; exact hG.readersOk rs (List.mem_of_getElem? hrs))).bind ?_
      rintro dirty' ⟨hl, hd⟩
      refine ret_ok.2 ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hlen, hI,
        ⟨?_, h.caused, h.suppressed, h.events, h.lens, hlist, hrange⟩⟩
      dsimp only
      rw [hback₁, hI]
      exact h.mid.event hG (fresh_isLocal G τ T) hp ht hw₂ hl (Or.inr ⟨rs, hrs, hd⟩) hP₃ hE
    · have hb : b = false := by simpa using hb
      refine ret_ok.2 ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hlen, hI,
        ⟨?_, h.caused, h.suppressed, h.events, h.lens, hlist, hrange⟩⟩
      dsimp only
      rw [hback₁, hI]
      exact h.mid.event hG (fresh_isLocal G τ T) hp ht hw₂ rfl (Or.inl ⟨hsame hb, rfl⟩) hP₃ hE
  · have hn : r ∈ s := by simpa using hn
    have hCC : evSet G.cells e.input.val ∪ {(p, G.cells r)} = evSet G.cells e.input.val :=
      Set.union_eq_self_of_subset_right (by rintro _ rfl; exact hmem.2 hn)
    refine ret_ok.2 ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hlen, hI,
      ⟨?_, h.caused, h.suppressed, h.events, h.lens, by rw [hI, hCC]; exact h.listed, h.inRange⟩⟩
    dsimp only
    rw [hI, hCC]; exact h.mid

theorem receive_spec {e : engine.Engine V R} {τ : ℕ} {T : U32 → Set (ℕ × List V)}
    (h : Run G τ T (evSet G.cells e.input.val) e ∅ ∅) (hil : e.input.val.length = G.kinds.length) (events : alloc.vec.Vec (U32 × R))
    (hev : ∀ x ∈ events.val, EventOk G x) :
    Ret (engine.Engine.receive K I e G.prog events) fun e' => SamePlans e e' ∧
      e'.input.val.length = e.input.val.length ∧
      evSet G.cells e'.input.val = evSet G.cells e.input.val ∪ evsOf G.cells events.val ∧
      Run G τ T (evSet G.cells e'.input.val) e' ∅ ∅ := by
  unfold engine.Engine.receive engine.Engine.receive_loop
  refine Ret.vec_loop events (fun n (e' : engine.Engine V R) => SamePlans e e' ∧
      e'.input.val.length = e.input.val.length ∧
      evSet G.cells e'.input.val = evSet G.cells e.input.val ∪ evsOf G.cells (events.val.take n) ∧
      Run G τ T (evSet G.cells e'.input.val) e' ∅ ∅) _ ?_ ?_ ?_
  · rintro e₁ i hi ⟨hS, hl, hI, hM⟩
    unfold engine.Engine.receive_loop.body
    simp only [(lt_len _ i).2 hi, if_true]
    refine rgo (index_eq _ i hi) ?_
    refine (receive_one_spec K I hR hG hM (hl.trans hil) events.val[i.val] (hev _ (List.getElem_mem hi))).bind ?_
    rintro e₂ ⟨hS₂, hl₂, hI₂, hM₂⟩
    refine (ret_succ i).bind fun j hj => ret_ok.2 ⟨hj, hS.trans hS₂, hl₂.trans hl, ?_, hM₂⟩
    rw [hI₂, hI, Set.union_assoc]
    congr 1
    ext x
    constructor
    · rintro (⟨y, hy, rfl⟩ | rfl)
      · exact ⟨y, (mem_take_succ hi _).2 (Or.inl hy), rfl⟩
      · exact ⟨_, (mem_take_succ hi _).2 (Or.inr rfl), rfl⟩
    · rintro ⟨y, hy, rfl⟩
      rcases (mem_take_succ hi _).1 hy with hy | rfl
      · exact Or.inl ⟨y, hy, rfl⟩
      · exact Or.inr rfl
  · rintro e₁ i ⟨hS, hl, hI, hM⟩ hi
    unfold engine.Engine.receive_loop.body
    simp only [(lt_len _ i).not.2 hi, if_false]
    rw [List.take_length] at hI
    exact ret_ok.2 ⟨hS, hl, hI, hM⟩
  · refine ⟨.refl e, rfl, ?_, h⟩
    simp [evsOf]

omit hR hG in
/-- The input `D` of the semantics may also have rows that satisfy tests. -/
theorem Run.congrD {τ : ℕ} {T : U32 → Set (ℕ × List V)} {D D' : Set (U32 × List V)}
    {e : engine.Engine V R} {C N : Set (U32 × List V)} (h : Run G τ T D e C N)
    (hD : ∀ p r, IsEvent G p → ((p, r) ∈ D' ↔ (p, r) ∈ D)) : Run G τ T D' e C N := by
  refine ⟨h.mid.congrE fun p hp => ?_, h.caused, h.suppressed, h.events, h.lens, h.listed, h.inRange⟩
  ext r
  show (_ ∧ _) ∨ _ ↔ (_ ∧ _) ∨ _
  rw [hD p r hp]

/-! ### Fulfilling duties -/

/-- The events that the duties in `O` cause or suppress. -/
def duEvents {S : Sem V} (α : Draft.Sign) (O : Set (Ext.Duty S.voc)) : Set (Draft.REv S.voc) :=
  {e | ∃ o ∈ O, o.sign = α ∧ o.event = e}

/-- The duties that obligations stand for. -/
def dutiesOf (G : Setup R V) (l : List (engine.Obligation V R)) : Set (Ext.Duty G.S.voc) :=
  {o | ∃ q ∈ l, dutyOf G q = o}

omit hR hG in
theorem dutiesOf_take (l : List (engine.Obligation V R)) {n : ℕ} (h : n < l.length) :
    dutiesOf G (l.take (n + 1)) = dutiesOf G (l.take n) ∪ {dutyOf G l[n]} := by
  ext o
  constructor
  · rintro ⟨q, hq, rfl⟩
    rcases (mem_take_succ h _).1 hq with hq | rfl
    · exact Or.inl ⟨q, hq, rfl⟩
    · exact Or.inr rfl
  · rintro (⟨q, hq, rfl⟩ | rfl)
    · exact ⟨q, (mem_take_succ h _).2 (Or.inl hq), rfl⟩
    · exact ⟨_, (mem_take_succ h _).2 (Or.inr rfl), rfl⟩

omit hR hG in
theorem duEvents_union {S : Sem V} (α : Draft.Sign) (O : Set (Ext.Duty S.voc)) (o : Ext.Duty S.voc) :
    duEvents α (O ∪ {o}) = if o.sign = α then duEvents α O ∪ {o.event} else duEvents α O := by
  split_ifs with h
  · ext e
    constructor
    · rintro ⟨o', ho' | rfl, hs, he⟩
      · exact Or.inl ⟨o', ho', hs, he⟩
      · exact Or.inr he.symm
    · rintro (⟨o', ho', hs, he⟩ | rfl)
      · exact ⟨o', Or.inl ho', hs, he⟩
      · exact ⟨o, Or.inr rfl, h, rfl⟩
  · ext e
    constructor
    · rintro ⟨o', ho' | rfl, hs, he⟩
      · exact ⟨o', ho', hs, he⟩
      · exact absurd hs h
    · rintro ⟨o', ho', hs, he⟩; exact ⟨o', Or.inl ho', hs, he⟩

theorem fulfil_spec {e : engine.Engine V R} {τ : ℕ} {T : U32 → Set (ℕ × List V)}
    {D : Set (U32 × List V)} (h : Run G τ T D e ∅ ∅)
    (due : alloc.vec.Vec (engine.Obligation V R)) (hdue : ∀ q ∈ due.val, ObligationOk G q) :
    Ret (engine.Engine.fulfil K I e G.prog due) fun e' => SameDuties e e' ∧
      Run G τ T D e' (duEvents .plus (dutiesOf G due.val)) (duEvents .minus (dutiesOf G due.val)) := by
  unfold engine.Engine.fulfil engine.Engine.fulfil_loop
  refine Ret.vec_loop due (fun n (e' : engine.Engine V R) => SameDuties e e' ∧
      Run G τ T D e' (duEvents .plus (dutiesOf G (due.val.take n)))
        (duEvents .minus (dutiesOf G (due.val.take n)))) _ ?_ ?_ ?_
  · rintro e₁ i hi ⟨hS, hM⟩
    unfold engine.Engine.fulfil_loop.body
    simp only [(lt_len _ i).2 hi, if_true]
    refine noting_spec K I e₁ (rgo (index_eq _ i hi) (rgo (x := due.val[i.val].row) rfl
      ((env_copy_spec K _).bind fun _ _ => note_spec K I e₁ _))) fun ns => ?_
    have hM := hM.noted ns
    refine rgo (index_eq _ i hi) ?_
    obtain ⟨h₁, h₂, _⟩ := hdue _ (List.getElem_mem hi)
    refine (happen_spec K I hR hG hM due.val[i.val].cause h₁ due.val[i.val].row h₂).bind ?_
    rintro ⟨b, e₂⟩ ⟨hS₂, hM₂, _⟩
    dsimp only at hS₂ hM₂
    refine (ret_succ i).bind fun j hj => ret_ok.2 ⟨hj, hS.trans hS₂, ?_⟩
    rw [dutiesOf_take _ hi, duEvents_union, duEvents_union]
    have hs : (dutyOf G due.val[i.val]).sign = signOf due.val[i.val].cause := rfl
    have he : (dutyOf G due.val[i.val]).event = (due.val[i.val].event, G.cells due.val[i.val].row) := rfl
    rw [hs, he]
    cases hc : due.val[i.val].cause with
    | true => rw [hc] at hM₂; simpa [signOf] using hM₂
    | false => rw [hc] at hM₂; simpa [signOf] using hM₂
  · rintro e₁ i ⟨hS, hM⟩ hi
    unfold engine.Engine.fulfil_loop.body
    simp only [(lt_len _ i).not.2 hi, if_false]
    rw [List.take_length] at hM
    exact ret_ok.2 ⟨hS, hM⟩
  · refine ⟨.refl e, ?_⟩
    have : ∀ α, duEvents (S := G.S) α (dutiesOf G (due.val.take 0)) = ∅ := by
      intro α; rw [Set.eq_empty_iff_forall_notMem]
      rintro x ⟨o, ⟨q, hq, _⟩, _⟩; simp at hq
    rw [this, this]; exact h

end

/-! ### Excuses -/

theorem sat_local {S : Sem V} {RI RI' : Draft.Interpretation S.voc} {E : Val V} (c : eval.Clause V)
    (h : ∀ p ∈ creads c, RI p = RI' p) : Sat RI E c ↔ Sat RI' E c := by
  have hf : ∀ v, (Filter.abs S c.filter).holds RI v ↔ (Filter.abs S c.filter).holds RI' v :=
    fun v => filter_abs_local v c.filter fun p hp => h p (Or.inr hp)
  unfold Sat
  split_ifs
  · exact hf E
  · refine exists_congr fun κ => and_congr_right fun hκ => ?_
    rw [joinAll_local κ.val _ fun p args hp => h p (Or.inl ⟨κ, hκ, args, hp⟩)]
    exact exists_congr fun u => and_congr_right fun _ => hf u

/-- The rows of the relations that never change: the tests decided by functions. -/
def fixedRows (G : Setup R V) (p : U32) : Set (List V) :=
  match G.kinds[p.val]? with
  | some (.Check f) => G.S.test f
  | _ => ∅

/-- The excuses of `X` are those of the program, which only read tables without lag and tests
    decided by functions. -/
structure ExcusesAre (G : Setup R V) (X : Ext.XProgram G.S.voc) : Prop where
  applies : ∀ (i : ℕ) cs, G.prog.excuses.val[i]? = some cs → ∀ RI E,
    X.applies i RI E ↔ ∃ c ∈ cs.val, Sat RI E c
  reads : ∀ cs ∈ G.prog.excuses.val, ∀ c ∈ cs.val, ∀ p ∈ creads c,
    (∃ xs a r, engine.Def.Table p xs a r ∈ G.prog.defs.val) ∨ ∃ f, G.kinds[p.val]? = some (.Check f)
  fixed : ∀ p, X.fixed p = fixedRows G p

theorem mem_defs {Voc : Draft.Vocabulary} {P : Draft.Program Voc.toNames} {q : Voc.ℰ} {it : Draft.Item Voc.toNames} :
    (q, it) ∈ (defsOf P) ↔ it ∈ P.items ∧ it.defName? = some q := by
  unfold defsOf
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨d, hd, h⟩
    obtain ⟨q', hq', h⟩ := Option.map_eq_some_iff.1 h
    cases h; exact ⟨hd, hq'⟩
  · rintro ⟨h₁, h₂⟩; exact ⟨it, h₁, by rw [h₂]; rfl⟩

/-- Before a time-point, the tables are those of the semantics at that time. -/
theorem tablesAt_eq {G : Setup R V} (hG : Good G) {X : Ext.XProgram G.S.voc} (hX : DefsAre G X.prog)
    (hfx : ∀ p, X.fixed p = fixedRows G p)
    {τ : ℕ} {T : Draft.Tables G.S.voc} {E : U32 → Set (List V)} {rels : List (Relation V R)}
    {dirty active : List Bool} {filled : List (Option U64)}
    (M : Rest G (fun _ => τ) T E rels dirty active filled) {p : U32} {xs a r}
    (hd : engine.Def.Table p xs a r ∈ G.prog.defs.val) :
    interp G rels p = Ext.tablesAt X T τ p := by
  obtain ⟨t, ht⟩ := M.table hG hd
  obtain ⟨i, hi⟩ := List.getElem?_of_mem hd
  obtain ⟨⟨_, hb, s, hT, hM⟩, _⟩ := M.defs i _ t hi ht
  obtain ⟨seen, hok⟩ := hT.ok
  have hts : ∀ t ∈ G.ts, t.1 ≠ p := by
    rintro ⟨q, a', c⟩ hq rfl
    obtain ⟨a'', _, hk⟩ := (hG.tests _ _ _).1 hq
    obtain ⟨t', ht'⟩ := hG.names _ hd
    have ht' : G.kinds[q.val]? = some (.Rows t') := ht'
    rw [hk] at ht'; cases ht'
  have h₁ : interp G rels p = Draft.window (V := G.S.voc) (T p) τ (G.win p) := by
    show denote G.S G.ts _ p = _
    rw [denote_other hG.ordered _ hts]
    unfold nowRows
    have ht : rels[p.val]? = some (.Rows t) := ht
    rw [ht]
    have hb : bounds t.window = G.win p := hb
    show G.cells '' ↑t.rows = _
    rw [hok.rows, means_rows (Voc := G.S.voc) hok hM, hb]; rfl
  rw [h₁]
  ext l
  constructor
  · intro hl
    obtain ⟨it, hit, hI⟩ := hX.defs _ hd
    cases it with
    | table ℓ lag p' cols' w a' r' =>
      cases lag with
      | true => exact hI.elim
      | false =>
        obtain ⟨rfl, _, _, hw, _⟩ := hI
        exact .inl ⟨ℓ, cols', w, a', r', (mem_defs.1 hit).1, by rw [hw]; exact hl⟩
    | _ => exact hI.elim
  · rintro (⟨ℓ, cols, w, a', r', hit, hl⟩ | hl)
    swap
    · rw [hfx] at hl; unfold fixedRows at hl
      obtain ⟨t', ht'⟩ := hG.names _ hd
      have ht' : G.kinds[p.val]? = some (.Rows t') := ht'
      rw [ht'] at hl; exact hl.elim
    rcases hX.sound (p, _) (mem_defs.2 ⟨hit, rfl⟩) with ⟨d, hd', he, hI⟩ | ⟨t', _, _, hI⟩
    · have he : defName d = p := he
      obtain ⟨j, hj⟩ := List.getElem?_of_mem hd'
      have : i = j := hG.nodup _ _ _ _ hi hj he.symm
      subst this
      rw [hi] at hj; cases hj
      obtain ⟨_, _, _, hw, _⟩ := hI
      have hw : w = G.win p := hw
      rw [← hw]; exact hl
    · exact hI.elim

/-- The tests decided by functions are the same in the engine and in the semantics. -/
theorem tablesAt_check {G : Setup R V} (hG : Good G) {X : Ext.XProgram G.S.voc} (hX : DefsAre G X.prog)
    (hfx : ∀ p, X.fixed p = fixedRows G p)
    {τ : ℕ} {T : Draft.Tables G.S.voc} {E : U32 → Set (List V)} {rels : List (Relation V R)}
    {dirty active : List Bool} {filled : List (Option U64)}
    (M : Rest G (fun _ => τ) T E rels dirty active filled) {p : U32} {f : U32}
    (hk : G.kinds[p.val]? = some (.Check f)) :
    interp G rels p = Ext.tablesAt X T τ p := by
  have hlt : p.val < rels.length := by
    rw [← M.kinds.1]; exact (List.getElem?_eq_some_iff.1 hk).1
  obtain ⟨r, hr⟩ : ∃ r, rels[p.val]? = some r := ⟨_, List.getElem?_eq_getElem hlt⟩
  have hs := M.kinds.2 p.val _ _ hk hr
  have hrel := M.relsOk hG p r hr
  cases r with
  | Rows => exact hs.elim
  | Test => exact hs.elim
  | Check f' =>
    have hff : f = f' := hs
    subst hff
    have h₁ : interp G rels p = G.S.test f := hrel.1
    rw [h₁]
    ext l
    constructor
    · intro hl; refine .inr ?_; rw [hfx]; unfold fixedRows; rw [hk]; exact hl
    · rintro (⟨ℓ, cols, w, a', r', hit, _⟩ | hl)
      · exfalso
        rcases hX.sound (p, _) (mem_defs.2 ⟨hit, rfl⟩) with ⟨d, hd', he, _⟩ | ⟨t', _, _, hI⟩
        · have he : defName d = p := he
          obtain ⟨t', ht'⟩ := hG.names _ hd'
          rw [he, hk] at ht'; cases ht'
        · exact hI.elim
      · rw [hfx] at hl; unfold fixedRows at hl; rw [hk] at hl; exact hl

section
variable (K : coll.Key V) (I : coll.Tuple R V) (J : coll.Functions F V) {G : Setup R V}
  (hR : Rowlike I G.cells) {funs : F} (hf : Lawful J funs G.S) (hG : Good G)
  {X : Ext.XProgram G.S.voc} (hX : DefsAre G X.prog) (hE : ExcusesAre G X)
include hR hf

theorem excused_spec {rels : alloc.vec.Vec (Relation V R)} {RI : Draft.Interpretation G.S.voc}
    (hrels : RelsOk G.cells rels.val RI) (env : Env V) (cs : alloc.vec.Vec (eval.Clause V))
    (hr : ∀ c ∈ cs.val, ReadsOk G.S rels.val rels.val.length c) :
    Ret (engine.excused K I J rels funs env cs) fun b => b = true ↔ ∃ c ∈ cs.val, Sat RI (envVal env) c := by
  unfold engine.excused engine.excused_loop
  refine Ret.loop (fun i : Usize => ∀ c ∈ cs.val.take i.val, ¬ Sat RI (envVal env) c)
    (fun i => cs.val.length - i.val) _ ?_ (by simp)
  intro i hi
  unfold engine.excused_loop.body
  by_cases hlt : i.val < cs.val.length
  · simp only [(lt_len _ i).2 hlt, if_true]
    refine (env_copy_spec K env).bind fun env' he => ?_
    refine rgo (index_eq _ i hlt) ?_
    refine (satisfiable_spec K I hR hf hrels env' cs.val[i.val] (hr _ (List.getElem_mem hlt))).bind fun b hb => ?_
    rw [he] at hb
    refine rgo_if (fun hbt => ?_) (fun hbf => ?_)
    · exact ret_ok.2 ⟨fun _ => ⟨_, List.getElem_mem hlt, hb.1 hbt⟩, fun _ => rfl⟩
    · refine (ret_succ i).bind fun j hj => ret_ok.2 ⟨?_, by omega⟩
      rw [hj]
      intro c hc
      rcases (mem_take_succ hlt _).1 hc with hc | rfl
      · exact hi c hc
      · exact fun h => hbf (hb.2 h)
  · simp only [(lt_len _ i).not.2 hlt, if_false]
    rw [List.take_of_length_le (by omega)] at hi
    refine ret_ok.2 ⟨fun h => absurd h (by simp), ?_⟩
    rintro ⟨c, hc, h⟩; exact absurd h (hi c hc)

omit hR hf in
theorem obligation_copy_spec (q : engine.Obligation V R) :
    Ret (engine.Obligation.copy K I.KeyInst q) fun q' => dutyOf G q' = dutyOf G q ∧
      (ObligationOk G q → ObligationOk G q') := by
  unfold engine.Obligation.copy
  refine rgo (x := q.row) rfl ?_
  refine (env_copy_spec K q.env).bind fun env he => ret_ok.2 ⟨?_, id⟩
  unfold dutyOf; rw [he]

include hG hX hE

/-- The duties of `l` that are not excused at `τ`. -/
def needed (X : Ext.XProgram G.S.voc) (T : Draft.Tables G.S.voc) (τ : ℕ)
    (O : Set (Ext.Duty G.S.voc)) : Set (Ext.Duty G.S.voc) :=
  {o | o ∈ O ∧ ¬ X.applies o.excuse (Ext.tablesAt X T τ) o.val}

theorem required_spec {e : engine.Engine V R} {τ : ℕ} {T : Draft.Tables G.S.voc}
    {E : U32 → Set (List V)}
    (M : Rest G (fun _ => τ) T E e.rels.val e.dirty.val e.active.val e.filled.val)
    (due : alloc.vec.Vec (engine.Obligation V R)) (hdue : ∀ q ∈ due.val, ObligationOk G q) :
    Ret (engine.Engine.required K I J e G.prog funs due) fun out =>
      dutiesOf G out.val = needed X T τ (dutiesOf G due.val) ∧ ∀ q ∈ out.val, ObligationOk G q := by
  have hrels := M.relsOk hG
  unfold engine.Engine.required engine.Engine.required_loop
  refine Ret.vec_loop due (fun n (out : alloc.vec.Vec (engine.Obligation V R)) =>
      dutiesOf G out.val = needed X T τ (dutiesOf G (due.val.take n)) ∧
        ∀ q ∈ out.val, ObligationOk G q) _ ?_ ?_ ?_
  · rintro out i hi ⟨hO, hok⟩
    unfold engine.Engine.required_loop.body
    simp only [(lt_len _ i).2 hi, if_true]
    refine rgo (index_eq _ i hi) ?_
    refine (index_ret G.prog.excuses _ (hdue _ (List.getElem_mem hi)).2.2).bind fun cs hcs => ?_
    refine (excused_spec K I J hR hf hrels due.val[i.val].env cs
      fun c hc => (hG.excReads cs (List.mem_of_getElem? hcs) c hc).rels M.kinds).bind fun b hb => ?_
    have hb' : b = true ↔ X.applies due.val[i.val].excuse.val (Ext.tablesAt X T τ)
        (envVal due.val[i.val].env) := by
      rw [hb, hE.applies _ cs hcs]
      refine exists_congr fun c => and_congr_right fun hc => sat_local c fun p hp => ?_
      rcases hE.reads cs (List.mem_of_getElem? hcs) c hc p hp with ⟨xs, a, r, hd⟩ | ⟨f, hk⟩
      · exact tablesAt_eq hG hX hE.fixed M hd
      · exact tablesAt_check hG hX hE.fixed M hk
    have hstep : ∀ o, o ∈ needed X T τ (dutiesOf G (due.val.take (i.val + 1))) ↔
        o ∈ needed X T τ (dutiesOf G (due.val.take i.val)) ∨ (b = false ∧ o = dutyOf G due.val[i.val]) := by
      intro o
      unfold needed
      rw [dutiesOf_take _ hi]
      constructor
      · rintro ⟨ho | rfl, hn⟩
        · exact Or.inl ⟨ho, hn⟩
        · refine Or.inr ⟨?_, rfl⟩
          cases hbb : b with
          | false => rfl
          | true => exact absurd (hb'.1 hbb) hn
      · rintro (⟨ho, hn⟩ | ⟨hbf, rfl⟩)
        · exact ⟨Or.inl ho, hn⟩
        · refine ⟨Or.inr rfl, fun h => ?_⟩
          have : b = true := hb'.2 h
          rw [hbf] at this; cases this
    refine Ret.bind (p := fun out' : alloc.vec.Vec (engine.Obligation V R) =>
      dutiesOf G out'.val = needed X T τ (dutiesOf G (due.val.take (i.val + 1))) ∧
        ∀ q ∈ out'.val, ObligationOk G q) ?_ ?_
    · refine rgo_if (fun hbt => ?_) (fun hbf => ?_)
      · refine ret_ok.2 ⟨?_, hok⟩
        ext o; rw [hstep, hO]
        have hbt : b = true := hbt
        simp [hbt]
      · have hbf : b = false := by simpa using hbf
        refine (obligation_copy_spec (G := G) K I due.val[i.val]).bind fun q' hq' => ?_
        refine (ret_push out q').mono fun out' ho' => ?_
        rw [ho']
        refine ⟨?_, ?_⟩
        · ext o
          rw [hstep, ← hO]
          constructor
          · rintro ⟨q, hq, rfl⟩
            rcases List.mem_append.1 hq with hq | hq
            · exact Or.inl ⟨q, hq, rfl⟩
            · cases List.mem_singleton.1 hq; exact Or.inr ⟨hbf, hq'.1⟩
          · rintro (⟨q, hq, rfl⟩ | ⟨_, rfl⟩)
            · exact ⟨q, List.mem_append_left _ hq, rfl⟩
            · exact ⟨q', by simp, hq'.1⟩
        · intro q hq
          rcases List.mem_append.1 hq with hq | hq
          · exact hok q hq
          · cases List.mem_singleton.1 hq; exact hq'.2 (hdue _ (List.getElem_mem hi))
    · rintro out' ⟨h₁, h₂⟩
      exact (ret_succ i).bind fun j hj => ret_ok.2 ⟨hj, h₁, h₂⟩
  · rintro out i ⟨hO, hok⟩ hi
    unfold engine.Engine.required_loop.body
    simp only [(lt_len _ i).not.2 hi, if_false]
    rw [List.take_length] at hO
    exact ret_ok.2 ⟨hO, hok⟩
  · refine ⟨?_, by simp [alloc.vec.Vec.new]⟩
    ext o
    simp [dutiesOf, needed, alloc.vec.Vec.new]

omit hR hf hG hX hE in
theorem append_spec (a b : alloc.vec.Vec (engine.Obligation V R))
    (ha : ∀ q ∈ a.val, ObligationOk G q) (hb : ∀ q ∈ b.val, ObligationOk G q) :
    Ret (engine.append K I.KeyInst a b) fun x =>
      dutiesOf G x.1.val = dutiesOf G a.val ∪ dutiesOf G b.val ∧ ∀ q ∈ x.1.val, ObligationOk G q := by
  unfold engine.append
  refine Ret.bind (p := fun x : alloc.vec.Vec (engine.Obligation V R) =>
    dutiesOf G x.val = dutiesOf G a.val ∪ dutiesOf G b.val ∧ ∀ q ∈ x.val, ObligationOk G q) ?_
    (fun x hx => ret_ok.2 hx)
  unfold engine.append_loop
  refine Ret.vec_loop b (fun n (x : alloc.vec.Vec (engine.Obligation V R)) =>
    dutiesOf G x.val = dutiesOf G a.val ∪ dutiesOf G (b.val.take n) ∧
      ∀ q ∈ x.val, ObligationOk G q) _ ?_ ?_ ?_
  · rintro x i hi ⟨hO, hok⟩
    unfold engine.append_loop.body
    simp only [(lt_len _ i).2 hi, if_true]
    refine rgo (index_eq _ i hi) ?_
    refine (obligation_copy_spec (G := G) K I b.val[i.val]).bind fun q' hq' => ?_
    refine (ret_push x q').bind fun x' hx' => ?_
    refine (ret_succ i).bind fun j hj => ret_ok.2 ⟨hj, ?_, ?_⟩
    · rw [dutiesOf_take _ hi, ← Set.union_assoc, ← hO, hx']
      ext o
      constructor
      · rintro ⟨q, hq, rfl⟩
        rcases List.mem_append.1 hq with hq | hq
        · exact Or.inl ⟨q, hq, rfl⟩
        · cases List.mem_singleton.1 hq; exact Or.inr hq'.1
      · rintro (⟨q, hq, rfl⟩ | rfl)
        · exact ⟨q, List.mem_append_left _ hq, rfl⟩
        · exact ⟨q', by simp, hq'.1⟩
    · intro q hq
      rw [hx'] at hq
      rcases List.mem_append.1 hq with hq | hq
      · exact hok q hq
      · cases List.mem_singleton.1 hq; exact hq'.2 (hb _ (List.getElem_mem hi))
  · rintro x i ⟨hO, hok⟩ hi
    unfold engine.append_loop.body
    simp only [(lt_len _ i).not.2 hi, if_false]
    rw [List.take_length] at hO
    exact ret_ok.2 ⟨hO, hok⟩
  · refine ⟨?_, ha⟩
    have : dutiesOf G (b.val.take 0) = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]; rintro o ⟨q, hq, _⟩; simp at hq
    rw [this, Set.union_empty]

end

end EnfflashCore
