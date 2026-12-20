/-
  The invariant of the engine during a time-point, and `refresh`
  (`enfflash/core/src/engine.rs`).
-/
import EnfflashCore.EngineEval

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace EnfflashCore
open Aeneas Aeneas.Std Result ControlFlow
open enfflash_core enfflash_core.eval enfflash_core.table enfflash_core.engine
open Classical

variable {R V F : Type}

/-- A program, and what is known about its relations. -/
structure Setup (R V : Type) where
  S : Sem V
  cells : R → List V
  prog : engine.Program V
  /-- The relations: which are tables, filter lets and tests. -/
  kinds : List (Relation V R)
  /-- The filter lets, in order. -/
  ts : List (TestDef V)
  /-- The number of columns of each relation, and the windows of the tables. -/
  ar : U32 → ℕ
  win : U32 → ℕ × ℕ∞

def isLagged : engine.Def V → Prop
  | .Lagged _ _ _ _ _ => True
  | _ => False

/-- The program is well-formed. -/
structure Good (G : Setup R V) : Prop where
  small : G.kinds.length ≤ 2 ^ 32
  tests : TestsAre G.kinds G.ts
  ordered : Ordered (G.ts.map (testDefn G.S))
  testOk : ∀ (q : U32) a c, G.kinds[q.val]? = some (Relation.Test a c) → TestOk G.S a.val c
  names : ∀ d ∈ G.prog.defs.val, ∃ t, G.kinds[(defName d).val]? = some (Relation.Rows t)
  readersLen : G.prog.readers.val.length = G.kinds.length
  nodup : ∀ (i j : ℕ) d d', G.prog.defs.val[i]? = some d → G.prog.defs.val[j]? = some d' →
    defName d = defName d' → i = j
  defOk : ∀ d ∈ G.prog.defs.val, DefOk G.S (G.ar (defName d)) d
  /-- The definitions that depend on a relation are among its readers. -/
  readers : ∀ (i : ℕ) d q (p : U32) rs, G.prog.defs.val[i]? = some d → q ∈ defReads d → Dep G.ts q p →
    G.prog.readers.val[p.val]? = some rs → ∃ j ∈ rs.val, j.val = i
  /-- Definitions read only earlier ones, apart from lagged tables. -/
  later : ∀ (i : ℕ) d rs, G.prog.defs.val[i]? = some d → ¬ isLagged d →
    G.prog.readers.val[(defName d).val]? = some rs → ∀ j ∈ rs.val, i < j.val

/-- The rows of the relations other than filter lets. -/
def nowRows (S : Sem V) (cells : R → List V) (rels : List (Relation V R)) (p : U32) : Set (List V) :=
  match rels[p.val]? with
  | some (.Rows t) => cells '' ↑t.rows
  | some (.Check f) => S.test f
  | _ => ∅

/-- The interpretation that the relations represent. -/
def interp (G : Setup R V) (rels : List (Relation V R)) : Paper.Interpretation G.S.voc :=
  denote G.S G.ts (nowRows G.S G.cells rels)

/-- The invariant of the relations.  `H i d t` is about the table `t` of the definition `d`,
    which is number `i`; `Fr RI b i d t` holds unless `d` is to be evaluated again, where
    `RI` are the relations, and `b` whether its clauses were satisfied.  `E` are the
    rows of the events. -/
structure Inv (G : Setup R V) (H : ℕ → engine.Def V → Table V R → Prop)
    (Fr : Paper.Interpretation G.S.voc → Bool → ℕ → engine.Def V → Table V R → Prop)
    (E : U32 → Set (List V))
    (rels : List (Relation V R)) (dirty active : List Bool) : Prop where
  kinds : SameKinds G.kinds rels
  width : ∀ (p : U32) t, rels[p.val]? = some (.Rows t) → t.width.val = G.ar p
  quiet : ∀ (p : U32) t, (∃ d ∈ G.prog.defs.val, defName d = p) → rels[p.val]? = some (.Rows t) →
    t.changed = false
  dirtyLen : dirty.length = G.prog.defs.val.length
  activeLen : active.length = G.prog.defs.val.length
  tabs : ∀ (p : U32) t, rels[p.val]? = some (.Rows t) → HasRows G.cells t (G.cells '' ↑t.rows)
  events : ∀ (p : U32) t, (∀ d ∈ G.prog.defs.val, defName d ≠ p) → rels[p.val]? = some (.Rows t) →
    Plain G.cells t (E p)
  defs : ∀ (i : ℕ) d t, G.prog.defs.val[i]? = some d → rels[(defName d).val]? = some (.Rows t) →
    H i d t ∧ ∀ b, dirty[i]? = some false → active[i]? = some b → Fr (interp G rels) b i d t

/-- `Fr` only depends on the relations that definitions read. -/
def IsLocal {S : Sem V}
    (Fr : Paper.Interpretation S.voc → Bool → ℕ → engine.Def V → Table V R → Prop) : Prop :=
  ∀ RI RI' b i d t, (∀ p ∈ defReads d, RI p = RI' p) → Fr RI b i d t → Fr RI' b i d t

/-- The invariant during a time-point at `τ`: `T` are the tables of the semantics at the
    previous time-point. -/
abbrev Mid (G : Setup R V) (τ : ℕ) (T : U32 → Set (ℕ × List V)) (E : U32 → Set (List V))
    (rels : List (Relation V R)) (dirty active : List Bool) : Prop :=
  Inv G (fun _ d t => Held G.cells (G.win (defName d)) τ (T (defName d)) d t)
    (fun RI b _ d t => Fresh G.cells (G.win (defName d)) τ (T (defName d)) RI b d t) E rels dirty active

theorem fresh_isLocal (G : Setup R V) (τ : ℕ) (T : U32 → Set (ℕ × List V)) :
    IsLocal (S := G.S) (fun RI b _ d (t : Table V R) =>
      Fresh G.cells (G.win (defName d)) τ (T (defName d)) RI b d t) :=
  fun _ _ _ _ _ _ h hF => hF.local h

variable {G : Setup R V}

theorem Held.rows {cells : R → List V} {win : ℕ × ℕ∞} {τ : ℕ} {X : Set (ℕ × List V)}
    {d : engine.Def V} {t : Table V R} (h : Held cells win τ X d t) :
    HasRows cells t (cells '' ↑t.rows) := by
  have key : ∀ {s₀ s}, Tab cells t s₀ s → HasRows cells t (cells '' ↑t.rows) := by
    intro s₀ s hT
    obtain ⟨seen, hok⟩ := hT.ok
    exact ⟨s.rows, seen, hok.toRowsOk, by rw [hok.rows]⟩
  cases d with
  | Table => obtain ⟨_, _, s₀, s, hT, _⟩ := h; exact key hT
  | Lagged => obtain ⟨_, _, s, hT, _⟩ := h; exact key hT
  | Let => obtain ⟨_, _, _, s, hT, _⟩ := h; exact key hT
  | Agg => obtain ⟨_, _, _, s, hT, _⟩ := h; exact key hT

theorem Plain.rows {cells : R → List V} {t : Table V R} {A : Set (List V)} (h : Plain cells t A) :
    HasRows cells t (cells '' ↑t.rows) ∧ A = cells '' ↑t.rows := by
  obtain ⟨_, _, s, hT, hA⟩ := h
  obtain ⟨seen, hok⟩ := hT.ok
  exact ⟨⟨s.rows, seen, hok.toRowsOk, by rw [hok.rows]⟩, by rw [hA, hok.rows]⟩

theorem Inv.relsOk (hG : Good G) {H : ℕ → engine.Def V → Table V R → Prop}
    {Fr : Paper.Interpretation G.S.voc → Bool → ℕ → engine.Def V → Table V R → Prop}
    {E : U32 → Set (List V)} {rels : List (Relation V R)} {dirty active : List Bool}
    (M : Inv G H Fr E rels dirty active) :
    RelsOk G.cells rels (interp G rels) := by
  refine relsOk_denote hG.ordered M.kinds hG.tests hG.testOk ?_
  intro p r hp
  cases r with
  | Rows t =>
    have : nowRows G.S G.cells rels p = G.cells '' ↑t.rows := by unfold nowRows; rw [hp]
    show HasRows G.cells t (nowRows G.S G.cells rels p)
    rw [this]
    exact M.tabs p t hp
  | Test a c => trivial
  | Check f => show nowRows G.S G.cells rels p = _; unfold nowRows; rw [hp]

theorem Inv.table (hG : Good G) {H : ℕ → engine.Def V → Table V R → Prop}
    {Fr : Paper.Interpretation G.S.voc → Bool → ℕ → engine.Def V → Table V R → Prop}
    {E : U32 → Set (List V)} {rels : List (Relation V R)} {dirty active : List Bool}
    (M : Inv G H Fr E rels dirty active)
    {d : engine.Def V} (hd : d ∈ G.prog.defs.val) :
    ∃ t, rels[(defName d).val]? = some (.Rows t) := by
  obtain ⟨t, ht⟩ := hG.names d hd
  have hlt := (List.getElem?_eq_some_iff.1 ht).1
  rw [M.kinds.1] at hlt
  have := M.kinds.2 _ _ _ ht (List.getElem?_eq_getElem hlt)
  cases h : rels[(defName d).val] with
  | Rows t' => exact ⟨t', by rw [List.getElem?_eq_getElem hlt, h]⟩
  | Test a c => rw [h] at this; exact this.elim
  | Check f => rw [h] at this; exact this.elim

theorem Inv.hasReaders (hG : Good G) {H : ℕ → engine.Def V → Table V R → Prop}
    {Fr : Paper.Interpretation G.S.voc → Bool → ℕ → engine.Def V → Table V R → Prop}
    {E : U32 → Set (List V)} {rels : List (Relation V R)} {dirty active : List Bool}
    (M : Inv G H Fr E rels dirty active)
    {p : U32} {r : Relation V R} (h : rels[p.val]? = some r) :
    ∃ rs, G.prog.readers.val[p.val]? = some rs := by
  have hlt := (List.getElem?_eq_some_iff.1 h).1
  rw [← M.kinds.1, ← hG.readersLen] at hlt
  exact ⟨_, List.getElem?_eq_getElem hlt⟩

/-- What a definition that need not be evaluated again reads has not changed. -/
theorem interp_reads (hG : Good G) {rels rels' : List (Relation V R)} {p : U32}
    {rs : alloc.vec.Vec Usize} (hrs : G.prog.readers.val[p.val]? = some rs)
    (hother : ∀ q, q ≠ p → nowRows G.S G.cells rels' q = nowRows G.S G.cells rels q)
    {i : ℕ} {d : engine.Def V} (hd : G.prog.defs.val[i]? = some d)
    (h : nowRows G.S G.cells rels' p = nowRows G.S G.cells rels p ∨ ¬ ∃ j ∈ rs.val, j.val = i) :
    ∀ q ∈ defReads d, interp G rels q = interp G rels' q := by
  intro q hq
  refine denote_local hG.ordered q fun p' hp' => ?_
  by_cases e : p' = p
  · subst e
    rcases h with h | h
    · exact h.symm
    · exact absurd (hG.readers i d q p' rs hd hq hp' hrs) h
  · exact (hother p' e).symm

theorem getElem?_set_u32 {α : Type} (l : List α) (p q : U32) (x : α) (h : p.val < l.length) :
    (l.set p.val x)[q.val]? = if q = p then some x else l[q.val]? := by
  rw [List.getElem?_set]
  by_cases e : q = p
  · subst e; simp [h]
  · rw [if_neg (fun h => e (UScalar.eq_of_val_eq h.symm)), if_neg e]

/-- Replacing the table `t` of `p` by `t'` keeps the invariant, if the definitions that
    read `p` are to be evaluated again unless `t'` has the same rows. -/
theorem Inv.step (hG : Good G) {H H' : ℕ → engine.Def V → Table V R → Prop}
    {Fr Fr' : Paper.Interpretation G.S.voc → Bool → ℕ → engine.Def V → Table V R → Prop}
    (hloc : IsLocal Fr') {E E' : U32 → Set (List V)}
    {rels : List (Relation V R)} {dirty active dirty' active' : List Bool}
    (M : Inv G H Fr E rels dirty active) {p : U32} {t t' : Table V R}
    (ht : rels[p.val]? = some (.Rows t)) (hw : t'.width = t.width)
    (hc : (∃ d ∈ G.prog.defs.val, defName d = p) → t'.changed = false)
    (hl : dirty'.length = dirty.length) (hl' : active'.length = active.length)
    {rs : alloc.vec.Vec Usize} (hrs : G.prog.readers.val[p.val]? = some rs)
    (hreads : ∀ j : ℕ, dirty'[j]? = some false → t'.rows = t.rows ∨ ¬ ∃ r ∈ rs.val, r.val = j)
    (htab : HasRows G.cells t' (G.cells '' ↑t'.rows))
    (hother : ∀ (j : ℕ) d t₁, G.prog.defs.val[j]? = some d → defName d ≠ p →
      rels[(defName d).val]? = some (.Rows t₁) →
      (H j d t₁ → H' j d t₁) ∧ (dirty'[j]? = some false → dirty[j]? = some false ∧
        active'[j]? = active[j]? ∧
        ∀ b, active[j]? = some b → Fr (interp G rels) b j d t₁ → Fr' (interp G rels) b j d t₁))
    (hdef : ∀ (j : ℕ) d, G.prog.defs.val[j]? = some d → defName d = p →
      H' j d t' ∧ ∀ b, dirty'[j]? = some false → active'[j]? = some b →
        Fr' (interp G rels) b j d t')
    (hev : (∀ d ∈ G.prog.defs.val, defName d ≠ p) → Plain G.cells t' (E' p))
    (hE : ∀ q, q ≠ p → E' q = E q) :
    Inv G H' Fr' E' (rels.set p.val (.Rows t')) dirty' active' := by
  have hlt : p.val < rels.length := (List.getElem?_eq_some_iff.1 ht).1
  have hget := fun q => getElem?_set_u32 rels p q (Relation.Rows t') hlt
  have hnow : ∀ q, q ≠ p → nowRows G.S G.cells (rels.set p.val (.Rows t')) q =
      nowRows G.S G.cells rels q := by
    intro q hq; unfold nowRows; rw [hget, if_neg hq]
  have hfresh : ∀ (j : ℕ) d, G.prog.defs.val[j]? = some d → dirty'[j]? = some false →
      ∀ q ∈ defReads d, interp G rels q = interp G (rels.set p.val (.Rows t')) q := by
    intro j d hd hj
    refine interp_reads hG hrs hnow hd ?_
    refine (hreads j hj).imp_left fun h => ?_
    unfold nowRows; rw [hget, if_pos rfl, ht]; show G.cells '' ↑t'.rows = _; rw [h]
  refine ⟨⟨?_, ?_⟩, ?_, ?_, hl.trans M.dirtyLen, hl'.trans M.activeLen, ?_, ?_, ?_⟩
  · rw [List.length_set]; exact M.kinds.1
  · intro i r r' hr hr'
    rw [List.getElem?_set] at hr'
    by_cases e : p.val = i
    · subst e
      rw [if_pos rfl, if_pos hlt] at hr'
      cases hr'
      have := M.kinds.2 _ r _ hr ht
      cases r with
      | Rows => trivial
      | Test => exact this
      | Check => exact this
    · rw [if_neg e] at hr'; exact M.kinds.2 i r r' hr hr'
  · intro q t₁ hq
    rw [hget] at hq
    by_cases e : q = p
    · subst e; rw [if_pos rfl] at hq; cases hq; rw [hw]; exact M.width _ _ ht
    · rw [if_neg e] at hq; exact M.width _ _ hq
  · intro q t₁ hn hq
    rw [hget] at hq
    by_cases e : q = p
    · subst e; rw [if_pos rfl] at hq; cases hq; exact hc hn
    · rw [if_neg e] at hq; exact M.quiet _ _ hn hq
  · intro q t₁ hq
    rw [hget] at hq
    by_cases e : q = p
    · subst e; rw [if_pos rfl] at hq; cases hq; exact htab
    · rw [if_neg e] at hq; exact M.tabs _ _ hq
  · intro q t₁ hn hq
    rw [hget] at hq
    by_cases e : q = p
    · subst e; rw [if_pos rfl] at hq; cases hq; exact hev hn
    · rw [if_neg e] at hq; rw [hE q e]; exact M.events _ _ hn hq
  · intro i d t₁ hd hq
    rw [hget] at hq
    by_cases e : defName d = p
    · rw [if_pos e] at hq; cases hq
      obtain ⟨h₁, h₂⟩ := hdef i d hd e
      exact ⟨h₁, fun b hb hb' => hloc _ _ _ _ _ _ (hfresh i d hd hb) (h₂ b hb hb')⟩
    · rw [if_neg e] at hq
      obtain ⟨h₁, h₂⟩ := M.defs i d t₁ hd hq
      obtain ⟨g₁, g₂⟩ := hother i d t₁ hd e hq
      refine ⟨g₁ h₁, fun b hb hb' => ?_⟩
      obtain ⟨h₃, h₄, h₅⟩ := g₂ hb
      exact hloc _ _ _ _ _ _ (hfresh i d hd hb) (h₅ b (h₄ ▸ hb') (h₂ b h₃ (h₄ ▸ hb')))

theorem Mid.step (hG : Good G) {τ : ℕ} {T : U32 → Set (ℕ × List V)} {E E' : U32 → Set (List V)}
    {rels : List (Relation V R)} {dirty active dirty' active' : List Bool}
    (M : Mid G τ T E rels dirty active) {p : U32} {t t' : Table V R}
    (ht : rels[p.val]? = some (.Rows t)) (hw : t'.width = t.width)
    (hc : (∃ d ∈ G.prog.defs.val, defName d = p) → t'.changed = false)
    (hl : dirty'.length = dirty.length) (hl' : active'.length = active.length)
    {rs : alloc.vec.Vec Usize} (hrs : G.prog.readers.val[p.val]? = some rs)
    (hreads : ∀ j : ℕ, dirty'[j]? = some false → t'.rows = t.rows ∨ ¬ ∃ r ∈ rs.val, r.val = j)
    (hother : ∀ (j : ℕ) d, G.prog.defs.val[j]? = some d → defName d ≠ p → dirty'[j]? = some false →
      dirty[j]? = some false ∧ active'[j]? = active[j]?)
    (hdef : ∀ (j : ℕ) d, G.prog.defs.val[j]? = some d → defName d = p →
      Held G.cells (G.win p) τ (T p) d t' ∧ ∀ b, dirty'[j]? = some false → active'[j]? = some b →
        Fresh G.cells (G.win p) τ (T p) (interp G rels) b d t')
    (hev : (∀ d ∈ G.prog.defs.val, defName d ≠ p) → Plain G.cells t' (E' p))
    (hE : ∀ q, q ≠ p → E' q = E q) :
    Mid G τ T E' (rels.set p.val (.Rows t')) dirty' active' := by
  refine Inv.step hG (fresh_isLocal G τ T) M ht hw hc hl hl' hrs hreads ?_ ?_ ?_ hev hE
  · by_cases h : ∃ d ∈ G.prog.defs.val, defName d = p
    · obtain ⟨d, hd, he⟩ := h
      obtain ⟨i, hi⟩ := List.getElem?_of_mem hd
      exact (hdef i d hi he).1.rows
    · exact (hev fun d hd he => h ⟨d, hd, he⟩).rows.1
  · intro j d t₁ hd hne _
    exact ⟨id, fun hj => ⟨(hother j d hd hne hj).1, (hother j d hd hne hj).2, fun _ _ => id⟩⟩
  · intro j d hd he
    subst he
    exact hdef j d hd rfl

/-! ### Evaluating the definitions again -/

section
variable (K : coll.Key V) (I : coll.Tuple R V) (J : coll.Functions F V)
  (hR : Rowlike I G.cells) {funs : F} (hf : Lawful J funs G.S) (hG : Good G)
include hR hf hG

theorem refresh_one_spec {e : engine.Engine V R} {τ : ℕ} {T : U32 → Set (ℕ × List V)}
    {E : U32 → Set (List V)} (M : Mid G τ T E e.rels.val e.dirty.val e.active.val) (i : Usize)
    (hi : ∀ j < i.val, e.dirty.val[j]? ≠ some true) :
    Ret (engine.Engine.refresh_one K I J e G.prog funs i) fun e' =>
      (∃ rels dirty active, e' = { e with rels := rels, dirty := dirty, active := active }) ∧
      Mid G τ T E e'.rels.val e'.dirty.val e'.active.val ∧
      ∀ j < i.val + 1, e'.dirty.val[j]? ≠ some true := by
  unfold engine.Engine.refresh_one
  refine (index_mut_ret e.dirty i).bind ?_
  rintro ⟨_, back₁⟩ ⟨hd₁, hback₁⟩
  refine (index_ret G.prog.defs i).bind fun d hd => ?_
  have hok := hG.defOk d (List.mem_of_getElem? hd)
  have hrels := M.relsOk hG
  -- the table of the definition
  obtain ⟨t, ht⟩ := M.table hG (List.mem_of_getElem? hd)
  obtain ⟨hheld, _⟩ := M.defs i.val d t hd ht
  refine (evaluate_spec K I J hR hf hrels d ht (by rw [M.width _ _ ht]; exact hok) hheld).bind ?_
  rintro ⟨b, v⟩ ⟨t₁, hv, hF, hw₁, hq₁, hlag⟩
  dsimp only at hv hF
  refine (index_mut_ret e.active i).bind ?_
  rintro ⟨_, back₂⟩ ⟨ha₁, hback₂⟩
  refine rgo (defined_eq d) ?_
  refine (table_mut_ret v (defName d)).bind ?_
  rintro ⟨t₂, back₃⟩ ⟨ht₂, hback₃⟩
  have hlt : (defName d).val < e.rels.val.length := (List.getElem?_eq_some_iff.1 ht).1
  rw [hv, getElem?_set_u32 _ _ _ _ hlt, if_pos rfl] at ht₂
  have ht₂ : t₁ = t₂ := by simpa using ht₂
  subst ht₂
  dsimp only at hback₁ hback₂ hback₃ ⊢
  unfold Table.take_changed
  refine rgo rfl ?_
  have hdl : i.val < e.dirty.val.length := (List.getElem?_eq_some_iff.1 hd₁).1
  have hal : i.val < e.active.val.length := (List.getElem?_eq_some_iff.1 ha₁).1
  have hF' : Fresh G.cells (G.win (defName d)) τ (T (defName d)) (interp G e.rels.val) b d
      { t₁ with changed := false } := by
    refine hF.take (fun s₀ s hT => ?_) rfl rfl
    obtain ⟨seen, hok⟩ := hT.ok
    exact ⟨⟨seen, ⟨⟨hok.rows, hok.width, hok.index, hok.feeds, hok.small⟩, hok.window⟩⟩,
      hT.check, hT.rows, hT.obs, hT.rows₀, hT.obs₀⟩
  have hset : ∀ x : Table V R, (back₃ x).val = e.rels.val.set (defName d).val (.Rows x) := by
    intro x; rw [hback₃, hv, List.set_set]
  have hdef : ∀ {dirty' active' : List Bool}, active'[i.val]? = some b → ∀ (j : ℕ) d',
      G.prog.defs.val[j]? = some d' → defName d' = defName d →
      Held G.cells (G.win (defName d)) τ (T (defName d)) d' { t₁ with changed := false } ∧
        ∀ b', dirty'[j]? = some false → active'[j]? = some b' →
          Fresh G.cells (G.win (defName d)) τ (T (defName d)) (interp G e.rels.val) b' d'
            { t₁ with changed := false } := by
    intro dirty' active' ha j d' hd' he
    have : j = i.val := hG.nodup _ _ _ _ hd' hd he
    subst this
    rw [hd] at hd'; cases hd'
    refine ⟨hF'.held, fun b' _ hb' => ?_⟩
    rw [ha] at hb'; cases hb'; exact hF'
  have hev : (∀ d' ∈ G.prog.defs.val, defName d' ≠ defName d) →
      Plain G.cells { t₁ with changed := false } (E (defName d)) :=
    fun h => absurd rfl (h d (List.mem_of_getElem? hd))
  refine rgo_if (fun hch => ?_) (fun hch => ?_)
  · -- the readers are to be evaluated again
    have hch : t₁.changed = true := hch
    refine rgo (x := UScalar.cast .Usize (defName d)) rfl ?_
    refine (index_ret G.prog.readers _).bind fun rs hrs => ?_
    rw [cast_val] at hrs
    refine (mark_spec _ rs).bind ?_
    rintro dirty' ⟨hdl', hd'⟩
    rw [hback₁] at hdl'
    rw [hback₁, List.length_set] at hd'
    have hnl : ¬ isLagged d := by
      intro h
      cases d with
      | Lagged p xs a b c =>
        have := hlag ⟨p, xs, a, b, c, rfl⟩
        rw [this, M.quiet _ _ ⟨_, List.mem_of_getElem? hd, rfl⟩ ht] at hch; cases hch
      | _ => exact h
    have hlater := hG.later i.val d rs hd hnl hrs
    refine ret_ok.2 ⟨⟨_, _, _, rfl⟩, ?_, ?_⟩
    · dsimp only
      rw [hset, hback₂]
      refine M.step hG ht hw₁ (fun _ => rfl) (by rw [hdl', List.length_set]) (by rw [List.length_set]) hrs
        ?_ ?_ (hdef (by rw [List.getElem?_set, if_pos rfl, if_pos hal])) hev (fun _ _ => rfl)
      · intro j hj
        right
        intro h
        have hjl : j < e.dirty.val.length := by
          have := (List.getElem?_eq_some_iff.1 hj).1
          rw [hdl', List.length_set] at this; exact this
        have := (hd' j).2 (Or.inr (by obtain ⟨r, hr, he⟩ := h; exact ⟨r, hr, he, hjl⟩))
        rw [this] at hj; cases hj
      · intro j d' hdj hne hj
        have hji : i.val ≠ j := by
          rintro rfl; rw [hd] at hdj; cases hdj; exact hne rfl
        refine ⟨?_, by rw [List.getElem?_set, if_neg hji]⟩
        have hjl : j < e.dirty.val.length := by
          have := (List.getElem?_eq_some_iff.1 hj).1
          rw [hdl', List.length_set] at this; exact this
        have h₁ := (hd' j).not.1 (by rw [hj]; simp)
        rw [List.getElem?_set, if_neg hji] at h₁
        have h₂ : e.dirty.val[j]? ≠ some true := fun h => h₁ (Or.inl h)
        rw [List.getElem?_eq_getElem hjl] at h₂ ⊢
        cases h₃ : e.dirty.val[j] with
        | false => rfl
        | true => rw [h₃] at h₂; exact absurd rfl h₂
    · intro j hj h
      dsimp only at h
      rcases (hd' j).1 h with h | ⟨r, hr, he, _⟩
      · rw [List.getElem?_set] at h
        split_ifs at h with h₁
        · cases h
        · exact hi j (by omega) h
      · have := hlater r hr; omega
  · have hch : t₁.changed = false := by
      have hch : ¬ t₁.changed = true := hch
      simpa using hch
    have hrows := (hq₁ hch).2
    refine ret_ok.2 ⟨⟨_, _, _, rfl⟩, ?_, ?_⟩
    · dsimp only
      rw [hset, hback₂, hback₁]
      obtain ⟨rs, hrs⟩ := M.hasReaders hG ht
      refine M.step hG ht hw₁ (fun _ => rfl) (by rw [List.length_set]) (by rw [List.length_set]) hrs
        (fun _ _ => Or.inl hrows) ?_ (hdef (by rw [List.getElem?_set, if_pos rfl, if_pos hal])) hev
        (fun _ _ => rfl)
      intro j d' hdj hne hj
      have hji : i.val ≠ j := by
        rintro rfl; rw [hd] at hdj; cases hdj; exact hne rfl
      rw [List.getElem?_set, if_neg hji] at hj
      exact ⟨hj, by rw [List.getElem?_set, if_neg hji]⟩
    · intro j hj h
      dsimp only at h
      rw [hback₁, List.getElem?_set] at h
      split_ifs at h with h₁
      · cases h
      · exact hi j (by omega) h

/-- `e'` is `e` with other relations, and other definitions to evaluate. -/
def SameEvents (e e' : engine.Engine V R) : Prop :=
  ∃ rels dirty active, e' = { e with rels := rels, dirty := dirty, active := active }

omit hR hf hG in
theorem SameEvents.refl (e : engine.Engine V R) : SameEvents e e := ⟨_, _, _, rfl⟩
omit hR hf hG in
theorem SameEvents.trans {e₁ e₂ e₃ : engine.Engine V R} (h : SameEvents e₁ e₂)
    (h' : SameEvents e₂ e₃) : SameEvents e₁ e₃ := by
  obtain ⟨_, _, _, rfl⟩ := h; obtain ⟨_, _, _, rfl⟩ := h'; exact ⟨_, _, _, rfl⟩

/-- All definitions have been evaluated. -/
def Clean (e : engine.Engine V R) : Prop := ∀ j : ℕ, e.dirty.val[j]? ≠ some true

theorem refresh_spec {e : engine.Engine V R} {τ : ℕ} {T : U32 → Set (ℕ × List V)}
    {E : U32 → Set (List V)} (M : Mid G τ T E e.rels.val e.dirty.val e.active.val) :
    Ret (engine.Engine.refresh K I J e G.prog funs) fun e' =>
      SameEvents e e' ∧ Mid G τ T E e'.rels.val e'.dirty.val e'.active.val ∧ Clean e' := by
  unfold engine.Engine.refresh engine.Engine.refresh_loop
  refine Ret.vec_loop G.prog.defs (fun n (e' : engine.Engine V R) => SameEvents e e' ∧
    Mid G τ T E e'.rels.val e'.dirty.val e'.active.val ∧ ∀ j < n, e'.dirty.val[j]? ≠ some true) _
    ?_ ?_ ⟨.refl e, M, by simp⟩
  · rintro e₁ i h ⟨hS, hM, hi⟩
    unfold engine.Engine.refresh_loop.body
    simp only [(lt_len _ i).2 h, if_true]
    refine (index_ret e₁.dirty i).bind fun b hb => ?_
    refine Ret.bind (p := fun e₂ : engine.Engine V R => SameEvents e₁ e₂ ∧
      Mid G τ T E e₂.rels.val e₂.dirty.val e₂.active.val ∧
      ∀ j < i.val + 1, e₂.dirty.val[j]? ≠ some true) ?_ ?_
    · refine rgo_if (fun _ => refresh_one_spec K I J hR hf hG hM i hi) (fun hbf => ?_)
      refine ret_ok.2 ⟨.refl _, hM, fun j hj => ?_⟩
      by_cases e' : j = i.val
      · subst e'; rw [hb]; simpa using hbf
      · exact hi j (by omega)
    · rintro e₂ ⟨hS₂, hM₂, hi₂⟩
      exact (ret_succ i).bind fun j hj => ret_ok.2 ⟨hj, hS.trans hS₂, hM₂, hi₂⟩
  · rintro e₁ i ⟨hS, hM, hi⟩ h
    unfold engine.Engine.refresh_loop.body
    simp only [(lt_len _ i).not.2 h, if_false]
    refine ret_ok.2 ⟨hS, hM, fun j hj => ?_⟩
    have := (List.getElem?_eq_some_iff.1 hj).1
    rw [hM.dirtyLen] at this
    exact hi j this hj

end

end EnfflashCore
