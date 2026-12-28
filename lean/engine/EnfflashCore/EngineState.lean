/-
  The invariant of the engine during a time-point, and `refresh`
  (`enfflash/core/src/engine.rs`).
-/
import EnfflashCore.EngineLive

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
  win : U32 → Option (ℕ × Option ℕ)

def isLagged : engine.Def V → Prop
  | .Lagged _ _ _ _ _ => True
  | _ => False

/-- The program is well-formed. -/
structure Good (G : Setup R V) : Prop where
  small : G.kinds.length ≤ 2 ^ 32
  tests : TestsAre G.kinds G.ts
  ordered : Ordered (G.ts.map (testDefn G.S))
  names : ∀ d ∈ G.prog.defs.val, ∃ t, G.kinds[(defName d).val]? = some (Relation.Rows t)
  /-- Filter lets read earlier relations, and all guards read tables. -/
  testReads : ∀ (p : U32) a c, G.kinds[p.val]? = some (.Test a c) → ReadsOk G.S G.kinds p.val c
  bodyReads : ∀ d ∈ G.prog.defs.val, ∀ c ∈ defClauses d, ReadsOk G.S G.kinds G.kinds.length c
  excReads : ∀ cs ∈ G.prog.excuses.val, ∀ c ∈ cs.val, ReadsOk G.S G.kinds G.kinds.length c
  readersOk : ∀ rs ∈ G.prog.readers.val, ∀ j ∈ rs.val, j.val < G.prog.defs.val.length
  readersLen : G.prog.readers.val.length = G.kinds.length
  nodup : ∀ (i j : ℕ) d d', G.prog.defs.val[i]? = some d → G.prog.defs.val[j]? = some d' →
    defName d = defName d' → i = j
  defOk : ∀ d ∈ G.prog.defs.val, DefOk G.S (G.ar (defName d)) d
  /-- The definitions that depend on a relation are among its readers. -/
  readers : ∀ (i : ℕ) d q (p : U32) rs, G.prog.defs.val[i]? = some d → q ∈ defReads d → Dep G.ts q p →
    G.prog.readers.val[p.val]? = some rs → ∃ j ∈ rs.val, j.val = i
  /-- Definitions other than lagged tables read only earlier ones. -/
  later : ∀ (i : ℕ) d rs, G.prog.defs.val[i]? = some d → ¬ isLagged d →
    G.prog.readers.val[(defName d).val]? = some rs → ∀ j ∈ rs.val, ∀ d',
      G.prog.defs.val[j.val]? = some d' → ¬ isLagged d' → i < j.val
  checks : ∀ (p : U32) f, G.kinds[p.val]? = some (.Check f) → G.S.tdom f

/-- The rows of the relations other than filter lets. -/
def nowRows (S : Sem V) (cells : R → List V) (rels : List (Relation V R)) (p : U32) : Set (List V) :=
  match rels[p.val]? with
  | some (.Rows t) => cells '' ↑t.rows
  | some (.Check f) => S.test f
  | _ => ∅

/-- The interpretation that the relations represent. -/
def interp (G : Setup R V) (rels : List (Relation V R)) : Draft.Interpretation G.S.voc :=
  denote G.S G.ts (nowRows G.S G.cells rels)

/-- The invariant of the relations.  `H i d t` is about the table `t` of the definition `d`,
    which is number `i`; `Fr RI b i d t` holds unless `d` is to be evaluated again, where
    `RI` are the relations, and `b` whether its clauses were satisfied.  `E` are the
    rows of the events. -/
structure Inv (G : Setup R V) (H : ℕ → engine.Def V → Table V R → Prop)
    (Fr : Draft.Interpretation G.S.voc → Bool → ℕ → engine.Def V → Table V R → Prop)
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
    (Fr : Draft.Interpretation S.voc → Bool → ℕ → engine.Def V → Table V R → Prop) : Prop :=
  ∀ RI RI' b i d t, (∀ p ∈ defReads d, RI p = RI' p) → Fr RI b i d t → Fr RI' b i d t

/-- If the definition `i` is a live aggregation, its state `live[i]` is right for its table.
    There is an entry for each definition. -/
def LiveH (G : Setup R V) (live : List (Option (engine.Live R))) (i : ℕ) (d : engine.Def V)
    (t : Table V R) : Prop :=
  i < live.length ∧ ∀ l, live[i]? = some (some l) → LiveOk G.S G.cells G.ar G.kinds d l t

/-- The states of all live aggregations are right for their tables. -/
def LiveAll (G : Setup R V) (live : List (Option (engine.Live R))) (rels : List (Relation V R)) : Prop :=
  ∀ (i : ℕ) d t, G.prog.defs.val[i]? = some d → rels[(defName d).val]? = some (.Rows t) →
    LiveH G live i d t

/-- Only aggregations have live states. -/
theorem LiveH.other {G : Setup R V} {live : List (Option (engine.Live R))} {i : ℕ}
    {d : engine.Def V} {t t' : Table V R} (hd : ∀ p f a g v c, d ≠ .Agg p f a g v c)
    (h : LiveH G live i d t) : LiveH G live i d t' := by
  refine ⟨h.1, fun l hl => ?_⟩
  have h' := h.2 l hl
  cases d with
  | Agg p f a g v c => exact absurd rfl (hd p f a g v c)
  | Table => exact h'.elim
  | Lagged => exact h'.elim
  | Let => exact h'.elim

/-- Changing the table of `p`, which is not an aggregation. -/
theorem LiveAll.set {G : Setup R V} {live : List (Option (engine.Live R))}
    {rels : List (Relation V R)} (h : LiveAll G live rels) {p : U32} (t' : Table V R)
    (hp : ∀ (i : ℕ) d, G.prog.defs.val[i]? = some d → defName d = p → ∀ f a g v c q, d ≠ .Agg q f a g v c)
    (hold : ∀ (i : ℕ) d, G.prog.defs.val[i]? = some d → defName d = p → ∃ t, rels[p.val]? = some (.Rows t)) :
    LiveAll G live (rels.set p.val (.Rows t')) := by
  intro i d t hd ht
  by_cases he : defName d = p
  · obtain ⟨t₀, ht₀⟩ := hold i d hd he
    refine LiveH.other (t := t₀) (fun q f a g v c => hp i d hd he f a g v c q) (h i d t₀ hd ?_)
    rw [he]; exact ht₀
  · have hne : (defName d).val ≠ p.val := fun e => he (UScalar.eq_of_val_eq e)
    rw [List.getElem?_set_ne (Ne.symm hne)] at ht
    exact h i d t hd ht

/-- The invariant during a time-point at `τ`: `T` are the tables of the semantics at the
    previous time-point, and `live` the states of the live aggregations. -/
abbrev Mid (G : Setup R V) (τ : ℕ) (T : U32 → Set (ℕ × List V)) (E : U32 → Set (List V))
    (live : List (Option (engine.Live R))) (rels : List (Relation V R)) (dirty active : List Bool) :
    Prop :=
  Inv G (fun i d t => Held G.cells (G.win (defName d)) τ (T (defName d)) d t ∧ LiveH G live i d t)
    (fun RI b _ d t => Fresh G.cells (G.win (defName d)) τ (T (defName d)) RI b d t) E rels dirty active

theorem fresh_isLocal (G : Setup R V) (τ : ℕ) (T : U32 → Set (ℕ × List V)) :
    IsLocal (S := G.S) (fun RI b _ d (t : Table V R) =>
      Fresh G.cells (G.win (defName d)) τ (T (defName d)) RI b d t) :=
  fun _ _ _ _ _ _ h hF => hF.local h

variable {G : Setup R V}

theorem lt_of_getElem?_eq {α : Type} {l l' : List α} {i : ℕ} (h : l'[i]? = l[i]?) (hi : i < l.length) :
    i < l'.length := by
  rw [List.getElem?_eq_getElem hi] at h; exact (List.getElem?_eq_some_iff.1 h).1

/-- The clauses that a definition reads, during a time-point. -/
theorem Good.reads (hG : Good G) {rels : List (Relation V R)} (hk : SameKinds G.kinds rels) {d : engine.Def V}
    (hd : d ∈ G.prog.defs.val) : ∀ c ∈ defClauses d, ReadsOk G.S rels rels.length c :=
  fun c hc => (hG.bodyReads d hd c hc).rels hk

theorem Held.rows {cells : R → List V} {win : Option (ℕ × Option ℕ)} {τ : ℕ} {X : Set (ℕ × List V)}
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
    {Fr : Draft.Interpretation G.S.voc → Bool → ℕ → engine.Def V → Table V R → Prop}
    {E : U32 → Set (List V)} {rels : List (Relation V R)} {dirty active : List Bool}
    (M : Inv G H Fr E rels dirty active) :
    RelsOk G.cells rels (interp G rels) := by
  refine relsOk_denote hG.ordered M.kinds hG.tests ?_ hG.testReads hG.checks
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
    {Fr : Draft.Interpretation G.S.voc → Bool → ℕ → engine.Def V → Table V R → Prop}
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
    {Fr : Draft.Interpretation G.S.voc → Bool → ℕ → engine.Def V → Table V R → Prop}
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
    {Fr Fr' : Draft.Interpretation G.S.voc → Bool → ℕ → engine.Def V → Table V R → Prop}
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
    {live live' : List (Option (engine.Live R))}
    {rels : List (Relation V R)} {dirty active dirty' active' : List Bool}
    (M : Mid G τ T E live rels dirty active) {p : U32} {t t' : Table V R}
    (ht : rels[p.val]? = some (.Rows t)) (hw : t'.width = t.width)
    (hc : (∃ d ∈ G.prog.defs.val, defName d = p) → t'.changed = false)
    (hl : dirty'.length = dirty.length) (hl' : active'.length = active.length)
    {rs : alloc.vec.Vec Usize} (hrs : G.prog.readers.val[p.val]? = some rs)
    (hreads : ∀ j : ℕ, dirty'[j]? = some false → t'.rows = t.rows ∨ ¬ ∃ r ∈ rs.val, r.val = j)
    (hother : ∀ (j : ℕ) d, G.prog.defs.val[j]? = some d → defName d ≠ p → live'[j]? = live[j]? ∧
      (dirty'[j]? = some false → dirty[j]? = some false ∧ active'[j]? = active[j]?))
    (hdef : ∀ (j : ℕ) d, G.prog.defs.val[j]? = some d → defName d = p →
      (Held G.cells (G.win p) τ (T p) d t' ∧ LiveH G live' j d t') ∧
      ∀ b, dirty'[j]? = some false → active'[j]? = some b →
        Fresh G.cells (G.win p) τ (T p) (interp G rels) b d t')
    (hev : (∀ d ∈ G.prog.defs.val, defName d ≠ p) → Plain G.cells t' (E' p))
    (hE : ∀ q, q ≠ p → E' q = E q) :
    Mid G τ T E' live' (rels.set p.val (.Rows t')) dirty' active' := by
  refine Inv.step hG (fresh_isLocal G τ T) M ht hw hc hl hl' hrs hreads ?_ ?_ ?_ hev hE
  · by_cases h : ∃ d ∈ G.prog.defs.val, defName d = p
    · obtain ⟨d, hd, he⟩ := h
      obtain ⟨i, hi⟩ := List.getElem?_of_mem hd
      exact (hdef i d hi he).1.1.rows
    · exact (hev fun d hd he => h ⟨d, hd, he⟩).rows.1
  · intro j d t₁ hd hne _
    have h₁ := (hother j d hd hne).1
    refine ⟨fun h => ⟨h.1, lt_of_getElem?_eq h₁ h.2.1, fun l hl => h.2.2 l (by rw [← h₁]; exact hl)⟩, fun hj =>
      ⟨((hother j d hd hne).2 hj).1, ((hother j d hd hne).2 hj).2, fun _ _ => id⟩⟩
  · intro j d hd he
    subst he
    exact hdef j d hd rfl

/-! ### Evaluating the definitions again -/

section
variable (K : coll.Key V) (I : coll.Tuple R V) (J : coll.Functions F V)
  (hR : Rowlike I G.cells) {funs : F} (hf : Lawful J funs G.S) (hG : Good G)
include hR hf hG

omit hR hf hG in
theorem LiveOk.take {d : engine.Def V} {l : engine.Live R} {t t' : Table V R}
    (h : LiveOk G.S G.cells G.ar G.kinds d l t)
    (hT : ∀ s₀ s, Tab G.cells t s₀ s → Tab G.cells t' s₀ s) (hw : t'.window = t.window)
    (hj : t'.journal = t.journal) : LiveOk G.S G.cells G.ar G.kinds d l t' := by
  cases d with
  | Agg => exact { h with table := Plain.take h.table hT hw hj }
  | Table => exact h.elim
  | Lagged => exact h.elim
  | Let => exact h.elim

omit hR hf hG in
theorem Inv.rows_of_kind {H : ℕ → engine.Def V → Table V R → Prop}
    {Fr : Draft.Interpretation G.S.voc → Bool → ℕ → engine.Def V → Table V R → Prop}
    {E : U32 → Set (List V)} {rels : List (Relation V R)} {dirty active : List Bool}
    (M : Inv G H Fr E rels dirty active) {q : U32} {t₀ : Table V R}
    (h : G.kinds[q.val]? = some (.Rows t₀)) : ∃ t, rels[q.val]? = some (.Rows t) := by
  have hlt := (List.getElem?_eq_some_iff.1 h).1
  rw [M.kinds.1] at hlt
  have := M.kinds.2 _ _ _ h (List.getElem?_eq_getElem hlt)
  cases e : rels[q.val] with
  | Rows t' => exact ⟨t', by rw [List.getElem?_eq_getElem hlt, e]⟩
  | Test a c => rw [e] at this; exact this.elim
  | Check f => rw [e] at this; exact this.elim

theorem refresh_one_spec {e : engine.Engine V R} {τ : ℕ} {T : U32 → Set (ℕ × List V)}
    {E : U32 → Set (List V)} (M : Mid G τ T E e.live.val e.rels.val e.dirty.val e.active.val)
    (i : Usize) (hlt : i.val < G.prog.defs.val.length) (hnl : ∀ d, G.prog.defs.val[i.val]? = some d → ¬ isLagged d)
    (hi : ∀ j < i.val, ∀ d, G.prog.defs.val[j]? = some d → ¬ isLagged d → e.dirty.val[j]? ≠ some true) :
    Ret (engine.Engine.refresh_one K I J e G.prog funs i) fun e' =>
      (∃ rels dirty active live,
        e' = { e with rels := rels, dirty := dirty, active := active, live := live }) ∧
      Mid G τ T E e'.live.val e'.rels.val e'.dirty.val e'.active.val ∧
      ∀ j < i.val + 1, ∀ d, G.prog.defs.val[j]? = some d → ¬ isLagged d →
        e'.dirty.val[j]? ≠ some true := by
  unfold engine.Engine.refresh_one
  refine (index_mut_ret e.dirty i (by rw [M.dirtyLen]; exact hlt)).bind ?_
  rintro ⟨_, back₁⟩ ⟨hd₁, hback₁⟩
  obtain ⟨_, ht'⟩ := M.table hG (List.getElem_mem hlt)
  refine (index_mut_ret e.live i (M.defs i.val _ _ (List.getElem?_eq_getElem hlt) ht').1.2.1).bind ?_
  rintro ⟨o, back₄⟩ ⟨ho, hback₄⟩
  dsimp only at hd₁ hback₁ ho hback₄
  -- the definition
  set d := G.prog.defs.val[i.val] with hdd
  have hd : G.prog.defs.val[i.val]? = some d := List.getElem?_eq_getElem hlt
  have hidx := index_eq G.prog.defs i hlt
  have hok := hG.defOk d (List.mem_of_getElem? hd)
  have hrels := M.relsOk hG
  obtain ⟨t, ht⟩ := M.table hG (List.mem_of_getElem? hd)
  obtain ⟨⟨hheld, hlive⟩, _⟩ := M.defs i.val d t hd ht
  have hwd : DefOk G.S t.width.val d := by rw [M.width _ _ ht]; exact hok
  -- evaluate it, or bring its live aggregation up to date
  refine Ret.bind (p := fun x : alloc.vec.Vec (Relation V R) × alloc.vec.Vec Bool × Bool ×
      Option (engine.Live R) => x.2.1 = back₁ false ∧ ∃ t₁,
      x.1.val = e.rels.val.set (defName d).val (.Rows t₁) ∧
      Fresh G.cells (G.win (defName d)) τ (T (defName d)) (interp G e.rels.val) x.2.2.1 d t₁ ∧
      t₁.width = t.width ∧ Quiet t t₁ ∧
      ∀ l, x.2.2.2 = some l → LiveOk G.S G.cells G.ar G.kinds d l t₁) ?_ ?_
  · cases o with
    | none =>
      dsimp only
      refine rgo hidx ?_
      refine (evaluate_spec K I J hR hf hrels d ht hwd (hG.reads M.kinds (List.mem_of_getElem? hd)) hheld ?_).bind ?_
      · rintro ⟨p, xs, a, b, c, h⟩; exact hnl d hd (by rw [h]; trivial)
      rintro ⟨b, v⟩ ⟨t₁, hv, hF, hw₁, hq₁⟩
      exact ret_ok.2 ⟨rfl, t₁, hv, hF, hw₁, hq₁, fun l hl => by cases hl⟩
    | some l =>
      dsimp only
      refine rgo hidx ?_
      have hL := hlive.2 l ho
      show Ret (Bind.bind (engine.update_live K I J e.rels funs d l) _) _
      cases hdc : d with
      | Table => rw [hdc] at hL; exact hL.elim
      | Lagged => rw [hdc] at hL; exact hL.elim
      | Let => rw [hdc] at hL; exact hL.elim
      | Agg p f args groups vars c =>
        rw [hdc] at hL hwd ht
        have hL : LiveAgg G.S G.cells G.ar G.kinds f args groups.val c l t := hL
        obtain ⟨hlen, _, hbd, hargs, hag⟩ := hwd
        obtain ⟨tq, hq⟩ := M.rows_of_kind hL.source.choose_spec
        obtain ⟨Sf, seen, hok', hRq⟩ := hrels l.source (.Rows tq) hq
        have hqw : ∀ r ∈ tq.rows, (G.cells r).length = l.cols.val.length := by
          intro r hr'
          rw [hok'.rows] at hr'
          rw [hok'.width r hr', M.width _ _ hq, hL.width]
        refine (update_live_spec K I J hR hf hargs ht hlen hL hq hqw (hag.live hL.clause hbd)).bind ?_
        rintro ⟨v, l'⟩ ⟨t', hv, hS, hsrc, hcols, hsnap, hL'⟩
        dsimp only at hv hS hsrc hcols hsnap hL'
        refine ret_ok.2 ⟨rfl, t', hv, ?_, hS.width, hS.quiet, fun l₁ hl₁ => ?_⟩
        · show Plain G.cells t' (aggC (interp G e.rels.val) f args groups.val c)
          have hS' : interp G e.rels.val l'.source = G.cells '' ↑l'.snap := by
            rw [hsrc, hRq, hsnap, hok'.rows]
          rw [← resRows_eq (interp G e.rels.val) hR.inj hL'.clause hS' hL'.snap hL'.members hL'.results]
          exact hL'.table
        · cases hl₁; exact hL'
  rintro ⟨v, v1, b, o1⟩ ⟨hv1, t₁, hv, hF, hw₁, hq₁, hlive₁⟩
  dsimp only at hv1 hv hF hw₁ hq₁ hlive₁
  subst hv1
  refine (index_mut_ret e.active i (by rw [M.activeLen]; exact hlt)).bind ?_
  rintro ⟨_, back₂⟩ ⟨ha₁, hback₂⟩
  refine rgo hidx ?_
  refine rgo (defined_eq d) ?_
  refine (table_mut_ret v (defName d) ⟨t₁, by
    rw [hv, getElem?_set_u32 _ _ _ _ (List.getElem?_eq_some_iff.1 ht).1, if_pos rfl]⟩).bind ?_
  rintro ⟨t₂, back₃⟩ ⟨ht₂, hback₃⟩
  have hlt' : (defName d).val < e.rels.val.length := (List.getElem?_eq_some_iff.1 ht).1
  rw [hv, getElem?_set_u32 _ _ _ _ hlt', if_pos rfl] at ht₂
  have ht₂ : t₁ = t₂ := by simpa using ht₂
  subst ht₂
  dsimp only at hback₁ hback₂ hback₃ hback₄ ⊢
  unfold Table.take_changed
  refine rgo rfl ?_
  have hdl : i.val < e.dirty.val.length := (List.getElem?_eq_some_iff.1 hd₁).1
  have hal : i.val < e.active.val.length := (List.getElem?_eq_some_iff.1 ha₁).1
  have hll : i.val < e.live.val.length := (List.getElem?_eq_some_iff.1 ho).1
  have hTk : ∀ s₀ s, Tab G.cells t₁ s₀ s → Tab G.cells { t₁ with changed := false } s₀ s := by
    intro s₀ s hT
    obtain ⟨seen, hok⟩ := hT.ok
    exact ⟨⟨seen, ⟨⟨hok.rows, hok.width, hok.index, hok.feeds, hok.small⟩, hok.window⟩⟩,
      hT.check, hT.rows, hT.obs, hT.rows₀, hT.obs₀⟩
  have hF' : Fresh G.cells (G.win (defName d)) τ (T (defName d)) (interp G e.rels.val) b d
      { t₁ with changed := false } := hF.take hTk rfl rfl
  have hset : ∀ x : Table V R, (back₃ x).val = e.rels.val.set (defName d).val (.Rows x) := by
    intro x; rw [hback₃, hv, List.set_set]
  have hlive' : ∀ j, j ≠ i.val → (back₄ o1).val[j]? = e.live.val[j]? := by
    intro j hj; rw [hback₄, List.getElem?_set, if_neg (Ne.symm hj)]
  have hdef : ∀ {dirty' active' : List Bool}, active'[i.val]? = some b → ∀ (j : ℕ) d',
      G.prog.defs.val[j]? = some d' → defName d' = defName d →
      (Held G.cells (G.win (defName d)) τ (T (defName d)) d' { t₁ with changed := false } ∧
        LiveH G (back₄ o1).val j d' { t₁ with changed := false }) ∧
        ∀ b', dirty'[j]? = some false → active'[j]? = some b' →
          Fresh G.cells (G.win (defName d)) τ (T (defName d)) (interp G e.rels.val) b' d'
            { t₁ with changed := false } := by
    intro dirty' active' ha j d' hd' he
    have : j = i.val := hG.nodup _ _ _ _ hd' hd he
    subst this
    rw [hd] at hd'; cases hd'
    refine ⟨⟨hF'.held, by rw [hback₄, List.length_set]; exact hll, fun l hl => ?_⟩, fun b' _ hb' => ?_⟩
    · rw [hback₄, List.getElem?_set_self hll] at hl
      cases hl
      exact (hlive₁ l rfl).take hTk rfl rfl
    · rw [ha] at hb'; cases hb'; exact hF'
  have hother₀ : ∀ (j : ℕ) d', G.prog.defs.val[j]? = some d' → defName d' ≠ defName d → j ≠ i.val := by
    rintro j d' hdj hne rfl; rw [hd] at hdj; cases hdj; exact hne rfl
  have hev : (∀ d' ∈ G.prog.defs.val, defName d' ≠ defName d) →
      Plain G.cells { t₁ with changed := false } (E (defName d)) :=
    fun h => absurd rfl (h d (List.mem_of_getElem? hd))
  have hnl' := hnl d hd
  refine rgo_if (fun hch => ?_) (fun hch => ?_)
  · -- the readers are to be evaluated again
    refine rgo (x := UScalar.cast .Usize (defName d)) rfl ?_
    refine (index_ret G.prog.readers _ (by
      rw [cast_val, hG.readersLen, M.kinds.1]; exact (List.getElem?_eq_some_iff.1 ht).1)).bind fun rs hrs => ?_
    rw [cast_val] at hrs
    refine (mark_spec _ rs (by
      rw [hback₁, List.length_set, M.dirtyLen]; exact hG.readersOk rs (List.mem_of_getElem? hrs))).bind ?_
    rintro dirty' ⟨hdl', hd'⟩
    rw [hback₁] at hdl'
    rw [hback₁, List.length_set] at hd'
    have hlater := hG.later i.val d rs hd hnl' hrs
    refine ret_ok.2 ⟨⟨_, _, _, _, rfl⟩, ?_, ?_⟩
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
      · intro j d' hdj hne
        have hji := hother₀ j d' hdj hne
        refine ⟨hlive' j hji, fun hj => ⟨?_, by rw [List.getElem?_set, if_neg (Ne.symm hji)]⟩⟩
        have hjl : j < e.dirty.val.length := by
          have := (List.getElem?_eq_some_iff.1 hj).1
          rw [hdl', List.length_set] at this; exact this
        have h₁ := (hd' j).not.1 (by rw [hj]; simp)
        rw [List.getElem?_set, if_neg (Ne.symm hji)] at h₁
        have h₂ : e.dirty.val[j]? ≠ some true := fun h => h₁ (Or.inl h)
        rw [List.getElem?_eq_getElem hjl] at h₂ ⊢
        cases h₃ : e.dirty.val[j] with
        | false => rfl
        | true => rw [h₃] at h₂; exact absurd rfl h₂
    · intro j hj d' hdj hnlj h
      dsimp only at h
      rcases (hd' j).1 h with h | ⟨r, hr, he, _⟩
      · rw [List.getElem?_set] at h
        split_ifs at h with h₁
        · cases h
        · exact hi j (by omega) d' hdj hnlj h
      · have := hlater r hr d' (by rw [he]; exact hdj) hnlj; omega
  · have hch : t₁.changed = false := by
      have hch : ¬ t₁.changed = true := hch
      simpa using hch
    have hrows := (hq₁ hch).2
    refine ret_ok.2 ⟨⟨_, _, _, _, rfl⟩, ?_, ?_⟩
    · dsimp only
      rw [hset, hback₂, hback₁]
      obtain ⟨rs, hrs⟩ := M.hasReaders hG ht
      refine M.step hG ht hw₁ (fun _ => rfl) (by rw [List.length_set]) (by rw [List.length_set]) hrs
        (fun _ _ => Or.inl hrows) ?_ (hdef (by rw [List.getElem?_set, if_pos rfl, if_pos hal])) hev
        (fun _ _ => rfl)
      intro j d' hdj hne
      have hji := hother₀ j d' hdj hne
      refine ⟨hlive' j hji, fun hj => ?_⟩
      rw [List.getElem?_set, if_neg (Ne.symm hji)] at hj
      exact ⟨hj, by rw [List.getElem?_set, if_neg (Ne.symm hji)]⟩
    · intro j hj d' hdj hnlj h
      dsimp only at h
      rw [hback₁, List.getElem?_set] at h
      split_ifs at h with h₁
      · cases h
      · exact hi j (by omega) d' hdj hnlj h

/-- `e'` is `e` with other relations, other definitions to evaluate, and other states of
    live aggregations. -/
def SameEvents (e e' : engine.Engine V R) : Prop :=
  ∃ rels dirty active live, e' = { e with rels := rels, dirty := dirty, active := active, live := live }

omit hR hf hG in
theorem SameEvents.refl (e : engine.Engine V R) : SameEvents e e := ⟨_, _, _, _, rfl⟩
omit hR hf hG in
theorem SameEvents.trans {e₁ e₂ e₃ : engine.Engine V R} (h : SameEvents e₁ e₂)
    (h' : SameEvents e₂ e₃) : SameEvents e₁ e₃ := by
  obtain ⟨_, _, _, _, rfl⟩ := h; obtain ⟨_, _, _, _, rfl⟩ := h'; exact ⟨_, _, _, _, rfl⟩

/-- All definitions have been evaluated, apart from lagged tables, which `commit` fills. -/
def Clean (G : Setup R V) (e : engine.Engine V R) : Prop :=
  ∀ (j : ℕ) d, G.prog.defs.val[j]? = some d → ¬ isLagged d → e.dirty.val[j]? ≠ some true

theorem refresh_spec {e : engine.Engine V R} {τ : ℕ} {T : U32 → Set (ℕ × List V)}
    {E : U32 → Set (List V)} (M : Mid G τ T E e.live.val e.rels.val e.dirty.val e.active.val) :
    Ret (engine.Engine.refresh K I J e G.prog funs) fun e' =>
      SameEvents e e' ∧ Mid G τ T E e'.live.val e'.rels.val e'.dirty.val e'.active.val ∧ Clean G e' := by
  unfold engine.Engine.refresh engine.Engine.refresh_loop
  refine Ret.vec_loop G.prog.defs (fun n (e' : engine.Engine V R) => SameEvents e e' ∧
    Mid G τ T E e'.live.val e'.rels.val e'.dirty.val e'.active.val ∧
    ∀ j < n, ∀ d, G.prog.defs.val[j]? = some d → ¬ isLagged d → e'.dirty.val[j]? ≠ some true) _
    ?_ ?_ ⟨.refl e, M, by simp⟩
  · rintro e₁ i h ⟨hS, hM, hi⟩
    unfold engine.Engine.refresh_loop.body
    simp only [(lt_len _ i).2 h, if_true]
    refine (index_ret e₁.dirty i (by rw [hM.dirtyLen]; exact h)).bind fun b hb => ?_
    have hd : G.prog.defs.val[i.val]? = some G.prog.defs.val[i.val] := List.getElem?_eq_getElem h
    refine Ret.bind (p := fun e₂ : engine.Engine V R => SameEvents e₁ e₂ ∧
      Mid G τ T E e₂.live.val e₂.rels.val e₂.dirty.val e₂.active.val ∧
      ∀ j < i.val + 1, ∀ d, G.prog.defs.val[j]? = some d → ¬ isLagged d →
        e₂.dirty.val[j]? ≠ some true) ?_ ?_
    · refine rgo_if (fun hbt => ?_) (fun hbf => ?_)
      · refine rgo (index_eq _ i h) ?_
        unfold engine.is_lagged
        cases hdi : G.prog.defs.val[i.val] with
        | Lagged p xs a b' c =>
          refine rgo (x := true) rfl ?_
          simp only [if_true]
          refine ret_ok.2 ⟨.refl _, hM, fun j hj d hdj hnl => ?_⟩
          by_cases e' : j = i.val
          · subst e'; rw [hdi] at hd; rw [hd] at hdj; cases hdj; exact absurd trivial hnl
          · exact hi j (by omega) d hdj hnl
        | _ =>
          refine rgo (x := false) rfl ?_
          simp only [Bool.false_eq_true, if_false]
          refine refresh_one_spec K I J hR hf hG hM i h ?_ hi
          intro d hd'; rw [hd, hdi] at hd'; cases hd'; exact id
      · refine ret_ok.2 ⟨.refl _, hM, fun j hj d hdj hnl => ?_⟩
        by_cases e' : j = i.val
        · subst e'; rw [hb]; simpa using hbf
        · exact hi j (by omega) d hdj hnl
    · rintro e₂ ⟨hS₂, hM₂, hi₂⟩
      exact (ret_succ i).bind fun j hj => ret_ok.2 ⟨hj, hS.trans hS₂, hM₂, hi₂⟩
  · rintro e₁ i ⟨hS, hM, hi⟩ h
    unfold engine.Engine.refresh_loop.body
    simp only [(lt_len _ i).not.2 h, if_false]
    refine ret_ok.2 ⟨hS, hM, fun j d hdj hnl => ?_⟩
    exact hi j (List.getElem?_eq_some_iff.1 hdj).1 d hdj hnl

end

end EnfflashCore
