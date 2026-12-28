/-
  What the relations of the engine mean, and which definitions a change affects.
-/
import EnfflashCore.Eval
import EnfflashCore.Support

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace EnfflashCore
open Aeneas Aeneas.Std Result ControlFlow
open enfflash_core enfflash_core.eval enfflash_core.engine
open Classical

variable {R V F : Type} {S : Sem V}

/-! ### Clauses depend on what they read -/

theorem filter_abs_local {RI RI' : Draft.Interpretation S.voc} (v : Val V) : ∀ (f : eval.Filter V),
    (∀ p ∈ freads f, RI p = RI' p) → ((Filter.abs S f).holds RI v ↔ (Filter.abs S f).holds RI' v)
  | .True, _ => Iff.rfl
  | .False, _ => Iff.rfl
  | .Pred p ts, h => by
    simp only [Filter.abs, Draft.Filter.holds]; rw [h p rfl]
  | .And f g, h => by
    simp only [Filter.abs, Draft.Filter.holds]
    rw [filter_abs_local v f fun p hp => h p (Or.inl hp), filter_abs_local v g fun p hp => h p (Or.inr hp)]
  | .Or f g, h => by
    simp only [Filter.abs, Draft.Filter.holds]
    rw [filter_abs_local v f fun p hp => h p (Or.inl hp), filter_abs_local v g fun p hp => h p (Or.inr hp)]
  | .Not f, h => by
    simp only [Filter.abs, Draft.Filter.holds]; rw [filter_abs_local v f h]

theorem joinAll_local {RI RI' : Draft.Interpretation S.voc} (κ : List (eval.Atom V)) :
    ∀ (A : Set (Val V)), (∀ p args, eval.Atom.Pred p args ∈ κ → RI p = RI' p) →
      joinAll RI A κ = joinAll RI' A κ := by
  induction κ with
  | nil => intro _ _; rfl
  | cons γ κ ih =>
    intro A h
    have hγ : atomSem (Voc := S.voc) RI (Atom.abs S γ) = atomSem (Voc := S.voc) RI' (Atom.abs S γ) := by
      cases γ with
      | Pred p args => simp only [Atom.abs, atomSem, Draft.Atom.holds]; rw [h p args (by simp)]
      | Eq x v => rfl
    show joinAll RI _ κ = joinAll RI' _ κ
    simp only [hγ]
    exact ih _ fun p args hp => h p args (by simp [hp])

theorem clauseSem_local {RI RI' : Draft.Interpretation S.voc} (c : eval.Clause V)
    (h : ∀ p ∈ creads c, RI p = RI' p) : clauseSem RI c = clauseSem RI' c := by
  have hf : ∀ v, (Filter.abs S c.filter).holds RI v ↔ (Filter.abs S c.filter).holds RI' v :=
    fun v => filter_abs_local v c.filter fun p hp => h p (Or.inr hp)
  unfold clauseSem
  split_ifs
  · ext v; exact and_congr_right fun _ => hf v
  · ext v
    refine and_congr (exists_congr fun κ => and_congr_right fun hκ => ?_) (hf v)
    rw [joinAll_local κ.val _ fun p args hp => h p (Or.inl ⟨κ, hκ, args, hp⟩)]

/-! ### The meaning of relations -/

theorem satE_local {RI RI' : Draft.Interpretation S.voc} (E : Val V) (c : eval.Clause V)
    (h : ∀ p ∈ creads c, RI p = RI' p) : Sat RI E c ↔ Sat RI' E c := by
  have hf : ∀ v, (Filter.abs S c.filter).holds RI v ↔ (Filter.abs S c.filter).holds RI' v :=
    fun v => filter_abs_local v c.filter fun p hp => h p (Or.inr hp)
  unfold Sat
  split_ifs
  · exact hf E
  · refine exists_congr fun κ => and_congr_right fun hκ => ?_
    rw [joinAll_local κ.val _ fun p args hp => h p (Or.inl ⟨κ, hκ, args, hp⟩)]
    exact exists_congr fun u => and_congr_right fun _ => hf u

theorem testRows_local {RI RI' : Draft.Interpretation S.voc} (params : List (eval.Arg V))
    (c : eval.Clause V) (h : ∀ p ∈ creads c, RI p = RI' p) : testRows RI params c = testRows RI' params c := by
  ext row
  exact exists_congr fun E => and_congr_right fun _ => satE_local E c h

/-- A filter let: its number, parameters and clause. -/
abbrev TestDef (V : Type) := U32 × List (eval.Arg V) × eval.Clause V

def testDefn (S : Sem V) (t : TestDef V) : Defn S.voc :=
  ⟨t.1, fun RI => testRows RI t.2.1 t.2.2, creads t.2.2,
    fun RI RI' h => testRows_local t.2.1 t.2.2 h⟩

/-- The interpretation in which the relations have the given `rows`, and filter lets hold
    accordingly. -/
def denote (S : Sem V) (ts : List (TestDef V)) (rows : U32 → Set (List V)) :
    Draft.Interpretation S.voc :=
  evalDefs (ts.map (testDefn S)) rows

/-- `q` depends on `p`, through filter lets. -/
inductive Dep (ts : List (TestDef V)) : U32 → U32 → Prop
  | refl (p : U32) : Dep ts p p
  | step {q r p : U32} {params : List (eval.Arg V)} {c : eval.Clause V} :
      (q, params, c) ∈ ts → r ∈ creads c → Dep ts r p → Dep ts q p

section
variable {ts : List (TestDef V)} (ho : Ordered (ts.map (testDefn S)))
include ho

theorem denote_other (rows : U32 → Set (List V)) {p : U32} (hp : ∀ t ∈ ts, t.1 ≠ p) :
    denote S ts rows p = rows p :=
  evalDefs_other _ _ _ (by
    intro d hd
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hd
    exact hp t ht)

theorem denote_test (rows : U32 → Set (List V)) {t : TestDef V} (ht : t ∈ ts) :
    denote S ts rows t.1 = testRows (denote S ts rows) t.2.1 t.2.2 :=
  evalDefs_eq _ _ ho (testDefn S t) (List.mem_map_of_mem ht)

theorem ordered_split : ∀ {l l' : List (Defn S.voc)} {d : Defn S.voc}, Ordered (l ++ d :: l') →
    ∀ d' ∈ d :: l', d'.name ∉ d.reads
  | [], l', d, h => by
    intro d' hd'
    rcases List.mem_cons.1 hd' with rfl | hd'
    · exact h.1
    · exact (h.2.1 d' hd').2
  | _ :: l, l', d, h => ordered_split (l := l) h.2.2

/-- If the relations that `q` depends on have the same rows, then `q` does. -/
theorem denote_local {rows rows' : U32 → Set (List V)} :
    ∀ (q : U32), (∀ p, Dep ts q p → rows p = rows' p) → denote S ts rows q = denote S ts rows' q := by
  -- by induction on the place of `q` among the filter lets
  have key : ∀ (n : ℕ) (l l' : List (TestDef V)), ts = l ++ l' → l.length = n → ∀ q,
      (∀ t ∈ l', t.1 ≠ q) → (∀ p, Dep ts q p → rows p = rows' p) →
      denote S ts rows q = denote S ts rows' q := by
    intro n
    induction n with
    | zero =>
      intro l l' hl hn q hq h
      have : l = [] := List.length_eq_zero_iff.1 hn
      subst this
      have hl : ts = l' := hl
      rw [denote_other ho rows (by rw [hl]; exact hq), denote_other ho rows' (by rw [hl]; exact hq)]
      exact h q (.refl q)
    | succ n ih =>
      intro l l' hl hn q hq h
      obtain ⟨l₀, t, rfl⟩ : ∃ l₀ t, l = l₀ ++ [t] := by
        rcases List.eq_nil_or_concat l with h | ⟨l₀, t, h⟩
        · subst h; simp at hn
        · exact ⟨l₀, t, by rw [h, List.concat_eq_append]⟩
      have hl₀ : ts = l₀ ++ t :: l' := by rw [hl]; simp
      have hn₀ : l₀.length = n := by simpa using hn
      by_cases e : t.1 = q
      · subst e
        have ht : t ∈ ts := by rw [hl₀]; simp
        rw [denote_test ho rows ht, denote_test ho rows' ht]
        rw [testRows_local t.2.1 t.2.2 fun r hr => ?_]
        refine ih l₀ (t :: l') hl₀ hn₀ r ?_ ?_
        · intro t' ht' he
          have hsplit : Ordered (l₀.map (testDefn S) ++ testDefn S t :: l'.map (testDefn S)) := by
            have := ho; rw [hl₀] at this; simpa using this
          refine ordered_split ho hsplit (testDefn S t') ?_ (by
            show t'.1 ∈ creads t.2.2; rw [he]; exact hr)
          rcases List.mem_cons.1 ht' with rfl | ht'
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_map_of_mem ht')
        · intro p hp; exact h p (.step ht hr hp)
      · refine ih l₀ (t :: l') hl₀ hn₀ q ?_ h
        intro t' ht'
        rcases List.mem_cons.1 ht' with rfl | ht'
        · exact e
        · exact hq t' ht'
  intro q h
  exact key ts.length ts [] (by simp) rfl q (by simp) h

end

/-! ### The relations of the engine -/

/-- The relations have the kinds that `kinds` says; filter lets and tests are the same. -/
def SameKinds (kinds rels : List (Relation V R)) : Prop :=
  kinds.length = rels.length ∧ ∀ (i : ℕ) (r r' : Relation V R), kinds[i]? = some r → rels[i]? = some r' →
    match r, r' with
    | .Rows _, .Rows _ => True
    | .Test a c, .Test a' c' => a = a' ∧ c = c'
    | .Check f, .Check f' => f = f'
    | _, _ => False

theorem IsRows.same {kinds rels : List (Relation V R)} (hk : SameKinds kinds rels) {p : U32} (h : IsRows kinds p) :
    IsRows rels p := by
  have hlt := h.lt
  obtain ⟨t, ht⟩ := h
  rw [hk.1] at hlt
  have := hk.2 p.val _ _ ht (List.getElem?_eq_getElem hlt)
  unfold IsRows
  rw [List.getElem?_eq_getElem hlt]
  cases h : rels[p.val] with
  | Rows t => exact ⟨t, rfl⟩
  | Test a c => rw [h] at this; exact this.elim
  | Check f => rw [h] at this; exact this.elim

theorem ReadsOk.same {kinds rels : List (Relation V R)} (hk : SameKinds kinds rels) {n : ℕ} {c : eval.Clause V}
    (h : ReadsOk S kinds n c) : ReadsOk S rels n c :=
  ⟨fun κ hκ p args ha => (h.guards κ hκ p args ha).same hk, h.filter, h.terms⟩

theorem ReadsOk.rels {kinds rels : List (Relation V R)} (hk : SameKinds kinds rels) {c : eval.Clause V}
    (h : ReadsOk S kinds kinds.length c) : ReadsOk S rels rels.length c := by
  have := h.same hk; rwa [hk.1] at this

/-- The filter lets among `kinds` are `ts`. -/
def TestsAre (kinds : List (Relation V R)) (ts : List (TestDef V)) : Prop :=
  ∀ (q : U32) a c, (q, a, c) ∈ ts ↔ ∃ a', a = a'.val ∧ kinds[q.val]? = some (.Test a' c)

/-- `t` has the rows `rows`. -/
def HasRows (cells : R → List V) (t : table.Table V R) (rows : Set (List V)) : Prop :=
  ∃ (Sf : Finset R) (seen : List (Set R)), RowsOk cells t Sf seen ∧ rows = cells '' ↑Sf

/-- `rows` says what the relations other than filter lets contain. -/
def RowsAre (cells : R → List V) (S : Sem V) (rels : List (Relation V R)) (rows : U32 → Set (List V)) :
    Prop :=
  ∀ (p : U32) r, rels[p.val]? = some r → match r with
    | .Rows t => HasRows cells t (rows p)
    | .Test _ _ => True
    | .Check f => rows p = S.test f

/-- Then the relations represent the interpretation `denote S ts rows`. -/
theorem relsOk_denote {cells : R → List V} {ts : List (TestDef V)} (ho : Ordered (ts.map (testDefn S)))
    {kinds rels : List (Relation V R)} (hk : SameKinds kinds rels) (ht : TestsAre kinds ts)
    {rows : U32 → Set (List V)} (hr : RowsAre cells S rels rows)
    (hreads : ∀ (p : U32) a c, kinds[p.val]? = some (.Test a c) → ReadsOk S kinds p.val c)
    (hchecks : ∀ (p : U32) f, kinds[p.val]? = some (.Check f) → S.tdom f) :
    RelsOk cells rels (denote S ts rows) := by
  intro p r hp
  have hlt : p.val < kinds.length := by rw [hk.1]; exact (List.getElem?_eq_some_iff.1 hp).1
  have hk' := hk.2 p.val _ r (List.getElem?_eq_getElem hlt) hp
  have hother : (∀ a c, r ≠ .Test a c) → denote S ts rows p = rows p := by
    intro hne
    refine denote_other ho rows fun t htt he => ?_
    obtain ⟨q, a, c⟩ := t
    have he : q = p := he
    subst he
    obtain ⟨a', _, h⟩ := (ht q a c).1 htt
    rw [List.getElem?_eq_getElem hlt] at h
    rw [Option.some.inj h] at hk'
    cases r with
    | Rows t => exact hk'
    | Check f => exact hk'
    | Test a₁ c₁ => exact hne _ _ rfl
  cases r with
  | Rows t =>
    obtain ⟨Sf, seen, h, he⟩ := hr p _ hp
    exact ⟨Sf, seen, h, by rw [hother (by intro a c h; cases h)]; exact he⟩
  | Check f =>
    have := hr p _ hp
    show denote S ts rows p = S.test f ∧ S.tdom f
    refine ⟨by rw [hother (by intro a c h; cases h)]; exact this, hchecks p f ?_⟩
    rw [List.getElem?_eq_getElem hlt]
    cases h : kinds[p.val] with
    | Rows t => rw [h] at hk'; exact hk'.elim
    | Check f' => rw [h] at hk'; rw [show f' = f from hk']
    | Test a c => rw [h] at hk'; exact hk'.elim
  | Test a c =>
    have hkp : kinds[p.val]? = some (.Test a c) := by
      rw [List.getElem?_eq_getElem hlt]
      cases h : kinds[p.val] with
      | Rows t => rw [h] at hk'; exact hk'.elim
      | Check f => rw [h] at hk'; exact hk'.elim
      | Test a₁ c₁ => rw [h] at hk'; rw [hk'.1, hk'.2]
    exact ⟨denote_test ho rows (t := (p, a.val, c)) ((ht p a.val c).2 ⟨a, rfl, hkp⟩), (hreads p a c hkp).same hk⟩

end EnfflashCore
