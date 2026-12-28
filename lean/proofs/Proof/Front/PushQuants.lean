/-
  **`pushQuants` keeps the meaning** (`push_equiv`): `pushQuants qs f` is equivalent to the
  quantifiers `qs` applied to `f`.  `sortQuants` splits the innermost block of quantifiers of one
  kind (`sortQuants_spec`) into those over a variable free in exactly one of the formulas (pushed
  into it) and the others; mini-scoping (`Front/Quant.lean`) does the rest.
-/
import Proof.Front.Quant
import Proof.Front.QuantFv

namespace EnfflashVerified.Front
open Draft (Vocabulary Term Formula Str Interval)
open Efc

set_option linter.unusedSectionVars false

variable {ν : Type} [VarLike ν] [LawfulBEq ν]

/-- The number of formulas of `fs` with `x` free. -/
def cnt (fs : List (G ν)) (x : ν) : ℕ := (fs.filter fun f => (fv f).contains x).length

/-- What `sortQuants` returns: the quantifiers `P ++ Bl`, `Bl` of one kind `b` (that of `only`),
    split into those over variables free in two formulas or more (kept, after `P`) and those
    free in one (pushed). -/
def SortSpec (onl : Option Bool) (quants : List (Bool × ν)) (fs : List (G ν))
    (g o : List (Bool × ν)) : Prop :=
  ∃ b P Bl, quants = P ++ Bl ∧ (∀ q ∈ Bl, q.1 = b) ∧ (∀ c, onl = some c → c = b) ∧
    g = P ++ Bl.filter (fun q => 2 ≤ cnt fs q.2) ∧ o = Bl.filter (fun q => cnt fs q.2 = 1)

theorem sortQuants_fold (onl : Option Bool) (fs : List (G ν)) : ∀ (qs : List (Bool × ν)),
    let r := qs.foldr (fun (b, x) (glob, one, cont, bOpt) =>
      let bOpt := some (bOpt.getD b)
      if cont && bOpt == some b then
        match (fs.filter fun f => (fv f).contains x).length with
        | 0 => (glob, one, true, bOpt)
        | 1 => (glob, (b, x) :: one, true, bOpt)
        | _ => ((b, x) :: glob, one, true, bOpt)
      else ((b, x) :: glob, one, false, bOpt)) ([], [], true, onl)
    ∃ b P Bl, qs = P ++ Bl ∧ (∀ q ∈ Bl, q.1 = b) ∧ (∀ c, onl = some c → c = b) ∧
      r.1 = P ++ Bl.filter (fun q => 2 ≤ cnt fs q.2) ∧ r.2.1 = Bl.filter (fun q => cnt fs q.2 = 1) ∧
      (r.2.2.1 = true → P = [] ∧ ((Bl = [] ∧ r.2.2.2 = onl) ∨ r.2.2.2 = some b))
  | [] => by
    refine ⟨onl.getD false, [], [], rfl, by simp, fun c h => by simp [h], rfl, rfl, fun _ => ⟨rfl, .inl ⟨rfl, rfl⟩⟩⟩
  | (b0, x) :: qs => by
    obtain ⟨b, P, Bl, hq, hb, honly, h1, h2, h3⟩ := sortQuants_fold onl fs qs
    simp only [List.foldr_cons]
    generalize qs.foldr _ _ = r at h1 h2 h3
    obtain ⟨g, o, c, bo⟩ := r
    simp only at h1 h2 h3
    subst h1 h2
    by_cases hc : (c && some (bo.getD b0) == some b0) = true
    · simp only [hc, if_true]
      simp only [Bool.and_eq_true, beq_iff_eq, Option.some.injEq] at hc
      obtain ⟨hc, hbo⟩ := hc
      obtain ⟨hP, hB⟩ := h3 hc
      subst hP
      -- the block grows, of kind `b0`
      have key : (∀ q ∈ Bl, q.1 = b0) ∧ (∀ c', onl = some c' → c' = b0) := by
        rcases hB with ⟨rfl, rfl⟩ | rfl
        · refine ⟨by simp, fun c' h => ?_⟩
          rw [h] at hbo; simpa using hbo
        · simp only [Option.getD_some] at hbo; subst hbo; exact ⟨hb, honly⟩
      have hcnt : cnt fs x = (fs.filter fun f => (fv f).contains x).length := rfl
      refine ⟨b0, [], (b0, x) :: Bl, by simp [hq], ?_, key.2, ?_⟩
      · intro q hq'; rcases List.mem_cons.1 hq' with rfl | hq'
        · rfl
        · exact key.1 q hq'
      · split
        · rename_i h0
          refine ⟨?_, ?_, fun _ => ⟨rfl, .inr (by rw [hbo])⟩⟩
          · have : cnt fs x = 0 := hcnt.trans h0
            simp [List.filter_cons, this]
          · have : cnt fs x = 0 := hcnt.trans h0
            simp [List.filter_cons, this]
        · rename_i h0
          refine ⟨?_, ?_, fun _ => ⟨rfl, .inr (by rw [hbo])⟩⟩
          · have : cnt fs x = 1 := hcnt.trans h0
            simp [List.filter_cons, this]
          · have : cnt fs x = 1 := hcnt.trans h0
            simp [List.filter_cons, this]
        · rename_i n h0 h1'
          have h2' : 2 ≤ cnt fs x := by
            rw [hcnt]
            rcases Nat.lt_or_ge (List.filter (fun f => (fv f).contains x) fs).length 2 with h | h
            · interval_cases hl : (List.filter (fun f => (fv f).contains x) fs).length
              · exact absurd rfl h0
              · exact absurd rfl h1'
            · exact h
          refine ⟨?_, ?_, fun _ => ⟨rfl, .inr (by rw [hbo])⟩⟩
          · simp [List.filter_cons, h2']
          · simp only [List.filter_cons]; rw [if_neg (by simp; omega)]
    · simp only [hc, if_false, Bool.false_eq_true]
      exact ⟨b, (b0, x) :: P, Bl, by simp [hq], hb, honly, rfl, rfl, fun h => absurd h (by simp)⟩

theorem sortQuants_spec (onl : Option Bool) (quants : List (Bool × ν)) (fs : List (G ν)) :
    SortSpec onl quants fs (sortQuants onl quants fs).1 (sortQuants onl quants fs).2 := by
  obtain ⟨b, P, Bl, h1, h2, h3, h4, h5, -⟩ := sortQuants_fold onl fs quants
  exact ⟨b, P, Bl, h1, h2, h3, h4, h5⟩

/-! ### The translation of the pieces -/

section
variable {V : Type} {S : EnfflashCore.Sem V} (N : Names ν V)

/-- The quantifiers, on numbers of variables. -/
def qE (qs : List (Bool × ν)) : List (Bool × Aeneas.Std.U32) := qs.map fun q => (q.1, N.var q.2)

/-- `∃B` or `∀B`. -/
def blk {Voc : Vocabulary} (b : Bool) (B : List Voc.𝕍) (φ : UFormula Voc) : UFormula Voc :=
  qU (B.map (b, ·)) φ

theorem qE_append (qs rs : List (Bool × ν)) : qE N (qs ++ rs) = qE N qs ++ qE N rs := by
  simp [qE]

theorem qE_blk (b : Bool) (L : List (Bool × ν)) (h : ∀ q ∈ L, q.1 = b) :
    qE N L = (L.map fun q => N.var q.2).map (b, ·) := by
  simp only [qE, List.map_map]
  apply List.map_congr_left
  intro q hq; simp [h q hq]

theorem qE_negq (qs : List (Bool × ν)) :
    qE N (qs.map fun (b, x) => (!b, x)) = negq (Voc := S.voc) (qE N qs) := by
  simp [qE, negq]

theorem form_addQuants (f : Form ν Unit) : ∀ qs : List (Bool × ν),
    form (S := S) N (addQuants f qs) = (form N f).map (qU (qE N qs))
  | [] => by simp [addQuants, qE, qU]
  | (b, x) :: qs => by
    cases b
    · simp only [addQuants, form, dummy, formula, form_addQuants f qs, qE, List.map_cons, qU]
      cases form N f <;> simp [quant]
    · simp only [addQuants, form, dummy, formula, form_addQuants f qs, qE, List.map_cons, qU]
      cases form N f <;> simp [quant, UFormula.all]

theorem conj_some : ∀ {fs : List (G ν)} {φ : UFormula S.voc}, conj N fs = some φ →
    ∃ φs, List.Forall₂ (fun f φ => formula N f = some φ) fs φs ∧ φ = conjU φs
  | [], φ, h => by simp only [conj, Option.some.injEq] at h; exact ⟨[], .nil, by simp [h, conjU]⟩
  | [f], φ, h => ⟨[φ], .cons h .nil, rfl⟩
  | f :: g :: fs, φ, h => by
    simp only [conj, Option.bind_eq_bind] at h
    obtain ⟨x, hx, h⟩ := bind_some h
    obtain ⟨z, hz, h⟩ := bind_some h
    simp only [Option.some.injEq] at h; subst h
    obtain ⟨φs, h1, rfl⟩ := conj_some hz
    obtain ⟨ψ, φs', rfl⟩ : ∃ ψ φs', φs = ψ :: φs' := by
      cases h1; exact ⟨_, _, rfl⟩
    exact ⟨x :: ψ :: φs', .cons hx h1, rfl⟩

theorem conj_of : ∀ {fs : List (G ν)} {φs : List (UFormula S.voc)},
    List.Forall₂ (fun f φ => formula N f = some φ) fs φs → conj N fs = some (conjU φs)
  | [], [], .nil => rfl
  | [f], [φ], .cons h .nil => h
  | f :: g :: fs, φ :: ψ :: φs, .cons h hs => by
    simp only [conj, Option.bind_eq_bind, h, Option.bind_some, conj_of hs, conjU]

theorem disj_some : ∀ {fs : List (G ν)} {φ : UFormula S.voc}, disj N fs = some φ →
    ∃ φs, List.Forall₂ (fun f φ => formula N f = some φ) fs φs ∧ φ = disjU φs
  | [], φ, h => by simp only [disj, Option.some.injEq] at h; exact ⟨[], .nil, by simp [← h, disjU, UFormula.bot]⟩
  | [f], φ, h => ⟨[φ], .cons h .nil, rfl⟩
  | f :: g :: fs, φ, h => by
    simp only [disj, Option.bind_eq_bind] at h
    obtain ⟨x, hx, h⟩ := bind_some h
    obtain ⟨z, hz, h⟩ := bind_some h
    simp only [Option.some.injEq] at h; subst h
    obtain ⟨φs, h1, rfl⟩ := disj_some hz
    obtain ⟨ψ, φs', rfl⟩ : ∃ ψ φs', φs = ψ :: φs' := by
      cases h1; exact ⟨_, _, rfl⟩
    exact ⟨x :: ψ :: φs', .cons hx h1, rfl⟩

theorem disj_of : ∀ {fs : List (G ν)} {φs : List (UFormula S.voc)},
    List.Forall₂ (fun f φ => formula N f = some φ) fs φs → disj N fs = some (disjU φs)
  | [], [], .nil => rfl
  | [f], [φ], .cons h .nil => h
  | f :: g :: fs, φ :: ψ :: φs, .cons h hs => by
    simp only [disj, Option.bind_eq_bind, h, Option.bind_some, disj_of hs, disjU, UFormula.or]

end

/-! ### Blocks -/

section
variable {Voc : Vocabulary} [Nonempty Voc.𝔻] (b : Bool) (B B2 : List Voc.𝕍)
  (ps : List (List Voc.𝕍 × UFormula Voc))
  (h1 : ∀ p ∈ ps, ∀ y ∈ p.2.fv, y ∈ B → y ∈ B2 ∨ y ∈ p.1)
  (h2 : ∀ p ∈ ps, ∀ p' ∈ ps, p ≠ p' → ∀ y ∈ p.1, y ∉ p'.2.fv)
  (h4 : ∀ y ∈ B2, y ∈ B) (h5 : ∀ p ∈ ps, ∀ y ∈ p.1, y ∈ B)
include h1 h2 h4 h5

theorem blk_conj : Equiv (blk b B (conjU (ps.map (·.2)))) (blk b B2 (conjU (ps.map fun p => blk b p.1 p.2))) := by
  cases b
  · exact minis_conj B B2 ps h1 h2 h4 h5
  · exact minis_conj_all B B2 ps h1 h4 h5

theorem blk_disj : Equiv (blk b B (disjU (ps.map (·.2)))) (blk b B2 (disjU (ps.map fun p => blk b p.1 p.2))) := by
  cases b
  · exact minis_disj B B2 ps h1 h4 h5
  · exact minis_disj_all B B2 ps h1 h2 h4 h5
end

theorem blk_neg {Voc : Vocabulary} (b : Bool) (B : List Voc.𝕍) (φ : UFormula Voc) :
    Equiv (blk b B (.neg φ)) (.neg (blk (!b) B φ)) := by
  have := neg_qU (B.map (b, ·)) φ
  have e : negq (B.map (b, ·)) = B.map ((!b), ·) := by simp [negq, Function.comp_def]
  rw [e] at this
  exact this.symm

theorem two_le_of_ne {α : Type} {a c : α} : ∀ {l : List α}, a ∈ l → c ∈ l → a ≠ c → 2 ≤ l.length
  | [], ha, _, _ => by cases ha
  | [x], ha, hc, hne => by
    simp only [List.mem_singleton] at ha hc; exact absurd (ha.trans hc.symm) hne
  | _ :: _ :: _, _, _, _ => by simp

/-! ### `∧` and `∨` -/

section
variable {V : Type} {S : EnfflashCore.Sem V} (N : Names ν V)
  (hid : ∀ x y : ν, VarLike.ident x = VarLike.ident y → N.var x = N.var y)
  (Vs : Set ν) (hinj : ∀ x ∈ Vs, ∀ y ∈ Vs, N.var x = N.var y → x = y)

/-- The numbers of the variables of `one` free in `g`. -/
def oneOf (one : List (Bool × ν)) (g : G ν) : List Aeneas.Std.U32 :=
  (one.filter fun q => (fv g).contains q.2).map fun q => N.var q.2

theorem build_psis (b : Bool) (one : List (Bool × ν)) (hone : ∀ q ∈ one, q.1 = b)
    (F : G ν → G ν) (hF : F = fun g => pushQuants (one.filter fun q => (fv g).contains q.2) g) :
    ∀ {l : List (G ν)} {φs : List (UFormula S.voc)}, List.Forall₂ (fun f φ => formula N f = some φ) l φs →
    (∀ g ∈ l, ∀ φ : UFormula S.voc, formula N g = some φ → ∃ ψ : UFormula S.voc, formula N (F g) = some ψ ∧
      Equiv ψ (qU (qE N (one.filter fun q => (fv g).contains q.2)) φ)) →
    ∃ ψs, List.Forall₂ (fun f φ => formula N f = some φ) (l.map F) ψs ∧
      List.Forall₂ Equiv ψs ((l.zip φs).map fun gp => blk b (oneOf N one gp.1) gp.2)
  | [], [], .nil, _ => ⟨[], .nil, .nil⟩
  | g :: l, φ :: φs, .cons h hs, ih => by
    obtain ⟨ψ, hψ, he⟩ := ih g List.mem_cons_self φ h
    obtain ⟨ψs, h1, h2⟩ := build_psis b one hone F hF hs (fun g hg => ih g (List.mem_cons_of_mem _ hg))
    refine ⟨ψ :: ψs, .cons hψ h1, .cons ?_ h2⟩
    rw [qE_blk N b _ (fun q hq => hone q (List.mem_filter.1 hq).1)] at he
    exact he

include hid hinj in
theorem list_case [Nonempty S.voc.𝔻] (conn : List (UFormula S.voc) → UFormula S.voc)
    (hcong : ∀ {φs ψs}, List.Forall₂ Equiv φs ψs → Equiv (conn φs) (conn ψs))
    (hm : ∀ (b : Bool) (B B2 : List Aeneas.Std.U32) (ps : List (List Aeneas.Std.U32 × UFormula S.voc)),
      (∀ p ∈ ps, ∀ y ∈ p.2.fv, y ∈ B → y ∈ B2 ∨ y ∈ p.1) →
      (∀ p ∈ ps, ∀ p' ∈ ps, p ≠ p' → ∀ y ∈ p.1, y ∉ p'.2.fv) →
      (∀ y ∈ B2, y ∈ B) → (∀ p ∈ ps, ∀ y ∈ p.1, y ∈ B) →
      Equiv (blk b B (conn (ps.map (·.2)))) (blk b B2 (conn (ps.map fun p => blk b p.1 p.2))))
    (fs : List (G ν)) (φs : List (UFormula S.voc))
    (hφ : List.Forall₂ (fun f φ => formula N f = some φ) fs φs)
    (qs : List (Bool × ν)) (hqs : ∀ q ∈ qs, q.2 ∈ Vs) (hfs : ∀ g ∈ fs, ∀ x ∈ fv g, x ∈ Vs)
    (ih : ∀ g ∈ fs, ∀ φ : UFormula S.voc, formula N g = some φ → ∃ ψ : UFormula S.voc,
      formula N (pushQuants (((sortQuants none qs fs).2).filter fun q => (fv g).contains q.2) g) = some ψ ∧
      Equiv ψ (qU (qE N (((sortQuants none qs fs).2).filter fun q => (fv g).contains q.2)) φ)) :
    ∃ ψs, List.Forall₂ (fun f φ => formula N f = some φ)
        (fs.map fun g => pushQuants (((sortQuants none qs fs).2).filter fun q => (fv g).contains q.2) g) ψs ∧
      Equiv (qU (qE N (sortQuants none qs fs).1) (conn ψs)) (qU (qE N qs) (conn φs)) := by
  obtain ⟨b, P, Bl, hq, hb, -, hg, ho⟩ := sortQuants_spec none qs fs
  generalize (sortQuants none qs fs).1 = glob at hg ih ⊢
  generalize (sortQuants none qs fs).2 = one at ho ih ⊢
  subst hg ho hq
  have hone : ∀ q ∈ Bl.filter (fun q => cnt fs q.2 = 1), q.1 = b := fun q hq' => hb q (List.mem_filter.1 hq').1
  obtain ⟨ψs, h1, h2⟩ := build_psis N b _ hone _ rfl hφ ih
  refine ⟨ψs, h1, ?_⟩
  let ps := (fs.zip φs).map fun gp => (oneOf N (Bl.filter (fun q => cnt fs q.2 = 1)) gp.1, gp.2)
  have hps : ps.map (·.2) = φs := by
    simp only [ps, List.map_map, Function.comp_def]
    exact List.map_snd_zip (le_of_eq hφ.length_eq.symm)
  have hps2 : (fs.zip φs).map (fun gp => blk b (oneOf N (Bl.filter (fun q => cnt fs q.2 = 1)) gp.1) gp.2) =
      ps.map fun p => blk b p.1 p.2 := by simp [ps, List.map_map, Function.comp_def]
  rw [hps2] at h2
  have hglob := qE_blk N b (Bl.filter fun q => 2 ≤ cnt fs q.2) (fun q hq' => hb q (List.mem_filter.1 hq').1)
  have hBl := qE_blk N b Bl hb
  rw [qE_append, qU_append, qE_append, qU_append, hglob, hBl]
  refine qU_congr _ ((qU_congr _ (hcong h2)).trans ?_)
  rw [← hps]
  have hmem : ∀ p ∈ ps, ∃ g, ∃ φ : UFormula S.voc, g ∈ fs ∧ formula N g = some φ ∧
      p = (oneOf N (Bl.filter (fun q => cnt fs q.2 = 1)) g, φ) := by
    intro p hp
    obtain ⟨⟨g, φ⟩, hgφ, rfl⟩ := List.mem_map.1 hp
    exact ⟨g, φ, (List.of_mem_zip hgφ).1, (List.forall₂_iff_zip.1 hφ).2 hgφ, rfl⟩
  have hfree : ∀ g ∈ fs, ∀ φ : UFormula S.voc, formula N g = some φ → ∀ q ∈ P ++ Bl, N.var q.2 ∈ φ.fv →
      q.2 ∈ fv g := by
    intro g hg φ hf q hq y
    obtain ⟨x', hx', e⟩ := formula_efv hid g hf _ y
    rw [hinj x' (hfs g hg x' hx') q.2 (hqs q hq) e] at hx'
    exact hx'
  refine (hm b _ _ ps ?_ ?_ ?_ ?_).symm
  · intro p hp y hy hyB
    obtain ⟨g, φ, hg, hf, rfl⟩ := hmem p hp
    obtain ⟨q, hqB, rfl⟩ := List.mem_map.1 hyB
    have hx := hfree g hg φ hf q (List.mem_append_right _ hqB) hy
    have h1c : 1 ≤ cnt fs q.2 :=
      List.length_pos_of_mem (List.mem_filter.2 ⟨hg, List.elem_eq_true_of_mem hx⟩)
    by_cases h2c : 2 ≤ cnt fs q.2
    · exact .inl (List.mem_map.2 ⟨q, List.mem_filter.2 ⟨hqB, by simpa using h2c⟩, rfl⟩)
    · refine .inr (List.mem_map.2 ⟨q, List.mem_filter.2 ⟨List.mem_filter.2 ⟨hqB, ?_⟩,
        List.elem_eq_true_of_mem hx⟩, rfl⟩)
      simp only [decide_eq_true_eq]; omega
  · intro p hp p' hp' hne y hy hy'
    obtain ⟨g, φ, hg, hf, rfl⟩ := hmem p hp
    obtain ⟨g', φ', hg', hf', rfl⟩ := hmem p' hp'
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hy
    obtain ⟨hq1, hq2⟩ := List.mem_filter.1 hq
    obtain ⟨hqB, hq1⟩ := List.mem_filter.1 hq1
    have hx' := hfree g' hg' φ' hf' q (List.mem_append_right _ hqB) hy'
    have hgg : g ≠ g' := by
      rintro rfl
      rw [hf] at hf'; cases hf'
      exact hne rfl
    have := two_le_of_ne (l := fs.filter fun f => (fv f).contains q.2) (List.mem_filter.2 ⟨hg, hq2⟩)
      (List.mem_filter.2 ⟨hg', List.elem_eq_true_of_mem hx'⟩) hgg
    simp only [decide_eq_true_eq] at hq1
    change 2 ≤ cnt fs q.2 at this
    omega
  · intro y hy
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hy
    exact List.mem_map.2 ⟨q, (List.mem_filter.1 hq).1, rfl⟩
  · intro p hp y hy
    obtain ⟨g, φ, -, -, rfl⟩ := hmem p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hy
    exact List.mem_map.2 ⟨q, (List.mem_filter.1 (List.mem_filter.1 hq).1).1, rfl⟩

end

/-! ### Temporal operators that keep a block -/

theorem temp_case {V : Type} {S : EnfflashCore.Sem V} (N : Names ν V) (b : Bool)
    (T : UFormula S.voc → UFormula S.voc)
    (hT : ∀ (B O : List Aeneas.Std.U32) φ, (∀ y ∈ O, y ∈ B) → Equiv (blk b B (T (blk b O φ))) (blk b B (T φ)))
    (hTc : ∀ {φ ψ}, Equiv φ ψ → Equiv (T φ) (T ψ))
    (g : G ν) (qs glob one : List (Bool × ν)) (hs : SortSpec (some b) qs [g] glob one)
    (φ ψ : UFormula S.voc) (he : Equiv ψ (qU (qE N (one.filter fun q => (fv g).contains q.2)) φ)) :
    Equiv (qU (qE N qs) (T ψ)) (qU (qE N qs) (T φ)) := by
  obtain ⟨b', P, Bl, rfl, hb, honly, -, rfl⟩ := hs
  have hbb : b = b' := honly b rfl
  subst hbb
  rw [qE_blk N b _ (fun q hq => hb q (List.mem_filter.1 (List.mem_filter.1 hq).1).1)] at he
  rw [qE_append, qU_append, qU_append, qE_blk N b Bl hb]
  refine qU_congr _ ((qU_congr _ (hTc he)).trans (hT _ _ φ ?_))
  intro y hy
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hy
  exact List.mem_map.2 ⟨q, (List.mem_filter.1 (List.mem_filter.1 hq).1).1, rfl⟩

theorem prev_blk {Voc : Vocabulary} (I : Draft.Interval) (B O : List Voc.𝕍) (φ : UFormula Voc)
    (hO : ∀ y ∈ O, y ∈ B) : Equiv (blk false B (.prev I (blk false O φ))) (blk false B (.prev I φ)) :=
  (exB_congr B (exB_prev O I φ).symm).trans (exB_exB B O hO _)

theorem once_blk {Voc : Vocabulary} (I : Draft.Interval) (B O : List Voc.𝕍) (φ : UFormula Voc)
    (hO : ∀ y ∈ O, y ∈ B) :
    Equiv (blk false B (.since I .top (blk false O φ))) (blk false B (.since I .top φ)) :=
  (exB_congr B (exB_once O I φ).symm).trans (exB_exB B O hO _)

theorem hist_blk {Voc : Vocabulary} (I : Draft.Interval) (B O : List Voc.𝕍) (φ : UFormula Voc)
    (hO : ∀ y ∈ O, y ∈ B) :
    Equiv (blk true B (.neg (.since I .top (.neg (blk true O φ)))))
      (blk true B (.neg (.since I .top (.neg φ)))) :=
  (allB_hist B I _).trans ((Equiv.since I (Equiv.refl _) (allB_allB B O hO φ).neg).neg.trans
    (allB_hist B I φ).symm)

theorem imp_disj {Voc : Vocabulary} (φ ψ : UFormula Voc) :
    Equiv (.neg (.and φ (.neg ψ))) (disjU [.neg φ, ψ]) :=
  (Equiv.and (neg_neg φ).symm (Equiv.refl _)).neg

theorem allVarsL_mem {ι : Type} {g : F ν ι} : ∀ {fs : List (F ν ι)}, g ∈ fs → ∀ x ∈ F.allVars g, x ∈ F.allVarsL fs
  | _ :: fs, hg, x, hx => by
    rcases List.mem_cons.1 hg with rfl | hg
    · exact List.mem_append_left _ hx
    · exact List.mem_append_right _ (allVarsL_mem hg x hx)

theorem formula_form {V : Type} {S : EnfflashCore.Sem V} (N : Names ν V) (X : G ν) (info : Unit) :
    formula (S := S) N (.mk X.form info) = formula N X := by
  obtain ⟨_, _⟩ := X; rfl

theorem form_form {V : Type} {S : EnfflashCore.Sem V} (N : Names ν V) (X : G ν) :
    form (S := S) N X.form = formula N X := by
  obtain ⟨_, _⟩ := X; rfl

theorem attach_map' {α β : Type} (l : List α) (F : α → β) : (l.attach.map fun x => F x.1) = l.map F := by
  induction l with
  | nil => rfl
  | cons a l ih => simp

theorem addRel_eq (one : List (Bool × ν)) (g : G ν) :
    addRelevantQuants one g = pushQuants (one.filter fun q => (fv g).contains q.2) g := by
  rw [addRelevantQuants.eq_def]

theorem addRel_map (one : List (Bool × ν)) (fs : List (G ν)) :
    (fs.attach.map fun x => addRelevantQuants one x.1) =
      fs.map fun g => pushQuants (one.filter fun q => (fv g).contains q.2) g := by
  rw [attach_map' fs (addRelevantQuants one)]
  exact List.map_congr_left fun g _ => addRel_eq one g

theorem sortQuants_sub (onl : Option Bool) (qs : List (Bool × ν)) (fs : List (G ν)) :
    ∀ q ∈ (sortQuants onl qs fs).2, q ∈ qs := by
  obtain ⟨b, P, Bl, h1, -, -, -, h5⟩ := sortQuants_spec onl qs fs
  intro q hq; rw [h5] at hq; rw [h1]; exact List.mem_append_right _ (List.mem_filter.1 hq).1

theorem sortQuants_congr (onl : Option Bool) (qs : List (Bool × ν)) {fs fs' : List (G ν)}
    (h : ∀ x, (fs.filter fun f => (fv f).contains x).length = (fs'.filter fun f => (fv f).contains x).length) :
    sortQuants onl qs fs = sortQuants onl qs fs' := by
  unfold sortQuants; simp only [h]

theorem neg_len (g h : G ν) (x : ν) :
    ([F.mk (.neg g) (), h].filter fun f => (fv f).contains x).length =
      ([g, h].filter fun f => (fv f).contains x).length := by
  have e : fv (F.mk (.neg g) ()) = fv g := rfl
  simp only [List.filter_cons, List.filter_nil, e]
  split <;> split <;> rfl

theorem attach_map {α β : Type} (l : List α) (F : α → β) : (l.attach.map fun ⟨g, _⟩ => F g) = l.map F := by
  induction l with
  | nil => rfl
  | cons a l ih => simp

/-! ### The theorem -/

section
variable {V : Type} {S : EnfflashCore.Sem V} (N : Names ν V)
  (hid : ∀ x y : ν, VarLike.ident x = VarLike.ident y → N.var x = N.var y)
  (Vs : Set ν) (hinj : ∀ x ∈ Vs, ∀ y ∈ Vs, N.var x = N.var y → x = y)

include hid hinj in
/-- **`pushQuants qs f` is equivalent to the quantifiers `qs` applied to `f`**, given that
    variables of `f` and `qs` with the same number are equal (`hinj` on `Vs`). -/
theorem push_equiv [Nonempty S.voc.𝔻] (f : G ν) (qs : List (Bool × ν)) (φ : UFormula S.voc)
    (hf : formula N f = some φ) (hqs : ∀ q ∈ qs, q.2 ∈ Vs) (hV : ∀ x ∈ F.allVars f, x ∈ Vs) :
    ∃ ψ, formula N (pushQuants qs f) = some ψ ∧ Equiv ψ (qU (qE N qs) φ) := by
  match f, hf, hV with
  | .mk form0 info, hf, hV =>
  rw [pushQuants.eq_def]
  cases h0 : form0 with
  | TT | FF | eqConst | pred | pred' =>
    rw [h0] at hf hV
    simp only [formula] at hf ⊢
    rw [form_addQuants, hf]; exact ⟨_, rfl, Equiv.refl _⟩
  | flet r e vs g h | flet' r e vs g h =>
    rw [h0] at hf hV
    simp only [formula, form, Option.bind_eq_bind] at hf ⊢
    obtain ⟨a, ha, hf⟩ := bind_some hf
    obtain ⟨c, hc, hf⟩ := bind_some hf
    simp only [Option.some.injEq] at hf; subst hf
    obtain ⟨ψa, hψa, ea⟩ := push_equiv g [] a ha (by simp)
      (fun x hx => hV x (by simp [F.allVars, Form.allVars, hx]))
    obtain ⟨ψc, hψc, ec⟩ := push_equiv h qs c hc hqs
      (fun x hx => hV x (by simp [F.allVars, Form.allVars, hx]))
    exact ⟨_, by simp [hψa, hψc], (Equiv.letin _ _ ea ec).trans (letin_qU _ _ _ _ _)⟩
  | agg y op t gs g | top y op t gs g =>
    rw [h0] at hf hV
    simp only [formula] at hf ⊢
    rw [form_addQuants]
    simp only [form, Option.bind_eq_bind] at hf ⊢
    obtain ⟨a, ha, hf⟩ := bind_some hf
    simp only [Option.some.injEq] at hf; subst hf
    obtain ⟨ψa, hψa, ea⟩ := push_equiv g [] a ha (by simp)
      (fun x hx => hV x (by simp [F.allVars, Form.allVars, hx]))
    exact ⟨_, by simp [hψa], qU_congr _ (Equiv.agg _ _ _ _ ea)⟩
  | neg g =>
    rw [h0] at hf hV
    simp only [formula, form, Option.bind_eq_bind] at hf ⊢
    obtain ⟨a, ha, hf⟩ := bind_some hf
    simp only [Option.some.injEq] at hf; subst hf
    obtain ⟨ψa, hψa, ea⟩ := push_equiv g (qs.map fun (b, x) => (!b, x)) a ha
      (by intro q hq; obtain ⟨⟨b', x'⟩, hq', rfl⟩ := List.mem_map.1 hq; exact hqs (b', x') hq')
      (fun x hx => hV x (by simp [F.allVars, Form.allVars, hx]))
    rw [qE_negq] at ea
    exact ⟨_, by simp [hψa], ea.neg.trans (neg_qU _ a)⟩
  | «exists» x g =>
    rw [h0] at hf hV
    simp only [formula, form, Option.bind_eq_bind] at hf
    obtain ⟨a, ha, hf⟩ := bind_some hf
    simp only [Option.some.injEq] at hf; subst hf
    obtain ⟨ψa, hψa, ea⟩ := push_equiv g (qs ++ [(false, x)]) a ha
      (by intro q hq; rcases List.mem_append.1 hq with hq | hq
          · exact hqs q hq
          · obtain rfl : q = (false, x) := List.mem_singleton.1 hq
            exact hV x (by simp [F.allVars, Form.allVars]))
      (fun x hx => hV x (by simp [F.allVars, Form.allVars, hx]))
    rw [qE_append, qU_append] at ea
    simp only [formula, form_form]
    exact ⟨ψa, hψa, ea⟩
  | «forall» x g =>
    rw [h0] at hf hV
    simp only [formula, form, Option.bind_eq_bind] at hf
    obtain ⟨a, ha, hf⟩ := bind_some hf
    simp only [Option.some.injEq] at hf; subst hf
    obtain ⟨ψa, hψa, ea⟩ := push_equiv g (qs ++ [(true, x)]) a ha
      (by intro q hq; rcases List.mem_append.1 hq with hq | hq
          · exact hqs q hq
          · obtain rfl : q = (true, x) := List.mem_singleton.1 hq
            exact hV x (by simp [F.allVars, Form.allVars]))
      (fun x hx => hV x (by simp [F.allVars, Form.allVars, hx]))
    rw [qE_append, qU_append] at ea
    simp only [formula, form_form]
    exact ⟨ψa, hψa, ea⟩
  | type g ty | label l g =>
    rw [h0] at hf hV
    simp only [formula, form] at hf ⊢
    exact push_equiv g qs φ hf hqs (fun x hx => hV x (by simp [F.allVars, Form.allVars, hx]))
  | next i g | eventually i g | always i g =>
    rw [h0] at hf hV
    simp only [formula] at hf ⊢
    rw [form_addQuants]
    simp only [form, Option.bind_eq_bind] at hf ⊢
    obtain ⟨I, hI, hf⟩ := bind_some hf
    obtain ⟨a, ha, hf⟩ := bind_some hf
    simp only [Option.some.injEq] at hf; subst hf
    obtain ⟨ψa, hψa, ea⟩ := push_equiv g [] a ha (by simp)
      (fun x hx => hV x (by simp [F.allVars, Form.allVars, hx]))
    simp only [hI, hψa, Option.bind_some, Option.map_some]
    refine ⟨_, rfl, qU_congr _ ?_⟩
    first
      | exact Equiv.next _ ea
      | exact Equiv.until _ (Equiv.refl _) ea
      | exact (Equiv.until _ (Equiv.refl _) ea.neg).neg
  | since s i g h | «until» s i g h =>
    rw [h0] at hf hV
    simp only [formula] at hf ⊢
    rw [form_addQuants]
    simp only [form, Option.bind_eq_bind] at hf ⊢
    obtain ⟨I, hI, hf⟩ := bind_some hf
    obtain ⟨a, ha, hf⟩ := bind_some hf
    obtain ⟨c, hc, hf⟩ := bind_some hf
    simp only [Option.some.injEq] at hf; subst hf
    obtain ⟨ψa, hψa, ea⟩ := push_equiv g [] a ha (by simp)
      (fun x hx => hV x (by simp [F.allVars, Form.allVars, hx]))
    obtain ⟨ψc, hψc, ec⟩ := push_equiv h [] c hc (by simp)
      (fun x hx => hV x (by simp [F.allVars, Form.allVars, hx]))
    simp only [hI, hψa, hψc, Option.bind_some, Option.map_some]
    refine ⟨_, rfl, qU_congr _ ?_⟩
    first
      | exact Equiv.since _ ea ec
      | exact Equiv.until _ ea ec
  | and s fs | or s fs =>
    rw [h0] at hf hV
    simp only [formula, form] at hf ⊢
    have hfs : ∀ g ∈ fs, ∀ x ∈ fv g, x ∈ Vs := fun g hg x hx =>
      hV x (allVarsL_mem hg x (fv_allVars g x hx))
    have ih : ∀ g ∈ fs, ∀ φ : UFormula S.voc, formula N g = some φ → ∃ ψ : UFormula S.voc,
        formula N (pushQuants (((sortQuants none qs fs).2).filter fun q => (fv g).contains q.2) g) = some ψ ∧
        Equiv ψ (qU (qE N (((sortQuants none qs fs).2).filter fun q => (fv g).contains q.2)) φ) :=
      fun g hg φ hg' => push_equiv g _ φ hg'
        (fun q hq => hqs q (sortQuants_sub none qs fs q (List.mem_filter.1 hq).1))
        (fun x hx => hV x (allVarsL_mem hg x hx))
    rw [form_addQuants]
    simp only [form, addRel_map]
    first
      | obtain ⟨φs, hφs, rfl⟩ := conj_some N hf
        obtain ⟨ψs, h1, h2⟩ := list_case N hid Vs hinj conjU conjU_congr
          (fun b B B2 ps h1 h2 h4 h5 => blk_conj (Voc := S.voc) b B B2 ps h1 h2 h4 h5) fs φs hφs qs hqs hfs ih
        rw [conj_of N h1]
        exact ⟨_, rfl, h2⟩
      | obtain ⟨φs, hφs, rfl⟩ := disj_some N hf
        obtain ⟨ψs, h1, h2⟩ := list_case N hid Vs hinj disjU disjU_congr
          (fun b B B2 ps h1 h2 h4 h5 => blk_disj (Voc := S.voc) b B B2 ps h1 h2 h4 h5) fs φs hφs qs hqs hfs ih
        rw [disj_of N h1]
        exact ⟨_, rfl, h2⟩
  | prev i g =>
    rw [h0] at hf hV
    simp only [formula] at hf ⊢
    rw [form_addQuants]
    simp only [form, Option.bind_eq_bind, addRel_eq] at hf ⊢
    obtain ⟨I, hI, hf⟩ := bind_some hf
    obtain ⟨a, ha, hf⟩ := bind_some hf
    simp only [Option.some.injEq] at hf; subst hf
    obtain ⟨ψa, hψa, ea⟩ := push_equiv g (((sortQuants (some false) qs [g]).2).filter fun q => (fv g).contains q.2) a ha
      (fun q hq => hqs q (sortQuants_sub _ qs [g] q (List.mem_filter.1 hq).1))
      (fun x hx => hV x (by simp [F.allVars, Form.allVars, hx]))
    simp only [hI, hψa, Option.bind_some, Option.map_some]
    refine ⟨_, rfl, ?_⟩
    exact temp_case N false (Formula.prev I) (fun B O φ hO => prev_blk I B O φ hO) (fun e => Equiv.prev I e) g qs _ _
      (sortQuants_spec _ qs [g]) a ψa ea
  | once i g =>
    rw [h0] at hf hV
    simp only [formula] at hf ⊢
    rw [form_addQuants]
    simp only [form, Option.bind_eq_bind, addRel_eq] at hf ⊢
    obtain ⟨I, hI, hf⟩ := bind_some hf
    obtain ⟨a, ha, hf⟩ := bind_some hf
    simp only [Option.some.injEq] at hf; subst hf
    obtain ⟨ψa, hψa, ea⟩ := push_equiv g (((sortQuants (some false) qs [g]).2).filter fun q => (fv g).contains q.2) a ha
      (fun q hq => hqs q (sortQuants_sub _ qs [g] q (List.mem_filter.1 hq).1))
      (fun x hx => hV x (by simp [F.allVars, Form.allVars, hx]))
    simp only [hI, hψa, Option.bind_some, Option.map_some]
    refine ⟨_, rfl, ?_⟩
    exact temp_case N false (UFormula.once I) (fun B O φ hO => once_blk I B O φ hO) (fun e => Equiv.since I (Equiv.refl _) e) g qs _ _
      (sortQuants_spec _ qs [g]) a ψa ea
  | historically i g =>
    rw [h0] at hf hV
    simp only [formula] at hf ⊢
    rw [form_addQuants]
    simp only [form, Option.bind_eq_bind, addRel_eq] at hf ⊢
    obtain ⟨I, hI, hf⟩ := bind_some hf
    obtain ⟨a, ha, hf⟩ := bind_some hf
    simp only [Option.some.injEq] at hf; subst hf
    obtain ⟨ψa, hψa, ea⟩ := push_equiv g (((sortQuants (some true) qs [g]).2).filter fun q => (fv g).contains q.2) a ha
      (fun q hq => hqs q (sortQuants_sub _ qs [g] q (List.mem_filter.1 hq).1))
      (fun x hx => hV x (by simp [F.allVars, Form.allVars, hx]))
    simp only [hI, hψa, Option.bind_some, Option.map_some]
    refine ⟨_, rfl, ?_⟩
    exact temp_case N true (UFormula.historically I) (fun B O φ hO => hist_blk I B O φ hO) (fun e => (Equiv.since I (Equiv.refl _) e.neg).neg) g qs _ _
      (sortQuants_spec _ qs [g]) a ψa ea
  | imp s g h =>
    rw [h0] at hf hV
    simp only [formula] at hf ⊢
    rw [form_addQuants]
    simp only [form, Option.bind_eq_bind, addRel_eq] at hf ⊢
    obtain ⟨a, ha, hf⟩ := bind_some hf
    obtain ⟨c, hc, hf⟩ := bind_some hf
    simp only [Option.some.injEq] at hf; subst hf
    let ng : G ν := F.mk (.neg g) ()
    have hsq : sortQuants none qs [ng, h] = sortQuants none qs [g, h] :=
      sortQuants_congr none qs (neg_len g h)
    have hφs : List.Forall₂ (fun f φ => formula N f = some φ) [ng, h] [.neg a, c] :=
      .cons (by simp [ng, formula, form, ha]) (.cons hc .nil)
    have hfs : ∀ g' ∈ [ng, h], ∀ x ∈ fv g', x ∈ Vs := by
      intro g' hg' x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg'
      rcases hg' with rfl | rfl
      · exact hV x (by simp [F.allVars, Form.allVars, fv_allVars g x (show x ∈ fv g from hx)])
      · exact hV x (by simp [F.allVars, Form.allVars, fv_allVars _ x hx])
    have hsub : ∀ q ∈ (sortQuants none qs [ng, h]).2, q.2 ∈ Vs := fun q hq =>
      hqs q (sortQuants_sub none qs _ q hq)
    -- the formula with `g` negated
    have ihg : ∀ Q : List (Bool × ν), (∀ q ∈ Q, q.2 ∈ Vs) → ∃ ψ : UFormula S.voc,
        formula N (pushQuants (Q.map fun (b, x) => (!b, x)) g) = some ψ ∧
        Equiv (.neg ψ) (qU (qE N Q) (.neg a)) := by
      intro Q hQ
      obtain ⟨ψg, hψg, eg⟩ := push_equiv g (Q.map fun (b, x) => (!b, x)) a ha
        (by intro q hq; obtain ⟨⟨b', x'⟩, hq', rfl⟩ := List.mem_map.1 hq; exact hQ (b', x') hq')
        (fun x hx => hV x (by simp [F.allVars, Form.allVars, hx]))
      rw [qE_negq] at eg
      exact ⟨ψg, hψg, eg.neg.trans (neg_qU _ a)⟩
    have ihh : ∀ Q : List (Bool × ν), (∀ q ∈ Q, q.2 ∈ Vs) → ∃ ψ : UFormula S.voc,
        formula N (pushQuants Q h) = some ψ ∧ Equiv ψ (qU (qE N Q) c) := fun Q hQ =>
      push_equiv h Q c hc hQ (fun x hx => hV x (by simp [F.allVars, Form.allVars, hx]))
    have ih : ∀ g' ∈ [ng, h], ∀ φ : UFormula S.voc, formula N g' = some φ → ∃ ψ : UFormula S.voc,
        formula N (pushQuants (((sortQuants none qs [ng, h]).2).filter fun q => (fv g').contains q.2) g') = some ψ ∧
        Equiv ψ (qU (qE N (((sortQuants none qs [ng, h]).2).filter fun q => (fv g').contains q.2)) φ) := by
      intro g' hg' φ' hφ'
      have hQ : ∀ q ∈ ((sortQuants none qs [ng, h]).2).filter (fun q => (fv g').contains q.2), q.2 ∈ Vs :=
        fun q hq => hsub q (List.mem_filter.1 hq).1
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg'
      rcases hg' with rfl | rfl
      · have : φ' = .neg a := by
          simp only [ng, formula, form, Option.bind_eq_bind, ha, Option.bind_some, Option.some.injEq] at hφ'
          exact hφ'.symm
        subst this
        obtain ⟨ψg, hψg, eg⟩ := ihg _ hQ
        refine ⟨.neg ψg, ?_, eg⟩
        rw [pushQuants.eq_def]
        simp only [ng, formula, form, Option.bind_eq_bind, hψg, Option.bind_some]
      · rw [hc] at hφ'; cases hφ'
        exact ihh _ hQ
    obtain ⟨ψs, h1, h2⟩ := list_case N hid Vs hinj disjU disjU_congr
      (fun b B B2 ps h1 h2 h4 h5 => blk_disj (Voc := S.voc) b B B2 ps h1 h2 h4 h5) [ng, h] [.neg a, c] hφs
      qs hqs hfs ih
    rw [hsq] at h1 h2
    obtain ⟨ψ1, ψ2, rfl⟩ : ∃ ψ1 ψ2, ψs = [ψ1, ψ2] := by
      rcases h1 with _ | ⟨_, _ | ⟨_, h1⟩⟩; cases h1; exact ⟨_, _, rfl⟩
    simp only [List.map_cons, List.map_nil] at h1
    obtain ⟨h1a, h1b⟩ : _ ∧ _ := ⟨(List.forall₂_cons.1 h1).1, (List.forall₂_cons.1 (List.forall₂_cons.1 h1).2).1⟩
    have hfg : fv ng = fv g := rfl
    rw [hfg, pushQuants.eq_def] at h1a
    simp only [ng, formula, form, Option.bind_eq_bind] at h1a
    obtain ⟨ψg, hψg, h1a⟩ := bind_some h1a
    simp only [Option.some.injEq] at h1a; subst h1a
    have hnegq : (((sortQuants none qs [g, h]).2.map fun (b, x) => (!b, x)).filter
          fun q => (fv g).contains q.2) =
        (((sortQuants none qs [g, h]).2.filter fun q => (fv g).contains q.2).map fun (b, x) => (!b, x)) := by
      rw [List.filter_map]; congr 1
    simp only [hnegq, hψg, h1b, Option.bind_some, Option.map_some]
    refine ⟨_, rfl, ?_⟩
    exact (qU_congr _ (imp_disj ψg ψ2)).trans (h2.trans (qU_congr _ (imp_disj a c).symm))

termination_by sizeOf f
decreasing_by
  all_goals (simp_wf; subst_vars; first | (simp; omega) | (have := List.sizeOf_lt_of_mem ‹_ ∈ _›; simp; omega))

end

end EnfflashVerified.Front
