/-
  **`pushQuants` keeps the meaning** (`push_equiv`): `pushQuants qs f` is equivalent to the
  quantifiers `qs` applied to `f`.  `sortQuants` splits the innermost block of quantifiers of one
  kind (`sortQuants_spec`) into those over a variable free in exactly one of the formulas (pushed
  into it) and the others; mini-scoping (`Front/Quant.lean`) does the rest.
-/
import Proof.Front.Quant
import Proof.Front.QuantFv

namespace EnfflashVerified.Front
open Paper Efc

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

end EnfflashVerified.Front
