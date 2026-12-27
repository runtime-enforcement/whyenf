/-
  **`validate` and the excuses of the engine.** The engine drops a delayed effect if one of its excuses holds from the
  valuation of the effect. The loader takes the excuses from `validate`: they hold if `validate` fails for some values
  of the variables that the valuation does not have (`excuses_num`).
-/
import Proof.Named.EfClause
import Proof.Compiler.LoadProg

namespace EnfflashVerified.Gen.Ef.EfProof
open Paper Named Efc.EF.Src Efc.EfLoad Aeneas Aeneas.Std enfflash_core enfflash_core.eval EnfflashCore LoadProof
open Efc (Load.St Core.Arg Core.Atom Core.Filter Core.Clause)

variable {V : Type} [Vals V]

variable {M : Meaning V} {S : Sem V} {A : EFNames V} {sf : Load.St}
variable {ord : Efc.AMap (List ℕ)} {Rd : String → Prop} {R : Rels V} {Re : Interpretation S.voc}

/-- A filter without guards, from the valuation `E`, if `E` has those of its variables that are in `env`. -/
theorem filter_from (hN : Nums M S A sf) (hR : RelsN M S A sf ord Rd R Re) {f : FE} {env : List String}
    {cc : Core.Clause} {cl : eval.Clause V} (hr : ∀ n ∈ reads.go f, Rd n) (hc : ClauseIs' sf ord env ⟨[], f⟩ cc)
    (hl : liftClause cc = some cl) {E : Paper.Val S.voc} (hEn : Numd sf E)
    (hE : ∀ x ∈ feVars f, x ∈ env → (back (M := M) A sf E x).isSome) :
    satFrom Re E (clauseBack S cl) ↔ ∃ v : Vl M, Ext (back (M := M) A sf E) v ∧
      {x | (v x).isSome} = {x | (back (M := M) A sf E x).isSome} ∪ {x | x ∈ feVars f} ∧ holds R v f := by
  have hrc : ∀ n ∈ reads (⟨[], f⟩ : EClause), Rd n := by simpa [reads] using hr
  simp only [liftClause, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hl
  obtain ⟨G, hG, ef, hef, rfl⟩ := hl
  obtain ⟨hr1, hr2⟩ := moveAll_reads (params := env) hrc
  have hfil := fun w => filter_num hN hR w (moveAll env ⟨[], f⟩).2 hr2 hc.filter hef
  -- what the loader's guards and filter say together
  have hm : ∀ v : Vl M, ({x | (v x).isSome} = {x | (back (M := M) A sf E x).isSome} ∪ {x | x ∈ feVars f} ∧ holds R v f) ↔
      ∃ κ ∈ (moveAll env ⟨[], f⟩).1, (∀ γ ∈ κ, atomHolds R v γ) ∧ holds R v (moveAll env ⟨[], f⟩).2 ∧
        {x | (v x).isSome} = {x | (back (M := M) A sf E x).isSome} ∪ {x | x ∈ feVars f} ∪ {x | ∃ γ ∈ κ, x ∈ gpVars γ} := by
    intro v
    have := moves_meets (R := R) (params := env) (X := {x | (back (M := M) A sf E x).isSome} ∪ {x | x ∈ feVars f}) v
      (split f) ([[]], .bool true) (fun g hg x hx => .inr (split_vars f g hg x hx))
    rw [← split_holds_iff] at this
    have h2 : (Meets R ({x | (back (M := M) A sf E x).isSome} ∪ {x | x ∈ feVars f}) [[]] v ∧ holds R v (.bool true)) ↔
        {x | (v x).isSome} = {x | (back (M := M) A sf E x).isSome} ∪ {x | x ∈ feVars f} := by
      simp [Meets, holds]
    rw [← h2, ← this]
    constructor
    · rintro ⟨⟨κ, hκ, a, b⟩, c⟩; exact ⟨κ, hκ, a, c, b⟩
    · rintro ⟨κ, hκ, a, c, b⟩; exact ⟨⟨κ, hκ, a, b⟩, c⟩
  -- each variable of `f` has a value in `E` or in the guards
  have hv : ∀ κ ∈ (moveAll env ⟨[], f⟩).1, ∀ x ∈ feVars f, (back (M := M) A sf E x).isSome ∨ x ∈ κ.flatMap gpVars := by
    intro κ hκ x hx
    obtain ⟨g, hg, hx'⟩ := split_all_vars f x hx
    rcases (moves_vars _ _ κ hκ).2.2 g hg x hx' with h | h
    · exact .inr h
    · rcases List.mem_append.1 (hc.bound κ hκ x h) with h | h
      · exact .inl (hE x hx h)
      · exact .inr h
  have hdom : ∀ κ ∈ (moveAll env ⟨[], f⟩).1, ({x | (back (M := M) A sf E x).isSome} ∪ {x | x ∈ feVars f} ∪
      {x | ∃ γ ∈ κ, x ∈ gpVars γ} : Set String) = {x | (back (M := M) A sf E x).isSome} ∪ {x | x ∈ κ.flatMap gpVars} := by
    intro κ hκ
    ext x
    simp only [Set.mem_union, Set.mem_setOf_eq, List.mem_flatMap]
    constructor
    · rintro ((h | h) | h)
      · exact .inl h
      · exact (hv κ hκ x h).imp_right List.mem_flatMap.1
      · exact .inr h
    · rintro (h | h)
      · exact .inl (.inl h)
      · exact .inr h
  simp only [hm]
  rcases hc.guards with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hG' : G.val = [] := by
      have := liftList_some hG; rw [h2] at this; exact List.forall₂_nil_left_iff.1 this
    unfold clauseBack
    simp only [hG', List.map_nil, satFrom]
    rw [hfil]
    constructor
    · intro h
      obtain ⟨κ, hκ⟩ := List.exists_mem_of_ne_nil _ (moveAll_ne env ⟨[], f⟩)
      obtain rfl := h1 κ hκ
      exact ⟨_, Ext.refl _, [], hκ, by simp, h, by rw [hdom _ hκ]; simp⟩
    · rintro ⟨v, he, κ, hκ, -, h, hd⟩
      obtain rfl := h1 κ hκ
      rw [hdom _ hκ] at hd
      have : back (M := M) A sf E = v := by
        funext x
        by_cases hx : (back (M := M) A sf E x).isSome
        · exact he.eq hx
        · have h4 : ¬ (v x).isSome := fun hv => hx (by
            have : x ∈ {x | (v x).isSome} := hv
            rw [hd] at this; simpa using this)
          simp only [Bool.not_eq_true, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at hx h4
          rw [hx, h4]
      rw [this]; exact h
  · have hGf := liftList_some hG
    have hco : ConjOk (⟨G, ef⟩ : eval.Clause V) := by
      intro k hk hnil
      obtain ⟨cas, hcas, hl⟩ := forall₂_mem_right hGf hk
      obtain ⟨κ, hκ, lo, hi, hi'⟩ := forall₂_mem_right h2 hcas
      have := liftList_some hl
      rw [hnil] at this
      obtain rfl := List.forall₂_nil_right_iff.1 this
      exact conjIs_ne hi' (by simpa using h1 κ hκ) rfl
    have hne : cc.guards ≠ [] := fun h => by
      rw [h] at h2; exact moveAll_ne env ⟨[], f⟩ (List.forall₂_nil_right_iff.1 h2)
    rcases clauseBack_eq S hco with ⟨hn, -⟩ | ⟨π, he, hπ⟩
    · rw [show (⟨G, ef⟩ : eval.Clause V).guards.val = G.val from rfl] at hn
      rw [hn] at hGf; exact absurd (List.forall₂_nil_right_iff.1 hGf) hne
    rw [he]
    simp only [satFrom, Option.mem_def, Option.some.injEq, forall_eq', join_from]
    constructor
    · rintro ⟨k, hk, u, ⟨hext, hd, hat⟩, hf⟩
      have hk' : k.toList ∈ π.toList.map NList.toList := List.mem_map.2 ⟨k, hk, rfl⟩
      rw [hπ] at hk'
      obtain ⟨las, hlas, hkl⟩ := List.mem_map.1 hk'
      obtain ⟨cas, hcas, hl⟩ := forall₂_mem_right hGf hlas
      obtain ⟨κ, hκ, lo, hi, hi'⟩ := forall₂_mem_right h2 hcas
      obtain ⟨c1, c2⟩ := conj_num hN hR u (hr1 κ hκ) hi' (liftList_some hl)
      rw [← hkl] at hd hat
      refine ⟨back A sf u, fun x d hx => ?_, κ, hκ, c1.1 hat, (hfil u).1 hf, ?_⟩
      · have hn : (sf.vars.find x).isSome := by by_contra hn; simp [back, hn] at hx
        rw [back_num hN (numV_ex hN hn)] at hx ⊢
        exact hext _ d hx
      · rw [hdom κ hκ]
        ext x
        simp only [Set.mem_setOf_eq, Set.mem_union]
        by_cases hn : (sf.vars.find x).isSome
        · have hx := numV_ex hN hn
          rw [back_num hN hx, back_num hN hx]
          have h3 : A.var x ∈ u.dom ↔ A.var x ∈ E.dom ∪ varsOf (las.val.map (Atom.abs S)) := by rw [hd]
          rw [Set.mem_union, c2.2] at h3
          refine h3.trans (or_congr Iff.rfl ⟨?_, fun h => ⟨x, h, hx⟩⟩)
          rintro ⟨x', hx', hv'⟩; rw [numV_inj hN hx hv']; exact hx'
        · have h3 : x ∉ κ.flatMap gpVars := fun h => hn (c2.1 x h)
          simp [back, hn, h3]
    · rintro ⟨v, hext, κ, hκ, hat, hf, hd⟩
      rw [hdom κ hκ] at hd
      obtain ⟨cas, hcas, lo, hi, hi'⟩ := forall₂_mem_left h2 hκ
      obtain ⟨las, hlas, hl⟩ := forall₂_mem_left hGf hcas
      have hm : las.val.map (Atom.abs S) ∈ π.toList.map NList.toList := by rw [hπ]; exact List.mem_map.2 ⟨las, hlas, rfl⟩
      obtain ⟨k, hk, hkl⟩ := List.mem_map.1 hm
      have c2 := (conj_num hN hR (fun _ => none) (hr1 κ hκ) hi' (liftList_some hl)).2
      have hnamed : ∀ x, (v x).isSome → (sf.vars.find x).isSome := fun x hx => by
        have : x ∈ {x | (v x).isSome} := hx
        rw [hd] at this
        rcases this with h | h
        · by_contra hn; simp [back, hn] at h
        · exact c2.1 x h
      obtain ⟨u, hu, rfl⟩ := back_surj hN v hnamed
      have c1 := (conj_num hN hR u (hr1 κ hκ) hi' (liftList_some hl)).1
      refine ⟨k, hk, u, ⟨fun y d hy => ?_, ?_, ?_⟩, (hfil u).2 hf⟩
      · obtain ⟨x, hx⟩ := hEn y (by rw [hy]; rfl)
        exact (back_num hN hx).symm.trans (hext x d ((back_num hN hx).trans hy))
      · rw [hkl]
        ext y
        rw [Set.mem_union, c2.2]
        constructor
        · intro hy
          obtain ⟨x, hx⟩ := hu y hy
          have h3 : x ∈ {x | (back (M := M) A sf u x).isSome} := by
            show (back (M := M) A sf u x).isSome; rw [back_num hN hx]; exact hy
          rw [hd] at h3
          rcases h3 with h3 | h3
          · left; have h3 : (back (M := M) A sf E x).isSome := h3
            rwa [back_num hN hx] at h3
          · exact .inr ⟨x, h3, hx⟩
        · intro hy
          have h3 : ∃ x, NumV sf x y ∧ x ∈ ({x | (back (M := M) A sf E x).isSome} ∪ {x | x ∈ κ.flatMap gpVars} : Set String) := by
            rcases hy with hy | ⟨x, h, hx⟩
            · obtain ⟨x, hx⟩ := hEn y hy
              refine ⟨x, hx, .inl ?_⟩
              show (back (M := M) A sf E x).isSome; rw [back_num hN hx]; exact hy
            · exact ⟨x, hx, .inr h⟩
          obtain ⟨x, hx, h3⟩ := h3
          rw [← hd] at h3
          have h3 : (back (M := M) A sf u x).isSome := h3
          rwa [back_num hN hx] at h3
      · rw [hkl]; exact c1.2 hat

/-- More values, for the variables of a set that includes those that have one. -/
theorem ext_dom (v : Vl M) (X : Set String) : ∃ u : Vl M, Ext v u ∧ {x | (u x).isSome} = {x | (v x).isSome} ∪ X := by
  classical
  refine ⟨fun x => if (v x).isSome then v x else if x ∈ X then some default else none, fun x d h => ?_, ?_⟩
  · simp [h]
  · ext x
    simp only [Set.mem_setOf_eq, Set.mem_union]
    by_cases h : (v x).isSome
    · simp [h]
    · by_cases hx : x ∈ X <;> simp [h, hx]

/-- `validate` holds from the valuation `v`: for all values of its variables that `v` does not have. -/
def HoldsFrom (R : Rels V) (v : Vl M) (φ : FE) : Prop :=
  ∀ u : Vl M, Ext v u → {x | (u x).isSome} = {x | (v x).isSome} ∪ {x | x ∈ feVars φ} → holds R u φ

theorem holdsFrom_and {v : Vl M} {a b : FE} : HoldsFrom R v (.and a b) ↔ HoldsFrom R v a ∧ HoldsFrom R v b := by
  constructor
  · intro h
    refine ⟨fun u hu hd => ?_, fun u hu hd => ?_⟩
    · obtain ⟨w, hw, hwd⟩ := ext_dom u {x | x ∈ feVars b}
      refine (holds_congr a fun x hx => (hw.eq ?_).symm).1 (h w (hu.trans hw) ?_).1
      · have : x ∈ {x | (u x).isSome} := by rw [hd]; exact .inr hx
        exact this
      · rw [hwd, hd, Set.union_assoc]; congr 1; ext x; simp [feVars]
    · obtain ⟨w, hw, hwd⟩ := ext_dom u {x | x ∈ feVars a}
      refine (holds_congr b fun x hx => (hw.eq ?_).symm).1 (h w (hu.trans hw) ?_).2
      · have : x ∈ {x | (u x).isSome} := by rw [hd]; exact .inr hx
        exact this
      · rw [hwd, hd, Set.union_assoc]; congr 1; ext x; simp [feVars, or_comm]
  · rintro ⟨h1, h2⟩ u hu hd
    -- the part of `u` that `v` and the variables of one side have
    have key : ∀ f : FE, (∀ x ∈ feVars f, x ∈ feVars (.and a b)) → HoldsFrom R v f → holds R u f := by
      classical
      intro f hf h
      have hdu : ∀ x, (u x).isSome ↔ (v x).isSome ∨ x ∈ feVars (.and a b) := fun x => by
        have : x ∈ {x | (u x).isSome} ↔ x ∈ ({x | (v x).isSome} ∪ {x | x ∈ feVars (.and a b)} : Set String) := by rw [hd]
        exact this
      refine (holds_congr f fun x hx => ?_).1 (h (fun x => if (v x).isSome ∨ x ∈ feVars f then u x else none) ?_ ?_)
      · simp [hx]
      · intro x d hx; simp [hx, hu x d hx]
      · ext x
        simp only [Set.mem_setOf_eq, Set.mem_union]
        by_cases h3 : (v x).isSome ∨ x ∈ feVars f
        · rw [if_pos h3, hdu]; exact ⟨fun _ => h3, fun _ => h3.imp_right (hf x)⟩
        · simp [if_neg h3, h3]
    exact ⟨key a (fun x hx => by simp [feVars, hx]) h1, key b (fun x hx => by simp [feVars, hx]) h2⟩

/-- `HoldsFrom` looks only at the values of the variables of `φ`. -/
theorem holdsFrom_congr {v w : Vl M} {φ : FE} (h : ∀ x ∈ feVars φ, v x = w x) : HoldsFrom R v φ ↔ HoldsFrom R w φ := by
  have key : ∀ {v w : Vl M}, (∀ x ∈ feVars φ, v x = w x) → HoldsFrom R v φ → HoldsFrom R w φ := by
    classical
    intro v w h hv u hu hd
    refine (holds_congr φ fun x hx => ?_).1 (hv (fun x => if x ∈ feVars φ then u x else v x) (fun x d hx => ?_) ?_)
    · simp [hx]
    · by_cases h3 : x ∈ feVars φ
      · simp only [h3, if_true]; exact hu x d ((h x h3).symm.trans hx)
      · simp only [h3, if_false]; exact hx
    · ext x
      simp only [Set.mem_setOf_eq, Set.mem_union]
      by_cases h3 : x ∈ feVars φ
      · have : x ∈ {x | (u x).isSome} := by rw [hd]; exact .inr h3
        simpa [h3] using this
      · simp [h3]
  exact ⟨key h, key fun x hx => (h x hx).symm⟩

theorem f2_append {α β : Type} {Q : α → β → Prop} : ∀ {l l' : List α} {m : List β}, List.Forall₂ Q (l ++ l') m →
    ∃ m1 m2, List.Forall₂ Q l m1 ∧ List.Forall₂ Q l' m2 ∧ m = m1 ++ m2
  | [], _, m, h => ⟨[], m, .nil, h, rfl⟩
  | _ :: _, _, _, .cons h1 h2 => by
    obtain ⟨m1, m2, a, b, rfl⟩ := f2_append h2; exact ⟨_ :: m1, m2, .cons h1 a, b, rfl⟩

/-- **The excuses hold from a valuation if `validate` does not.** -/
theorem excuses_num (hN : Nums M S A sf) (hR : RelsN M S A sf ord Rd R Re) {env : List String} {E : Paper.Val S.voc}
    (hEn : Numd sf E) : ∀ (φ : FE) {s t : Load.St} {cs : List Core.Clause} {cls : List (eval.Clause V)},
    LoadProof.Runs (Efc.Load.excuses env (fe φ)) s cs t → Ok s → s.orders = ord → Le t sf →
    List.Forall₂ (fun a b => liftClause a = some b) cs cls → (∀ n ∈ reads.go φ, Rd n) →
    (∀ x ∈ feVars φ, x ∈ env → (back (M := M) A sf E x).isSome) →
    ((∃ cl ∈ cls, satFrom Re E (clauseBack S cl)) ↔ ¬ HoldsFrom R (back (M := M) A sf E) φ)
  | .and a b, s, t, cs, cls, h, hok, ho, hle, hl, hr, hE => by
    simp only [fe, Efc.Load.excuses] at h
    obtain ⟨c1, t1, h1, h2⟩ := runs_bind h
    obtain ⟨c2, t2, h3, h4⟩ := runs_bind h2
    obtain ⟨rfl, rfl⟩ := runs_pure h4
    obtain ⟨-, k1, o1⟩ := excuses_step h1 hok
    obtain ⟨l2, -, -⟩ := excuses_step h3 k1
    obtain ⟨d1, d2, e1, e2, rfl⟩ := f2_append hl
    have i1 := excuses_num hN hR hEn a h1 hok ho (l2.trans hle) e1 (fun n hn => hr n (by simp [reads.go, hn]))
      (fun x hx => hE x (by simp [feVars, hx]))
    have i2 := excuses_num hN hR hEn b h3 k1 (o1.trans ho) hle e2 (fun n hn => hr n (by simp [reads.go, hn]))
      (fun x hx => hE x (by simp [feVars, hx]))
    rw [holdsFrom_and, not_and_or, ← i1, ← i2]
    simp only [List.mem_append, or_and_right, exists_or]
  | .not f, s, t, cs, cls, h, hok, ho, hle, hl, hr, hE => by
    simp only [fe, Efc.Load.excuses] at h
    obtain ⟨⟨cc, rs⟩, t1, h1, h2⟩ := runs_bind h
    obtain ⟨rfl, rfl⟩ := runs_pure h2
    cases hl with
    | cons hl1 hl2 =>
      cases hl2
      have hc := clause_isN (c := ⟨[], f⟩) h1 hok hle
      rw [ho] at hc
      simp only [List.mem_singleton, exists_eq_left]
      rw [filter_from (f := f) hN hR hr hc hl1 hEn hE]
      simp only [HoldsFrom, holds, feVars]
      push_neg
      rfl
  | .bool _, s, t, cs, cls, h, _, _, _, _, _, _ | .lookup .., s, t, cs, cls, h, _, _, _, _, _, _
  | .cmp .., s, t, cs, cls, h, _, _, _, _, _, _ | .or .., s, t, cs, cls, h, _, _, _, _, _, _ => by
    simp only [fe, Efc.Load.excuses] at h; exact (runs_throw h).elim

end EnfflashVerified.Gen.Ef.EfProof
