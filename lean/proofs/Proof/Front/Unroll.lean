/-
  **Reading `unrollLet`'s instances** (`F.inl`, how `pullLets` reads `pred'` and `flet'`): a use
  `pred' r ts b` of a let `r(x̄) = g` means the let's event at `ts`; `pullLets` reads it as the
  instance `b`. When `F.primeOk` holds (each instance is `g` at `ts` up to α-equivalence,
  `instOk`), `F.inl f` means what `f` means on a structure without events of `f`'s lets
  (`unroll_sem`).
-/
import Proof.Front.SubstSem
import Proof.Front.PullMain
import Proof.Front.Pass
import Proof.Compiler.FormNames

namespace EnfflashVerified.Front
open Paper Logic Efc

set_option linter.unusedSectionVars false

variable {V : Type} {S : EnfflashCore.Sem V}

/-! ### An instance means its let's body at the arguments -/

section Inst
variable {N : Names String V} {X : Set String}

/-- The arguments' values at the parameters, `v` elsewhere. -/
def instVal (N : Names String V) (xs : List String) (ts : List (Efc.Term String)) (v : Val S.voc) : Val S.voc :=
  fun z => match (xs.zip ts).find? (fun p => N.var p.1 == z) with
    | some p => Paper.Term.eval v (term (S := S) N p.2)
    | none => v z

theorem instVal_at (hinj : VarInj N X) {xs : List String} {ts : List (Efc.Term String)} (hl : xs.length = ts.length)
    (hnd : xs.Nodup) (hxX : ∀ x ∈ xs, x ∈ X) (v : Val S.voc) {p : String × Efc.Term String} (hp : p ∈ xs.zip ts) :
    instVal N xs ts v (N.var p.1) = Paper.Term.eval v (term (S := S) N p.2) := by
  simp only [instVal]
  have hfind : ((xs.zip ts).find? (fun q => N.var q.1 == N.var p.1)).isSome := by
    rw [List.find?_isSome]; exact ⟨p, hp, by simp⟩
  obtain ⟨q, hq⟩ := Option.isSome_iff_exists.1 hfind
  have hqm := List.mem_of_find?_eq_some hq
  have hqe := List.find?_some hq
  simp only [beq_iff_eq] at hqe
  have hq1 : q.1 = p.1 := hinj _ (hxX _ (List.of_mem_zip hqm).1) _ (hxX _ (List.of_mem_zip hp).1) hqe
  have hnd' : ((xs.zip ts).map Prod.fst).Nodup := by
    rw [List.map_fst_zip (le_of_eq hl)]; exact hnd
  have : q = p := List.inj_on_of_nodup_map hnd' hqm hp hq1
  rw [hq, this]

theorem instVal_off (hinj : VarInj N X) {xs : List String} {ts : List (Efc.Term String)} (hxX : ∀ x ∈ xs, x ∈ X)
    (v : Val S.voc) {y : String} (hyX : y ∈ X) (hy : y ∉ xs) : instVal N xs ts v (N.var y) = v (N.var y) := by
  simp only [instVal]
  have : (xs.zip ts).find? (fun q => N.var q.1 == N.var y) = none := by
    rw [List.find?_eq_none]
    intro q hq he
    simp only [beq_iff_eq] at he
    have := hinj _ (hxX _ (List.of_mem_zip hq).1) _ hyX he
    exact hy (this ▸ (List.of_mem_zip hq).1)
  rw [this]

theorem fvList_mem : ∀ {ts : List (Efc.Term String)} {t : Efc.Term String}, t ∈ ts →
    ∀ z ∈ Term.fvList [t], z ∈ Term.fvList ts
  | u :: us, t, ht, z, hz => by
    rw [fvList_cons]
    rcases List.mem_cons.1 ht with rfl | ht
    · exact List.mem_append_left _ hz
    · exact List.mem_append_right _ (fvList_mem ht z hz)

theorem forall₂_some {α β : Type} {R : α → β → Prop} : ∀ {l : List α} {l' : List β}, List.Forall₂ R l l' →
    ∀ a ∈ l, ∃ b, R a b := forall₂_mem_left

/-- **An instance means its let's body at the arguments.** -/
theorem inst_sem (hinj : VarInj N X) (hfl : ∀ a b : Efc.Dom, Efc.Dom.beq a b = true → N.dom a = N.dom b)
    {xs : List String} {G B b' : Efc.F String Unit} {ts : List (Efc.Term String)} {m : VMap String (Efc.Term String)}
    (hpl : F.plain G = true) (hfvG : ∀ x ∈ fv G, x ∈ xs)
    (hbv : ∀ z ∈ bvF G, z ∉ Term.fvList ts) (hfvB : ∀ x ∈ fv B, x ∈ Term.fvList ts)
    (hm : substOf xs ts = .ok m) (hb' : subst m G = .ok b') (hal : F.alpha [] (F.spec b') (F.spec B) = true)
    (hxX : ∀ x ∈ xs, x ∈ X) (hGX : ∀ x ∈ F.allVars G, x ∈ X) (htX : ∀ x ∈ Term.fvList ts, x ∈ X)
    (htX' : ∀ x ∈ Term.allVarsL ts, x ∈ X) (hBX : ∀ x ∈ F.allVars B, x ∈ X)
    (hsBX : ∀ x ∈ F.allVars (F.spec B), x ∈ X) (hsbX : ∀ x ∈ F.allVars (F.spec b'), x ∈ X)
    (hpB : F.hasPrime B = false) {A : UFormula S.voc} (hA : formula N G = some A) :
    ∃ ψ, formula N B = some ψ ∧ ψ.fv ⊆ Paper.Term.varsList (terms (S := S) N ts) ∧
      ∀ σ v i ds, Paper.Term.evalList v (terms (S := S) N ts) = some ds →
        (ψ.sat σ v i ↔ ∃ v' : Val S.voc, v'.Covers A.fv ∧ (xs.map N.var).map v' = ds.map some ∧ A.sat σ v' i) := by
  obtain ⟨hl, hnd, hf⟩ := substOf_spec hm
  have hok : MapOk X m := fun y t hyt => by
    obtain ⟨-, ht⟩ := substOf_val hm hyt
    exact fun z hz => htX z (fvList_mem ht z hz)
  have hfree : MapFree (bvF G) m := fun x hx y t hyt hxt => by
    obtain ⟨-, ht⟩ := substOf_val hm hyt
    exact hbv x hx (fvList_mem ht x hxt)
  obtain ⟨ψ', hψ', iS⟩ := sbs_formula hinj G hb' hA hpl hok hfree hGX
  obtain ⟨ψ, hψ, he⟩ := convert_equiv hinj hfl hsbX hsBX hal (by rw [formula_spec]; exact hψ')
  rw [formula_spec] at hψ
  have hid : ∀ x y : String, VarLike.ident x = VarLike.ident y → N.var x = N.var y := fun x y e => by
    rw [show x = y from e]
  refine ⟨ψ, hψ, ?_, fun σ v i ds hds => ?_⟩
  · have hp := fv_corr hid X hinj (g := .mk (.pred "" ts) ()) rfl (fun x hx => htX' x hx) (ψ := (UFormula.pred (N.ev "") (terms (S := S) N ts) : UFormula S.voc)) rfl
    rw [fv_corr hid X hinj hpB hBX hψ]
    simp only [UFormula.fv] at hp; rw [hp]
    rintro y ⟨x, hx, rfl⟩
    exact ⟨x, by simpa [Efc.fv, fvForm, mem_setOfList] using hfvB x hx, rfl⟩
  · have hds2 := (evalList_iff v ts ds).1 hds
    have hag : Ag N m {y | y ∈ F.allVars G} v (instVal N xs ts v) := by
      intro y hy
      by_cases hyx : y ∈ xs
      · obtain ⟨t, ht⟩ := mem_zip_left hyx hl
        simp only [Efc.Term.subst, hf _ ht, Option.getD_some]
        exact (instVal_at hinj hl hnd hxX v ht).symm
      · simp only [Efc.Term.subst, substOf_none hm hyx, Option.getD_none, term, Paper.Term.eval]
        exact (instVal_off hinj hxX v (hGX y hy) hyx).symm
    have hR : ArgsAt N xs ts v (instVal N xs ts v) := fun p hp => instVal_at hinj hl hnd hxX v hp
    have hmap := map_of_argsAt hl hds2 hR
    have hAfv : ∀ y ∈ A.fv, ∃ x ∈ xs, N.var x = y := fun y hy => by
      obtain ⟨x, hx, rfl⟩ := formula_efv (fun x y e => by rw [show x = y from e]) G hA y hy
      exact ⟨x, hfvG x hx, rfl⟩
    rw [← he.2 σ v i, iS σ v _ hag i]
    constructor
    · intro hs
      refine ⟨_, fun y hy => ?_, hmap, hs⟩
      obtain ⟨x, hx, rfl⟩ := hAfv y hy
      obtain ⟨t, ht⟩ := mem_zip_left hx hl
      rw [instVal_at hinj hl hnd hxX v ht]
      obtain ⟨d, hd⟩ := forall₂_mem_left hds2 t (List.of_mem_zip ht).2
      simp [hd]
    · rintro ⟨v', -, hmap', hs⟩
      refine (Mean.sat_congr A σ v' _ i fun y hy => ?_).1 hs
      obtain ⟨x, hx, rfl⟩ := hAfv y hy
      rw [← hmap] at hmap'
      have := List.map_inj_left.1 hmap' (N.var x) (List.mem_map_of_mem hx)
      exact this
end Inst

/-! ### `F.inl` on names, `pred'`, lets -/

section InlFacts
variable {ν : Type} [VarLike ν]

mutual
theorem fNames_inl_form : ∀ (f : Form ν Unit) (i : Unit), ∀ n ∈ fNames (F.inl (.mk f i)), n ∈ formNames f
  | .TT, _, n, hn | .FF, _, n, hn | .eqConst .., _, n, hn | .pred .., _, n, hn => by
    simpa [F.inl, Form.inl, fNames] using hn
  | .pred' _ _ (.mk b bi), _, n, hn => by
    simp only [F.inl, Form.inl, fNames] at hn
    simp only [formNames, fNames, List.mem_cons]; exact .inr (fNames_inl_form b bi n hn)
  | .flet' _ _ _ _ (.mk h hi), _, n, hn => by
    simp only [F.inl, Form.inl, fNames] at hn
    simp only [formNames, fNames, List.mem_cons, List.mem_append]
    exact .inr (.inr (fNames_inl_form h hi n hn))
  | .flet _ _ _ f g, _, n, hn => by
    simp only [F.inl, Form.inl, fNames, formNames, List.mem_cons, List.mem_append] at hn ⊢
    rcases hn with h | h | h
    · exact .inl h
    · exact .inr (.inl (fNames_inl f n h))
    · exact .inr (.inr (fNames_inl g n h))
  | .agg _ _ _ _ f, _, n, hn | .top _ _ _ _ f, _, n, hn | .neg f, _, n, hn | .exists _ f, _, n, hn
  | .forall _ f, _, n, hn | .prev _ f, _, n, hn | .next _ f, _, n, hn | .once _ f, _, n, hn
  | .eventually _ f, _, n, hn | .historically _ f, _, n, hn | .always _ f, _, n, hn | .type f _, _, n, hn
  | .label _ f, _, n, hn => by
    simp only [F.inl, Form.inl, fNames, formNames] at hn ⊢; exact fNames_inl f n hn
  | .imp _ f g, _, n, hn | .since _ _ f g, _, n, hn | .until _ _ f g, _, n, hn => by
    simp only [F.inl, Form.inl, fNames, formNames, List.mem_append] at hn ⊢
    exact hn.imp (fNames_inl f n) (fNames_inl g n)
  | .and _ fs, _, n, hn | .or _ fs, _, n, hn => by
    simp only [F.inl, Form.inl, fNames, formNames] at hn ⊢; exact fNames_inlL fs n hn
theorem fNames_inl : ∀ (f : F ν Unit), ∀ n ∈ fNames (F.inl f), n ∈ fNames f
  | .mk f i, n, hn => fNames_inl_form f i n hn
theorem fNames_inlL : ∀ (fs : List (F ν Unit)), ∀ n ∈ fNamesL (F.inlList fs), n ∈ fNamesL fs
  | [], n, hn => by simp [F.inlList, fNamesL] at hn
  | f :: fs, n, hn => by
    simp only [F.inlList, fNamesL, List.mem_append] at hn ⊢
    exact hn.imp (fNames_inl f n) (fNames_inlL fs n)
end

mutual
theorem hasPrime_inl_form : ∀ (f : Form ν Unit) (i : Unit), F.hasPrime (F.inl (.mk f i)) = false
  | .TT, _ | .FF, _ | .eqConst .., _ | .pred .., _ => by simp [F.inl, Form.inl, F.hasPrime, Form.hasPrime]
  | .pred' _ _ (.mk b bi), _ => hasPrime_inl_form b bi
  | .flet' _ _ _ _ (.mk h hi), _ => hasPrime_inl_form h hi
  | .flet _ _ _ f g, _ | .imp _ f g, _ | .since _ _ f g, _ | .until _ _ f g, _ => by
    simp only [F.inl, Form.inl, F.hasPrime, Form.hasPrime, hasPrime_inl f, hasPrime_inl g, Bool.or_false]
  | .agg _ _ _ _ f, _ | .top _ _ _ _ f, _ | .neg f, _ | .exists _ f, _ | .forall _ f, _ | .prev _ f, _
  | .next _ f, _ | .once _ f, _ | .eventually _ f, _ | .historically _ f, _ | .always _ f, _ | .type f _, _
  | .label _ f, _ => by simp only [F.inl, Form.inl, F.hasPrime, Form.hasPrime, hasPrime_inl f]
  | .and _ fs, _ | .or _ fs, _ => by simp only [F.inl, Form.inl, F.hasPrime, Form.hasPrime, hasPrime_inlL fs]
theorem hasPrime_inl : ∀ (f : F ν Unit), F.hasPrime (F.inl f) = false
  | .mk f i => hasPrime_inl_form f i
theorem hasPrime_inlL : ∀ (fs : List (F ν Unit)), F.hasPrimeL (F.inlList fs) = false
  | [] => rfl
  | f :: fs => by simp only [F.inlList, F.hasPrimeL, hasPrime_inl f, hasPrime_inlL fs, Bool.or_false]
end

mutual
theorem letArs_inl_form : ∀ (f : Form ν Unit) (i : Unit), (F.letArs (F.inl (.mk f i))).Sublist (Form.letArs f)
  | .TT, _ | .FF, _ | .eqConst .., _ | .pred .., _ => by simp [F.inl, Form.inl, F.letArs]
  | .pred' _ _ (.mk b bi), _ => by
    simp only [F.inl, Form.inl, F.letArs, Form.letArs]; exact letArs_inl_form b bi
  | .flet' _ _ _ _ (.mk h hi), _ => by
    simp only [F.inl, Form.inl, F.letArs, Form.letArs]
    exact ((letArs_inl_form h hi).trans (List.sublist_append_right _ _)).cons _
  | .flet _ _ _ f g, _ => by
    simp only [F.inl, Form.inl, F.letArs, Form.letArs]
    exact ((letArs_inl f).append (letArs_inl g)).cons_cons _
  | .imp _ f g, _ | .since _ _ f g, _ | .until _ _ f g, _ => by
    simp only [F.inl, Form.inl, F.letArs, Form.letArs]; exact (letArs_inl f).append (letArs_inl g)
  | .agg _ _ _ _ f, _ | .top _ _ _ _ f, _ | .neg f, _ | .exists _ f, _ | .forall _ f, _ | .prev _ f, _
  | .next _ f, _ | .once _ f, _ | .eventually _ f, _ | .historically _ f, _ | .always _ f, _ | .type f _, _
  | .label _ f, _ => by simp only [F.inl, Form.inl, F.letArs, Form.letArs]; exact letArs_inl f
  | .and _ fs, _ | .or _ fs, _ => by simp only [F.inl, Form.inl, F.letArs, Form.letArs]; exact letArs_inlL fs
theorem letArs_inl : ∀ (f : F ν Unit), (F.letArs (F.inl f)).Sublist (F.letArs f)
  | .mk f i => letArs_inl_form f i
theorem letArs_inlL : ∀ (fs : List (F ν Unit)), (F.letArsL (F.inlList fs)).Sublist (F.letArsL fs)
  | [] => by simp [F.inlList, F.letArsL]
  | f :: fs => by simp only [F.inlList, F.letArsL]; exact (letArs_inl f).append (letArs_inlL fs)
end
end InlFacts

mutual
theorem hasPrime_mapV_form {ν μ : Type} (r : ν → μ) : ∀ (f : Form ν Unit) (i : Unit),
    F.hasPrime (F.mapV r (.mk f i)) = F.hasPrime (.mk f i)
  | .TT, _ | .FF, _ | .eqConst .., _ | .pred .., _ | .pred' .., _ | .flet' .., _ => by
    simp [F.mapV, Form.mapV, F.hasPrime, Form.hasPrime]
  | .flet _ _ _ f g, _ | .imp _ f g, _ | .since _ _ f g, _ | .until _ _ f g, _ => by
    simp only [F.mapV, Form.mapV, F.hasPrime, Form.hasPrime] at *
    rw [hasPrime_mapV r f, hasPrime_mapV r g]
  | .agg _ _ _ _ f, _ | .top _ _ _ _ f, _ | .neg f, _ | .exists _ f, _ | .forall _ f, _ | .prev _ f, _
  | .next _ f, _ | .once _ f, _ | .eventually _ f, _ | .historically _ f, _ | .always _ f, _ | .type f _, _
  | .label _ f, _ => by simp only [F.mapV, Form.mapV, F.hasPrime, Form.hasPrime]; exact hasPrime_mapV r f
  | .and _ fs, _ | .or _ fs, _ => by simp only [F.mapV, Form.mapV, F.hasPrime, Form.hasPrime]; exact hasPrime_mapVL r fs
theorem hasPrime_mapV {ν μ : Type} (r : ν → μ) : ∀ (f : F ν Unit), F.hasPrime (F.mapV r f) = F.hasPrime f
  | .mk f i => hasPrime_mapV_form r f i
theorem hasPrime_mapVL {ν μ : Type} (r : ν → μ) : ∀ (fs : List (F ν Unit)), F.hasPrimeL (F.mapVList r fs) = F.hasPrimeL fs
  | [] => rfl
  | f :: fs => by simp only [F.mapVList, F.hasPrimeL, hasPrime_mapV r f, hasPrime_mapVL r fs]
end

/-! ### The relation between a formula and the formula `pullLets` reads -/

section Rel
variable {Voc : Vocabulary}

/-- A let in scope as the formula reads it: its name's number, whether `unrollLet` dropped it
    (`flet'`), its parameters' numbers, and its body as `pullLets` reads it. -/
abbrev LetS (Voc : Vocabulary) := Voc.ℰ × Bool × List Voc.𝕍 × UFormula Voc

/-- The names of the dropped lets. -/
def dropped (L : List (LetS Voc)) : Set Voc.ℰ := {E | ∃ xs A, (E, true, xs, A) ∈ L}

/-- `σ₁` (with the lets of `L`) and `σ₂` (as `pullLets` reads the formula) agree but on the
    dropped lets, whose events on `σ₁` are those of their bodies on `σ₂`, as for the kept lets,
    and have no events of the names `P` of lets to come. -/
structure UInv (L : List (LetS Voc)) (P : Set Voc.ℰ) (σ₁ σ₂ : Str Voc.toSignature) : Prop where
  τ : σ₁.τ = σ₂.τ
  ag : ∀ i (ev : Paper.Event Voc.toSignature), ev.e ∉ dropped L → (ev ∈ σ₁.D i ↔ ev ∈ σ₂.D i)
  ch : ∀ q ∈ L, ∀ i (ev : Paper.Event Voc.toSignature), ev.e = q.1 →
    (ev ∈ σ₁.D i ↔ ∃ v' : Val Voc, v'.Covers q.2.2.2.fv ∧ q.2.2.1.map v' = ev.args.map some ∧ q.2.2.2.sat σ₂ v' i)
  no1 : NoEv σ₁ P
  no2 : NoEv σ₂ P

/-- `ψ` is how `pullLets` reads `φ`. -/
def UR (L : List (LetS Voc)) (P : Set Voc.ℰ) (φ ψ : UFormula Voc) : Prop :=
  ψ.fv ⊆ φ.fv ∧ ∀ σ₁ σ₂, UInv L P σ₁ σ₂ → Rel σ₂ σ₁ φ ψ

variable {L : List (LetS Voc)} {P : Set Voc.ℰ}

theorem ur_top : UR L P (.top : UFormula Voc) .top := ⟨fun _ h => h, fun _ _ _ => rel_top⟩

theorem ur_eq (t : Paper.Term Voc) (c : Voc.𝔻) : UR L P (.eq t c) (.eq t c) := ⟨fun _ h => h, fun _ _ _ _ _ _ => Iff.rfl⟩

theorem ur_neg {B B1 : UFormula Voc} (h : UR L P B B1) : UR L P (.neg B) (.neg B1) :=
  ⟨by simp only [UFormula.fv]; exact h.1, fun σ₁ σ₂ hI => rel_neg (h.2 σ₁ σ₂ hI)⟩

theorem ur_and {B B1 C C1 : UFormula Voc} (h : UR L P B B1) (h' : UR L P C C1) : UR L P (.and B C) (.and B1 C1) :=
  ⟨by simp only [UFormula.fv]; exact Set.union_subset_union h.1 h'.1, fun σ₁ σ₂ hI => rel_and (h.2 σ₁ σ₂ hI) (h'.2 σ₁ σ₂ hI)⟩

theorem ur_ex (x : Voc.𝕍) {B B1 : UFormula Voc} (h : UR L P B B1) : UR L P (.ex x B) (.ex x B1) :=
  ⟨by simp only [UFormula.fv]; exact Set.diff_subset_diff_left h.1, fun σ₁ σ₂ hI => rel_ex x (h.2 σ₁ σ₂ hI)⟩

theorem ur_next (I : Paper.Interval) {B B1 : UFormula Voc} (h : UR L P B B1) : UR L P (.next I B) (.next I B1) :=
  ⟨by simp only [UFormula.fv]; exact h.1, fun σ₁ σ₂ hI => rel_next hI.τ.symm (h.2 σ₁ σ₂ hI)⟩

theorem ur_prev (I : Paper.Interval) {B B1 : UFormula Voc} (h : UR L P B B1) : UR L P (.prev I B) (.prev I B1) :=
  ⟨by simp only [UFormula.fv]; exact h.1, fun σ₁ σ₂ hI => rel_prev hI.τ.symm (h.2 σ₁ σ₂ hI)⟩

theorem ur_since (I : Paper.Interval) {B B1 C C1 : UFormula Voc} (h : UR L P B B1) (h' : UR L P C C1) :
    UR L P (.since I B C) (.since I B1 C1) :=
  ⟨by simp only [UFormula.fv]; exact Set.union_subset_union h.1 h'.1, fun σ₁ σ₂ hI => rel_since hI.τ.symm (h.2 σ₁ σ₂ hI) (h'.2 σ₁ σ₂ hI)⟩

theorem ur_until (I : Paper.Interval) {B B1 C C1 : UFormula Voc} (h : UR L P B B1) (h' : UR L P C C1) :
    UR L P (.«until» I B C) (.«until» I B1 C1) :=
  ⟨by simp only [UFormula.fv]; exact Set.union_subset_union h.1 h'.1, fun σ₁ σ₂ hI => rel_until hI.τ.symm (h.2 σ₁ σ₂ hI) (h'.2 σ₁ σ₂ hI)⟩

theorem ur_agg {ys : List Voc.𝕍} {ω : Voc.Ω} {ss : List (Paper.Term Voc)} {gs : List Voc.𝕍} {B B1 : UFormula Voc}
    (h : UR L P B B1) (hr : B.fv ⊆ B1.fv) : UR L P (.agg ys ω ss gs B) (.agg ys ω ss gs B1) :=
  ⟨fun _ h => h, fun σ₁ σ₂ hI => rel_agg (h.2 σ₁ σ₂ hI) (Set.Subset.antisymm h.1 hr)⟩

theorem ur_conjU : ∀ {φs ψs : List (UFormula Voc)}, List.Forall₂ (UR L P) φs ψs → UR L P (conjU φs) (conjU ψs)
  | [], [], _ => ur_top
  | [_], [_], .cons h .nil => h
  | _ :: _ :: _, _ :: _ :: _, .cons h hs => ur_and h (ur_conjU hs)
  | [_], _ :: _ :: _, .cons _ h => by cases h
  | _ :: _ :: _, [_], .cons _ h => by cases h

theorem ur_disjU : ∀ {φs ψs : List (UFormula Voc)}, List.Forall₂ (UR L P) φs ψs → UR L P (disjU φs) (disjU ψs)
  | [], [], _ => ur_neg ur_top
  | [_], [_], .cons h .nil => h
  | _ :: _ :: _, _ :: _ :: _, .cons h hs => ur_neg (ur_and (ur_neg h) (ur_neg (ur_disjU hs)))
  | [_], _ :: _ :: _, .cons _ h => by cases h
  | _ :: _ :: _, [_], .cons _ h => by cases h
end Rel

/-! ### The induction -/

section Unr
variable {N : Names String V} {EN X : Set String}

/-- An entry of `F.primeOk`'s scope. -/
abbrev PEnt := String × Bool × List TVar × TyFormula

/-- A let of the scope and how the formula reads it. -/
def LetRel (N : Names String V) (q : PEnt) (s : LetS S.voc) : Prop :=
  s.1 = N.ev q.1 ∧ s.2.1 = q.2.1 ∧ s.2.2.1 = q.2.2.1.map (fun x => N.var x.1) ∧
    formula (liftN N) (F.inl q.2.2.2) = some s.2.2.2 ∧ S.voc.ι s.1 = q.2.2.1.length

/-- What the induction needs of a part of the formula, with its names `fn`, lets `ln`, the
    variables of its instances `pv` and its lets' arities `la`. -/
structure UH (N : Names String V) (EN X : Set String) (P : Set Aeneas.Std.U32) (env : List PEnt)
    (fn ln pv : List String) (la : List (String × Nat)) : Prop where
  fn : ∀ n ∈ fn, n ∈ EN
  lnE : ∀ n ∈ ln, n ∈ EN
  nd : (env.map (·.1) ++ ln).Nodup
  lp : ∀ n ∈ ln, N.ev n ∈ P
  pv : ∀ x ∈ pv, x ∈ X
  ar : ∀ p ∈ la, S.voc.ι (N.ev p.1) = p.2
  ev : ∀ q ∈ env, q.1 ∈ EN ∧ ∀ n ∈ fNames (F.inl q.2.2.2), n ∈ EN

theorem UH.sub {P : Set Aeneas.Std.U32} {env : List PEnt} {fn ln pv fn' ln' pv' : List String}
    {la la' : List (String × Nat)} (h : UH (S := S) N EN X P env fn ln pv la) (hfn : ∀ n ∈ fn', n ∈ fn)
    (hln : ln'.Sublist ln) (hpv : ∀ x ∈ pv', x ∈ pv) (hla : ∀ p ∈ la', p ∈ la) :
    UH (S := S) N EN X P env fn' ln' pv' la' :=
  ⟨fun n hn => h.fn n (hfn n hn), fun n hn => h.lnE n (hln.subset hn), h.nd.sublist (hln.append_left _),
    fun n hn => h.lp n (hln.subset hn), fun x hx => h.pv x (hpv x hx), fun p hp => h.ar p (hla p hp), h.ev⟩

theorem forall₂_left {α β : Type} {R : α → β → Prop} : ∀ {l : List α} {l' : List β}, List.Forall₂ R l l' →
    ∀ a ∈ l, ∃ b ∈ l', R a b
  | _, _, .nil, _, h => by simp at h
  | _, _, .cons h1 h2, a, h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact ⟨_, List.mem_cons_self .., h1⟩
    · obtain ⟨b, hb, hr⟩ := forall₂_left h2 a h; exact ⟨b, List.mem_cons_of_mem _ hb, hr⟩

theorem forall₂_right {α β : Type} {R : α → β → Prop} : ∀ {l : List α} {l' : List β}, List.Forall₂ R l l' →
    ∀ b ∈ l', ∃ a ∈ l, R a b
  | _, _, .nil, _, h => by simp at h
  | _, _, .cons h1 h2, b, h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact ⟨_, List.mem_cons_self .., h1⟩
    · obtain ⟨a, ha, hr⟩ := forall₂_right h2 b h; exact ⟨a, List.mem_cons_of_mem _ ha, hr⟩

theorem find_of_mem : ∀ {env : List PEnt} {q : PEnt}, (env.map (·.1)).Nodup → q ∈ env →
    env.find? (·.1 == q.1) = some q
  | p :: env, q, hnd, hq => by
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.1 hq with rfl | hq
    · simp
    · have : (p.1 == q.1) = false := by
        simp only [beq_eq_false_iff_ne]; intro e; exact hnd.1 (e ▸ List.mem_map_of_mem hq)
      rw [List.find?_cons, this]; exact find_of_mem hnd.2 hq

theorem nodup_names {env : List PEnt} {ln : List String} (h : (env.map (·.1) ++ ln).Nodup) : (env.map (·.1)).Nodup :=
  h.sublist (List.sublist_append_left _ _)

/-- No name of a let of the scope is `r`, if `r` is not a name of the scope. -/
theorem ne_scope {env : List PEnt} {L : List (LetS S.voc)} (hL : List.Forall₂ (LetRel N) env L)
    (hEN : EvInj N EN) (hev : ∀ q ∈ env, q.1 ∈ EN ∧ ∀ n ∈ fNames (F.inl q.2.2.2), n ∈ EN)
    {r : String} (hr : r ∈ EN) (hre : r ∉ env.map (·.1)) : ∀ s ∈ L, s.1 ≠ N.ev r := by
  intro s hs he
  obtain ⟨q, hq, hrel⟩ := forall₂_right hL s hs
  rw [hrel.1] at he
  exact hre (hEN _ (hev q hq).1 _ hr he ▸ List.mem_map_of_mem hq)

/-- The body of a let of the scope does not read `r`. -/
theorem body_not_reads {env : List PEnt} {L : List (LetS S.voc)} (hL : List.Forall₂ (LetRel N) env L)
    (hEN : EvInj N EN) (hev : ∀ q ∈ env, q.1 ∈ EN ∧ ∀ n ∈ fNames (F.inl q.2.2.2), n ∈ EN)
    {r : String} (hr : r ∈ EN) (hck : env.all (fun p => !(fNames (F.inl p.2.2.2)).contains r) = true) :
    ∀ s ∈ L, N.ev r ∉ s.2.2.2.names := by
  intro s hs hn
  obtain ⟨q, hq, hrel⟩ := forall₂_right hL s hs
  obtain ⟨n, hn', he⟩ := formula_names _ hrel.2.2.2.1 _ hn
  have := hEN _ hr _ ((hev q hq).2 n hn') he
  subst this
  have := List.all_eq_true.1 hck q hq
  simp [List.contains_iff_mem, hn'] at this

theorem str_ext_ne {σ : Str S.voc.toSignature} {E : Aeneas.Std.U32} {xs : List Aeneas.Std.U32} {fvφ : Set Aeneas.Std.U32}
    {sat : Val S.voc → ℕ → Prop} {i : ℕ} {ev : Paper.Event S.voc.toSignature} (he : ev.e ≠ E) :
    ev ∈ (σ.extend E xs fvφ sat).D i ↔ ev ∈ σ.D i := by
  simp [Str.extend, he]

theorem str_ext_eq {σ : Str S.voc.toSignature} {E : Aeneas.Std.U32} {xs : List Aeneas.Std.U32} {fvφ : Set Aeneas.Std.U32}
    {sat : Val S.voc → ℕ → Prop} {i : ℕ} {ev : Paper.Event S.voc.toSignature} (he : ev.e = E) (hno : ev ∉ σ.D i) :
    ev ∈ (σ.extend E xs fvφ sat).D i ↔ ∃ v' : Val S.voc, v'.Covers fvφ ∧ xs.map v' = ev.args.map some ∧ sat v' i := by
  simp [Str.extend, he, hno]

theorem setEq_mem {a b : List String} (h : setEq a b = true) (x : String) : x ∈ a ↔ x ∈ b := by
  simp only [setEq, Bool.and_eq_true] at h
  exact ⟨isSub_mem h.1 x, isSub_mem h.2 x⟩

/-- A body whose free variables are those of its inlined version (`isSub`, checked by
    `F.primeOk`) means as many free variables inlined. -/
theorem fv_sub_inl (hinj : VarInj N X) {g : TyFormula} (hs : isSub (fv g) (fv (F.inl g)) = true)
    (hX : ∀ x ∈ (F.allVars (F.inl g)).map (·.1), x ∈ X) {G A : UFormula S.voc}
    (hG : formula (liftN N) g = some G) (hA : formula (liftN N) (F.inl g) = some A) : G.fv ⊆ A.fv := by
  intro y hy
  obtain ⟨x, hx, rfl⟩ := formula_efv (N := liftN N) (fun a b e => by
    show N.var a.1 = N.var b.1; rw [show a.1 = b.1 from e]) g hG y hy
  have hx' : x ∈ fv (F.inl g) := by
    simp only [isSub, List.all_eq_true, List.contains_iff_mem] at hs; exact hs x hx
  exact formula_efv_rev (N := liftN N) (X := {z : TVar | z.1 ∈ X}) (fun a ha b hb e => hinj _ ha _ hb e)
    (F.inl g) (fun z hz => hX z.1 (List.mem_map_of_mem hz)) (hasPrime_inl g) hA x hx'

variable {FA : List (String × Nat)} (hFA : ∀ p ∈ FA, S.voc.ιF (N.fn p.1) = p.2)
variable (hEN : EvInj N EN) (hinj : VarInj N X) (hfl : ∀ a b : Efc.Dom, Efc.Dom.beq a b = true → N.dom a = N.dom b)
include hFA hEN hinj hfl

mutual
/-- **`pullLets` reads a formula whose instances pass `F.primeOk` as the formula.** -/
theorem unr_form : ∀ (f : Form TVar Unit) (i : Unit) {env : List PEnt} {L : List (LetS S.voc)}
    {P : Set Aeneas.Std.U32} {φ : UFormula S.voc}, List.Forall₂ (LetRel N) env L →
    UH (S := S) N EN X P env (formNames f) (Form.letNames f) (F.primeVars env (.mk f i)) (Form.letArs f) →
    F.primeOk FA env (.mk f i) = true → form (liftN N) f = some φ →
    ∃ ψ, formula (liftN N) (F.inl (.mk f i)) = some ψ ∧ UR L P φ ψ
  | .TT, i, env, L, P, φ, hL, hu, hp, hφ => by
    simp only [form, Option.some.injEq] at hφ; subst hφ; exact ⟨_, rfl, ur_top⟩
  | .FF, i, env, L, P, φ, hL, hu, hp, hφ => by
    simp only [form, Option.some.injEq] at hφ; subst hφ; exact ⟨_, rfl, ur_neg ur_top⟩
  | .eqConst t c, i, env, L, P, φ, hL, hu, hp, hφ => by
    simp only [form, Option.some.injEq] at hφ; subst hφ; exact ⟨_, rfl, ur_eq _ _⟩
  | .pred e ts, i, env, L, P, φ, hL, hu, hp, hφ => by
    simp only [form, Option.some.injEq] at hφ; subst hφ
    refine ⟨_, rfl, fun _ h => h, fun σ₁ σ₂ hI v _ j => ?_⟩
    have hnd : (N.ev e) ∉ dropped L := by
      rintro ⟨xs, A, hs⟩
      obtain ⟨q, hq, hrel⟩ := forall₂_right hL _ hs
      have hqe : q.1 = e := hEN _ (hu.ev q hq).1 _ (hu.fn e (by simp [formNames])) hrel.1.symm
      have hf := find_of_mem (nodup_names hu.nd) hq
      rw [hqe] at hf
      simp only [F.primeOk, hf, Option.any_some, Bool.not_eq_true'] at hp
      have := hrel.2.1; simp only at this; rw [hp] at this; cases this
    simp only [UFormula.sat]
    refine exists_congr fun ds => and_congr Iff.rfl ⟨?_, ?_⟩
    · rintro ⟨ev, hev, hee, hea⟩; exact ⟨ev, (hI.ag j ev (hee ▸ hnd)).2 hev, hee, hea⟩
    · rintro ⟨ev, hev, hee, hea⟩; exact ⟨ev, (hI.ag j ev (hee ▸ hnd)).1 hev, hee, hea⟩
  | .pred' r ts (.mk b bi), i, env, L, P, φ, hL, hu, hp, hφ => by
    simp only [form, Option.some.injEq] at hφ; subst hφ
    have hpv := hu.pv
    simp only [F.primeOk] at hp
    simp only [F.primeVars] at hpv
    cases hq : env.find? (·.1 == r) with
    | none => rw [hq] at hp; cases hp
    | some q =>
      obtain ⟨r', dr, vars, g⟩ := q
      rw [hq] at hp hpv
      simp only at hp hpv
      have hqm := List.mem_of_find?_eq_some hq
      have hr' : r' = r := by simpa using List.find?_some hq
      subst hr'
      obtain ⟨s, hs, hrel⟩ := forall₂_left hL _ hqm
      obtain ⟨s1, s2, s3, A⟩ := s
      obtain ⟨e1, -, e3, hA, hι⟩ := hrel
      simp only at e1 e3 hA hι
      subst e1 e3
      simp only [instOk, Bool.and_eq_true] at hp
      simp only [instVars, List.mem_append] at hpv
      obtain ⟨⟨⟨⟨hts, hpl⟩, hfvG⟩, hbv⟩, hfvB⟩ := hp.1
      have hal := hp.2
      generalize hS : (substOf (List.map (fun x => x.1) vars) (Term.mapVList Prod.fst ts) >>= fun m =>
        subst m (erase (F.inl g))) = res at hal hpv
      cases res with
      | error => cases hal
      | ok b' =>
        obtain ⟨m, hm, hb'⟩ := bind_ok' hS
        rw [formula_erase] at hA
        obtain ⟨ψ, hψ, hfvψ, hsat⟩ := inst_sem hinj hfl (S := S) hpl
          (fun x hx => by simpa [List.contains_iff_mem] using List.all_eq_true.1 hfvG x hx)
          (fun z hz => by simpa [List.contains_iff_mem] using List.all_eq_true.1 hbv z hz)
          (fun x hx => by simpa [isSub, List.contains_iff_mem] using List.all_eq_true.1 hfvB x hx) hm hb' hal
          (fun x hx => hpv x (by tauto)) (fun x hx => hpv x (by tauto)) (fun x hx => hpv x (by tauto))
          (fun x hx => hpv x (by tauto)) (fun x hx => hpv x (by tauto)) (fun x hx => hpv x (by tauto))
          (fun x hx => hpv x (by tauto)) (by rw [Efc.erase, hasPrime_mapV, hasPrime_inl]) hA
        have hψ' : formula (liftN N) (F.inl (F.mk (Form.pred' r' ts (F.mk b bi)) i)) = some ψ := by
          rw [show formula (liftN N) (F.inl (F.mk (Form.pred' r' ts (F.mk b bi)) i)) =
            formula (liftN N) (F.inl (F.mk b bi)) from rfl, formula_erase]
          exact hψ
        refine ⟨ψ, hψ', by rw [UFormula.fv, terms_erase]; exact hfvψ, fun σ₁ σ₂ hI v hv j => ?_⟩
        rw [UFormula.fv, terms_erase] at hv
        obtain ⟨ds, hds⟩ := evalList_arOk hFA _ (arOkL_all hts) hv
        have hds' := (evalList_iff v _ ds).2 hds
        obtain ⟨hl, -, -⟩ := substOf_spec hm
        have hdl : ds.length = vars.length := by
          rw [← hds.length_eq]; simp only [List.length_map] at hl; rw [← hl]
        rw [hsat σ₂ v j ds hds']
        simp only [UFormula.sat, terms_erase]
        have hxs : (List.map (fun x => x.1) vars).map N.var = vars.map (fun x => N.var x.1) := by simp
        constructor
        · rintro ⟨v', hc, hmap, hs'⟩
          refine ⟨ds, hds', ⟨N.ev r', ds, by rw [hdl, ← hι]⟩, (hI.ch _ hs j _ rfl).2 ⟨v', hc, ?_, hs'⟩, rfl, rfl⟩
          rw [← hxs]; exact hmap
        · rintro ⟨ds', hds2, ev, hev, hee, hea⟩
          rw [hds'] at hds2; cases hds2
          obtain ⟨v', hc, hmap, hs'⟩ := (hI.ch _ hs j ev hee).1 hev
          refine ⟨v', hc, ?_, hs'⟩
          rw [hxs, ← hea]; exact hmap
  | .flet' r ty vs (.mk g gi) (.mk h hi), i, env, L, P, φ, hL, hu, hp, hφ => by
    simp only [form, Option.bind_eq_bind] at hφ
    obtain ⟨G, hG, hφ⟩ := bsome hφ
    obtain ⟨H, hH, hφ⟩ := bsome hφ
    simp only [Option.some.injEq] at hφ; subst hφ
    simp only [F.primeOk, Bool.and_eq_true] at hp
    obtain ⟨⟨⟨hpg, hsg⟩, hck⟩, hph⟩ := hp
    have hrE : r ∈ EN := hu.fn r (by simp [formNames])
    have hnd := hu.nd
    simp only [Form.letNames, F.letNames] at hnd
    have hre : r ∉ env.map (·.1) := fun hm => by
      have := List.nodup_append.1 hnd; exact this.2.2 r hm r (List.mem_cons_self ..) rfl
    have hug : UH (S := S) N EN X P env (fNames (.mk g gi)) (F.letNames (.mk g gi)) (F.primeVars env (.mk g gi))
        (F.letArs (.mk g gi)) :=
      hu.sub (fun n hn => by simp [formNames, hn]) (((List.sublist_append_left _ _).cons _))
        (fun x hx => by simp only [F.primeVars, List.mem_append]; exact .inl (.inl hx)) (fun p hp => by simp [Form.letArs, hp])
    obtain ⟨A, hA, iG⟩ := unr_formula (.mk g gi) hL hug hpg hG
    have hGA : A.fv = G.fv := Set.Subset.antisymm iG.1 (fv_sub_inl hinj hsg
      (fun x hx => hu.pv x (by simp only [F.primeVars, List.mem_append]; exact .inl (.inr hx))) hG hA)
    let q : PEnt := (r, true, vs.map (·.1), .mk g gi)
    let s : LetS S.voc := (N.ev r, true, vs.map fun p => (liftN N).var p.1, A)
    have hL' : List.Forall₂ (LetRel N) (q :: env) (s :: L) :=
      .cons ⟨rfl, rfl, by simp [q, s, liftN], hA, by
        simpa [q, s] using hu.ar (r, vs.length) (by simp [Form.letArs])⟩ hL
    have huh : UH (S := S) N EN X (P \ {N.ev r}) (q :: env) (fNames (.mk h hi)) (F.letNames (.mk h hi))
        (F.primeVars (q :: env) (.mk h hi)) (F.letArs (.mk h hi)) := by
      refine ⟨fun n hn => hu.fn n (by simp [formNames, hn]), fun n hn => hu.lnE n (by simp [Form.letNames, hn]),
        ?_, fun n hn => ⟨hu.lp n (by simp [Form.letNames, hn]), ?_⟩, fun x hx => hu.pv x (by simp only [F.primeVars, List.mem_append]; exact .inr hx),
        fun p hp => hu.ar p (by simp [Form.letArs, hp]), ?_⟩
      · have hp' := (List.perm_middle (a := r) (l₁ := env.map (·.1)) (l₂ := F.letNames (.mk g gi) ++ F.letNames (.mk h hi)))
        have := (hp'.nodup_iff.1 hnd)
        refine this.sublist ?_
        simp only [List.map_cons, q, List.cons_append]
        exact ((List.sublist_append_right _ _).append_left _).cons_cons _
      · intro he
        simp only [Set.mem_singleton_iff] at he
        have := hEN _ (hu.lnE n (by simp [Form.letNames, hn])) _ hrE he
        subst this
        have := List.nodup_append.1 hnd
        simp only [List.nodup_cons, List.mem_append] at this
        exact this.2.1.1 (.inr hn)
      · intro q' hq'
        rcases List.mem_cons.1 hq' with rfl | hq'
        · exact ⟨hrE, fun n hn => hu.fn n (by simp [formNames]; exact .inr (.inl (fNames_inl _ n hn)))⟩
        · exact hu.ev q' hq'
    obtain ⟨ψ, hψ, iH⟩ := unr_formula (.mk h hi) hL' huh hph hH
    have hsne := ne_scope hL hEN hu.ev hrE hre
    have hrP : N.ev r ∈ P := hu.lp r (by simp [Form.letNames])
    refine ⟨ψ, hψ, iH.1, fun σ₁ σ₂ hI v hv j => ?_⟩
    simp only [UFormula.sat]
    refine iH.2 (σ₁.extend (N.ev r) (vs.map fun p => (liftN N).var p.1) G.fv fun v' j => G.sat σ₁ v' j) σ₂
      ⟨hI.τ, fun k ev he => ?_, fun q' hq' k ev he => ?_, fun k ev hev hP' => ?_,
      hI.no2.mono Set.sdiff_subset⟩ v hv j
    · have hne : ev.e ≠ N.ev r := fun e => he ⟨vs.map fun p => (liftN N).var p.1, A, by rw [e]; exact List.mem_cons_self ..⟩
      rw [str_ext_ne hne]
      exact hI.ag k ev fun ⟨xs, A', hm⟩ => he ⟨xs, A', List.mem_cons_of_mem _ hm⟩
    · rcases List.mem_cons.1 hq' with rfl | hq'
      · have he' : ev.e = N.ev r := he
        rw [str_ext_eq he' (fun hm => hI.no1 k ev hm (he' ▸ hrP))]
        refine exists_congr fun v' => ?_
        show _ ↔ (v'.Covers A.fv ∧ _ ∧ A.sat σ₂ v' k)
        rw [hGA]
        exact ⟨fun ⟨hc, hm, hs'⟩ => ⟨hc, hm, (iG.2 σ₁ σ₂ hI v' hc k).2 hs'⟩,
          fun ⟨hc, hm, hs'⟩ => ⟨hc, hm, (iG.2 σ₁ σ₂ hI v' hc k).1 hs'⟩⟩
      · rw [str_ext_ne (he ▸ hsne q' hq')]; exact hI.ch q' hq' k ev he
    · simp only [Str.extend, Set.mem_union, Set.mem_setOf_eq] at hev
      rcases hev with hev | ⟨he, -⟩
      · exact hI.no1 k ev hev hP'.1
      · exact hP'.2 (by simp [he])
  | .flet r ty vs (.mk g gi) (.mk h hi), i, env, L, P, φ, hL, hu, hp, hφ => by
    simp only [form, Option.bind_eq_bind] at hφ
    obtain ⟨G, hG, hφ⟩ := bsome hφ
    obtain ⟨H, hH, hφ⟩ := bsome hφ
    simp only [Option.some.injEq] at hφ; subst hφ
    simp only [F.primeOk, Bool.and_eq_true] at hp
    obtain ⟨⟨⟨hpg, hsg⟩, hck⟩, hph⟩ := hp
    have hrE : r ∈ EN := hu.fn r (by simp [formNames])
    have hnd := hu.nd
    simp only [Form.letNames, F.letNames] at hnd
    have hre : r ∉ env.map (·.1) := fun hm => by
      have := List.nodup_append.1 hnd; exact this.2.2 r hm r (List.mem_cons_self ..) rfl
    have hug : UH (S := S) N EN X P env (fNames (.mk g gi)) (F.letNames (.mk g gi)) (F.primeVars env (.mk g gi))
        (F.letArs (.mk g gi)) :=
      hu.sub (fun n hn => by simp [formNames, hn]) (((List.sublist_append_left _ _).cons _))
        (fun x hx => by simp only [F.primeVars, List.mem_append]; exact .inl (.inl hx)) (fun p hp => by simp [Form.letArs, hp])
    obtain ⟨A, hA, iG⟩ := unr_formula (.mk g gi) hL hug hpg hG
    have hGA : A.fv = G.fv := Set.Subset.antisymm iG.1 (fv_sub_inl hinj hsg
      (fun x hx => hu.pv x (by simp only [F.primeVars, List.mem_append]; exact .inl (.inr hx))) hG hA)
    let q : PEnt := (r, false, vs.map (·.1), .mk g gi)
    let s : LetS S.voc := (N.ev r, false, vs.map fun p => (liftN N).var p.1, A)
    have hL' : List.Forall₂ (LetRel N) (q :: env) (s :: L) :=
      .cons ⟨rfl, rfl, by simp [q, s, liftN], hA, by
        simpa [q, s] using hu.ar (r, vs.length) (by simp [Form.letArs])⟩ hL
    have huh : UH (S := S) N EN X (P \ {N.ev r}) (q :: env) (fNames (.mk h hi)) (F.letNames (.mk h hi))
        (F.primeVars (q :: env) (.mk h hi)) (F.letArs (.mk h hi)) := by
      refine ⟨fun n hn => hu.fn n (by simp [formNames, hn]), fun n hn => hu.lnE n (by simp [Form.letNames, hn]),
        ?_, fun n hn => ⟨hu.lp n (by simp [Form.letNames, hn]), ?_⟩, fun x hx => hu.pv x (by simp only [F.primeVars, List.mem_append]; exact .inr hx),
        fun p hp => hu.ar p (by simp [Form.letArs, hp]), ?_⟩
      · have hp' := (List.perm_middle (a := r) (l₁ := env.map (·.1)) (l₂ := F.letNames (.mk g gi) ++ F.letNames (.mk h hi)))
        have := (hp'.nodup_iff.1 hnd)
        refine this.sublist ?_
        simp only [List.map_cons, q, List.cons_append]
        exact ((List.sublist_append_right _ _).append_left _).cons_cons _
      · intro he
        simp only [Set.mem_singleton_iff] at he
        have := hEN _ (hu.lnE n (by simp [Form.letNames, hn])) _ hrE he
        subst this
        have := List.nodup_append.1 hnd
        simp only [List.nodup_cons, List.mem_append] at this
        exact this.2.1.1 (.inr hn)
      · intro q' hq'
        rcases List.mem_cons.1 hq' with rfl | hq'
        · exact ⟨hrE, fun n hn => hu.fn n (by simp [formNames]; exact .inr (.inl (fNames_inl _ n hn)))⟩
        · exact hu.ev q' hq'
    obtain ⟨H1, hH1, iH⟩ := unr_formula (.mk h hi) hL' huh hph hH
    have hsne := ne_scope hL hEN hu.ev hrE hre
    have hrP : N.ev r ∈ P := hu.lp r (by simp [Form.letNames])
    have hck' := hck
    simp only [List.all_cons, Bool.and_eq_true] at hck'
    have hrA : N.ev r ∉ A.names := fun hn => by
      obtain ⟨n, hn', he⟩ := formula_names _ hA _ hn
      have := hEN _ hrE _ (hu.fn n (by simp [formNames]; exact .inr (.inl (fNames_inl _ n hn')))) he
      subst this
      have := hck'.1; simp [List.contains_iff_mem, hn'] at this
    have hbody := body_not_reads hL hEN hu.ev hrE hck'.2
    have hdr : N.ev r ∉ dropped L := fun ⟨xs, A', hm⟩ => hsne _ hm rfl
    have hψ : formula (liftN N) (F.inl (.mk (.flet r ty vs (.mk g gi) (.mk h hi)) i)) =
        some (.letin (N.ev r) (vs.map fun p => (liftN N).var p.1) A H1) := by
      simp only [F.inl, Form.inl, formula, form]
      rw [show form (liftN N) (Form.inl g) = some A from hA, show form (liftN N) (Form.inl h) = some H1 from hH1]; rfl
    refine ⟨_, hψ, iH.1, fun σ₁ σ₂ hI v hv j => ?_⟩
    simp only [UFormula.sat]
    have hag2 : ∀ (B : UFormula S.voc), N.ev r ∉ B.names → ∀ v' k, B.sat (σ₂.extend (N.ev r)
        (vs.map fun p => (liftN N).var p.1) A.fv fun v' j => A.sat σ₂ v' j) v' k ↔ B.sat σ₂ v' k := fun B hB v' k =>
      sat_agree B (σ₂.extend (N.ev r) (vs.map fun p => (liftN N).var p.1) A.fv fun v' j => A.sat σ₂ v' j) σ₂
        {e | e ≠ N.ev r} rfl (fun k ev he => str_ext_ne he) (fun e he h => hB (h ▸ he)) v' k
    refine iH.2 (σ₁.extend (N.ev r) (vs.map fun p => (liftN N).var p.1) G.fv fun v' j => G.sat σ₁ v' j)
      (σ₂.extend (N.ev r) (vs.map fun p => (liftN N).var p.1) A.fv fun v' j => A.sat σ₂ v' j)
      ⟨hI.τ, fun k ev he => ?_, fun q' hq' k ev he => ?_, fun k ev hev hP' => ?_, fun k ev hev hP' => ?_⟩ v hv j
    · by_cases hne : ev.e = N.ev r
      · rw [str_ext_eq hne (fun hm => hI.no1 k ev hm (hne ▸ hrP)), str_ext_eq hne (fun hm => hI.no2 k ev hm (hne ▸ hrP))]
        refine exists_congr fun v' => ?_
        rw [hGA]
        exact ⟨fun ⟨hc, hm, hs'⟩ => ⟨hc, hm, (iG.2 σ₁ σ₂ hI v' hc k).2 hs'⟩,
          fun ⟨hc, hm, hs'⟩ => ⟨hc, hm, (iG.2 σ₁ σ₂ hI v' hc k).1 hs'⟩⟩
      · rw [str_ext_ne hne, str_ext_ne hne]
        exact hI.ag k ev fun ⟨xs, A', hm⟩ => he ⟨xs, A', List.mem_cons_of_mem _ hm⟩
    · rcases List.mem_cons.1 hq' with rfl | hq'
      · have he' : ev.e = N.ev r := he
        rw [str_ext_eq he' (fun hm => hI.no1 k ev hm (he' ▸ hrP))]
        refine exists_congr fun v' => ?_
        show _ ↔ (v'.Covers A.fv ∧ _ ∧ A.sat _ v' k)
        rw [hag2 A hrA, hGA]
        exact ⟨fun ⟨hc, hm, hs'⟩ => ⟨hc, hm, (iG.2 σ₁ σ₂ hI v' hc k).2 hs'⟩,
          fun ⟨hc, hm, hs'⟩ => ⟨hc, hm, (iG.2 σ₁ σ₂ hI v' hc k).1 hs'⟩⟩
      · rw [str_ext_ne (he ▸ hsne q' hq'), hI.ch q' hq' k ev he]
        refine exists_congr fun v' => and_congr Iff.rfl (and_congr Iff.rfl ?_)
        exact (hag2 _ (hbody q' hq') v' k).symm
    · simp only [Str.extend, Set.mem_union, Set.mem_setOf_eq] at hev
      rcases hev with hev | ⟨he, -⟩
      · exact hI.no1 k ev hev hP'.1
      · exact hP'.2 (by simp [he])
    · simp only [Str.extend, Set.mem_union, Set.mem_setOf_eq] at hev
      rcases hev with hev | ⟨he, -⟩
      · exact hI.no2 k ev hev hP'.1
      · exact hP'.2 (by simp [he])
  | .neg c, i, env, L, P, φ, hL, hu, hp, hφ => by
    simp only [form, Option.bind_eq_bind] at hφ
    obtain ⟨C, hC, hφ⟩ := bsome hφ
    simp only [Option.some.injEq] at hφ; subst hφ
    obtain ⟨C1, hC1, iC⟩ := unr_formula c hL hu hp hC
    exact ⟨_, by simp only [F.inl, Form.inl, formula, form, hC1]; rfl, ur_neg iC⟩
  | .exists x c, i, env, L, P, φ, hL, hu, hp, hφ => by
    simp only [form, Option.bind_eq_bind] at hφ
    obtain ⟨C, hC, hφ⟩ := bsome hφ
    simp only [Option.some.injEq] at hφ; subst hφ
    obtain ⟨C1, hC1, iC⟩ := unr_formula c hL hu hp hC
    exact ⟨_, by simp only [F.inl, Form.inl, formula, form, hC1]; rfl, ur_ex _ iC⟩
  | .forall x c, i, env, L, P, φ, hL, hu, hp, hφ => by
    simp only [form, Option.bind_eq_bind] at hφ
    obtain ⟨C, hC, hφ⟩ := bsome hφ
    simp only [Option.some.injEq] at hφ; subst hφ
    obtain ⟨C1, hC1, iC⟩ := unr_formula c hL hu hp hC
    exact ⟨_, by simp only [F.inl, Form.inl, formula, form, hC1]; rfl, ur_neg (ur_ex _ (ur_neg iC))⟩
  | .agg y op t gs c, i, env, L, P, φ, hL, hu, hp, hφ => by
    simp only [form, Option.bind_eq_bind] at hφ
    obtain ⟨C, hC, hφ⟩ := bsome hφ
    simp only [Option.some.injEq] at hφ; subst hφ
    simp only [F.primeOk, Bool.and_eq_true] at hp
    obtain ⟨C1, hC1, iC⟩ := unr_formula c hL (hu.sub (fun n hn => hn) (List.Sublist.refl _)
      (fun x hx => by simp only [F.primeVars, List.mem_append]; exact .inl hx) (fun p hp => hp)) hp.1 hC
    exact ⟨_, by simp only [F.inl, Form.inl, formula, form, hC1]; rfl, ur_agg iC (fv_sub_inl hinj hp.2
      (fun x hx => hu.pv x (by simp only [F.primeVars, List.mem_append]; exact .inr hx)) hC hC1)⟩
  | .top ys op ts gs c, i, env, L, P, φ, hL, hu, hp, hφ => by
    simp only [form, Option.bind_eq_bind] at hφ
    obtain ⟨C, hC, hφ⟩ := bsome hφ
    simp only [Option.some.injEq] at hφ; subst hφ
    simp only [F.primeOk, Bool.and_eq_true] at hp
    obtain ⟨C1, hC1, iC⟩ := unr_formula c hL (hu.sub (fun n hn => hn) (List.Sublist.refl _)
      (fun x hx => by simp only [F.primeVars, List.mem_append]; exact .inl hx) (fun p hp => hp)) hp.1 hC
    exact ⟨_, by simp only [F.inl, Form.inl, formula, form, hC1]; rfl, ur_agg iC (fv_sub_inl hinj hp.2
      (fun x hx => hu.pv x (by simp only [F.primeVars, List.mem_append]; exact .inr hx)) hC hC1)⟩
  | .prev itv c, i, env, L, P, φ, hL, hu, hp, hφ => by
    simp only [form, Option.bind_eq_bind] at hφ
    obtain ⟨I, hI, hφ⟩ := bsome hφ
    obtain ⟨C, hC, hφ⟩ := bsome hφ
    simp only [Option.some.injEq] at hφ; subst hφ
    obtain ⟨C1, hC1, iC⟩ := unr_formula c hL hu hp hC
    exact ⟨_, by simp only [F.inl, Form.inl, formula, form, hC1, hI]; rfl, ur_prev I iC⟩
  | .next itv c, i, env, L, P, φ, hL, hu, hp, hφ => by
    simp only [form, Option.bind_eq_bind] at hφ
    obtain ⟨I, hI, hφ⟩ := bsome hφ
    obtain ⟨C, hC, hφ⟩ := bsome hφ
    simp only [Option.some.injEq] at hφ; subst hφ
    obtain ⟨C1, hC1, iC⟩ := unr_formula c hL hu hp hC
    exact ⟨_, by simp only [F.inl, Form.inl, formula, form, hC1, hI]; rfl, ur_next I iC⟩
  | .once itv c, i, env, L, P, φ, hL, hu, hp, hφ => by
    simp only [form, Option.bind_eq_bind] at hφ
    obtain ⟨I, hI, hφ⟩ := bsome hφ
    obtain ⟨C, hC, hφ⟩ := bsome hφ
    simp only [Option.some.injEq] at hφ; subst hφ
    obtain ⟨C1, hC1, iC⟩ := unr_formula c hL hu hp hC
    exact ⟨_, by simp only [F.inl, Form.inl, formula, form, hC1, hI]; rfl, ur_since I ur_top iC⟩
  | .eventually itv c, i, env, L, P, φ, hL, hu, hp, hφ => by
    simp only [form, Option.bind_eq_bind] at hφ
    obtain ⟨I, hI, hφ⟩ := bsome hφ
    obtain ⟨C, hC, hφ⟩ := bsome hφ
    simp only [Option.some.injEq] at hφ; subst hφ
    obtain ⟨C1, hC1, iC⟩ := unr_formula c hL hu hp hC
    exact ⟨_, by simp only [F.inl, Form.inl, formula, form, hC1, hI]; rfl, ur_until I ur_top iC⟩
  | .historically itv c, i, env, L, P, φ, hL, hu, hp, hφ => by
    simp only [form, Option.bind_eq_bind] at hφ
    obtain ⟨I, hI, hφ⟩ := bsome hφ
    obtain ⟨C, hC, hφ⟩ := bsome hφ
    simp only [Option.some.injEq] at hφ; subst hφ
    obtain ⟨C1, hC1, iC⟩ := unr_formula c hL hu hp hC
    exact ⟨_, by simp only [F.inl, Form.inl, formula, form, hC1, hI]; rfl, ur_neg (ur_since I ur_top (ur_neg iC))⟩
  | .always itv c, i, env, L, P, φ, hL, hu, hp, hφ => by
    simp only [form, Option.bind_eq_bind] at hφ
    obtain ⟨I, hI, hφ⟩ := bsome hφ
    obtain ⟨C, hC, hφ⟩ := bsome hφ
    simp only [Option.some.injEq] at hφ; subst hφ
    obtain ⟨C1, hC1, iC⟩ := unr_formula c hL hu hp hC
    exact ⟨_, by simp only [F.inl, Form.inl, formula, form, hC1, hI]; rfl, ur_neg (ur_until I ur_top (ur_neg iC))⟩
  | .type c ty, i, env, L, P, φ, hL, hu, hp, hφ => by
    simp only [form] at hφ
    obtain ⟨C1, hC1, iC⟩ := unr_formula c hL hu hp hφ
    exact ⟨_, by simp only [F.inl, Form.inl, formula, form]; exact hC1, iC⟩
  | .label l c, i, env, L, P, φ, hL, hu, hp, hφ => by
    simp only [form] at hφ
    obtain ⟨C1, hC1, iC⟩ := unr_formula c hL hu hp hφ
    exact ⟨_, by simp only [F.inl, Form.inl, formula, form]; exact hC1, iC⟩
  | .imp sd c d, i, env, L, P, φ, hL, hu, hp, hφ => by
    simp only [form, Option.bind_eq_bind] at hφ
    obtain ⟨C, hC, hφ⟩ := bsome hφ
    obtain ⟨D, hD, hφ⟩ := bsome hφ
    simp only [Option.some.injEq] at hφ; subst hφ
    simp only [F.primeOk, Bool.and_eq_true] at hp
    obtain ⟨C1, hC1, iC⟩ := unr_formula c hL (hu.sub (fun n hn => List.mem_append_left _ hn)
      (List.sublist_append_left _ _) (fun x hx => List.mem_append_left _ hx) (fun p hp => List.mem_append_left _ hp)) hp.1 hC
    obtain ⟨D1, hD1, iD⟩ := unr_formula d hL (hu.sub (fun n hn => List.mem_append_right _ hn)
      (List.sublist_append_right _ _) (fun x hx => List.mem_append_right _ hx) (fun p hp => List.mem_append_right _ hp)) hp.2 hD
    exact ⟨_, by simp only [F.inl, Form.inl, formula, form, hC1, hD1]; rfl, ur_neg (ur_and iC (ur_neg iD))⟩
  | .since sd itv c d, i, env, L, P, φ, hL, hu, hp, hφ => by
    simp only [form, Option.bind_eq_bind] at hφ
    obtain ⟨I, hI, hφ⟩ := bsome hφ
    obtain ⟨C, hC, hφ⟩ := bsome hφ
    obtain ⟨D, hD, hφ⟩ := bsome hφ
    simp only [Option.some.injEq] at hφ; subst hφ
    simp only [F.primeOk, Bool.and_eq_true] at hp
    obtain ⟨C1, hC1, iC⟩ := unr_formula c hL (hu.sub (fun n hn => List.mem_append_left _ hn)
      (List.sublist_append_left _ _) (fun x hx => List.mem_append_left _ hx) (fun p hp => List.mem_append_left _ hp)) hp.1 hC
    obtain ⟨D1, hD1, iD⟩ := unr_formula d hL (hu.sub (fun n hn => List.mem_append_right _ hn)
      (List.sublist_append_right _ _) (fun x hx => List.mem_append_right _ hx) (fun p hp => List.mem_append_right _ hp)) hp.2 hD
    exact ⟨_, by simp only [F.inl, Form.inl, formula, form, hC1, hD1, hI]; rfl, ur_since I iC iD⟩
  | .until sd itv c d, i, env, L, P, φ, hL, hu, hp, hφ => by
    simp only [form, Option.bind_eq_bind] at hφ
    obtain ⟨I, hI, hφ⟩ := bsome hφ
    obtain ⟨C, hC, hφ⟩ := bsome hφ
    obtain ⟨D, hD, hφ⟩ := bsome hφ
    simp only [Option.some.injEq] at hφ; subst hφ
    simp only [F.primeOk, Bool.and_eq_true] at hp
    obtain ⟨C1, hC1, iC⟩ := unr_formula c hL (hu.sub (fun n hn => List.mem_append_left _ hn)
      (List.sublist_append_left _ _) (fun x hx => List.mem_append_left _ hx) (fun p hp => List.mem_append_left _ hp)) hp.1 hC
    obtain ⟨D1, hD1, iD⟩ := unr_formula d hL (hu.sub (fun n hn => List.mem_append_right _ hn)
      (List.sublist_append_right _ _) (fun x hx => List.mem_append_right _ hx) (fun p hp => List.mem_append_right _ hp)) hp.2 hD
    exact ⟨_, by simp only [F.inl, Form.inl, formula, form, hC1, hD1, hI]; rfl, ur_until I iC iD⟩
  | .and sd fs, i, env, L, P, φ, hL, hu, hp, hφ => by
    simp only [form] at hφ
    obtain ⟨φs, hφs, rfl⟩ := conj_some (N := liftN N) (S := S) hφ
    obtain ⟨ψs, hψs, iψ⟩ := unr_list fs hL hu hp hφs
    exact ⟨_, by simp only [F.inl, Form.inl, formula, form]; exact conj_of (liftN N) hψs, ur_conjU iψ⟩
  | .or sd fs, i, env, L, P, φ, hL, hu, hp, hφ => by
    simp only [form] at hφ
    obtain ⟨φs, hφs, rfl⟩ := disj_some (N := liftN N) (S := S) hφ
    obtain ⟨ψs, hψs, iψ⟩ := unr_list fs hL hu hp hφs
    exact ⟨_, by simp only [F.inl, Form.inl, formula, form]; exact disj_of (liftN N) hψs, ur_disjU iψ⟩

theorem unr_formula : ∀ (f : TyFormula) {env : List PEnt} {L : List (LetS S.voc)}
    {P : Set Aeneas.Std.U32} {φ : UFormula S.voc}, List.Forall₂ (LetRel N) env L →
    UH (S := S) N EN X P env (fNames f) (F.letNames f) (F.primeVars env f) (F.letArs f) →
    F.primeOk FA env f = true → formula (liftN N) f = some φ →
    ∃ ψ, formula (liftN N) (F.inl f) = some ψ ∧ UR L P φ ψ
  | .mk f i, _, _, _, _, hL, hu, hp, hφ => unr_form f i hL hu hp hφ

theorem unr_list : ∀ (fs : List TyFormula) {env : List PEnt} {L : List (LetS S.voc)}
    {P : Set Aeneas.Std.U32} {φs : List (UFormula S.voc)}, List.Forall₂ (LetRel N) env L →
    UH (S := S) N EN X P env (fNamesL fs) (F.letNamesL fs) (F.primeVarsL env fs) (F.letArsL fs) →
    F.primeOkL FA env fs = true → List.Forall₂ (fun f φ => formula (liftN N) f = some φ) fs φs →
    ∃ ψs, List.Forall₂ (fun f ψ => formula (liftN N) f = some ψ) (F.inlList fs) ψs ∧ List.Forall₂ (UR L P) φs ψs
  | [], _, _, _, _, _, _, _, hφs => by cases hφs; exact ⟨[], .nil, .nil⟩
  | c :: fs, env, L, P, φs, hL, hu, hp, hφs => by
    simp only [F.primeOkL, Bool.and_eq_true] at hp
    cases hφs with
    | cons hC hrest =>
      obtain ⟨C1, hC1, iC⟩ := unr_formula c hL (hu.sub (fun n hn => List.mem_append_left _ hn)
        (List.sublist_append_left _ _) (fun x hx => List.mem_append_left _ hx) (fun p hp => List.mem_append_left _ hp)) hp.1 hC
      obtain ⟨ψs, hψs, iψ⟩ := unr_list fs hL (hu.sub (fun n hn => List.mem_append_right _ hn)
        (List.sublist_append_right _ _) (fun x hx => List.mem_append_right _ hx) (fun p hp => List.mem_append_right _ hp)) hp.2 hrest
      exact ⟨C1 :: ψs, .cons hC1 hψs, .cons iC iψ⟩
end

include hFA hEN hinj hfl in
/-- **`pullLets` reads `f` as `f`**: `F.inl f` means `f` on every structure without events of the
    lets of `f`, when `F.primeOk` holds, the lets have distinct names, and the names and the
    variables of the instances are numbered injectively. -/
theorem unroll_sem {f : TyFormula} (hp : F.primeOk FA [] f = true) (hfn : ∀ n ∈ fNames f, n ∈ EN)
    (hlnE : ∀ n ∈ F.letNames f, n ∈ EN) (hnd : (F.letNames f).Nodup) (hpv : ∀ x ∈ F.primeVars [] f, x ∈ X)
    (har : ∀ p ∈ F.letArs f, S.voc.ι (N.ev p.1) = p.2) {φ : UFormula S.voc} (hφ : formula (liftN N) f = some φ) :
    ∃ ψ, formula (liftN N) (F.inl f) = some ψ ∧ ψ.fv ⊆ φ.fv ∧
      ∀ σ : Str S.voc.toSignature, NoEv σ (evs N (F.letNames f)) → ∀ v : Val S.voc, v.Covers φ.fv → ∀ i,
        (ψ.sat σ v i ↔ φ.sat σ v i) := by
  obtain ⟨ψ, hψ, hu⟩ := unr_formula hFA hEN hinj hfl f (env := []) (L := []) (P := evs N (F.letNames f)) .nil
    ⟨hfn, hlnE, by simpa using hnd, fun n hn => ⟨n, hn, rfl⟩, hpv, har, by simp⟩ hp hφ
  exact ⟨ψ, hψ, hu.1, fun σ hno v hv i =>
    hu.2 σ σ ⟨rfl, fun _ _ _ => Iff.rfl, fun q hq => (by cases hq), hno, hno⟩ v hv i⟩
end Unr

end EnfflashVerified.Front
