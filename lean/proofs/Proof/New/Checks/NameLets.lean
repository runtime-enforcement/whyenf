import Proof.New.NoCircle
import Efc.Sizes
import Efc.NameCheck

/-! **Checks 2, 17 and 20 of `Fragment.checks`, and `sanInj` of check 6**: true of every policy whose log has no event `Cau_…` or `Sup_…`. -/

namespace EnfflashVerified.Checks
open Efc EnfflashVerified.NoCircle EnfflashVerified.FrontNames EnfflashVerified.FreshNames EnfflashVerified.LetMapOrder
open EnfflashVerified.LetOrder (Made own_stems)
open Efc.EF (startAt stems san isEnding reservedName)
open Efc.Pol (renameLets resugar lets names)
open Efc.Enf (except_bind_ok)

/-- Check 17: names stay as they are. -/
theorem namesKept_true (sg : Efc.Sig) (f0 : TyFormula) : Arity.namesKept sg f0 = true := by simp [Arity.namesKept, san]

/-- The first two parts of check 6. -/
theorem sanInj_true (xs : List String) : NameCheck.sanInj xs = true := by
  unfold NameCheck.sanInj
  simp only [List.all_eq_true, List.mem_map]
  rintro _ ⟨a, -, rfl⟩ _ ⟨b, -, rfl⟩
  by_cases h : a = b <;> simp [san, h]

theorem isPrefix_starts {s p : String} : EF.isPrefix s p = s.startsWith p := by
  rw [Bool.eq_iff_iff, String.startsWith_string_iff]; unfold EF.isPrefix; exact List.isPrefixOf_iff_prefix

theorem reserved_starts (n : String) : Arity.isInternal n = reservedName n := by
  simp only [Arity.isInternal, reservedName, san, isPrefix_starts]

theorem reserved_app {p : String} (hp : p = "Cau_" ∨ p = "Sup_") (x : String) : reservedName (p ++ x) = true := by
  rcases hp with rfl | rfl <;> simp only [reservedName, san, EF.isPrefix, String.toList_append, Bool.or_eq_true, List.isPrefixOf_iff_prefix]
  · exact .inl (List.prefix_append _ _)
  · exact .inr (List.prefix_append _ _)

/-- A name that begins with `a` and `_` begins with `Cau_` or `Sup_` only if `a` with `_` does. -/
theorem stem_pre {p a b : List Char} (hp : p = ['C', 'a', 'u', '_'] ∨ p = ['S', 'u', 'p', '_']) (h : p <+: a ++ '_' :: b) : p <+: a ++ ['_'] := by
  rcases hp with rfl | rfl <;>
  · match a, h with
    | [], h => simp [List.cons_prefix_cons] at h
    | [_], h => simp [List.cons_prefix_cons] at h
    | [_, _], h => simp [List.cons_prefix_cons] at h
    | [_, _, _], h => simpa [List.cons_prefix_cons] using h
    | _ :: _ :: _ :: _ :: _, h => simpa [List.cons_prefix_cons] using h

theorem reserved_iff {n : String} : reservedName n = false ↔ ¬ ['C', 'a', 'u', '_'] <+: n.toList ∧ ¬ ['S', 'u', 'p', '_'] <+: n.toList := by
  unfold reservedName EF.isPrefix san
  rw [Bool.or_eq_false_iff, Bool.eq_false_iff, Bool.eq_false_iff, ne_eq, ne_eq, List.isPrefixOf_iff_prefix, List.isPrefixOf_iff_prefix,
    show "Cau_".toList = ['C', 'a', 'u', '_'] by decide, show "Sup_".toList = ['S', 'u', 'p', '_'] by decide]

theorem reserved_stem {r t : String} (h : reservedName (r ++ "_") = false) : reservedName (r ++ ("_" ++ t)) = false := by
  rw [reserved_iff, String.toList_append, show "_".toList = ['_'] by decide] at h
  rw [reserved_iff, String.toList_append, String.toList_append, show "_".toList = ['_'] by decide]
  exact ⟨fun k => h.1 (stem_pre (.inl rfl) k), fun k => h.2 (stem_pre (.inr rfl) k)⟩

theorem reserved_self {r : String} (h : reservedName (r ++ "_") = false) : reservedName r = false := by
  rw [reserved_iff, String.toList_append] at h
  rw [reserved_iff]
  exact ⟨fun k => h.1 (k.trans (List.prefix_append _ _)), fun k => h.2 (k.trans (List.prefix_append _ _))⟩

/-- After `renameLets`, no let has an obligation's name, nor has it with `_` after it. -/
theorem lets_stem {evs : List String} {φ φ' : MFOTL} (h : renameLets evs φ = some φ') {r : String} (hr : r ∈ Efc.Pol.lets φ') :
    reservedName (r ++ "_") = false := by
  rcases FreshNames.lets_renamed h hr with ⟨k, -, rfl⟩ | ⟨-, h1⟩
  · rw [reserved_iff]
    simp [String.toList_append, List.cons_prefix_cons]
  · unfold Efc.Pol.rename at h1
    simp only [Bool.or_eq_false_iff] at h1
    exact h1.1.1.1.2

section
variable {evs : List String} {sg : Efc.Sig} {φ φ' : MFOTL} {f : Formula} {f0 : TyFormula} {m : Bool}

/-- After `renameLets`, no let has an obligation's name. -/
theorem let_plain (hr : renameLets evs φ = some φ') {r : String} (h : r ∈ lets φ') : reservedName r = false :=
  reserved_self (lets_stem hr h)

/-- No name of the typed formula is an obligation's. -/
theorem name_plain (hr : renameLets evs φ = some φ') (hs : resugar φ' = .ok f) (h1 : typedCopy sg (firstPass m f) = .ok f0)
    (hev : ∀ e ∈ sg.eventNames, reservedName e = false) {n : String} (hn : n ∈ fNames f0) : reservedName n = false :=
  ((TypeNames.front0_names hs h1).1 n hn).2.elim (let_plain hr) (hev n)

/-- Check 20. -/
theorem noOblNames_true (hr : renameLets evs φ = some φ') (hs : resugar φ' = .ok f) (h1 : typedCopy sg (firstPass m f) = .ok f0)
    (hev : ∀ e ∈ sg.eventNames, reservedName e = false) : Sizes.noOblNames f0 = true := by
  refine List.all_eq_true.2 fun n hn => ?_
  rw [san, reserved_starts, name_plain hr hs h1 hev hn]; rfl

/-- Check 2, the first part. -/
theorem evsApart_true (hr : renameLets evs φ = some φ') (hs : resugar φ' = .ok f) (h1 : typedCopy sg (firstPass m f) = .ok f0)
    (hev : ∀ e ∈ sg.eventNames, reservedName e = false) (tnf : Enf.TNFormula) : EF.evsApart f0 tnf = true := by
  refine List.all_eq_true.2 fun n hn => Bool.or_eq_true_iff.2 (.inr (List.all_eq_true.2 fun x _ => ?_))
  have h := name_plain hr hs h1 hev hn
  have a : ∀ p, p = "Cau_" ∨ p = "Sup_" → (san n != san (p ++ x)) = true := fun p hp => by
    rw [bne_iff_ne]
    intro e
    have e : n = p ++ x := e
    rw [e, reserved_app hp] at h; cases h
  rw [a _ (.inl rfl), a _ (.inr rfl)]; rfl
end

/-- No let of the front end has a part (`r_pos`, `r_neg`) that is a name of the typed formula. -/
theorem front_part {n0 : ℕ} {fs : Bool} {sg : Efc.Sig} {f0 : TyFormula} {lf : LFormula TVar} (hA : NamesApart n0 f0)
    (h : lformulaChecked fs false f0 (sg.usedNames f0) = .ok lf) {d : LetDef TVar} (hd : d ∈ lf.lets) {e : String} (he : e = "_pos" ∨ e = "_neg") :
    d.name ++ e ∉ fNames f0 := by
  obtain ⟨hc, hl, -, -⟩ := Front.lformulaChecked_eq h
  obtain ⟨-, f2, f5, h2, -, -, -, -, -, h5, -, -, -, hp⟩ := Front.frontChecks_spec hc
  obtain ⟨-, hpr, -, -, hnd, ls, g, n', -, hrun, -, hd', -, -⟩ := Front.pullChecks_spec hp
  obtain ⟨e1, -⟩ := Front.lformula_spec hl h2 h5 hrun
  obtain ⟨-, n2⟩ := front_names (fs := fs) h2 h5
  obtain ⟨-, -, md⟩ := LetOrder.pullLetsRun_scoped (Front.pullLetsRun_of hrun) ⟨_, hrun⟩ hpr hnd hd'
  rw [e1] at hd
  obtain ⟨d0, h0, rfl⟩ := List.mem_map.1 hd
  have he' : e ∈ FreshNames.ends := by rcases he with rfl | rfl <;> simp [FreshNames.ends]
  have hi : isEnding e.toList = true := by rcases he with rfl | rfl <;> decide
  intro hn
  rcases md _ (List.mem_map_of_mem (f := (·.name)) h0) with h | ⟨n, a, ha, k, hk, -, h⟩
  · obtain ⟨r, hr, ho⟩ := n2 _ (letNames_sub _ _ h)
    rcases of_ending ho e he' with hr' | ⟨t, ht, hi'⟩
    · dsimp only at hn; rw [hr'] at hn; exact hA.lets _ hr _ hn e hi rfl
    · exact hA.lets _ hr _ hn t hi' ht
  · dsimp only at hn; rw [h] at hn
    exact startAt_fresh (own_stems ha) hk he' (List.mem_append_left _ (List.mem_append_right _ hn)) rfl

/-- The names under which the solution `t` has its lets: those of the front end, and the deadline tables. -/
theorem result_names {ctx : Enf.Ctx} {lf : LFormula TVar} {nf : Enf.NFormula} {t : Enf.TNFormula} (ht : Enf.types ctx lf = .ok (.possible [nf]))
    (hr : Result nf t) {q : String × Enf.TLet} (hq : q ∈ t.letMap) :
    (∃ d ∈ lf.lets, q.1 = d.name) ∨ ∃ i, startAt ctx.sg.eventNames ≤ i ∧ q.1 = heldName i := by
  obtain ⟨sol, lm, keep, cs, hc, e, -⟩ := hr
  rw [e] at hq
  simp only [Enf.downgradeFilterLets, List.mem_map] at hq
  obtain ⟨p, hp, rfl⟩ := hq
  obtain ⟨st, hst, hI⟩ := types_inv ht nf (.head _)
  have hk := compileLets_kept hc
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (List.mem_of_mem_filter hp)
  have hj' : j < nf.letMap.length := hk.length_eq ▸ hj
  obtain ⟨h1, d, hd, h2, h3⟩ := hI.each _ (List.getElem_mem hj')
  obtain ⟨e1, -, -⟩ := (List.forall₂_iff_get.1 hk).2 j hj' hj d.2 h1 h3
  have e1 : (lm[j]).1 = d.1 := e1.trans h2.symm
  dsimp only
  rw [e1]
  rcases List.mem_append.1 hd with hd | hd <;> obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hd
  · exact .inl ⟨a, ha, rfl⟩
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
    exact .inr ⟨_, Nat.le_add_right _ i, hst.num i _ (List.getElem?_eq_getElem hi)⟩

/-- `revalidate` leaves the keys of the lets. -/
theorem revalidate_keys {sg : Efc.Sig} {t t' : Enf.TNFormula} {b : Bool} (h : EF.revalidate sg t b = .ok t') :
    ∀ q ∈ t'.letMap, ∃ p ∈ t.letMap, p.1 = q.1 := by
  unfold EF.revalidate at h
  dsimp only at h
  obtain ⟨lm, h1, h2⟩ := except_bind_ok h
  have hs : List.Forall₂ (fun a b : String × Enf.TLet => a.1 = b.1) t.letMap lm := by
    refine mapM_forall (fun a b hab => ?_) h1
    obtain ⟨t1, e1, hab⟩ := except_bind_ok hab
    obtain ⟨t2, e2, hab⟩ := except_bind_ok hab
    obtain ⟨t3, e3, hab⟩ := except_bind_ok hab
    cases hab; rfl
  have hs' : ∀ q ∈ lm, ∃ p ∈ t.letMap, p.1 = q.1 := fun q hq => by
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hq
    exact ⟨_, List.getElem_mem (hs.length_eq ▸ hj), (List.forall₂_iff_get.1 hs).2 j (hs.length_eq ▸ hj) hj⟩
  have hc : ∀ {t t' : Enf.TNFormula}, EF.revalidateClauses sg t = .ok t' → t'.letMap = t.letMap := by
    intro t t' h
    unfold EF.revalidateClauses at h
    repeat' split at h
    all_goals cases h
    rfl
  rw [hc h2]
  dsimp only
  split
  · intro q hq
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hq
    exact hs' p hp
  · exact hs'

section
variable {evs : List String} {sg : Efc.Sig} {φ φ' : MFOTL} {f : Formula} {f0 : TyFormula} {nf : Enf.NFormula} {fs b : Bool}
  {t t' : Enf.TNFormula}

/-- Check 2, the second part. -/
theorem posApart_true (hr : renameLets evs φ = some φ') (hs : resugar φ' = .ok f) (hf : verifiedFront fs sg f = .ok (f0, nf))
    (ht : Result nf t) (hv : EF.revalidate sg t b = .ok t') : EF.posApart f0 t' = true := by
  obtain ⟨m, lf, h1, h3, h4⟩ := front_of hf
  have hA := policy_apart hr hs h1
  obtain ⟨ctx, rfl, hty⟩ := types_of h4
  refine List.all_eq_true.2 fun n hn => List.all_eq_true.2 fun x hx => ?_
  simp only [san, bne_iff_ne, ne_eq]
  rintro rfl
  have hx := (List.mem_filter.1 hx).2
  split at hx
  swap
  · cases hx
  rename_i tl htl
  simp only [AMap.find, Option.map_eq_some_iff] at htl
  obtain ⟨q, hq, -⟩ := htl
  have hq1 : q.1 = x := by simpa using List.find?_some hq
  obtain ⟨p, hp, hpq⟩ := revalidate_keys hv q (List.mem_of_find?_eq_some hq)
  rcases result_names hty ht hp with ⟨d, hd, e⟩ | ⟨i, hi, e⟩ <;> rw [hpq, hq1] at e <;> subst e
  · exact front_part hA h3 hd (.inl rfl) hn
  · exact hA.held i hi "_pos" (by simp [ends]) _ hn rfl

/-- **Check 2**, for every solution `t` that the compiler takes. -/
theorem check2 (hr : renameLets evs φ = some φ') (hs : resugar φ' = .ok f) (hf : verifiedFront fs sg f = .ok (f0, nf))
    (hev : ∀ e ∈ sg.eventNames, reservedName e = false) (ht : Result nf t) (hv : EF.revalidate sg t b = .ok t') :
    (EF.evsApart f0 t && EF.posApart f0 t') = true := by
  obtain ⟨m, lf, h1, h3, h4⟩ := front_of hf
  rw [evsApart_true hr hs h1 hev t, posApart_true hr hs hf ht hv]; rfl

/-- **Check 20**, likewise. -/
theorem check20 (hr : renameLets evs φ = some φ') (hs : resugar φ' = .ok f) (hf : verifiedFront fs sg f = .ok (f0, nf))
    (hev : ∀ e ∈ sg.eventNames, reservedName e = false) : Sizes.noOblNames f0 = true := by
  obtain ⟨m, lf, h1, -, -⟩ := front_of hf
  exact noOblNames_true hr hs h1 hev
end

/-- **After `front`, no event has an obligation's name or a name of the program's own**, except `~tp`. -/
theorem front_events {sg : Efc.Pol.PSig} {φ : MFOTL} {s : Efc.Sig} {f : Formula} (h : Efc.Pol.front sg φ = .ok (s, f)) :
    (∀ e ∈ s.eventNames, reservedName e = false) ∧ (∀ e ∈ s.eventNames, e ≠ "~tp" → Efc.Pol.ownNames.contains e = false) ∧
      ∃ φ', renameLets (Efc.Pol.builtins ++ sg.events.map (·.event)) φ = some φ' ∧ resugar φ' = .ok f := by
  unfold Efc.Pol.front at h
  dsimp only at h
  obtain ⟨s0, -, h⟩ := except_bind_ok h
  generalize Efc.Pol.readable s0 = s1 at h
  split at h
  · exact absurd h (Front.throw_bind_ne _ _ _)
  rw [pure_bind] at h
  split at h
  · exact absurd h (Front.throw_bind_ne _ _ _)
  rw [pure_bind] at h
  split at h
  · exact absurd h (Front.throw_bind_ne _ _ _)
  rename_i n1
  rw [pure_bind] at h
  split at h
  · exact absurd h (Front.throw_bind_ne _ _ _)
  rename_i n2
  rw [pure_bind] at h
  split at h
  · exact absurd h (Front.throw_bind_ne _ _ _)
  rw [pure_bind] at h
  split at h
  · exact absurd h (Front.throw_bind_ne _ _ _)
  rw [pure_bind] at h
  split at h
  swap
  · cases h
  rename_i φ' hφ
  split at h
  · exact absurd h (Front.throw_bind_ne _ _ _)
  rw [pure_bind] at h
  split at h
  · exact absurd h (Front.throw_bind_ne _ _ _)
  rw [pure_bind] at h
  obtain ⟨g, hg, h⟩ := except_bind_ok h
  cases h
  have n1 := List.find?_eq_none.1 (Option.eq_none_iff_forall_not_mem.2 fun a ha => n1 a ha)
  have n2 := List.find?_eq_none.1 (Option.eq_none_iff_forall_not_mem.2 fun a ha => n2 a ha)
  exact ⟨fun e he => by simpa using n1 e (List.mem_append_right _ he),
    fun e he hne => by simpa using n2 e (List.mem_append_right _ (List.mem_filter.2 ⟨he, by simpa using hne⟩)), φ', hφ, hg⟩

#print axioms namesKept_true
#print axioms sanInj_true
#print axioms check2
#print axioms check20
#print axioms front_events
end EnfflashVerified.Checks
