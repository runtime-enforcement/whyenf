/-
  **Check 19 of `Fragment.checks`**, `Arity.internalOk` (`internalOk_policy`): after `front`, no let of the program and no event
  of the signature has an obligation's name.
-/
import Proof.New.Checks.NameLets
import Proof.Named.EfLoaded
import Proof.Compiler.LoadRules
import Efc.Sizes

namespace EnfflashVerified.Checks
open Efc Efc.EF Efc.Load LoadProof Gen.Ef.EfProof

theorem isEvent_mem {sg : Efc.Sig} {n : String} (h : Arity.isEvent sg n = true) : n ∈ sg.eventNames := by
  unfold Arity.isEvent at h
  split at h
  · rename_i p hp
    exact TypeNames.event_of (x := .pred p) (p := p) (by unfold Efc.Sig.findExn; rw [hp]) rfl
  · cases h

/-- Check 19: the lets of the program, `lf.lets` and `frontLets`, and the events have no obligation's name. -/
theorem internalOk_of {sg : Efc.Sig} {f0 : TyFormula} {sf : St} {l : Core.Loaded} {pg : EF.Program} {tnf' : Enf.TNFormula}
    {lf : LFormula TVar} (h : Load.load pg = .ok l) (hgo : (loadGo pg).run {} = .ok (l, sf))
    (hev : ∀ e ∈ sg.eventNames, reservedName e = false) (hl : ∀ d ∈ lf.lets, reservedName d.name = false)
    (hf : ∀ p ∈ frontLets false f0 (sg.usedNames f0), reservedName p.1 = false) : Arity.internalOk sg f0 sf l pg tnf' lf = true := by
  obtain ⟨-, sf', -, -, hok, -, -, -, -, -, -, -, -, -, -, hgo'⟩ := load_full h
  rw [hgo] at hgo'; cases hgo'
  have num : ∀ (D : List String) (s : String), reservedName s = false →
      (match l.names[Arity.evNumD sf D s]? with | some n => !Arity.isInternal n | none => true) = true := by
    intro D s hs
    rw [(loadGo_out hgo).1, Array.getElem?_toList]
    split
    · rename_i n hn
      suffices n = san s by rw [this, reserved_starts, san, hs]; rfl
      unfold Arity.evNumD Arity.numOfF at hn
      split at hn
      · rename_i q hq
        rw [hok.numName _ _ hq] at hn; exact (Option.some.inj hn).symm
      · rw [Array.getElem?_eq_none (Nat.le_add_right _ _)] at hn; cases hn
    · rfl
  unfold Arity.internalOk Arity.internalOkD
  rw [Bool.and_eq_true]
  constructor
  · refine List.all_eq_true.2 fun k hk => ?_
    rcases List.mem_append.1 hk with hk | hk
    · obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hk; exact num _ _ (hl d hd)
    · obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hk; exact num _ _ (hf d hd)
  · refine List.all_eq_true.2 fun ⟨n, e⟩ _ => ?_
    dsimp only
    rw [Bool.not_eq_true', Bool.and_eq_false_iff]
    by_cases h1 : Arity.isEvent sg n = true
    · refine .inr (Bool.eq_false_iff.2 fun h2 => ?_)
      have := hev n (isEvent_mem h1)
      rw [← reserved_starts, h2] at this; cases this
    · exact .inl (Bool.eq_false_iff.2 h1)

/-! ## The lets of the front end -/

section
variable {ν ι : Type}
open EnfNames (lNames lForm lNamesL)

mutual
theorem letArs_sub : ∀ f : F ν ι, ∀ p ∈ F.letArs f, p.1 ∈ lNames f
  | .mk f _ => by rw [lNames, F.letArs]; exact letArsF_sub f
theorem letArsF_sub : ∀ f : Form ν ι, ∀ p ∈ Form.letArs f, p.1 ∈ lForm f
  | .TT, p, h | .FF, p, h | .eqConst .., p, h | .pred .., p, h => by simp [Form.letArs] at h
  | .pred' _ _ f, p, h => by simp only [Form.letArs, lForm] at h ⊢; exact .tail _ (letArs_sub f p h)
  | .flet _ _ _ f g, p, h | .flet' _ _ _ f g, p, h => by
    simp only [Form.letArs, lForm, List.mem_cons, List.mem_append] at h ⊢
    exact h.imp (fun h => by rw [h]) (Or.imp (letArs_sub f p) (letArs_sub g p))
  | .agg _ _ _ _ f, p, h | .top _ _ _ _ f, p, h | .neg f, p, h | .exists _ f, p, h | .forall _ f, p, h | .prev _ f, p, h
  | .next _ f, p, h | .once _ f, p, h | .eventually _ f, p, h | .historically _ f, p, h | .always _ f, p, h | .type f _, p, h
  | .label _ f, p, h => by simp only [Form.letArs, lForm] at h ⊢; exact letArs_sub f p h
  | .and _ fs, p, h | .or _ fs, p, h => by simp only [Form.letArs, lForm] at h ⊢; exact letArsL_sub fs p h
  | .imp _ f g, p, h | .since _ _ f g, p, h | .until _ _ f g, p, h => by
    simp only [Form.letArs, lForm, List.mem_append] at h ⊢; exact h.imp (letArs_sub f p) (letArs_sub g p)
theorem letArsL_sub : ∀ fs : List (F ν ι), ∀ p ∈ F.letArsL fs, p.1 ∈ lNamesL fs
  | [], _, h => by simp [F.letArsL] at h
  | f :: fs, p, h => by
    simp only [F.letArsL, lNamesL, List.mem_append] at h ⊢; exact h.imp (letArs_sub f p) (letArsL_sub fs p)
end

variable {μ : Type} (r : ν → μ)
mutual
/-- The lets that the checks read are lets of the formula. -/
theorem letArs_spec : ∀ f : F ν Unit, ∀ p ∈ F.letArs (F.spec (F.mapV r f)), p.1 ∈ lNames f
  | .mk f _ => by rw [lNames, F.mapV, F.spec, F.letArs]; exact letArsF_spec f
theorem letArsF_spec : ∀ f : Form ν Unit, ∀ p ∈ Form.letArs (Form.spec (Form.mapV r f)), p.1 ∈ lForm f
  | .TT, p, h | .FF, p, h | .eqConst .., p, h | .pred .., p, h | .pred' .., p, h => by simp [Form.mapV, Form.spec, Form.letArs] at h
  | .flet _ _ _ f g, p, h | .flet' _ _ _ f g, p, h => by
    simp only [Form.mapV, Form.spec, Form.letArs, lForm, List.mem_cons, List.mem_append] at h ⊢
    exact h.imp (fun h => by rw [h]) (Or.imp (letArs_spec f p) (letArs_spec g p))
  | .agg _ _ _ _ f, p, h | .top _ _ _ _ f, p, h | .neg f, p, h | .exists _ f, p, h | .forall _ f, p, h | .prev _ f, p, h
  | .next _ f, p, h | .once _ f, p, h | .eventually _ f, p, h | .historically _ f, p, h | .always _ f, p, h | .type f _, p, h
  | .label _ f, p, h => by simp only [Form.mapV, Form.spec, Form.letArs, lForm] at h ⊢; exact letArs_spec f p h
  | .and _ fs, p, h | .or _ fs, p, h => by simp only [Form.mapV, Form.spec, Form.letArs, lForm] at h ⊢; exact letArsL_spec fs p h
  | .imp _ f g, p, h | .since _ _ f g, p, h | .until _ _ f g, p, h => by
    simp only [Form.mapV, Form.spec, Form.letArs, lForm, List.mem_append] at h ⊢; exact h.imp (letArs_spec f p) (letArs_spec g p)
theorem letArsL_spec : ∀ fs : List (F ν Unit), ∀ p ∈ F.letArsL (F.specList (F.mapVList r fs)), p.1 ∈ lNamesL fs
  | [], _, h => by simp [F.mapVList, F.specList, F.letArsL] at h
  | f :: fs, p, h => by
    simp only [F.mapVList, F.specList, F.letArsL, lNamesL, List.mem_append] at h ⊢; exact h.imp (letArs_spec f p) (letArsL_spec fs p)
end
end

section
open EnfNames
open FrontNames (Dot Of)

/-- What the front end makes of a let (`FrontNames.Of`) has no obligation's name. -/
theorem of_plain {r x : String} (h : reservedName (r ++ "_") = false) (ho : Of r x) : reservedName x = false := by
  obtain ⟨y, rfl | ⟨k, rfl⟩, rfl | rfl⟩ := ho
  · exact reserved_self h
  · exact reserved_stem (t := "dd") h
  · rw [show (s!"{r}_{k}" : String) = r ++ ("_" ++ toString k) from String.append_assoc ..]; exact reserved_stem h
  · rw [show ddName s!"{r}_{k}" = r ++ ("_" ++ (toString k ++ "_dd")) by
      rw [show (s!"{r}_{k}" : String) = r ++ "_" ++ toString k from rfl]; unfold ddName; simp only [String.append_assoc]]
    exact reserved_stem h

/-- The lets of `frontLetsAt` are made of those of the formula. -/
theorem frontLetsAt_of {fs : Bool} {f : TyFormula} {evs : List String} : ∀ p ∈ frontLetsAt fs false f evs, ∃ r ∈ lNames f, Of r p.1 := by
  intro p hp
  unfold frontLetsAt at hp
  split at hp
  swap
  · cases hp
  rename_i res hres
  unfold frontStages at hres
  simp only [Bridge.ok_bind] at hres
  obtain ⟨f2, h2, f5, h5, ⟨lets, g⟩, -, hres⟩ := hres
  cases hres
  let E1 : String → Prop := fun x => x ∈ fNames f ∨ ∃ r ∈ lNames f, Dot r x
  let L1 : String → Prop := fun x => ∃ r ∈ lNames f, Dot r x
  let L2 : String → Prop := fun x => ∃ r ∈ lNames f, Of r x
  let E2 : String → Prop := fun x => x ∈ fNames f ∨ L2 x
  have a0 : HasN (· ∈ fNames f) (· ∈ lNames f) f := ⟨fun _ h => h, fun _ h => h⟩
  have a2 := FrontNames.convertVars_names (gpn true f a0) h2
  have a3 : HasN E1 L1 ((convertLets [] f2).run' []) :=
    FrontNames.cl (fun x h => .inl h) (fun r _ hr => ⟨⟨.inr ⟨r, hr, .inl rfl⟩, r, hr, .inl rfl⟩, fun k => ⟨.inr ⟨r, hr, .inr ⟨k, rfl⟩⟩, r, hr, .inr ⟨k, rfl⟩⟩⟩)
      f2 [] [] a2 fun _ _ e => by cases e
  have a4 : HasN E2 L2 (dropDead false ((convertLets [] f2).run' [])) :=
    FrontNames.dd (fun x h => h.imp_right fun ⟨r, hr, h⟩ => ⟨r, hr, x, h, .inl rfl⟩)
      (fun x _ ⟨r, hr, h⟩ => ⟨⟨.inr ⟨r, hr, x, h, .inl rfl⟩, r, hr, x, h, .inl rfl⟩, .inr ⟨r, hr, x, h, .inr rfl⟩, r, hr, x, h, .inr rfl⟩)
      _ [] a3 fun _ _ e => by cases e
  have a5 := FrontNames.ul true false _ [] (FrontNames.ap _ (FrontNames.cf [] _ a4)) (fun _ _ e => by cases e) _ h5
  have a6 : HasN E2 L2 (fixIf fs (simpIf false (pushQ false f5))) := by
    have : HasN E2 L2 (simpIf false (pushQ false f5)) := FrontNames.pi _ (FrontNames.pq _ _ _ le_rfl a5)
    unfold fixIf; split
    · exact FrontNames.fs _ this
    · exact this
  simp only [List.mem_append] at hp
  rcases hp with hp | (hp | hp) | hp
  · exact a6.2 _ (letArs_sub _ p hp)
  · obtain ⟨r, hr, h⟩ := a3.2 _ (letArs_spec Prod.fst _ p hp); exact ⟨r, hr, _, h, .inl rfl⟩
  · exact a4.2 _ (letArs_spec Prod.fst _ p hp)
  · exact a4.2 _ (letArs_sub _ p hp)

/-- The lets of the result are made of those of the formula, or new. -/
theorem lets_of {fs : Bool} {f0 : TyFormula} {evs : List String} {lf : LFormula TVar} (hc : frontChecks fs false f0 evs = .ok ())
    (h : lformula fs false f0 evs = .ok lf) :
    ∀ d ∈ lf.lets, (∃ r ∈ lNames f0, Of r d.name) ∨ ∃ n n', LetOrder.Made n n' d.name := by
  obtain ⟨-, f2, f5, h2, -, -, -, -, -, h5, -, -, -, hp⟩ := Front.frontChecks_spec hc
  obtain ⟨-, hpr, -, -, hnd, ls, g, n', -, hrun, -, hd, -, -⟩ := Front.pullChecks_spec hp
  obtain ⟨e1, -⟩ := Front.lformula_spec h h2 h5 hrun
  obtain ⟨-, n2⟩ := FrontNames.front_names (fs := fs) h2 h5
  obtain ⟨-, -, md⟩ := LetOrder.pullLetsRun_scoped (Front.pullLetsRun_of hrun) ⟨_, hrun⟩ hpr hnd hd
  intro d hd
  rw [e1] at hd
  obtain ⟨d0, h0, rfl⟩ := List.mem_map.1 hd
  rcases md _ (List.mem_map_of_mem (f := (·.name)) h0) with h | ⟨n, h⟩
  · exact .inl (n2 _ (FrontNames.letNames_sub _ _ h))
  · exact .inr ⟨_, n, h⟩

theorem made_plain {n n' : ℕ} {s : String} (h : LetOrder.Made n n' s) : reservedName s = false := by
  obtain ⟨stem, hs, k, -, -, rfl⟩ := h
  have hs := LetOrder.own_stems hs
  simp only [stems, List.mem_cons, List.not_mem_nil, or_false] at hs
  rw [reserved_iff]
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [String.toList_append, List.cons_prefix_cons]

/-- **Check 19**, from the policy on: the only premise is that no event of the signature has an obligation's name. -/
theorem internalOk_policy {evs : List String} {sg : Efc.Sig} {φ φ' : MFOTL} {f : Formula} {f0 : TyFormula} {m fs : Bool}
    {sf : St} {l : Core.Loaded} {pg : EF.Program} {tnf' : Enf.TNFormula} {lf : LFormula TVar}
    (hr : Efc.Pol.renameLets evs φ = some φ') (hs : Efc.Pol.resugar φ' = .ok f) (h1 : typedCopy sg (firstPass m f) = .ok f0)
    (hc : frontChecks fs false f0 (sg.usedNames f0) = .ok ()) (h2 : lformula fs false f0 (sg.usedNames f0) = .ok lf)
    (hev : ∀ e ∈ sg.eventNames, reservedName e = false)
    (h : Load.load pg = .ok l) (hgo : (loadGo pg).run {} = .ok (l, sf)) : Arity.internalOk sg f0 sf l pg tnf' lf = true := by
  have hl : ∀ r ∈ lNames f0, reservedName (r ++ "_") = false := fun r hr' => lets_stem hr ((TypeNames.front0_names hs h1).2 r hr')
  refine internalOk_of h hgo hev (fun d hd => ?_) fun p hp => ?_
  · rcases lets_of hc h2 d hd with ⟨r, hr', ho⟩ | ⟨_, _, hm⟩
    · exact of_plain (hl r hr') ho
    · exact made_plain hm
  · unfold frontLets at hp
    rcases List.mem_append.1 hp with hp | hp <;>
    · obtain ⟨r, hr', ho⟩ := frontLetsAt_of p hp
      exact of_plain (hl r hr') ho

/-- `front` tests the signature. -/
theorem front_sigOk {sg : Efc.Pol.PSig} {φ : MFOTL} {s : Efc.Sig} {f : Formula} (h : Efc.Pol.front sg φ = .ok (s, f)) :
    Efc.Pol.sigOk s = true := by
  unfold Efc.Pol.front at h
  dsimp only at h
  obtain ⟨s0, -, h⟩ := Enf.except_bind_ok h
  generalize Efc.Pol.readable s0 = s1 at h
  split at h
  · exact absurd h (Front.throw_bind_ne _ _ _)
  rename_i h1
  have e : s = s1 := by
    clear h1
    repeat' first
      | (split at h)
      | (rw [pure_bind] at h)
      | (exact absurd h (Front.throw_bind_ne _ _ _))
    all_goals first
      | cases h
      | (obtain ⟨g, hg, h⟩ := Enf.except_bind_ok h; cases h; rfl)
  rw [e]; simpa using h1

end

end EnfflashVerified.Checks
#print axioms EnfflashVerified.Checks.internalOk_of
#print axioms EnfflashVerified.Checks.internalOk_policy
#print axioms EnfflashVerified.Checks.front_sigOk
