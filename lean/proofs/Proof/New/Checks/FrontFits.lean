import Proof.New.Checks.FrontArs
import Proof.New.Checks.FreeFront

/-! # In the front end's formula and lets, every use of a let has as many arguments as the let has parameters (`front_fits`) -/

namespace EnfflashVerified.Checks
open Efc EnfflashVerified.EnfNames EnfflashVerified.FrontNames
open EnfflashVerified.NoCircle (NamesApart)
open EnfflashVerified.FreeNames (IsEv)
open EF (san isEnding)

/-- The number of arguments, or of parameters, at an occurrence. -/
def _root_.EnfflashVerified.EnfNames.Occ.num : Occ → ℕ
  | .binds n | .use n | .prime n => n

/-- The number of parameters of the let `x`. -/
def letAr (lets : List (LetDef TVar)) (x : String) : Option ℕ := (lets.find? (·.name == x)).map (·.args.length)

/-- Every occurrence of a let in the formula has its number of parameters. -/
def Fits (lets : List (LetDef TVar)) (f : TyFormula) : Prop := HasA (fun _ => True) (fun n o => ∀ k, letAr lets n = some k → o.num = k) f

theorem letAr_of {lets : List (LetDef TVar)} {x : String} {k : ℕ} (h : letAr lets x = some k) : ∃ d ∈ lets, d.name = x ∧ d.args.length = k := by
  obtain ⟨d, h1, h2⟩ := Option.map_eq_some_iff.1 h
  exact ⟨d, List.mem_of_find?_eq_some h1, by simpa using List.find?_some h1, h2⟩

theorem letAr_mem {lets : List (LetDef TVar)} (hn : (lets.map (·.name)).Nodup) {d : LetDef TVar} (hd : d ∈ lets) : letAr lets d.name = some d.args.length := by
  cases h : letAr lets d.name with
  | none => exact absurd (List.find?_eq_none.1 (Option.map_eq_none_iff.1 h) d hd) (by simp)
  | some k =>
    obtain ⟨d', h1, h2, h3⟩ := letAr_of h
    have := List.inj_on_of_nodup_map hn h1 hd h2
    subst this; rw [h3]

theorem left_all : ∀ (k : List Bool), k.all id = true → left k k.length = k.length
  | [], _ => rfl
  | b :: k, h => by
    simp only [List.all_cons, id, Bool.and_eq_true] at h
    obtain ⟨rfl, h⟩ := h
    have := left_all k h
    unfold left at this ⊢
    simp [List.replicate_succ, keepOnly, this]

section
variable {n0 : ℕ} {fs : Bool} {sg : Efc.Sig} {f0 f2 : TyFormula} {lf : LFormula TVar} {E L : String → Prop}

/-- What holds of an occurrence after `convertLets`: a let's has its number of parameters, and an event's name is not made of a let's. -/
def At3 (E : String → Prop) (S : List (String × ℕ)) (r : String) (o : Occ) : Prop :=
  ((E r ∨ ∃ n, (r, n) ∈ S) ∧ InL S r o) ∧ ∀ k, (r, k) ∈ S → o.num = k

/-- **After `convertLets`**, a use of a let has as many arguments as the let has parameters. -/
theorem third_fits (hA : NamesApart n0 f0) (hT : Sc (TypeNames.Typed False E L sg) TypeNames.Scope.none f0) (hL : ∀ r, L r → ¬ IsEv sg r)
    (hs : ∀ r, E r → ∀ q ∈ lNames f0, ∀ e, isEnding e.toList = true → san r ≠ san q ++ e) (h2 : convertVars (pushNegs true f0) = .ok f2) :
    HasA (fun _ => True) (At3 E (F.letArs (third f2))) (third f2) := by
  obtain ⟨n3, m3⟩ := third_names hA h2
  have one : ∀ {x n k}, (x, n) ∈ F.letArs (third f2) → (x, k) ∈ F.letArs (third f2) → n = k := fun h h' => one_ar n3 h h' rfl
  have lets0 : ∀ r ∈ lNames f0, L r := fun r hr =>
    (hasN_iff.2 (HasA.mono (sc_mono (A := fun r o => o.isLet = true → L r) (fun _ _ _ h => h.1.2) f0 _ hT) fun _ _ _ h => h)).2 r hr
  -- an event has no let's name
  have ev : ∀ r, E r → IsEv sg r → ∀ k, (r, k) ∉ F.letArs (third f2) := fun r hr he k hk => by
    obtain ⟨q, hq, j, e⟩ := m3 r (by rw [Front.letNames_eq]; exact List.mem_map_of_mem (f := (·.1)) hk)
    have := of_apart (hs r hr q hq) ⟨_, nm_of q j, .inl e⟩
    subst this; exact hL _ (lets0 _ hq) he
  refine cl (B := InL (F.letArs (third f2)))
    (Rel := fun s v => ∀ r, (∀ k, s r = some k → ∃ x, v.find r = some x ∧ (x, k) ∈ F.letArs (third f2)) ∧ (s r = none → ∀ x, v.find r = some x → L r))
    { use := ?_, prime := ?_, binds := ?_ } f2 [] [] _ (convertVars_sc (gpnS true f0 _ hT) h2) (fun r => ⟨fun k h => (by cases h), fun _ x h => (by cases h)⟩)
    (inL_iff.1 fun _ h => h)
  · intro s v r n hv h
    have hu := h.2.1 n rfl
    cases e : s r with
    | some k =>
      obtain ⟨x, h1, h3⟩ := (hv r).1 k e
      rw [h1]
      exact ⟨⟨.inr ⟨k, h3⟩, trivial⟩, fun k' h' => (hu.1 k e).trans (one h3 h')⟩
    | none =>
      have he := hu.2 e
      have : v.find r = none := by
        cases h1 : v.find r with
        | none => rfl
        | some x => exact absurd he (hL r ((hv r).2 e x h1))
      rw [this]
      exact ⟨⟨.inl h.1.1.1, trivial⟩, fun k hk => absurd hk (ev r h.1.1.1 he k)⟩
  · intro s v r n hv h
    exact (h.2.2.2 n rfl).elim
  · intro s v r n x hv h hx hb
    have hn : s r = none := (h.2.2.1 n rfl).resolve_right id
    refine ⟨⟨⟨.inr ⟨n, hb⟩, hb⟩, fun k hk => one hb hk⟩, fun r' => ?_, fun r' => ?_⟩
    · rw [EnfflashVerified.Front.amap_find_set]
      split
      · rename_i hq; subst hq
        exact ⟨fun k hk => (by rw [hn] at hk; cases hk), fun _ _ _ => h.1.2 rfl⟩
      · exact hv r'
    · rw [EnfflashVerified.Front.amap_find_set]
      unfold Scope.on
      by_cases hq : r' = r
      · subst hq
        simp only [if_true, Option.some.injEq]
        exact ⟨fun k hk => ⟨x, rfl, hk ▸ hb⟩, fun h => (by cases h)⟩
      · simp only [if_neg hq]; exact hv r'

/-- **After the drop of dead parameters**, likewise. -/
theorem fourth_fits (hA : NamesApart n0 f0) (hs : ∀ r, E r → ∀ q ∈ lNames f0, ∀ e, isEnding e.toList = true → san r ≠ san q ++ e)
    (h2 : convertVars (pushNegs true f0) = .ok f2) (h3 : HasA (fun _ => True) (At3 E (F.letArs (third f2))) (third f2))
    (hn : (F.letNames (dropDead false (third f2))).Nodup) :
    HasA (fun _ => True) (fun r o => ∀ k, (r, k) ∈ F.letArs (dropDead false (third f2)) → o.num = k) (dropDead false (third f2)) := by
  obtain ⟨n3, m3⟩ := third_names hA h2
  have one : ∀ {x n k}, (x, n) ∈ F.letArs (dropDead false (third f2)) → (x, k) ∈ F.letArs (dropDead false (third f2)) → n = k :=
    fun h h' => one_ar hn h h' rfl
  have set : ∀ {al : AMap (String × List Bool)} {r r1 : String} {k : List Bool},
      (∀ r p, al.find r = some p → (r, p.2.length) ∈ F.letArs (third f2) ∧ (p.1, left p.2 p.2.length) ∈ F.letArs (dropDead false (third f2))) →
      (r, k.length) ∈ F.letArs (third f2) → (r1, left k k.length) ∈ F.letArs (dropDead false (third f2)) →
      ∀ r' p, (al.set r (r1, k)).find r' = some p →
        (r', p.2.length) ∈ F.letArs (third f2) ∧ (p.1, left p.2 p.2.length) ∈ F.letArs (dropDead false (third f2)) := by
    intro al r r1 k hv h1 h2 r' p e
    rw [EnfflashVerified.Front.amap_find_set] at e
    split at e
    · rename_i hq; subst hq; cases e; exact ⟨h1, h2⟩
    · exact hv r' p e
  refine dd (B := InL (F.letArs (dropDead false (third f2))))
    (Rel := fun al => ∀ r p, al.find r = some p → (r, p.2.length) ∈ F.letArs (third f2) ∧ (p.1, left p.2 p.2.length) ∈ F.letArs (dropDead false (third f2)))
    { keeps := ?_, use := ?_, same := ?_, drop := ?_ } (third f2) [] h3 (fun r p h => by cases h) (inL_iff.1 fun _ h => h)
  · intro r o h k hk
    rcases dd_ars _ _ _ hk with h1 | ⟨x, hx, h1⟩
    · exact h.2 k h1
    · obtain ⟨q, hq, j, rfl⟩ := m3 x hx
      have h1 : r = ddName (nm q j) := h1
      rcases h.1.1 with he | ⟨n, h4⟩
      · exact absurd h1.symm (dd_apart (hs r he q hq) j)
      · obtain ⟨q', hq', j', h5⟩ := m3 r (by rw [Front.letNames_eq]; exact List.mem_map_of_mem (f := (·.1)) h4)
        exact absurd (h1.symm.trans h5) (dd_new hA hq hq' j j')
  · intro al r n p hv h e k hk
    obtain ⟨h1, h4⟩ := hv r p e
    have : n = p.2.length := h.2 _ h1
    subst this; exact one h4 hk
  · intro al r n k hv h hk ha hb
    subst hk
    exact set hv h.1.2 (by rw [left_all k ha]; exact hb)
  · intro al r n k hv h hk hb
    subst hk
    exact ⟨fun k' hk' => one hb hk', set hv h.1.2 hb⟩

/-- **In the front end's formula and lets, every use of a let has as many arguments as the let has parameters.** -/
theorem front_fits (hA : NamesApart n0 f0) (hT : Sc (TypeNames.Typed False E L sg) TypeNames.Scope.none f0) (hL : ∀ r, L r → ¬ IsEv sg r)
    (hs : ∀ r, E r → ∀ q ∈ lNames f0, ∀ e, isEnding e.toList = true → san r ≠ san q ++ e)
    (h : lformulaChecked fs false f0 (sg.usedNames f0) = .ok lf) : Fits lf.lets lf.formula ∧ ∀ d ∈ lf.lets, Fits lf.lets d.body := by
  obtain ⟨hchk, hl, -, -⟩ := Front.lformulaChecked_eq h
  obtain ⟨-, f2, f5, h2, -, -, -, -, h4, h5, -, -, -, hp⟩ := Front.frontChecks_spec hchk
  obtain ⟨-, hpr, -, -, -, ls, g, n', -, hrun, hnd, -, -, -⟩ := Front.pullChecks_spec hp
  obtain ⟨e1, e2⟩ := Front.lformula_spec hl h2 h5 hrun
  have a4 := fourth_fits hA hs h2 (third_fits hA hT hL hs h2) (h4 rfl).2.2
  have a6 := (later_names (fun _ _ _ _ h => h) (fs := fs) h5 a4).2
  obtain ⟨har, hus⟩ := pullRun_ars hrun hpr
  have e1 : lf.lets = ls := by rw [e1]; exact List.map_id' ls
  rw [e1, e2]
  have a7 := hus (fun n o => ∀ k, letAr ls n = some k → o.num = k)
    (HasA.mono (A := fun r o => ∀ k, (r, k) ∈ F.letArs (dropDead false (third f2)) → o.num = k) (E := (· ∈ fNames (F.inl (fixIf fs (simpIf false (pushQ false f5)))))) ⟨fun _ h => h, a6.2⟩ fun x o hx h k hk => by
      obtain ⟨d, hd, rfl, rfl⟩ := letAr_of hk
      rcases har d hd with h1 | ⟨n', h1⟩
      · exact h _ ((later_ars (fs := fs) h5).2 _ h1)
      · exact absurd (List.mem_append_right _ hx) (LetOrder.fresh_startAt _ n' _ h1))
    fun d hd k hk => by rw [letAr_mem hnd hd] at hk; exact Option.some.inj hk
  exact ⟨FrontOrder.stA g a7.1, a7.2⟩
end

#print axioms front_fits
end EnfflashVerified.Checks
