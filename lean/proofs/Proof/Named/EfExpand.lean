/-
  **The guards that a clause needs from filter lets** (`EfLoad.expand`) do not change what the clause means: each
  valuation of the clause extends to one of the expanded clause, and each valuation of the expanded clause is an
  extension of one of the clause. The variables that are new are none of the item's.
-/
import Proof.Named.EfSem
import Proof.Basics
import Proof.Named.OfVal

namespace EnfflashVerified.Gen.Ef.EfProof
open Named Efc.EF.Src Efc.EfLoad EfRead

variable {V : Type} [Vals V]

variable {M : Meaning V} [NamesOf M]

/-! ### Values and variables -/

mutual
theorem eval_congr {v w : Vl M} : ∀ t : TE, (∀ x ∈ teVars t, v x = w x) → ev v t = ev w t
  | .var x, h => by rw [ev_var, ev_var]; exact h x (by simp [teVars])
  | .lit _, _ => by rw [ev_lit, ev_lit]
  | .app f ts, h => by
    rw [ev_app, ev_app, value_congr ts (fun x hx => h x (by simpa [teVars] using hx))]
theorem value_congr {v w : Vl M} : ∀ ts : List TE, (∀ x ∈ tesVars ts, v x = w x) → value v ts = value w ts
  | [], _ => rfl
  | t :: ts, h => by
    rw [value_cons, value_cons, eval_congr t fun x hx => h x (by simp [tesVars, hx]),
      value_congr ts fun x hx => h x (by simp [tesVars, hx])]
end

mutual
theorem eval_covers {v : Vl M} : ∀ (t : TE) d, ev v t = some d → ∀ x ∈ teVars t, (v x).isSome
  | .var y, d, h, x, hx => by
    simp only [teVars, List.mem_singleton] at hx; subst hx
    rw [ev_var] at h; simp [h]
  | .lit _, _, _, x, hx => by simp [teVars] at hx
  | .app f ts, d, h, x, hx => by
    rw [ev_app] at h
    obtain ⟨ds, hds, -⟩ := Option.map_eq_some_iff.1 h
    exact value_covers ts ds hds x (by simpa [teVars] using hx)
theorem value_covers {v : Vl M} : ∀ (ts : List TE) ds, value v ts = some ds → ∀ x ∈ tesVars ts, (v x).isSome
  | [], _, _, x, hx => by simp [tesVars] at hx
  | t :: ts, ds, h, x, hx => by
    rw [value_cons] at h
    obtain ⟨d, hd, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨ds', hds, -⟩ := Option.map_eq_some_iff.1 h
    simp only [tesVars, List.mem_append] at hx
    rcases hx with hx | hx
    · exact eval_covers t d hd x hx
    · exact value_covers ts ds' hds x hx
end

theorem atomHolds_congr {R : Rels V} {v w : Vl M} (γ : GP) (h : ∀ x ∈ gpVars γ, v x = w x) :
    atomHolds R v γ ↔ atomHolds R w γ := by
  cases γ with
  | event p zs =>
    rw [atomHolds_event, atomHolds_event, value_congr (zs.map argTerm) (by rw [tesVars_args]; exact h)]
  | eqConst x d => rw [atomHolds_eq, atomHolds_eq, h x (by simp [gpVars])]

theorem holds_congr {R : Rels V} {v w : Vl M} : ∀ φ : FE, (∀ x ∈ feVars φ, v x = w x) → (holds R v φ ↔ holds R w φ)
  | .bool _, _ => by rw [holds_bool, holds_bool]
  | .lookup p ts, h => by rw [holds_lookup, holds_lookup, value_congr ts h]
  | .cmp s op t, h => by
    rw [holds_cmp, holds_cmp, value_congr [s, t] (by simpa [tesVars, feVars] using h)]
  | .and a b, h => and_congr (holds_congr a fun x hx => h x (by simp [feVars, hx]))
      (holds_congr b fun x hx => h x (by simp [feVars, hx]))
  | .or a b, h => or_congr (holds_congr a fun x hx => h x (by simp [feVars, hx]))
      (holds_congr b fun x hx => h x (by simp [feVars, hx]))
  | .not a, h => not_congr (holds_congr a h)

theorem atomHolds_covers {R : Rels V} {v : Vl M} {γ : GP} (h : atomHolds R v γ) : ∀ x ∈ gpVars γ, (v x).isSome := by
  cases γ with
  | event p zs =>
    obtain ⟨r, -, hr⟩ := atomHolds_event.1 h
    intro x hx
    exact value_covers _ r hr x (by rw [tesVars_args]; exact hx)
  | eqConst y d =>
    intro x hx
    simp only [gpVars, List.mem_singleton] at hx; subst hx
    rw [atomHolds_eq] at h; simp [h]

theorem split_holds {R : Rels V} {v : Vl M} : ∀ φ : FE, holds R v φ → ∀ f ∈ split φ, holds R v f
  | .and a b, h, f, hf => by
    simp only [split, List.mem_append] at hf
    exact hf.elim (split_holds a h.1 f) (split_holds b h.2 f)
  | .bool _, h, f, hf | .lookup .., h, f, hf | .cmp .., h, f, hf | .or .., h, f, hf | .not _, h, f, hf => by
    simp only [split, List.mem_singleton] at hf; subst hf; exact h

theorem split_vars : ∀ φ : FE, ∀ f ∈ split φ, ∀ x ∈ feVars f, x ∈ feVars φ
  | .and a b, f, hf, x, hx => by
    simp only [split, List.mem_append] at hf
    simp only [feVars, List.mem_append]
    exact hf.imp (fun h => split_vars a f h x hx) (fun h => split_vars b f h x hx)
  | .bool _, f, hf, x, hx | .lookup .., f, hf, x, hx | .cmp .., f, hf, x, hx | .or .., f, hf, x, hx
  | .not _, f, hf, x, hx => by
    simp only [split, List.mem_singleton] at hf; subst hf; exact hx

/-! ### Extensions -/

/-- `w` extends `v`. -/
def Ext (v w : Vl M) : Prop := ∀ x d, v x = some d → w x = some d

theorem Ext.refl (v : Vl M) : Ext v v := fun _ _ h => h
theorem Ext.trans {u v w : Vl M} (h : Ext u v) (h' : Ext v w) : Ext u w := fun x d hx => h' x d (h x d hx)

theorem Ext.eq {v w : Vl M} (h : Ext v w) {x : String} (hx : (v x).isSome) : v x = w x := by
  obtain ⟨d, hd⟩ := Option.isSome_iff_exists.1 hx
  rw [hd, h x d hd]

/-! ### One filter let -/

/-- In `R`, each row of a filter let comes from one of its guards. -/
def LetsOk (M : Meaning V) [NamesOf M] (R : Rels V) (lets : List (String × FLet)) : Prop :=
  ∀ q d, lets.lookup q = some d → d.guards ≠ [] → ∀ r ∈ R q, ∃ κ ∈ d.guards, ∃ u : Vl M,
    d.params.mapM u = some r ∧ ∀ γ ∈ κ, atomHolds R u γ

theorem plain_args : ∀ {ts : List TE} {zs : List PA}, plain ts = some zs → ts = zs.map argTerm
  | [], zs, h => by simp only [plain, Option.some.injEq] at h; subst h; rfl
  | .var x :: ts, zs, h => by
    simp only [plain, Option.map_eq_some_iff] at h
    obtain ⟨zs', h', rfl⟩ := h; rw [plain_args h']; rfl
  | .lit v :: ts, zs, h => by
    simp only [plain, Option.map_eq_some_iff] at h
    obtain ⟨zs', h', rfl⟩ := h; rw [plain_args h']; rfl
  | .app .. :: ts, zs, h => by simp [plain] at h

/-- The value of an argument. -/
def paVal (v : Vl M) : PA → Option V
  | .var x => v x
  | .lit d => some (Vals.of d)

theorem value_args (v : Vl M) : ∀ zs : List PA, value v (zs.map argTerm) = zs.mapM (paVal v)
  | [] => rfl
  | a :: zs => by
    have h : ev v (argTerm a) = paVal v a := by cases a <;> [exact ev_var v _; exact ev_lit v _]
    rw [List.map_cons, value_cons, value_args v zs, List.mapM_cons, h]
    cases paVal v a <;> [rfl; skip]
    cases zs.mapM (paVal v) <;> rfl

/-- The arguments have the values that the row gives to the parameters. -/
theorem lookup_val {u v : Vl M} : ∀ {ps : List String} {zs : List PA} {r : List V}, ps.mapM u = some r →
    zs.mapM (paVal v) = some r → ∀ x a, (ps.zip zs).lookup x = some a → paVal v a = u x
  | [], _, _, _, _, x, a, h => by simp at h
  | p :: ps, [], _, _, _, x, a, h => by simp at h
  | p :: ps, b :: zs, r, hp, ha, x, a, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hp ha
    obtain ⟨d, hd, ds, hds, rfl⟩ := hp
    obtain ⟨d', hd', ds', hds', he⟩ := ha
    obtain ⟨rfl, rfl⟩ := List.cons.inj he
    simp only [List.zip_cons_cons, List.lookup_cons] at h
    split at h
    · rename_i hx
      simp only [Option.some.injEq] at h; subst h
      rw [beq_iff_eq.1 hx, hd, hd']
    · exact lookup_val hds hds' x a h

theorem lookup_mem {α : Type} : ∀ {σ : List (String × α)} {x : String} {a : α}, σ.lookup x = some a → (x, a) ∈ σ
  | [], _, _, h => by simp at h
  | (y, b) :: σ, x, a, h => by
    simp only [List.lookup_cons] at h
    split at h
    · rename_i hx
      simp only [Option.some.injEq] at h; subst h
      rw [beq_iff_eq.1 hx]; exact .head _
    · exact .tail _ (lookup_mem h)

/-- `u` seen through the arguments `σ` and the own names `pre ++ x`. -/
def Through (pre : String) (σ : List (String × PA)) (u w : Vl M) : Prop := ∀ x, (u x).isSome → paVal w (inst pre σ x) = u x

/-- An argument of a guard of a filter let, for the arguments `σ`. -/
theorem inst_holds {R : Rels V} {pre : String} {σ : List (String × PA)} {u w : Vl M} (h : Through pre σ u w) {γ γ' : GP}
    (hγ : atomHolds R u γ) (hi : instGP pre σ γ = some γ') : atomHolds R w γ' := by
  have hc := atomHolds_covers hγ
  cases γ with
  | event p zs =>
    simp only [instGP, Option.some.injEq] at hi; subst hi
    obtain ⟨r, hr, hv⟩ := atomHolds_event.1 hγ
    refine atomHolds_event.2 ⟨r, hr, ?_⟩
    rw [value_args] at hv ⊢
    rw [← hv]
    clear hv hr hγ
    induction zs with
    | nil => rfl
    | cons a zs ih =>
      have ih := ih fun x hx => hc x (by
        simp only [gpVars, List.flatMap_cons, List.mem_append] at hx ⊢; exact .inr hx)
      cases a with
      | var x =>
        rw [List.map_cons, List.mapM_cons, List.mapM_cons, ih]
        exact congrArg (· >>= _) (h x (hc x (by simp [gpVars, paVars])))
      | lit d => rw [List.map_cons, List.mapM_cons, List.mapM_cons, ih]; rfl
  | eqConst x d =>
    have hx := h x (hc x (by simp [gpVars]))
    rw [atomHolds_eq] at hγ
    simp only [instGP] at hi
    split at hi
    · rename_i y hy
      simp only [Option.some.injEq] at hi; subst hi
      rw [hy] at hx
      exact atomHolds_eq.2 (hx.trans hγ)
    · cases hi

theorem inst_vars {pre : String} {σ : List (String × PA)} {γ γ' : GP} (hi : instGP pre σ γ = some γ') :
    ∀ y ∈ gpVars γ', ∃ x ∈ gpVars γ, y ∈ paVars (inst pre σ x) := by
  cases γ with
  | event p zs =>
    simp only [instGP, Option.some.injEq] at hi; subst hi
    intro y hy
    simp only [gpVars, List.mem_flatMap, List.mem_map] at hy ⊢
    obtain ⟨_, ⟨a, ha, rfl⟩, hy⟩ := hy
    cases a with
    | var x => exact ⟨x, ⟨_, ha, by simp [paVars]⟩, hy⟩
    | lit _ => simp [paVars] at hy
  | eqConst x d =>
    simp only [instGP] at hi
    split at hi
    · rename_i y' hy'
      simp only [Option.some.injEq] at hi; subst hi
      intro y hy
      exact ⟨x, by simp [gpVars], by rw [hy']; simpa [gpVars, paVars] using hy⟩
    · cases hi

/-! ### One step -/

/-- `v` satisfies one of the conjunctions `ks`, and has a value for its variables and those of `X`, exactly. -/
def Meets (R : Rels V) (X : Set String) (ks : List (List GP)) (v : Vl M) : Prop :=
  ∃ κ ∈ ks, (∀ γ ∈ κ, atomHolds R v γ) ∧ {x | (v x).isSome} = X ∪ {x | ∃ γ ∈ κ, x ∈ gpVars γ}

theorem needed_some {lets : List (String × FLet)} {bound avoid : List String} {pre : String} {part : FE}
    {new : List (List GP)} (h : needed lets bound avoid pre part = some new) :
    ∃ q ts d zs, part = .lookup q ts ∧ lets.lookup q = some d ∧ ts = zs.map argTerm ∧ d.guards ≠ [] ∧
      (∀ κ ∈ d.guards, ∀ γ ∈ κ, ∀ x ∈ gpVars γ, ((d.params.zip zs).lookup x).isSome ∨ pre ++ x ∉ avoid) ∧
      new = d.guards.map (·.filterMap (instGP pre (d.params.zip zs))) := by
  unfold needed at h
  split at h
  swap; · cases h
  rename_i q ts
  split at h
  swap; · cases h
  rename_i d zs hd has
  dsimp only at h
  split at h
  swap; · cases h
  rename_i hc
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff, List.all_eq_true, Bool.or_eq_true,
    List.mem_flatMap, List.mem_flatten] at hc
  refine ⟨q, ts, d, zs, rfl, hd, plain_args has, hc.1.1, fun κ hκ γ hγ x hx => ?_, (Option.some.inj h).symm⟩
  refine (hc.2 x ⟨γ, ⟨κ, hκ, hγ⟩, hx⟩).imp id fun h => ?_
  simpa using h

/-- A step extends the valuations of the clause ... -/
theorem step_up {R : Rels V} {lets : List (String × FLet)} (hL : LetsOk M R lets) {bound avoid : List String} {pre : String}
    {part : FE} {ks new : List (List GP)} (hn : needed lets bound avoid pre part = some new) {X : Set String}
    (hX : ∀ x ∈ feVars part, x ∈ X) (hXa : ∀ x ∈ X, x ∈ avoid) (hka : ∀ κ ∈ ks, ∀ γ ∈ κ, ∀ x ∈ gpVars γ, x ∈ avoid)
    {v : Vl M} (hv : Meets R X ks v) (hp : holds R v part) :
    ∃ w, Ext v w ∧ (∀ y ∈ avoid, v y = w y) ∧ Meets R X (both ks new) w := by
  obtain ⟨q, ts, d, zs, rfl, hd, rfl, hne, hfr, rfl⟩ := needed_some hn
  obtain ⟨κ, hκ, hat, hdom⟩ := hv
  obtain ⟨r, hr, hval⟩ := hp
  obtain ⟨κ', hκ', u, hu, hat'⟩ := hL q d hd hne r hr
  replace hval : value v (zs.map argTerm) = some r := hval
  rw [value_args] at hval
  have hlook := lookup_val hu hval
  have hin : ∀ x, (v x).isSome ↔ x ∈ X ∨ ∃ γ ∈ κ, x ∈ gpVars γ := fun x => Set.ext_iff.1 hdom x
  have hva : ∀ x, (v x).isSome → x ∈ avoid := fun x hx =>
    ((hin x).1 hx).elim (hXa x) fun ⟨γ, hγ, h⟩ => hka κ hκ γ hγ x h
  set σ := d.params.zip zs with hσ
  classical
  -- the own variables of the filter let
  let own : String → Prop := fun x => (∃ γ ∈ κ', x ∈ gpVars γ) ∧ σ.lookup x = none
  have hown : ∀ x, own x → v (pre ++ x) = none := fun x hx => by
    by_contra h
    obtain ⟨⟨γ, hγ, hxγ⟩, hl⟩ := hx
    rcases hfr κ' hκ' γ hγ x hxγ with h' | h'
    · rw [hl] at h'; cases h'
    · exact h' (hva _ (Option.isSome_iff_ne_none.2 h))
  have hinj : ∀ x y, pre ++ x = pre ++ y → x = y := fun x y h => by
    have := congrArg String.toList h
    simp only [String.toList_append, List.append_cancel_left_eq] at this
    exact String.toList_injective this
  let w : Vl M := fun y => if h : ∃ x, own x ∧ y = pre ++ x then u h.choose else v y
  have hw1 : ∀ x, own x → w (pre ++ x) = u x := fun x hx => by
    have h : ∃ x', own x' ∧ pre ++ x = pre ++ x' := ⟨x, hx, rfl⟩
    have he : h.choose = x := (hinj _ _ h.choose_spec.2).symm
    show (if h : ∃ x', own x' ∧ pre ++ x = pre ++ x' then u h.choose else _) = _
    rw [dif_pos h, he]
  have hext : Ext v w := fun y e hy => by
    have h : ¬ ∃ x, own x ∧ y = pre ++ x := by
      rintro ⟨x, hx, rfl⟩; rw [hown x hx] at hy; cases hy
    show (if h : ∃ x, own x ∧ y = pre ++ x then u h.choose else v y) = _
    rw [dif_neg h]; exact hy
  have hasX : ∀ x a, σ.lookup x = some a → ∀ y ∈ paVars a, y ∈ X := fun x a h y hy => by
    refine hX y ?_
    simp only [feVars, tesVars_args, List.mem_flatMap]
    exact ⟨a, (List.of_mem_zip (lookup_mem h)).2, hy⟩
  have hthr : ∀ x, (∃ γ ∈ κ', x ∈ gpVars γ) → paVal w (inst pre σ x) = u x := fun x hx => by
    unfold inst
    cases hl : σ.lookup x with
    | none => exact hw1 x ⟨hx, hl⟩
    | some a =>
      rw [← hlook x a hl]
      cases a with
      | lit _ => rfl
      | var y =>
        have : (v y).isSome := (hin y).2 (.inl (hasX x _ hl y (by simp [paVars])))
        exact (hext.eq this).symm
  -- `u` on the variables of the conjunction only
  let u' : Vl M := fun x => if ∃ γ ∈ κ', x ∈ gpVars γ then u x else none
  have hthr' : Through pre σ u' w := fun x hx => by
    by_cases h : ∃ γ ∈ κ', x ∈ gpVars γ
    · rw [show u' x = u x from if_pos h]; exact hthr x h
    · rw [show u' x = none from if_neg h] at hx; cases hx
  have hav : ∀ y ∈ avoid, v y = w y := fun y hy => by
    have h : ¬ ∃ x, own x ∧ y = pre ++ x := by
      rintro ⟨x, ⟨⟨γ, hγ, hxγ⟩, hl⟩, rfl⟩
      rcases hfr κ' hκ' γ hγ x hxγ with h' | h'
      · rw [hl] at h'; cases h'
      · exact h' hy
    show _ = (if h : ∃ x, own x ∧ y = pre ++ x then u h.choose else v y)
    rw [dif_neg h]
  refine ⟨w, hext, hav, κ ++ κ'.filterMap (instGP pre σ), ?_, ?_, ?_⟩
  · simp only [both, List.mem_flatMap, List.mem_map]
    exact ⟨κ, hκ, _, ⟨κ', hκ', rfl⟩, rfl⟩
  · intro γ hγ
    rcases List.mem_append.1 hγ with hγ | hγ
    · exact (atomHolds_congr γ fun x hx => hext.eq (atomHolds_covers (hat γ hγ) x hx)).1 (hat γ hγ)
    · obtain ⟨γ0, hγ0, hi⟩ := List.mem_filterMap.1 hγ
      exact inst_holds hthr' ((atomHolds_congr γ0 fun x hx => (if_pos ⟨γ0, hγ0, hx⟩ : u' x = u x).symm).1 (hat' γ0 hγ0)) hi
  · ext y
    simp only [Set.mem_setOf_eq, Set.mem_union, List.mem_append, List.mem_filterMap]
    constructor
    · intro hy
      by_cases h : ∃ x, own x ∧ y = pre ++ x
      · obtain ⟨x, hx, rfl⟩ := h
        obtain ⟨⟨γ, hγ, hxγ⟩, hl⟩ := hx
        right
        have hi : inst pre σ x = .var (pre ++ x) := by unfold inst; rw [hl]; rfl
        cases γ with
        | event p bs =>
          refine ⟨_, .inr ⟨_, hγ, rfl⟩, ?_⟩
          simp only [gpVars, List.mem_flatMap, List.mem_map] at hxγ ⊢
          obtain ⟨b, hb, hxb⟩ := hxγ
          cases b with
          | var z =>
            simp only [paVars, List.mem_singleton] at hxb; subst hxb
            exact ⟨_, ⟨_, hb, rfl⟩, by simp only [hi]; simp [paVars]⟩
          | lit _ => simp [paVars] at hxb
        | eqConst z e =>
          simp only [gpVars, List.mem_singleton] at hxγ; subst hxγ
          exact ⟨.eqConst (pre ++ x) e, .inr ⟨_, hγ, by simp only [instGP, hi]⟩, by simp [gpVars]⟩
      · have : w y = v y := dif_neg h
        rw [this] at hy
        rcases (hin y).1 hy with h | ⟨γ, hγ, h⟩
        · exact .inl h
        · exact .inr ⟨γ, .inl hγ, h⟩
    · have hvw : ∀ y, (v y).isSome → (w y).isSome := fun y h => by rw [← hext.eq h]; exact h
      rintro (h | ⟨γ, hγ | ⟨γ0, hγ0, hi⟩, h⟩)
      · exact hvw y ((hin y).2 (.inl h))
      · exact hvw y ((hin y).2 (.inr ⟨γ, hγ, h⟩))
      · obtain ⟨x, hx, hy⟩ := inst_vars hi y h
        have h1 := hthr x ⟨γ0, hγ0, hx⟩
        have h2 := atomHolds_covers (hat' γ0 hγ0) x hx
        cases hi' : inst pre σ x with
        | lit _ => rw [hi'] at hy; simp [paVars] at hy
        | var z =>
          rw [hi'] at hy h1
          simp only [paVars, List.mem_singleton] at hy; subst hy
          simp only [paVal] at h1; rw [h1]; exact h2

/-- ... and adds none: the new variables are not in `avoid`. -/
theorem step_down {R : Rels V} {lets : List (String × FLet)} {bound avoid : List String} {pre : String}
    {part : FE} {ks new : List (List GP)} (hn : needed lets bound avoid pre part = some new) {X : Set String}
    (hX : ∀ x ∈ feVars part, x ∈ X) {w : Vl M} (hw : Meets R X (both ks new) w) :
    ∃ v, Ext v w ∧ Meets R X ks v ∧ ∀ x ∈ avoid, v x = w x := by
  obtain ⟨q, ts, d, zs, rfl, hd, rfl, hne, hfr, rfl⟩ := needed_some hn
  obtain ⟨κ1, hκ1, hat, hdom⟩ := hw
  simp only [both, List.mem_flatMap, List.mem_map] at hκ1
  obtain ⟨κ, hκ, _, ⟨κ', hκ', rfl⟩, rfl⟩ := hκ1
  classical
  let v : Vl M := fun x => if x ∈ X ∨ ∃ γ ∈ κ, x ∈ gpVars γ then w x else none
  have hin : ∀ x, (w x).isSome ↔ x ∈ X ∨ ∃ γ ∈ κ ++ κ'.filterMap (instGP pre (d.params.zip zs)), x ∈ gpVars γ :=
    fun x => Set.ext_iff.1 hdom x
  have hvw : ∀ x, (x ∈ X ∨ ∃ γ ∈ κ, x ∈ gpVars γ) → v x = w x := fun x h => if_pos h
  have hvn : ∀ x, ¬ (x ∈ X ∨ ∃ γ ∈ κ, x ∈ gpVars γ) → v x = none := fun x h => if_neg h
  refine ⟨v, fun x e h => ?_, ⟨κ, hκ, fun γ hγ => ?_, ?_⟩, fun x hx => ?_⟩
  · by_cases h' : x ∈ X ∨ ∃ γ ∈ κ, x ∈ gpVars γ
    · rw [← hvw x h']; exact h
    · rw [hvn x h'] at h; cases h
  · exact (atomHolds_congr γ fun x hx => hvw x (.inr ⟨γ, hγ, hx⟩)).2 (hat γ (List.mem_append.2 (.inl hγ)))
  · ext x
    simp only [Set.mem_setOf_eq, Set.mem_union]
    constructor
    · intro h
      by_contra h'
      rw [hvn x h'] at h; cases h
    · intro h
      rw [hvw x h, hin]
      exact h.imp id fun ⟨γ, hγ, h⟩ => ⟨γ, List.mem_append.2 (.inl hγ), h⟩
  · by_cases h' : x ∈ X ∨ ∃ γ ∈ κ, x ∈ gpVars γ
    · exact hvw x h'
    · rw [hvn x h']; symm
      by_contra hs
      rcases (hin x).1 (Option.isSome_iff_ne_none.2 hs) with h | ⟨γ, hγ, h⟩
      · exact h' (.inl h)
      rcases List.mem_append.1 hγ with hγ | hγ
      · exact h' (.inr ⟨γ, hγ, h⟩)
      obtain ⟨γ0, hγ0, hi⟩ := List.mem_filterMap.1 hγ
      obtain ⟨y, hy, hxy⟩ := inst_vars hi x h
      unfold inst at hxy
      cases hl : (d.params.zip zs).lookup y with
      | some a =>
        rw [hl] at hxy
        refine h' (.inl (hX x ?_))
        simp only [feVars, tesVars_args, List.mem_flatMap]
        exact ⟨a, (List.of_mem_zip (lookup_mem hl)).2, hxy⟩
      | none =>
        rw [hl] at hxy
        simp only [Option.getD_none, paVars, List.mem_singleton] at hxy; subst hxy
        rcases hfr κ' hκ' γ0 hγ0 y hy with h2 | h2
        · rw [hl] at h2; cases h2
        · exact h2 hx

/-! ### The clause -/

theorem expandStep_cases (lets : List (String × FLet)) (given avoid : List String) (ks : List (List GP)) (part : FE × Nat) :
    expandStep lets given avoid ks part = ks ∨ ∃ bound pre new,
      needed lets bound (avoid ++ ks.flatten.flatMap gpVars) pre part.1 = some new ∧
        expandStep lets given avoid ks part = both ks new := by
  unfold expandStep
  split
  · rename_i new h
    obtain ⟨κ, -, h⟩ := List.exists_of_findSome?_eq_some h
    exact .inr ⟨_, _, new, h, rfl⟩
  · exact .inl rfl

theorem steps_up {R : Rels V} {lets : List (String × FLet)} (hL : LetsOk M R lets) {given avoid : List String} {X : Set String}
    (hXa : ∀ x ∈ X, x ∈ avoid) : ∀ (parts : List (FE × Nat)) (ks : List (List GP)) (v : Vl M),
    (∀ f ∈ parts, (∀ x ∈ feVars f.1, x ∈ X) ∧ holds R v f.1) → Meets R X ks v →
    ∃ w, Ext v w ∧ (∀ y ∈ avoid, v y = w y) ∧ Meets R X (parts.foldl (expandStep lets given avoid) ks) w
  | [], ks, v, _, hv => ⟨v, Ext.refl v, fun _ _ => rfl, hv⟩
  | f :: parts, ks, v, hf, hv => by
    have hvX : ∀ x ∈ X, (v x).isSome := by
      obtain ⟨κ, -, -, hd⟩ := hv
      exact fun x hx => (Set.ext_iff.1 hd x).2 (.inl hx)
    rw [List.foldl_cons]
    rcases expandStep_cases lets given avoid ks f with h | ⟨bound, pre, new, hn, h⟩
    · rw [h]; exact steps_up hL hXa parts ks v (fun g hg => hf g (.tail _ hg)) hv
    · rw [h]
      obtain ⟨w, hvw, ha, hw⟩ := step_up hL hn (hf f (.head _)).1 (fun x hx => List.mem_append.2 (.inl (hXa x hx)))
        (fun κ hκ γ hγ x hx => List.mem_append.2 (.inr (List.mem_flatMap.2 ⟨γ, List.mem_flatten.2 ⟨κ, hκ, hγ⟩, hx⟩)))
        hv (hf f (.head _)).2
      obtain ⟨w', hww, ha', hw'⟩ := steps_up hL hXa parts _ w (fun g hg => ⟨(hf g (.tail _ hg)).1,
        (holds_congr g.1 fun x hx => hvw.eq (hvX x ((hf g (.tail _ hg)).1 x hx))).1 (hf g (.tail _ hg)).2⟩) hw
      exact ⟨w', hvw.trans hww, fun y hy => (ha y (List.mem_append.2 (.inl hy))).trans (ha' y hy), hw'⟩

theorem steps_down {R : Rels V} {lets : List (String × FLet)} {given avoid : List String} {X : Set String} :
    ∀ (parts : List (FE × Nat)) (ks : List (List GP)) (w : Vl M), (∀ f ∈ parts, ∀ x ∈ feVars f.1, x ∈ X) →
    Meets R X (parts.foldl (expandStep lets given avoid) ks) w →
    ∃ v, Ext v w ∧ Meets R X ks v ∧ ∀ x ∈ avoid, v x = w x
  | [], ks, w, _, hw => ⟨w, Ext.refl w, hw, fun _ _ => rfl⟩
  | f :: parts, ks, w, hf, hw => by
    rw [List.foldl_cons] at hw
    obtain ⟨v, hvw, hv, ha⟩ := steps_down parts _ w (fun g hg => hf g (.tail _ hg)) hw
    rcases expandStep_cases lets given avoid ks f with h | ⟨bound, pre, new, hn, h⟩
    · rw [h] at hv; exact ⟨v, hvw, hv, ha⟩
    · rw [h] at hv
      obtain ⟨v', hv', hs, ha'⟩ := step_down hn (hf f (.head _)) hv
      exact ⟨v', hv'.trans hvw, hs, fun x hx => (ha' x (List.mem_append.2 (.inl hx))).trans (ha x hx)⟩

/-- The valuations of the variables of some conjunction of `c`, of its filter and of `xs` that satisfy both; no guards count
    as one conjunction that always holds. For the clauses of a file it is `Draft.Clause.sem` (`clause_dc`); the loader also
    makes clauses with an empty conjunction, which a file cannot have. -/
def clause (M : Meaning V) [NamesOf M] (R : Rels V) (xs : Set String) (c : EClause) : Set (Vl M) :=
  {v | Meets R (xs ∪ {x | x ∈ feVars c.filter}) (if c.patterns.isEmpty then [[]] else c.patterns) v ∧ holds R v c.filter}

theorem clause_meets (R : Rels V) (xs : Set String) (c : EClause) (v : Vl M) : v ∈ clause M R xs c ↔
    Meets R (xs ∪ {x | x ∈ feVars c.filter}) (if c.patterns.isEmpty then [[]] else c.patterns) v ∧ holds R v c.filter := Iff.rfl

/-- No conjunction of guards is empty, as in a file. -/
def Full (c : EClause) : Prop := ∀ κ ∈ c.patterns, κ ≠ []

theorem dk_list {κ : List GP} (h : κ ≠ []) : (dk κ).toList = κ.map dg := by
  cases κ with
  | nil => exact absurd rfl h
  | cons γ γs => rfl

/-- **A clause of a file means what `Draft` says.** -/
theorem clause_dc (R : Rels V) (xs : Set String) {c : EClause} (hc : Full c) :
    Draft.Clause.sem (V := VE M) R xs (dc c) = clause M R xs c := by
  ext v
  obtain ⟨ks, φ⟩ := c
  rw [clause_meets]
  cases ks with
  | nil =>
    simp only [dc, Draft.Clause.sem, Set.mem_setOf_eq, List.isEmpty_nil, if_true, Meets, List.mem_singleton, exists_eq_left,
      List.not_mem_nil, false_implies, implies_true, true_and, false_and, exists_false, Set.setOf_false, Set.union_empty]
    have h1 : (Draft.Filter.fv (V := VE M) (df φ) ∪ xs : Set String) = xs ∪ {x | x ∈ feVars φ} := by
      ext x; simp only [Set.mem_union, mem_filterVars M, Set.mem_setOf_eq]; exact or_comm
    rw [h1]; exact Iff.rfl
  | cons κ κs =>
    have hl : (⟨dk κ, κs.map dk⟩ : Draft.NList _).toList = (κ :: κs).map dk := rfl
    simp only [dc, Draft.Clause.sem, Set.mem_setOf_eq, hl, List.isEmpty_cons, Bool.false_eq_true, if_false, Meets, Option.mem_def,
      Option.some.injEq, exists_eq_left', forall_eq']
    have hs : ∀ κ' : List GP, ({x | ∃ γ ∈ κ'.map dg, x ∈ Draft.Atom.vars (V := VE M) γ} ∪ {x | x ∈ Draft.Filter.fv (V := VE M) (df φ)} ∪ xs : Set String) =
        xs ∪ {x | x ∈ feVars φ} ∪ {x | ∃ γ ∈ κ', x ∈ gpVars γ} := fun κ' => by
      ext x
      simp only [Set.mem_union, Set.mem_setOf_eq, mem_filterVars M, List.mem_map, exists_exists_and_eq_and, mem_atomVars M]
      constructor
      · rintro ((h | h) | h)
        · exact .inr h
        · exact .inl (.inr h)
        · exact .inl (.inl h)
      · rintro ((h | h) | h)
        · exact .inr h
        · exact .inl (.inr h)
        · exact .inl (.inl h)
    constructor
    · rintro ⟨k, hk, h1, h2, h3⟩
      obtain ⟨κ', hκ', rfl⟩ := List.mem_map.1 hk
      rw [dk_list (hc κ' hκ')] at h1 h2
      exact ⟨⟨κ', hκ', fun γ hγ => h2 _ (List.mem_map_of_mem hγ), h1.trans (hs κ')⟩, h3⟩
    · rintro ⟨⟨κ', hκ', h2, h1⟩, h3⟩
      refine ⟨_, List.mem_map_of_mem hκ', ?_, ?_, h3⟩
      · rw [dk_list (hc κ' hκ')]; exact h1.trans (hs κ').symm
      · rw [dk_list (hc κ' hκ')]
        intro g hg
        obtain ⟨γ, hγ, rfl⟩ := List.mem_map.1 hg
        exact h2 γ hγ

/-- No guards count as one that always holds, also if they are written as empty conjunctions. -/
theorem meets_all_empty {R : Rels V} {X : Set String} {ks : List (List GP)} (hne : ks ≠ []) (v : Vl M) :
    Meets R X (if (if ks.all (·.isEmpty) then [] else ks).isEmpty then [[]] else if ks.all (·.isEmpty) then [] else ks) v ↔
      Meets R X ks v := by
  by_cases h : ks.all (·.isEmpty) = true
  · rw [if_pos h]
    simp only [List.isEmpty_nil, if_true, Meets, List.mem_singleton]
    have hall : ∀ κ ∈ ks, κ = [] := fun κ hκ => List.isEmpty_iff.1 (List.all_eq_true.1 h κ hκ)
    obtain ⟨κ, hκ⟩ := List.exists_mem_of_ne_nil ks hne
    constructor
    · rintro ⟨_, rfl, h1⟩; exact ⟨[], hall κ hκ ▸ hκ, h1⟩
    · rintro ⟨κ', hκ', h1⟩; exact ⟨[], rfl, hall κ' hκ' ▸ h1⟩
  · rw [if_neg h, if_neg (by simpa using hne)]

theorem step_ne {lets : List (String × FLet)} {given avoid : List String} {ks : List (List GP)} (f : FE × Nat) (h : ks ≠ []) :
    expandStep lets given avoid ks f ≠ [] := by
  rcases expandStep_cases lets given avoid ks f with h' | ⟨bound, pre, new, hn, h'⟩
  · rw [h']; exact h
  · rw [h']
    obtain ⟨q, ts, d, zs, -, -, -, hne, -, rfl⟩ := needed_some hn
    obtain ⟨κ, hκ⟩ := List.exists_mem_of_ne_nil ks h
    obtain ⟨κ', hκ'⟩ := List.exists_mem_of_ne_nil d.guards hne
    refine List.ne_nil_of_mem (a := κ ++ κ'.filterMap (instGP pre (d.params.zip zs))) ?_
    simp only [both, List.mem_flatMap, List.mem_map]
    exact ⟨κ, hκ, _, ⟨κ', hκ', rfl⟩, rfl⟩

theorem steps_ne {lets : List (String × FLet)} {given avoid : List String} : ∀ (parts : List (FE × Nat)) {ks : List (List GP)},
    ks ≠ [] → parts.foldl (expandStep lets given avoid) ks ≠ []
  | [], _, h => h
  | f :: parts, _, h => steps_ne parts (step_ne f h)

section
variable {R : Rels V} {lets : List (String × FLet)} {params others : List String} {c : EClause}

theorem expand_meets (v : Vl M) : v ∈ clause M R {x | x ∈ params} (expand lets params others c) ↔
    Meets R ({x | x ∈ params} ∪ {x | x ∈ feVars c.filter}) ((split c.filter).zipIdx.foldl
      (expandStep lets (params ++ (split c.filter).flatMap (moved lets)) (params ++ others ++ feVars c.filter))
      (if c.patterns.isEmpty then [[]] else c.patterns)) v ∧ holds R v c.filter := by
  rw [clause_meets]
  have hne : (if c.patterns.isEmpty then [[]] else c.patterns) ≠ [] := by
    split
    · simp
    · rename_i h; simpa using h
  exact and_congr (meets_all_empty (steps_ne _ hne) v) Iff.rfl

theorem parts_vars (f : FE × Nat) (hf : f ∈ (split c.filter).zipIdx) :
    ∀ x ∈ feVars f.1, x ∈ ({x | x ∈ params} ∪ {x | x ∈ feVars c.filter} : Set String) :=
  fun x hx => .inr (split_vars c.filter f.1 (List.fst_mem_of_mem_zipIdx hf) x hx)

/-- **Each valuation of the clause extends to one of the expanded clause.** -/
theorem expand_up' (hL : LetsOk M R lets) {v : Vl M} (hv : v ∈ clause M R {x | x ∈ params} c) :
    ∃ w ∈ clause M R {x | x ∈ params} (expand lets params others c), Ext v w ∧
      ∀ x ∈ params ++ others ++ feVars c.filter, v x = w x := by
  obtain ⟨hs, hf⟩ := (clause_meets R _ c v).1 hv
  have hvX : ∀ x ∈ feVars c.filter, (v x).isSome := by
    obtain ⟨κ, -, -, hd⟩ := hs
    exact fun x hx => (Set.ext_iff.1 hd x).2 (.inl (.inr hx))
  obtain ⟨w, hvw, ha, hw⟩ := steps_up hL (given := params ++ (split c.filter).flatMap (moved lets))
    (avoid := params ++ others ++ feVars c.filter) (X := {x | x ∈ params} ∪ {x | x ∈ feVars c.filter})
    (fun x hx => by
      simp only [List.mem_append]
      exact hx.elim (fun h => .inl (.inl h)) .inr) (split c.filter).zipIdx _ v
    (fun f hf' => ⟨parts_vars f hf', split_holds c.filter hf f.1 (List.fst_mem_of_mem_zipIdx hf')⟩) hs
  exact ⟨w, (expand_meets w).2 ⟨hw, (holds_congr c.filter fun x hx => hvw.eq (hvX x hx)).1 hf⟩, hvw, ha⟩

theorem expand_up (hL : LetsOk M R lets) {v : Vl M} (hv : v ∈ clause M R {x | x ∈ params} c) :
    ∃ w ∈ clause M R {x | x ∈ params} (expand lets params others c), Ext v w := by
  obtain ⟨w, h1, h2, -⟩ := expand_up' (others := others) hL hv; exact ⟨w, h1, h2⟩

/-- **Each valuation of the expanded clause extends one of the clause**, with the same value, or none, for each other
    variable of the item. -/
theorem expand_down {w : Vl M} (hw : w ∈ clause M R {x | x ∈ params} (expand lets params others c)) :
    ∃ v ∈ clause M R {x | x ∈ params} c, Ext v w ∧ ∀ x ∈ params ++ others ++ feVars c.filter, v x = w x := by
  obtain ⟨hs, hf⟩ := (expand_meets w).1 hw
  obtain ⟨v, hvw, hv, ha⟩ := steps_down _ _ w (fun f hf' => parts_vars f hf') hs
  exact ⟨v, (clause_meets R _ c v).2 ⟨hv, (holds_congr c.filter fun x hx => ha x (List.mem_append.2 (.inr hx))).2 hf⟩, hvw, ha⟩

end

end EnfflashVerified.Gen.Ef.EfProof
