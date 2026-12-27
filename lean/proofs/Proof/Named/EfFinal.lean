/-
  **The approved `RunsEF`** (`runsEF`), from the theorem for any type of values (`EfGen.lean`): for the values of the compiler,
  the definitions of `Spec/EF.lean` are those of `trusted/Ef/EF.lean` and `trusted/Ef/RunsEF.lean`. Obligations have a type of their
  own in each (`Duty`); `du` takes one to the other.
-/
import Proof.Named.EfGen

namespace EnfflashVerified.Named.EfProof
open Paper Paper.Enforcer Efc.EF.Src Efc.EfLoad Aeneas Aeneas.Std enfflash_core

variable {M : Meaning}

mutual
theorem tm_gen : ∀ t : TE, Gen.Ef.tm M.gen t = tm M t
  | .var _ => rfl
  | .lit _ => rfl
  | .app f ts => by rw [Gen.Ef.tm, tm, tms_gen ts]
theorem tms_gen : ∀ ts : List TE, Gen.Ef.tms M.gen ts = tms M ts
  | [] => rfl
  | t :: ts => by rw [Gen.Ef.tms, tms, tm_gen t, tms_gen ts]
end

theorem value_gen (v : Vl M) (ts : List TE) : Gen.Ef.value (M := M.gen) v ts = value v ts := by
  unfold Gen.Ef.value value; rw [tms_gen]

theorem arg_gen : Gen.Ef.argTerm = argTerm := by funext a; cases a <;> rfl

theorem atomHolds_gen (R : Rels) (v : Vl M) (γ : GP) : Gen.Ef.atomHolds (M := M.gen) R v γ ↔ atomHolds R v γ := by
  cases γ with
  | event p zs => simp only [Gen.Ef.atomHolds, atomHolds, value_gen, arg_gen]
  | eqConst x d => exact Iff.rfl

theorem holds_gen (R : Rels) (v : Vl M) : ∀ φ : FE, Gen.Ef.holds (M := M.gen) R v φ ↔ holds R v φ
  | .bool _ => Iff.rfl
  | .lookup p ts => by simp only [Gen.Ef.holds, holds, value_gen]
  | .cmp s op t => by simp only [Gen.Ef.holds, holds, value_gen]; exact Iff.rfl
  | .and a b => and_congr (holds_gen R v a) (holds_gen R v b)
  | .or a b => or_congr (holds_gen R v a) (holds_gen R v b)
  | .not a => not_congr (holds_gen R v a)

theorem atomVars_gen (γ : GP) : Gen.Ef.atomVars M.gen γ = atomVars M γ := by
  cases γ with
  | event p zs => simp only [Gen.Ef.atomVars, atomVars, tms_gen, arg_gen]
  | eqConst x d => rfl

theorem filterVars_gen : ∀ φ : FE, Gen.Ef.filterVars M.gen φ = filterVars M φ
  | .bool _ => rfl
  | .lookup _ ts => by simp only [Gen.Ef.filterVars, filterVars, tms_gen]
  | .cmp s _ t => by simp only [Gen.Ef.filterVars, filterVars, tms_gen]
  | .and a b => by simp only [Gen.Ef.filterVars, filterVars, filterVars_gen a, filterVars_gen b]
  | .or a b => by simp only [Gen.Ef.filterVars, filterVars, filterVars_gen a, filterVars_gen b]
  | .not a => by simp only [Gen.Ef.filterVars, filterVars, filterVars_gen a]

theorem clause_gen (R : Rels) (xs : Set String) (c : EClause) : Gen.Ef.clause M.gen R xs c = clause M R xs c := by
  unfold Gen.Ef.clause clause
  simp only [atomHolds_gen, holds_gen, atomVars_gen, filterVars_gen]

theorem rows_gen (R : Rels) (cols : List (String × Efc.Ty)) (c : EClause) (f : Bool) : Gen.Ef.rows M.gen R cols c f = rows M R cols c f := by
  unfold Gen.Ef.rows rows
  simp only [clause_gen]

theorem active_gen (s : Set (ℕ × List V)) (τ : ℕ) (w : Option (ℕ × Option ℕ)) : Gen.Ef.active s τ w = active s τ w := rfl

theorem eval_gen (R : Rels) (T : Tables) (τ : ℕ) (d : SrcItem) : Gen.Ef.eval M.gen R T τ d = eval M R T τ d := by
  cases d with
  | table l => cases l <;> simp only [Gen.Ef.eval, eval, rows_gen, active_gen]
  | let_ => simp only [Gen.Ef.eval, eval, rows_gen]
  | agg => simp only [Gen.Ef.eval, eval, clause_gen, value_gen]
  | _ => rfl

/-- The same obligation. -/
def du (o : Gen.Ef.Duty M.gen) : Duty M := ⟨o.event, o.cause, o.validate, o.val, o.due⟩

theorem du_inj : Function.Injective (du (M := M)) := by
  rintro ⟨⟩ ⟨⟩ h; cases h; rfl

def acts (x : Gen.Ef.Acts M.gen) : Acts M := (du '' x.1, x.2)

theorem acts_inj : Function.Injective (acts (M := M)) := by
  intro x y h
  have h1 : du '' x.1 = du '' y.1 := congrArg Prod.fst h
  have h2 : (acts x).2 = (acts y).2 := congrArg Prod.snd h
  exact Prod.ext (du_inj.image_injective h1) h2

variable (P : List SrcItem)

theorem interp_gen (T : Tables) (τ : ℕ) (D : Set Fact) (x : Gen.Ef.Acts M.gen) : Gen.Ef.interp M.gen P T τ D x = interp M P T τ D (acts x) := by
  unfold Gen.Ef.interp interp
  simp only [eval_gen]
  exact congrArg (fun f => List.foldl f _ P) (funext fun R => funext fun d => by cases eval M R T τ d <;> rfl)

theorem update_gen (last : Bool) (T : Tables) (τ n : ℕ) (D : Set Fact) (x : Gen.Ef.Acts M.gen) (d : SrcItem) :
    acts (Gen.Ef.update M.gen P last T τ n D x d) = update M P last T τ n D (acts x) d := by
  cases d with
  | rule cause p ts delay next c φ =>
    have hl : ∀ k, acts (x.1 ∪ {o : Gen.Ef.Duty M.gen | ∃ v ∈ Gen.Ef.clause M.gen (Gen.Ef.interp M.gen P T τ D x) ∅ c, ∃ r,
          Gen.Ef.value (M := M.gen) v ts = some r ∧ o = ⟨(p, r), cause, φ, v, k⟩}, x.2) =
        ((acts x).1 ∪ {o | ∃ v ∈ clause M (interp M P T τ D (acts x)) ∅ c, ∃ r, value v ts = some r ∧ o = ⟨(p, r), cause, φ, v, k⟩}, (acts x).2) := by
      intro k
      unfold acts
      refine Prod.ext ?_ rfl
      simp only [Set.image_union, clause_gen, interp_gen, value_gen]
      congr 1
      ext o
      constructor
      · rintro ⟨_, ⟨v, hv, r, hr, rfl⟩, rfl⟩; exact ⟨v, hv, r, hr, rfl⟩
      · rintro ⟨v, hv, r, hr, rfl⟩; exact ⟨_, ⟨v, hv, r, hr, rfl⟩, rfl⟩
    have hn : acts (if cause then (x.1, x.2.1 ∪ {e | ∃ v ∈ Gen.Ef.clause M.gen (Gen.Ef.interp M.gen P T τ D x) ∅ c, ∃ r,
            Gen.Ef.value (M := M.gen) v ts = some r ∧ e = (p, r)}, x.2.2)
          else (x.1, x.2.1, x.2.2 ∪ {e | ∃ v ∈ Gen.Ef.clause M.gen (Gen.Ef.interp M.gen P T τ D x) ∅ c, ∃ r,
            Gen.Ef.value (M := M.gen) v ts = some r ∧ e = (p, r)})) =
        if cause then ((acts x).1, (acts x).2.1 ∪ {e | ∃ v ∈ clause M (interp M P T τ D (acts x)) ∅ c, ∃ r, value v ts = some r ∧ e = (p, r)}, (acts x).2.2)
          else ((acts x).1, (acts x).2.1, (acts x).2.2 ∪ {e | ∃ v ∈ clause M (interp M P T τ D (acts x)) ∅ c, ∃ r, value v ts = some r ∧ e = (p, r)}) := by
      simp only [clause_gen, interp_gen, value_gen]
      cases cause <;> rfl
    cases delay with
    | some N =>
      simp only [Gen.Ef.update, update]
      split
      · exact hn
      · exact hl _
    | none =>
      cases next with
      | some N => exact hl _
      | none => exact hn
  | _ => rfl

theorem sections_gen : ∀ ds : List SrcItem, Gen.Ef.sections ds = sections ds
  | [] => by rw [Gen.Ef.sections, sections]
  | d :: ds => by
    cases d with
    | sec fix =>
      simp only [Gen.Ef.sections, sections, sections_gen ds]
      exact congrArg (fun f => (fix, ds.takeWhile f) :: sections ds) (funext fun x => by cases x <;> rfl)
    | _ => simp only [Gen.Ef.sections, sections, sections_gen ds]

theorem iterate_map {α β : Type} {f : α → α} {g : β → β} {h : α → β} (hc : ∀ x, h (f x) = g (h x)) (x : α) : ∀ k, h (f^[k] x) = g^[k] (h x)
  | 0 => rfl
  | k + 1 => by rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hc, iterate_map hc x k]

theorem untilSame_map {α β : Type} {f : α → α} {g : β → β} {h : α → β} (hi : Function.Injective h) (hc : ∀ x, h (f x) = g (h x)) (x : α) :
    (Gen.Ef.untilSame f x).map h = untilSame g (h x) := by
  classical
  have e : ∀ k, f^[k + 1] x = f^[k] x ↔ g^[k + 1] (h x) = g^[k] (h x) := fun k => by
    rw [← iterate_map hc, ← iterate_map hc]; exact hi.eq_iff.symm
  unfold Gen.Ef.untilSame untilSame
  by_cases hk : ∃ k, f^[k + 1] x = f^[k] x
  · have hk' : ∃ k, g^[k + 1] (h x) = g^[k] (h x) := hk.imp fun k => (e k).1
    rw [dif_pos hk, dif_pos hk', Option.map_some, iterate_map hc]
    have : Nat.find hk = Nat.find hk' := Nat.find_congr' (e _)
    rw [this]
  · have hk' : ¬ ∃ k, g^[k + 1] (h x) = g^[k] (h x) := fun h' => hk (h'.imp fun k => (e k).2)
    rw [dif_neg hk, dif_neg hk']; rfl

theorem store_gen (T : Tables) (τ : ℕ) (D : Set Fact) (x : Gen.Ef.Acts M.gen) : Gen.Ef.store M.gen P T τ D x = store M P T τ D (acts x) := by
  unfold Gen.Ef.store store
  simp only [interp_gen, rows_gen]
  with_unfolding_all rfl

def est (s : Gen.Ef.EState M.gen) : EState M := (s.1, du '' s.2)

theorem valid_gen (s : Gen.Ef.EState M.gen) (τ : ℕ) (k : ℕ ⊕ ℕ) : du '' Gen.Ef.valid M.gen P s τ k = valid M P (est s) τ k := by
  unfold Gen.Ef.valid valid
  ext o
  constructor
  · rintro ⟨o, ⟨h1, h2, h3⟩, rfl⟩
    refine ⟨⟨o, h1, rfl⟩, h2, fun u hu hd => (holds_gen _ u _).1 (h3 u hu ?_)⟩
    rw [filterVars_gen]; exact hd
  · rintro ⟨⟨o, h1, rfl⟩, h2, h3⟩
    refine ⟨o, ⟨h1, h2, fun u hu hd => (holds_gen _ u _).2 (h3 u hu ?_)⟩, rfl⟩
    rw [filterVars_gen] at hd; exact hd

theorem foldlM_map {α β γ : Type} {h : α → β} {f : α → γ → Option α} {g : β → γ → Option β} (hc : ∀ x c, (f x c).map h = g (h x) c) :
    ∀ (cs : List γ) (x : α), (cs.foldlM f x).map h = cs.foldlM g (h x)
  | [], x => rfl
  | c :: cs, x => by
    simp only [List.foldlM_cons, Option.bind_eq_bind, ← hc x c]
    cases f x c with
    | none => rfl
    | some y => exact foldlM_map hc cs y

theorem foldl_map' {α β γ : Type} {h : α → β} {f : α → γ → α} {g : β → γ → β} (hc : ∀ x c, h (f x c) = g (h x) c) :
    ∀ (cs : List γ) (x : α), h (cs.foldl f x) = cs.foldl g (h x)
  | [], _ => rfl
  | c :: cs, x => by rw [List.foldl_cons, List.foldl_cons, foldl_map' hc cs, hc]

theorem saturate_gen (last : Bool) (s : Gen.Ef.EState M.gen) (n τ : ℕ) (D : Set Fact) (O : Set (Gen.Ef.Duty M.gen)) :
    (Gen.Ef.saturate M.gen P last s n τ D O).map (fun x => (est x.1, x.2)) = saturate M P last (est s) n τ D (du '' O) := by
  unfold Gen.Ef.saturate saturate
  dsimp only
  have hs : acts (M := M) (s.2, {e | ∃ o ∈ O, o.cause = true ∧ o.event = e}, {e | ∃ o ∈ O, o.cause = false ∧ o.event = e}) =
      ((est s).2, {e | ∃ o ∈ du '' O, o.cause = true ∧ o.event = e}, {e | ∃ o ∈ du '' O, o.cause = false ∧ o.event = e}) := by
    have h : ∀ b, ({e | ∃ o ∈ O, o.cause = b ∧ o.event = e} : Set Fact) = {e | ∃ o ∈ du '' O, o.cause = b ∧ o.event = e} := fun b => by
      ext e; constructor
      · rintro ⟨o, ho, h⟩; exact ⟨_, ⟨o, ho, rfl⟩, h⟩
      · rintro ⟨_, ⟨o, ho, rfl⟩, h⟩; exact ⟨o, ho, h⟩
    unfold acts est
    exact Prod.ext rfl (Prod.ext (h true) (h false))
  rw [← hs, sections_gen, Option.map_map]
  have key := foldlM_map (h := acts (M := M))
    (f := fun x ((fix, rs) : Bool × List SrcItem) =>
      let pass := fun x => rs.foldl (Gen.Ef.update M.gen P last s.1 τ n (D ∪ {("_tp", [Vals.of (.int n)])})) x
      if fix then Gen.Ef.untilSame pass x else some (pass x))
    (g := fun x ((fix, rs) : Bool × List SrcItem) =>
      let pass := fun x => rs.foldl (update M P last (est s).1 τ n (D ∪ {("_tp", [.int n])})) x
      if fix then untilSame pass x else some (pass x)) (by
    rintro x ⟨fix, rs⟩
    have hp : ∀ x, acts (rs.foldl (Gen.Ef.update M.gen P last s.1 τ n (D ∪ {("_tp", [Vals.of (.int n)])})) x) =
        rs.foldl (update M P last (est s).1 τ n (D ∪ {("_tp", [.int n])})) (acts x) :=
      foldl_map' (fun x c => update_gen P last _ τ n _ x c) rs
    cases fix with
    | true => exact untilSame_map acts_inj hp x
    | false => exact congrArg some (hp x)) (sections P)
    (s.2, {e | ∃ o ∈ O, o.cause = true ∧ o.event = e}, {e | ∃ o ∈ O, o.cause = false ∧ o.event = e})
  refine Eq.trans ?_ (congrArg (Option.map _) key)
  rw [Option.map_map]
  refine congrArg (fun f => Option.map f _) (funext fun x => ?_)
  simp only [Function.comp_apply, est, store_gen]; rfl

theorem mu_gen (s : Gen.Ef.EState M.gen) (n τ : ℕ) (D : Set Fact) :
    (Gen.Ef.mu M.gen P s n τ D).map (fun x => (est x.1, x.2)) = mu M P (est s) n τ D := by
  unfold Gen.Ef.mu mu; rw [saturate_gen, valid_gen]

theorem nu_gen (s : Gen.Ef.EState M.gen) (n τ : ℕ) : (Gen.Ef.nu M.gen P s n τ).map (fun x => (est x.1, x.2)) = nu M P (est s) n τ := by
  classical
  unfold Gen.Ef.nu nu
  dsimp only
  rw [← valid_gen, ← valid_gen, ← Set.image_union]
  by_cases h : Gen.Ef.valid M.gen P s τ (.inl τ) ∪ Gen.Ef.valid M.gen P s τ (.inr n) = ∅
  · rw [if_pos h, if_pos (by rw [h, Set.image_empty])]; rfl
  · rw [if_neg h, if_neg (by rwa [Set.image_eq_empty]), ← saturate_gen, Option.map_map, Option.map_map]; rfl

/-! ## Algorithm 1 -/

section
variable (M) (E : Finset (String × ℕ)) (s : Source)

theorem mu_run (st : Option (Gen.Ef.EState M.gen)) (σ : Trace (voc M E).toSignature) (τ : ℕ) (D : DB (voc M E).toSignature) :
    (efEnforcer M E s).μ (st.map est) σ τ D = (((Gen.Ef.efEnforcer M.gen E s).μ st σ τ D).1.map est, ((Gen.Ef.efEnforcer M.gen E s).μ st σ τ D).2) := by
  cases st with
  | none => rfl
  | some st =>
    simp only [efEnforcer, Gen.Ef.efEnforcer, Option.map_some, Option.bind_some]
    rw [← mu_gen]
    cases Gen.Ef.mu M.gen s.items st σ.len τ ((fun ev => (ev.e.1.1, ev.args)) '' D) <;> rfl

theorem nu_run (st : Option (Gen.Ef.EState M.gen)) (σ : Trace (voc M E).toSignature) (τ : ℕ) :
    (efEnforcer M E s).ν (st.map est) σ τ = (((Gen.Ef.efEnforcer M.gen E s).ν st σ τ).1.map est, ((Gen.Ef.efEnforcer M.gen E s).ν st σ τ).2) := by
  cases st with
  | none => rfl
  | some st =>
    simp only [efEnforcer, Gen.Ef.efEnforcer, Option.map_some, Option.bind_some]
    rw [← nu_gen]
    cases Gen.Ef.nu M.gen s.items st σ.len τ <;> rfl

theorem pro_run : ∀ (ts : List ℕ) (st : Option (Gen.Ef.EState M.gen)) (σ : Trace (voc M E).toSignature),
    (efEnforcer M E s).proLoop ts (st.map est, σ) = ((Gen.Ef.efEnforcer M.gen E s).proLoop ts (st, σ)).map fun x => (x.1.map est, x.2)
  | [], _, _ => rfl
  | t :: ts, st, σ => by
    have h := nu_run M E s st σ t
    rcases hn : (Gen.Ef.efEnforcer M.gen E s).ν st σ t with ⟨st', _ | C⟩
    · rw [hn] at h
      rw [Gen.Ef.EfProof.pro_none hn, Gen.Ef.EfProof.pro_none h, pro_run ts st' σ]
    · rw [hn] at h
      rw [Gen.Ef.EfProof.pro_some hn, Gen.Ef.EfProof.pro_some h, Option.map_bind]
      exact congrArg (Option.bind _) (funext fun σ' => pro_run ts st' σ')

theorem run_run (ρ : Trace (voc M E).toSignature) : ∀ k,
    (efEnforcer M E s).run ρ k = ((Gen.Ef.efEnforcer M.gen E s).run ρ k).map fun x => (x.1.map est, x.2)
  | 0 => by
    show some (some _, _) = some (some _, _)
    simp only [est, Set.image_empty]
  | k + 1 => by
    rw [Enforcer.run, Enforcer.run, run_run ρ k]
    cases (Gen.Ef.efEnforcer M.gen E s).run ρ k with
    | none => rfl
    | some x =>
      obtain ⟨st, σ⟩ := x
      have h := mu_run M E s st σ (ρ.τ k) (ρ.D k)
      rcases hn : (Gen.Ef.efEnforcer M.gen E s).μ st σ (ρ.τ k) (ρ.D k) with ⟨st', C, S⟩
      rw [hn] at h
      show (efEnforcer M E s).iter ρ k (st.map est, σ) = ((Gen.Ef.efEnforcer M.gen E s).iter ρ k (st, σ)).map _
      rw [Gen.Ef.EfProof.iter_mu hn, Gen.Ef.EfProof.iter_mu h, Option.map_bind]
      exact congrArg (Option.bind _) (funext fun σ' => pro_run M E s _ st' σ')

end

/-- **The tool runs `.ef` programs as Algorithms 1 and 2 say.** -/
theorem runsEF : RunsEF := by
  intro s c hl
  obtain ⟨l, -, hchk⟩ := id hl
  obtain ⟨rfl, -, hck1, hck2, hck3, -, hck5⟩ := Gen.checked_ok hchk
  obtain ⟨v, t, hv, ht, hsame⟩ := Gen.Bytes.load_tables hck1 hck2 hck3 rfl hck5
  refine ⟨⟨v, t, hv, ht, hsame⟩, fun M hM hf => ?_⟩
  obtain ⟨E, hE, num, hnum, h⟩ := Gen.Ef.EfProof.runsEF_gen (V := V) s _ hl M.gen (meaning_gen hM) (consts_gen hf)
  refine ⟨E, hE, num, hnum, fun H hB inp hinp => ?_⟩
  obtain ⟨ρ, h1, σ', h2, h3⟩ := h H.gen (behaves_gen hB) (host_gen hf H) (genLog inp) hinp
  refine ⟨ρ, h1, σ', fun k => ?_, runs_gen h3⟩
  obtain ⟨st, l, σ, h4, h5⟩ := h2 k
  exact ⟨est st, l, σ, by rw [run_run, h4]; rfl, h5⟩

end EnfflashVerified.Named.EfProof
