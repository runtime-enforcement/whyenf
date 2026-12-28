import Proof.New.Choose
import Proof.New.Pull
import Efc.Cover

/-! # A policy where no condition needs all values of a variable implies the old one (`cover_holds`) -/
namespace EnfflashVerified.Cover
open Draft.Formula Efc.Pol EnfflashVerified.Sharpen EnfflashVerified.Choose
variable {M : Meaning} {y : String}

/-! ## `EXISTS y. φ` -/

/-- The three ways to a result of `far`: no `y`, a guard, or part by part. -/
theorem far_ways {φ φ₀ : MFOTL} {gs} {P : Prop} (h : far y φ = some (φ₀, gs))
    (h1 : y ∉ fvL φ → aggOk φ = true → φ₀ = φ → gs = [] → P) (h2 : φ₀ = ff → gs = [φ] → P)
    (h3 : (match (generalizing := false) φ with
      | .note h φ => (far y φ).map fun (φ, gs) => (.note h φ, gs)
      | .neg φ => (far y φ).map fun (φ, gs) => (.neg φ, gs)
      | .and φ ψ => (far y φ).bind fun (φ, gs) => (far y ψ).map fun (ψ, ks) => (.and φ ψ, gs ++ ks)
      | .ex z φ => if z = y then none else (far y φ).map fun (φ, gs) => (.ex z φ, gs.map fun g => .note (words ["ex"]) (.ex z g))
      | .prev I φ => (far y φ).map fun (φ, gs) => (.prev I φ, gs.map (Efc.Pol.prev ⟨0, none⟩))
      | .since I φ ψ => (far y φ).bind fun (φ, gs) => (far y ψ).map fun (ψ, ks) =>
          (.since I φ ψ, (gs ++ ks).map (Efc.Pol.once ⟨0, I.hi⟩))
      | _ => none : Option (MFOTL × List MFOTL)) = some (φ₀, gs) → P) : P := by
  unfold far at h
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, List.contains_iff_mem] at hc
    cases h; exact h1 hc.1 hc.2 rfl rfl
  · split at h
    · cases h; exact h2 rfl rfl
    · exact h3 h

theorem free_ff : y ∉ fvL ff ∧ aggOk ff = true := ⟨by simp [ff, bot, fvL], by simp [ff, bot, aggOk]⟩

/-- `y` is not free in `φ₀`. -/
theorem free_far : ∀ {φ φ₀ : MFOTL} {gs}, far y φ = some (φ₀, gs) → y ∉ fvL φ₀ ∧ aggOk φ₀ = true := by
  intro φ
  induction φ with
  | top | pred | eq | next | «until» | letin | agg =>
    intro φ₀ gs h
    exact far_ways h (fun a b e _ => e ▸ ⟨a, b⟩) (fun e _ => e ▸ free_ff) (fun h => by cases h)
  | neg φ ih | note _ φ ih | prev _ φ ih =>
    intro φ₀ gs h
    refine far_ways h (fun a b e _ => e ▸ ⟨a, b⟩) (fun e _ => e ▸ free_ff) fun h => ?_
    obtain ⟨⟨χ, ks⟩, h1, h2⟩ := Option.map_eq_some_iff.1 h
    cases h2; have := ih h1; exact this
  | ex z φ ih =>
    intro φ₀ gs h
    refine far_ways h (fun a b e _ => e ▸ ⟨a, b⟩) (fun e _ => e ▸ free_ff) fun h => ?_
    dsimp only at h
    split at h
    · cases h
    · obtain ⟨⟨χ, ks⟩, h1, h2⟩ := Option.map_eq_some_iff.1 h
      cases h2; exact ⟨fun hy => (ih h1).1 (List.mem_filter.1 hy).1, (ih h1).2⟩
  | and φ ψ ih1 ih2 | since _ φ ψ ih1 ih2 =>
    intro φ₀ gs h
    refine far_ways h (fun a b e _ => e ▸ ⟨a, b⟩) (fun e _ => e ▸ free_ff) fun h => ?_
    obtain ⟨⟨χ, ks⟩, h1, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨⟨ω, ls⟩, h2, h3⟩ := Option.map_eq_some_iff.1 h
    cases h3
    exact ⟨by simp only [fvL, List.mem_append, not_or]; exact ⟨(ih1 h1).1, (ih2 h2).1⟩,
      by simp only [aggOk, Bool.and_eq_true]; exact ⟨(ih1 h1).2, (ih2 h2).2⟩⟩

/-- Where no guard holds, `φ` and `φ₀` are the same. -/
theorem far_sat : ∀ {φ φ₀ : MFOTL} {gs}, far y φ = some (φ₀, gs) → ∀ {σ v i}, (∀ g ∈ gs, ¬ g.On M σ v i) →
    (φ₀.On M σ v i ↔ φ.On M σ v i) := by
  have leaf : ∀ {φ φ₀ : MFOTL} {gs}, φ₀ = ff → gs = [φ] → ∀ {σ v i}, (∀ g ∈ gs, ¬ g.On M σ v i) →
      (φ₀.On M σ v i ↔ φ.On M σ v i) := by
    rintro φ _ _ rfl rfl σ v i hg
    exact Simple.ff_sat.trans (iff_of_false id (hg φ (by simp)))
  intro φ
  induction φ with
  | top | pred | eq | next | «until» | letin | agg =>
    intro φ₀ gs h σ v i
    exact far_ways h (fun _ _ e _ => e ▸ fun _ => Iff.rfl) (fun a b => leaf a b) (fun h => by cases h)
  | neg φ ih =>
    intro φ₀ gs h σ v i
    refine far_ways h (fun _ _ e _ => e ▸ fun _ => Iff.rfl) (fun a b => leaf a b) fun h => ?_
    obtain ⟨⟨χ, ks⟩, h1, h2⟩ := Option.map_eq_some_iff.1 h
    cases h2; exact fun hg => not_congr (ih h1 hg)
  | note _ φ ih =>
    intro φ₀ gs h σ v i
    refine far_ways h (fun _ _ e _ => e ▸ fun _ => Iff.rfl) (fun a b => leaf a b) fun h => ?_
    obtain ⟨⟨χ, ks⟩, h1, h2⟩ := Option.map_eq_some_iff.1 h
    cases h2; exact fun hg => ih h1 hg
  | prev I φ ih =>
    intro φ₀ gs h σ v i
    refine far_ways h (fun _ _ e _ => e ▸ fun _ => Iff.rfl) (fun a b => leaf a b) fun h => ?_
    obtain ⟨⟨χ, ks⟩, h1, h2⟩ := Option.map_eq_some_iff.1 h
    cases h2
    intro hg
    by_cases hi : i > 0
    · have := ih h1 (σ := σ) (v := v) (i := i - 1) fun g hgs hn => hg _ (List.mem_map_of_mem hgs) (by
        simp only [Efc.Pol.prev, ops]
        exact ⟨hi, hn, Nat.zero_le _, by simp⟩)
      simp only [ops, this]
    · simp only [ops, hi, false_and]
  | ex z φ ih =>
    intro φ₀ gs h σ v i
    refine far_ways h (fun _ _ e _ => e ▸ fun _ => Iff.rfl) (fun a b => leaf a b) fun h => ?_
    dsimp only at h
    split at h
    · cases h
    · obtain ⟨⟨χ, ks⟩, h1, h2⟩ := Option.map_eq_some_iff.1 h
      cases h2
      exact fun hg => exists_congr fun d => ih h1 fun g hgs hn => hg _ (List.mem_map_of_mem hgs) ⟨d, hn⟩
  | and φ ψ ih1 ih2 =>
    intro φ₀ gs h σ v i
    refine far_ways h (fun _ _ e _ => e ▸ fun _ => Iff.rfl) (fun a b => leaf a b) fun h => ?_
    obtain ⟨⟨χ, ks⟩, h1, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨⟨ω, ls⟩, h2, h3⟩ := Option.map_eq_some_iff.1 h
    cases h3
    exact fun hg => and_congr (ih1 h1 fun g h => hg g (List.mem_append_left _ h)) (ih2 h2 fun g h => hg g (List.mem_append_right _ h))
  | since I φ ψ ih1 ih2 =>
    intro φ₀ gs h σ v i
    refine far_ways h (fun _ _ e _ => e ▸ fun _ => Iff.rfl) (fun a b => leaf a b) fun h => ?_
    obtain ⟨⟨χ, ks⟩, h1, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨⟨ω, ls⟩, h2, h3⟩ := Option.map_eq_some_iff.1 h
    cases h3
    intro hg
    have no : ∀ g ∈ ks ++ ls, ∀ j ≤ i, σ.τ i - σ.τ j ∈ I → ∀ k, j ≤ k → k ≤ i → ¬ g.On M σ v k := by
      intro g hgs j hj hI k hk hki hn
      refine hg _ (List.mem_map_of_mem hgs) ?_
      have := σ.mono hk
      simp only [Efc.Pol.once, Draft.Formula.once, ops]
      exact ⟨k, hki, ⟨Nat.zero_le _, fun b hb => (Nat.sub_le_sub_left this _).trans (hI.2 b hb)⟩, hn, fun _ _ _ => trivial⟩
    simp only [ops]
    refine exists_congr fun j => and_congr_right fun hj => and_congr_right fun hI => ?_
    refine and_congr (ih2 h2 fun g h => no g (List.mem_append_right _ h) j hj hI j le_rfl hj) ?_
    exact forall_congr' fun k => forall_congr' fun hk => forall_congr' fun hki =>
      ih1 h1 fun g h => no g (List.mem_append_left _ h) j hj hI k hk.le hki

theorem weak_cases {φ φ₀ χ : MFOTL} {gs} (h1 : far y φ = some (φ₀, gs)) (h : weak y φ = some χ) {σ v i} :
    χ.On M σ v i ↔ φ₀.On M σ v i ∨ ∃ d, (∃ g ∈ gs, g.On M σ (Function.update v y d) i) ∧ φ.On M σ (Function.update v y d) i := by
  unfold weak at h
  rw [h1] at h
  simp only [Option.bind_some] at h
  split at h
  · rename_i hg
    cases h
    have : gs = [] := by simpa using hg
    simp [this]
  split at h
  · cases h
  · cases h
    rw [Simple.join_sat]
    simp only [Simple.Junct, Bool.false_eq_true, if_false, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]
    refine or_congr Iff.rfl (exists_congr fun d => ?_)
    refine Simple.join_sat.trans ?_
    simp only [Simple.Junct, if_true, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    refine and_congr (Simple.join_sat.trans ?_) Iff.rfl
    simp only [Simple.Junct, Bool.false_eq_true, if_false, List.mem_eraseDups]
    exact Iff.rfl

theorem far_at {φ φ₀ : MFOTL} {gs} (h1 : far y φ = some (φ₀, gs)) {σ v i d} :
    φ₀.On M σ (Function.update v y d) i ↔ φ₀.On M σ v i := by
  obtain ⟨h, ha⟩ := free_far h1
  have e : ∀ z ∈ fvL φ₀, Function.update v y d z = v z := fun z hz => Function.update_of_ne (by rintro rfl; exact h hz) _ _
  exact ⟨sat_fvL ha e, sat_fvL ha fun z hz => (e z hz).symm⟩

/-- `EXISTS y. φ` implies the new formula, on every trace. -/
theorem weak_dir {φ χ : MFOTL} (h : weak y φ = some χ) : Dir M false χ (.ex y φ) := by
  obtain ⟨⟨φ₀, gs⟩, h1, -⟩ := Option.bind_eq_some_iff.1 h
  rintro σ v i ⟨d, hd⟩
  rw [weak_cases h1 h]
  by_cases hg : ∃ g ∈ gs, g.On M σ (Function.update v y d) i
  · exact .inr ⟨d, hg, hd⟩
  · exact .inl ((far_at h1).1 ((far_sat h1 fun g h hn => hg ⟨g, h, hn⟩).2 hd))

/-- **When the two mean the same**: some value `d` of `y` is in no guard at this time-point. -/
theorem weak_iff {φ φ₀ χ : MFOTL} {gs} (h1 : far y φ = some (φ₀, gs)) (h : weak y φ = some χ) {σ v i}
    (hd : ∃ d, ∀ g ∈ gs, ¬ g.On M σ (Function.update v y d) i) : χ.On M σ v i ↔ (Draft.Formula.ex y φ : MFOTL).On M σ v i := by
  refine ⟨fun g => ?_, weak_dir h σ v i⟩
  rcases (weak_cases h1 h).1 g with g | ⟨d, -, g⟩
  · obtain ⟨d, hd⟩ := hd
    exact ⟨d, (far_sat h1 hd).1 ((far_at h1).2 g)⟩
  · exact ⟨d, g⟩

/-! ## The lets -/

/-- `v` with the values `ds` for `xs`. -/
def upd (v : String → Value) : List String → List Value → String → Value
  | x :: xs, d :: ds => Function.update (upd v xs ds) x d
  | _, _ => v

theorem upd_other {v z} : ∀ {xs : List String} {ds : List Value}, z ∉ xs → upd v xs ds z = v z
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | x :: xs, d :: ds, h => by
      rw [List.mem_cons, not_or] at h
      rw [upd, Function.update_of_ne h.1, upd_other h.2]

theorem upd_map {v} : ∀ {xs : List String} {ds : List Value}, xs.Nodup → xs.length = ds.length → xs.map (upd v xs ds) = ds
  | [], [], _, _ => rfl
  | [], _ :: _, _, h => by cases h
  | _ :: _, [], _, h => by cases h
  | x :: xs, d :: ds, h, hl => by
      rw [List.nodup_cons] at h
      have : xs.map (upd v (x :: xs) (d :: ds)) = xs.map (upd v xs ds) := List.map_congr_left fun z hz => by
        rw [upd, Function.update_of_ne (by rintro rfl; exact h.1 hz)]
      rw [List.map_cons, this, upd_map h.2 (by simpa using hl), upd, Function.update_self]

theorem args_sat : ∀ {xs : List String} {ts : List Term} {φ χ : MFOTL}, args xs ts φ = some χ → (∀ x ∈ xs, x ∉ Term.varsLs ts) → xs.length = ts.length ∧
    ∀ {σ v i}, χ.On M σ v i ↔ φ.On M σ (upd v xs (ts.map (Draft.Term.value M v))) i
  | [], [], _, _, h, _ => by cases h; exact ⟨rfl, Iff.rfl⟩
  | [], _ :: _, _, _, h, _ => by cases h
  | _ :: _, [], _, _, h, _ => by cases h
  | x :: xs, t :: ts, φ, χ, h, hv => by
      obtain ⟨ω, h1, h2⟩ := Option.bind_eq_some_iff.1 h
      have hv' : ∀ z ∈ xs, z ∉ Term.varsL t ∧ z ∉ Term.varsLs ts := fun z hz => by
        have := hv z (List.mem_cons_of_mem _ hz)
        rwa [Term.varsLs, List.mem_append, not_or] at this
      obtain ⟨hl, h3⟩ := args_sat h2 fun z hz => (hv' z hz).2
      refine ⟨by simp [hl], fun {σ v i} => h3.trans ((sub_sat h1).trans ?_)⟩
      have : t.value M (upd v xs (ts.map (Draft.Term.value M v))) = t.value M v :=
        eval_fv t fun z hz => upd_other fun h => (hv' z h).1 hz
      rw [this, List.map_cons, upd]

theorem vars_map (ys : List String) : Term.varsLs (ys.map .var) = ys := by
  induction ys with
  | nil => rfl
  | cons y ys ih => simp [Term.varsLs, Term.varsL, ih]

/-- What `copied` checks of the body. -/
structure Closed (b : Body) : Prop where
  nodup : b.xs.Nodup
  frees : ∀ z ∈ fvL b.φ, z ∈ b.xs
  agg : aggOk b.φ = true

theorem at_sat {b : Body} {ts : List Term} {χ : MFOTL} (hb : Closed b) (h : b.at ts = some χ) {σ v i} :
    χ.On M σ v i ↔ ∃ v', ts.map (Draft.Term.value M v) = b.xs.map v' ∧ b.φ.On M σ v' i := by
  unfold Body.at at h
  dsimp only at h
  split at h
  swap
  · cases h
  rename_i hc
  simp only [Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, List.contains_iff_mem, decide_eq_true_eq] at hc
  obtain ⟨hy, hn⟩ := hc
  obtain ⟨ω, h1, h2⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨l1, s1⟩ := args_sat (M := M) h1 fun x hx => by rw [vars_map]; exact fun g => (hy x g).1 hx
  obtain ⟨l2, s2⟩ := args_sat (M := M) h2 fun y hz => (hy y hz).2
  rw [List.length_map] at l1
  rw [s2, s1, Pull.uniq_sat]
  generalize hw : upd v _ (ts.map (Draft.Term.value M v)) = w
  have e1 : (newVars (b.xs ++ varsAll (uniq (b.xs ++ Term.varsLs ts) b.φ).1 ++ Term.varsLs ts) b.xs).map w = ts.map (Draft.Term.value M v) := by
    rw [← hw]; exact upd_map hn (by rw [List.length_map]; exact l2)
  rw [List.map_map]
  have e2 : (Draft.Term.value M w ∘ Draft.Term.var) = w := funext fun _ => by simp [ops]
  rw [e2, e1]
  have e3 : b.xs.map (upd w b.xs (ts.map (Draft.Term.value M v))) = ts.map (Draft.Term.value M v) :=
    upd_map hb.nodup (by rw [List.length_map, l1, l2])
  refine ⟨fun g => ⟨_, e3.symm, g⟩, fun ⟨v', h1, h2⟩ => sat_fvL hb.agg (fun z hz => ?_) h2⟩
  exact (List.map_inj_left.1 (h1.symm.trans e3.symm) z (hb.frees z hz))

/-- `σ` has the events of the lets `Δ`, and none with a name that is not in `Γ`. -/
structure Scope (M : Meaning) (Γ : List String) (Δ : List Body) (σ : Read) : Prop where
  names : ∀ q ∉ Γ, okName q = true → ∀ a j, (q, a) ∉ σ.D j
  closed : ∀ b ∈ Δ, Closed b
  lets : ∀ b ∈ Δ, ∀ a j, (b.nm, a) ∈ σ.D j ↔ ∃ v', a = b.xs.map v' ∧ b.φ.On M σ v' j

theorem use_sat {Γ Δ σ e ts χ} (hs : Scope M Γ Δ σ) (h : use Δ e ts = some χ) {v i} :
    χ.On M σ v i ↔ (Draft.Formula.pred e ts : MFOTL).On M σ v i := by
  obtain ⟨b, hb, h1⟩ := Option.bind_eq_some_iff.1 h
  have he : b.nm = e := by simpa using List.find?_some hb
  have hm := List.mem_of_find?_eq_some hb
  rw [at_sat (hs.closed b hm) h1, ← hs.lets b hm, he]
  exact Iff.rfl

theorem copy_sat : ∀ {φ : MFOTL} {Γ Δ σ}, Scope M Γ Δ σ → ∀ {v i}, (copy Γ Δ φ).On M σ v i ↔ φ.On M σ v i
  | .top, _, _, _, _, _, _ | .eq _ _, _, _, _, _, _, _ | .agg _ _ _ _ _, _, _, _, _, _, _ => Iff.rfl
  | .pred e ts, Γ, Δ, σ, hs, v, i => by
      unfold copy
      rcases h : use Δ e ts with _ | χ
      · exact Iff.rfl
      · exact use_sat hs h
  | .neg φ, _, _, _, hs, _, _ => not_congr (copy_sat (φ := φ) hs)
  | .note _ φ, Γ, Δ, _, hs, _, _ => by
      unfold copy
      split
      · rename_i e ts
        rcases h : use Δ e ts with _ | χ
        · exact Iff.rfl
        · exact use_sat hs h
      · exact copy_sat (φ := φ) hs
  | .ex _ φ, _, _, _, hs, _, _ => exists_congr fun _ => copy_sat (φ := φ) hs
  | .prev _ φ, _, _, _, hs, _, _ | .next _ φ, _, _, _, hs, _, _ => by simp only [copy, ops, copy_sat (φ := φ) hs]
  | .and φ ψ, _, _, _, hs, _, _ => and_congr (copy_sat (φ := φ) hs) (copy_sat (φ := ψ) hs)
  | .since _ φ ψ, _, _, _, hs, _, _ | .«until» _ φ ψ, _, _, _, hs, _, _ => by
      simp only [copy, ops, copy_sat (φ := φ) hs, copy_sat (φ := ψ) hs]
  | .letin e xs φ ψ, Γ, Δ, σ, hs, v, i => by
      have h1 : ∀ w j, (copy Γ Δ φ).On M σ w j ↔ φ.On M σ w j := fun _ _ => copy_sat (φ := φ) hs
      unfold copy; dsimp only
      generalize copy Γ Δ φ = φ' at h1 ⊢
      have old : ∀ b ∈ Δ.filter fun b => b.nm != e && !(Efc.Pol.names b.φ).contains e, Closed b ∧
          ∀ a j, (b.nm, a) ∈ (ext M σ e xs φ' σ).D j ↔ ∃ v', a = b.xs.map v' ∧ b.φ.On M (ext M σ e xs φ' σ) v' j := by
        intro b hb
        simp only [List.mem_filter, Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true', ← Bool.not_eq_true, List.contains_iff_mem] at hb
        refine ⟨hs.closed b hb.1, fun a j => ?_⟩
        rw [mem_ext, or_iff_left fun h => hb.2.1 h.1, hs.lets b hb.1]
        refine exists_congr fun v' => and_congr_right fun _ => uses_sat (P := {q | q ∈ Efc.Pol.names b.φ}) (fun _ h => h) (by rfl) (fun q hq a k => ?_) _ _
        rw [mem_ext, or_iff_left (fun h : q = e ∧ _ => hb.2.2 (h.1 ▸ hq))]
      have new : Scope M (e :: Γ) (if copied Γ e xs φ' then ⟨e, xs, φ'⟩ :: Δ.filter fun b => b.nm != e && !(Efc.Pol.names b.φ).contains e
          else Δ.filter fun b => b.nm != e && !(Efc.Pol.names b.φ).contains e) (ext M σ e xs φ' σ) := by
        have hn : ∀ q ∉ e :: Γ, okName q = true → ∀ a j, (q, a) ∉ (ext M σ e xs φ' σ).D j := fun q hq ho a j h => by
          rw [List.mem_cons, not_or] at hq
          exact (mem_ext.1 h).elim (hs.names q hq.2 ho a j) fun h => hq.1 h.1
        split
        · rename_i hc
          simp only [copied, Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, List.contains_iff_mem, decide_eq_true_eq,
            List.all_eq_true] at hc
          obtain ⟨⟨⟨⟨⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩, c6⟩, -⟩, -⟩, -⟩ := hc
          refine ⟨hn, ?_, ?_⟩
          · intro b hb
            rcases List.mem_cons.1 hb with rfl | hb
            · exact ⟨c4, c5, c6⟩
            · exact (old b hb).1
          · intro b hb
            rcases List.mem_cons.1 hb with rfl | hb
            · intro a j
              rw [mem_ext, or_iff_right (hs.names e c2 c1 a j)]
              simp only [true_and]
              refine exists_congr fun v' => and_congr_right fun _ => uses_sat (P := {q | q ∈ Efc.Pol.names φ'}) (fun _ h => h) (by rfl) (fun q hq a k => ?_) _ _
              rw [mem_ext, or_iff_left (fun h : q = e ∧ _ => c3 (h.1 ▸ hq))]
            · exact (old b hb).2
        · exact ⟨hn, fun b hb => (old b hb).1, fun b hb => (old b hb).2⟩
      refine (copy_sat (φ := ψ) new (v := v) (i := i)).trans ?_
      exact uses_sat (P := Set.univ) (φ := ψ) (σ := ext M σ e xs φ' σ) (σ' := ext M σ e xs φ σ) (fun _ _ => trivial) rfl
        (fun q _ a j => by rw [mem_ext, mem_ext]; simp only [h1]) v i

/-! ## The new policy -/

/-- **If the new policy holds, the old one does**, on a trace with events of `evs`; and it is only made for a policy without
    free variables. -/
theorem cover_holds {evs φ φ'} (h : cover evs φ = some φ') {σ : Trace} (hσ : Named evs σ) :
    φ.fv = ∅ ∧ ∀ {v i}, φ'.sat M σ v i → φ.sat M σ v i := by
  unfold cover at h
  dsimp only at h
  split at h
  · cases h
  rename_i hc
  cases h
  simp only [Bool.or_eq_true, not_or, Bool.not_eq_true', Bool.not_eq_false] at hc
  have h1 : fvL φ = [] := by simpa using hc.1
  refine ⟨Set.eq_empty_iff_forall_notMem.2 fun x hx => by simpa [h1] using mem_fvL.2 hx, fun {v i} g => ?_⟩
  have hs : Scope M evs [] σ.toRead := ⟨fun q hq ho a j => hσ.not_on ho hq a j, by simp, by simp⟩
  have g2 : (chosen (fun _ _ _ => none) weak [] [] (copy evs [] φ)).On M σ.toRead v i := by
    rcases h2 : simple (chosen (fun _ _ _ => none) weak [] [] (copy evs [] φ)) with _ | ω
    · rw [h2, Option.getD_none] at g
      exact sat_prune.1 (sat_on.1 g)
    · rw [h2, Option.getD_some] at g
      exact sat_on.1 ((Simple.simple_sat h2).2.1 g)
  exact sat_on.2 ((copy_sat hs).1 (chosen_dir (fun h => weak_dir h) σ.toRead v i g2))
end EnfflashVerified.Cover
#print axioms EnfflashVerified.Cover.cover_holds
#print axioms EnfflashVerified.Cover.weak_iff
