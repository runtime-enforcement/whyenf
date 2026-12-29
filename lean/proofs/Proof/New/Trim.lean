import Proof.New.LetMore
import Efc.Trim

/-! # `trim` keeps the meaning (`trim_sat`) -/
namespace EnfflashVerified.Trim
open Lang.Formula Efc.Pol EnfflashVerified.Sharpen EnfflashVerified.LetMore
variable {M : Meaning}

/-- **Only the free variables matter** (`sat_fvL` without its condition on aggregations: `on_agg` has it). -/
theorem on_frees : ∀ {φ : MFOTL} {σ v v' j}, (∀ x ∈ fvL φ, v x = v' x) → φ.On M σ v j → φ.On M σ v' j
  | top, _, _, _, _, _, _ => trivial
  | .pred e ts, σ, _, _, j, h, h1 => (congrArg (fun a => (e, a) ∈ σ.D j) (evals_fv ts h)).mp h1
  | .eq t _, _, _, _, _, h, h1 => (eval_fv t h).symm.trans h1
  | .neg φ, _, _, _, _, h, h1 => fun h2 => h1 (on_frees (φ := φ) (fun x hx => (h x hx).symm) h2)
  | .note _ φ, _, _, _, _, h, h1 => on_frees (φ := φ) h h1
  | .and φ ψ, _, _, _, _, h, ⟨h1, h2⟩ =>
      ⟨on_frees (fun x hx => h x (by simp [fvL, hx])) h1, on_frees (fun x hx => h x (by simp [fvL, hx])) h2⟩
  | .ex y φ, _, _, _, _, h, ⟨d, h1⟩ => ⟨d, on_frees (φ := φ) (fun x hx => by
      by_cases hy : x = y
      · subst hy; simp
      · exact (Function.update_of_ne hy _ _).trans ((h x (by simp [fvL, hx, hy])).trans (Function.update_of_ne hy _ _).symm)) h1⟩
  | .next _ φ, _, _, _, _, h, ⟨h1, h2⟩ => ⟨on_frees (φ := φ) h h1, h2⟩
  | .prev _ φ, _, _, _, _, h, ⟨h0, h1, h2⟩ => ⟨h0, on_frees (φ := φ) h h1, h2⟩
  | .since _ φ ψ, _, _, _, _, h, ⟨k, h1, h2, h3, h4⟩ =>
      ⟨k, h1, h2, on_frees (fun x hx => h x (by simp [fvL, hx])) h3,
        fun m a b => on_frees (fun x hx => h x (by simp [fvL, hx])) (h4 m a b)⟩
  | .«until» _ φ ψ, _, _, _, _, h, ⟨k, h1, h2, h3, h4⟩ =>
      ⟨k, h1, h2, on_frees (fun x hx => h x (by simp [fvL, hx])) h3,
        fun m a b => on_frees (fun x hx => h x (by simp [fvL, hx])) (h4 m a b)⟩
  | .letin e xs φ ψ, σ, v, v', j, h, h1 => on_frees (φ := ψ) (σ := ext M σ e xs φ σ) h h1
  | .agg ys op ts gs φ, σ, v, v', j, h, h1 => by
      classical
      simp only [fvL, List.mem_append] at h
      obtain ⟨g1, g2, ⟨w, hw⟩, fin, h2⟩ := on_agg.1 h1
      let G := fun u : String → Value => {w | φ.On M σ w j ∧ (∀ x ∈ gs, w x = u x) ∧ ∀ x ∉ φ.frees, w x = u x}
      let r := fun (u w : String → Value) (x : String) => if x ∈ φ.frees then w x else u x
      have hr : ∀ u u', (∀ x ∈ gs, u x = u' x) → ∀ w ∈ G u, r u' w ∈ G u' := fun u u' hu w ⟨a, b, c⟩ =>
        ⟨on_frees (fun x hx => by simp [r, mem_fvL.1 hx]) a,
          fun x hx => by by_cases hf : x ∈ φ.frees <;> simp [r, hf, b x hx, hu x hx], fun x hx => by simp [r, hx]⟩
      have hb : ∀ u u', ∀ w ∈ G u, r u (r u' w) = w := fun u u' w ⟨a, b, c⟩ => by
        funext x; by_cases hf : x ∈ φ.frees
        · simp [r, hf]
        · simp [r, hf, c x hf]
      have hg : ∀ x ∈ gs, v x = v' x := fun x hx => h x (.inl hx)
      have hG : G v' = r v' '' G v := Set.ext fun w => ⟨fun hw => ⟨r v w, hr v' v (fun x hx => (hg x hx).symm) w hw, hb v' v w hw⟩,
        fun ⟨u, hu, e⟩ => e ▸ hr v v' hg u hu⟩
      change (G v).Finite at fin
      have fin' : (G v').Finite := hG ▸ fin.image _
      refine on_agg.2 ⟨g1, g2, ⟨_, hr v v' hg w hw⟩, fin', ?_⟩
      show ys.map v' ∈ M.agg (str op) ys.length ((Set.Finite.toFinset (s := G v') fin').val.map fun v' => ts.map (Lang.Term.value M v'))
      have h3 : fin'.toFinset = fin.toFinset.image (r v') := by ext w; simp [hG]
      have h4 : Set.InjOn (r v') fin.toFinset := fun a ha b hb' e => by
        have := congrArg (r v) e
        rwa [hb v v' a (by simpa using ha), hb v v' b (by simpa using hb')] at this
      rw [h3, Finset.image_val_of_injOn h4, Multiset.map_map, ← List.map_inj_left.2 fun x hx => h x (.inr hx)]
      have hc : (fun w => ts.map (Lang.Term.value M w)) ∘ r v' = fun w => ts.map (Lang.Term.value M w) :=
        funext fun w => evals_fv ts fun x hx => by
          obtain ⟨t, ht, hxt⟩ := mem_varsLs.1 hx
          simp [r, g2 t ht hxt]
      rw [hc]; exact h2

/-! ## `pick` -/

theorem pick_map {α β : Type} (f : α → β) : ∀ (bs : List Bool) (l : List α), pick bs (l.map f) = (pick bs l).map f
  | b :: bs, a :: l => by cases b <;> simp [pick, pick_map f bs l]
  | [], _ => rfl
  | _ :: _, [] => rfl

theorem mem_pick {α : Type} {x : α} : ∀ {bs : List Bool} {l : List α}, x ∈ pick bs l → x ∈ l
  | b :: bs, a :: l, h => by
    cases b <;> simp only [pick, Bool.false_eq_true, if_false, if_true, List.mem_cons] at h ⊢
    · exact .inr (mem_pick h)
    · exact h.imp_right mem_pick
  | [], _, h | _ :: _, [], h => by simp [pick] at h

theorem pick_sublist {α : Type} : ∀ (bs : List Bool) (l : List α), (pick bs l).Sublist l
  | b :: bs, a :: l => by cases b <;> simp only [pick, Bool.false_eq_true, if_false, if_true] <;>
      first | exact (pick_sublist bs l).cons _ | exact (pick_sublist bs l).cons₂ _
  | [], _ => List.nil_sublist _
  | _ :: _, [] => List.Sublist.refl _

theorem mem_pick_map {α : Type} {p : α → Bool} {x : α} : ∀ {l : List α}, x ∈ pick (l.map p) l ↔ x ∈ l ∧ p x = true
  | [] => by simp [pick]
  | a :: l => by
    by_cases ha : p a = true
    · simp only [List.map_cons, pick, ha, if_true, List.mem_cons, mem_pick_map (l := l)]
      constructor
      · rintro (rfl | h); exacts [⟨.inl rfl, ha⟩, ⟨.inr h.1, h.2⟩]
      · rintro ⟨rfl | h, h'⟩; exacts [.inl rfl, .inr ⟨h, h'⟩]
    · simp only [List.map_cons, pick, ha, Bool.false_eq_true, if_false, List.mem_cons, mem_pick_map (l := l)]
      constructor
      · rintro ⟨h, h'⟩; exact ⟨.inr h, h'⟩
      · rintro ⟨rfl | h, h'⟩; exacts [absurd h' ha, ⟨h, h'⟩]

/-- The rows of a LET and of the LET without the parameters that its formula does not use. -/
theorem ex_pick {p : String → Bool} : ∀ (xs : List String) (a : List Value) (P : (String → Value) → Prop),
    (∀ v w, (∀ y, p y = true → v y = w y) → P v → P w) → xs.Nodup → a.length = xs.length →
    ((∃ v, a = xs.map v ∧ P v) ↔ ∃ v, pick (xs.map p) a = (pick (xs.map p) xs).map v ∧ P v)
  | [], [], P, _, _, _ => by simp [pick]
  | [], _ :: _, _, _, _, h | _ :: _, [], _, _, _, h => by simp at h
  | x :: xs, a0 :: l, P, hP, hn, hl => by
    have hx : x ∉ xs := (List.nodup_cons.1 hn).1
    have hn' := (List.nodup_cons.1 hn).2
    have hl' : l.length = xs.length := by simpa using hl
    by_cases hp : p x = true
    · simp only [List.map_cons, hp, pick, if_true, List.cons.injEq]
      have := ex_pick xs l (fun v => a0 = v x ∧ P v) (fun v w h ⟨h1, h2⟩ => ⟨h1.trans (h x hp), hP v w h h2⟩) hn' hl'
      constructor
      · rintro ⟨v, ⟨h1, h2⟩, h3⟩; obtain ⟨w, hw, hw1, hw2⟩ := this.1 ⟨v, h2, h1, h3⟩; exact ⟨w, ⟨hw1, hw⟩, hw2⟩
      · rintro ⟨v, ⟨h1, h2⟩, h3⟩; obtain ⟨w, hw, hw1, hw2⟩ := this.2 ⟨v, h2, h1, h3⟩; exact ⟨w, ⟨hw1, hw⟩, hw2⟩
    · have hp' : p x = false := by simpa using hp
      simp only [List.map_cons, hp', pick, Bool.false_eq_true, if_false, List.cons.injEq]
      rw [← ex_pick xs l P hP hn' hl']
      constructor
      · rintro ⟨v, ⟨-, h2⟩, h3⟩; exact ⟨v, h2, h3⟩
      · rintro ⟨v, h2, h3⟩
        refine ⟨Function.update v x a0, ⟨by simp, ?_⟩, hP v _ (fun y hy => ?_) h3⟩
        · rw [h2]; exact List.map_congr_left fun y hy => (Function.update_of_ne (fun e => hx (by rw [← e]; exact hy)) _ _).symm
        · exact (Function.update_of_ne (fun e => by subst e; simp [hp'] at hy) _ _).symm

/-! ## The rows before and after -/

/-- `σ₂` has the rows of `σ₁`, with those of the LETs cut by `K` cut. -/
structure Rel (K : List (String × Option (List Bool))) (σ₁ σ₂ : Read) : Prop where
  τ : σ₁.τ = σ₂.τ
  same : ∀ q, (∀ bs, K.lookup q ≠ some (some bs)) → ∀ a j, (q, a) ∈ σ₁.D j ↔ (q, a) ∈ σ₂.D j
  cut : ∀ q bs, K.lookup q = some (some bs) → ∀ a j, a.length = bs.length → ((q, a) ∈ σ₁.D j ↔ (q, pick bs a) ∈ σ₂.D j)

theorem lookup_cons_ne {K : List (String × Option (List Bool))} {e q m} (h : q ≠ e) : ((e, m) :: K).lookup q = K.lookup q := by
  simp [List.lookup_cons, beq_false_of_ne h]

theorem Rel.up {K σ₁ σ₂ e xs φ₁ φ₂} (hR : Rel K σ₁ σ₂) (he : ∀ bs, K.lookup e ≠ some (some bs))
    (hφ : ∀ v j, φ₂.On M σ₂ v j ↔ φ₁.On M σ₁ v j) :
    Rel ((e, none) :: K) (Sharpen.ext M σ₁ e xs φ₁ σ₁) (Sharpen.ext M σ₂ e xs φ₂ σ₂) := by
  refine ⟨hR.τ, fun q hq a j => ?_, fun q bs hq a j hl => ?_⟩
  · rw [mem_ext, mem_ext]
    by_cases hqe : q = e
    · subst hqe; simp only [hR.same q he a j, true_and, hφ]
    · rw [lookup_cons_ne hqe] at hq; simp only [hR.same q hq a j, hqe, false_and, or_false]
  · by_cases hqe : q = e
    · subst hqe; simp at hq
    · rw [lookup_cons_ne hqe] at hq; rw [mem_ext, mem_ext]; simp only [hR.cut q bs hq a j hl, hqe, false_and, or_false]

theorem Rel.cutUp {K σ₁ σ₂ e xs φ₁ φ₂} (hR : Rel K σ₁ σ₂) (he : ∀ bs, K.lookup e ≠ some (some bs))
    (h0 : ∀ a j, (e, a) ∉ σ₁.D j) (hφ : ∀ v j, φ₂.On M σ₂ v j ↔ φ₁.On M σ₁ v j) (hn : xs.Nodup) :
    Rel ((e, some (xs.map (fvL φ₂).contains)) :: K) (Sharpen.ext M σ₁ e xs φ₁ σ₁) (Sharpen.ext M σ₂ e (pick (xs.map (fvL φ₂).contains) xs) φ₂ σ₂) := by
  refine ⟨hR.τ, fun q hq a j => ?_, fun q bs hq a j hl => ?_⟩
  · by_cases hqe : q = e
    · subst hqe; simp at hq
    · rw [lookup_cons_ne hqe] at hq; rw [mem_ext, mem_ext]; simp only [hR.same q hq a j, hqe, false_and, or_false]
  · rw [mem_ext, mem_ext]
    by_cases hqe : q = e
    · subst hqe
      simp only [List.lookup_cons_self, Option.some.injEq] at hq
      subst hq
      have h2 : ∀ a j, (q, a) ∉ σ₂.D j := fun a j h => h0 a j ((hR.same q he a j).2 h)
      simp only [h0, h2, true_and, false_or]
      simp only [List.length_map] at hl
      rw [ex_pick (p := (fvL φ₂).contains) xs a (fun v => φ₁.On M σ₁ v j) (fun v w h hv => (hφ w j).1 (on_frees
        (fun x hx => h x (List.elem_iff.2 hx ▸ by simpa using hx)) ((hφ v j).2 hv))) hn hl]
      exact exists_congr fun v => and_congr_right fun _ => (hφ v j).symm
    · rw [lookup_cons_ne hqe] at hq; simp only [hR.cut q bs hq a j hl, hqe, false_and, or_false]

theorem Fr.up {seen σ e xs φ σ₀} (h : Fr seen σ) : Fr (e :: seen) (Sharpen.ext M σ e xs φ σ₀) := fun q hq hn a j hm => by
  rcases mem_ext.1 hm with hm | ⟨rfl, -⟩
  · exact h q hq (fun h' => hn (.tail _ h')) a j hm
  · exact hn (.head _)

/-! ## Formulas without the cut LETs -/

theorem rel_same : ∀ (φ : MFOTL) {K : List (String × Option (List Bool))} {σ₁ σ₂ : Read}, Rel K σ₁ σ₂ →
    (∀ q bs, K.lookup q = some (some bs) → usesOf q φ = [] ∧ q ∉ lets φ) → ∀ {v j}, φ.On M σ₂ v j ↔ φ.On M σ₁ v j
  | .top, _, _, _, _, _, _, _ => Iff.rfl
  | .pred e ts, K, _, _, hR, hU, v, j => by
    simp only [on_pred]
    refine (hR.same e (fun bs h => ?_) _ j).symm
    have := (hU e bs h).1; simp [usesOf] at this
  | .eq t c, _, _, _, _, _, _, _ => Iff.rfl
  | .note _ φ, _, _, _, hR, hU, _, _ => rel_same φ hR (fun q bs h => by simpa [usesOf, Efc.Pol.lets] using hU q bs h)
  | .neg φ, _, _, _, hR, hU, _, _ => not_congr (rel_same φ hR (fun q bs h => by simpa [usesOf, Efc.Pol.lets] using hU q bs h))
  | .ex x φ, _, _, _, hR, hU, _, _ => exists_congr fun _ => rel_same φ hR (fun q bs h => by simpa [usesOf, Efc.Pol.lets] using hU q bs h)
  | .prev i φ, _, _, _, hR, hU, _, _ => by
    simp only [on_prev, hR.τ, rel_same φ hR (fun q bs h => by simpa [usesOf, Efc.Pol.lets] using hU q bs h)]
  | .next i φ, _, _, _, hR, hU, _, _ => by
    simp only [on_next, hR.τ, rel_same φ hR (fun q bs h => by simpa [usesOf, Efc.Pol.lets] using hU q bs h)]
  | .and φ ψ, _, _, _, hR, hU, _, _ => by
    have h1 := @rel_same φ _ _ _ hR (fun q bs h => by have := hU q bs h; simp only [usesOf, Efc.Pol.lets, List.append_eq_nil_iff, List.mem_append, not_or] at this; exact ⟨this.1.1, this.2.1⟩)
    have h2 := @rel_same ψ _ _ _ hR (fun q bs h => by have := hU q bs h; simp only [usesOf, Efc.Pol.lets, List.append_eq_nil_iff, List.mem_append, not_or] at this; exact ⟨this.1.2, this.2.2⟩)
    simp only [on_and, h1, h2]
  | .since i φ ψ, _, _, _, hR, hU, _, _ => by
    have h1 := @rel_same φ _ _ _ hR (fun q bs h => by have := hU q bs h; simp only [usesOf, Efc.Pol.lets, List.append_eq_nil_iff, List.mem_append, not_or] at this; exact ⟨this.1.1, this.2.1⟩)
    have h2 := @rel_same ψ _ _ _ hR (fun q bs h => by have := hU q bs h; simp only [usesOf, Efc.Pol.lets, List.append_eq_nil_iff, List.mem_append, not_or] at this; exact ⟨this.1.2, this.2.2⟩)
    simp only [on_since, hR.τ, h1, h2]
  | .«until» i φ ψ, _, _, _, hR, hU, _, _ => by
    have h1 := @rel_same φ _ _ _ hR (fun q bs h => by have := hU q bs h; simp only [usesOf, Efc.Pol.lets, List.append_eq_nil_iff, List.mem_append, not_or] at this; exact ⟨this.1.1, this.2.1⟩)
    have h2 := @rel_same ψ _ _ _ hR (fun q bs h => by have := hU q bs h; simp only [usesOf, Efc.Pol.lets, List.append_eq_nil_iff, List.mem_append, not_or] at this; exact ⟨this.1.2, this.2.2⟩)
    simp only [on_until, hR.τ, h1, h2]
  | .agg ys op ts gs φ, _, σ₁, σ₂, hR, hU, v, j => by
    have h1 : ∀ v j, φ.On M σ₂ v j ↔ φ.On M σ₁ v j := fun v j => rel_same φ hR (fun q bs h => by simpa [usesOf, Efc.Pol.lets] using hU q bs h)
    have hG : Group M φ gs σ₂ v j = Group M φ gs σ₁ v j := Set.ext fun w => by simp only [Group, Set.mem_setOf_eq, h1]
    rw [on_agg, on_agg, hG]
  | .letin e xs φ ψ, K, σ₁, σ₂, hR, hU, v, j => by
    have hφ : ∀ v j, φ.On M σ₂ v j ↔ φ.On M σ₁ v j := fun v j =>
      rel_same φ hR (fun q bs h => by have := hU q bs h; simp only [usesOf, Efc.Pol.lets, List.append_eq_nil_iff, List.mem_append, List.mem_cons, not_or] at this; exact ⟨this.1.1, this.2.2.1⟩)
    have he : ∀ bs, K.lookup e ≠ some (some bs) := fun bs h => by have := (hU e bs h).2; simp [Efc.Pol.lets] at this
    simp only [on_letin]
    refine rel_same ψ (hR.up (xs := xs) he hφ) (fun q bs h => ?_)
    by_cases hqe : q = e
    · subst hqe; simp at h
    · rw [lookup_cons_ne hqe] at h
      have := hU q bs h; simp only [usesOf, Efc.Pol.lets, List.append_eq_nil_iff, List.mem_append, List.mem_cons, not_or] at this
      exact ⟨this.1.2, this.2.2.2⟩

/-! ## `trimIn` -/

/-- The uses of the cut LETs in `φ` have their number of arguments, and none is in an aggregation or under a LET of the
    same name. -/
def U (K : List (String × Option (List Bool))) (φ : MFOTL) : Prop :=
  ∀ q bs, K.lookup q = some (some bs) → (∀ ts ∈ usesOf q φ, ts.length = bs.length) ∧ q ∉ Efc.Pol.lets φ ∧ usesAgg q φ = []

theorem U.of {K φ ψ} (h : U K φ) (hu : ∀ q, ∀ ts ∈ usesOf q ψ, ts ∈ usesOf q φ) (hl : ∀ q ∈ Efc.Pol.lets ψ, q ∈ Efc.Pol.lets φ)
    (ha : ∀ q, usesAgg q φ = [] → usesAgg q ψ = []) : U K ψ := fun q bs hq =>
  ⟨fun ts hts => (h q bs hq).1 ts (hu q ts hts), fun h' => (h q bs hq).2.1 (hl q h'), ha q (h q bs hq).2.2⟩

theorem keepOf_some {seen e xs φ' ψ bs} (h : keepOf seen e xs φ' ψ = some bs) :
    bs = xs.map (fvL φ').contains ∧ okName e = true ∧ e ∉ seen ∧ e ∉ Efc.Pol.lets ψ ∧ usesAgg e ψ = [] ∧
      (∀ ts ∈ usesOf e ψ, ts.length = xs.length) ∧ xs.Nodup := by
  unfold keepOf at h
  simp only at h
  split at h
  · cases h
  · rename_i hc
    cases h
    simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, not_or, Bool.not_eq_false,
      List.all_eq_true, beq_iff_eq, List.contains_iff_mem, List.isEmpty_iff, Bool.not_eq_true, List.elem_iff] at hc
    refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp_all

theorem letin_sat {K : List (String × Option (List Bool))} {seen e xs} {φ ψ φ' : MFOTL} {T : Option (List Bool) → MFOTL}
    {σ₁ σ₂ : Read}
    (hφ : ∀ v j, φ'.On M σ₂ v j ↔ φ.On M σ₁ v j)
    (hψ : ∀ {σ₁ σ₂ : Read}, Rel ((e, keepOf seen e xs φ' ψ) :: K) σ₁ σ₂ → Fr (e :: seen) σ₁ →
      U ((e, keepOf seen e xs φ' ψ) :: K) ψ → ∀ {v j}, (T (keepOf seen e xs φ' ψ)).On M σ₂ v j ↔ ψ.On M σ₁ v j)
    (hR : Rel K σ₁ σ₂) (hF : Fr seen σ₁) (hU : U K (.letin e xs φ ψ)) {v j} :
    (Lang.Formula.letin e (((keepOf seen e xs φ' ψ).map (pick · xs)).getD xs) φ' (T (keepOf seen e xs φ' ψ))).On M σ₂ v j ↔
      (Lang.Formula.letin e xs φ ψ).On M σ₁ v j := by
  have he : ∀ bs, K.lookup e ≠ some (some bs) := fun bs h => (hU e bs h).2.1 (by simp [Efc.Pol.lets])
  have hUψ : ∀ q bs, q ≠ e → K.lookup q = some (some bs) →
      (∀ ts ∈ usesOf q ψ, ts.length = bs.length) ∧ q ∉ Efc.Pol.lets ψ ∧ usesAgg q ψ = [] := fun q bs hqe hq => by
    have := hU q bs hq
    simp only [usesOf, Efc.Pol.lets, usesAgg, List.mem_append, List.mem_cons, not_or, List.append_eq_nil_iff] at this
    exact ⟨fun ts h => this.1 ts (.inr h), this.2.1.2.2, this.2.2.2⟩
  simp only [on_letin]
  generalize hm : keepOf seen e xs φ' ψ = m at hψ ⊢
  rcases m with _ | bs
  · refine hψ (hR.up he hφ) (Fr.up hF) fun q bs hq => ?_
    by_cases hqe : q = e
    · subst hqe; simp at hq
    · rw [lookup_cons_ne hqe] at hq; exact hUψ q bs hqe hq
  · obtain ⟨rfl, hok, hs, hl, ha, hu, hn⟩ := keepOf_some hm
    refine hψ (hR.cutUp he (hF e hok hs) hφ hn) (Fr.up hF) fun q bs' hq => ?_
    by_cases hqe : q = e
    · subst hqe
      simp only [List.lookup_cons_self, Option.some.injEq] at hq
      subst hq
      exact ⟨fun ts h => by rw [List.length_map]; exact hu ts h, hl, ha⟩
    · rw [lookup_cons_ne hqe] at hq; exact hUψ q bs' hqe hq

theorem U.body {K e xs φ ψ} (h : U K (.letin e xs φ ψ)) : U K φ :=
  h.of (fun q ts h => by simp [usesOf, h]) (fun q h => by simp [Efc.Pol.lets, h]) (fun q h => by simp_all [usesAgg])

/-- `U` of a part. -/
local macro "usub" : term =>
  `((U.of ‹_› (fun q ts h => by simp_all [usesOf]) (fun q h => by simp_all [Efc.Pol.lets]) (fun q h => by simp_all [usesAgg])))

/-- **`trimIn` keeps the meaning**, for rows `σ₂` cut as `K` says from `σ₁`. -/
theorem trimIn_sat (K : List (String × Option (List Bool))) (seen : List String) (φ : MFOTL) :
    ∀ {σ₁ σ₂ : Read}, Rel K σ₁ σ₂ → Fr seen σ₁ → U K φ → ∀ {v j}, (trimIn K seen φ).On M σ₂ v j ↔ φ.On M σ₁ v j := by
  fun_induction trimIn K seen φ <;> intro σ₁ σ₂ hR hF hU v j
  next K seen e ts bs hl =>
    simp only [on_pred, ← pick_map]
    exact (hR.cut e bs hl _ j (by rw [List.length_map]; exact (hU e bs hl).1 ts (by simp [usesOf]))).symm
  next K seen e ts hl => simp only [on_pred]; exact (hR.same e (fun bs h => hl bs h) _ j).symm
  next => exact Iff.rfl
  next => exact Iff.rfl
  next => exact rel_same _ hR (fun q bs h => ⟨by have := (hU q bs h).2.2; simpa [usesAgg, usesOf] using this, (hU q bs h).2.1⟩)
  next K seen h e xs φ ψ φ' m ihφ ihψ =>
    have hU' : U K (.letin e xs φ ψ) := usub
    simp only [on_note]
    exact letin_sat (T := fun m => trimIn ((e, m) :: K) (e :: seen) ψ) (fun v j => ihφ hR hF (U.body hU')) ihψ hR hF hU'
  next K seen h φ _ ih => simp only [on_note]; exact ih hR hF usub
  next K seen e xs φ ψ φ' m ihφ ihψ =>
    exact letin_sat (T := fun m => trimIn ((e, m) :: K) (e :: seen) ψ) (fun v j => ihφ hR hF (U.body hU)) ihψ hR hF hU
  next K seen φ ih => simp only [on_neg, ih hR hF usub]
  next K seen x φ ih => simp only [on_ex, ih hR hF usub]
  next K seen i φ ih => simp only [on_prev, hR.τ, ih hR hF usub]
  next K seen i φ ih => simp only [on_next, hR.τ, ih hR hF usub]
  next K seen φ ψ ihφ ihψ => simp only [on_and, ihφ hR hF usub, ihψ hR hF usub]
  next K seen i φ ψ ihφ ihψ => simp only [on_since, hR.τ, ihφ hR hF usub, ihψ hR hF usub]
  next K seen i φ ψ ihφ ihψ => simp only [on_until, hR.τ, ihφ hR hF usub, ihψ hR hF usub]

/-- **`trim` keeps the meaning**, on a trace whose events are named in `evs`. -/
theorem trim_sat {evs : List String} {φ : MFOTL} {σ : Trace} (hσ : Named evs σ) {v j} :
    (trim evs φ).On M σ.toRead v j ↔ φ.On M σ.toRead v j := by
  unfold trim
  split
  · exact trimIn_sat [] evs φ ⟨rfl, fun _ _ _ _ => Iff.rfl, fun q bs h => by simp at h⟩
      (fun q hq hn a j => hσ.not_on hq hn a j) (fun q bs h => by simp at h)
  · exact Iff.rfl

/-- The free variables of `trimIn` are among those before. -/
theorem trimIn_frees (K : List (String × Option (List Bool))) (seen : List String) (φ : MFOTL) :
    ∀ x ∈ (trimIn K seen φ).frees, x ∈ φ.frees := by
  fun_induction trimIn K seen φ <;> intro x hx <;> simp only [ops, Set.mem_union, Set.mem_diff, Set.mem_setOf_eq] at hx ⊢
  all_goals first
    | exact hx
    | (obtain ⟨t, ht, h⟩ := hx; exact ⟨t, mem_pick ht, h⟩)
    | exact ‹∀ x ∈ _, x ∈ _› x hx
    | exact ⟨‹∀ x ∈ _, x ∈ _› x hx.1, hx.2⟩
    | exact hx.imp (‹∀ x ∈ (trimIn _ _ _).frees, _› x) (‹∀ x ∈ (trimIn _ _ _).frees, _› x)
    | skip

theorem trim_closed {evs : List String} {φ : MFOTL} (h : φ.fv = ∅) : (trim evs φ).fv = ∅ := by
  unfold trim; split
  · rw [fv_frees] at h ⊢
    exact Set.subset_empty_iff.1 fun x hx => h ▸ trimIn_frees [] evs φ x hx
  · exact h

end EnfflashVerified.Trim
