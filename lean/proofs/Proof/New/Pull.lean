import Proof.New.SharpenGo
import Efc.Pull

/-! # `pull` keeps the meaning (`pull_sat`) -/
namespace EnfflashVerified.Pull
open Draft.Formula Efc.Pol EnfflashVerified.Sharpen
variable {M : Meaning}

/-! ## Another name for a variable -/

section
variable {x y : String}

mutual
theorem eval_ren {v : String → Value} : ∀ t : Term, (Term.ren x y t).value M v = t.value M (Function.update v x (v y))
  | .var z => by
      by_cases h : z = x
      · subst h; simp [Term.ren, ops]
      · simp [Term.ren, ops, h]
  | .const _ => by simp only [Term.ren, ops]
  | .app f ts => by simp only [Term.ren, ops, evals_ren ts]
theorem evals_ren {v : String → Value} : ∀ ts : List Term, (Term.rens x y ts).map (Draft.Term.value M v) = ts.map (Draft.Term.value M (Function.update v x (v y)))
  | [] => rfl
  | t :: ts => by rw [Term.rens, List.map_cons, List.map_cons, eval_ren t, evals_ren ts]
end

mutual
theorem vars_ren {z} (hz : z ≠ x) (hy : z ≠ y) : ∀ t : Term, z ∈ Term.varsL (Term.ren x y t) ↔ z ∈ Term.varsL t
  | .var u => by by_cases h : u = x <;> simp [Term.ren, Term.varsL, h, hz, hy]
  | .const _ => by simp [Term.ren, Term.varsL]
  | .app _ ts => by simp only [Term.ren, Term.varsL, varss_ren hz hy ts]
theorem varss_ren {z} (hz : z ≠ x) (hy : z ≠ y) : ∀ ts : List Term, z ∈ Term.varsLs (Term.rens x y ts) ↔ z ∈ Term.varsLs ts
  | [] => by simp [Term.rens, Term.varsLs]
  | t :: ts => by simp only [Term.rens, Term.varsLs, List.mem_append, vars_ren hz hy t, varss_ren hz hy ts]
end

mutual
theorem new_ren : ∀ t : Term, y ∉ Term.varsL t → y ∈ Term.varsL (Term.ren x y t) → x ∈ Term.varsL t
  | .var u, h, h' => by
      by_cases hu : u = x
      · simp [Term.varsL, hu]
      · simp [Term.ren, Term.varsL, hu] at h h'; exact absurd h' h
  | .const _, _, h' => by simp [Term.ren, Term.varsL] at h'
  | .app _ ts, h, h' => new_rens ts h h'
theorem new_rens : ∀ ts : List Term, y ∉ Term.varsLs ts → y ∈ Term.varsLs (Term.rens x y ts) → x ∈ Term.varsLs ts
  | [], _, h' => by simp [Term.rens, Term.varsLs] at h'
  | t :: ts, h, h' => by
      simp only [Term.rens, Term.varsLs, List.mem_append, not_or] at h h' ⊢
      exact h'.imp (new_ren t h.1) (new_rens ts h.2)
end

theorem fvL_all {z} : ∀ {φ : MFOTL}, z ∈ fvL φ → z ∈ varsAll φ
  | .top, h => by simp [fvL] at h
  | .pred _ _, h | .eq _ _, h => h
  | .neg φ, h | .next _ φ, h | .prev _ φ, h | .note _ φ, h => fvL_all (φ := φ) h
  | .and φ ψ, h | .since _ φ ψ, h | .«until» _ φ ψ, h => by
      simp only [fvL, varsAll, List.mem_append] at h ⊢; exact h.imp fvL_all fvL_all
  | .ex _ φ, h => by simp only [fvL, List.mem_filter] at h; exact List.mem_cons_of_mem _ (fvL_all h.1)
  | .letin _ _ _ ψ, h => by simp only [varsAll, List.mem_append]; exact .inr (fvL_all (φ := ψ) h)
  | .agg _ _ _ _ _, h => by simp only [fvL, varsAll, List.mem_append] at h ⊢; tauto

theorem mem_swap {z} (hz : z ≠ x) (hy : z ≠ y) (l : List String) : z ∈ l.map (fun u => if u = x then y else u) ↔ z ∈ l := by
  simp only [List.mem_map]
  constructor
  · rintro ⟨u, hu, e⟩
    split at e
    · exact absurd e.symm hy
    · exact e ▸ hu
  · exact fun h => ⟨z, h, by simp [hz]⟩

theorem new_swap {l : List String} (h : y ∉ l) (h' : y ∈ l.map (fun u => if u = x then y else u)) : x ∈ l := by
  obtain ⟨u, hu, e⟩ := List.mem_map.1 h'
  split at e
  · rename_i hx; exact hx ▸ hu
  · exact absurd (e ▸ hu) h

/-- The other free variables stay. -/
theorem fvL_ren {z} (hz : z ≠ x) (hy : z ≠ y) : ∀ φ : MFOTL, z ∈ fvL (ren x y φ) ↔ z ∈ fvL φ
  | .top => Iff.rfl
  | .pred _ ts => varss_ren hz hy ts
  | .eq t _ => vars_ren hz hy t
  | .neg φ | .next _ φ | .prev _ φ | .note _ φ => fvL_ren hz hy φ
  | .and φ ψ | .since _ φ ψ | .«until» _ φ ψ => by simp only [ren, fvL, List.mem_append, fvL_ren hz hy φ, fvL_ren hz hy ψ]
  | .ex u φ => by unfold ren; split <;> simp only [fvL, List.mem_filter, fvL_ren hz hy φ]
  | .letin _ _ _ ψ => fvL_ren hz hy ψ
  | .agg ys _ _ gs _ => by
      unfold ren; split <;> simp only [fvL, List.mem_append, mem_swap hz hy]

/-- The new one is there only for the old one. -/
theorem new_fvL : ∀ φ : MFOTL, y ∉ varsAll φ → y ∈ fvL (ren x y φ) → x ∈ fvL φ
  | .top, _, h' => by simp [ren, fvL] at h'
  | .pred _ ts, h, h' => new_rens ts h h'
  | .eq t _, h, h' => new_ren t h h'
  | .neg φ, h, h' | .next _ φ, h, h' | .prev _ φ, h, h' | .note _ φ, h, h' => new_fvL φ h h'
  | .and φ ψ, h, h' | .since _ φ ψ, h, h' | .«until» _ φ ψ, h, h' => by
      simp only [ren, varsAll, fvL, List.mem_append, not_or] at h h' ⊢
      exact h'.imp (new_fvL φ h.1) (new_fvL ψ h.2)
  | .ex u φ, h, h' => by
      simp only [varsAll, List.mem_cons, not_or] at h
      unfold ren at h'
      split at h'
      · exact absurd (fvL_all (List.mem_filter.1 h').1) h.2
      · rename_i hu
        exact List.mem_filter.2 ⟨new_fvL φ h.2 (List.mem_filter.1 h').1, by simpa using fun e : x = u => hu e.symm⟩
  | .letin _ _ _ ψ, h, h' => new_fvL ψ (fun g => h (by simp [varsAll, g])) h'
  | .agg ys _ _ gs _, h, h' => by
      simp only [varsAll, List.mem_append, not_or] at h
      unfold ren at h'
      split at h' <;> simp only [fvL, List.mem_append] at h' ⊢
      · exact h'.imp (new_swap h.1.1.2) (new_swap h.1.1.1)
      · exact h'.elim (fun g => absurd g h.1.1.2) fun g => .inr (new_swap h.1.1.1 g)

mutual
theorem old_ren (hxy : y ≠ x) : ∀ t : Term, x ∉ Term.varsL (Term.ren x y t)
  | .var u => by
      simp only [Term.ren, Term.varsL, List.mem_singleton]
      split
      · exact hxy.symm
      · rename_i h; exact fun e => h e.symm
  | .const _ => by simp [Term.ren, Term.varsL]
  | .app _ ts => old_rens hxy ts
theorem old_rens (hxy : y ≠ x) : ∀ ts : List Term, x ∉ Term.varsLs (Term.rens x y ts)
  | [] => by simp [Term.rens, Term.varsLs]
  | t :: ts => by simp only [Term.rens, Term.varsLs, List.mem_append, not_or]; exact ⟨old_ren hxy t, old_rens hxy ts⟩
end

theorem old_swap (hxy : y ≠ x) (l : List String) : x ∉ l.map (fun u => if u = x then y else u) := fun h => by
  obtain ⟨u, -, e⟩ := List.mem_map.1 h
  split at e
  · exact hxy e
  · rename_i h; exact h e

/-- The old one is gone. -/
theorem not_old (hxy : y ≠ x) : ∀ φ : MFOTL, x ∉ fvL (ren x y φ)
  | .top => by simp [ren, fvL]
  | .pred _ ts => old_rens hxy ts
  | .eq t _ => old_ren hxy t
  | .neg φ | .next _ φ | .prev _ φ | .note _ φ => not_old hxy φ
  | .and φ ψ | .since _ φ ψ | .«until» _ φ ψ => by
      simp only [ren, fvL, List.mem_append, not_or]; exact ⟨not_old hxy φ, not_old hxy ψ⟩
  | .ex u φ => by
      unfold ren
      split
      · rename_i h; simp [fvL, h]
      · simp only [fvL, List.mem_filter, not_and]; exact fun h => absurd h (not_old hxy φ)
  | .letin _ _ _ ψ => not_old hxy ψ
  | .agg ys _ _ gs _ => by
      unfold ren
      split <;> rename_i h <;> simp only [fvL, List.mem_append, not_or]
      · exact ⟨old_swap hxy _, old_swap hxy _⟩
      · exact ⟨fun g => h (by simp [g]), old_swap hxy _⟩

mutual
theorem ren_new : ∀ t : Term, x ∈ Term.varsL t → y ∈ Term.varsL (Term.ren x y t)
  | .var u, h => by obtain rfl := List.mem_singleton.1 h; simp [Term.ren, Term.varsL]
  | .const _, h => by simp [Term.varsL] at h
  | .app _ ts, h => rens_new ts h
theorem rens_new : ∀ ts : List Term, x ∈ Term.varsLs ts → y ∈ Term.varsLs (Term.rens x y ts)
  | [], h => by simp [Term.varsLs] at h
  | t :: ts, h => by
      simp only [Term.rens, Term.varsLs, List.mem_append] at h ⊢
      exact h.imp (ren_new t) (rens_new ts)
end

theorem swap_new {l : List String} (h : x ∈ l) : y ∈ l.map (fun u => if u = x then y else u) :=
  List.mem_map.2 ⟨x, h, if_pos rfl⟩

/-- The new one is there for the old one. -/
theorem fvL_new : ∀ φ : MFOTL, y ∉ varsAll φ → x ∈ fvL φ → y ∈ fvL (ren x y φ)
  | .top, _, h' => by simp [fvL] at h'
  | .pred _ ts, _, h' => rens_new ts h'
  | .eq t _, _, h' => ren_new t h'
  | .neg φ, h, h' | .next _ φ, h, h' | .prev _ φ, h, h' | .note _ φ, h, h' => fvL_new φ h h'
  | .and φ ψ, h, h' | .since _ φ ψ, h, h' | .«until» _ φ ψ, h, h' => by
      simp only [ren, varsAll, fvL, List.mem_append, not_or] at h h' ⊢
      exact h'.imp (fvL_new φ h.1) (fvL_new ψ h.2)
  | .ex u φ, h, h' => by
      simp only [varsAll, List.mem_cons, not_or] at h
      obtain ⟨h1, h2⟩ := List.mem_filter.1 h'
      have hu : u ≠ x := fun e => by simp [e] at h2
      unfold ren
      rw [if_neg hu]
      exact List.mem_filter.2 ⟨fvL_new φ h.2 h1, by simpa using h.1⟩
  | .letin _ _ _ ψ, h, h' => fvL_new ψ (fun g => h (by simp [varsAll, g])) h'
  | .agg ys _ _ gs _, h, h' => by
      simp only [fvL, List.mem_append] at h'
      unfold ren
      split <;> rename_i hc <;> simp only [fvL, List.mem_append]
      · exact h'.imp swap_new swap_new
      · exact .inr (h'.elim (fun g => absurd (by simp [g]) hc) swap_new)

/-- `A'` is `A`, with `y` for `x`. -/
structure Swap (x y : String) (A A' : Set String) : Prop where
  other : ∀ z, z ≠ x → z ≠ y → (z ∈ A' ↔ z ∈ A)
  old : x ∉ A'
  fresh : y ∉ A
  new : y ∈ A' ↔ x ∈ A

theorem Swap.sub {A A' B B' : Set String} (hxy : y ≠ x) (a : Swap x y A A') (b : Swap x y B B') : A' ⊆ B' ↔ A ⊆ B := by
  constructor
  · intro h z hz
    by_cases h1 : z = x
    · subst h1; exact b.new.1 (h (a.new.2 hz))
    · have h2 : z ≠ y := fun e => a.fresh (e ▸ hz)
      exact (b.other z h1 h2).1 (h ((a.other z h1 h2).2 hz))
  · intro h z hz
    by_cases h2 : z = y
    · subst h2; exact b.new.2 (h (a.new.1 hz))
    · have h1 : z ≠ x := fun e => a.old (e ▸ hz)
      exact (b.other z h1 h2).2 (h ((a.other z h1 h2).1 hz))

theorem swap_frees (hxy : y ≠ x) {φ : MFOTL} (h : y ∉ varsAll φ) : Swap x y φ.frees (ren x y φ).frees where
  other z hz hy := by rw [← mem_fvL, ← mem_fvL]; exact fvL_ren hz hy φ
  old := fun g => not_old hxy φ (mem_fvL.2 g)
  fresh := fun g => h (fvL_all (mem_fvL.2 g))
  new := by rw [← mem_fvL, ← mem_fvL]; exact ⟨new_fvL φ h, fvL_new φ h⟩

theorem swap_terms (hxy : y ≠ x) {ts : List Term} (h : y ∉ Term.varsLs ts) :
    Swap x y {z | z ∈ Term.varsLs ts} {z | z ∈ Term.varsLs (Term.rens x y ts)} where
  other _ hz hy := varss_ren hz hy ts
  old := old_rens hxy ts
  fresh := h
  new := ⟨new_rens ts h, rens_new ts⟩

theorem swap_list (hxy : y ≠ x) {l : List String} (h : y ∉ l) :
    Swap x y {z | z ∈ l} {z | z ∈ l.map fun u => if u = x then y else u} where
  other _ hz hy := mem_swap hz hy l
  old := old_swap hxy l
  fresh := h
  new := ⟨new_swap h, swap_new⟩

theorem terms_sub {ts : List Term} {A : Set String} : (∀ t ∈ ts, t.frees ⊆ A) ↔ {z | z ∈ Term.varsLs ts} ⊆ A :=
  ⟨fun h z hz => by obtain ⟨t, ht, h1⟩ := mem_varsLs.1 hz; exact h t ht h1, fun h t ht z hz => h (mem_varsLs.2 ⟨t, ht, hz⟩)⟩

theorem map_swap (v : String → Value) (l : List String) :
    (l.map fun u => if u = x then y else u).map v = l.map (Function.update v x (v y)) := by
  rw [List.map_map]
  refine List.map_congr_left fun u _ => ?_
  by_cases h : u = x <;> simp [h]

theorem ren_sat (hxy : y ≠ x) : ∀ {φ : MFOTL}, y ∉ varsAll φ → ∀ {σ v i},
    (ren x y φ).On M σ v i ↔ φ.On M σ (Function.update v x (v y)) i
  | .top, _, _, _, _ => Iff.rfl
  | .pred _ ts, _, _, _, _ => by simp only [ren, ops, evals_ren]
  | .eq t _, _, _, _, _ => by simp only [ren, ops, eval_ren]
  | .neg φ, h, _, _, _ => not_congr (ren_sat hxy (φ := φ) h)
  | .note _ φ, h, _, _, _ => ren_sat hxy (φ := φ) h
  | .next _ φ, h, _, _, _ => and_congr (ren_sat hxy (φ := φ) h) Iff.rfl
  | .prev _ φ, h, _, _, _ => and_congr Iff.rfl (and_congr (ren_sat hxy (φ := φ) h) Iff.rfl)
  | .and φ ψ, h, _, _, _ => by
      simp only [varsAll, List.mem_append, not_or] at h
      exact and_congr (ren_sat hxy h.1) (ren_sat hxy h.2)
  | .since _ φ ψ, h, _, _, _ | .«until» _ φ ψ, h, _, _, _ => by
      simp only [varsAll, List.mem_append, not_or] at h
      simp only [ren, ops, ren_sat hxy h.1, ren_sat hxy h.2]
  | .letin _ _ _ ψ, h, _, _, _ => by
      simp only [varsAll, List.mem_append, not_or] at h
      simp only [ren, ops, ren_sat hxy h.2]
  | .ex u φ, h, σ, v, i => by
      simp only [varsAll, List.mem_cons, not_or] at h
      unfold ren
      split
      · rename_i hu; subst hu; simp only [ops, Function.update_idem]
      · rename_i hu
        simp only [ops, ren_sat hxy h.2, Function.update_of_ne h.1, Function.update_comm hu]
  | .agg ys op ts gs φ, h, σ, v, i => by
      classical
      simp only [varsAll, List.mem_append, not_or] at h
      obtain ⟨⟨⟨-, hg⟩, ht⟩, hf⟩ := h
      have hyf : y ∉ φ.frees := fun g => hf (fvL_all (mem_fvL.2 g))
      set u := Function.update v x (v y) with hu
      have ux : u x = v y := by simp [hu]
      have uz : ∀ {z}, z ≠ x → u z = v z := fun h => by simp [hu, h]
      unfold ren
      split
      · rename_i hc
        have hx : x ∈ gs ∨ x ∉ φ.frees := by
          simpa only [Bool.or_eq_true, List.contains_iff_mem, Bool.not_eq_true', ← Bool.not_eq_true, mem_fvL] using hc
        let G := {w | φ.On M σ w i ∧ (∀ z ∈ gs, w z = u z) ∧ ∀ z ∉ φ.frees, w z = u z}
        let G' := {w | (ren x y φ).On M σ w i ∧ (∀ z ∈ gs.map fun z => if z = x then y else z, w z = v z) ∧
          ∀ z ∉ (ren x y φ).frees, w z = v z}
        have fwd : ∀ w ∈ G, Function.update w x (v x) ∈ G' ∧ Function.update (Function.update w x (v x)) x (v y) = w := by
          intro w ⟨a, b, c⟩
          have wx : w x = v y := (hx.elim (b x) (c x)).trans ux
          have wy : w y = v y := (c y hyf).trans (uz hxy)
          have e : Function.update (Function.update w x (v x)) x (v y) = w := by rw [Function.update_idem, ← wx, Function.update_eq_self]
          refine ⟨⟨(ren_sat hxy hf).2 (by rw [Function.update_of_ne hxy, wy, e]; exact a), fun z hz => ?_, fun z hz => ?_⟩, e⟩
          · obtain ⟨z', h1, rfl⟩ := List.mem_map.1 hz
            split
            · rw [Function.update_of_ne hxy, wy]
            · rename_i h2; rw [Function.update_of_ne h2, b z' h1, uz h2]
          · by_cases h1 : z = x
            · simp [h1]
            by_cases h2 : z = y
            · rw [h2, Function.update_of_ne hxy, wy]
            rw [Function.update_of_ne h1, c z fun g => hz (mem_fvL.1 ((fvL_ren h1 h2 φ).2 (mem_fvL.2 g))), uz h1]
        have back : ∀ w ∈ G', Function.update w x (v y) ∈ G ∧ w x = v x := by
          intro w ⟨a, b, c⟩
          have wx : w x = v x := c x fun g => by
            have := mem_fvL.2 g
            exact absurd this (not_old hxy φ)
          have wy : w y = v y := by
            rcases hx with hx | hx
            · exact b y (List.mem_map.2 ⟨x, hx, by simp⟩)
            · exact c y fun g => hx (mem_fvL.1 (new_fvL φ hf (mem_fvL.2 g)))
          refine ⟨⟨by have := (ren_sat hxy hf).1 a; rwa [wy] at this, fun z hz => ?_, fun z hz => ?_⟩, wx⟩
          · by_cases h1 : z = x
            · subst h1; simp [ux]
            · rw [Function.update_of_ne h1, uz h1]
              exact b z (List.mem_map.2 ⟨z, hz, by simp [h1]⟩)
          · by_cases h1 : z = x
            · subst h1; simp [ux]
            rw [Function.update_of_ne h1, uz h1]
            by_cases h2 : z = y
            · rw [h2, wy]
            · exact c z fun g => hz (mem_fvL.1 ((fvL_ren h1 h2 φ).1 (mem_fvL.2 g)))
        have hG : G' = (fun w => Function.update w x (v x)) '' G := Set.ext fun w => ⟨fun hw =>
          ⟨_, (back w hw).1, by show Function.update _ _ _ = _; rw [Function.update_idem, ← (back w hw).2, Function.update_eq_self]⟩,
          fun ⟨w', hw, e⟩ => e ▸ (fwd w' hw).1⟩
        have hi : Set.InjOn (fun w => Function.update w x (v x)) G := fun a ha b hb e => by
          have := congrArg (fun w => Function.update w x (v y)) e
          simpa only [(fwd a ha).2, (fwd b hb).2] using this
        have sf := swap_frees hxy hf
        refine on_agg.trans (Iff.trans ?_ on_agg.symm)
        refine and_congr ((swap_list hxy hg).sub hxy sf) (and_congr (terms_sub.trans (((swap_terms hxy ht).sub hxy sf).trans terms_sub.symm)) ?_)
        show (G'.Nonempty ∧ ∃ fin : G'.Finite, (ys.map _).map v ∈ M.agg (str op) (ys.map _).length
          (fin.toFinset.val.map fun w => (Term.rens x y ts).map (Draft.Term.value M w))) ↔
          (G.Nonempty ∧ ∃ fin : G.Finite, ys.map u ∈ M.agg (str op) ys.length (fin.toFinset.val.map fun w => ts.map (Draft.Term.value M w)))
        have hm : ∀ (f' : G'.Finite) (f : G.Finite), (f'.toFinset.val.map fun w => (Term.rens x y ts).map (Draft.Term.value M w)) =
            f.toFinset.val.map fun w => ts.map (Draft.Term.value M w) := by
          intro f' f
          have h3 : f'.toFinset = f.toFinset.image (fun w => Function.update w x (v x)) := by ext w; simp [hG]
          rw [h3, Finset.image_val_of_injOn (by simpa using hi), Multiset.map_map]
          refine Multiset.map_congr rfl fun w hw => ?_
          have hw : w ∈ G := by simpa using hw
          have wy : w y = v y := (hw.2.2 y hyf).trans (uz hxy)
          simp only [Function.comp_apply, evals_ren, Function.update_of_ne hxy, wy, (fwd w hw).2]
        rw [map_swap, List.length_map]
        constructor
        · rintro ⟨hn, f', h⟩
          have f : G.Finite := Set.Finite.of_finite_image (hG ▸ f') hi
          exact ⟨by rw [hG] at hn; exact Set.image_nonempty.1 hn, f, by rw [← hm f' f]; exact h⟩
        · rintro ⟨hn, f, h⟩
          have f' : G'.Finite := hG ▸ f.image _
          exact ⟨by rw [hG]; exact hn.image _, f', by rw [hm f' f]; exact h⟩
      · rename_i hc
        have hx : x ∉ gs ∧ x ∈ φ.frees := by
          simpa only [Bool.or_eq_true, List.contains_iff_mem, Bool.not_eq_true', ← Bool.not_eq_true, mem_fvL, not_or, not_not] using hc
        have hG : Group M φ gs σ v i = Group M φ gs σ u i := Set.ext fun w =>
          and_congr Iff.rfl (and_congr
            (forall₂_congr fun z hz => by rw [uz (z := z) fun e => hx.1 (e ▸ hz)])
            (forall₂_congr fun z hz => by rw [uz (z := z) fun e => hz (e ▸ hx.2)]))
        simp only [ops, hG, map_swap, List.length_map, ← hu]
end

/-! ## Each variable bound once -/

theorem uniq_sat : ∀ {φ : MFOTL} {vs σ v i}, (uniq vs φ).1.On M σ v i ↔ φ.On M σ v i
  | .top, _, _, _, _ | .pred _ _, _, _, _, _ | .eq _ _, _, _, _, _ | .agg _ _ _ _ _, _, _, _, _ => Iff.rfl
  | .neg φ, _, _, _, _ => not_congr (uniq_sat (φ := φ))
  | .note _ φ, _, _, _, _ => uniq_sat (φ := φ)
  | .next _ φ, _, _, _, _ => and_congr (uniq_sat (φ := φ)) Iff.rfl
  | .prev _ φ, _, _, _, _ => and_congr Iff.rfl (and_congr (uniq_sat (φ := φ)) Iff.rfl)
  | .and φ ψ, _, _, _, _ => and_congr (uniq_sat (φ := φ)) (uniq_sat (φ := ψ))
  | .since _ φ ψ, _, _, _, _ | .«until» _ φ ψ, _, _, _, _ => by simp only [uniq, ops, uniq_sat (φ := φ), uniq_sat (φ := ψ)]
  | .letin _ _ φ ψ, _, _, _, _ => by simp only [uniq, ops, uniq_sat (φ := ψ)]
  | .ex x φ, vs, σ, v, i => by
      have ih := fun d => uniq_sat (φ := φ) (vs := x :: vs) (σ := σ) (v := Function.update v x d) (i := i)
      unfold uniq
      dsimp only
      split
      · exact exists_congr ih
      split
      · exact exists_congr ih
      rename_i hc
      simp only [Bool.or_eq_true, List.contains_iff_mem, List.mem_cons, not_or, Bool.not_eq_true', Bool.not_eq_false] at hc
      obtain ⟨⟨hxy, hy⟩, ho⟩ := hc
      generalize newVar _ x = y at hxy hy ⊢
      refine exists_congr fun d => (ren_sat hxy hy).trans (Iff.trans ?_ (ih d))
      have : ∀ z ∈ fvL (uniq (x :: vs) φ).1, Function.update (Function.update v y d) x (Function.update v y d y) z =
          Function.update v x d z := fun z hz => by
        have : z ≠ y := fun e => hy (e ▸ fvL_all hz)
        by_cases h : z = x <;> simp [h, this]
      exact ⟨sat_fvL ho this, sat_fvL ho fun z hz => (this z hz).symm⟩

/-! ## The parts -/

/-- `∃xs. ⋀φs` -/
def Case.Sat (M : Meaning) (σ : Read) (v : String → Value) (i : ℕ) (c : Case) : Prop :=
  ∃ w : String → Value, (∀ x ∉ c.1, w x = v x) ∧ ∀ φ ∈ c.2, φ.On M σ w i

variable {σ : Read} {v : String → Value} {i : ℕ}

theorem Case.one {φ : MFOTL} : Case.Sat M σ v i ([], [φ]) ↔ φ.On M σ v i :=
  ⟨fun ⟨w, h, g⟩ => (funext fun x => h x (by simp) : w = v) ▸ g φ (by simp), fun h => ⟨v, by simp, by simpa using h⟩⟩

theorem Case.cons {x c} : Case.Sat M σ v i (x :: c.1, c.2) ↔ ∃ d, Case.Sat M σ (Function.update v x d) i c := by
  constructor
  · rintro ⟨w, h, g⟩
    refine ⟨w x, w, fun z hz => ?_, g⟩
    by_cases hx : z = x
    · simp [hx]
    · rw [Function.update_of_ne hx]; exact h z (by simp [hx, hz])
  · rintro ⟨d, w, h, g⟩
    refine ⟨w, fun z hz => ?_, g⟩
    simp only [List.mem_cons, not_or] at hz
    rw [h z hz.2, Function.update_of_ne hz.1]

theorem Case.pair {a b : Case} (ho : ∀ φ ∈ a.2 ++ b.2, aggOk φ = true) (hab : ∀ x ∈ a.1, ∀ φ ∈ b.2, x ∉ fvL φ)
    (hba : ∀ x ∈ b.1, ∀ φ ∈ a.2, x ∉ fvL φ) :
    Case.Sat M σ v i (a.1 ++ b.1, a.2 ++ b.2) ↔ Case.Sat M σ v i a ∧ Case.Sat M σ v i b := by
  classical
  constructor
  · rintro ⟨w, h, g⟩
    have key : ∀ (xs : List String) (φs : List MFOTL), (∀ φ ∈ φs, φ ∈ a.2 ++ b.2) →
        (∀ φ ∈ φs, ∀ z ∈ fvL φ, z ∉ xs → w z = v z) → Case.Sat M σ v i (xs, φs) := fun xs φs h1 h2 =>
      ⟨fun z => if z ∈ xs then w z else v z, fun z hz => if_neg hz, fun φ hφ => sat_fvL (ho φ (h1 φ hφ)) (fun z hz => by
        split
        · rfl
        · rename_i hn; exact h2 φ hφ z hz hn) (g φ (h1 φ hφ))⟩
    exact ⟨key a.1 a.2 (fun φ h => List.mem_append_left _ h) fun φ hφ z hz hn =>
        h z (by simp only [List.mem_append, not_or]; exact ⟨hn, fun hb => hba z hb φ hφ hz⟩),
      key b.1 b.2 (fun φ h => List.mem_append_right _ h) fun φ hφ z hz hn =>
        h z (by simp only [List.mem_append, not_or]; exact ⟨fun ha => hab z ha φ hφ hz, hn⟩)⟩
  · rintro ⟨⟨wa, h1, h2⟩, wb, h3, h4⟩
    refine ⟨fun z => if z ∈ a.1 then wa z else if z ∈ b.1 then wb z else v z, fun z hz => ?_, fun φ hφ => ?_⟩
    · simp only [List.mem_append, not_or] at hz; simp only [if_neg hz.1, if_neg hz.2]
    · refine (List.mem_append.1 hφ).elim (fun h => sat_fvL (ho φ hφ) (fun z hz => ?_) (h2 φ h)) fun h => sat_fvL (ho φ hφ) (fun z hz => ?_) (h4 φ h)
      · split
        · rfl
        · rename_i hn; rw [if_neg fun hb => hba z hb φ h hz, h1 z hn]
      · rw [if_neg fun ha => hab z ha φ h hz]
        split
        · rfl
        · rename_i hn; exact h3 z hn

/-- One of the cases holds. -/
def Some (M : Meaning) (σ : Read) (v : String → Value) (i : ℕ) (cs : List Case) : Prop := ∃ c ∈ cs, Case.Sat M σ v i c

theorem Some.one {φ : MFOTL} : Some M σ v i [([], [φ])] ↔ φ.On M σ v i := by simp [Some, Case.one]
theorem Some.append {ps bs} : Some M σ v i (ps ++ bs) ↔ Some M σ v i ps ∨ Some M σ v i bs := by
  simp only [Some, List.mem_append, or_and_right, exists_or]
theorem Some.cons {x cs} : Some M σ v i (cs.map fun c => (x :: c.1, c.2)) ↔ ∃ d, Some M σ (Function.update v x d) i cs := by
  simp only [Some, List.mem_map, exists_exists_and_eq_and, Case.cons]
  exact ⟨fun ⟨c, h, d, g⟩ => ⟨d, c, h, g⟩, fun ⟨d, c, h, g⟩ => ⟨c, h, d, g⟩⟩
theorem Some.pairs {ps bs cs} (h : pairs ps bs = some cs) : Some M σ v i cs ↔ Some M σ v i ps ∧ Some M σ v i bs := by
  unfold Efc.Pol.pairs at h
  split at h
  swap
  · cases h
  rename_i hc
  cases h
  simp only [Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true', List.any_eq_false, List.contains_iff_mem, List.mem_flatMap] at hc
  have key := fun a ha b hb => Case.pair (M := M) (σ := σ) (v := v) (i := i) (a := a) (b := b) (hc.2 a ha b hb).1.1
    (fun x hx φ hφ hz => (hc.2 a ha b hb).1.2 x ⟨φ, hφ, hz⟩ hx) fun x hx φ hφ hz => (hc.2 a ha b hb).2 x ⟨φ, hφ, hz⟩ hx
  simp only [Some, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, g⟩
    have := (key a ha b hb).1 g
    exact ⟨⟨a, ha, this.1⟩, b, hb, this.2⟩
  · rintro ⟨⟨a, ha, g⟩, b, hb, g'⟩
    exact ⟨_, ⟨a, ha, b, hb, rfl⟩, (key a ha b hb).2 ⟨g, g'⟩⟩
theorem Some.pairsD {ps bs χ} {P : Prop} (h : (Some M σ v i ps ∧ Some M σ v i bs) ↔ P) (hχ : χ.On M σ v i ↔ P) :
    Some M σ v i ((Efc.Pol.pairs ps bs).getD [([], [χ])]) ↔ P := by
  rcases h1 : Efc.Pol.pairs ps bs with _ | cs
  · exact Some.one.trans hχ
  · exact (Some.pairs h1).trans h

/-- `φ`, or `¬φ` -/
def Pol (M : Meaning) (σ : Read) (v : String → Value) (i : ℕ) (p : Bool) (φ : MFOTL) : Prop := if p then φ.On M σ v i else ¬ φ.On M σ v i

set_option maxHeartbeats 1000000 in
theorem split_sat (p : Bool) (φ : MFOTL) : ∀ {v}, Some M σ v i (split p φ) ↔ Pol M σ v i p φ := by
  have one : ∀ {p : Bool} {χ v}, Some M σ v i [([], [if p then χ else nt χ])] ↔ Pol M σ v i p χ := fun {p χ v} => by
    cases p <;> simp [Some.one, Pol, nt, ops]
  fun_induction split p φ <;> intro v <;>
    first
    | exact one
    | (simp_all [Pol, Some.append, Some.cons, ops]; done)
    | (simp_all [Pol, Some.append, ops]; tauto)
    | (refine Some.pairsD (P := Pol M σ v i _ _) ?_ ?_ <;> simp_all [Pol, nt, ops]; done)

theorem conj_sat : ∀ {φs : List MFOTL}, (conj φs).On M σ v i ↔ ∀ φ ∈ φs, φ.On M σ v i
  | [] => by simp [conj, ops]
  | [φ] => by simp [conj]
  | φ :: ψ :: φs => by rw [List.forall_mem_cons]; exact and_congr Iff.rfl (conj_sat (φs := ψ :: φs))

theorem conjN_sat {φs : List MFOTL} : (conjN φs).On M σ v i ↔ ∀ φ ∈ φs, φ.On M σ v i := by
  unfold conjN; split
  · simp
  · exact conj_sat

theorem never_sat (c : Case) : (never c).On M σ v i ↔ ¬ Case.Sat M σ v i c := by
  obtain ⟨xs, φs⟩ := c
  refine not_congr ?_
  show (xs.foldr _ (conjN φs)).On M σ v i ↔ _
  induction xs generalizing v with
  | nil => exact conjN_sat.trans ⟨fun h => ⟨v, by simp, h⟩, fun ⟨w, h, g⟩ => (funext fun x => h x (by simp) : w = v) ▸ g⟩
  | cons x xs ih => exact (exists_congr fun d => ih).trans (Case.cons (c := (xs, φs))).symm

theorem pullIn_sat {φ : MFOTL} : ∀ {φ' σ v i}, pullIn φ = some φ' → (φ'.On M σ v i ↔ φ.On M σ v i) := by
  fun_induction pullIn φ with
  | case1 h φ ih =>
    intro φ' σ v i h1
    obtain ⟨ψ, h2, rfl⟩ := Option.map_eq_some_iff.1 h1
    simp only [ops, ih h2]
  | case2 h e xs φ ψ ih =>
    intro φ' σ v i h1
    obtain ⟨χ, h2, rfl⟩ := Option.map_eq_some_iff.1 h1
    simp only [ops, ih h2]
  | case3 => intro _ _ _ _ h; cases h
  | case4 φ =>
    intro φ' σ v i h; cases h
    rw [conjN_sat]
    simp only [List.forall_mem_map, never_sat]
    have := split_sat (M := M) (σ := σ) (i := i) false φ (v := v)
    simp only [Some, Pol, Bool.false_eq_true, if_false] at this
    exact ⟨fun h => by_contra fun hn => by obtain ⟨c, h1, h2⟩ := this.2 hn; exact h c h1 h2, fun h c h1 h2 => this.1 ⟨c, h1, h2⟩ h⟩

/-- **The new policy means the same**, on every trace; and it is only made for a policy without free variables. -/
theorem pull_sat {φ φ' : MFOTL} (h : pull φ = some φ') : φ.fv = ∅ ∧ ∀ {M σ v i}, φ'.sat M σ v i ↔ φ.sat M σ v i := by
  unfold pull at h
  split at h
  swap
  · cases h
  rename_i hc
  refine ⟨Set.eq_empty_iff_forall_notMem.2 fun x hx => ?_, fun {M σ v i} => (pullIn_sat (σ := σ.toRead) h).trans uniq_sat⟩
  have := mem_fvL.2 hx
  rw [List.isEmpty_iff.1 hc] at this
  cases this
end EnfflashVerified.Pull
#print axioms EnfflashVerified.Pull.pull_sat
