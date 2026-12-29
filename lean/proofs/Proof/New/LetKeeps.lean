import Proof.New.Stronger
import Proof.New.Reads
import Proof.New.LetMore
import Efc.Hoist
import Proof.New.FreshNames
import Proof.New.Trim

/-!
  # The candidates keep what the front end needs of the LETs (`candidates_keep`)

  `Keeps φ`: `φ` is closed; each LET's formula has no free variables besides its parameters, and its parameters are distinct
  (`LetsOk`); the LETs have distinct names. The theorem's conditions give it for the policy; Frida's `lformula_own`,
  `convert_first` and Emil's `first_of_fits` need it for the candidate that the compiler accepts.

  Proved for every step of `candidates`: `prepare` (`simple`, `lift`), `norm` (`prune`, `groups`, `letsUp`, `flat`,
  `linearize`, `inline`), `flattens`, `choose`, `firm`, `reads`, `spread`, `trim`. `candidates_keep` takes the three other steps as
  hypotheses, each "keeps `Keeps`":
  * `sharpen`: proved here (`keeps_sharpen`) for a policy in which no LET's formula has a LET (`NoInner`) and whose made LET
    names `Let…` have numbers below `n` (`Below`); without the first, two versions of a LET can have a LET of the same name.
  * `pull` and `cover`: copies of a part with a LET would give two LETs of one name; the guards (patches 44, 45 and the one
    for `cover`'s `weak`) are to exclude this.
-/
namespace EnfflashVerified.LetKeeps
open Lang.Formula Efc.Pol EnfflashVerified.Sharpen

/-- Each LET's formula has no free variables besides its parameters, and its parameters are distinct. -/
def LetsOk : MFOTL → Prop
  | .top | .pred .. | .eq .. => True
  | .letin _ xs φ ψ => (∀ x ∈ φ.frees, x ∈ xs) ∧ xs.Nodup ∧ LetsOk φ ∧ LetsOk ψ
  | .neg φ | .ex _ φ | .prev _ φ | .next _ φ | .agg _ _ _ _ φ | .note _ φ => LetsOk φ
  | .and φ ψ | .since _ φ ψ | .«until» _ φ ψ => LetsOk φ ∧ LetsOk ψ

/-- **What the candidates keep.** -/
structure Keeps (φ : MFOTL) : Prop where
  closed : φ.fv = ∅
  ok : LetsOk φ
  names : (Efc.Pol.lets φ).Nodup

/-! ## `firm` -/

theorem lets_firms : ∀ (b : Bool) (φ : MFOTL), Efc.Pol.lets (firms b φ) = Efc.Pol.lets φ := by
  intro b φ
  fun_induction firms b φ <;> simp_all [Efc.Pol.lets, zeroEq]

theorem letsOk_firms : ∀ (b : Bool) (φ : MFOTL), LetsOk (firms b φ) ↔ LetsOk φ := by
  intro b φ
  fun_induction firms b φ <;> simp_all [LetsOk, zeroEq, Firm.firms_frees]

theorem keeps_firm {φ φ' : MFOTL} (h : firm φ = some φ') (hk : Keeps φ) : Keeps φ' := by
  unfold firm at h
  simp only at h
  split at h
  · cases h
    refine ⟨?_, (letsOk_firms false φ).2 hk.ok, (lets_firms false φ) ▸ hk.names⟩
    rw [fv_frees, Firm.firms_frees, ← fv_frees]; exact hk.closed
  · cases h

/-! ## `reads` -/

theorem lets_twice {es t g} (hg : Efc.Pol.lets g = []) : Efc.Pol.lets (twice es t g) = [] := by
  induction es with
  | nil => exact hg
  | cons e es ih =>
    have : twice (e :: es) t g = .note (words ["and", "N", "2"])
        (.and (.note (words ["imp", "N"]) (.neg (.and (neverRead t e) (.neg g)))) (twice es t g)) := rfl
    rw [this]; simp [Efc.Pol.lets, neverRead, hg, ih]

theorem letsOk_twice {es t g} (hg : LetsOk g) : LetsOk (twice es t g) := by
  induction es with
  | nil => exact hg
  | cons e es ih =>
    have : twice (e :: es) t g = .note (words ["and", "N", "2"])
        (.and (.note (words ["imp", "N"]) (.neg (.and (neverRead t e) (.neg g)))) (twice es t g)) := rfl
    rw [this]; simp [LetsOk, neverRead, hg, ih]

theorem frees_neverRead {t e} : (neverRead t e).frees = ∅ := by
  ext x; simp [neverRead, ops]

theorem frees_twice {es t g} : (twice es t g).frees = g.frees := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    have : twice (e :: es) t g = .note (words ["and", "N", "2"])
        (.and (.note (words ["imp", "N"]) (.neg (.and (neverRead t e) (.neg g)))) (twice es t g)) := rfl
    rw [this]; simp only [ops, frees_neverRead, ih, Set.empty_union, Set.union_self]

theorem readIn_keeps {es t} : ∀ φ : MFOTL, Efc.Pol.lets (readIn es t φ) = Efc.Pol.lets φ ∧ (LetsOk φ → LetsOk (readIn es t φ)) ∧
    (readIn es t φ).frees = φ.frees := by
  intro φ
  fun_induction readIn es t φ with
  | case1 h e xs α β ih => simp_all [Efc.Pol.lets, LetsOk, ops]
  | case2 h φ ψ ih1 ih2 => simp_all [Efc.Pol.lets, LetsOk, ops]
  | case3 φ ψ ih1 ih2 => simp_all [Efc.Pol.lets, LetsOk, ops]
  | case4 h φ ih => simp_all [Efc.Pol.lets, LetsOk, ops]
  | case5 φ _ _ _ _ hl =>
    simp only [List.isEmpty_iff] at hl
    exact ⟨by rw [lets_twice hl, hl], letsOk_twice, frees_twice⟩
  | case6 => exact ⟨rfl, id, rfl⟩

theorem keeps_reads {φ φ' : MFOTL} (h : reads φ = some φ') (hk : Keeps φ) : Keeps φ' := by
  unfold reads at h
  simp only at h
  split at h
  · cases h
  · cases h
    obtain ⟨h1, h2, h3⟩ := readIn_keeps (es := ["tp", "ts"].filter (names φ).contains) (t := freshName (varsAll φ) "t") φ
    refine ⟨?_, h2 hk.ok, h1 ▸ hk.names⟩
    rw [fv_frees, h3, ← fv_frees]; exact hk.closed

/-! ## `prune` -/

/-- What `prune` keeps. -/
def PK (φ : MFOTL) : Prop :=
  (Efc.Pol.lets (prune φ)).Sublist (Efc.Pol.lets φ) ∧ (LetsOk φ → LetsOk (prune φ)) ∧ (prune φ).frees = φ.frees

theorem pk_two {φ ψ : MFOTL} {c : MFOTL → MFOTL → MFOTL} (hl : ∀ a b, Efc.Pol.lets (c a b) = Efc.Pol.lets a ++ Efc.Pol.lets b)
    (ho : ∀ a b, LetsOk (c a b) ↔ LetsOk a ∧ LetsOk b) (hf : ∀ a b, (c a b).frees = a.frees ∪ b.frees)
    (h1 : PK φ) (h2 : PK ψ) : (Efc.Pol.lets (c (prune φ) (prune ψ))).Sublist (Efc.Pol.lets (c φ ψ)) ∧
      (LetsOk (c φ ψ) → LetsOk (c (prune φ) (prune ψ))) ∧ (c (prune φ) (prune ψ)).frees = (c φ ψ).frees := by
  rw [hl, hl, ho, ho, hf, hf, h1.2.2, h2.2.2]
  exact ⟨h1.1.append h2.1, fun ⟨a, b⟩ => ⟨h1.2.1 a, h2.2.1 b⟩, rfl⟩

theorem prune_keeps : ∀ φ : MFOTL, PK φ
  | .top | .pred _ _ | .eq _ _ | .agg _ _ _ _ _ => ⟨List.Sublist.refl _, id, rfl⟩
  | .neg φ | .next _ φ | .prev _ φ => by
      have := prune_keeps φ; unfold PK at this ⊢; simpa [prune, Efc.Pol.lets, LetsOk, ops] using this
  | .ex x φ => by
      have := prune_keeps φ; unfold PK at this ⊢; simp only [prune, Efc.Pol.lets, LetsOk, ops, this.2.2]
      exact ⟨this.1, this.2.1, trivial⟩
  | .and φ ψ => pk_two (c := .and) (fun _ _ => rfl) (fun _ _ => Iff.rfl) (fun _ _ => rfl) (prune_keeps φ) (prune_keeps ψ)
  | .since i φ ψ => pk_two (c := .since i) (fun _ _ => rfl) (fun _ _ => Iff.rfl) (fun _ _ => rfl) (prune_keeps φ) (prune_keeps ψ)
  | .«until» i φ ψ => pk_two (c := .«until» i) (fun _ _ => rfl) (fun _ _ => Iff.rfl) (fun _ _ => rfl) (prune_keeps φ) (prune_keeps ψ)
  | .letin e xs φ ψ => by
      have h1 := prune_keeps φ; have h2 := prune_keeps ψ
      unfold PK at *
      simp only [prune, Efc.Pol.lets, LetsOk, ops, h1.2.2, h2.2.2]
      exact ⟨(h1.1.append h2.1).cons_cons e, fun ⟨a, b, c, d⟩ => ⟨a, b, h1.2.1 c, h2.2.1 d⟩, trivial⟩
  | .note h φ => by
      have hφ := prune_keeps φ
      unfold PK at *
      unfold prune
      split
      · rename_i e xs χ ψ
        have h1 := prune_keeps χ; have h2 := prune_keeps ψ
        unfold PK at h1 h2
        simp only
        split
        · simp only [Efc.Pol.lets, LetsOk, ops, h1.2.2, h2.2.2]
          exact ⟨(h1.1.append h2.1).cons_cons e, fun ⟨a, b, c, d⟩ => ⟨a, b, h1.2.1 c, h2.2.1 d⟩, trivial⟩
        · simp only [Efc.Pol.lets, LetsOk, ops, h2.2.2]
          exact ⟨(h2.1.trans (List.sublist_append_right _ _)).cons e, fun ⟨_, _, _, d⟩ => h2.2.1 d, trivial⟩
      · simpa [Efc.Pol.lets, LetsOk, ops] using hφ

theorem keeps_prune {φ : MFOTL} (hk : Keeps φ) : Keeps (prune φ) := by
  obtain ⟨h1, h2, h3⟩ := prune_keeps φ
  refine ⟨?_, h2 hk.ok, h1.nodup hk.names⟩
  rw [fv_frees, h3, ← fv_frees]; exact hk.closed

/-! ## `choose` -/

theorem subs_eq {x : String} {s : Term} : ∀ ts : List Term, Term.subs x s ts = ts.map (Term.sub x s)
  | [] => rfl
  | t :: ts => by simp only [Term.subs, List.map_cons, subs_eq ts]

/-- `y` is free in the result of putting `s` for `x` in something with the free variables `F`. -/
def Sb (x : String) (F S : Set String) (y : String) : Prop := (y ∈ F ∧ y ≠ x) ∨ y ∈ S

theorem frees_tsub {x : String} {s : Term} : ∀ t : Term, ∀ y ∈ (Term.sub x s t).frees, Sb x t.frees s.frees y
  | .var z => by
      unfold Term.sub; split
      · exact fun y hy => .inr hy
      · rename_i hz; intro w hw; simp only [ops, Set.mem_singleton_iff] at hw; subst hw
        exact .inl ⟨by simp [ops], hz⟩
  | .const _ => by simp [Term.sub, ops]
  | .app f ts => by
      have ih : ∀ t ∈ ts, ∀ y ∈ (Term.sub x s t).frees, Sb x t.frees s.frees y := fun t _ => frees_tsub t
      intro y hy
      simp only [Term.sub, ops, subs_eq, List.mem_map, Set.mem_setOf_eq] at hy
      obtain ⟨_, ⟨t, ht, rfl⟩, hy⟩ := hy
      rcases ih t ht y hy with ⟨h, hx⟩ | h
      · exact .inl ⟨by simp only [ops, Set.mem_setOf_eq]; exact ⟨t, ht, h⟩, hx⟩
      · exact .inr h

theorem nofree {x : String} {φ : MFOTL} {S : Set String} (h : (!(fvL φ).contains x && aggOk φ) = true) :
    ∀ y ∈ φ.frees, Sb x φ.frees S y := fun y hy => by
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_any_beq, List.any_eq_false, beq_iff_eq] at h
  exact .inl ⟨hy, fun hx => h.1 _ (mem_fvL.2 hy) hx.symm⟩

/-- What `sub` keeps. -/
theorem sub_keeps {x : String} {s : Term} : ∀ {φ φ' : MFOTL}, sub x s φ = some φ' →
    Efc.Pol.lets φ' = Efc.Pol.lets φ ∧ (LetsOk φ → LetsOk φ') ∧ ∀ y ∈ φ'.frees, Sb x φ.frees s.frees y := by
  intro φ
  induction φ with
  | top =>
    intro φ' h; unfold sub at h; split at h
    · rename_i hc; cases h; exact ⟨rfl, id, nofree hc⟩
    · cases h
  | agg =>
    intro φ' h; unfold sub at h; split at h
    · rename_i hc; cases h; exact ⟨rfl, id, nofree hc⟩
    · cases h
  | pred e ts =>
    intro φ' h; unfold sub at h; split at h
    · rename_i hc; cases h; exact ⟨rfl, id, nofree hc⟩
    · dsimp only at h; cases h
      refine ⟨rfl, fun _ => trivial, ?_⟩
      intro y hy
      simp only [ops, subs_eq, List.mem_map, Set.mem_setOf_eq] at hy
      obtain ⟨_, ⟨t, ht, rfl⟩, hy⟩ := hy
      rcases frees_tsub t y hy with ⟨h, hx⟩ | h
      · exact .inl ⟨by simp only [ops, Set.mem_setOf_eq]; exact ⟨t, ht, h⟩, hx⟩
      · exact .inr h
  | eq t c =>
    intro φ' h; unfold sub at h; split at h
    · rename_i hc; cases h; exact ⟨rfl, id, nofree hc⟩
    · cases t with
      | app f ts =>
        dsimp only at h; cases h; refine ⟨rfl, fun _ => trivial, ?_⟩
        intro y hy
        exact frees_tsub (x := x) (s := s) (.app f ts) y (by simpa [Term.sub, ops] using hy)
      | var z =>
        dsimp only at h
        cases s with
        | var w =>
          dsimp only at h; split at h
          · cases h; refine ⟨rfl, fun _ => trivial, ?_⟩
            intro y hy; exact .inr (by simpa [ops] using hy)
          · cases h
        | _ => cases h
      | const _ => cases h
  | neg φ ih | note _ φ ih | prev _ φ ih | next _ φ ih =>
    intro φ' h; unfold sub at h; split at h
    · rename_i hc; cases h; exact ⟨rfl, id, nofree hc⟩
    · dsimp only at h
      obtain ⟨φ₁, h1, rfl⟩ := Option.map_eq_some_iff.1 h
      obtain ⟨a, b, c⟩ := ih h1
      simp only [Efc.Pol.lets, LetsOk, ops]; exact ⟨a, b, c⟩
  | ex z φ ih =>
    intro φ' h; unfold sub at h; split at h
    · rename_i hc; cases h; exact ⟨rfl, id, nofree hc⟩
    · dsimp only at h; split at h
      · cases h
      · obtain ⟨φ₁, h1, rfl⟩ := Option.map_eq_some_iff.1 h
        obtain ⟨a, b, c⟩ := ih h1
        refine ⟨a, b, ?_⟩
        simp only [ops]; intro y ⟨hy, hz⟩
        rcases c y hy with ⟨h, hx⟩ | h
        · exact .inl ⟨⟨h, hz⟩, hx⟩
        · exact .inr h
  | and φ ψ ih1 ih2 | since _ φ ψ ih1 ih2 | «until» _ φ ψ ih1 ih2 =>
    intro φ' h; unfold sub at h; split at h
    · rename_i hc; cases h; exact ⟨rfl, id, nofree hc⟩
    · dsimp only at h
      obtain ⟨φ₁, h1, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨ψ₁, h2, rfl⟩ := Option.map_eq_some_iff.1 h
      obtain ⟨a, b, c⟩ := ih1 h1; obtain ⟨a', b', c'⟩ := ih2 h2
      simp only [Efc.Pol.lets, LetsOk, ops, a, a']
      refine ⟨trivial, fun ⟨u, w⟩ => ⟨b u, b' w⟩, ?_⟩
      intro y hy; rcases hy with hy | hy
      · rcases c y hy with ⟨h, hx⟩ | h; exacts [.inl ⟨.inl h, hx⟩, .inr h]
      · rcases c' y hy with ⟨h, hx⟩ | h; exacts [.inl ⟨.inr h, hx⟩, .inr h]
  | letin e xs φ ψ _ ih2 =>
    intro φ' h; unfold sub at h; split at h
    · rename_i hc; cases h; exact ⟨rfl, id, nofree hc⟩
    · dsimp only at h
      obtain ⟨ψ₁, h2, rfl⟩ := Option.map_eq_some_iff.1 h
      obtain ⟨a, b, c⟩ := ih2 h2
      simp only [Efc.Pol.lets, LetsOk, ops, a]
      exact ⟨trivial, fun ⟨u, w, y, z⟩ => ⟨u, w, y, b z⟩, c⟩

/-- `φ'` keeps what `φ` has: its LETs, `LetsOk`, and no new free variables. -/
def VK (φ' φ : MFOTL) : Prop := Efc.Pol.lets φ' = Efc.Pol.lets φ ∧ (LetsOk φ → LetsOk φ') ∧ φ'.frees ⊆ φ.frees

theorem VK.refl {φ : MFOTL} : VK φ φ := ⟨rfl, id, subset_rfl⟩
theorem VK.trans {a b c : MFOTL} (h1 : VK a b) (h2 : VK b c) : VK a c :=
  ⟨h1.1.trans h2.1, fun h => h1.2.1 (h2.2.1 h), h1.2.2.trans h2.2.2⟩
theorem VK.note {a b : MFOTL} (h : String) (g : VK a b) : VK (.note h a) (.note h b) := by
  simpa [VK, Efc.Pol.lets, LetsOk, ops] using g
theorem VK.neg {a b : MFOTL} (g : VK a b) : VK (.neg a) (.neg b) := by simpa [VK, Efc.Pol.lets, LetsOk, ops] using g
theorem VK.prev {a b : MFOTL} (i) (g : VK a b) : VK (.prev i a) (.prev i b) := by simpa [VK, Efc.Pol.lets, LetsOk, ops] using g
theorem VK.next {a b : MFOTL} (i) (g : VK a b) : VK (.next i a) (.next i b) := by simpa [VK, Efc.Pol.lets, LetsOk, ops] using g
theorem VK.ex {a b : MFOTL} (x) (g : VK a b) : VK (.ex x a) (.ex x b) := by
  refine ⟨by simpa [Efc.Pol.lets] using g.1, by simpa [LetsOk] using g.2.1, ?_⟩
  simp only [ops]; exact Set.diff_subset_diff_left g.2.2
theorem VK.and {a b c d : MFOTL} (g1 : VK a b) (g2 : VK c d) : VK (.and a c) (.and b d) := by
  refine ⟨by simp [Efc.Pol.lets, g1.1, g2.1], fun ⟨u, w⟩ => ⟨g1.2.1 u, g2.2.1 w⟩, ?_⟩
  simp only [ops]; exact Set.union_subset_union g1.2.2 g2.2.2
theorem VK.since {a b c d : MFOTL} (i) (g1 : VK a b) (g2 : VK c d) : VK (.since i a c) (.since i b d) := by
  refine ⟨by simp [Efc.Pol.lets, g1.1, g2.1], fun ⟨u, w⟩ => ⟨g1.2.1 u, g2.2.1 w⟩, ?_⟩
  simp only [ops]; exact Set.union_subset_union g1.2.2 g2.2.2
theorem VK.until {a b c d : MFOTL} (i) (g1 : VK a b) (g2 : VK c d) : VK (.«until» i a c) (.«until» i b d) := by
  refine ⟨by simp [Efc.Pol.lets, g1.1, g2.1], fun ⟨u, w⟩ => ⟨g1.2.1 u, g2.2.1 w⟩, ?_⟩
  simp only [ops]; exact Set.union_subset_union g1.2.2 g2.2.2
theorem VK.letin {a b c d : MFOTL} (e xs) (g1 : VK a b) (g2 : VK c d) : VK (.letin e xs a c) (.letin e xs b d) := by
  refine ⟨by simp [Efc.Pol.lets, g1.1, g2.1], fun ⟨u, n, w, z⟩ => ⟨fun x hx => u x (g1.2.2 hx), n, g1.2.1 w, g2.2.1 z⟩, ?_⟩
  simp only [ops]; exact g2.2.2

/-- `put` keeps what the quantified formula has, for a term without variables. -/
theorem VK.put {t : Option Term} (ht : ∀ s ∈ t, s.frees = ∅) {x : String} {φ' φ₀ φ : MFOTL} (h : VK φ' φ)
    (h0 : VK φ₀ (.ex x φ)) : VK (Efc.Pol.put t x φ' φ₀) (.ex x φ) := by
  unfold Efc.Pol.put
  rcases hb : t.bind (fun t => sub x t φ') with _ | r
  · exact h0
  · simp only [Option.getD_some]
    obtain ⟨s, hs, hr⟩ := Option.bind_eq_some_iff.1 hb
    obtain ⟨a, b, c⟩ := sub_keeps hr
    refine ⟨by rw [a, h.1]; rfl, fun hk => b (h.2.1 (by simpa [LetsOk] using hk)), fun y hy => ?_⟩
    rcases c y hy with ⟨h1, h2⟩ | h1
    · simp only [ops]; exact ⟨h.2.2 h1, h2⟩
    · rw [ht s hs] at h1; exact h1.elim

/-- The same for `FORALL`. -/
theorem VK.putAll {t : Option Term} (ht : ∀ s ∈ t, s.frees = ∅) {x : String} {φ' φ₀ φ : MFOTL} (k : String) (h : VK φ' φ)
    (h0 : VK φ₀ (.note k (.neg (.ex x (.neg φ))))) : VK (Efc.Pol.put t x φ' φ₀) (.note k (.neg (.ex x (.neg φ)))) := by
  have e : VK (.ex x (.neg φ)) (.note k (.neg (.ex x (.neg φ)))) := by simp [VK, Efc.Pol.lets, LetsOk, ops]
  have e' : VK (.note k (.neg (.ex x (.neg φ)))) (.ex x φ) := by simp [VK, Efc.Pol.lets, LetsOk, ops]
  unfold Efc.Pol.put
  rcases hb : t.bind (fun t => sub x t φ') with _ | r
  · exact h0
  · simp only [Option.getD_some]
    have := VK.put (t := t) (x := x) (φ₀ := .ex x φ) ht h VK.refl
    simp only [Efc.Pol.put, hb, Option.getD_some] at this
    exact ⟨this.1.trans e'.1.symm, fun hk => this.2.1 (e'.2.1 hk), this.2.2.trans (by simp [ops])⟩

theorem VK.noteL {a : MFOTL} {h : String} : VK (.note h a) a := by simp [VK, Efc.Pol.lets, LetsOk, ops]
theorem VK.noteR {a : MFOTL} {h : String} : VK a (.note h a) := by simp [VK, Efc.Pol.lets, LetsOk, ops]
theorem VK.negL {a : MFOTL} : VK (.neg a) a := by simp [VK, Efc.Pol.lets, LetsOk, ops]
theorem VK.allR {a : MFOTL} {h : String} {x : String} : VK (.ex x (.neg a)) (.note h (.neg (.ex x (.neg a)))) := by
  simp [VK, Efc.Pol.lets, LetsOk, ops]

/-- **`values` keeps the LETs, `LetsOk` and adds no free variables**, if the terms it puts have no variables and `weak`
    keeps them too. -/
theorem values_keeps {pick : Pick} {weak : Weak} (hp : ∀ T x φ, ∀ t ∈ pick T x φ, t.frees = ∅)
    (hw : ∀ {x φ χ}, weak x φ = some χ → VK χ (.ex x φ)) {C T s need p} (φ : MFOTL) :
    VK (values pick weak C T s need p φ) φ := by
  fun_induction values pick weak C T s need p φ
  case case1 h x φ φ' _ ih => exact (VK.put (hp _ _ _) ih (VK.noteL.trans (VK.ex x ih))).trans VK.noteR
  case case2 h x φ φ' _ _ ih =>
    rcases hw' : weak x φ' with _ | χ
    · exact VK.note h (VK.ex x ih)
    · simp only [Option.getD_some]; exact ((hw hw').trans (VK.ex x ih)).trans VK.noteR
  case case3 h x φ φ' _ _ ih => exact VK.note h (VK.ex x ih)
  case case4 h x φ φ' _ ih => exact VK.putAll (hp _ _ _) h ih (VK.note h (VK.neg (VK.ex x (VK.neg ih))))
  case case5 h x φ φ' _ _ ih =>
    rcases hw' : weak x (nt φ') with _ | χ
    · exact VK.note h (VK.neg (VK.ex x (VK.neg ih)))
    · simp only [Option.map_some, Option.getD_some, nt]
      exact ((VK.noteL.trans VK.negL).trans ((hw hw').trans (VK.ex x (VK.noteL.trans (VK.neg ih))))).trans VK.allR
  case case6 h x φ φ' _ _ ih => exact VK.note h (VK.neg (VK.ex x (VK.neg ih)))
  case case7 h φ _ _ ih => exact VK.note h ih
  case case8 ih => exact VK.neg ih
  case case9 x φ ih => exact VK.ex x ih
  case case10 i φ ih => exact VK.prev i ih
  case case11 i φ ih => exact VK.next i ih
  case case12 φ ψ l r ih2 ih1 => exact VK.and ih2 ih1
  all_goals first
    | exact VK.refl
    | exact VK.and ‹_› ‹_›
    | exact VK.since _ ‹_› ‹_›
    | exact VK.until _ ‹_› ‹_›
    | exact VK.letin _ _ VK.refl ‹_›
    | exact VK.letin _ _ ‹_› ‹_›

theorem zero_closed : ∀ T x φ, ∀ t ∈ zero T x φ, t.frees = ∅ := by
  intro T x φ t ht
  simp only [zero, Option.mem_def, Option.map_eq_some_iff] at ht
  obtain ⟨ty, _, rfl⟩ := ht
  cases ty <;> simp [ops]

theorem keeps_choose {C T φ φ'} (h : choose zero C T φ = some φ') (hk : Keeps φ) : Keeps φ' := by
  unfold choose at h
  simp only at h
  split at h
  · cases h
  · cases h
    have hv : VK (chosen zero (fun _ _ => none) C T φ) φ := by
      unfold chosen; split
      · rename_i h' ψ _
        have := values_keeps (pick := zero) (weak := fun _ _ => none) zero_closed (by intro _ _ _ h; cases h)
          (C := C) (T := T) (s := none) (need := !fit C true ψ) (p := true) ψ
        exact VK.note h' (VK.neg (VK.until _ VK.refl (VK.neg this)))
      · exact values_keeps zero_closed (by intro _ _ _ h; cases h) φ
    refine ⟨?_, hv.2.1 hk.ok, hv.1 ▸ hk.names⟩
    have hc := hk.closed; rw [fv_frees] at hc ⊢; exact Set.subset_empty_iff.1 (hc ▸ hv.2.2)

/-! ## `flattens` -/

theorem foldr_flStep {b : MFOTL} (hb : Efc.Pol.lets b = [] ∧ LetsOk b) : ∀ l : List (Term × String × Bool),
    Efc.Pol.lets (l.foldr flStep b) = [] ∧ LetsOk (l.foldr flStep b)
  | [] => hb
  | p :: l => by
    have ih := foldr_flStep hb l
    simp only [List.foldr_cons]
    unfold flStep; split
    · exact ih
    · simp only [Efc.Pol.lets, LetsOk, List.nil_append, true_and, _root_.and_true]; exact ih

theorem flatBy_nolets {ys : List String} {bs : List Bool} {e : String} {ts : List Term} :
    Efc.Pol.lets (flatBy ys bs e ts) = [] ∧ LetsOk (flatBy ys bs e ts) := by
  unfold flatBy; split
  · simp [Efc.Pol.lets, LetsOk]
  · exact foldr_flStep (by simp [Efc.Pol.lets, LetsOk]) _

theorem flatA_nolets {ys : List String} {e : String} {ts : List Term} :
    Efc.Pol.lets (flatA ys e ts) = [] ∧ LetsOk (flatA ys e ts) := flatBy_nolets

theorem flats_keeps {ys keep} (hn : ys.Nodup) : ∀ (c : Bool) (φ : MFOTL),
    Efc.Pol.lets (flats ys keep c φ) = Efc.Pol.lets φ ∧ (LetsOk φ → LetsOk (flats ys keep c φ)) := by
  intro c φ
  fun_induction flats ys keep c φ <;>
    simp_all [Efc.Pol.lets, LetsOk, flatA_nolets, Flat.flats_frees hn]

theorem keeps_flatten {keep φ φ'} (h : flatten keep φ = some φ') (hk : Keeps φ) : Keeps φ' := by
  unfold flatten at h
  simp only at h
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    cases h
    obtain ⟨a, b⟩ := flats_keeps (keep := keep) hc.1.2 false φ
    refine ⟨?_, b hk.ok, a ▸ hk.names⟩
    rw [fv_frees, Flat.flats_frees hc.1.2, ← fv_frees]; exact hk.closed
  · cases h

theorem keeps_flattens {can φ φ'} (h : φ' ∈ flattens can φ) (hk : Keeps φ) : Keeps φ' := by
  unfold flattens at h
  simp only [List.mem_append, Option.mem_toList, Option.mem_def] at h
  rcases h with h | h <;> exact keeps_flatten h hk

/-! ## `simple` -/

/-- `φ'` has at most the LETs of `φ`, in some order, `LetsOk` if `φ` has it, and no new free variables. -/
def SK (φ' φ : MFOTL) : Prop := (Efc.Pol.lets φ').Subperm (Efc.Pol.lets φ) ∧ (LetsOk φ → LetsOk φ') ∧ φ'.frees ⊆ φ.frees

theorem SK.refl {φ : MFOTL} : SK φ φ := ⟨List.Subperm.refl _, id, subset_rfl⟩
theorem SK.trans {a b c : MFOTL} (h1 : SK a b) (h2 : SK b c) : SK a c :=
  ⟨h1.1.trans h2.1, fun h => h1.2.1 (h2.2.1 h), h1.2.2.trans h2.2.2⟩
theorem SK.keeps {a b : MFOTL} (h : SK a b) (hk : Keeps b) : Keeps a := by
  refine ⟨?_, h.2.1 hk.ok, ?_⟩
  · have hc := hk.closed; rw [fv_frees] at hc ⊢; exact Set.subset_empty_iff.1 (hc ▸ h.2.2)
  · obtain ⟨l, hp, hs⟩ := h.1; exact hp.nodup_iff.1 (hs.nodup hk.names)
theorem SK.note {a b : MFOTL} (k : String) (g : SK a b) : SK (.note k a) (.note k b) := by
  simpa [SK, Efc.Pol.lets, LetsOk, ops] using g
theorem SK.noteL {a b : MFOTL} {k : String} (g : SK a b) : SK (.note k a) b := by
  simpa [SK, Efc.Pol.lets, LetsOk, ops] using g
theorem SK.neg {a b : MFOTL} (g : SK a b) : SK (.neg a) (.neg b) := by simpa [SK, Efc.Pol.lets, LetsOk, ops] using g
theorem SK.prev {a b : MFOTL} (i) (g : SK a b) : SK (.prev i a) (.prev i b) := by simpa [SK, Efc.Pol.lets, LetsOk, ops] using g
theorem SK.next {a b : MFOTL} (i) (g : SK a b) : SK (.next i a) (.next i b) := by simpa [SK, Efc.Pol.lets, LetsOk, ops] using g
theorem SK.ex {a b : MFOTL} (x) (g : SK a b) : SK (.ex x a) (.ex x b) := by
  refine ⟨by simpa [Efc.Pol.lets] using g.1, by simpa [LetsOk] using g.2.1, ?_⟩
  simp only [ops]; exact Set.diff_subset_diff_left g.2.2
theorem SK.two {a b c d : MFOTL} {f : MFOTL → MFOTL → MFOTL}
    (hl : ∀ a b, Efc.Pol.lets (f a b) = Efc.Pol.lets a ++ Efc.Pol.lets b) (ho : ∀ a b, LetsOk (f a b) ↔ LetsOk a ∧ LetsOk b)
    (hf : ∀ a b, (f a b).frees = a.frees ∪ b.frees) (g1 : SK a b) (g2 : SK c d) : SK (f a c) (f b d) := by
  refine ⟨by rw [hl, hl]; exact g1.1.append g2.1, fun h => (ho _ _).2 ⟨g1.2.1 ((ho _ _).1 h).1, g2.2.1 ((ho _ _).1 h).2⟩, ?_⟩
  rw [hf, hf]; exact Set.union_subset_union g1.2.2 g2.2.2
theorem SK.and {a b c d : MFOTL} (g1 : SK a b) (g2 : SK c d) : SK (.and a c) (.and b d) :=
  SK.two (f := .and) (fun _ _ => rfl) (fun _ _ => Iff.rfl) (fun _ _ => rfl) g1 g2
theorem SK.since {a b c d : MFOTL} (i) (g1 : SK a b) (g2 : SK c d) : SK (.since i a c) (.since i b d) :=
  SK.two (f := .since i) (fun _ _ => rfl) (fun _ _ => Iff.rfl) (fun _ _ => rfl) g1 g2
theorem SK.until {a b c d : MFOTL} (i) (g1 : SK a b) (g2 : SK c d) : SK (.«until» i a c) (.«until» i b d) :=
  SK.two (f := .«until» i) (fun _ _ => rfl) (fun _ _ => Iff.rfl) (fun _ _ => rfl) g1 g2
theorem SK.letin {a b c d : MFOTL} (e xs) (g1 : SK a b) (g2 : SK c d) : SK (.letin e xs a c) (.letin e xs b d) := by
  refine ⟨by simp only [Efc.Pol.lets, List.subperm_cons]; exact g1.1.append g2.1,
    fun ⟨u, n, w, z⟩ => ⟨fun x hx => u x (g1.2.2 hx), n, g1.2.1 w, g2.2.1 z⟩, ?_⟩
  simp only [ops]; exact g2.2.2

theorem sk_top {φ : MFOTL} : SK .top φ := ⟨List.nil_subperm, fun _ => trivial, by simp [ops]⟩
theorem sk_cst {b : Bool} {φ : MFOTL} : SK (cst b) φ := by
  unfold cst tt ff; split
  · exact sk_top.noteL
  · exact (show SK (.neg .top) φ from ⟨List.nil_subperm, fun _ => trivial, by simp [ops]⟩).noteL
theorem sk_tt {φ : MFOTL} : SK tt φ := sk_cst (b := true)
theorem sk_ff {φ : MFOTL} : SK ff φ := sk_cst (b := false)

/-- The parts `L` of `φ`. -/
def LS (L : List MFOTL) (φ : MFOTL) : Prop :=
  (L.flatMap Efc.Pol.lets).Subperm (Efc.Pol.lets φ) ∧ (LetsOk φ → ∀ x ∈ L, LetsOk x) ∧ ∀ x ∈ L, x.frees ⊆ φ.frees

theorem flatMap_sub {f : MFOTL → List String} : ∀ {L' L : List MFOTL}, L'.Sublist L → (L'.flatMap f).Sublist (L.flatMap f)
  | _, _, .slnil => .slnil
  | _, _, .cons a h => by simpa using (flatMap_sub h).trans (List.sublist_append_right _ _)
  | _, _, .cons₂ a h => by simpa using (flatMap_sub h).append_left (f a)

theorem LS.sub {L' L : List MFOTL} {φ : MFOTL} (s : L'.Sublist L) (h : LS L φ) : LS L' φ :=
  ⟨(flatMap_sub s).subperm.trans h.1, fun k x hx => h.2.1 k x (s.subset hx), fun x hx => h.2.2 x (s.subset hx)⟩

theorem conj_parts : ∀ L : List MFOTL, Efc.Pol.lets (conj L) = L.flatMap Efc.Pol.lets ∧
    ((∀ x ∈ L, LetsOk x) → LetsOk (conj L)) ∧ ∀ y ∈ (conj L).frees, ∃ x ∈ L, y ∈ x.frees
  | [] => by simp [conj, Efc.Pol.lets, LetsOk, ops]
  | [a] => by simp [conj]
  | a :: b :: L => by
    obtain ⟨h1, h2, h3⟩ := conj_parts (b :: L)
    refine ⟨by simp only [conj, Efc.Pol.lets, h1, List.flatMap_cons], fun h => ⟨h a (by simp), h2 fun x hx => h x (by simp [hx])⟩, ?_⟩
    intro y hy; simp only [conj, ops] at hy
    rcases hy with hy | hy
    · exact ⟨a, by simp, hy⟩
    · obtain ⟨x, hx, hy⟩ := h3 y hy; exact ⟨x, List.mem_cons_of_mem _ hx, hy⟩

theorem disj_parts : ∀ L : List MFOTL, Efc.Pol.lets (disj L) = L.flatMap Efc.Pol.lets ∧
    ((∀ x ∈ L, LetsOk x) → LetsOk (disj L)) ∧ ∀ y ∈ (disj L).frees, ∃ x ∈ L, y ∈ x.frees
  | [] => by simp [disj, Lang.Formula.bot, Efc.Pol.lets, LetsOk, ops]
  | [a] => by simp [disj]
  | a :: b :: L => by
    obtain ⟨h1, h2, h3⟩ := disj_parts (b :: L)
    refine ⟨by simp only [disj, Lang.Formula.or, Efc.Pol.lets, h1, List.flatMap_cons],
      fun h => ⟨h a (by simp), h2 fun x hx => h x (by simp [hx])⟩, ?_⟩
    intro y hy; simp only [disj, Lang.Formula.or, ops] at hy
    rcases hy with hy | hy
    · exact ⟨a, by simp, hy⟩
    · obtain ⟨x, hx, hy⟩ := h3 y hy; exact ⟨x, List.mem_cons_of_mem _ hx, hy⟩

theorem sk_of_parts {χ φ : MFOTL} {L : List MFOTL} (h : LS L φ) (p : Efc.Pol.lets χ = L.flatMap Efc.Pol.lets ∧
    ((∀ x ∈ L, LetsOk x) → LetsOk χ) ∧ ∀ y ∈ χ.frees, ∃ x ∈ L, y ∈ x.frees) : SK χ φ :=
  ⟨p.1 ▸ h.1, fun k => p.2.1 (h.2.1 k), fun y hy => by obtain ⟨x, hx, hy⟩ := p.2.2 y hy; exact h.2.2 x hx hy⟩

theorem sk_join {p : Bool} {L : List MFOTL} {φ : MFOTL} (h : LS L φ) : SK (join p L) φ := by
  unfold join; split
  · exact sk_cst
  · rename_i a; exact sk_of_parts h (by simp)
  · split
    · exact (sk_of_parts h (conj_parts _)).noteL
    · exact (sk_of_parts h (disj_parts _)).noteL

theorem ands_parts : ∀ b : MFOTL, (ands b).flatMap Efc.Pol.lets = Efc.Pol.lets b ∧
    (LetsOk b → ∀ x ∈ ands b, LetsOk x) ∧ ∀ x ∈ ands b, x.frees ⊆ b.frees := by
  intro b; fun_induction ands b with
  | case1 a b ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    refine ⟨by simp [Efc.Pol.lets, h1], fun ⟨u, w⟩ x hx => ?_, fun x hx => ?_⟩
    · rcases List.mem_cons.1 hx with rfl | hx; exacts [u, h2 w x hx]
    · rcases List.mem_cons.1 hx with rfl | hx
      · simp only [ops]; exact Set.subset_union_left
      · simp only [ops]; exact (h3 x hx).trans Set.subset_union_right
  | case2 => simp

theorem ors_parts : ∀ b : MFOTL, (ors b).flatMap Efc.Pol.lets = Efc.Pol.lets b ∧
    (LetsOk b → ∀ x ∈ ors b, LetsOk x) ∧ ∀ x ∈ ors b, x.frees ⊆ b.frees := by
  intro b; fun_induction ors b with
  | case1 a b ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    refine ⟨by simp [Efc.Pol.lets, h1], fun ⟨u, w⟩ x hx => ?_, fun x hx => ?_⟩
    · rcases List.mem_cons.1 hx with rfl | hx; exacts [u, h2 w x hx]
    · rcases List.mem_cons.1 hx with rfl | hx
      · simp only [ops]; exact Set.subset_union_left
      · simp only [ops]; exact (h3 x hx).trans Set.subset_union_right
  | case2 => simp

theorem sk_junct {p : Bool} {h : String} {L : List MFOTL} {φ : MFOTL} (hL : LS L φ) : SK (junct p h L φ) φ := by
  unfold junct; split
  · exact sk_cst
  · dsimp only; split
    · exact sk_join (hL.sub List.filter_sublist)
    · exact SK.refl

theorem sk_junctA {h : String} {a b : MFOTL} : SK (junct true h (a :: ands b) (.note h (.and a b))) (.note h (.and a b)) := by
  obtain ⟨h1, h2, h3⟩ := ands_parts b
  refine sk_junct ⟨by simp only [Efc.Pol.lets, List.flatMap_cons, h1]; exact List.Subperm.refl _, fun ⟨u, w⟩ x hx => ?_, fun x hx => ?_⟩
  · rcases List.mem_cons.1 hx with rfl | hx; exacts [u, h2 w x hx]
  · rcases List.mem_cons.1 hx with rfl | hx
    · simp only [ops]; exact Set.subset_union_left
    · simp only [ops]; exact (h3 x hx).trans Set.subset_union_right

theorem sk_junctO {h : String} {a b : MFOTL} :
    SK (junct false h (a :: ors b) (.note h (.neg (.and (.neg a) (.neg b))))) (.note h (.neg (.and (.neg a) (.neg b)))) := by
  obtain ⟨h1, h2, h3⟩ := ors_parts b
  refine sk_junct ⟨by simp only [Efc.Pol.lets, List.flatMap_cons, h1]; exact List.Subperm.refl _, fun ⟨u, w⟩ x hx => ?_, fun x hx => ?_⟩
  · rcases List.mem_cons.1 hx with rfl | hx; exacts [u, h2 w x hx]
  · rcases List.mem_cons.1 hx with rfl | hx
    · simp only [ops]; exact Set.subset_union_left
    · simp only [ops]; exact (h3 x hx).trans Set.subset_union_right

theorem sk_quant {x : String} {ψ φ : MFOTL} (H : (Efc.Pol.lets ψ).Subperm (Efc.Pol.lets φ) ∧ (LetsOk φ → LetsOk ψ) ∧
    ψ.frees \ {x} ⊆ φ.frees) : SK (quant x ψ φ) φ := by
  unfold quant; split
  · exact sk_cst
  · split
    · exact SK.refl
    · rename_i hc
      simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, List.contains_eq_any_beq, List.any_eq_true, beq_iff_eq,
        not_exists, not_and] at hc
      refine ⟨H.1, H.2.1, fun y hy => H.2.2 ⟨hy, fun hx => ?_⟩⟩
      rw [Set.mem_singleton_iff] at hx; subst hx; exact hc.1 _ (mem_fvL.2 hy) rfl

theorem sk_quant1 {h x} {ψ : MFOTL} : SK (quant x ψ (.note h (.ex x ψ))) (.note h (.ex x ψ)) :=
  sk_quant ⟨by simp only [Efc.Pol.lets]; exact List.Subperm.refl _, by simp [LetsOk], by simp [ops]⟩
theorem sk_quant2 {h x} {ψ : MFOTL} :
    SK (quant x ψ (.note h (.neg (.ex x (.neg ψ))))) (.note h (.neg (.ex x (.neg ψ)))) :=
  sk_quant ⟨by simp only [Efc.Pol.lets]; exact List.Subperm.refl _, by simp [LetsOk], by simp [ops]⟩

theorem sk_impl {h} {a b : MFOTL} : SK (impl a b (.note h (.neg (.and a (.neg b))))) (.note h (.neg (.and a (.neg b)))) := by
  unfold impl; split
  · exact sk_tt
  · exact sk_tt
  · exact ⟨by simpa [Efc.Pol.lets] using (List.sublist_append_right _ _).subperm, fun k => by simp_all [LetsOk],
      by simp only [ops]; exact Set.subset_union_right⟩
  · exact ⟨by simpa [nt, Efc.Pol.lets] using (List.sublist_append_left _ _).subperm, fun k => by simp_all [nt, LetsOk],
      by simp only [nt, ops]; exact Set.subset_union_left⟩
  · exact SK.refl

theorem sk_span {I h} {a ψ : MFOTL} {f : MFOTL → MFOTL → MFOTL}
    (hl : Efc.Pol.lets (f a ψ) = Efc.Pol.lets a ++ Efc.Pol.lets ψ) (ho : LetsOk (f a ψ) ↔ LetsOk a ∧ LetsOk ψ)
    (hf : (f a ψ).frees = a.frees ∪ ψ.frees) : SK (span I a ψ (.note h (f a ψ))) (.note h (f a ψ)) := by
  have hr : SK ψ (.note h (f a ψ)) := ⟨by simpa [Efc.Pol.lets, hl] using (List.sublist_append_right _ _).subperm,
    fun k => ((ho).1 (by simpa [LetsOk] using k)).2, by simp only [ops, hf]; exact Set.subset_union_right⟩
  unfold span; split
  · exact sk_ff
  · split; exacts [sk_tt, SK.refl]
  · split; exacts [hr, sk_ff]
  · exact SK.refl

theorem sk_every {I h} {ψ φ : MFOTL} : SK (every I ψ (.note h φ)) (.note h φ) := by
  unfold every; split
  · exact sk_tt
  · split; exacts [sk_ff, SK.refl]
  · exact SK.refl

theorem sk_tidy (h : String) (ψ : MFOTL) : SK (tidy h ψ) (.note h ψ) := by
  fun_cases tidy h ψ
  all_goals first
    | exact sk_quant1 | exact sk_quant2 | exact sk_junctA | exact sk_junctO | exact sk_impl
    | exact sk_span rfl Iff.rfl rfl | exact sk_every | exact sk_cst | exact sk_tt | exact sk_ff | exact SK.refl

theorem sk_tidyAll : ∀ φ : MFOTL, SK (tidyAll φ) φ := by
  intro φ; fun_induction tidyAll φ with
  | case1 h φ ih => exact (sk_tidy h _).trans (SK.note h ih)
  | case2 φ ih => exact SK.neg ih
  | case3 x φ ih => exact SK.ex x ih
  | case4 i φ ih => exact SK.prev i ih
  | case5 i φ ih => exact SK.next i ih
  | case6 φ ψ ih1 ih2 => exact SK.and ih1 ih2
  | case7 i φ ψ ih1 ih2 => exact SK.since i ih1 ih2
  | case8 i φ ψ ih1 ih2 => exact SK.until i ih1 ih2
  | case9 e xs φ ψ ih1 ih2 => exact SK.letin e xs ih1 ih2
  | case10 => exact SK.refl

theorem sk_prune (φ : MFOTL) : SK (prune φ) φ :=
  ⟨(prune_keeps φ).1.subperm, (prune_keeps φ).2.1, (prune_keeps φ).2.2.subset⟩

theorem sk_simpleIn {φ φ' : MFOTL} (h : simpleIn φ = some φ') : SK φ' φ := by
  unfold simpleIn at h; simp only at h; split at h
  · cases h
  · cases h; exact (sk_prune _).trans (sk_tidyAll φ)

theorem sk_simple {φ φ' : MFOTL} (h : simple φ = some φ') : SK φ' φ := by
  unfold simple at h; split at h
  · cases h
  · split at h
    · obtain ⟨χ, h1, rfl⟩ := Option.map_eq_some_iff.1 h
      exact SK.note _ (SK.neg (SK.until _ SK.refl (SK.neg (sk_simpleIn h1))))
    · exact sk_simpleIn h

/-! ## `lift` -/

/-- A LET that `raise` takes out keeps `LetsOk`. -/
def LetOkL (l : Let) : Prop := (∀ x ∈ l.body.frees, x ∈ l.xs) ∧ l.xs.Nodup ∧ LetsOk l.body

def flat (ls : List Let) : List String := ls.flatMap fun l => l.nm :: Efc.Pol.lets l.body

theorem wrap_parts (X : MFOTL) : ∀ ls : List Let, Efc.Pol.lets (wrap ls X) = flat ls ++ Efc.Pol.lets X ∧
    (LetsOk (wrap ls X) ↔ (∀ l ∈ ls, LetOkL l) ∧ LetsOk X) ∧ (wrap ls X).frees = X.frees
  | [] => by simp [wrap, flat]
  | l :: ls => by
    obtain ⟨h1, h2, h3⟩ := wrap_parts X ls
    have e : wrap (l :: ls) X = .note l.note (.letin l.nm l.xs l.body (wrap ls X)) := rfl
    rw [e]; simp only [Efc.Pol.lets, LetsOk, ops, h1, h2, h3, flat, List.flatMap_cons, List.cons_append, List.append_assoc,
      List.forall_mem_cons, LetOkL]
    exact ⟨trivial, by tauto, trivial⟩

/-- What `raise` keeps. -/
def RI (φ : MFOTL) (ls : List Let) (φ' : MFOTL) : Prop :=
  (flat ls ++ Efc.Pol.lets φ').Perm (Efc.Pol.lets φ) ∧ (LetsOk φ → (∀ l ∈ ls, LetOkL l) ∧ LetsOk φ') ∧ φ'.frees = φ.frees

theorem RI.map {φ φ₁ : MFOTL} {ls : List Let} {f : MFOTL → MFOTL} (hl : ∀ a, Efc.Pol.lets (f a) = Efc.Pol.lets a)
    (ho : ∀ a, LetsOk (f a) ↔ LetsOk a) (hf : ∀ a b : MFOTL, a.frees = b.frees → (f a).frees = (f b).frees)
    (h : RI φ ls φ₁) : RI (f φ) ls (f φ₁) :=
  ⟨by rw [hl, hl]; exact h.1, fun k => by rw [ho] at k ⊢; exact h.2.1 k, hf _ _ h.2.2⟩

theorem perm_of_count {l₁ l₂ : List String} (h : ∀ a, l₁.count a = l₂.count a) : l₁.Perm l₂ := List.perm_iff_count.2 h

theorem RI.two {φ ψ φ₁ ψ₁ : MFOTL} {ls ks : List Let} {f : MFOTL → MFOTL → MFOTL}
    (hl : ∀ a b, Efc.Pol.lets (f a b) = Efc.Pol.lets a ++ Efc.Pol.lets b) (ho : ∀ a b, LetsOk (f a b) ↔ LetsOk a ∧ LetsOk b)
    (hf : ∀ a b, (f a b).frees = a.frees ∪ b.frees) (h1 : RI φ ls φ₁) (h2 : RI ψ ks ψ₁) : RI (f φ ψ) (ls ++ ks) (f φ₁ ψ₁) := by
  obtain ⟨p1, o1, f1⟩ := h1; obtain ⟨p2, o2, f2⟩ := h2
  refine ⟨perm_of_count fun a => ?_, fun k => ?_, by rw [hf, hf, f1, f2]⟩
  · have c1 := p1.count_eq a; have c2 := p2.count_eq a
    simp only [flat, List.flatMap_append, List.count_append, hl] at c1 c2 ⊢; omega
  · rw [ho] at k
    obtain ⟨o1a, o1b⟩ := o1 k.1; obtain ⟨o2a, o2b⟩ := o2 k.2
    refine ⟨fun l hl => ?_, (ho _ _).2 ⟨o1b, o2b⟩⟩
    rcases List.mem_append.1 hl with hl | hl; exacts [o1a l hl, o2a l hl]

theorem raise_two {φ ψ : MFOTL} {f : MFOTL → MFOTL → MFOTL} {ls : List Let} {φ' : MFOTL}
    (hl : ∀ a b, Efc.Pol.lets (f a b) = Efc.Pol.lets a ++ Efc.Pol.lets b) (ho : ∀ a b, LetsOk (f a b) ↔ LetsOk a ∧ LetsOk b)
    (hf : ∀ a b, (f a b).frees = a.frees ∪ b.frees)
    (ih1 : ∀ {ls φ'}, raise φ = some (ls, φ') → RI φ ls φ') (ih2 : ∀ {ls φ'}, raise ψ = some (ls, φ') → RI ψ ls φ')
    (hr : two f ψ (raise φ) (raise ψ) = some (ls, φ')) : RI (f φ ψ) ls φ' := by
  unfold two at hr; split at hr
  · rename_i ls₁ φ₁ ks ψ₁ e1 e2
    split at hr
    · cases hr; exact RI.two hl ho hf (ih1 e1) (ih2 e2)
    · cases hr
  · cases hr

theorem raise_keeps : ∀ {φ : MFOTL} {ls : List Let} {φ' : MFOTL}, raise φ = some (ls, φ') → RI φ ls φ' := by
  intro φ
  induction φ using raise.induct with
  | case1 h e xs φ ψ ls₁ φ₁ ks ψ₁ e2 e1 hfr ih1 ih2 =>
    intro ls φ' hr
    simp only [raise, e1, e2, hfr, if_true] at hr
    cases hr
    obtain ⟨p1, o1, f1⟩ := ih1 e1; obtain ⟨p2, o2, f2⟩ := ih2 e2
    refine ⟨perm_of_count fun a => ?_, fun k => ?_, ?_⟩
    · have c1 := p1.count_eq a; have c2 := p2.count_eq a
      simp only [flat, List.flatMap_append, List.flatMap_cons, List.count_append, List.count_cons,
        Efc.Pol.lets] at c1 c2 ⊢
      omega
    · simp only [LetsOk] at k
      obtain ⟨u, n, w, z⟩ := k
      obtain ⟨o1a, o1b⟩ := o1 w; obtain ⟨o2a, o2b⟩ := o2 z
      refine ⟨fun l hl => ?_, o2b⟩
      simp only [List.mem_append, List.mem_cons] at hl
      rcases hl with hl | rfl | hl
      · exact o1a l hl
      · exact ⟨fun x hx => u x (f1 ▸ hx), n, o1b⟩
      · exact o2a l hl
    · simp only [ops]; exact f2
  | case2 h e xs φ ψ ls₁ φ₁ ks ψ₁ e2 e1 hfr =>
    intro ls φ' hr; simp [raise, e1, e2, hfr] at hr
  | case3 h e xs φ ψ hn =>
    intro ls φ' hr; simp only [raise] at hr
    cases hr
  | case4 h φ hn ih =>
    intro ls φ' hr
    have hr' : raise (.note h φ) = (raise φ).map fun (ls, φ) => (ls, .note h φ) := by
      cases φ <;> first | rfl | exact absurd rfl (hn _ _ _ _)
    rw [hr'] at hr
    obtain ⟨⟨ls₁, φ₁⟩, e1, he⟩ := Option.map_eq_some_iff.1 hr
    cases he
    exact RI.map (f := .note h) (fun _ => rfl) (fun _ => Iff.rfl) (fun _ _ e => by simpa [ops] using e) (ih e1)
  | case5 φ ih =>
    intro ls φ' hr; simp only [raise] at hr
    obtain ⟨⟨ls₁, φ₁⟩, e1, he⟩ := Option.map_eq_some_iff.1 hr; cases he
    exact RI.map (f := .neg) (fun _ => rfl) (fun _ => Iff.rfl) (fun _ _ e => by simpa [ops] using e) (ih e1)
  | case6 x φ ih =>
    intro ls φ' hr; simp only [raise] at hr
    obtain ⟨⟨ls₁, φ₁⟩, e1, he⟩ := Option.map_eq_some_iff.1 hr; cases he
    exact RI.map (f := .ex x) (fun _ => rfl) (fun _ => Iff.rfl) (fun _ _ e => by simp [ops, e]) (ih e1)
  | case7 i φ ih =>
    intro ls φ' hr; simp only [raise] at hr
    obtain ⟨⟨ls₁, φ₁⟩, e1, he⟩ := Option.map_eq_some_iff.1 hr; cases he
    exact RI.map (f := .prev i) (fun _ => rfl) (fun _ => Iff.rfl) (fun _ _ e => by simpa [ops] using e) (ih e1)
  | case8 i φ ih =>
    intro ls φ' hr; simp only [raise] at hr
    obtain ⟨⟨ls₁, φ₁⟩, e1, he⟩ := Option.map_eq_some_iff.1 hr; cases he
    exact RI.map (f := .next i) (fun _ => rfl) (fun _ => Iff.rfl) (fun _ _ e => by simpa [ops] using e) (ih e1)
  | case9 φ ψ ih1 ih2 =>
    intro ls φ' hr; simp only [raise] at hr
    exact raise_two (f := .and) (fun _ _ => rfl) (fun _ _ => Iff.rfl) (fun _ _ => rfl) ih1 ih2 hr
  | case10 i φ ψ ih1 ih2 =>
    intro ls φ' hr; simp only [raise] at hr
    exact raise_two (f := .since i) (fun _ _ => rfl) (fun _ _ => Iff.rfl) (fun _ _ => rfl) ih1 ih2 hr
  | case11 i φ ψ ih1 ih2 =>
    intro ls φ' hr; simp only [raise] at hr
    exact raise_two (f := .«until» i) (fun _ _ => rfl) (fun _ _ => Iff.rfl) (fun _ _ => rfl) ih1 ih2 hr
  | case12 φ n1 n2 n3 n4 n5 n6 n7 n8 n9 =>
    intro ls φ' hr
    have : raise φ = some ([], φ) := by
      unfold raise; split <;> first | rfl | (exfalso; simp_all)
    rw [this] at hr; cases hr
    exact ⟨by simp [flat], fun k => ⟨by simp, k⟩, rfl⟩

theorem sk_lift : ∀ φ : MFOTL, SK (lift φ) φ := by
  intro φ; fun_induction lift φ
  case case1 h e xs φ ψ ls φ' hr hf ih =>
    obtain ⟨p1, o1, f1⟩ := raise_keeps hr
    obtain ⟨w1, w2, w3⟩ := wrap_parts (.note h (.letin e xs φ' (lift ψ))) ls
    refine ⟨?_, fun k => ?_, ?_⟩
    · rw [w1]; simp only [Efc.Pol.lets]
      refine List.perm_middle.subperm.trans ?_
      rw [List.subperm_cons, ← List.append_assoc]; exact p1.subperm.append ih.1
    · simp only [LetsOk] at k; obtain ⟨u, n, w, z⟩ := k
      obtain ⟨o1a, o1b⟩ := o1 w
      exact w2.2 ⟨o1a, ⟨fun x hx => u x (f1 ▸ hx), n, o1b, ih.2.1 z⟩⟩
    · rw [w3]; simp only [ops]; exact ih.2.2
  all_goals first
    | exact SK.note _ (SK.letin _ _ SK.refl ‹_›)
    | exact SK.note _ ‹_› | exact SK.neg ‹_› | exact SK.ex _ ‹_› | exact SK.prev _ ‹_› | exact SK.next _ ‹_›
    | exact SK.and ‹_› ‹_› | exact SK.since _ ‹_› ‹_› | exact SK.until _ ‹_› ‹_› | exact SK.refl

/-! ## `prepare` -/

theorem keeps_prepare {φ φ' : MFOTL} (h : prepare φ = some φ') (hk : Keeps φ) : Keeps φ' := by
  unfold prepare at h; simp only at h; split at h
  · cases h
  · cases h
    have hs : SK ((simple φ).getD φ) φ := by
      rcases e : simple φ with _ | χ
      · exact SK.refl
      · exact sk_simple e
    exact ((sk_lift _).trans hs).keeps hk

/-! ## `norm` -/

/-- The replacements of the uses of `e` in `φ` have no LET, and no free variable beyond those of the use. -/
def RA (e : String) (A : List Term → MFOTL) (φ : MFOTL) : Prop :=
  ∀ ts ∈ usesOf e φ, Efc.Pol.lets (A ts) = [] ∧ LetsOk (A ts) ∧ ∀ y ∈ (A ts).frees, ∃ t ∈ ts, y ∈ t.frees

theorem RA.use {e A φ ts} (h : RA e A φ) (hu : ts ∈ usesOf e φ) {k : String} : VK (A ts) (.note k (.pred e ts)) :=
  ⟨by simp [Efc.Pol.lets, (h ts hu).1], fun _ => (h ts hu).2.1,
    fun y hy => by simp only [ops, Set.mem_setOf_eq]; exact (h ts hu).2.2 y hy⟩

theorem replE_vk {e A} : ∀ φ : MFOTL, RA e A φ → VK (replE e A φ) φ := by
  intro φ
  fun_induction replE e A φ with
  | case1 h ts => intro hu; exact hu.use (by simp [usesOf])
  | case2 => intro _; exact VK.refl
  | case3 ts =>
    intro hu; have := (hu.use (k := "") (ts := ts) (by simp [usesOf]))
    exact ⟨by simpa [Efc.Pol.lets] using this.1, fun _ => this.2.1 trivial, by simpa [ops] using this.2.2⟩
  | case4 => intro _; exact VK.refl
  | case5 => intro _; exact VK.refl
  | case6 => intro _; exact VK.refl
  | case7 h φ _ ih => intro hu; exact VK.note h (ih (fun ts h => hu ts (by first | exact h | (simp only [usesOf]; exact h))))
  | case8 φ ih => intro hu; exact VK.neg (ih (fun ts h => hu ts (by first | exact h | (simp only [usesOf]; exact h))))
  | case9 x φ ih => intro hu; exact VK.ex x (ih (fun ts h => hu ts (by first | exact h | (simp only [usesOf]; exact h))))
  | case10 i φ ih => intro hu; exact VK.prev i (ih (fun ts h => hu ts (by first | exact h | (simp only [usesOf]; exact h))))
  | case11 i φ ih => intro hu; exact VK.next i (ih (fun ts h => hu ts (by first | exact h | (simp only [usesOf]; exact h))))
  | case12 ys op ts gs φ ih =>
    intro hu; have := ih (fun ts h => hu ts (by first | exact h | (simp only [usesOf]; exact h)))
    exact ⟨by simpa [Efc.Pol.lets] using this.1, by simpa [LetsOk] using this.2.1, by simp [ops]⟩
  | case13 φ ψ ih1 ih2 =>
    intro hu; unfold RA at hu; simp only [usesOf, List.mem_append] at hu
    exact VK.and (ih1 fun ts h => hu ts (.inl h)) (ih2 fun ts h => hu ts (.inr h))
  | case14 i φ ψ ih1 ih2 =>
    intro hu; unfold RA at hu; simp only [usesOf, List.mem_append] at hu
    exact VK.since i (ih1 fun ts h => hu ts (.inl h)) (ih2 fun ts h => hu ts (.inr h))
  | case15 i φ ψ ih1 ih2 =>
    intro hu; unfold RA at hu; simp only [usesOf, List.mem_append] at hu
    exact VK.until i (ih1 fun ts h => hu ts (.inl h)) (ih2 fun ts h => hu ts (.inr h))
  | case16 f xs φ ψ ih1 ih2 =>
    intro hu; unfold RA at hu; simp only [usesOf, List.mem_append] at hu
    exact VK.letin f xs (ih1 fun ts h => hu ts (.inl h)) (ih2 fun ts h => hu ts (.inr h))

/-- A replacement fit for every formula. -/
def RA' (A : List Term → MFOTL) : Prop :=
  ∀ ts, Efc.Pol.lets (A ts) = [] ∧ LetsOk (A ts) ∧ ∀ y ∈ (A ts).frees, ∃ t ∈ ts, y ∈ t.frees

theorem VK.sk {a b : MFOTL} (h : VK a b) : SK a b := ⟨h.1 ▸ List.Subperm.refl _, h.2.1, h.2.2⟩

theorem sk_letsUp (φ : MFOTL) : SK (letsUp φ) φ := by
  unfold letsUp; split
  · rename_i ls φ' hr
    obtain ⟨p, o, f⟩ := raise_keeps hr
    obtain ⟨w1, w2, w3⟩ := wrap_parts φ' ls
    exact ⟨by rw [w1]; exact p.subperm, fun k => w2.2 (o k), by rw [w3, f]⟩
  · exact SK.refl

/-! `flat` -/

theorem fold_frees_sub : ∀ (l : List (Term × String × Bool)) (b : MFOTL), ∀ y ∈ (l.foldr flStep b).frees,
    (y ∈ b.frees ∧ ∀ p ∈ l, p.2.2 = false → y ≠ p.2.1) ∨ ∃ p ∈ l, y ∈ p.1.frees
  | [], b => fun y hy => .inl ⟨hy, by simp⟩
  | p :: l, b => fun y hy => by
    simp only [List.foldr_cons] at hy
    have step : ∀ y ∈ (flStep p (l.foldr flStep b)).frees, (y ∈ (l.foldr flStep b).frees ∧
        (p.2.2 = false → y ≠ p.2.1)) ∨ y ∈ p.1.frees := by
      intro y hy
      by_cases hp : p.2.2 = true
      · simp only [flStep, hp, if_true] at hy; exact .inl ⟨hy, by simp [hp]⟩
      · simp [flStep, hp, ops] at hy
        rcases hy with ⟨(h | h) | h, hne⟩
        · exact absurd h hne
        · exact .inr h
        · exact .inl ⟨h, fun _ => hne⟩
    rcases step y hy with ⟨h, hne⟩ | h
    · rcases fold_frees_sub l b y h with ⟨h1, h2⟩ | ⟨q, hq, h⟩
      · refine .inl ⟨h1, fun q hq hq' => ?_⟩
        rcases List.mem_cons.1 hq with rfl | hq
        · exact hne hq'
        · exact h2 q hq hq'
      · exact .inr ⟨q, List.mem_cons_of_mem _ hq, h⟩
    · exact .inr ⟨p, by simp, h⟩

theorem flatBy_ra {ys : List String} {bs : List Bool} {e : String} : RA' (flatBy ys bs e) := by
  intro ts
  refine ⟨flatBy_nolets.1, flatBy_nolets.2, fun y hy => ?_⟩
  unfold flatBy at hy; split at hy
  · simpa [ops] using hy
  · rcases fold_frees_sub _ _ y hy with ⟨h1, h2⟩ | ⟨q, hq, h⟩
    · simp only [ops, Set.mem_setOf_eq, List.mem_map] at h1
      obtain ⟨_, ⟨q, hq, rfl⟩, h⟩ := h1
      unfold flSel at h; split at h
      · exact ⟨q.1, List.of_mem_zip hq |>.1, h⟩
      · rename_i hp; simp [ops] at h; exact absurd h (h2 q hq (by simpa using hp))
    · exact ⟨q.1, (List.of_mem_zip hq).1, h⟩

theorem vk_wrap_cons {l : Let} {ls ks : List Let} {β β' : MFOTL} (h : VK (wrap ks β') (wrap ls β)) :
    VK (wrap (l :: ks) β') (wrap (l :: ls) β) := by
  rw [LetMore.wrap_cons, LetMore.wrap_cons]; exact VK.note _ (VK.letin _ _ VK.refl h)

theorem flChain_vk {ys B} : ∀ (ls : List Let) (β : MFOTL),
    VK (wrap (flChain ys B ls β).1 (flChain ys B ls β).2) (wrap ls β)
  | [], β => VK.refl
  | l :: ls, β => by
    have ih := flChain_vk (ys := ys) (B := B) ls β
    simp only [flChain]
    apply vk_wrap_cons
    rw [← LetMore.replE_wrap]
    exact (replE_vk _ fun ts _ => flatBy_ra ts).trans ih

theorem sk_flat (φ : MFOTL) : SK (Efc.Pol.flat φ) φ := by
  have key : ∀ ys B, SK (wrap (flChain ys B (chain φ).1 (chain φ).2).1 (flChain ys B (chain φ).1 (chain φ).2).2) φ :=
    fun ys B => by
      have := flChain_vk (ys := ys) (B := B) (chain φ).1 (chain φ).2
      rw [LetMore.chain_wrap] at this; exact this.sk
  unfold Efc.Pol.flat; simp only; split
  · exact SK.refl
  · exact key _ _

theorem sk_groups : ∀ φ : MFOTL, SK (groups φ) φ := by
  intro φ; fun_induction groups φ
  case case1 ys op ts gs φ ih =>
    refine ⟨by simpa [Efc.Pol.lets] using ih.1, by simpa [LetsOk] using ih.2.1, fun y hy => ?_⟩
    simp only [ops, Set.mem_union, Set.mem_setOf_eq] at hy ⊢
    rcases hy with hy | hy
    · exact .inl (List.mem_eraseDups.1 hy)
    · exact .inr hy
  all_goals first
    | exact SK.refl
    | exact SK.note _ ‹_› | exact SK.neg ‹_› | exact SK.ex _ ‹_› | exact SK.prev _ ‹_› | exact SK.next _ ‹_›
    | exact SK.and ‹_› ‹_› | exact SK.since _ ‹_› ‹_› | exact SK.until _ ‹_› ‹_› | exact SK.letin _ _ ‹_› ‹_›

/-! `inline` -/

theorem rens_sb {x y : String} {ts : List Term} {w : String} (h : w ∈ Term.varsLs (Term.rens x y ts)) :
    (w ∈ Term.varsLs ts ∧ w ≠ x) ∨ w = y := by
  by_cases hwy : w = y; · exact .inr hwy
  by_cases hwx : w = x
  · subst hwx; exact absurd h (Pull.old_rens (Ne.symm hwy) ts)
  · exact .inl ⟨(Pull.varss_ren hwx hwy ts).1 h, hwx⟩

/-- What a renaming keeps. -/
theorem ren_keeps {x y : String} : ∀ φ : MFOTL, Efc.Pol.lets (ren x y φ) = Efc.Pol.lets φ ∧
    (LetsOk φ → LetsOk (ren x y φ)) ∧ ∀ w ∈ (ren x y φ).frees, Sb x φ.frees {y} w := by
  intro φ
  fun_induction ren x y φ with
  | case1 => simp [Efc.Pol.lets, LetsOk, ops]
  | case2 e ts =>
    refine ⟨rfl, fun _ => trivial, fun w hw => ?_⟩
    have := rens_sb (x := x) (y := y) (ts := ts) (w := w) (mem_varsLs.2 (by simpa [ops] using hw))
    rcases this with ⟨h, hx⟩ | h
    · exact .inl ⟨by simpa [ops] using mem_varsLs.1 h, hx⟩
    · exact .inr h
  | case3 t c =>
    refine ⟨rfl, fun _ => trivial, fun w hw => ?_⟩
    have := rens_sb (x := x) (y := y) (ts := [t]) (w := w) (mem_varsLs.2 (by simpa [ops, Term.rens] using hw))
    rcases this with ⟨h, hx⟩ | h
    · exact .inl ⟨by simpa [ops] using mem_varsLs.1 h, hx⟩
    · exact .inr h
  | case4 φ ih => obtain ⟨a, b, c⟩ := ih; exact ⟨a, b, c⟩
  | case5 φ ψ ih1 ih2 =>
    obtain ⟨a, b, c⟩ := ih1; obtain ⟨a', b', c'⟩ := ih2
    refine ⟨by simp [Efc.Pol.lets, a, a'], fun ⟨u, w⟩ => ⟨b u, b' w⟩, fun w hw => ?_⟩
    rcases hw with hw | hw
    · rcases c w hw with ⟨h, hx⟩ | h; exacts [.inl ⟨.inl h, hx⟩, .inr h]
    · rcases c' w hw with ⟨h, hx⟩ | h; exacts [.inl ⟨.inr h, hx⟩, .inr h]
  | case6 φ =>
    refine ⟨rfl, id, fun w hw => .inl ⟨hw, fun e => ?_⟩⟩
    simp only [ops] at hw; exact hw.2 (Set.mem_singleton_iff.2 e)
  | case7 z φ hz ih =>
    obtain ⟨a, b, c⟩ := ih
    refine ⟨a, b, fun w ⟨hw, hwz⟩ => ?_⟩
    rcases c w hw with ⟨h, hx⟩ | h; exacts [.inl ⟨⟨h, hwz⟩, hx⟩, .inr h]
  | case8 i φ ih | case9 i φ ih => obtain ⟨a, b, c⟩ := ih; exact ⟨a, b, c⟩
  | case10 i φ ψ ih1 ih2 | case11 i φ ψ ih1 ih2 =>
    obtain ⟨a, b, c⟩ := ih1; obtain ⟨a', b', c'⟩ := ih2
    refine ⟨by simp [Efc.Pol.lets, a, a'], fun ⟨u, w⟩ => ⟨b u, b' w⟩, fun w hw => ?_⟩
    rcases hw with hw | hw
    · rcases c w hw with ⟨h, hx⟩ | h; exacts [.inl ⟨.inl h, hx⟩, .inr h]
    · rcases c' w hw with ⟨h, hx⟩ | h; exacts [.inl ⟨.inr h, hx⟩, .inr h]
  | case12 e zs φ ψ ih =>
    obtain ⟨a, b, c⟩ := ih
    exact ⟨by simp [Efc.Pol.lets, a], fun ⟨u, n, w, z⟩ => ⟨u, n, w, b z⟩, c⟩
  | case13 h φ ih => obtain ⟨a, b, c⟩ := ih; exact ⟨a, b, c⟩
  | case14 ys op ts gs φ hc ih =>
    obtain ⟨a, b, _⟩ := ih
    refine ⟨a, b, fun w hw => ?_⟩
    simp only [ops, Set.mem_union, Set.mem_setOf_eq, List.mem_map] at hw ⊢
    rcases hw with ⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩
    · split
      · exact .inr rfl
      · rename_i hzx; exact .inl ⟨.inl hz, hzx⟩
    · split
      · exact .inr rfl
      · rename_i hzx; exact .inl ⟨.inr hz, hzx⟩
  | case15 ys op ts gs φ hc =>
    simp only [Bool.or_eq_true, not_or, Bool.not_eq_true', List.contains_eq_any_beq, List.any_eq_false, beq_iff_eq,
      ] at hc
    refine ⟨rfl, id, fun w hw => ?_⟩
    simp only [ops, Set.mem_union, Set.mem_setOf_eq, List.mem_map] at hw ⊢
    rcases hw with hz | ⟨z, hz, rfl⟩
    · exact .inl ⟨.inl hz, fun e => hc.1 (by subst e; simpa [List.any_eq_true] using hz)⟩
    · split
      · exact .inr rfl
      · rename_i hzx; exact .inl ⟨.inr hz, hzx⟩

theorem fold_keeps : ∀ (ps : List (String × String)) (α : MFOTL), Efc.Pol.lets (ps.foldl renStep α) = Efc.Pol.lets α ∧
    (LetsOk α → LetsOk (ps.foldl renStep α)) ∧
    ∀ w ∈ (ps.foldl renStep α).frees, (w ∈ α.frees ∧ w ∉ ps.map Prod.fst) ∨ w ∈ ps.map Prod.snd
  | [], α => ⟨rfl, id, fun w hw => .inl ⟨hw, by simp⟩⟩
  | p :: ps, α => by
    have step : Efc.Pol.lets (renStep α p) = Efc.Pol.lets α ∧ (LetsOk α → LetsOk (renStep α p)) ∧
        ∀ w ∈ (renStep α p).frees, (w ∈ α.frees ∧ w ≠ p.1) ∨ w = p.2 := by
      unfold renStep; split
      · rename_i he; refine ⟨rfl, id, fun w hw => ?_⟩
        by_cases h : w = p.1
        · exact .inr (h.trans (beq_iff_eq.1 he))
        · exact .inl ⟨hw, h⟩
      · obtain ⟨a, b, c⟩ := ren_keeps (x := p.1) (y := p.2) α
        exact ⟨a, b, fun w hw => by rcases c w hw with h | h; exacts [.inl h, .inr h]⟩
    obtain ⟨a, b, c⟩ := fold_keeps ps (renStep α p)
    simp only [List.foldl_cons]
    refine ⟨a.trans step.1, fun k => b (step.2.1 k), fun w hw => ?_⟩
    rcases c w hw with ⟨h, hn⟩ | h
    · rcases step.2.2 w h with ⟨h', hne⟩ | h'
      · exact .inl ⟨h', by simp [hne, hn]⟩
      · exact .inr (by simp [h'])
    · exact .inr (List.mem_cons_of_mem _ h)

theorem plain_nolets : ∀ {φ : MFOTL}, plainBody φ = true → Efc.Pol.lets φ = [] ∧ LetsOk φ := by
  intro φ; induction φ <;> simp_all [plainBody, Efc.Pol.lets, LetsOk]

theorem inA_ra {l : Let} (hp : plainBody l.body = true) (hf : ∀ x ∈ fvL l.body, x ∈ l.xs) : RA' (inA l) := by
  intro ts
  unfold inA; split
  · rename_i α hs
    unfold substVars at hs; split at hs
    · rename_i ho; cases hs
      have hlen : l.xs.length = (varsOf ts).length := by
        simp only [substOk, Bool.and_eq_true, beq_iff_eq] at ho; exact ho.1
      obtain ⟨a, b, c⟩ := fold_keeps (l.xs.zip (varsOf ts)) l.body
      obtain ⟨p1, p2⟩ := plain_nolets hp
      refine ⟨a.trans p1, b p2, fun w hw => ?_⟩
      rcases c w hw with ⟨h, hn⟩ | h
      · rw [List.map_fst_zip (by omega)] at hn; exact absurd (hf w (mem_fvL.2 h)) hn
      · rw [List.map_snd_zip (by omega)] at h
        simp only [varsOf, List.mem_eraseDups] at h; exact mem_varsLs.1 h
    · cases hs
  · exact ⟨rfl, trivial, fun w hw => by simpa [ops] using hw⟩

theorem sk_drop {l : Let} {ls : List Let} {β : MFOTL} : SK (wrap ls β) (wrap (l :: ls) β) := by
  rw [LetMore.wrap_cons]
  refine ⟨?_, fun k => ?_, by simp [ops]⟩
  · simp only [Efc.Pol.lets]; exact ((List.sublist_append_right _ _).cons _).subperm
  · simp only [LetsOk] at k; exact k.2.2.2

theorem inChain_sk : ∀ (seen : List String) (ls : List Let) (β : MFOTL),
    SK (wrap (inChain seen ls β).1 (inChain seen ls β).2) (wrap ls β)
  | _, [], β => SK.refl
  | seen, l :: ls, β => by
    have ih := inChain_sk (l.nm :: seen) ls β
    simp only [inChain]
    split
    · rename_i hin
      simp only [inlinable, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, List.all_eq_true,
        List.contains_eq_any_beq] at hin
      have hp : plainBody l.body = true := hin.1.1.1.1.1.1.1.1.2
      have hf : ∀ x ∈ fvL l.body, x ∈ l.xs := fun x hx => by
        have := hin.1.1.1.1.1.1.2 x hx; simpa [List.any_eq_true] using this
      rw [← LetMore.replE_wrap]
      exact (((replE_vk _ fun ts _ => inA_ra hp hf ts).sk).trans ih).trans sk_drop
    · rw [LetMore.wrap_cons, LetMore.wrap_cons]; exact SK.note _ (SK.letin _ _ SK.refl ih)

theorem sk_inline {evs : List String} (φ : MFOTL) : SK (Efc.Pol.inline evs φ) φ := by
  unfold Efc.Pol.inline; simp only
  have := inChain_sk evs (chain φ).1 (chain φ).2
  rw [LetMore.chain_wrap] at this; exact this

/-! `linearize` -/

theorem nodup_eraseDupsS : ∀ l : List String, l.eraseDups.Nodup
  | [] => List.nodup_nil
  | a :: rest => by
    rw [List.eraseDups_cons]
    refine List.nodup_cons.2 ⟨fun h => ?_, nodup_eraseDupsS _⟩
    have := (List.mem_filter.1 (List.mem_eraseDups.1 h)).2
    simp at this
termination_by l => l.length
decreasing_by
  simp only [List.length_cons]
  exact Nat.lt_succ_of_le (List.length_filter_le _ _)

/-- What `linChain` keeps: new LET names are not in `avoid`, distinct names stay distinct, `LetsOk`, free variables. -/
def LI (avoid : List String) (W W0 : MFOTL) : Prop :=
  (∀ x ∈ Efc.Pol.lets W, x ∈ Efc.Pol.lets W0 ∨ x ∉ avoid) ∧
  ((Efc.Pol.lets W0).Nodup → (∀ x ∈ Efc.Pol.lets W0, x ∈ avoid) → (Efc.Pol.lets W).Nodup) ∧
  (LetsOk W0 → LetsOk W) ∧ W.frees ⊆ W0.frees

theorem lets_linLets {h e : String} {Y : MFOTL} : ∀ tab : List (List PTerm × String),
    Efc.Pol.lets (wrap (linLets h e tab) Y) = tab.map (·.2) ++ Efc.Pol.lets Y
  | [] => rfl
  | p :: tab => by
    have := lets_linLets (h := h) (e := e) (Y := Y) tab
    simp only [linLets, List.map_cons] at this ⊢
    rw [LetMore.wrap_cons]; simp [Efc.Pol.lets, this]

theorem linLets_ok {h e : String} (tab : List (List PTerm × String)) : ∀ l ∈ linLets h e tab, LetOkL l := by
  intro l hl
  simp only [linLets, List.mem_map] at hl
  obtain ⟨⟨ts, n⟩, _, rfl⟩ := hl
  refine ⟨fun x hx => ?_, nodup_eraseDupsS _, trivial⟩
  simp only [varsOf, List.mem_eraseDups]; exact mem_varsLs.2 (by simpa [ops] using hx)

theorem linA_ra {e : String} {tab} : RA' (linA e tab) := by
  intro ts
  refine ⟨?_, ?_, fun y hy => ?_⟩
  · unfold linA; split <;> rfl
  · unfold linA; split <;> trivial
  · rw [LetMore.linA_frees] at hy; simpa [ops] using hy

theorem lin_step {avoid : List String} {l : Let} {ls rest : List Let} {β β' : MFOTL} {tab : List (List PTerm × String)}
    (ih : LI avoid (wrap rest β') (wrap ls β))
    (htab : tab = [] ∨ ((Efc.Pol.lets (wrap rest β')).contains l.nm = false ∧ (tab.map (·.2)).Nodup ∧
      ∀ n ∈ tab.map (·.2), n ∉ avoid ∧ n ∉ names (wrap rest β'))) :
    LI avoid (wrap (l :: linLets l.note l.nm tab ++ rest.map (fun k => { k with body := replE l.nm (linA l.nm tab) k.body }))
      (replE l.nm (linA l.nm tab) β')) (wrap (l :: ls) β) := by
  rw [List.cons_append, LetMore.wrap_cons, LetMore.wrap_append, ← LetMore.replE_wrap, LetMore.wrap_cons]
  set R := wrap rest β'
  have v := replE_vk (e := l.nm) (A := linA l.nm tab) R (fun ts _ => linA_ra ts)
  set R' := replE l.nm (linA l.nm tab) R
  set N := tab.map (·.2)
  have hN : ∀ n ∈ N, n ∉ avoid ∧ n ∉ names R := by
    rcases htab with h | h
    · intro n hn; simp [N, h] at hn
    · exact h.2.2
  have hW : Efc.Pol.lets (.note l.note (.letin l.nm l.xs l.body (wrap (linLets l.note l.nm tab) R'))) =
      l.nm :: (Efc.Pol.lets l.body ++ (N ++ Efc.Pol.lets R)) := by
    simp only [Efc.Pol.lets, lets_linLets, v.1, N]
  have hW0 : Efc.Pol.lets (.note l.note (.letin l.nm l.xs l.body (wrap ls β))) =
      l.nm :: (Efc.Pol.lets l.body ++ Efc.Pol.lets (wrap ls β)) := rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hx; rw [hW] at hx; rw [hW0]
    simp only [List.mem_cons, List.mem_append] at hx ⊢
    rcases hx with rfl | hx | hx | hx
    · exact .inl (.inl rfl)
    · exact .inl (.inr (.inl hx))
    · exact .inr (hN x hx).1
    · rcases ih.1 x hx with h | h; exacts [.inl (.inr (.inr h)), .inr h]
  · intro hn hav; rw [hW]; rw [hW0] at hn hav
    simp only [List.nodup_cons, List.nodup_append, List.mem_append, not_or] at hn ⊢
    simp only [List.mem_cons, List.mem_append] at hav
    have ha' : ∀ x ∈ Efc.Pol.lets (wrap ls β), x ∈ avoid := fun x hx => hav x (.inr (.inr hx))
    have hR := ih.2.1 hn.2.2.1 ha'
    have inR : ∀ x ∈ Efc.Pol.lets R, x ∈ avoid → x ∈ Efc.Pol.lets (wrap ls β) := fun x hx hx' => by
      rcases ih.1 x hx with h | h; exacts [h, absurd hx' h]
    refine ⟨⟨hn.1.1, fun h => (hN _ h).1 (hav _ (.inl rfl)), fun h => hn.1.2 (inR _ h (hav _ (.inl rfl)))⟩,
      hn.2.1, ⟨?_, hR, ?_⟩, ?_⟩
    · rcases htab with h | h
      · simp [N, h]
      · exact h.2.1
    · intro a ha b hb e; subst e; exact (hN a ha).2 (LetMore.lets_sub_names hb)
    · intro a ha b hb e; subst e
      rcases hb with hb | hb
      · exact (hN a hb).1 (hav _ (.inr (.inl ha)))
      · exact hn.2.2.2 a ha a (inR a hb (hav _ (.inr (.inl ha)))) rfl
  · intro k
    simp only [LetsOk] at k ⊢
    obtain ⟨u, n, w, z⟩ := k
    refine ⟨u, n, w, ?_⟩
    obtain ⟨_, w2, _⟩ := wrap_parts R' (linLets l.note l.nm tab)
    exact w2.2 ⟨linLets_ok tab, v.2.1 (ih.2.2.1 z)⟩
  · simp only [ops]
    rw [(wrap_parts R' _).2.2]
    exact v.2.2.trans ih.2.2.2

theorem linChain_li : ∀ (avoid : List String) (ls : List Let) (β : MFOTL),
    LI avoid (wrap (linChain avoid ls β).1 (linChain avoid ls β).2) (wrap ls β)
  | _, [], β => ⟨fun x hx => .inl hx, fun h _ => h, id, subset_rfl⟩
  | avoid, l :: ls, β => by
    have ih := linChain_li avoid ls β
    rcases e : linChain avoid ls β with ⟨rest, β'⟩
    rw [e] at ih
    simp only [linChain, e]
    refine lin_step ih ?_
    split
    · exact .inl rfl
    · rename_i hc
      simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false, Bool.and_eq_true, decide_eq_true_eq,
        List.all_eq_true] at hc
      obtain ⟨h1, h2, h3⟩ := hc
      refine .inr ⟨by simpa using h1, (LetMore.zip_snd_sub _ _).nodup h3, fun n hn => ?_⟩
      have hn' := h2 n ((LetMore.zip_snd_sub _ _).subset hn)
      simp only [Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_any_beq, List.any_eq_false, beq_iff_eq,
        List.mem_append, not_or] at hn'
      have := hn'.2
      exact ⟨fun h => this n (.inl h) rfl, fun h => this n (.inr h) rfl⟩

theorem keeps_linearize {evs : List String} {φ : MFOTL} (hk : Keeps φ) : Keeps (linearize evs φ) := by
  unfold linearize; simp only
  have h := linChain_li (evs ++ names φ) (chain φ).1 (chain φ).2
  rw [LetMore.chain_wrap] at h
  refine ⟨?_, h.2.2.1 hk.ok, h.2.1 hk.names fun x hx => List.mem_append_right _ (LetMore.lets_sub_names hx)⟩
  have hc := hk.closed; rw [fv_frees] at hc ⊢; exact Set.subset_empty_iff.1 (hc ▸ h.2.2.2)

theorem keeps_norm {evs : List String} {φ : MFOTL} (hk : Keeps φ) : Keeps (Efc.Pol.norm evs φ) := by
  unfold Efc.Pol.norm
  exact (sk_inline _).keeps (keeps_linearize (((sk_flat _).trans ((sk_letsUp _).trans ((sk_groups _).trans (sk_prune φ)))).keeps hk))

/-! ## `sharpen` -/

/-- No LET's formula has a LET. -/
def NoInner : MFOTL → Prop
  | .top | .pred .. | .eq .. => True
  | .letin _ _ φ ψ => Efc.Pol.lets φ = [] ∧ NoInner ψ
  | .neg φ | .ex _ φ | .prev _ φ | .next _ φ | .agg _ _ _ _ φ | .note _ φ => NoInner φ
  | .and φ ψ | .since _ φ ψ | .«until» _ φ ψ => NoInner φ ∧ NoInner ψ

theorem noInner_of_nolets : ∀ {φ : MFOTL}, Efc.Pol.lets φ = [] → NoInner φ := by
  intro φ; induction φ <;> intro h <;> simp_all [Efc.Pol.lets, NoInner]

/-- `x` is a LET of `S`, or a version of one, named by `nm`. -/
def NN (nm : String → Pos → Bool → String) (S : List String) (x : String) : Prop :=
  x ∈ S ∨ ∃ r ∈ S, ∃ c lo, (c, lo) ∈ versions ∧ x = nm r c lo

theorem NN.mono {nm S S'} {x : String} (h : NN nm S x) (s : ∀ y ∈ S, y ∈ S') : NN nm S' x := by
  rcases h with h | ⟨r, hr, c, lo, hv, rfl⟩
  exacts [.inl (s _ h), .inr ⟨r, s _ hr, c, lo, hv, rfl⟩]

/-- What `go` needs of a part: distinct LETs, all of `ls`, no LET in a LET's formula. -/
def Hyp (ls : List String) (φ : MFOTL) : Prop := (Efc.Pol.lets φ).Nodup ∧ (∀ x ∈ Efc.Pol.lets φ, x ∈ ls) ∧ NoInner φ

/-- What `go` keeps. -/
def GK (nm : String → Pos → Bool → String) (φ φ' : MFOTL) : Prop :=
  (Efc.Pol.lets φ').Nodup ∧ (∀ x ∈ Efc.Pol.lets φ', NN nm (Efc.Pol.lets φ) x) ∧ (LetsOk φ → LetsOk φ') ∧ φ'.frees ⊆ φ.frees

/-- `ψ` is a part of `φ` for what `go` keeps. -/
def Part (ψ φ : MFOTL) : Prop :=
  (Efc.Pol.lets ψ).Sublist (Efc.Pol.lets φ) ∧ (LetsOk φ → LetsOk ψ) ∧ ψ.frees ⊆ φ.frees ∧ (NoInner φ → NoInner ψ)

theorem Part.refl {φ : MFOTL} : Part φ φ := ⟨List.Sublist.refl _, id, subset_rfl, id⟩
theorem Part.trans {a b c : MFOTL} (h1 : Part a b) (h2 : Part b c) : Part a c :=
  ⟨h1.1.trans h2.1, fun k => h1.2.1 (h2.2.1 k), h1.2.2.1.trans h2.2.2.1, fun k => h1.2.2.2 (h2.2.2.2 k)⟩
theorem part_letin {k r xs} {α β : MFOTL} : Part β (.note k (.letin r xs α β)) :=
  ⟨by simp only [Efc.Pol.lets]; exact (List.sublist_append_right _ _).cons _, fun h => h.2.2.2, by simp [ops], fun h => h.2⟩

theorem Hyp.of {ls} {ψ φ : MFOTL} (h : Hyp ls φ) (p : Part ψ φ) : Hyp ls ψ :=
  ⟨p.1.nodup h.1, fun x hx => h.2.1 x (p.1.subset hx), p.2.2.2 h.2.2⟩

local macro "prt" : tactic => `(tactic| first
  | exact Part.refl | exact part_letin
  | (refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [Efc.Pol.lets, LetsOk, NoInner, ops, Lang.Formula.once] <;> tauto))

section Go
variable {nm : String → Pos → Bool → String} {ls : List String}

theorem GK.refl {φ : MFOTL} (h : Hyp ls φ) : GK nm φ φ := ⟨h.1, fun x hx => .inl hx, id, subset_rfl⟩
theorem GK.up {ψ φ χ : MFOTL} (g : GK nm ψ χ) (p : Part ψ φ) : GK nm φ χ :=
  ⟨g.1, fun x hx => (g.2.1 x hx).mono fun _ h => p.1.subset h, fun k => g.2.2.1 (p.2.1 k), g.2.2.2.trans p.2.2.1⟩
theorem GK.part {ψ φ : MFOTL} (p : Part ψ φ) (h : Hyp ls φ) : GK nm φ ψ := (GK.refl (h.of p)).up p
theorem GK.wrap {φ χ X : MFOTL} (g : GK nm φ χ) (hl : Efc.Pol.lets X = Efc.Pol.lets χ) (ho : LetsOk χ → LetsOk X)
    (hf : X.frees ⊆ χ.frees) : GK nm φ X :=
  ⟨hl ▸ g.1, fun x hx => g.2.1 x (hl ▸ hx), fun k => ho (g.2.2.1 k), hf.trans g.2.2.2⟩
theorem GK.closed {φ X : MFOTL} (hl : Efc.Pol.lets X = []) (ho : LetsOk X) (hf : X.frees = ∅) : GK nm φ X :=
  ⟨by simp [hl], by simp [hl], fun _ => ho, by simp [hf]⟩
theorem GK.ex {x} {ψ χ : MFOTL} (g : GK nm ψ χ) : GK nm (.ex x ψ) (.ex x χ) :=
  ⟨g.1, g.2.1, g.2.2.1, by simp only [ops]; exact Set.diff_subset_diff_left g.2.2.2⟩

theorem gk_tt {φ : MFOTL} : GK nm φ Efc.Pol.tt := GK.closed rfl trivial (by simp [Efc.Pol.tt, ops])
theorem gk_ff {φ : MFOTL} : GK nm φ Efc.Pol.ff := GK.closed rfl trivial (by simp [Efc.Pol.ff, Lang.Formula.bot, ops])
theorem gk_bound {φ : MFOTL} {lo} : GK nm φ (bound lo) := by unfold bound; split; exacts [gk_ff, gk_tt]

theorem GK.future {φ : MFOTL} {x c lo dual zero ψ ψ' φ'} (h : Efc.Pol.future x c lo dual zero ψ ψ' = some φ')
    (gψ : GK nm φ ψ) (gψ' : ∀ χ, ψ' = some χ → GK nm φ χ) : GK nm φ φ' := by
  have htt : ∀ b : Bool, GK nm φ (if b then Efc.Pol.ff else Efc.Pol.tt) := fun b => by split; exacts [gk_ff, gk_tt]
  have hff : ∀ b : Bool, GK nm φ (if b then Efc.Pol.tt else Efc.Pol.ff) := fun b => by split; exacts [gk_tt, gk_ff]
  unfold Efc.Pol.future at h; simp only at h
  split at h
  · split at h
    · cases h; split; exacts [htt _, gψ]
    · cases h; split; exacts [gψ, htt _]
  · split at h
    · cases h; exact htt _
    · split at h
      · exact gψ' _ h
      · cases h; exact hff _

theorem mapM_forall {α β} {f : α → Option β} : ∀ {W : List α} {bs : List β}, W.mapM f = some bs →
    List.Forall₂ (fun x b => f x = some b) W bs
  | [], bs, hb => by simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at hb; subst hb; exact .nil
  | x :: W, bs, hb => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hb
    obtain ⟨b, h1, bs, h2, rfl⟩ := hb
    exact .cons h1 (mapM_forall h2)

theorem forall2_mem {α β} {R : α → β → Prop} : ∀ {W : List α} {bs : List β}, List.Forall₂ R W bs → ∀ b ∈ bs, ∃ x ∈ W, R x b
  | _, _, .nil => fun _ h => by cases h
  | _, _, .cons h1 h2 => fun b hb => by
    rcases List.mem_cons.1 hb with rfl | hb
    · exact ⟨_, List.mem_cons_self, h1⟩
    · obtain ⟨x, hx, h⟩ := forall2_mem h2 b hb; exact ⟨x, List.mem_cons_of_mem _ hx, h⟩

theorem forall2_map {α β γ} {R : α → β → Prop} {g : α → γ} {g' : β → γ} (hr : ∀ x b, R x b → g' b = g x) :
    ∀ {W : List α} {bs : List β}, List.Forall₂ R W bs → bs.map g' = W.map g
  | _, _, .nil => rfl
  | _, _, .cons h1 h2 => by simp only [List.map_cons, hr _ _ h1, forall2_map hr h2]

theorem lets_versions {k xs} {ψ : MFOTL} : ∀ bs : List (String × MFOTL), (∀ b ∈ bs, Efc.Pol.lets b.2 = []) →
    Efc.Pol.lets (bs.foldr (fun (n, χ) ω => .note k (.letin n xs χ ω)) ψ) = bs.map (·.1) ++ Efc.Pol.lets ψ ∧
    (((∀ b ∈ bs, (∀ x ∈ b.2.frees, x ∈ xs) ∧ LetsOk b.2) ∧ xs.Nodup ∧ LetsOk ψ) →
      LetsOk (bs.foldr (fun (n, χ) ω => .note k (.letin n xs χ ω)) ψ)) ∧
    (bs.foldr (fun (n, χ) ω => .note k (.letin n xs χ ω)) ψ).frees = ψ.frees
  | [], _ => by simp
  | ⟨n, χ⟩ :: bs, hb => by
    obtain ⟨a, b, c⟩ := lets_versions bs fun b h => hb b (List.mem_cons_of_mem _ h)
    have h0 : Efc.Pol.lets χ = [] := hb (n, χ) (by simp)
    refine ⟨?_, fun ⟨u, n', w⟩ => ?_, ?_⟩
    · simp only [List.foldr_cons, Efc.Pol.lets, h0, List.nil_append, List.map_cons, List.cons_append]
      exact congrArg (n :: ·) a
    · simp only [List.foldr_cons, LetsOk]
      exact ⟨(u (n, χ) (by simp)).1, n', (u (n, χ) (by simp)).2, b ⟨fun b h => u b (List.mem_cons_of_mem _ h), n', w⟩⟩
    · simp only [List.foldr_cons, ops]; exact c

variable (P1 : ∀ r ∈ ls, ∀ r' ∈ ls, ∀ c lo c' lo', (c, lo) ∈ versions → (c', lo') ∈ versions → nm r c lo = nm r' c' lo' → r = r')
  (P2 : ∀ r ∈ ls, ∀ c lo, (c, lo) ∈ versions → nm r c lo ∉ ls)
include P1 P2

theorem NN.disj {S S' : List String} (hS : ∀ x ∈ S, x ∈ ls) (hS' : ∀ x ∈ S', x ∈ ls) (hd : ∀ x ∈ S, x ∉ S') {x : String}
    (h1 : NN nm S x) (h2 : NN nm S' x) : False := by
  rcases h1 with h1 | ⟨r, hr, c, lo, hv, rfl⟩ <;> rcases h2 with h2 | ⟨r', hr', c', lo', hv', e⟩
  · exact hd x h1 h2
  · subst e; exact P2 r' (hS' r' hr') c' lo' hv' (hS _ h1)
  · exact P2 r (hS r hr) c lo hv (hS' _ h2)
  · obtain rfl := P1 r (hS r hr) r' (hS' r' hr') c lo c' lo' hv hv' e; exact hd r hr hr'

theorem GK.two {f : MFOTL → MFOTL → MFOTL} (hl : ∀ a b, Efc.Pol.lets (f a b) = Efc.Pol.lets a ++ Efc.Pol.lets b)
    (ho : ∀ a b, LetsOk (f a b) ↔ LetsOk a ∧ LetsOk b) (hf : ∀ a b, (f a b).frees = a.frees ∪ b.frees)
    {a b χ1 χ2 : MFOTL} (g1 : GK nm a χ1) (g2 : GK nm b χ2) (h : Hyp ls (f a b)) : GK nm (f a b) (f χ1 χ2) := by
  obtain ⟨hn, hs, _⟩ := h
  rw [hl] at hn hs
  have hd : ∀ x ∈ Efc.Pol.lets a, x ∉ Efc.Pol.lets b := fun x hx hx' => (List.nodup_append.1 hn).2.2 x hx x hx' rfl
  have hsa : ∀ x ∈ Efc.Pol.lets a, x ∈ ls := fun x hx => hs x (List.mem_append_left _ hx)
  have hsb : ∀ x ∈ Efc.Pol.lets b, x ∈ ls := fun x hx => hs x (List.mem_append_right _ hx)
  refine ⟨?_, ?_, fun k => (ho _ _).2 ⟨g1.2.2.1 ((ho _ _).1 k).1, g2.2.2.1 ((ho _ _).1 k).2⟩, ?_⟩
  · rw [hl]; exact List.nodup_append.2 ⟨g1.1, g2.1, fun x hx y hy e => by
      subst e; exact NN.disj P1 P2 hsa hsb hd (g1.2.1 x hx) (g2.2.1 x hy)⟩
  · intro x hx; rw [hl] at hx ⊢
    rcases List.mem_append.1 hx with hx | hx
    · exact (g1.2.1 x hx).mono fun _ h => List.mem_append_left _ h
    · exact (g2.2.1 x hx).mono fun _ h => List.mem_append_right _ h
  · rw [hf, hf]; exact Set.union_subset_union g1.2.2.2 g2.2.2.2

theorem GK.keep {k r xs} {α β χ : MFOTL} (g : GK nm β χ) (h : Hyp ls (.note k (.letin r xs α β))) :
    GK nm (.note k (.letin r xs α β)) (.note k (.letin r xs α χ)) := by
  obtain ⟨hn, hs, hni⟩ := h
  simp only [Efc.Pol.lets, NoInner] at hn hs hni
  rw [hni.1] at hn hs
  simp only [List.nil_append, List.nodup_cons, List.mem_cons, forall_eq_or_imp] at hn hs
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [Efc.Pol.lets, hni.1, List.nil_append, List.nodup_cons]
    exact ⟨fun hr => NN.disj P1 P2 (S := [r]) (by simpa using hs.1) hs.2 (by simpa using hn.1) (.inl (by simp))
      (g.2.1 r hr), g.1⟩
  · intro x hx
    simp only [Efc.Pol.lets, hni.1, List.nil_append, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact .inl (by simp [Efc.Pol.lets])
    · exact (g.2.1 x hx).mono fun y hy => by simp [Efc.Pol.lets, hy]
  · intro hk; simp only [LetsOk] at hk ⊢; exact ⟨hk.1, hk.2.1, hk.2.2.1, g.2.2.1 hk.2.2.2⟩
  · simp only [ops]; exact g.2.2.2

theorem go_keeps {T} : ∀ (Γ : Sc) (c : Pos) (lo : Bool) (φ : MFOTL) (φ' : MFOTL), go T nm Γ c lo φ = some φ' → Hyp ls φ → GK nm φ φ' := by
  intro Γ c lo φ
  fun_induction go T nm Γ c lo φ
  all_goals intro φ' h hH
  case case25 =>
    rename_i Γ c lo k r xs α β can hnf loc vs ns hnn ih3 ih2 ih1
    obtain ⟨ψ', hψ', h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨bs, hbs, h⟩ := Option.bind_eq_some_iff.1 h
    split at h
    · rename_i hc
      cases h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      have hF := mapM_forall hbs
      obtain ⟨hn, hs, hni⟩ := hH
      simp only [Efc.Pol.lets, NoInner] at hn hs hni
      rw [hni.1] at hn hs
      simp only [List.nil_append, List.nodup_cons, List.mem_cons, forall_eq_or_imp] at hn hs
      have hα : Hyp ls α := ⟨by simp [hni.1], by simp [hni.1], noInner_of_nolets hni.1⟩
      have gβ := ih2 ψ' hψ' ⟨hn.2, hs.2, hni.2⟩
      -- the versions
      have hb : ∀ b ∈ bs, Efc.Pol.lets b.2 = [] ∧ (LetsOk α → LetsOk b.2) ∧ b.2.frees ⊆ α.frees := by
        intro b hbm
        obtain ⟨x, hx, hfx⟩ := forall2_mem hF b hbm
        obtain ⟨c', lo', n⟩ := x
        simp only at hfx
        split at hfx
        · obtain ⟨χ, hχ, hj⟩ := Option.bind_eq_some_iff.1 hfx
          split at hj
          · cases hj
            have g := ih1 c' lo' χ hχ hα
            refine ⟨?_, g.2.2.1, g.2.2.2⟩
            rcases hl : Efc.Pol.lets χ with _ | ⟨y, _⟩
            · rfl
            · have := g.2.1 y (by simp [hl]); simp [NN, hni.1] at this
          · cases hj
        · obtain ⟨χ, hχ, hj⟩ := Option.bind_eq_some_iff.1 hfx
          cases hχ
          split at hj
          · cases hj
            have g : GK nm α (bound lo') := gk_bound
            exact ⟨by unfold bound; split <;> rfl, g.2.2.1, g.2.2.2⟩
          · cases hj
      have hmap : bs.map (·.1) = vs.map (·.2.2) := by
        refine forall2_map (fun x b h1 => ?_) hF
        obtain ⟨c', lo', n⟩ := x
        simp only at h1
        split at h1
        · obtain ⟨χ, _, hj⟩ := Option.bind_eq_some_iff.1 h1
          split at hj
          · cases hj; rfl
          · cases hj
        · obtain ⟨χ, _, hj⟩ := Option.bind_eq_some_iff.1 h1
          split at hj
          · cases hj; rfl
          · cases hj
      replace hmap : bs.map (·.1) = ns := hmap
      have hns : ∀ x ∈ ns, NN nm [r] x := by
        intro x hx
        simp (config := {zetaDelta := true}) only [List.mem_map, List.mem_filter] at hx
        obtain ⟨⟨c', lo', n⟩, ⟨⟨c'', lo''⟩, ⟨hv, _⟩, he⟩, rfl⟩ := hx
        simp only [Prod.mk.injEq] at he; obtain ⟨rfl, rfl, rfl⟩ := he
        exact .inr ⟨r, by simp, c'', lo'', hv, rfl⟩
      obtain ⟨l1, l2, l3⟩ := lets_versions (k := k) (xs := xs) (ψ := ψ') bs fun b h => (hb b h).1
      refine ⟨?_, ?_, fun hk => ?_, ?_⟩
      · rw [l1, hmap]
        exact List.nodup_append.2 ⟨hc.1.2, gβ.1, fun x hx y hy e => by
          subst e; exact NN.disj P1 P2 (S := [r]) (by simpa using hs.1) hs.2 (by simpa using hn.1) (hns x hx) (gβ.2.1 x hy)⟩
      · intro x hx
        rw [l1, hmap] at hx
        simp only [Efc.Pol.lets, hni.1, List.nil_append]
        rcases List.mem_append.1 hx with hx | hx
        · exact (hns x hx).mono fun y hy => by simp at hy; simp [hy]
        · exact (gβ.2.1 x hx).mono fun y hy => by simp [hy]
      · simp only [LetsOk] at hk
        exact l2 ⟨fun b h => ⟨fun x hx => hk.1 x ((hb b h).2.2 hx), (hb b h).2.1 hk.2.2.1⟩, hk.2.1, gβ.2.2.1 hk.2.2.2⟩
      · rw [l3]; simp only [ops]; exact gβ.2.2.2
    · cases h
  case case23 =>
    rename_i ih2 ih1
    obtain ⟨χ, hχ, rfl⟩ := Option.map_eq_some_iff.1 h
    exact GK.keep P1 P2 (ih1 χ hχ (hH.of part_letin)) hH
  case case28 =>
    rename_i ih2 ih1
    obtain ⟨χ1, h1, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨χ2, h2, h⟩ := Option.bind_eq_some_iff.1 h
    cases h
    exact GK.two P1 P2 (f := .and) (fun _ _ => rfl) (fun _ _ => Iff.rfl) (fun _ _ => rfl)
      (ih2 χ1 h1 (hH.of (by prt))) (ih1 χ2 h2 (hH.of (by prt))) hH
  case case31 | case33 =>
    rename_i ih2 ih1
    obtain ⟨χ1, h1, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨χ2, h2, h⟩ := Option.bind_eq_some_iff.1 h
    cases h
    exact GK.two P1 P2 (f := .since _) (fun _ _ => rfl) (fun _ _ => Iff.rfl) (fun _ _ => rfl)
      (ih2 χ1 h1 (hH.of (by prt))) (ih1 χ2 h2 (hH.of (by prt))) hH
  case case29 =>
    rename_i ih1
    obtain ⟨χ, hχ, rfl⟩ := Option.map_eq_some_iff.1 h
    exact GK.ex (ih1 χ hχ ⟨hH.1, hH.2.1, hH.2.2⟩)
  case case8 | case14 =>
    rename_i ih2 ih1
    exact GK.future h (GK.part (by prt) hH) (fun χ hχ => (ih1 χ hχ (hH.of (by prt))).up (by prt))
  case case4 | case5 =>
    first
    | (cases h; exact ⟨List.nodup_nil, by simp [Efc.Pol.lets], fun _ => trivial, by simp [ops]⟩)
    | (obtain ⟨χ, _, rfl⟩ := Option.map_eq_some_iff.1 h
       exact ⟨List.nodup_nil, by simp [Efc.Pol.lets], fun _ => trivial, by simp [ops]⟩)
  all_goals first
    | (cases h; exact GK.refl hH)
    | (cases h; exact gk_bound)
    | (cases h; done)
    | (rename_i ih1; exact (ih1 φ' h (hH.of (by prt))).up (by prt))
    | (rename_i ih2 ih1
       obtain ⟨χ, hχ, rfl⟩ := Option.map_eq_some_iff.1 h
       first
       | exact ((ih1 χ hχ (hH.of (by prt))).up (by prt)).wrap (by simp [Efc.Pol.lets, Efc.Pol.tt, both, Efc.Pol.prev, Efc.Pol.once, Lang.Formula.once])
           (by simp [LetsOk, Efc.Pol.tt, both, Efc.Pol.prev, Efc.Pol.once, Lang.Formula.once])
           (by simp [ops, Efc.Pol.tt, both, Efc.Pol.prev, Efc.Pol.once, Lang.Formula.once])
       | exact ((ih2 χ hχ (hH.of (by prt))).up (by prt)).wrap (by simp [Efc.Pol.lets, Efc.Pol.tt, both, Efc.Pol.prev, Efc.Pol.once, Lang.Formula.once])
           (by simp [LetsOk, Efc.Pol.tt, both, Efc.Pol.prev, Efc.Pol.once, Lang.Formula.once])
           (by simp [ops, Efc.Pol.tt, both, Efc.Pol.prev, Efc.Pol.once, Lang.Formula.once]))
    | (rename_i ih1
       obtain ⟨χ, hχ, rfl⟩ := Option.map_eq_some_iff.1 h
       exact ((ih1 χ hχ (hH.of (by prt))).up (by prt)).wrap (by simp [Efc.Pol.lets, Efc.Pol.tt, both, Efc.Pol.prev, Efc.Pol.once, Lang.Formula.once])
           (by simp [LetsOk, Efc.Pol.tt, both, Efc.Pol.prev, Efc.Pol.once, Lang.Formula.once])
           (by simp [ops, Efc.Pol.tt, both, Efc.Pol.prev, Efc.Pol.once, Lang.Formula.once]))

end Go

/-! `form1`, `allApart`, `forms` -/

/-- A made name. -/
def made (j : Nat) : String := "Let" ++ toString j

theorem made_num (j : Nat) : Efc.EF.madeNum (made j) = some j :=
  FreshNames.madeNum_made (stem := "Let") (e := "") (by simp [Efc.EF.stems]) (.inl rfl)
    (by simp [made, Efc.EF.san])

theorem made_inj {a b : Nat} (h : made a = made b) : a = b := by
  have := made_num a; rw [h, made_num] at this; exact (Option.some.inj this).symm

theorem form1_keeps {evs can n φ T f} (h : form1 evs can n φ T = some f) (hn : (Efc.Pol.lets φ).Nodup) (hni : NoInner φ) :
    (Efc.Pol.lets f).Nodup ∧
    (∀ x ∈ Efc.Pol.lets f, x ∈ Efc.Pol.lets φ ∨ ∃ j, n ≤ j ∧ j < n + (Efc.Pol.lets φ).length * versions.length ∧ x = made j) ∧
    (LetsOk φ → LetsOk f) ∧ f.frees ⊆ φ.frees := by
  unfold form1 at h; simp only at h
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    have hnd := hc.1.1
    have hL : versions.length = 10 := by decide
    have hmem : ∀ r ∈ Efc.Pol.lets φ, ∀ c lo, (c, lo) ∈ versions →
        ∃ j, n ≤ j ∧ j < n + (Efc.Pol.lets φ).length * versions.length ∧
          "Let" ++ toString (n + (Efc.Pol.lets φ).idxOf r * versions.length + versions.idxOf (c, lo)) = made j ∧
          made j ∈ newNames n ((Efc.Pol.lets φ).length * versions.length) := by
      intro r hr c lo hv
      have h1 := List.idxOf_lt_length_of_mem hr
      have h2 := List.idxOf_lt_length_of_mem hv
      rw [hL] at h2 ⊢
      refine ⟨n + (Efc.Pol.lets φ).idxOf r * 10 + versions.idxOf (c, lo), by omega, by nlinarith, rfl, ?_⟩
      simp only [newNames, List.mem_map, List.mem_range]
      exact ⟨(Efc.Pol.lets φ).idxOf r * 10 + versions.idxOf (c, lo), by nlinarith, by simp [made, Nat.add_assoc]⟩
    have g := go_keeps (ls := Efc.Pol.lets φ)
      (nm := fun r c lo => "Let" ++ toString (n + (Efc.Pol.lets φ).idxOf r * versions.length + versions.idxOf (c, lo)))
      (fun r hr r' hr' c lo c' lo' hv hv' e => by
        obtain ⟨j, -, -, hj, -⟩ := hmem r hr c lo hv
        obtain ⟨j', -, -, hj', -⟩ := hmem r' hr' c' lo' hv' 
        have h1 := List.idxOf_lt_length_of_mem hv
        have h2 := List.idxOf_lt_length_of_mem hv'
        have e2 := made_inj (hj.symm.trans (e.trans hj'))
        simp only [made] at hj hj'
        have e3 := made_inj (show made _ = made _ from e)
        rw [hL] at h1 h2 e3
        have : (Efc.Pol.lets φ).idxOf r = (Efc.Pol.lets φ).idxOf r' := by omega
        exact (List.idxOf_inj hr).1 this)
      (fun r hr c lo hv hin => by
        obtain ⟨j, -, -, hj, hj'⟩ := hmem r hr c lo hv
        rw [hj] at hin
        exact (List.nodup_append.1 hnd).2.2 _ hin _ hj' rfl)
      _ _ _ φ f h ⟨hn, fun x hx => hx, hni⟩
    refine ⟨g.1, fun x hx => ?_, g.2.2.1, g.2.2.2⟩
    rcases g.2.1 x hx with h | ⟨r, hr, c, lo, hv, rfl⟩
    · exact .inl h
    · obtain ⟨j, h1, h2, hj, -⟩ := hmem r hr c lo hv
      exact .inr ⟨j, h1, h2, hj⟩
  · cases h

theorem lets_mapNames {g : String → String} : ∀ φ : MFOTL, Efc.Pol.lets (mapNames g φ) = (Efc.Pol.lets φ).map g := by
  intro φ; induction φ <;> simp_all [mapNames, Efc.Pol.lets]

theorem letsOk_mapNames {g : String → String} : ∀ φ : MFOTL, LetsOk φ → LetsOk (mapNames g φ) := by
  intro φ; induction φ <;> simp_all [mapNames, LetsOk, frees_mapNames]

theorem apart_keeps {evs m} {φ a : MFOTL} (h : apart evs (Efc.Pol.lets φ) (newNames m (Efc.Pol.lets φ).length) φ = some a)
    (hn : (Efc.Pol.lets φ).Nodup) :
    (Efc.Pol.lets a).Nodup ∧ (∀ x ∈ Efc.Pol.lets a, ∃ j, m ≤ j ∧ j < m + (Efc.Pol.lets φ).length ∧ x = made j) ∧
    (LetsOk φ → LetsOk a) ∧ a.frees = φ.frees := by
  unfold apart at h; split at h
  · cases h
    have hg : ∀ e ∈ Efc.Pol.lets φ, (if (Efc.Pol.lets φ).contains e then (newNames m (Efc.Pol.lets φ).length).getD
        ((Efc.Pol.lets φ).idxOf e) e else e) = made (m + (Efc.Pol.lets φ).idxOf e) := by
      intro e he
      have hi := List.idxOf_lt_length_of_mem he
      simp [he, newNames, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi, made]
    rw [lets_mapNames]
    refine ⟨?_, fun x hx => ?_, letsOk_mapNames φ, frees_mapNames⟩
    · refine hn.map_on fun e he e' he' hee => ?_
      rw [hg e he, hg e' he'] at hee
      exact (List.idxOf_inj he).1 (by have := made_inj hee; omega)
    · obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
      rw [hg e he]
      exact ⟨_, by omega, by have := List.idxOf_lt_length_of_mem he; omega, rfl⟩
  · cases h

theorem allApart_keeps {evs} : ∀ (m : Nat) (φs φs' : List MFOTL), allApart evs m φs = some φs' →
    (∀ φ ∈ φs, (Efc.Pol.lets φ).Nodup) →
    (φs'.flatMap Efc.Pol.lets).Nodup ∧ (∀ x ∈ φs'.flatMap Efc.Pol.lets, ∃ j, m ≤ j ∧ x = made j) ∧
    ∀ φ' ∈ φs', ∃ φ ∈ φs, (LetsOk φ → LetsOk φ') ∧ φ'.frees = φ.frees
  | m, [], φs', h, _ => by simp only [allApart, Option.some.injEq] at h; subst h; simp
  | m, φ :: φs, φs', h, hn => by
    simp only [allApart] at h
    obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨as', has, h⟩ := Option.bind_eq_some_iff.1 h
    cases h
    obtain ⟨i1, i2, i3⟩ := allApart_keeps (m + (Efc.Pol.lets φ).length) φs as' has
      (fun φ h => hn φ (List.mem_cons_of_mem _ h))
    obtain ⟨a1, a2, a3, a4⟩ := apart_keeps ha (hn φ List.mem_cons_self)
    refine ⟨?_, fun x hx => ?_, fun φ' h => ?_⟩
    · rw [List.flatMap_cons]
      exact List.nodup_append.2 ⟨a1, i1, fun x hx y hy e => by
        subst e
        obtain ⟨j, -, hj, rfl⟩ := a2 x hx
        obtain ⟨j', hj', e⟩ := i2 _ hy
        have := made_inj e; omega⟩
    · rw [List.flatMap_cons] at hx
      rcases List.mem_append.1 hx with hx | hx
      · obtain ⟨j, h1, -, rfl⟩ := a2 x hx; exact ⟨j, h1, rfl⟩
      · obtain ⟨j, h1, rfl⟩ := i2 x hx; exact ⟨j, by omega, rfl⟩
    · rcases List.mem_cons.1 h with rfl | h
      · exact ⟨φ, List.mem_cons_self, a3, a4⟩
      · obtain ⟨ψ, hψ, h'⟩ := i3 φ' h; exact ⟨ψ, List.mem_cons_of_mem _ hψ, h'⟩

theorem flatMap_prune : ∀ L : List MFOTL, ((L.map prune).flatMap Efc.Pol.lets).Sublist (L.flatMap Efc.Pol.lets)
  | [] => .slnil
  | φ :: L => by simpa using (prune_keeps φ).1.append (flatMap_prune L)

/-- The LET names of the policy are below `n`, if they are made names. -/
def Below (n : Nat) (φ : MFOTL) : Prop := ∀ x ∈ Efc.Pol.lets φ, ∀ k, Efc.EF.madeNum x = some k → k < n

theorem forms_keeps {evs can n} {φ f : MFOTL} (h : forms evs can n φ = some f) (hk : Keeps φ) (hni : NoInner φ)
    (hb : Below n φ) : Keeps f := by
  unfold forms at h
  simp only at h
  split at h
  · cases h
  obtain ⟨fs0, hfs0, h⟩ := Option.bind_eq_some_iff.1 h
  have hF := mapM_forall hfs0
  have hall : ∀ g ∈ fs0.eraseDups, (Efc.Pol.lets g).Nodup ∧
      (∀ x ∈ Efc.Pol.lets g, x ∈ Efc.Pol.lets φ ∨
        ∃ j, n ≤ j ∧ j < n + (Efc.Pol.lets φ).length * versions.length ∧ x = made j) ∧
      (LetsOk φ → LetsOk g) ∧ g.frees ⊆ φ.frees := fun g hg => by
    obtain ⟨T, _, hT⟩ := forall2_mem hF g (List.mem_eraseDups.1 hg)
    exact form1_keeps hT hk.names hni
  have hcl : φ.frees = ∅ := by have := hk.closed; rwa [fv_frees] at this
  split at h
  · rename_i f1 heq
    split at h
    · cases h
    · cases h
      obtain ⟨g1, -, g3, g4⟩ := hall f1 (by rw [heq]; simp)
      exact (sk_prune f1).keeps ⟨by rw [fv_frees]; exact Set.subset_empty_iff.1 (hcl ▸ g4), g3 hk.ok, g1⟩
  · rename_i f1 fs _ heq
    obtain ⟨fs', hfs', h⟩ := Option.bind_eq_some_iff.1 h
    cases h
    have hfs : ∀ g ∈ fs, _ := fun g hg => hall g (by rw [heq]; exact List.mem_cons_of_mem _ hg)
    obtain ⟨g1, g2, g3, g4⟩ := hall f1 (by rw [heq]; simp)
    obtain ⟨i1, i2, i3⟩ := allApart_keeps _ fs fs' hfs' fun g hg => (hfs g hg).1
    have hparts := conj_parts ((f1 :: fs').map prune)
    refine ⟨?_, ?_, ?_⟩
    · rw [fv_frees]; simp only [ops]
      apply Set.subset_empty_iff.1
      intro y hy
      obtain ⟨x, hx, hy2⟩ := hparts.2.2 y hy
      obtain ⟨x0, hx0, rfl⟩ := List.mem_map.1 hx
      rw [(prune_keeps x0).2.2] at hy2
      rcases List.mem_cons.1 hx0 with e0 | hx0
      · subst e0; exact hcl ▸ g4 hy2
      · obtain ⟨ψ, hψ, -, e⟩ := i3 x0 hx0
        rw [e] at hy2; exact hcl ▸ (hfs ψ hψ).2.2.2 hy2
    · simp only [LetsOk]
      refine hparts.2.1 fun x hx => ?_
      obtain ⟨x0, hx0, rfl⟩ := List.mem_map.1 hx
      refine (prune_keeps x0).2.1 ?_
      rcases List.mem_cons.1 hx0 with rfl | hx0
      · exact g3 hk.ok
      · obtain ⟨ψ, hψ, ok, -⟩ := i3 x0 hx0; exact ok ((hfs ψ hψ).2.2.1 hk.ok)
    · simp only [Efc.Pol.lets, hparts.1]
      refine (flatMap_prune _).nodup ?_
      rw [List.flatMap_cons]
      exact List.nodup_append.2 ⟨g1, i1, fun x hx y hy e => by
        subst e
        obtain ⟨j', hj', rfl⟩ := i2 _ hy
        rcases g2 _ hx with hx | ⟨j, -, hj, e⟩
        · have := hb _ hx j' (made_num j'); omega
        · have := made_inj e; omega⟩
  · cases h

theorem keeps_sharpen {can n} {ψ ψ' : MFOTL} (h : sharpen can n ψ = some ψ') (hk : Keeps ψ) (hni : NoInner ψ)
    (hb : Below n ψ) : Keeps ψ' := by
  unfold sharpen at h
  split at h
  · rename_i k φ
    obtain ⟨φ', h1, rfl⟩ := Option.map_eq_some_iff.1 h
    have hk' : Keeps φ := ⟨by have := hk.closed; simpa [fv_frees, ops] using this,
      by simpa [LetsOk] using hk.ok, by simpa [Efc.Pol.lets] using hk.names⟩
    have := forms_keeps h1 hk' (by simpa [NoInner] using hni) (by simpa [Below, Efc.Pol.lets] using hb)
    exact ⟨by have := this.closed; simpa [fv_frees, ops] using this, by simpa [LetsOk] using this.ok,
      by simpa [Efc.Pol.lets] using this.names⟩
  · exact forms_keeps h hk hni hb

/-! ## `trim` -/

theorem lets_trimIn (K : List (String × Option (List Bool))) (seen : List String) (φ : MFOTL) :
    Efc.Pol.lets (trimIn K seen φ) = Efc.Pol.lets φ := by
  fun_induction trimIn K seen φ <;> simp_all (config := {zetaDelta := true}) [Efc.Pol.lets]

theorem letsOk_trimIn (K : List (String × Option (List Bool))) (seen : List String) (φ : MFOTL) :
    LetsOk φ → LetsOk (trimIn K seen φ) := by
  have key : ∀ {K seen e xs φ ψ}, (∀ x ∈ φ.frees, x ∈ xs) → xs.Nodup →
      (∀ x ∈ (trimIn K seen φ).frees, x ∈ ((keepOf seen e xs (trimIn K seen φ) ψ).map (pick · xs)).getD xs) ∧
      (((keepOf seen e xs (trimIn K seen φ) ψ).map (pick · xs)).getD xs).Nodup := by
    intro K seen e xs φ ψ h1 h2
    rcases hm : keepOf seen e xs (trimIn K seen φ) ψ with _ | bs
    · exact ⟨fun x hx => h1 x (Trim.trimIn_frees K seen φ x hx), h2⟩
    · obtain ⟨rfl, -⟩ := Trim.keepOf_some hm
      exact ⟨fun x hx => Trim.mem_pick_map.2 ⟨h1 x (Trim.trimIn_frees K seen φ x hx), by simpa [List.elem_iff] using mem_fvL.2 hx⟩,
        (Trim.pick_sublist _ xs).nodup h2⟩
  fun_induction trimIn K seen φ <;> intro h <;> simp only [LetsOk] at h ⊢
  all_goals first
    | trivial
    | exact ⟨(key h.1 h.2.1).1, (key h.1 h.2.1).2, ‹LetsOk _ → LetsOk _› h.2.2.1, ‹LetsOk _ → LetsOk _› h.2.2.2⟩
    | exact ⟨‹LetsOk _ → LetsOk (trimIn _ _ _)› h.1, ‹LetsOk _ → LetsOk (trimIn _ _ _)› h.2⟩
    | exact ‹LetsOk _ → LetsOk _› h
    | skip

theorem keeps_trim {evs : List String} {φ : MFOTL} (hk : Keeps φ) : Keeps (trim evs φ) := by
  refine ⟨Trim.trim_closed hk.closed, ?_, ?_⟩
  all_goals unfold trim; split
  · exact letsOk_trimIn [] evs φ hk.ok
  · exact hk.ok
  · rw [lets_trimIn]; exact hk.names
  · exact hk.names

/-! ## `spread` -/

theorem VK.keeps {a b : MFOTL} (h : VK a b) (hk : Keeps b) : Keeps a := by
  refine ⟨?_, h.2.1 hk.ok, h.1 ▸ hk.names⟩
  have hc := hk.closed; rw [fv_frees] at hc ⊢; exact Set.subset_empty_iff.1 (hc ▸ h.2.2)

theorem vk_imply {ε : MFOTL} (hε : Efc.Pol.lets ε = []) (φ : MFOTL) : VK (imply ε φ) (.and ε φ) := by
  fun_induction imply ε φ with
  | case1 h x φ hc ih =>
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at hc
    obtain ⟨a, b, c⟩ := ih
    refine ⟨by simpa [Efc.Pol.lets] using a, fun g => b g, fun z hz => ?_⟩
    simp only [ops] at hz c ⊢
    rcases c hz.1 with h | h
    · exact .inl h
    · exact .inr ⟨h, hz.2⟩
  | case2 => exact ⟨rfl, id, subset_rfl⟩
  | case3 => exact ⟨rfl, id, subset_rfl⟩

theorem vk_turn (p : Bool) (φ : MFOTL) : VK (turn p φ) φ := by
  fun_induction turn p φ with
  | case1 p h y k q g z t c φ hc ih =>
    refine VK.trans ?_ (VK.note h (VK.ex y (VK.note k (VK.and (VK.refl (φ := .note q (.eq (.app g [.var z, t]) c))) ih))))
    obtain ⟨a, b, d⟩ := vk_imply (ε := .note q (.eq (.app g [.var z, t]) c)) rfl (turn p φ)
    refine ⟨a, b, ?_⟩
    simp only [ops] at d ⊢
    exact Set.diff_subset_diff_left d
  | case2 p h y k q g z t c φ hc ih => exact .note h (.ex y (.note k (.and .refl ih)))
  | case3 => exact .note _ ‹_›
  | case4 => exact .neg ‹_›
  | case5 => exact .ex _ ‹_›
  | case6 => exact .prev _ ‹_›
  | case7 => exact .next _ ‹_›
  | case8 => exact .and ‹_› ‹_›
  | case9 => exact .since _ ‹_› ‹_›
  | case10 => exact .until _ ‹_› ‹_›
  | case11 => exact .letin _ _ .refl ‹_›
  | case12 => exact .refl

theorem vk_uniq (vs : List String) (φ : MFOTL) : VK (uniq vs φ).1 φ := by
  induction φ generalizing vs with
  | ex x φ ih =>
    unfold uniq
    dsimp only
    split
    · exact .ex x (ih _)
    · split
      · exact .ex x (ih _)
      · refine VK.trans ?_ (.ex x (ih (x :: vs)))
        obtain ⟨a, b, c⟩ := ren_keeps (x := x) (y := newVar ((uniq (x :: vs) φ).2 ++ varsAll (uniq (x :: vs) φ).1) x) (uniq (x :: vs) φ).1
        refine ⟨a, b, fun w hw => ?_⟩
        simp only [ops] at hw ⊢
        rcases c w hw.1 with ⟨h, hx⟩ | h
        · exact ⟨h, hx⟩
        · exact absurd h hw.2
  | neg φ ih => exact .neg (ih _)
  | note h φ ih => exact .note h (ih _)
  | prev i φ ih => exact .prev i (ih _)
  | next i φ ih => exact .next i (ih _)
  | and φ ψ h1 h2 => exact .and (h1 _) (h2 _)
  | since i φ ψ h1 h2 => exact .since i (h1 _) (h2 _)
  | «until» i φ ψ h1 h2 => exact .until i (h1 _) (h2 _)
  | letin e xs φ ψ h1 h2 => exact .letin e xs .refl (h2 _)
  | top | pred | eq | agg => exact .refl

theorem exAll_lets {xs φ} : Efc.Pol.lets (exAll (xs, φ)) = Efc.Pol.lets φ ∧ (LetsOk (exAll (xs, φ)) ↔ LetsOk φ) ∧
    ∀ z, z ∈ (exAll (xs, φ)).frees ↔ z ∈ φ.frees ∧ z ∉ xs := by
  induction xs with
  | nil => exact ⟨rfl, Iff.rfl, fun z => by simp [exAll]⟩
  | cons x xs ih =>
    refine ⟨ih.1, ih.2.1, fun z => ?_⟩
    have := ih.2.2 z
    change z ∈ (exAll (xs, φ)).frees \ {x} ↔ _
    simp only [Set.mem_diff, this, Set.mem_singleton_iff, List.mem_cons, not_or]
    tauto

theorem vk_up (b : Bool) (φ : MFOTL) : VK (exAll (up b φ)) φ := by
  have hn : ∀ {xs h φ}, VK (exAll (xs, .note h φ)) (exAll (xs, φ)) := fun {xs h φ} => by
    have h1 := exAll_lets (xs := xs) (φ := φ); have h2 := exAll_lets (xs := xs) (φ := .note h φ)
    exact ⟨h2.1.trans h1.1.symm, fun g => h2.2.1.2 (h1.2.1.1 g), fun z hz => (h1.2.2 z).2 ((h2.2.2 z).1 hz)⟩
  fun_induction up b φ with
  | case1 => exact .note _ (.ex _ ‹_›)
  | case2 => exact .note _ (.ex _ ‹_›)
  | case3 => exact hn.trans (.note _ ‹_›)
  | case4 b φ ψ p q hc ih1 ih2 =>
    refine VK.trans ?_ (.and ih1 ih2)
    have h1 := exAll_lets (xs := p.1) (φ := p.2); have h2 := exAll_lets (xs := q.1) (φ := q.2)
    refine ⟨exAll_lets.1.trans ?_, fun ⟨u, w⟩ => exAll_lets.2.1.2 ⟨h1.2.1.1 u, h2.2.1.1 w⟩, fun z hz => ?_⟩
    · show Efc.Pol.lets p.2 ++ Efc.Pol.lets q.2 = Efc.Pol.lets (exAll p) ++ Efc.Pol.lets (exAll q)
      rw [← Prod.mk.eta (p := p), ← Prod.mk.eta (p := q), h1.1, h2.1]
    · obtain ⟨h, hx⟩ := (exAll_lets.2.2 z).1 hz
      rw [List.mem_append, not_or] at hx
      exact h.imp (fun h => (h1.2.2 z).2 ⟨h, hx.1⟩) fun h => (h2.2.2 z).2 ⟨h, hx.2⟩
  | case5 _ _ _ p q _ ih1 ih2 => exact .and ih1 ih2
  | case6 _ _ ih => exact .neg ih
  | case7 _ _ _ ih => exact .ex _ ih
  | case8 _ _ _ ih => exact .prev _ ih
  | case9 _ _ _ ih => exact .next _ ih
  | case10 _ _ _ _ ih1 ih2 => exact .since _ ih1 ih2
  | case11 _ _ _ _ ih1 ih2 => exact .until _ ih1 ih2
  | case12 _ _ _ _ _ ih1 ih2 => exact .letin _ _ ih1 ih2
  | case13 => exact .refl

theorem keeps_spread {φ φ' : MFOTL} (h : spread φ = some φ') (hk : Keeps φ) : Keeps φ' := by
  unfold spread at h
  split at h <;> [skip; cases h]
  dsimp only at h
  split at h <;> cases h
  exact ((vk_up _ _).trans ((vk_uniq _ _).trans (vk_turn _ _))).keeps hk

/-! ## The candidates -/

section Cand
variable {can : List (String × Bool × Bool)} {T : Types} {n : Nat}
  (hS : ∀ {a b : MFOTL}, sharpen can n a = some b → Keeps a → Keeps b)
  (hP : ∀ {a b : MFOTL}, pull a = some b → Keeps a → Keeps b)
  (hC : ∀ {a b : MFOTL}, cover (builtins ++ can.map (·.1)) a = some b → Keeps a → Keeps b)
include hS hP

theorem keeps_ofOne {ψ χ : MFOTL} (hk : Keeps ψ) (h : χ ∈ ofOne can n ψ) : Keeps χ := by
  simp only [ofOne, List.mem_append, Option.mem_toList, List.mem_singleton] at h
  rcases h with (h | h) | rfl
  exacts [hS h hk, hP h hk, hk]

theorem keeps_withChoose {ψ χ : MFOTL} (hk : Keeps ψ) (h : χ ∈ withChoose can T n ψ) : Keeps χ := by
  simp only [withChoose, List.mem_append] at h
  rcases h with h | h
  · exact keeps_ofOne hS hP hk h
  · rcases e : choose zero can T ψ with _ | ω
    · simp [e] at h
    · simp only [e, Option.map_some, Option.getD_some] at h
      exact keeps_ofOne hS hP (keeps_choose e hk) h

include hC

theorem keeps_withCover {ψ χ : MFOTL} (hk : Keeps ψ) (h : χ ∈ withCover can T n ψ) : Keeps χ := by
  simp only [withCover, List.mem_append] at h
  rcases h with h | h
  · exact keeps_withChoose hS hP hk h
  · rcases e : cover (builtins ++ can.map (·.1)) ψ with _ | ω
    · simp [e] at h
    · simp only [e, Option.map_some, Option.getD_some] at h
      exact keeps_withChoose hS hP (hC e hk) h

theorem keeps_candidatesOf {φ χ : MFOTL} (hk : Keeps φ) (h : χ ∈ candidatesOf can T n φ) : Keeps χ := by
  unfold candidatesOf at h
  simp only at h
  have h0 : Keeps ((prepare φ).getD φ) := by
    rcases e : prepare φ with _ | ψ
    · exact hk
    · exact keeps_prepare e hk
  generalize hψ0 : (prepare φ).getD φ = ψ0 at h h0
  generalize hν : (if (fvL φ).isEmpty then Efc.Pol.norm (builtins ++ can.map (·.1)) ψ0 else ψ0) = ν at h
  have hν' : Keeps ν := by subst hν; split; exacts [keeps_norm h0, h0]
  have hs : ∀ ψ ∈ (if ν == ψ0 then [ψ0] else [ψ0, ν]), Keeps ψ := by
    intro ψ hψ
    split at hψ
    · rw [List.mem_singleton] at hψ; subst hψ; exact h0
    · rcases List.mem_cons.1 hψ with rfl | hψ
      · exact h0
      · rw [List.mem_singleton] at hψ; subst hψ; exact hν'
  simp only [List.mem_append, List.mem_flatMap] at h
  rcases h with ⟨ψ, hψ, h⟩ | ⟨ψ, ⟨ψ0, hψ0, hψ⟩, h⟩
  · exact keeps_withCover hS hP hC (hs ψ hψ) h
  · exact keeps_withCover hS hP hC (keeps_flattens hψ (hs ψ0 hψ0)) h

theorem keeps_spreads {φ χ : MFOTL} (hk : Keeps φ) (h : χ ∈ spreads can T n φ) : Keeps χ := by
  have h0 : Keeps ((prepare φ).getD φ) := by
    rcases e : prepare φ with _ | ψ
    · exact hk
    · exact keeps_prepare e hk
  unfold spreads at h
  split at h
  · rcases e : spread (Efc.Pol.norm (builtins ++ can.map (·.1)) ((prepare φ).getD φ)) with _ | ω
    · simp [e] at h
    · simp only [e, Option.map_some, Option.getD_some] at h
      exact keeps_withCover hS hP hC (keeps_spread e (keeps_norm h0)) h
  · cases h

/-- **Every candidate keeps what the front end needs of the LETs**, if the policy does, and if `sharpen`, `pull` and
    `cover` do (`keeps_sharpen` under its two conditions; `pull` and `cover` with their guards). -/
theorem candidates_keep {φ χ : MFOTL} (hk : Keeps φ) (h : χ ∈ candidates can T n φ) : Keeps χ := by
  unfold candidates at h
  simp only at h
  have hφs : ∀ ψ ∈ candidatesOf can T n φ ++ ((firm φ).map (candidatesOf can T n)).getD [], Keeps ψ := by
    intro ψ hψ
    rcases List.mem_append.1 hψ with hψ | hψ
    · exact keeps_candidatesOf hS hP hC hk hψ
    · rcases e : firm φ with _ | φ'
      · simp [e] at hψ
      · simp only [e, Option.map_some, Option.getD_some] at hψ
        exact keeps_candidatesOf hS hP hC (keeps_firm e hk) hψ
  obtain ⟨ψ, h1, rfl⟩ := List.mem_map.1 (List.mem_filter.1 (List.mem_eraseDups.1 h)).1
  refine keeps_trim ?_
  rcases List.mem_append.1 h1 with h1 | h1
  swap
  · exact keeps_spreads hS hP hC hk h1
  rcases List.mem_append.1 h1 with h1 | h1
  · exact hφs ψ h1
  · obtain ⟨ψ, hψ, hr⟩ := List.mem_filterMap.1 h1
    rcases List.mem_cons.1 hψ with rfl | hψ
    · exact keeps_reads hr hk
    · exact keeps_reads hr (hφs ψ hψ)

end Cand

end EnfflashVerified.LetKeeps
