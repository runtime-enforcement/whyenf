import Proof.New.Sharpen

/-! # `Efc.Pol.go` follows the rules (`go_sharp`) -/

attribute [-instance] Efc.instVarLikeString in
deriving instance ReflBEq, LawfulBEq for EnfflashVerified.Const
deriving instance ReflBEq, LawfulBEq for Draft.Interval

namespace Efc.Pol
open EnfflashVerified (MFOTL)

mutual
theorem same_eq : ∀ t u, Term.same t u = true → t = u
  | .var _, .var _, h => by rw [eq_of_beq (show (_ == _) = true from h)]
  | .const _, .const _, h => by rw [eq_of_beq (show (_ == _) = true from h)]
  | .app _ ts, .app _ us, h => by
      simp only [Term.same, Bool.and_eq_true, beq_iff_eq] at h; rw [h.1, sames_eq ts us h.2]
  | .var _, .const _, h | .var _, .app .., h | .const _, .var _, h | .const _, .app .., h | .app .., .var _, h
  | .app .., .const _, h => by simp [Term.same] at h
theorem sames_eq : ∀ ts us, Term.sames ts us = true → ts = us
  | [], [], _ => rfl
  | t :: ts, u :: us, h => by simp only [Term.sames, Bool.and_eq_true] at h; rw [same_eq t u h.1, sames_eq ts us h.2]
  | [], _ :: _, h | _ :: _, [], h => by simp [Term.sames] at h
end
mutual
theorem same_refl : ∀ t, Term.same t t = true
  | .var _ | .const _ => by simp [Term.same]
  | .app _ ts => by simp [Term.same, sames_refl ts]
theorem sames_refl : ∀ ts, Term.sames ts ts = true
  | [] => rfl
  | t :: ts => by simp [Term.sames, same_refl t, sames_refl ts]
end
instance : ReflBEq PTerm := ⟨fun {t} => same_refl t⟩
instance : LawfulBEq PTerm := ⟨fun {t u} h => same_eq t u h⟩

theorem sameF_eq : ∀ {φ φ' : MFOTL}, sameF φ φ' = true → φ = φ' := by
  intro φ φ'
  fun_induction sameF φ φ' with
  | case1 => exact fun _ => rfl
  | case2 e ts e' ts' =>
    intro h
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h
    obtain rfl := eq_of_beq (α := String) h1; obtain rfl := eq_of_beq (α := List PTerm) h2; rfl
  | case3 φ φ' ih => exact fun h => congrArg _ (ih h)
  | case4 φ ψ φ' ψ' ih1 ih2 =>
    intro h
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h
    obtain rfl := ih1 h1; obtain rfl := ih2 h2; rfl
  | case5 x φ x' φ' ih =>
    intro h
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h
    obtain rfl := eq_of_beq (α := String) h1; obtain rfl := ih h2; rfl
  | case6 I φ I' φ' ih | case7 I φ I' φ' ih =>
    intro h
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h
    obtain rfl := eq_of_beq h1; obtain rfl := ih h2; rfl
  | case8 I φ ψ I' φ' ψ' ih1 ih2 | case9 I φ ψ I' φ' ψ' ih1 ih2 =>
    intro h
    obtain ⟨h1, h⟩ := Bool.and_eq_true_iff.1 h
    obtain ⟨h2, h3⟩ := Bool.and_eq_true_iff.1 h
    obtain rfl := eq_of_beq h1; obtain rfl := ih1 h2; obtain rfl := ih2 h3; rfl
  | case10 e xs φ ψ e' xs' φ' ψ' ih1 ih2 =>
    intro h
    obtain ⟨h1, h⟩ := Bool.and_eq_true_iff.1 h
    obtain ⟨h2, h⟩ := Bool.and_eq_true_iff.1 h
    obtain ⟨h3, h4⟩ := Bool.and_eq_true_iff.1 h
    obtain rfl := eq_of_beq (α := String) h1; obtain rfl := eq_of_beq (α := List String) h2
    obtain rfl := ih1 h3; obtain rfl := ih2 h4; rfl
  | case11 ys ω ts gs φ ys' ω' ts' gs' φ' ih =>
    intro h
    obtain ⟨h1, h⟩ := Bool.and_eq_true_iff.1 h
    obtain ⟨h2, h⟩ := Bool.and_eq_true_iff.1 h
    obtain ⟨h3, h⟩ := Bool.and_eq_true_iff.1 h
    obtain ⟨h4, h5⟩ := Bool.and_eq_true_iff.1 h
    obtain rfl := eq_of_beq (α := List String) h1; obtain rfl := eq_of_beq (α := String) h2
    obtain rfl := eq_of_beq (α := List PTerm) h3; obtain rfl := eq_of_beq (α := List String) h4; obtain rfl := ih h5; rfl
  | case12 t c t' c' =>
    intro h
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h
    obtain rfl := eq_of_beq (α := PTerm) h1; obtain rfl := eq_of_beq (α := EnfflashVerified.Const) h2; rfl
  | case13 h φ h' φ' ih =>
    intro g
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 g
    obtain rfl := eq_of_beq h1; obtain rfl := ih h2; rfl
  | case14 => intro h; cases h

theorem and_true {a b : Bool} (ha : a = true) (hb : b = true) : (a && b) = true := by rw [ha, hb]; rfl

theorem sameF_refl : ∀ φ : MFOTL, sameF φ φ = true
  | .top => rfl
  | .pred e ts => and_true (beq_self_eq_true (α := String) e) (beq_self_eq_true (α := List PTerm) ts)
  | .neg φ => sameF_refl φ
  | .and φ ψ => and_true (sameF_refl φ) (sameF_refl ψ)
  | .ex x φ => and_true (beq_self_eq_true (α := String) x) (sameF_refl φ)
  | .next I φ | .prev I φ => and_true (beq_self_eq_true I) (sameF_refl φ)
  | .since I φ ψ | .«until» I φ ψ => and_true (beq_self_eq_true I) (and_true (sameF_refl φ) (sameF_refl ψ))
  | .letin e xs φ ψ => and_true (beq_self_eq_true (α := String) e) (and_true (beq_self_eq_true (α := List String) xs)
      (and_true (sameF_refl φ) (sameF_refl ψ)))
  | .agg ys ω ts gs φ => and_true (beq_self_eq_true (α := List String) ys) (and_true (beq_self_eq_true (α := String) ω)
      (and_true (beq_self_eq_true (α := List PTerm) ts) (and_true (beq_self_eq_true (α := List String) gs) (sameF_refl φ))))
  | .eq t c => and_true (beq_self_eq_true (α := PTerm) t) (beq_self_eq_true (α := EnfflashVerified.Const) c)
  | .note h φ => and_true (beq_self_eq_true h) (sameF_refl φ)

instance : ReflBEq MFOTL := ⟨fun {φ} => sameF_refl φ⟩
instance : LawfulBEq MFOTL := ⟨fun {_ _} h => sameF_eq h⟩
end Efc.Pol

namespace EnfflashVerified.Sharpen
open Draft.Formula Aeneas Aeneas.Std
open Efc.Pol (Pos Part Sc go okName names fvL)

/-! ## Names -/

def scope (Γ : Sc) : Scope :=
  ⟨{q | q ∈ Γ.plain}, fun r c lo r' => (r, c, lo, r') ∈ Γ.lets, {q | q ∈ Γ.free}⟩

/-! ## The rules for `future` -/
variable {M : Meaning} {T : List Part} {Γ : Scope} {c : Pos} {lo : Bool}

theorem Sharp.noteL {h φ φ'} (s : Sharp M T Γ c lo φ φ') : Sharp M T Γ c lo (note h φ) φ' :=
  s.means (fun _ _ _ => Iff.rfl) fun _ _ _ => Iff.rfl
theorem Sharp.noteR {h φ φ'} (s : Sharp M T Γ c lo φ φ') : Sharp M T Γ c lo φ (note h φ') :=
  s.means (fun _ _ _ => Iff.rfl) fun _ _ _ => Iff.rfl
theorem Sharp.not2 {φ φ' : MFOTL} (s : Sharp M T Γ c lo φ (Draft.Formula.neg (Draft.Formula.neg φ'))) : Sharp M T Γ c lo φ φ' :=
  s.means (fun _ _ _ => Iff.rfl) fun _ _ _ => not_not
theorem Sharp.tt {φ} : Sharp M T Γ c false φ Efc.Pol.tt := .any (.noteR .upper)
theorem Sharp.ff {φ} : Sharp M T Γ c true φ Efc.Pol.ff := .any (.noteR .bot)

theorem part_mem {I ψ x} (h : Efc.Pol.part T I ψ = some x) : x ∈ T ∧ I = upTo x.b ∧ x.e = ψ := by
  unfold Efc.Pol.part at h
  split at h
  · rename_i h0
    have h1 := List.find?_some h
    simp only [Bool.and_eq_true, beq_iff_eq] at h0 h1
    refine ⟨List.mem_of_find?_eq_some h, ?_, h1.2⟩
    cases I; simp only at h0 h1; simp [upTo, h0, h1.1]
  · cases h

theorem future_sharp {ev : Bool} {I χ ψ ψ' φ'} (hev : ev = true → χ = top)
    (hψ : ∀ x, ψ' = some x → Sharp M T Γ .any true ψ x)
    (h : Efc.Pol.future (if ev then Efc.Pol.part T I ψ else none) c lo false (I.lo == 0) ψ ψ' = some φ') :
    Sharp M T Γ c lo («until» I χ ψ) φ' := by
  unfold Efc.Pol.future at h
  simp only [Bool.false_eq_true, if_false] at h
  split at h
  · rename_i x hx
    split at hx
    · rename_i hev'
      obtain ⟨h1, rfl, rfl⟩ := part_mem hx
      obtain rfl := hev hev'
      split at h <;> cases h
      · rename_i ht
        split
        · rename_i hc
          cases lo
          · exact .tt
          · simp only [Bool.not_true, Bool.or_false, Bool.or_eq_true, beq_iff_eq] at hc
            rcases hc with rfl | rfl
            exacts [.noteR (.nowT h1 ht), .noteR (.lateT h1 ht)]
        · rename_i hc
          simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at hc
          rw [hc.2]; exact .any (.lower h1)
      · rename_i ht
        split
        · rename_i hc
          by_cases h2 : c = .any
          · subst h2
            obtain rfl : lo = true := by simpa using hc
            exact .lower h1
          · exact .falseE h1 (by simpa using ht) h2
        · rename_i hc
          simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hc
          rw [hc.2]; exact .tt
    · cases hx
  · split at h
    · rename_i hl
      cases h
      obtain rfl : lo = false := by simpa using hl
      exact .tt
    · rename_i hl
      obtain rfl : lo = true := by simpa using hl
      split at h
      · rename_i h0
        cases I; simp only [beq_iff_eq] at h0; subst h0
        exact .any (.early (hψ _ h))
      · cases h; exact .ff

/-- `ALWAYS` -/
theorem dual_sharp {I ψ ψ' φ'} (hψ : ∀ x, ψ' = some x → Sharp M T Γ .any false ψ x)
    (h : Efc.Pol.future (Efc.Pol.part T I (neg ψ)) c.neg (!lo) true (I.lo == 0) ψ ψ' = some φ') :
    Sharp M T Γ c lo (neg («until» I top (neg ψ))) φ' := by
  have key : ∀ {χ}, Sharp M T Γ c.neg (!lo) («until» I top (neg ψ)) (neg χ) → Sharp M T Γ c lo (neg («until» I top (neg ψ))) χ :=
    fun h => .not2 (.neg h)
  unfold Efc.Pol.future at h
  simp only [if_true] at h
  split at h
  · rename_i x hx
    obtain ⟨h1, rfl, he⟩ := part_mem hx
    split at h <;> cases h
    · rename_i ht
      split
      · rename_i hc
        cases lo
        · simp only [Bool.not_false, Bool.not_true, Bool.or_false, Bool.or_eq_true, beq_iff_eq] at hc
          refine .noteR (.neg ?_)
          rw [← he]
          rcases hc with hc | hc
          · rw [hc]; exact .nowT h1 ht
          · rw [hc]; exact .lateT h1 ht
        · exact .ff
      · rename_i hc
        obtain rfl : lo = false := by cases lo <;> simp_all
        refine key ?_
        rw [← he]; exact .any (.lower h1)
    · rename_i ht
      split
      · rename_i hc
        refine key ?_
        rw [← he]
        by_cases h2 : c.neg = .any
        · rw [h2] at hc ⊢
          have : (!lo) = true := by simpa using hc
          rw [this]; exact .lower h1
        · exact .falseE h1 (by simpa using ht) h2
      · rename_i hc
        obtain rfl : lo = true := by cases lo <;> simp_all
        exact .ff
  · split at h
    · rename_i hl
      cases h
      obtain rfl : lo = true := by simpa using hl
      exact .ff
    · rename_i hl
      obtain rfl : lo = false := by simpa using hl
      split at h
      · rename_i h0
        cases I; simp only [beq_iff_eq] at h0; subst h0
        exact key (.any (.early (.neg (hψ _ h))))
      · cases h; exact .tt

theorem Sharp.interval {I : Interval} (h : (I.lo == 0) = true) : I = upTo I.hi := by
  cases I; simp only [beq_iff_eq] at h; simp [upTo, h]

/-! ## `go` -/

theorem uses_same {Γ : Sc} {φ} (h : Γ.same φ = true) : Uses ((scope Γ).plain ∪ (scope Γ).free) φ := fun q hq => by
  simp only [Sc.same, List.all_eq_true, Bool.or_eq_true, List.contains_iff_mem] at h
  exact h q hq

mutual
theorem eval_fv {M : Meaning} {v v' : String → Value} : ∀ t : Term, (∀ x ∈ Efc.Pol.Term.varsL t, v x = v' x) → t.value M v = t.value M v'
  | .var x, h => by simp only [ops]; exact h x (by simp [Efc.Pol.Term.varsL])
  | .const _, _ => by simp only [ops]
  | .app f ts, h => by simp only [ops]; rw [evals_fv ts h]
theorem evals_fv {M : Meaning} {v v' : String → Value} : ∀ ts : List Term, (∀ x ∈ Efc.Pol.Term.varsLs ts, v x = v' x) →
    ts.map (Draft.Term.value M v) = ts.map (Draft.Term.value M v')
  | [], _ => rfl
  | t :: ts, h => by
      rw [List.map_cons, List.map_cons, eval_fv t fun x hx => h x (by simp [Efc.Pol.Term.varsLs, hx]),
        evals_fv ts fun x hx => h x (by simp [Efc.Pol.Term.varsLs, hx])]
end

mutual
theorem mem_varsL {x} : ∀ {t : Term}, x ∈ Efc.Pol.Term.varsL t ↔ x ∈ t.frees
  | .var y => by simp [Efc.Pol.Term.varsL, ops]
  | .const _ => by simp [Efc.Pol.Term.varsL, ops]
  | .app f ts => by simp [Efc.Pol.Term.varsL, ops, mem_varsLs (ts := ts)]
theorem mem_varsLs {x} : ∀ {ts : List Term}, x ∈ Efc.Pol.Term.varsLs ts ↔ ∃ t ∈ ts, x ∈ t.frees
  | [] => by simp [Efc.Pol.Term.varsLs]
  | t :: ts => by simp [Efc.Pol.Term.varsLs, mem_varsL (t := t), mem_varsLs (ts := ts)]
end

theorem mem_fvL {x} : ∀ {φ : MFOTL}, x ∈ fvL φ ↔ x ∈ φ.frees
  | top => by simp [fvL, ops]
  | pred _ ts => by simp [fvL, ops, mem_varsLs]
  | eq t _ => by simp [fvL, ops, mem_varsL]
  | neg φ | next _ φ | prev _ φ | note _ φ => by simp only [fvL, ops, mem_fvL (φ := φ)]
  | .and φ ψ | since _ φ ψ | «until» _ φ ψ => by
      simp only [fvL, ops, List.mem_append, Set.mem_union, mem_fvL (φ := φ), mem_fvL (φ := ψ)]
  | ex y φ => by simp [fvL, ops, mem_fvL (φ := φ)]
  | letin _ _ _ ψ => by simp only [fvL, ops, mem_fvL (φ := ψ)]
  | agg ys _ _ gs _ => by simp [fvL, ops]

/-- Only the variables of `fvL` matter. -/
theorem sat_fvL {M : Meaning} : ∀ {φ : MFOTL}, Efc.Pol.aggOk φ = true → ∀ {σ v v' j}, (∀ x ∈ fvL φ, v x = v' x) →
    φ.On M σ v j → φ.On M σ v' j
  | top, _, _, _, _, _, _, _ => trivial
  | pred e ts, _, σ, _, _, j, h, h1 => (congrArg (fun a => (e, a) ∈ σ.D j) (evals_fv ts h)).mp h1
  | eq t _, _, _, _, _, _, h, h1 => (eval_fv t h).symm.trans h1
  | neg φ, ho, _, _, _, _, h, h1 => fun h2 => h1 (sat_fvL (φ := φ) ho (fun x hx => (h x hx).symm) h2)
  | note _ φ, ho, _, _, _, _, h, h1 => sat_fvL (φ := φ) ho h h1
  | .and φ ψ, ho, _, _, _, _, h, ⟨h1, h2⟩ => by
      simp only [Efc.Pol.aggOk, Bool.and_eq_true] at ho
      exact ⟨sat_fvL ho.1 (fun x hx => h x (by simp [fvL, hx])) h1, sat_fvL ho.2 (fun x hx => h x (by simp [fvL, hx])) h2⟩
  | ex y φ, ho, _, _, _, _, h, ⟨d, h1⟩ => ⟨d, sat_fvL (φ := φ) ho (fun x hx => by
      by_cases hy : x = y
      · subst hy; simp
      · exact (Function.update_of_ne hy _ _).trans ((h x (by simp [fvL, hx, hy])).trans (Function.update_of_ne hy _ _).symm)) h1⟩
  | next _ φ, ho, _, _, _, _, h, ⟨h1, h2⟩ => ⟨sat_fvL (φ := φ) ho h h1, h2⟩
  | prev _ φ, ho, _, _, _, _, h, ⟨h0, h1, h2⟩ => ⟨h0, sat_fvL (φ := φ) ho h h1, h2⟩
  | since _ φ ψ, ho, _, _, _, _, h, ⟨k, h1, h2, h3, h4⟩ => by
      simp only [Efc.Pol.aggOk, Bool.and_eq_true] at ho
      exact ⟨k, h1, h2, sat_fvL ho.2 (fun x hx => h x (by simp [fvL, hx])) h3,
        fun m a b => sat_fvL ho.1 (fun x hx => h x (by simp [fvL, hx])) (h4 m a b)⟩
  | «until» _ φ ψ, ho, _, _, _, _, h, ⟨k, h1, h2, h3, h4⟩ => by
      simp only [Efc.Pol.aggOk, Bool.and_eq_true] at ho
      exact ⟨k, h1, h2, sat_fvL ho.2 (fun x hx => h x (by simp [fvL, hx])) h3,
        fun m a b => sat_fvL ho.1 (fun x hx => h x (by simp [fvL, hx])) (h4 m a b)⟩
  | letin e xs φ ψ, ho, σ, v, v', j, h, h1 => by
      simp only [Efc.Pol.aggOk, Bool.and_eq_true] at ho
      exact sat_fvL (φ := ψ) (σ := ext M σ e xs φ σ) ho.2 h h1
  | agg ys op ts gs φ, ho, σ, v, v', j, h, h1 => by
      classical
      simp only [Efc.Pol.aggOk, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at ho
      simp only [fvL, List.mem_append] at h
      let G := fun u : String → Value => {w | φ.On M σ w j ∧ (∀ x ∈ gs, w x = u x) ∧ ∀ x ∉ φ.frees, w x = u x}
      let r := fun (u w : String → Value) (x : String) => if x ∈ φ.frees then w x else u x
      have hr : ∀ u u', (∀ x ∈ gs, u x = u' x) → ∀ w ∈ G u, r u' w ∈ G u' := fun u u' hu w ⟨a, b, c⟩ =>
        ⟨sat_fvL ho.2 (fun x hx => by simp [r, mem_fvL.1 hx]) a,
          fun x hx => by by_cases hf : x ∈ φ.frees <;> simp [r, hf, b x hx, hu x hx], fun x hx => by simp [r, hx]⟩
      have hb : ∀ u u', ∀ w ∈ G u, r u (r u' w) = w := fun u u' w ⟨a, b, c⟩ => by
        funext x; by_cases hf : x ∈ φ.frees
        · simp [r, hf]
        · simp [r, hf, c x hf]
      have hg : ∀ x ∈ gs, v x = v' x := fun x hx => h x (.inl hx)
      have hG : G v' = r v' '' G v := Set.ext fun w => ⟨fun hw => ⟨r v w, hr v' v (fun x hx => (hg x hx).symm) w hw, hb v' v w hw⟩,
        fun ⟨u, hu, e⟩ => e ▸ hr v v' hg u hu⟩
      obtain ⟨g1, g2, ⟨w, hw⟩, fin, h2⟩ := on_agg.1 h1
      change (G v).Finite at fin
      have fin' : (G v').Finite := hG ▸ fin.image _
      refine on_agg.2 ⟨g1, g2, ⟨_, hr v v' hg w hw⟩, fin', ?_⟩
      show ys.map v' ∈ M.agg (str op) ys.length ((Set.Finite.toFinset (s := G v') fin').val.map fun v' => ts.map (Draft.Term.value M v'))
      have h3 : fin'.toFinset = fin.toFinset.image (r v') := by ext w; simp [hG]
      have h4 : Set.InjOn (r v') fin.toFinset := fun a ha b hb' e => by
        have := congrArg (r v) e
        rwa [hb v v' a (by simpa using ha), hb v v' b (by simpa using hb')] at this
      rw [h3, Finset.image_val_of_injOn h4, Multiset.map_map, ← List.map_inj_left.2 fun x hx => h x (.inr hx)]
      have hc : (fun w => ts.map (Draft.Term.value M w)) ∘ r v' = fun w => ts.map (Draft.Term.value M w) :=
        funext fun w => evals_fv ts fun x hx => by simp [r, mem_fvL.1 (ho.1 x hx)]
      rw [hc]; exact h2

theorem local_of {M : Meaning} {xs φ} (h : (fvL φ).all xs.contains = true) (ho : Efc.Pol.aggOk φ = true) : Local M xs φ :=
  fun σ v v' j hv => by
    simp only [List.all_eq_true, List.contains_iff_mem] at h
    exact sat_fvL ho fun x hx => List.map_inj_left.1 hv x (h x hx)

theorem K_mem {I J : Interval} {n} : n ∈ Efc.Pol.meet I J ↔ n ∈ I ∧ n ∈ J := by
  obtain ⟨a, x⟩ := I; obtain ⟨b, y⟩ := J
  cases x <;> cases y <;> simp [Efc.Pol.meet, Membership.mem] <;> omega

theorem versions_of {h : String} {xs : List String} {f : Pos × Bool × String → Option (String × MFOTL)} : ∀ {W bs}, W.mapM f = some bs →
    (∀ x b, f x = some b → b.1 = x.2.2) → ∃ vs : List Version, vs.map (fun w => (w.pos, w.lo, w.nm)) = W ∧
      (∀ ψ, bs.foldr (fun (n, χ) ω => note h (letin n xs χ ω)) ψ = lets h xs vs ψ) ∧
      ∀ w ∈ vs, f (w.pos, w.lo, w.nm) = some (w.nm, w.body)
  | [], bs, hb, _ => by
      simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at hb
      subst hb; exact ⟨[], rfl, fun _ => rfl, by simp⟩
  | x :: W, bs, hb, hf => by
      simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hb
      obtain ⟨b, h1, bs, h2, rfl⟩ := hb
      obtain ⟨vs, rfl, h4, h5⟩ := versions_of h2 hf
      obtain ⟨n, χ⟩ := b
      obtain rfl : n = _ := hf _ _ h1
      refine ⟨⟨x.1, x.2.1, x.2.2, χ⟩ :: vs, rfl, fun ψ => ?_, ?_⟩
      · rw [List.foldr_cons, h4]; rfl
      · intro w hw
        rcases List.mem_cons.1 hw with rfl | hw
        exacts [h1, h5 w hw]

theorem scope_add {Γ : Sc} {r can} {vs : List Version} :
    scope ⟨Γ.plain, (vs.map fun w => (w.pos, w.lo, w.nm)).map (fun (c, lo, n) => (r, c, lo, n)) ++ Γ.lets.filter (·.1 != r),
      Γ.free.filter fun q => q != r && !((vs.map fun w => (w.pos, w.lo, w.nm)).map (·.2.2)).contains q, can⟩ = (scope Γ).add r vs := by
  unfold scope Scope.add
  congr 1
  · funext q c lo q'
    refine propext ?_
    by_cases hq : q = r
    · subst hq
      simp only [List.map_map, List.mem_append, List.mem_map, Function.comp, Prod.mk.injEq, true_and, List.mem_filter, bne_self_eq_false,
        Bool.false_eq_true, and_false, or_false, if_true]
    · simp only [List.map_map, List.mem_append, List.mem_map, Function.comp, Prod.mk.injEq, List.mem_filter, bne_iff_ne, ne_eq, hq,
        not_false_eq_true, and_true, if_false]
      exact ⟨fun h => h.elim (fun ⟨_, _, h, _⟩ => absurd h.symm hq) id, .inr⟩
  · ext q
    simp only [List.map_map, List.mem_filter, Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true', Set.mem_setOf_eq]
    refine and_congr_right fun _ => and_congr Iff.rfl ?_
    rw [← Bool.not_eq_true, List.contains_iff_mem]
    simp only [List.mem_map, Function.comp, not_exists, not_and]
    exact ⟨fun h w hw e => h w hw e.symm, fun h w hw e => h w hw e.symm⟩

theorem scope_keep {Γ : Sc} {r can} :
    scope { Γ with plain := r :: Γ.plain, free := Γ.free.filter (· != r), can := can } = (scope Γ).keep r := by
  unfold scope Scope.keep
  congr 1
  · ext q; simp
  · ext q
    simp only [List.mem_filter, bne_iff_ne, Set.mem_setOf_eq]

theorem uses_wrap {P : Set String} {ψ : MFOTL} {I h} (hu : Uses P ψ) :
    Uses P (note h («until» I top ψ)) ∧ Uses P (note h (next I ψ)) ∧ Uses P (note h (neg («until» I top (neg ψ)))) := by
  refine ⟨fun q hq => hu q ?_, fun q hq => hu q ?_, fun q hq => hu q ?_⟩ <;> simpa [names] using hq

/-- The versions of `go`. -/
abbrev versions' (xs : List String) (φ : MFOTL) : List (Pos × Bool) :=
  Efc.Pol.versions.filter fun (c, _) => ((fvL φ).all xs.contains && Efc.Pol.aggOk φ) || c != .late false

theorem go_sharp {M : Meaning} {T nm} (φ : MFOTL) {Γ : Sc} {c lo φ'} (hok : ∀ q ∈ Γ.free, okName q = true)
    (h : go T nm Γ c lo φ = some φ') : Sharp M T (scope Γ) c lo φ φ' := by
  unfold go at h
  split at h
  · rename_i h0
    cases h
    exact .same (uses_same (by simp only [Bool.and_eq_true] at h0; exact h0.2))
  rename_i h0; clear h0
  cases φ with
  | top | eq _ _ => cases h; exact .same (by intro q hq; simp [names] at hq)
  | letin _ _ _ _ | next _ _ | «until» _ _ _ | agg _ _ _ _ _ => cases h
  | pred r ts =>
    simp only at h
    split at h
    · rename_i r' hf
      cases h
      have h1 := List.find?_some hf
      have h2 := List.mem_of_find?_eq_some hf
      simp only [Bool.and_eq_true, beq_iff_eq] at h1
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h1
      exact .pred h2
    · obtain ⟨⟨a, b, d, r'⟩, hf, rfl⟩ := Option.map_eq_some_iff.1 h
      have h1 := List.find?_some hf
      have h2 := List.mem_of_find?_eq_some hf
      simp only [Bool.and_eq_true, beq_iff_eq] at h1
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h1
      exact .any (.pred h2)
  | neg φ =>
    obtain ⟨φ', h1, rfl⟩ := Option.map_eq_some_iff.1 h
    exact .neg (go_sharp φ hok h1)
  | and φ ψ =>
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨φ', h1, ψ', h2, rfl⟩ := h
    split at h1
    · rename_i hc
      rw [if_pos hc] at h2
      exact .any (.and (by simp) (go_sharp φ hok h1) (go_sharp ψ hok h2))
    · rename_i hc
      rw [if_neg hc] at h2
      exact .and (by simpa using hc) (go_sharp φ hok h1) (go_sharp ψ hok h2)
  | ex x φ =>
    obtain ⟨φ', h1, rfl⟩ := Option.map_eq_some_iff.1 h
    split at h1
    · exact .any (.ex (by simp) (go_sharp φ hok h1))
    · rename_i hc
      exact .ex (by simpa using hc) (go_sharp φ hok h1)
  | prev I φ =>
    obtain ⟨φ', h1, rfl⟩ := Option.map_eq_some_iff.1 h
    split at h1
    · rename_i hc
      obtain rfl : c = .now := by simpa using hc
      exact .prev (go_sharp φ hok h1)
    · exact .any (.prevAny (go_sharp φ hok h1))
  | since I φ ψ =>
    simp only [Option.bind_eq_bind] at h
    split at h
    · rename_i hc
      obtain rfl : c = .now := by simpa using hc
      simp only [Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨φ', h1, ψ', h2, rfl⟩ := h
      split at h2
      · rename_i h0
        rw [Sharp.interval h0]
        exact .since (go_sharp φ hok h1) (go_sharp ψ hok h2)
      · exact .sinceL (go_sharp φ hok h1) (go_sharp ψ hok h2)
    have last : ∀ {k}, ((go T nm Γ .any lo φ).bind fun a => (go T nm Γ .any lo ψ).bind fun b => some (since I a b)) = some k →
        Sharp M T (scope Γ) c lo (since I φ ψ) k := fun h => by
      simp only [Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨φ', h1, ψ', h2, rfl⟩ := h
      exact .any (.sinceAny (go_sharp φ hok h1) (go_sharp ψ hok h2))
    split at h
    · simp only [Bool.and_true] at h
      split at h
      · rename_i hc
        obtain ⟨ψ', h2, rfl⟩ := Option.map_eq_some_iff.1 h
        simp only [Bool.and_eq_true] at hc
        obtain rfl : c = .late true := by simpa using hc.1
        rw [Sharp.interval hc.2]
        exact .onceLate (go_sharp ψ hok h2)
      · exact last h
    · simp only [Bool.and_false, Bool.false_eq_true, if_false] at h
      exact last h
  | note hint φ =>
    have rest : ∀ {k}, (go T nm Γ c lo φ).map (note hint) = some k → Sharp M T (scope Γ) c lo (note hint φ) k := fun h => by
      obtain ⟨φ', h1, rfl⟩ := Option.map_eq_some_iff.1 h
      exact .noteL (.noteR (go_sharp φ hok h1))
    simp only at h
    split at h
    · -- until
      rename_i I a ψ
      split at h
      · simp only [Bool.and_true] at h
        split at h
        · split at h
          · rename_i hs; cases h; exact .same (uses_wrap (uses_same hs)).1
          · obtain ⟨ψ', h1, rfl⟩ := Option.map_eq_some_iff.1 h
            exact .noteL (.noteR (.any (.evAny (go_sharp ψ hok h1))))
        · exact .noteL (future_sharp (ev := true) (fun _ => rfl) (fun x hx => go_sharp ψ hok hx) h)
      · simp only [Bool.and_false, Bool.false_eq_true, if_false] at h
        exact .noteL (future_sharp (ev := false) (by simp) (fun x hx => go_sharp ψ hok hx) (by simpa using h))
    · -- next
      rename_i I ψ
      split at h
      · split at h
        · rename_i hs; cases h; exact .same (uses_wrap (uses_same hs)).2.1
        · obtain ⟨ψ', h1, rfl⟩ := Option.map_eq_some_iff.1 h
          exact .noteL (.noteR (.any (.nextAny (go_sharp ψ hok h1))))
      · cases h
        unfold Efc.Pol.bound
        cases lo
        exacts [.tt, .ff]
    · -- always
      rename_i I ψ
      split at h
      · split at h
        · rename_i hs; cases h; exact .same (uses_wrap (uses_same hs)).2.2
        · obtain ⟨ψ', h1, rfl⟩ := Option.map_eq_some_iff.1 h
          exact .noteL (.noteR (.any (.neg (.evAny (.neg (by simpa [Pos.neg] using go_sharp ψ hok h1))))))
      · exact .noteL (dual_sharp (fun x hx => go_sharp ψ hok hx) h)
    · -- since
      rename_i I a ψ
      split at h
      · rename_i hc
        simp only [Bool.and_eq_true] at hc
        obtain rfl : c = .now := by simpa using hc.1.1.1
        obtain rfl : lo = true := hc.1.1.2
        rw [Sharp.interval hc.1.2]
        exact .noteL (.drop (go_sharp ψ hok h))
      split at h
      · rename_i J χ _
        split at h
        · rename_i hc
          simp only [Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne] at hc
          obtain ⟨rfl, h0⟩ := hc
          obtain ⟨χ', h1, rfl⟩ := Option.map_eq_some_iff.1 h
          exact .noteL (.any ((Sharp.onceNext (a := I.lo) (a' := I.hi) (J := J) (Nat.pos_of_ne_zero h0)
            (go_sharp χ hok h1)).means (fun _ _ _ => Iff.rfl) fun _ _ _ => Iff.rfl))
        · exact rest h
      · rename_i l d χ _
        split at h
        · rename_i hc
          simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hc
          obtain ⟨rfl, h0⟩ := hc
          obtain ⟨χ', h1, rfl⟩ := Option.map_eq_some_iff.1 h
          exact .noteL (.any ((Sharp.onceEv (a := I.lo) (a' := I.hi) (l := l) h0
            (go_sharp χ hok h1)).means (fun _ _ _ => Iff.rfl) fun _ _ _ => Iff.rfl))
        · exact rest h
      · exact rest h
    · -- prev
      rename_i I h' J χ
      split at h
      · obtain ⟨χ', h1, rfl⟩ := Option.map_eq_some_iff.1 h
        have key : ∀ {c'}, c' = .now ∨ c' = .any → Sharp M T (scope Γ) c' lo χ χ' →
            Sharp M T (scope Γ) c' lo (note hint (prev I (note h' (next J χ)))) (Efc.Pol.both χ' (Efc.Pol.prev (Efc.Pol.meet I J) Efc.Pol.tt)) :=
          fun hc h => .noteL ((Sharp.prevNext (fun _ => K_mem) hc h).means (fun _ _ _ => Iff.rfl) fun _ _ _ => Iff.rfl)
        split at h1
        · rename_i hc
          obtain rfl : c = .now := by simpa using hc
          exact key (.inl rfl) (go_sharp χ hok h1)
        · exact .any (key (.inr rfl) (go_sharp χ hok h1))
      · cases h
    · -- letin
      rename_i r xs φ ψ
      split at h
      · rename_i hc
        simp only [Bool.and_eq_true] at hc
        split at h
        · rename_i hr
          rw [List.contains_iff_mem] at hr
          obtain ⟨ψ', h1, rfl⟩ := Option.map_eq_some_iff.1 h
          have := go_sharp (M := M) ψ (fun q hq => hok q (List.mem_filter.1 hq).1) h1
          rw [scope_keep] at this
          exact .noteL (.noteR (.letSame hr (uses_same hc.2) this))
        · cases h
      · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
        obtain ⟨ψ', h1, bs, h2, h3⟩ := h
        split at h3
        · rename_i hc
          simp only [Bool.and_eq_true, List.contains_iff_mem, List.all_eq_true, decide_eq_true_eq] at hc
          obtain ⟨⟨⟨hr, hf⟩, hd⟩, -⟩ := hc
          cases h3
          obtain ⟨vs, hW, hb, hvs⟩ := versions_of (h := hint) (xs := xs) h2 (fun x b hx => by
            split at hx <;> simp only [Option.bind_eq_some_iff] at hx <;> obtain ⟨y, -, hx⟩ := hx <;> split at hx <;> cases hx <;> rfl)
          rw [← hW] at h1 hf hd
          have hnm : ∀ w ∈ vs, w.nm ∈ Γ.free := fun w hw => hf _ (by simp only [List.map_map]; exact List.mem_map_of_mem (f := fun w : Version => w.nm) hw)
          have h4 := go_sharp (M := M) ψ (fun q hq => hok q (List.mem_filter.1 hq).1) h1
          rw [scope_add] at h4
          rw [hb]
          have hw : ∀ w ∈ vs, (w.pos = .late false → (fvL w.body).all xs.contains = true ∧ Efc.Pol.aggOk w.body = true) ∧
              (∀ q ∈ names w.body, ∀ w' ∈ vs, q ≠ w'.nm) ∧ Sharp M T (scope Γ) w.pos w.lo φ w.body := fun w hw => by
            have h5 := hvs w hw
            have fin : ∀ {y : MFOTL}, Sharp M T (scope Γ) w.pos w.lo φ y → (if ((w.pos != Pos.late false || (fvL y).all xs.contains && Efc.Pol.aggOk y) &&
                (names y).all fun x => !(((versions' xs φ).map fun x => (x.1, x.2, nm r x.1 x.2)).map (·.2.2)).contains x) = true
                then some (w.nm, y) else none) = some (w.nm, w.body) →
                (w.pos = .late false → (fvL w.body).all xs.contains = true ∧ Efc.Pol.aggOk w.body = true) ∧
                  (∀ q ∈ names w.body, ∀ w' ∈ vs, q ≠ w'.nm) ∧ Sharp M T (scope Γ) w.pos w.lo φ w.body := fun {y} hy h => by
              split at h
              · rename_i hc
                cases h
                rw [show (versions' xs φ).map (fun x => (x.1, x.2, nm r x.1 x.2)) = _ from hW.symm] at hc
                simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, List.all_eq_true, Bool.not_eq_true', List.map_map] at hc
                refine ⟨fun h => ⟨List.all_eq_true.2 (hc.1.resolve_left (· h)).1, (hc.1.resolve_left (· h)).2⟩, fun q hq w' hw' e => ?_, hy⟩
                have := hc.2 q hq
                rw [← Bool.not_eq_true, List.contains_iff_mem] at this
                exact this (e ▸ List.mem_map_of_mem (f := fun w : Version => w.nm) hw')
              · cases h
            split at h5 <;> simp only [Option.bind_eq_some_iff] at h5 <;> obtain ⟨y, h6, h7⟩ := h5
            · exact fin (go_sharp φ hok h6) h7
            · refine fin ?_ h7
              cases h6
              unfold Efc.Pol.bound
              cases w.lo
              exacts [.tt, .ff]
          have hloc : ∀ w ∈ vs, w.pos = .late false → (fvL φ).all xs.contains = true ∧ Efc.Pol.aggOk φ = true := fun w hw h => by
            have h5 : (w.pos, w.lo, w.nm) ∈ vs.map fun w => (w.pos, w.lo, w.nm) := List.mem_map_of_mem hw
            rw [hW] at h5
            obtain ⟨x, hx, h6⟩ := List.mem_map.1 h5
            have h7 := (List.mem_filter.1 hx).2
            simp only [Prod.mk.injEq] at h6
            simp only [h6.1, h, bne_self_eq_false, Bool.or_false, Bool.and_eq_true] at h7
            exact h7
          refine .noteL (.letin vs hr (fun w h => ⟨hnm w h, (hw w h).2.1⟩) ?_
            (fun w h hp => ⟨local_of (hloc w h hp).1 (hloc w h hp).2, local_of ((hw w h).1 hp).1 ((hw w h).1 hp).2⟩)
            (fun w h => (hw w h).2.2) h4)
          simp only [List.map_map] at hd
          exact (List.pairwise_map.1 hd)
        · cases h3
    · exact rest h
termination_by sizeOf φ
end EnfflashVerified.Sharpen

#print axioms EnfflashVerified.Sharpen.go_sharp
