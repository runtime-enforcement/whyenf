/-
  Pulling guards (`pullGuard`, as `quantCls` applies it): where the trigger held, the new
  trigger holds, and it has no other free variables (`pullGuard_sound`). The proof follows
  `pullGuardAux` with a polarity: on a part `f` read positively (`p`), where the trigger and
  some list of the base guards held and `f` held, some list of the guards of the result holds,
  and its filter holds; read negatively, the same with `f` and the filter failing.
-/
import Proof.Compiler.PushNegs
import Proof.Compiler.Replay1

namespace EnfflashVerified
open Draft (Vocabulary Program Item Clause Interpretation Tables REv Eval Interp rows window Col Sign SecKind DKind Term Atom Filter Val EGuard EGuards GArg Label Formula Str
  WorkingSet evalList? Enforcer DB DBOf InDB shown Event repeatUntilUnchanged)
open EnfflashVerified.EfNew (Trace Seq runA proLoop proRange iter)
open Efc

variable {V : Type} {S : EnfflashCore.Sem V} {N : Names Efc.TVar V}

/-! ### Formulas -/

/-- The formula is plain and has a meaning. -/
def Ok (N : Names Efc.TVar V) (f : Enf.TF) : Prop := f.plain = true ∧ Tr (S := S) N f

theorem ok_list {fs : List Enf.TF} (h : ∀ f ∈ fs, Ok (S := S) N f) :
    Efc.F.plainList fs = true ∧ ∀ f ∈ fs, Tr (S := S) N f :=
  ⟨plainList_of fun f hf => (h f hf).1, fun f hf => (h f hf).2⟩

theorem T_and {s : Side} {fs : List Enf.TF} {u : Unit} (h : ∀ f ∈ fs, Ok (S := S) N f) :
    Ok (S := S) N (.mk (.and s fs) u) ∧ (∀ σ w i, T (S := S) N (.mk (.and s fs) u) σ w i ↔ ∀ f ∈ fs, T N f σ w i) ∧
      TV (S := S) N (.mk (.and s fs) u) = {y | ∃ f ∈ fs, y ∈ TV (S := S) N f} := by
  obtain ⟨hp, htr⟩ := ok_list h
  obtain ⟨φ, hφ⟩ := conj_some fs htr
  obtain ⟨-, hs, hv⟩ := conj_iff fs hφ
  have hφ' : formula (S := S) N (.mk (.and s fs) u) = some φ := hφ
  exact ⟨⟨by simpa [Efc.F.plain, Efc.Form.plain] using hp, φ, hφ'⟩, fun σ w i => (T_of hφ').trans (hs σ w i),
    (TV_of hφ').trans hv⟩

theorem T_or {s : Side} {fs : List Enf.TF} {u : Unit} (h : ∀ f ∈ fs, Ok (S := S) N f) :
    Ok (S := S) N (.mk (.or s fs) u) ∧ (∀ σ w i, T (S := S) N (.mk (.or s fs) u) σ w i ↔ ∃ f ∈ fs, T N f σ w i) ∧
      TV (S := S) N (.mk (.or s fs) u) = {y | ∃ f ∈ fs, y ∈ TV (S := S) N f} := by
  obtain ⟨hp, htr⟩ := ok_list h
  obtain ⟨φ, hφ⟩ := disj_some fs htr
  obtain ⟨-, hs, hv⟩ := disj_iff fs hφ
  have hφ' : formula (S := S) N (.mk (.or s fs) u) = some φ := hφ
  exact ⟨⟨by simpa [Efc.F.plain, Efc.Form.plain] using hp, φ, hφ'⟩, fun σ w i => (T_of hφ').trans (hs σ w i),
    (TV_of hφ').trans hv⟩

theorem T_neg {g : Enf.TF} {u : Unit} (h : Ok (S := S) N g) :
    Ok (S := S) N (.mk (.neg g) u) ∧ (∀ σ w i, T (S := S) N (.mk (.neg g) u) σ w i ↔ ¬ T N g σ w i) ∧
      TV (S := S) N (.mk (.neg g) u) = TV (S := S) N g := by
  obtain ⟨hp, φ, hφ⟩ := h
  have hφ' : formula (S := S) N (.mk (.neg g) u) = some (.neg φ) := by simp [formula, form, hφ]
  exact ⟨⟨by simpa [Efc.F.plain, Efc.Form.plain] using hp, _, hφ'⟩,
    fun σ w i => by rw [T_of hφ', T_of hφ]; rfl, by rw [TV_of hφ', TV_of hφ]; rfl⟩

theorem T_imp {s : Side} {g h : Enf.TF} {u : Unit} (hg : Ok (S := S) N g) (hh : Ok (S := S) N h) :
    Ok (S := S) N (.mk (.imp s g h) u) ∧
      (∀ σ w i, T (S := S) N (.mk (.imp s g h) u) σ w i ↔ (T N g σ w i → T N h σ w i)) ∧
      TV (S := S) N (.mk (.imp s g h) u) = TV (S := S) N g ∪ TV N h := by
  obtain ⟨hp, φ, hφ⟩ := hg
  obtain ⟨hp', ψ, hψ⟩ := hh
  have h' : formula (S := S) N (.mk (.imp s g h) u) = some (UFormula.imp φ ψ) := by simp [formula, form, hφ, hψ]
  refine ⟨⟨by simp [Efc.F.plain, Efc.Form.plain, hp, hp'], _, h'⟩, fun σ w i => ?_, ?_⟩
  · rw [T_of h', T_of hφ, T_of hψ]; simp only [UFormula.imp, Draft.Formula.sat]; tauto
  · rw [TV_of h', TV_of hφ, TV_of hψ]; simp [UFormula.imp, Draft.Formula.fv]

theorem T_label {l : String} {g : Enf.TF} {u : Unit} (h : Ok (S := S) N g) :
    Ok (S := S) N (.mk (.label l g) u) ∧ (∀ σ w i, T (S := S) N (.mk (.label l g) u) σ w i ↔ T N g σ w i) ∧
      TV (S := S) N (.mk (.label l g) u) = TV (S := S) N g :=
  ⟨⟨by simpa [Efc.F.plain, Efc.Form.plain] using h.1, h.2⟩, fun _ _ _ => Iff.rfl, rfl⟩

theorem ok_TT (u : Unit) : Ok (S := S) N (.mk .TT u) := ⟨rfl, _, rfl⟩

section acs
variable (hN : DomOk N)
include hN

theorem T_acs {f : Enf.TF} (h : Ok (S := S) N f) :
    Ok (S := S) N (Efc.acSimplify f) ∧ (∀ σ w i, T (S := S) N (Efc.acSimplify f) σ w i ↔ T N f σ w i) ∧
      TV (S := S) N (Efc.acSimplify f) ⊆ TV (S := S) N f := by
  obtain ⟨⟨htr, hs, hv⟩, hp⟩ := acSimplify_sound hN h.1 h.2
  exact ⟨⟨hp, htr⟩, hs, hv⟩
end acs

theorem T_pushNegs {f : Enf.TF} (h : Ok (S := S) N f) :
    Ok (S := S) N (Efc.pushNegs true f) ∧ (∀ σ w i, T (S := S) N (Efc.pushNegs true f) σ w i ↔ T N f σ w i) ∧
      TV (S := S) N (Efc.pushNegs true f) ⊆ TV (S := S) N f := by
  obtain ⟨hp, φ, hφ⟩ := h
  obtain ⟨hp', hpn⟩ := pushNegs_sound (S := S) (N := N) f true hp
  obtain ⟨φ', h', he⟩ := hpn φ hφ
  exact ⟨⟨hp', _, h'⟩, fun σ w i => by rw [T_of h', T_of hφ]; exact he.1 σ w i,
    by rw [TV_of h', TV_of hφ]; exact he.2⟩

/-! ### Guards and triggers -/

/-- Some list of the guards holds entirely. -/
def GS (N : Names Efc.TVar V) (gs : List (List Enf.TF)) (σ : Draft.Str S.voc) (w : (S.voc.𝕍 → S.voc.𝔻)) (i : ℕ) : Prop :=
  ∃ l ∈ gs, ∀ g ∈ l, T N g σ w i

/-- The variables of the guards. -/
def GV (N : Names Efc.TVar V) (gs : List (List Enf.TF)) : Set S.voc.𝕍 :=
  {y | ∃ l ∈ gs, ∃ g ∈ l, y ∈ TV (S := S) N g}

/-- The guards are plain and have a meaning. -/
def GOk (N : Names Efc.TVar V) (gs : List (List Enf.TF)) : Prop := ∀ l ∈ gs, ∀ g ∈ l, Ok (S := S) N g

/-- The trigger is plain and has a meaning. -/
def TOk (N : Names Efc.TVar V) (t : Enf.Trigger) : Prop := GOk (S := S) N t.guards ∧ Ok (S := S) N t.filter

/-- What the trigger means: no guards, or some list of them, and the filter. -/
def TS (N : Names Efc.TVar V) (t : Enf.Trigger) (σ : Draft.Str S.voc) (w : (S.voc.𝕍 → S.voc.𝔻)) (i : ℕ) : Prop :=
  (t.guards = [] ∨ GS N t.guards σ w i) ∧ T N t.filter σ w i

/-- Its variables. -/
def TrV (N : Names Efc.TVar V) (t : Enf.Trigger) : Set S.voc.𝕍 := GV (S := S) N t.guards ∪ TV N t.filter

theorem guardF_ok {gs : List (List Enf.TF)} (h : GOk (S := S) N gs) :
    Ok (S := S) N (guardF gs) ∧ (∀ σ w i, T (S := S) N (guardF gs) σ w i ↔ GS N gs σ w i) ∧
      TV (S := S) N (guardF gs) = GV N gs := by
  have hl : ∀ f ∈ gs.map (fun fs => Enf.mkF (.and .N fs)), Ok (S := S) N f ∧
      ∃ l ∈ gs, f = Enf.mkF (.and .N l) := by
    intro f hf
    obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hf
    exact ⟨(T_and (s := .N) (u := ()) (h l hl)).1, l, hl, rfl⟩
  obtain ⟨hok, hs, hv⟩ := T_or (s := .N) (u := ()) fun f hf => (hl f hf).1
  refine ⟨hok, fun σ w i => ?_, ?_⟩
  · show T N (Enf.mkF (.or .N _)) σ w i ↔ _
    rw [show Enf.mkF (.or .N (gs.map fun fs => Enf.mkF (.and .N fs))) = .mk (.or .N _) () from rfl, hs]
    constructor
    · rintro ⟨f, hf, ht⟩
      obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hf
      exact ⟨l, hl, ((T_and (s := .N) (u := ()) (h l hl)).2.1 σ w i).1 ht⟩
    · rintro ⟨l, hl, ht⟩
      exact ⟨_, List.mem_map.2 ⟨l, hl, rfl⟩, ((T_and (s := .N) (u := ()) (h l hl)).2.1 σ w i).2 ht⟩
  · show TV N (Enf.mkF (.or .N _)) = _
    rw [show Enf.mkF (.or .N (gs.map fun fs => Enf.mkF (.and .N fs))) = .mk (.or .N _) () from rfl, hv]
    ext y; constructor
    · rintro ⟨f, hf, hy⟩
      obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hf
      change y ∈ TV N (Efc.F.mk (.and .N l) ()) at hy
      rw [(T_and (s := .N) (u := ()) (h l hl)).2.2] at hy
      obtain ⟨g, hg, hy⟩ := hy
      exact ⟨l, hl, g, hg, hy⟩
    · rintro ⟨l, hl, g, hg, hy⟩
      refine ⟨_, List.mem_map.2 ⟨l, hl, rfl⟩, ?_⟩
      show y ∈ TV N (Efc.F.mk (.and .N l) ())
      rw [(T_and (s := .N) (u := ()) (h l hl)).2.2]; exact ⟨g, hg, hy⟩

/-- The formula of a trigger means what the trigger does. -/
theorem trig_ok {t : Enf.Trigger} (h : TOk (S := S) N t) :
    Ok (S := S) N (EF.triggerFormula t) ∧ (∀ σ w i, T (S := S) N (EF.triggerFormula t) σ w i ↔ TS N t σ w i) ∧
      TV (S := S) N (EF.triggerFormula t) = TrV N t := by
  by_cases hg : t.guards = []
  · rw [triggerFormula_nil hg]
    refine ⟨h.2, fun σ w i => ?_, ?_⟩
    · simp [TS, hg]
    · simp [TrV, GV, hg]
  · rw [triggerFormula_cons hg]
    obtain ⟨gok, gs, gv⟩ := guardF_ok h.1
    have hl : ∀ f ∈ [guardF t.guards, t.filter], Ok (S := S) N f := by
      intro f hf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl
      · exact gok
      · exact h.2
    obtain ⟨hok, hs, hv⟩ := T_and (s := .N) (u := ()) hl
    refine ⟨hok, fun σ w i => ?_, ?_⟩
    · show T N (Efc.F.mk _ ()) σ w i ↔ _
      rw [hs]; simp [TS, hg, gs]
    · show TV N (Efc.F.mk _ ()) = _
      rw [hv]; ext y; simp [TrV, gv]


section pull
variable (hN : DomOk N)
include hN

/-- `toFormula`: where some list of guards holds, it means the filter. -/
theorem toF_ok {t : Enf.Trigger} (h : TOk (S := S) N t) (pos : Bool) :
    Ok (S := S) N (t.toFormula pos) ∧ TV (S := S) N (t.toFormula pos) ⊆ TrV N t ∧
      ∀ σ w i, GS N t.guards σ w i → (T (S := S) N (t.toFormula pos) σ w i ↔ T N t.filter σ w i) := by
  obtain ⟨o1, s1, v1⟩ := T_pushNegs (S := S) (N := N) h.2
  obtain ⟨o2, s2, v2⟩ := T_acs hN o1
  have hF : ∀ σ w i, T (S := S) N (Efc.acSimplify (Efc.pushNegs true t.filter)) σ w i ↔ T N t.filter σ w i :=
    fun σ w i => (s2 σ w i).trans (s1 σ w i)
  have hFv : TV (S := S) N (Efc.acSimplify (Efc.pushNegs true t.filter)) ⊆ TV N t.filter := v2.trans v1
  obtain ⟨gok, gs, gv⟩ := guardF_ok h.1
  unfold Enf.Trigger.toFormula
  split
  · rename_i hg
    exact ⟨o2, fun y hy => .inr (hFv hy), fun σ w i hG => by rw [hg] at hG; obtain ⟨l, hl, -⟩ := hG; cases hl⟩
  · rename_i hg
    have hgF : Enf.mkF (.or .N (t.guards.map fun fs => Enf.mkF (.and .N fs))) = guardF t.guards := rfl
    cases pos
    · simp only [Bool.false_eq_true, if_false, hgF]
      obtain ⟨o3, s3, v3⟩ := T_imp (s := .N) (u := ()) gok o2
      refine ⟨o3, ?_, fun σ w i hG => ?_⟩
      · show TV N (Efc.F.mk _ ()) ⊆ _
        rw [v3, gv]; exact Set.union_subset_union subset_rfl hFv
      · show T N (Efc.F.mk _ ()) σ w i ↔ _
        rw [s3, hF]; exact ⟨fun k => k ((gs σ w i).2 hG), fun k _ => k⟩
    · simp only [if_true, hgF]
      have hl : ∀ f ∈ [guardF t.guards, Efc.acSimplify (Efc.pushNegs true t.filter)], Ok (S := S) N f := by
        intro f hf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with rfl | rfl
        · exact gok
        · exact o2
      obtain ⟨o3, s3, v3⟩ := T_and (s := .N) (u := ()) hl
      refine ⟨o3, ?_, fun σ w i hG => ?_⟩
      · show TV N (Efc.F.mk _ ()) ⊆ _
        rw [v3]; rintro y ⟨f, hf, hy⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with rfl | rfl
        · exact .inl (gv ▸ hy)
        · exact .inr (hFv hy)
      · show T N (Efc.F.mk _ ()) σ w i ↔ _
        rw [s3]; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        rw [hF]; exact ⟨fun k => k.2, fun k => ⟨(gs σ w i).2 hG, k⟩⟩

/-- `toFormula true` means the trigger. -/
theorem toF_true_iff {t : Enf.Trigger} (h : TOk (S := S) N t) :
    ∀ σ w i, T (S := S) N (t.toFormula true) σ w i ↔ TS N t σ w i := by
  obtain ⟨o1, s1, v1⟩ := T_pushNegs (S := S) (N := N) h.2
  obtain ⟨o2, s2, v2⟩ := T_acs hN o1
  have hF : ∀ σ w i, T (S := S) N (Efc.acSimplify (Efc.pushNegs true t.filter)) σ w i ↔ T N t.filter σ w i :=
    fun σ w i => (s2 σ w i).trans (s1 σ w i)
  obtain ⟨gok, gs, gv⟩ := guardF_ok h.1
  unfold Enf.Trigger.toFormula
  split
  · rename_i hg
    intro σ w i; rw [hF]; simp [TS, hg]
  · rename_i hg
    have hgF : Enf.mkF (.or .N (t.guards.map fun fs => Enf.mkF (.and .N fs))) = guardF t.guards := rfl
    simp only [if_true, hgF]
    have hl : ∀ f ∈ [guardF t.guards, Efc.acSimplify (Efc.pushNegs true t.filter)], Ok (S := S) N f := by
      intro f hf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl
      · exact gok
      · exact o2
    obtain ⟨o3, s3, v3⟩ := T_and (s := .N) (u := ()) hl
    intro σ w i
    show T N (Efc.F.mk _ ()) σ w i ↔ _
    rw [s3]; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    rw [hF, gs]; simp only [TS]
    exact ⟨fun ⟨a, b⟩ => ⟨.inr a, b⟩, fun ⟨a, b⟩ => ⟨a.resolve_left hg, b⟩⟩

/-- `toFormula false` means that the filter holds where the guards do. -/
theorem toF_false_iff {t : Enf.Trigger} (h : TOk (S := S) N t) :
    ∀ σ w i, T (S := S) N (t.toFormula false) σ w i ↔
      ((t.guards = [] ∨ GS N t.guards σ w i) → T N t.filter σ w i) := by
  obtain ⟨o1, s1, v1⟩ := T_pushNegs (S := S) (N := N) h.2
  obtain ⟨o2, s2, v2⟩ := T_acs hN o1
  have hF : ∀ σ w i, T (S := S) N (Efc.acSimplify (Efc.pushNegs true t.filter)) σ w i ↔ T N t.filter σ w i :=
    fun σ w i => (s2 σ w i).trans (s1 σ w i)
  obtain ⟨gok, gs, gv⟩ := guardF_ok h.1
  unfold Enf.Trigger.toFormula
  split
  · rename_i hg
    intro σ w i; rw [hF]; simp [hg]
  · rename_i hg
    have hgF : Enf.mkF (.or .N (t.guards.map fun fs => Enf.mkF (.and .N fs))) = guardF t.guards := rfl
    simp only [Bool.false_eq_true, if_false, hgF]
    obtain ⟨o3, s3, v3⟩ := T_imp (s := .N) (u := ()) gok o2
    intro σ w i
    show T N (Efc.F.mk _ ()) σ w i ↔ _
    rw [s3, hF, gs]
    exact ⟨fun k a => k (a.resolve_left hg), fun k a => k (.inr a)⟩

end pull

/-- What `pullGuardAux` gives for the part `f`, read with the polarity `p`. -/
def PGI (N : Names Efc.TVar V) (tr : Enf.Trigger) (base : List (List Enf.TF)) (p : Bool) (f : Enf.TF)
    (t : Enf.Trigger) : Prop :=
  TOk (S := S) N t ∧ TrV (S := S) N t ⊆ TrV N tr ∪ GV N base ∪ TV N f ∧
    ∀ (σ : Draft.Str S.voc) w i, True → GS N base σ w i → (T N f σ w i ↔ p = true) →
      GS N t.guards σ w i ∧ (T N t.filter σ w i ↔ p = true)

theorem forall₂_left {α β : Type} {R : α → β → Prop} : ∀ {xs : List α} {ys : List β}, List.Forall₂ R xs ys →
    ∀ y ∈ ys, ∃ x ∈ xs, R x y
  | _, _, .nil => fun _ h => by cases h
  | _, _, .cons hr rest => fun y hy => by
    rcases List.mem_cons.1 hy with rfl | hy
    · exact ⟨_, .head _, hr⟩
    · obtain ⟨x, hx, h⟩ := forall₂_left rest y hy; exact ⟨x, .tail _ hx, h⟩

theorem forall₂_right {α β : Type} {R : α → β → Prop} : ∀ {xs : List α} {ys : List β}, List.Forall₂ R xs ys →
    ∀ x ∈ xs, ∃ y ∈ ys, R x y
  | _, _, .nil => fun _ h => by cases h
  | _, _, .cons hr rest => fun x hx => by
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨_, .head _, hr⟩
    · obtain ⟨y, hy, h⟩ := forall₂_right rest x hx; exact ⟨y, .tail _ hy, h⟩

theorem mem_splice {α : Type} {fs : List α} {j : ℕ} {F e : α} (h : e ∈ fs.take j ++ F :: (fs.drop j).drop 1) :
    e = F ∨ e ∈ fs := by
  rcases List.mem_append.1 h with h | h
  · exact .inr (List.mem_of_mem_take h)
  · rcases List.mem_cons.1 h with h | h
    · exact .inl h
    · exact .inr (List.mem_of_mem_drop (List.mem_of_mem_drop h))

theorem mem_splice_of {α : Type} {fs : List α} {j : ℕ} (hj : j < fs.length) (F : α) {e : α} (he : e ∈ fs)
    (hne : ∀ k (hk : k < fs.length), fs[k] = e → k ≠ j) : e ∈ fs.take j ++ F :: (fs.drop j).drop 1 := by
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem he
  have hkj := hne k hk rfl
  rcases Nat.lt_or_gt_of_ne hkj with h | h
  · exact List.mem_append_left _ (List.mem_iff_getElem.2 ⟨k, by simp; omega, by simp⟩)
  · refine List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_iff_getElem.2 ⟨k - j - 1, by simp; omega, ?_⟩))
    simp only [List.getElem_drop]; congr 1; omega


theorem pol_neg {A : Prop} {p : Bool} : (¬ A ↔ p = true) ↔ (A ↔ (!p) = true) := by cases p <;> simp

theorem hasQuantL_mem : ∀ {fs : List Enf.TF}, Enf.hasQuantL fs = false → ∀ f ∈ fs, Enf.hasQuant f = false
  | [], _, _, hf => by cases hf
  | g :: gs, h, f, hf => by
    simp only [Enf.hasQuantL, Bool.or_eq_false_iff] at h
    rcases List.mem_cons.1 hf with rfl | hf
    · exact h.1
    · exact hasQuantL_mem h.2 f hf

theorem ok_and_inv {s : Side} {fs : List Enf.TF} {u : Unit} (h : Ok (S := S) N (.mk (.and s fs) u)) :
    ∀ f ∈ fs, Ok (S := S) N f := by
  obtain ⟨hp, φ, hφ⟩ := h
  exact fun f hf => ⟨plainList_mem (by simpa [Efc.F.plain, Efc.Form.plain] using hp) f hf,
    (conj_iff fs (show conj N fs = some φ from hφ)).1 f hf⟩

theorem ok_or_inv {s : Side} {fs : List Enf.TF} {u : Unit} (h : Ok (S := S) N (.mk (.or s fs) u)) :
    ∀ f ∈ fs, Ok (S := S) N f := by
  obtain ⟨hp, φ, hφ⟩ := h
  exact fun f hf => ⟨plainList_mem (by simpa [Efc.F.plain, Efc.Form.plain] using hp) f hf,
    (disj_iff fs (show disj N fs = some φ from hφ)).1 f hf⟩

theorem ok_neg_inv {g : Enf.TF} {u : Unit} (h : Ok (S := S) N (.mk (.neg g) u)) : Ok (S := S) N g := by
  obtain ⟨hp, φ, hφ⟩ := h
  simp only [formula, form, Option.bind_eq_bind, Option.bind_eq_some_iff] at hφ
  obtain ⟨φg, hg, -⟩ := hφ
  exact ⟨by simpa [Efc.F.plain, Efc.Form.plain] using hp, φg, hg⟩

theorem ok_imp_inv {s : Side} {g h : Enf.TF} {u : Unit} (k : Ok (S := S) N (.mk (.imp s g h) u)) :
    Ok (S := S) N g ∧ Ok (S := S) N h := by
  obtain ⟨hp, φ, hφ⟩ := k
  simp only [formula, form, Option.bind_eq_bind, Option.bind_eq_some_iff] at hφ
  obtain ⟨φg, hg, φh, hh, -⟩ := hφ
  simp only [Efc.F.plain, Efc.Form.plain, Bool.and_eq_true] at hp
  exact ⟨⟨hp.1, φg, hg⟩, ⟨hp.2, φh, hh⟩⟩

theorem ok_label_inv {l : String} {g : Enf.TF} {u : Unit} (h : Ok (S := S) N (.mk (.label l g) u)) :
    Ok (S := S) N g := ⟨by simpa [Efc.F.plain, Efc.Form.plain] using h.1, h.2⟩

section pga
variable (hN : DomOk N) (m : Enf.LetMap) (x : Efc.TVar) (aT : Bool) (tr : Enf.Trigger)
  (htr : TOk (S := S) N tr) (base : List (List Enf.TF)) (hb : GOk (S := S) N base)
include hN htr hb

omit hN in
theorem pgi_tr (p : Bool) (f : Enf.TF) (hf : ∀ (σ : Draft.Str S.voc) w i, ¬ (T N f σ w i ↔ p = true)) :
    PGI (S := S) N tr base p f tr :=
  ⟨htr, fun _ hy => .inl (.inl hy), fun σ w i _ _ hp => absurd hp (hf σ w i)⟩

omit hN in
theorem pgi_guard (f : Enf.TF) (hf : Ok (S := S) N f) :
    PGI (S := S) N tr base true f { guards := base.map (f :: ·), filter := Enf.mkF .TT } := by
  refine ⟨⟨fun l hl g hg => ?_, ok_TT ()⟩, ?_, fun σ w i _ hB hp => ?_⟩
  · obtain ⟨l0, hl0, rfl⟩ := List.mem_map.1 hl
    rcases List.mem_cons.1 hg with rfl | hg
    · exact hf
    · exact hb l0 hl0 g hg
  · rintro y (⟨l, hl, g, hg, hy⟩ | hy)
    · obtain ⟨l0, hl0, rfl⟩ := List.mem_map.1 hl
      rcases List.mem_cons.1 hg with rfl | hg
      · exact .inr hy
      · exact .inl (.inr ⟨l0, hl0, g, hg, hy⟩)
    · simp [Enf.mkF, TV_TT] at hy
  · obtain ⟨l0, hl0, hall⟩ := hB
    refine ⟨⟨_, List.mem_map.2 ⟨l0, hl0, rfl⟩, fun g hg => ?_⟩, by simp only [iff_true]; exact T_TT (S := S) (N := N) ()⟩
    rcases List.mem_cons.1 hg with rfl | hg
    · simpa using hp
    · exact hall g hg

mutual
theorem pg_aux : ∀ (f : Enf.TF) (p : Bool) (t : Enf.Trigger), Ok (S := S) N f → Enf.hasQuant f = false →
    Enf.pullGuardAux m x aT tr base p f = some t → PGI (S := S) N tr base p f t
  | .mk g u, p, t, hf, hq, h => pg_core g u p t hf hq h

theorem pg_core : ∀ (g : Efc.Form Efc.TVar Unit) (u : Unit) (p : Bool) (t : Enf.Trigger),
    Ok (S := S) N (.mk g u) → Enf.hasQuantF g = false →
    Enf.pullGuardAux m x aT tr base p (.mk g u) = some t → PGI (S := S) N tr base p (.mk g u) t
  | .TT, u, p, t, hf, hq, h => by
    cases p <;> simp only [Enf.pullGuardAux, reduceCtorEq] at h
  | .FF, u, p, t, hf, hq, h => by
    cases p <;> simp only [Enf.pullGuardAux, reduceCtorEq] at h
  | .eqConst t0 d, u, p, t, hf, hq, h => by
    cases p <;> simp only [Enf.pullGuardAux, reduceCtorEq] at h
    split at h
    · cases h; exact pgi_guard tr htr base hb _ hf
    · cases h
  | .pred r ts, u, p, t, hf, hq, h => by
    cases p <;> simp only [Enf.pullGuardAux, reduceCtorEq] at h
    split at h
    · split at h
      · cases h
      · cases h; exact pgi_guard tr htr base hb _ hf
    · cases h
  | .pred' .., u, p, t, _, _, h | .prev .., u, p, t, _, _, h | .next .., u, p, t, _, _, h
  | .once .., u, p, t, _, _, h | .eventually .., u, p, t, _, _, h | .historically .., u, p, t, _, _, h
  | .always .., u, p, t, _, _, h | .since .., u, p, t, _, _, h | .until .., u, p, t, _, _, h
  | .type .., u, p, t, _, _, h | .flet .., u, p, t, _, _, h | .flet' .., u, p, t, _, _, h => by
    cases p <;> simp [Enf.pullGuardAux] at h
  | .agg .., u, p, t, hf, _, _ | .top .., u, p, t, hf, _, _ => by
    have := hf.1; simp [Efc.F.plain, Efc.Form.plain] at this
  | .exists .., u, p, t, _, hq, _ | .forall .., u, p, t, _, hq, _ => by simp [Enf.hasQuantF] at hq
  | .neg g, u, p, t', hf, hq, h => by
    have hg : Ok (S := S) N g := ok_neg_inv hf
    simp only [Enf.pullGuardAux, Option.map_eq_some_iff] at h
    obtain ⟨t, ht, rfl⟩ := h
    obtain ⟨tok, tv, tsem⟩ := pg_aux g (!p) t hg (by simpa [Enf.hasQuantF] using hq) ht
    obtain ⟨on, sn, vn⟩ := T_neg (S := S) (N := N) (u := ()) tok.2
    obtain ⟨oa, sa, va⟩ := T_acs hN on
    obtain ⟨-, sg, vg⟩ := T_neg (S := S) (N := N) (u := u) hg
    refine ⟨⟨tok.1, oa⟩, ?_, fun σ w i h0 hB hp => ?_⟩
    · rintro y (hy | hy)
      · rcases tv (.inl hy) with hy | hy
        · exact .inl hy
        · exact .inr (vg ▸ hy)
      · have hy' : y ∈ TV N t.filter := vn ▸ va hy
        rcases tv (.inr hy') with hy | hy
        · exact .inl hy
        · exact .inr (vg ▸ hy)
    · have := tsem σ w i h0 hB (pol_neg.1 ((sg σ w i).symm.trans hp |>.symm.symm |> fun k => by rw [← sg]; exact hp))
      exact ⟨this.1, (sa σ w i).trans ((sn σ w i).trans (pol_neg.2 this.2))⟩
  | .label l g, u, p, t', hf, hq, h => by
    have hg : Ok (S := S) N g := ok_label_inv hf
    simp only [Enf.pullGuardAux, Option.map_eq_some_iff] at h
    obtain ⟨t, ht, rfl⟩ := h
    obtain ⟨tok, tv, tsem⟩ := pg_aux g p t hg (by simpa [Enf.hasQuantF] using hq) ht
    obtain ⟨ol, sl, vl⟩ := T_label (S := S) (N := N) (l := l) (u := u) tok.2
    refine ⟨⟨tok.1, ol⟩, ?_, fun σ w i h0 hB hp => ?_⟩
    · rintro y (hy | hy)
      · exact tv (.inl hy)
      · exact tv (.inr (vl ▸ hy))
    · have := tsem σ w i h0 hB hp
      exact ⟨this.1, (sl σ w i).trans this.2⟩
  | .and s fs, u, p, t', hf, hq, h => by
    have hfs := ok_and_inv hf
    have hqs := hasQuantL_mem (by simpa [Enf.hasQuantF] using hq)
    obtain ⟨-, sfs, vfs⟩ := T_and (S := S) (N := N) (s := s) (u := u) hfs
    cases p
    · simp only [Enf.pullGuardAux, Option.map_eq_some_iff] at h
      obtain ⟨ts, hall, rfl⟩ := h
      have R := pg_all fs false ts (fun f hf => ⟨hfs f hf, hqs f hf⟩) hall
      have hL : ∀ e ∈ ts.map (Enf.Trigger.toFormula false), Ok (S := S) N e := by
        intro e he; obtain ⟨t, ht, rfl⟩ := List.mem_map.1 he
        obtain ⟨f, -, hR⟩ := forall₂_left R t ht
        exact (toF_ok hN hR.1 false).1
      obtain ⟨oL, sL, vL⟩ := T_and (S := S) (N := N) (s := .N) (u := ()) hL
      obtain ⟨oa, sa, va⟩ := T_acs hN oL
      refine ⟨⟨fun l hl => ?_, oa⟩, ?_, fun σ w i h0 hB hp => ?_⟩
      · obtain ⟨t, ht, hl⟩ := List.mem_flatMap.1 hl
        obtain ⟨f, -, hR⟩ := forall₂_left R t ht
        exact hR.1.1 l hl
      · rintro y (⟨l, hl, g, hg, hy⟩ | hy)
        · obtain ⟨t, ht, hl⟩ := List.mem_flatMap.1 hl
          obtain ⟨f, hf', hR⟩ := forall₂_left R t ht
          rcases hR.2.1 (.inl ⟨l, hl, g, hg, hy⟩) with hy | hy
          · exact .inl hy
          · exact .inr (vfs ▸ ⟨f, hf', hy⟩)
        · have hy := vL ▸ va hy
          obtain ⟨e, he, hy⟩ := hy
          obtain ⟨t, ht, rfl⟩ := List.mem_map.1 he
          obtain ⟨f, hf', hR⟩ := forall₂_left R t ht
          rcases hR.2.1 ((toF_ok hN hR.1 false).2.1 hy) with hy | hy
          · exact .inl hy
          · exact .inr (vfs ▸ ⟨f, hf', hy⟩)
      · have hn : ¬ ∀ f ∈ fs, T N f σ w i := fun k => by simpa using hp.1 ((sfs σ w i).2 k)
        push Not at hn
        obtain ⟨f, hf', hnf⟩ := hn
        obtain ⟨t, ht, hR⟩ := forall₂_right R f hf'
        obtain ⟨hG, hF⟩ := hR.2.2 σ w i h0 hB (by simpa using hnf)
        refine ⟨?_, ?_⟩
        · obtain ⟨l, hl, hall⟩ := hG; exact ⟨l, List.mem_flatMap.2 ⟨t, ht, hl⟩, hall⟩
        · simp only [Bool.false_eq_true, iff_false]
          simp only [Enf.mkF] at sa ⊢; rw [sa, sL]; intro k
          have := k _ (List.mem_map.2 ⟨t, ht, rfl⟩)
          rw [(toF_ok hN hR.1 false).2.2 σ w i hG] at this
          simpa using hF.1 this
    · simp only [Enf.pullGuardAux, Option.map_eq_some_iff] at h
      obtain ⟨⟨i0, t⟩, hfind, rfl⟩ := h
      obtain ⟨j, hj, rfl, tok, tv, tsem⟩ := pg_find fs true 0 i0 t (fun f hf => ⟨hfs f hf, hqs f hf⟩) hfind
      simp only [Nat.zero_add]
      have hL : ∀ e ∈ fs.take j ++ t.filter :: (fs.drop j).drop 1, Ok (S := S) N e := by
        intro e he; rcases mem_splice he with rfl | he
        · exact tok.2
        · exact hfs e he
      obtain ⟨oL, sL, vL⟩ := T_and (S := S) (N := N) (s := .N) (u := u) hL
      obtain ⟨oa, sa, va⟩ := T_acs hN oL
      have hfj : fs[j] ∈ fs := List.getElem_mem hj
      refine ⟨⟨tok.1, oa⟩, ?_, fun σ w i h0 hB hp => ?_⟩
      · rintro y (hy | hy)
        · rcases tv (.inl hy) with hy | hy
          · exact .inl hy
          · exact .inr (vfs ▸ ⟨_, hfj, hy⟩)
        · obtain ⟨e, he, hy⟩ := vL ▸ va hy
          rcases mem_splice he with rfl | he
          · rcases tv (.inr hy) with hy | hy
            · exact .inl hy
            · exact .inr (vfs ▸ ⟨_, hfj, hy⟩)
          · exact .inr (vfs ▸ ⟨e, he, hy⟩)
      · have hall := (sfs σ w i).1 (by simpa using hp)
        obtain ⟨hG, hF⟩ := tsem σ w i h0 hB (by simpa using hall _ hfj)
        refine ⟨hG, ?_⟩
        simp only [iff_true]
        simp only [Enf.mkF] at sa ⊢; rw [sa, sL]; intro e he
        rcases mem_splice he with rfl | he
        · simpa using hF
        · exact hall e he
  | .or s fs, u, p, t', hf, hq, h => by
    have hfs := ok_or_inv hf
    have hqs := hasQuantL_mem (by simpa [Enf.hasQuantF] using hq)
    obtain ⟨-, sfs, vfs⟩ := T_or (S := S) (N := N) (s := s) (u := u) hfs
    cases p
    · simp only [Enf.pullGuardAux, Option.map_eq_some_iff] at h
      obtain ⟨⟨i0, t⟩, hfind, rfl⟩ := h
      obtain ⟨j, hj, rfl, tok, tv, tsem⟩ := pg_find fs false 0 i0 t (fun f hf => ⟨hfs f hf, hqs f hf⟩) hfind
      simp only [Nat.zero_add]
      have hL : ∀ e ∈ fs.take j ++ t.filter :: (fs.drop j).drop 1, Ok (S := S) N e := by
        intro e he; rcases mem_splice he with rfl | he
        · exact tok.2
        · exact hfs e he
      obtain ⟨oL, sL, vL⟩ := T_or (S := S) (N := N) (s := .N) (u := u) hL
      obtain ⟨oa, sa, va⟩ := T_acs hN oL
      have hfj : fs[j] ∈ fs := List.getElem_mem hj
      refine ⟨⟨tok.1, oa⟩, ?_, fun σ w i h0 hB hp => ?_⟩
      · rintro y (hy | hy)
        · rcases tv (.inl hy) with hy | hy
          · exact .inl hy
          · exact .inr (vfs ▸ ⟨_, hfj, hy⟩)
        · obtain ⟨e, he, hy⟩ := vL ▸ va hy
          rcases mem_splice he with rfl | he
          · rcases tv (.inr hy) with hy | hy
            · exact .inl hy
            · exact .inr (vfs ▸ ⟨_, hfj, hy⟩)
          · exact .inr (vfs ▸ ⟨e, he, hy⟩)
      · have hnone : ∀ f ∈ fs, ¬ T N f σ w i := fun f hf k => by simpa using hp.1 ((sfs σ w i).2 ⟨f, hf, k⟩)
        obtain ⟨hG, hF⟩ := tsem σ w i h0 hB (by simpa using hnone _ hfj)
        refine ⟨hG, ?_⟩
        simp only [Bool.false_eq_true, iff_false]
        simp only [Enf.mkF] at sa ⊢; rw [sa, sL]; rintro ⟨e, he, k⟩
        rcases mem_splice he with rfl | he
        · simpa using hF.1 k
        · exact hnone e he k
    · simp only [Enf.pullGuardAux, Option.map_eq_some_iff] at h
      obtain ⟨ts, hall, rfl⟩ := h
      have R := pg_all fs true ts (fun f hf => ⟨hfs f hf, hqs f hf⟩) hall
      have hL : ∀ e ∈ ts.map (Enf.Trigger.toFormula true), Ok (S := S) N e := by
        intro e he; obtain ⟨t, ht, rfl⟩ := List.mem_map.1 he
        obtain ⟨f, -, hR⟩ := forall₂_left R t ht
        exact (toF_ok hN hR.1 true).1
      obtain ⟨oL, sL, vL⟩ := T_or (S := S) (N := N) (s := .N) (u := ()) hL
      obtain ⟨oa, sa, va⟩ := T_acs hN oL
      refine ⟨⟨fun l hl => ?_, oa⟩, ?_, fun σ w i h0 hB hp => ?_⟩
      · obtain ⟨t, ht, hl⟩ := List.mem_flatMap.1 hl
        obtain ⟨f, -, hR⟩ := forall₂_left R t ht
        exact hR.1.1 l hl
      · rintro y (⟨l, hl, g, hg, hy⟩ | hy)
        · obtain ⟨t, ht, hl⟩ := List.mem_flatMap.1 hl
          obtain ⟨f, hf', hR⟩ := forall₂_left R t ht
          rcases hR.2.1 (.inl ⟨l, hl, g, hg, hy⟩) with hy | hy
          · exact .inl hy
          · exact .inr (vfs ▸ ⟨f, hf', hy⟩)
        · have hy := vL ▸ va hy
          obtain ⟨e, he, hy⟩ := hy
          obtain ⟨t, ht, rfl⟩ := List.mem_map.1 he
          obtain ⟨f, hf', hR⟩ := forall₂_left R t ht
          rcases hR.2.1 ((toF_ok hN hR.1 true).2.1 hy) with hy | hy
          · exact .inl hy
          · exact .inr (vfs ▸ ⟨f, hf', hy⟩)
      · obtain ⟨f, hf', hTf⟩ := (sfs σ w i).1 (by simpa using hp)
        obtain ⟨t, ht, hR⟩ := forall₂_right R f hf'
        obtain ⟨hG, hF⟩ := hR.2.2 σ w i h0 hB (by simpa using hTf)
        refine ⟨?_, ?_⟩
        · obtain ⟨l, hl, hall⟩ := hG; exact ⟨l, List.mem_flatMap.2 ⟨t, ht, hl⟩, hall⟩
        · simp only [iff_true]
          simp only [Enf.mkF] at sa ⊢; rw [sa, sL]
          exact ⟨_, List.mem_map.2 ⟨t, ht, rfl⟩, ((toF_ok hN hR.1 true).2.2 σ w i hG).2 (by simpa using hF)⟩
  | .imp s g h, u, p, t', hf, hq, h0 => by
    obtain ⟨hg, hh⟩ := ok_imp_inv hf
    simp only [Enf.hasQuantF, Bool.or_eq_false_iff] at hq
    obtain ⟨-, si, vi⟩ := T_imp (S := S) (N := N) (s := s) (u := u) hg hh
    cases p
    · simp only [Enf.pullGuardAux] at h0
      split at h0
      · rename_i t ht
        cases h0
        obtain ⟨tok, tv, tsem⟩ := pg_aux g true t hg hq.1 ht
        obtain ⟨o1, s1, v1⟩ := T_imp (S := S) (N := N) (s := .N) (u := ()) tok.2 hh
        obtain ⟨oa, sa, va⟩ := T_acs hN o1
        refine ⟨⟨tok.1, oa⟩, ?_, fun σ w i h1 hB hp => ?_⟩
        · rintro y (hy | hy)
          · rcases tv (.inl hy) with hy | hy
            · exact .inl hy
            · exact .inr (vi ▸ .inl hy)
          · rcases (v1 ▸ va hy) with hy | hy
            · rcases tv (.inr hy) with hy | hy
              · exact .inl hy
              · exact .inr (vi ▸ .inl hy)
            · exact .inr (vi ▸ .inr hy)
        · have hn : ¬ (T N g σ w i → T N h σ w i) := fun k => by simpa using hp.1 ((si σ w i).2 k)
          have hgT : T N g σ w i := by by_contra c; exact hn fun k => absurd k c
          have hnh : ¬ T N h σ w i := fun k => hn fun _ => k
          obtain ⟨hG, hF⟩ := tsem σ w i h1 hB (by simpa using hgT)
          refine ⟨hG, ?_⟩
          simp only [Bool.false_eq_true, iff_false]
          simp only [Enf.mkF] at sa ⊢; rw [sa, s1]; exact fun k => hnh (k (by simpa using hF))
      · rename_i t ht _
        cases h0
        obtain ⟨tok, tv, tsem⟩ := pg_aux h false t hh hq.2 ht
        obtain ⟨o1, s1, v1⟩ := T_imp (S := S) (N := N) (s := .N) (u := ()) hg tok.2
        obtain ⟨oa, sa, va⟩ := T_acs hN o1
        refine ⟨⟨tok.1, oa⟩, ?_, fun σ w i h1 hB hp => ?_⟩
        · rintro y (hy | hy)
          · rcases tv (.inl hy) with hy | hy
            · exact .inl hy
            · exact .inr (vi ▸ .inr hy)
          · rcases (v1 ▸ va hy) with hy | hy
            · exact .inr (vi ▸ .inl hy)
            · rcases tv (.inr hy) with hy | hy
              · exact .inl hy
              · exact .inr (vi ▸ .inr hy)
        · have hn : ¬ (T N g σ w i → T N h σ w i) := fun k => by simpa using hp.1 ((si σ w i).2 k)
          have hgT : T N g σ w i := by by_contra c; exact hn fun k => absurd k c
          have hnh : ¬ T N h σ w i := fun k => hn fun _ => k
          obtain ⟨hG, hF⟩ := tsem σ w i h1 hB (by simpa using hnh)
          refine ⟨hG, ?_⟩
          simp only [Bool.false_eq_true, iff_false]
          simp only [Enf.mkF] at sa ⊢; rw [sa, s1]; exact fun k => (by simpa using hF : ¬ T N t.filter σ w i) (k hgT)
      · cases h0
    · simp only [Enf.pullGuardAux] at h0
      split at h0
      · rename_i t1 t2 h1 h2
        cases h0
        obtain ⟨tok1, tv1, tsem1⟩ := pg_aux g false t1 hg hq.1 h1
        obtain ⟨tok2, tv2, tsem2⟩ := pg_aux h true t2 hh hq.2 h2
        refine ⟨⟨fun l hl => ?_, hf⟩, ?_, fun σ w i h3 hB hp => ?_⟩
        · rcases List.mem_append.1 hl with hl | hl
          · exact tok1.1 l hl
          · exact tok2.1 l hl
        · rintro y (⟨l, hl, k, hk, hy⟩ | hy)
          · rcases List.mem_append.1 hl with hl | hl
            · rcases tv1 (.inl ⟨l, hl, k, hk, hy⟩) with hy | hy
              · exact .inl hy
              · exact .inr (vi ▸ .inl hy)
            · rcases tv2 (.inl ⟨l, hl, k, hk, hy⟩) with hy | hy
              · exact .inl hy
              · exact .inr (vi ▸ .inr hy)
          · exact .inr hy
        · have himp := (si σ w i).1 (by simpa using hp)
          refine ⟨?_, by simpa using hp⟩
          by_cases hgT : T N g σ w i
          · obtain ⟨l, hl, hall⟩ := (tsem2 σ w i h3 hB (by simpa using himp hgT)).1
            exact ⟨l, List.mem_append_right _ hl, hall⟩
          · obtain ⟨l, hl, hall⟩ := (tsem1 σ w i h3 hB (by simpa using hgT)).1
            exact ⟨l, List.mem_append_left _ hl, hall⟩
      · cases h0

theorem pg_find : ∀ (fs : List Enf.TF) (p : Bool) (k i : ℕ) (t : Enf.Trigger),
    (∀ f ∈ fs, Ok (S := S) N f ∧ Enf.hasQuant f = false) →
    Enf.pullGuardFind m x aT tr base p fs k = some (i, t) →
    ∃ j, ∃ hj : j < fs.length, i = k + j ∧ PGI (S := S) N tr base p fs[j] t
  | [], p, k, i, t, _, h => by simp [Enf.pullGuardFind] at h
  | f :: fs, p, k, i, t, hfs, h => by
    simp only [Enf.pullGuardFind] at h
    split at h
    · rename_i t0 ht0
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨0, by simp, by simp, pg_aux f p _ (hfs f (.head _)).1 (hfs f (.head _)).2 ht0⟩
    · obtain ⟨j, hj, rfl, hR⟩ := pg_find fs p (k + 1) i t (fun g hg => hfs g (.tail _ hg)) h
      exact ⟨j + 1, by simp; omega, by omega, hR⟩

theorem pg_all : ∀ (fs : List Enf.TF) (p : Bool) (ts : List Enf.Trigger),
    (∀ f ∈ fs, Ok (S := S) N f ∧ Enf.hasQuant f = false) →
    Enf.pullGuardAll m x aT tr base p fs = some ts → List.Forall₂ (PGI (S := S) N tr base p) fs ts
  | [], p, ts, _, h => by simp only [Enf.pullGuardAll, Option.some.injEq] at h; subst h; exact .nil
  | f :: fs, p, ts, hfs, h => by
    simp only [Enf.pullGuardAll, Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.some.injEq] at h
    obtain ⟨t, ht, ts', hts', rfl⟩ := h
    exact .cons (pg_aux f p t (hfs f (.head _)).1 (hfs f (.head _)).2 ht)
      (pg_all fs p ts' (fun g hg => hfs g (.tail _ hg)) hts')
end
end pga


/-! ### The converse: a pulled trigger implies its formula -/

section toFs
variable (hN : DomOk N)
include hN

/-- `toFormula`, with or without guards that hold. -/
theorem toF_sem {t : Enf.Trigger} (h : TOk (S := S) N t) (σ : Draft.Str S.voc) (w : (S.voc.𝕍 → S.voc.𝔻)) (i : ℕ) :
    (T (S := S) N (t.toFormula false) σ w i ↔ ((t.guards = [] ∨ GS N t.guards σ w i) → T N t.filter σ w i)) ∧
    (T (S := S) N (t.toFormula true) σ w i ↔ ((t.guards = [] ∨ GS N t.guards σ w i) ∧ T N t.filter σ w i)) := by
  obtain ⟨o1, s1, -⟩ := T_pushNegs (S := S) (N := N) h.2
  obtain ⟨o2, s2, -⟩ := T_acs hN o1
  have hF : T (S := S) N (Efc.acSimplify (Efc.pushNegs true t.filter)) σ w i ↔ T N t.filter σ w i :=
    (s2 σ w i).trans (s1 σ w i)
  obtain ⟨gok, gs, -⟩ := guardF_ok h.1
  by_cases hg : t.guards = []
  · have e : ∀ pos, t.toFormula pos = Efc.acSimplify (Efc.pushNegs true t.filter) := by
      intro pos; unfold Enf.Trigger.toFormula; rw [hg]
    rw [e, e, hF]; simp [hg]
  · have hgF : Enf.mkF (.or .N (t.guards.map fun fs => Enf.mkF (.and .N fs))) = guardF t.guards := rfl
    have e1 : t.toFormula false = Enf.mkF (.imp .N (guardF t.guards) (Efc.acSimplify (Efc.pushNegs true t.filter))) := by
      unfold Enf.Trigger.toFormula; split
      · contradiction
      · simp only [Bool.false_eq_true, if_false, hgF]
    have e2 : t.toFormula true = Enf.mkF (.and .N [guardF t.guards, Efc.acSimplify (Efc.pushNegs true t.filter)]) := by
      unfold Enf.Trigger.toFormula; split
      · contradiction
      · simp only [if_true, hgF]
    obtain ⟨-, s3, -⟩ := T_imp (S := S) (N := N) (s := .N) (u := ()) gok o2
    have hl : ∀ f ∈ [guardF t.guards, Efc.acSimplify (Efc.pushNegs true t.filter)], Ok (S := S) N f := by
      intro f hf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl
      · exact gok
      · exact o2
    obtain ⟨-, s4, -⟩ := T_and (S := S) (N := N) (s := .N) (u := ()) hl
    constructor
    · rw [e1]; show T N (Efc.F.mk _ ()) σ w i ↔ _
      rw [s3, hF, gs]; simp [hg]
    · rw [e2]; show T N (Efc.F.mk _ ()) σ w i ↔ _
      rw [s4]; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      rw [hF, gs]; simp [hg]
end toFs

/-- The converse of `PGI`: every list of guards has a list of `base`; with no guards, `f` never
    has the polarity `p`; and where the guards hold (or there are none) and the filter has the
    polarity `p`, so has `f`. -/
def RV (N : Names Efc.TVar V) (base : List (List Enf.TF)) (p : Bool) (f : Enf.TF) (t : Enf.Trigger) : Prop :=
  (∀ l ∈ t.guards, ∃ b ∈ base, ∀ g ∈ b, g ∈ l) ∧
  (t.guards = [] → ∀ (σ : Draft.Str S.voc) w i, ¬ (T N f σ w i ↔ p = true)) ∧
  ∀ (σ : Draft.Str S.voc) w i, (t.guards = [] ∨ GS N t.guards σ w i) →
    (T N t.filter σ w i ↔ p = true) → (T N f σ w i ↔ p = true)

theorem all_of_splice {fs : List Enf.TF} {j : ℕ} (hj : j < fs.length) {F : Enf.TF}
    {P : Enf.TF → Prop} (h : ∀ e ∈ fs.take j ++ F :: (fs.drop j).drop 1, P e) (hj' : P fs[j]) :
    ∀ e ∈ fs, P e := by
  intro e he
  by_cases hej : e = fs[j]
  · rw [hej]; exact hj'
  · exact h e (mem_splice_of hj F he fun k hk hke hkj => hej (by subst hkj; exact hke.symm))

section pgr
variable (hN : DomOk N) (m : Enf.LetMap) (x : Efc.TVar) (aT : Bool) (tr : Enf.Trigger)
  (htr : TOk (S := S) N tr) (base : List (List Enf.TF)) (hb : GOk (S := S) N base) (hbne : base ≠ [])
include hN htr hb hbne

omit hN htr hb in
theorem rv_guard (f : Enf.TF) :
    RV (S := S) N base true f { guards := base.map (f :: ·), filter := Enf.mkF .TT } := by
  refine ⟨fun l hl => ?_, fun h => absurd (List.map_eq_nil_iff.1 h) hbne, fun σ w i hG _ => ?_⟩
  · obtain ⟨b, hb', rfl⟩ := List.mem_map.1 hl
    exact ⟨b, hb', fun g hg => .tail _ hg⟩
  · rcases hG with h | ⟨l, hl, hall⟩
    · exact absurd (List.map_eq_nil_iff.1 h) hbne
    · obtain ⟨b, -, rfl⟩ := List.mem_map.1 hl
      simpa using hall f (.head _)

mutual
theorem pr_aux : ∀ (f : Enf.TF) (p : Bool) (t : Enf.Trigger), Ok (S := S) N f → Enf.hasQuant f = false →
    Enf.pullGuardAux m x aT tr base p f = some t → RV (S := S) N base p f t
  | .mk g u, p, t, hf, hq, h => pr_core g u p t hf hq h

theorem pr_core : ∀ (g : Efc.Form Efc.TVar Unit) (u : Unit) (p : Bool) (t : Enf.Trigger),
    Ok (S := S) N (.mk g u) → Enf.hasQuantF g = false →
    Enf.pullGuardAux m x aT tr base p (.mk g u) = some t → RV (S := S) N base p (.mk g u) t
  | .TT, u, p, t, hf, hq, h => by
    cases p <;> simp only [Enf.pullGuardAux, reduceCtorEq] at h
  | .FF, u, p, t, hf, hq, h => by
    cases p <;> simp only [Enf.pullGuardAux, reduceCtorEq] at h
  | .eqConst t0 d, u, p, t, hf, hq, h => by
    cases p <;> simp only [Enf.pullGuardAux, reduceCtorEq] at h
    split at h
    · cases h; exact rv_guard base hbne _
    · cases h
  | .pred r ts, u, p, t, hf, hq, h => by
    cases p <;> simp only [Enf.pullGuardAux, reduceCtorEq] at h
    split at h
    · split at h
      · cases h
      · cases h; exact rv_guard base hbne _
    · cases h
  | .pred' .., u, p, t, _, _, h | .prev .., u, p, t, _, _, h | .next .., u, p, t, _, _, h
  | .once .., u, p, t, _, _, h | .eventually .., u, p, t, _, _, h | .historically .., u, p, t, _, _, h
  | .always .., u, p, t, _, _, h | .since .., u, p, t, _, _, h | .until .., u, p, t, _, _, h
  | .type .., u, p, t, _, _, h | .flet .., u, p, t, _, _, h | .flet' .., u, p, t, _, _, h => by
    cases p <;> simp [Enf.pullGuardAux] at h
  | .agg .., u, p, t, hf, _, _ | .top .., u, p, t, hf, _, _ => by
    have := hf.1; simp [Efc.F.plain, Efc.Form.plain] at this
  | .exists .., u, p, t, _, hq, _ | .forall .., u, p, t, _, hq, _ => by simp [Enf.hasQuantF] at hq
  | .neg g, u, p, t', hf, hq, h => by
    have hg : Ok (S := S) N g := ok_neg_inv hf
    have hqg : Enf.hasQuant g = false := by simpa [Enf.hasQuantF] using hq
    simp only [Enf.pullGuardAux, Option.map_eq_some_iff] at h
    obtain ⟨t, ht, rfl⟩ := h
    obtain ⟨tok, -, -⟩ := pg_aux hN m x aT tr htr base hb g (!p) t hg hqg ht
    obtain ⟨gg, e, rv⟩ := pr_aux g (!p) t hg hqg ht
    obtain ⟨on, sn, -⟩ := T_neg (S := S) (N := N) (u := ()) tok.2
    obtain ⟨-, sa, -⟩ := T_acs hN on
    obtain ⟨-, sg, -⟩ := T_neg (S := S) (N := N) (u := u) hg
    refine ⟨gg, fun h0 σ w i k => e h0 σ w i (pol_neg.1 ((sg σ w i).symm.trans k)), fun σ w i hG hp => ?_⟩
    have h1 : T N t.filter σ w i ↔ (!p) = true := pol_neg.1 ((sn σ w i).symm.trans ((sa σ w i).symm.trans hp))
    exact (sg σ w i).trans (pol_neg.2 (rv σ w i hG h1))
  | .label l g, u, p, t', hf, hq, h => by
    have hg : Ok (S := S) N g := ok_label_inv hf
    have hqg : Enf.hasQuant g = false := by simpa [Enf.hasQuantF] using hq
    simp only [Enf.pullGuardAux, Option.map_eq_some_iff] at h
    obtain ⟨t, ht, rfl⟩ := h
    obtain ⟨tok, -, -⟩ := pg_aux hN m x aT tr htr base hb g p t hg hqg ht
    obtain ⟨gg, e, rv⟩ := pr_aux g p t hg hqg ht
    obtain ⟨-, sl, -⟩ := T_label (S := S) (N := N) (l := l) (u := u) tok.2
    obtain ⟨-, sl', -⟩ := T_label (S := S) (N := N) (l := l) (u := u) hg
    refine ⟨gg, fun h0 σ w i k => e h0 σ w i ((sl' σ w i).symm.trans k), fun σ w i hG hp => ?_⟩
    exact (sl' σ w i).trans (rv σ w i hG ((sl σ w i).symm.trans hp))
  | .and s fs, u, p, t', hf, hq, h => by
    have hfs := ok_and_inv hf
    have hqs := hasQuantL_mem (by simpa [Enf.hasQuantF] using hq)
    obtain ⟨-, sfs, -⟩ := T_and (S := S) (N := N) (s := s) (u := u) hfs
    cases p
    · simp only [Enf.pullGuardAux, Option.map_eq_some_iff] at h
      obtain ⟨ts, hall, rfl⟩ := h
      have R := pr_all fs false ts (fun f hf => ⟨hfs f hf, hqs f hf⟩) hall
      have Rf := pg_all hN m x aT tr htr base hb fs false ts (fun f hf => ⟨hfs f hf, hqs f hf⟩) hall
      have hL : ∀ e ∈ ts.map (Enf.Trigger.toFormula false), Ok (S := S) N e := by
        intro e he; obtain ⟨t, ht, rfl⟩ := List.mem_map.1 he
        obtain ⟨f, -, hR⟩ := forall₂_left Rf t ht
        exact (toF_ok hN hR.1 false).1
      obtain ⟨oL, sL, -⟩ := T_and (S := S) (N := N) (s := .N) (u := ()) hL
      obtain ⟨-, sa, -⟩ := T_acs hN oL
      refine ⟨fun l hl => ?_, fun h0 σ w i k => ?_, fun σ w i _ hp => ?_⟩
      · obtain ⟨t, ht, hl⟩ := List.mem_flatMap.1 hl
        obtain ⟨f, -, hR⟩ := forall₂_left R t ht
        exact hR.1 l hl
      · have hn : ¬ ∀ f ∈ fs, T N f σ w i := fun k' => by simpa using k.1 ((sfs σ w i).2 k')
        apply hn; intro f hf'
        obtain ⟨t, ht, hR⟩ := forall₂_right R f hf'
        have : t.guards = [] := by
          rw [List.flatMap_eq_nil_iff] at h0; exact h0 t ht
        by_contra c; exact hR.2.1 this σ w i (by simpa using c)
      · simp only [Bool.false_eq_true, iff_false] at hp ⊢
        intro k
        apply hp
        simp only [Enf.mkF] at sa ⊢; rw [sa, sL]
        intro e he
        obtain ⟨t, ht, rfl⟩ := List.mem_map.1 he
        obtain ⟨f, hf', hR⟩ := forall₂_left R t ht
        obtain ⟨f', hf'', hR'⟩ := forall₂_left Rf t ht
        rw [(toF_sem hN hR'.1 σ w i).1]
        intro hG
        by_contra c
        have := hR.2.2 σ w i hG (by simpa using c)
        exact (by simpa using this : ¬ T N f σ w i) ((sfs σ w i).1 k f hf')
    · simp only [Enf.pullGuardAux, Option.map_eq_some_iff] at h
      obtain ⟨⟨i0, t⟩, hfind, rfl⟩ := h
      obtain ⟨j, hj, rfl, gg, e, rv⟩ := pr_find fs true 0 i0 t (fun f hf => ⟨hfs f hf, hqs f hf⟩) hfind
      obtain ⟨j', hj', hjj, tok, -, -⟩ := pg_find hN m x aT tr htr base hb fs true 0 _ t
        (fun f hf => ⟨hfs f hf, hqs f hf⟩) hfind
      simp only [Nat.zero_add] at hjj ⊢; subst hjj
      have hL : ∀ e ∈ fs.take j ++ t.filter :: (fs.drop j).drop 1, Ok (S := S) N e := by
        intro e he; rcases mem_splice he with rfl | he
        · exact tok.2
        · exact hfs e he
      obtain ⟨oL, sL, -⟩ := T_and (S := S) (N := N) (s := .N) (u := u) hL
      obtain ⟨-, sa, -⟩ := T_acs hN oL
      have hfj : fs[j] ∈ fs := List.getElem_mem hj
      refine ⟨gg, fun h0 σ w i k => e h0 σ w i (by simpa using (sfs σ w i).1 (by simpa using k) _ hfj),
        fun σ w i hG hp => ?_⟩
      simp only [iff_true] at hp ⊢
      simp only [Enf.mkF] at sa hp; rw [sa, sL] at hp
      have hfj' : T N fs[j] σ w i := by simpa using rv σ w i hG (by simpa using hp t.filter (by simp))
      exact (sfs σ w i).2 (all_of_splice hj hp hfj')
  | .or s fs, u, p, t', hf, hq, h => by
    have hfs := ok_or_inv hf
    have hqs := hasQuantL_mem (by simpa [Enf.hasQuantF] using hq)
    obtain ⟨-, sfs, -⟩ := T_or (S := S) (N := N) (s := s) (u := u) hfs
    cases p
    · simp only [Enf.pullGuardAux, Option.map_eq_some_iff] at h
      obtain ⟨⟨i0, t⟩, hfind, rfl⟩ := h
      obtain ⟨j, hj, rfl, gg, e, rv⟩ := pr_find fs false 0 i0 t (fun f hf => ⟨hfs f hf, hqs f hf⟩) hfind
      obtain ⟨j', hj', hjj, tok, -, -⟩ := pg_find hN m x aT tr htr base hb fs false 0 _ t
        (fun f hf => ⟨hfs f hf, hqs f hf⟩) hfind
      simp only [Nat.zero_add] at hjj ⊢; subst hjj
      have hL : ∀ e ∈ fs.take j ++ t.filter :: (fs.drop j).drop 1, Ok (S := S) N e := by
        intro e he; rcases mem_splice he with rfl | he
        · exact tok.2
        · exact hfs e he
      obtain ⟨oL, sL, -⟩ := T_or (S := S) (N := N) (s := .N) (u := u) hL
      obtain ⟨-, sa, -⟩ := T_acs hN oL
      have hfj : fs[j] ∈ fs := List.getElem_mem hj
      refine ⟨gg, fun h0 σ w i k => e h0 σ w i
        ⟨fun hT => k.1 ((sfs σ w i).2 ⟨_, hfj, hT⟩), fun c => by simp at c⟩, fun σ w i hG hp => ?_⟩
      · simp only [Bool.false_eq_true, iff_false] at hp ⊢
        simp only [Enf.mkF] at sa hp; rw [sa, sL] at hp
        have hnf : ¬ T N t.filter σ w i := fun k => hp ⟨t.filter, by simp, k⟩
        have hnj : ¬ T N fs[j] σ w i := by simpa using rv σ w i hG (by simpa using hnf)
        rw [sfs σ w i]
        rintro ⟨f, hf', k⟩
        have := all_of_splice (P := fun e => ¬ T N e σ w i) hj (F := t.filter) (fun e he k' => hp ⟨e, he, k'⟩) hnj
        exact this f hf' k
    · simp only [Enf.pullGuardAux, Option.map_eq_some_iff] at h
      obtain ⟨ts, hall, rfl⟩ := h
      have R := pr_all fs true ts (fun f hf => ⟨hfs f hf, hqs f hf⟩) hall
      have Rf := pg_all hN m x aT tr htr base hb fs true ts (fun f hf => ⟨hfs f hf, hqs f hf⟩) hall
      have hL : ∀ e ∈ ts.map (Enf.Trigger.toFormula true), Ok (S := S) N e := by
        intro e he; obtain ⟨t, ht, rfl⟩ := List.mem_map.1 he
        obtain ⟨f, -, hR⟩ := forall₂_left Rf t ht
        exact (toF_ok hN hR.1 true).1
      obtain ⟨oL, sL, -⟩ := T_or (S := S) (N := N) (s := .N) (u := ()) hL
      obtain ⟨-, sa, -⟩ := T_acs hN oL
      refine ⟨fun l hl => ?_, fun h0 σ w i k => ?_, fun σ w i _ hp => ?_⟩
      · obtain ⟨t, ht, hl⟩ := List.mem_flatMap.1 hl
        obtain ⟨f, -, hR⟩ := forall₂_left R t ht
        exact hR.1 l hl
      · obtain ⟨f, hf', hTf⟩ := (sfs σ w i).1 (by simpa using k)
        obtain ⟨t, ht, hR⟩ := forall₂_right R f hf'
        have : t.guards = [] := by
          rw [List.flatMap_eq_nil_iff] at h0; exact h0 t ht
        exact hR.2.1 this σ w i (by simpa using hTf)
      · simp only [iff_true] at hp ⊢
        simp only [Enf.mkF] at sa hp; rw [sa, sL] at hp
        obtain ⟨e, he, k⟩ := hp
        obtain ⟨t, ht, rfl⟩ := List.mem_map.1 he
        obtain ⟨f, hf', hR⟩ := forall₂_left R t ht
        obtain ⟨f', -, hR'⟩ := forall₂_left Rf t ht
        rw [(toF_sem hN hR'.1 σ w i).2] at k
        exact (sfs σ w i).2 ⟨f, hf', by simpa using hR.2.2 σ w i k.1 (by simpa using k.2)⟩
  | .imp s g h, u, p, t', hf, hq, h0 => by
    obtain ⟨hg, hh⟩ := ok_imp_inv hf
    simp only [Enf.hasQuantF, Bool.or_eq_false_iff] at hq
    obtain ⟨-, si, -⟩ := T_imp (S := S) (N := N) (s := s) (u := u) hg hh
    cases p
    · simp only [Enf.pullGuardAux] at h0
      split at h0
      · rename_i t ht
        cases h0
        obtain ⟨tok, -, -⟩ := pg_aux hN m x aT tr htr base hb g true t hg hq.1 ht
        obtain ⟨gg, e, rv⟩ := pr_aux g true t hg hq.1 ht
        obtain ⟨o1, s1, -⟩ := T_imp (S := S) (N := N) (s := .N) (u := ()) tok.2 hh
        obtain ⟨-, sa, -⟩ := T_acs hN o1
        refine ⟨gg, fun h0 σ w i k => ?_, fun σ w i hG hp => ?_⟩
        · have hng : ¬ T N g σ w i := fun k' => e h0 σ w i (by simpa using k')
          exact (by simpa using k.1 ((si σ w i).2 fun k' => absurd k' hng) : False)
        · simp only [Bool.false_eq_true, iff_false] at hp ⊢
          simp only [Enf.mkF] at sa hp; rw [sa, s1] at hp
          have hft : T N t.filter σ w i := by by_contra c; exact hp fun k => absurd k c
          have hnh : ¬ T N h σ w i := fun k => hp fun _ => k
          have hgT : T N g σ w i := by simpa using rv σ w i hG (by simpa using hft)
          rw [si σ w i]; exact fun k => hnh (k hgT)
      · rename_i t ht _
        cases h0
        obtain ⟨tok, -, -⟩ := pg_aux hN m x aT tr htr base hb h false t hh hq.2 ht
        obtain ⟨gg, e, rv⟩ := pr_aux h false t hh hq.2 ht
        obtain ⟨o1, s1, -⟩ := T_imp (S := S) (N := N) (s := .N) (u := ()) hg tok.2
        obtain ⟨-, sa, -⟩ := T_acs hN o1
        refine ⟨gg, fun h0 σ w i k => ?_, fun σ w i hG hp => ?_⟩
        · have hhT : T N h σ w i := by by_contra c; exact e h0 σ w i (by simpa using c)
          exact (by simpa using k.1 ((si σ w i).2 fun _ => hhT) : False)
        · simp only [Bool.false_eq_true, iff_false] at hp ⊢
          simp only [Enf.mkF] at sa hp; rw [sa, s1] at hp
          have hgT : T N g σ w i := by by_contra c; exact hp fun k => absurd k c
          have hnf : ¬ T N t.filter σ w i := fun k => hp fun _ => k
          have hnh : ¬ T N h σ w i := by simpa using rv σ w i hG (by simpa using hnf)
          rw [si σ w i]; exact fun k => hnh (k hgT)
      · cases h0
    · simp only [Enf.pullGuardAux] at h0
      split at h0
      · rename_i t1 t2 h1 h2
        cases h0
        obtain ⟨gg1, e1, -⟩ := pr_aux g false t1 hg hq.1 h1
        obtain ⟨gg2, e2, -⟩ := pr_aux h true t2 hh hq.2 h2
        refine ⟨fun l hl => ?_, fun h0 σ w i k => ?_, fun σ w i _ hp => hp⟩
        · rcases List.mem_append.1 hl with hl | hl
          · exact gg1 l hl
          · exact gg2 l hl
        · obtain ⟨n1, n2⟩ := List.append_eq_nil_iff.1 h0
          have hgT : T N g σ w i := by by_contra c; exact e1 n1 σ w i (by simpa using c)
          have hnh : ¬ T N h σ w i := fun c => e2 n2 σ w i (by simpa using c)
          exact hnh (((si σ w i).1 (by simpa using k)) hgT)
      · cases h0

theorem pr_find : ∀ (fs : List Enf.TF) (p : Bool) (k i : ℕ) (t : Enf.Trigger),
    (∀ f ∈ fs, Ok (S := S) N f ∧ Enf.hasQuant f = false) →
    Enf.pullGuardFind m x aT tr base p fs k = some (i, t) →
    ∃ j, ∃ hj : j < fs.length, i = k + j ∧ RV (S := S) N base p fs[j] t
  | [], p, k, i, t, _, h => by simp [Enf.pullGuardFind] at h
  | f :: fs, p, k, i, t, hfs, h => by
    simp only [Enf.pullGuardFind] at h
    split at h
    · rename_i t0 ht0
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨0, by simp, by simp, pr_aux f p _ (hfs f (.head _)).1 (hfs f (.head _)).2 ht0⟩
    · obtain ⟨j, hj, rfl, hR⟩ := pr_find fs p (k + 1) i t (fun g hg => hfs g (.tail _ hg)) h
      exact ⟨j + 1, by simp; omega, by omega, hR⟩

theorem pr_all : ∀ (fs : List Enf.TF) (p : Bool) (ts : List Enf.Trigger),
    (∀ f ∈ fs, Ok (S := S) N f ∧ Enf.hasQuant f = false) →
    Enf.pullGuardAll m x aT tr base p fs = some ts → List.Forall₂ (RV (S := S) N base p) fs ts
  | [], p, ts, _, h => by simp only [Enf.pullGuardAll, Option.some.injEq] at h; subst h; exact .nil
  | f :: fs, p, ts, hfs, h => by
    simp only [Enf.pullGuardAll, Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.some.injEq] at h
    obtain ⟨t, ht, ts', hts', rfl⟩ := h
    exact .cons (pr_aux f p t (hfs f (.head _)).1 (hfs f (.head _)).2 ht)
      (pr_all fs p ts' (fun g hg => hfs g (.tail _ hg)) hts')
end
end pgr


/-! ### `dedup` -/

theorem stableDedupBy_spec {α : Type} (eq : α → α → Bool) (xs : List α) :
    (∀ y ∈ Enf.stableDedupBy eq xs, y ∈ xs) ∧ ∀ x ∈ xs, ∃ y ∈ Enf.stableDedupBy eq xs, y = x ∨ eq y x = true := by
  have key : ∀ (ys acc : List α),
      (∀ y ∈ ys.foldl (fun acc x => if acc.any (eq · x) then acc else x :: acc) acc, y ∈ acc ∨ y ∈ ys) ∧
      (∀ x ∈ acc ++ ys, ∃ y ∈ ys.foldl (fun acc x => if acc.any (eq · x) then acc else x :: acc) acc,
        y = x ∨ eq y x = true) ∧
      (∀ y ∈ acc, y ∈ ys.foldl (fun acc x => if acc.any (eq · x) then acc else x :: acc) acc) := by
    intro ys
    induction ys with
    | nil => intro acc; exact ⟨fun y hy => .inl hy, fun x hx => ⟨x, by simpa using hx, .inl rfl⟩, fun y hy => hy⟩
    | cons z zs ih =>
      intro acc
      simp only [List.foldl_cons]
      split
      · rename_i hz
        obtain ⟨i1, i2, i3⟩ := ih acc
        refine ⟨fun y hy => (i1 y hy).elim .inl (fun h => .inr (.tail _ h)), fun x hx => ?_, i3⟩
        rcases List.mem_append.1 hx with hx | hx
        · exact i2 x (List.mem_append_left _ hx)
        · rcases List.mem_cons.1 hx with rfl | hx
          · obtain ⟨y, hy, he⟩ := List.any_eq_true.1 hz
            exact ⟨y, i3 y hy, .inr he⟩
          · exact i2 x (List.mem_append_right _ hx)
      · obtain ⟨i1, i2, i3⟩ := ih (z :: acc)
        refine ⟨fun y hy => ?_, fun x hx => ?_, fun y hy => i3 y (.tail _ hy)⟩
        · rcases i1 y hy with h | h
          · rcases List.mem_cons.1 h with rfl | h
            · exact .inr (.head _)
            · exact .inl h
          · exact .inr (.tail _ h)
        · rcases List.mem_append.1 hx with hx | hx
          · exact i2 x (List.mem_append_left _ (.tail _ hx))
          · rcases List.mem_cons.1 hx with rfl | hx
            · exact i2 x (List.mem_append_left _ (.head _))
            · exact i2 x (List.mem_append_right _ hx)
  obtain ⟨i1, i2, -⟩ := key xs []
  refine ⟨fun y hy => ?_, fun x hx => ?_⟩
  · rcases i1 y (List.mem_reverse.1 hy) with h | h
    · cases h
    · exact h
  · obtain ⟨y, hy, h⟩ := i2 x (by simpa using hx)
    exact ⟨y, List.mem_reverse.2 hy, h⟩

theorem mem_zip_range {α : Type} {l : List α} {d : α} {i : ℕ} :
    (d, i) ∈ l.zip (List.range l.length) ↔ ∃ h : i < l.length, l[i] = d := by
  rw [List.mem_iff_getElem]
  constructor
  · rintro ⟨k, hk, he⟩
    simp only [List.length_zip, List.length_range, Nat.min_self] at hk
    simp only [List.getElem_zip, List.getElem_range, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact ⟨hk, rfl⟩
  · rintro ⟨h, rfl⟩
    exact ⟨i, by simpa using h, by simp⟩

section dd
variable (hN : DomOk N)
include hN

/-- Every list of the guards holds where one list does that it is `listBeq` to, element by element. -/
theorem listBeq_holds {a b : List Enf.TF} (ha : ∀ g ∈ a, g.plain = true) (h : Enf.listBeq a b = true)
    {σ : Draft.Str S.voc} {w i} (hb : ∀ g ∈ b, T N g σ w i) : ∀ g ∈ a, T N g σ w i := by
  simp only [Enf.listBeq, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  obtain ⟨hl, hz⟩ := h
  intro g hg
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hg
  have := hz (a[k], b[k]'(hl ▸ hk)) (List.mem_iff_getElem.2 ⟨k, by simp only [List.length_zip]; omega, by simp⟩)
  exact (T_beq hN (ha _ hg) this).2 (hb _ (List.getElem_mem _))

theorem dedup_ok {t : Enf.Trigger} (h : TOk (S := S) N t) :
    TOk (S := S) N t.dedup ∧ TrV (S := S) N t.dedup ⊆ TrV N t ∧
      ∀ σ w i, TS (S := S) N t σ w i → TS N t.dedup σ w i := by
  -- the lists after each step come from lists of the guards
  set G1 := t.guards.map (Enf.stableDedupBy (· == ·)) with hG1
  set G2 := Enf.stableDedupBy Enf.listBeq G1 with hG2
  have sub1 : ∀ l ∈ G1, ∃ l0 ∈ t.guards, ∀ g ∈ l, g ∈ l0 := by
    intro l hl; obtain ⟨l0, hl0, rfl⟩ := List.mem_map.1 hl
    exact ⟨l0, hl0, (stableDedupBy_spec _ l0).1⟩
  have sub2 : ∀ l ∈ G2, ∃ l0 ∈ t.guards, ∀ g ∈ l, g ∈ l0 := fun l hl => sub1 l ((stableDedupBy_spec _ G1).1 l hl)
  have hd : t.dedup.guards = ((G2.zip (List.range G2.length)).filter fun (d, i) =>
      !(G2.zip (List.range G2.length)).any fun (d', j) => j != i && (d'.all fun c => d.contains c) &&
        (d'.length < d.length || (d'.length == d.length && j < i))).map (·.1) := rfl
  have sub3 : ∀ l ∈ t.dedup.guards, l ∈ G2 := by
    intro l hl; rw [hd] at hl
    obtain ⟨⟨d, i⟩, hm, rfl⟩ := List.mem_map.1 hl
    obtain ⟨hi, rfl⟩ := mem_zip_range.1 (List.mem_filter.1 hm).1
    exact List.getElem_mem hi
  have hfilt : t.dedup.filter = t.filter := rfl
  refine ⟨⟨fun l hl g hg => ?_, hfilt ▸ h.2⟩, ?_, fun σ w i hts => ?_⟩
  · obtain ⟨l0, hl0, hsub⟩ := sub2 l (sub3 l hl)
    exact h.1 l0 hl0 g (hsub g hg)
  · rintro y (⟨l, hl, g, hg, hy⟩ | hy)
    · obtain ⟨l0, hl0, hsub⟩ := sub2 l (sub3 l hl)
      exact .inl ⟨l0, hl0, g, hsub g hg, hy⟩
    · exact .inr (hfilt ▸ hy)
  · refine ⟨?_, hfilt ▸ hts.2⟩
    rcases hts.1 with hnil | ⟨l, hl, hall⟩
    · left; rw [hd]
      have : G2 = [] := by
        rw [hG2, hG1, hnil]; rfl
      simp [this]
    · right
      have pl : ∀ l ∈ G2, ∀ g ∈ l, g.plain = true := fun l hl g hg => by
        obtain ⟨l0, hl0, hsub⟩ := sub2 l hl; exact (h.1 l0 hl0 g (hsub g hg)).1
      -- some list of `G2` holds
      have h1 : ∀ g ∈ Enf.stableDedupBy (· == ·) l, T N g σ w i :=
        fun g hg => hall g ((stableDedupBy_spec _ l).1 g hg)
      obtain ⟨l2, hl2, he⟩ := (stableDedupBy_spec Enf.listBeq G1).2 _ (List.mem_map.2 ⟨l, hl, rfl⟩)
      have h2 : ∀ g ∈ l2, T N g σ w i := by
        rcases he with rfl | he
        · exact h1
        · exact listBeq_holds hN (pl l2 hl2) he h1
      -- the least such list, by length and then position, is kept
      let M := G2.length
      let H : Set (Fin M) := {k | ∀ g ∈ G2[k.1], T N g σ w i}
      have hne : H.Nonempty := by
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hl2
        exact ⟨⟨k, hk⟩, h2⟩
      let μ : Fin M → ℕ := fun k => G2[k.1].length * M + k.1
      obtain ⟨k, hkH, hmin⟩ := (measure μ).wf.has_min H hne
      refine ⟨G2[k.1], ?_, hkH⟩
      rw [hd]
      refine List.mem_map.2 ⟨(G2[k.1], k.1), List.mem_filter.2 ⟨mem_zip_range.2 ⟨k.2, rfl⟩, ?_⟩, rfl⟩
      simp only [Bool.not_eq_eq_eq_not, Bool.not_true, List.any_eq_false]
      rintro ⟨d', j⟩ hm
      obtain ⟨hj, rfl⟩ := mem_zip_range.1 hm
      simp only [bne_iff_ne, ne_eq, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq,
        beq_iff_eq, not_and]
      intro hjk' hord
      have hsub := hjk'.2
      -- the subsuming list holds too, and comes first
      have hjH : (⟨j, hj⟩ : Fin M) ∈ H := by
        intro c hc
        obtain ⟨g, hg, hcg⟩ := contains_beq (hsub c hc)
        exact (T_beq hN (pl _ (List.getElem_mem hj) c hc) hcg).2 (hkH g hg)
      apply hmin _ hjH
      show G2[j].length * M + j < G2[k.1].length * M + k.1
      have hkM := k.2
      rcases hord with hlt | ⟨heq, hlt⟩
      · have : (G2[j].length + 1) * M ≤ G2[k.1].length * M := Nat.mul_le_mul_right _ hlt
        rw [Nat.add_mul, Nat.one_mul] at this; omega
      · rw [heq]; omega

end dd


/-! ### `pullGuard`, `quantCls` -/

section pg
variable (hN : DomOk N)
include hN

/-- What a step of guard pulling keeps: where the trigger held, the new one holds. -/
def Keeps (N : Names Efc.TVar V) (t t' : Enf.Trigger) : Prop :=
  TOk (S := S) N t' ∧ TrV (S := S) N t' ⊆ TrV N t ∧ ∀ (σ : Draft.Str S.voc) w i, TS N t σ w i → TS N t' σ w i

omit hN in
theorem Keeps.refl {t : Enf.Trigger} (h : TOk (S := S) N t) : Keeps (S := S) N t t :=
  ⟨h, subset_rfl, fun _ _ _ k => k⟩

omit hN in
theorem Keeps.trans {t t1 t2 : Enf.Trigger} (h1 : Keeps (S := S) N t t1) (h2 : Keeps (S := S) N t1 t2) :
    Keeps (S := S) N t t2 :=
  ⟨h2.1, h2.2.1.trans h1.2.1, fun σ w i k => h2.2.2 σ w i (h1.2.2 σ w i k)⟩

theorem tryPull_ok {m : Enf.LetMap} {x : Efc.TVar} {aT : Bool} {t t1 : Enf.Trigger} (h : TOk (S := S) N t)
    (hq : Enf.hasQuant t.filter = false) (hp : Enf.tryPullingGuard m x true t aT = some t1) :
    Keeps (S := S) N t t1 := by
  rw [Enf.tryPullingGuard] at hp
  dsimp only at hp
  split at hp
  · cases hp; exact Keeps.refl h
  · have hb : GOk (S := S) N (if t.guards.isEmpty then [[]] else t.guards) := by
      split
      · intro l hl g hg; simp at hl; subst hl; cases hg
      · exact h.1
    obtain ⟨tok, tv, tsem⟩ := pg_aux hN m x aT t h _ hb t.filter true t1 h.2 hq hp
    refine ⟨tok, fun y hy => ?_, fun σ w i hts => ?_⟩
    · rcases tv hy with (hy | hy) | hy
      · exact hy
      · split at hy
        · obtain ⟨l, hl, g, hg, -⟩ := hy; simp at hl; subst hl; cases hg
        · exact .inl hy
      · exact .inr hy
    · have hB : GS N (if t.guards.isEmpty then [[]] else t.guards) σ w i := by
        split
        · exact ⟨[], by simp, fun g hg => by cases hg⟩
        · rename_i hne
          rcases hts.1 with h0 | h0
          · simp [h0] at hne
          · exact h0
      obtain ⟨hG, hF⟩ := tsem σ w i trivial hB (by simpa using hts.2)
      exact ⟨.inr hG, by simpa using hF⟩

theorem pullGuard_ok {ctx : Enf.Ctx} {m : Enf.LetMap} {x : Efc.TVar} {t t' : Enf.Trigger} (h : TOk (S := S) N t)
    (hq : Enf.hasQuant t.filter = false) (hp : Enf.pullGuard ctx m x true t = some t') :
    Keeps (S := S) N t t' := by
  rw [Enf.pullGuard] at hp
  simp only [Option.map_eq_some_iff] at hp
  obtain ⟨t1, h1, rfl⟩ := hp
  have k1 : Keeps (S := S) N t t1 := by
    cases hr : Enf.tryPullingGuard m x true t false with
    | none =>
      rw [hr] at h1
      by_cases ha : ctx.allowTable = true
      · simp only [ha, if_true] at h1; exact tryPull_ok hN h hq h1
      · simp [ha] at h1
    | some r =>
      rw [hr] at h1; cases h1; exact tryPull_ok hN h hq hr
  obtain ⟨d1, d2, d3⟩ := dedup_ok hN k1.1
  exact k1.trans ⟨d1, d2, d3⟩

theorem quantFold_ok {ctx : Enf.Ctx} {m : Enf.LetMap} : ∀ (vars : List Efc.TVar) {t0 t' : Enf.Trigger},
    TOk (S := S) N t0 → vars.foldr (Enf.quantStep ctx m true) (some t0) = some t' → Keeps (S := S) N t0 t'
  | [], t0, t', h, hf => by cases hf; exact Keeps.refl h
  | x :: xs, t0, t', h, hf => by
    simp only [List.foldr_cons, Enf.quantStep, Option.bind_eq_some_iff] at hf
    obtain ⟨t1, h1, hs⟩ := hf
    have k1 := quantFold_ok xs h h1
    split at hs
    · cases hs
    · rename_i hq
      simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hq
      exact k1.trans (pullGuard_ok hN k1.1 hq.1 hs)
end pg

/-! ### The converse, step by step -/

theorem dedup_nil {t : Enf.Trigger} (h : t.dedup.guards = []) : t.guards = [] := by
  by_contra hne
  set G1 := t.guards.map (Enf.stableDedupBy (· == ·)) with hG1
  set G2 := Enf.stableDedupBy Enf.listBeq G1 with hG2
  have hd : t.dedup.guards = ((G2.zip (List.range G2.length)).filter fun (d, i) =>
      !(G2.zip (List.range G2.length)).any fun (d', j) => j != i && (d'.all fun c => d.contains c) &&
        (d'.length < d.length || (d'.length == d.length && j < i))).map (·.1) := rfl
  obtain ⟨l, hl⟩ := List.exists_mem_of_ne_nil _ hne
  obtain ⟨l2, hl2, -⟩ := (stableDedupBy_spec Enf.listBeq G1).2 _ (List.mem_map.2 ⟨l, hl, rfl⟩)
  let M := G2.length
  let μ : Fin M → ℕ := fun k => G2[k.1].length * M + k.1
  have hne' : (Set.univ : Set (Fin M)).Nonempty := by
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hl2
    exact ⟨⟨k, hk⟩, trivial⟩
  obtain ⟨k, -, hmin⟩ := (measure μ).wf.has_min Set.univ hne'
  have hmem : G2[k.1] ∈ t.dedup.guards := by
    rw [hd]
    refine List.mem_map.2 ⟨(G2[k.1], k.1), List.mem_filter.2 ⟨mem_zip_range.2 ⟨k.2, rfl⟩, ?_⟩, rfl⟩
    simp only [Bool.not_eq_eq_eq_not, Bool.not_true, List.any_eq_false]
    rintro ⟨d', j⟩ hm
    obtain ⟨hj, rfl⟩ := mem_zip_range.1 hm
    simp only [bne_iff_ne, ne_eq, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq,
      beq_iff_eq, not_and]
    intro _ hord
    apply hmin ⟨j, hj⟩ trivial
    show G2[j].length * M + j < G2[k.1].length * M + k.1
    have hkM := k.2
    rcases hord with hlt | ⟨heq, hlt⟩
    · have : (G2[j].length + 1) * M ≤ G2[k.1].length * M := Nat.mul_le_mul_right _ hlt
      rw [Nat.add_mul, Nat.one_mul] at this; omega
    · rw [heq]; omega
  rw [h] at hmem; cases hmem

section rev
variable (hN : DomOk N)
include hN

/-- Where the deduplicated trigger holds, so does the trigger. -/
theorem dedup_rev {t : Enf.Trigger} (h : TOk (S := S) N t) (σ : Draft.Str S.voc) (w : (S.voc.𝕍 → S.voc.𝔻)) (i : ℕ)
    (hs : TS (S := S) N t.dedup σ w i) : TS N t σ w i := by
  refine ⟨?_, hs.2⟩
  rcases hs.1 with h0 | ⟨l, hl, hall⟩
  · exact .inl (dedup_nil h0)
  · right
    -- `l` is a list of `G2`, which is the deduplication of a list of the guards
    set G1 := t.guards.map (Enf.stableDedupBy (· == ·)) with hG1
    set G2 := Enf.stableDedupBy Enf.listBeq G1 with hG2
    have hd : t.dedup.guards = ((G2.zip (List.range G2.length)).filter fun (d, i) =>
        !(G2.zip (List.range G2.length)).any fun (d', j) => j != i && (d'.all fun c => d.contains c) &&
          (d'.length < d.length || (d'.length == d.length && j < i))).map (·.1) := rfl
    rw [hd] at hl
    obtain ⟨⟨d, k⟩, hm, rfl⟩ := List.mem_map.1 hl
    obtain ⟨hk, rfl⟩ := mem_zip_range.1 (List.mem_filter.1 hm).1
    have h2 := (stableDedupBy_spec Enf.listBeq _).1 _ (List.getElem_mem hk)
    obtain ⟨l0, hl0, he⟩ := List.mem_map.1 h2
    refine ⟨l0, hl0, fun g hg => ?_⟩
    obtain ⟨y, hy, hyg⟩ := (stableDedupBy_spec (· == ·) l0).2 g hg
    have hTy : T N y σ w i := hall y (by show y ∈ G2[k]; rw [← he]; exact hy)
    rcases hyg with rfl | hyg
    · exact hTy
    · have hpy : y.plain = true := (h.1 l0 hl0 y ((stableDedupBy_spec (· == ·) l0).1 y hy)).1
      exact (T_beq hN hpy hyg).1 hTy

theorem tryPull_rev {m : Enf.LetMap} {x : Efc.TVar} {aT : Bool} {t t1 : Enf.Trigger} (h : TOk (S := S) N t)
    (hq : Enf.hasQuant t.filter = false) (hp : Enf.tryPullingGuard m x true t aT = some t1)
    (σ : Draft.Str S.voc) (w : (S.voc.𝕍 → S.voc.𝔻)) (i : ℕ) (hs : TS (S := S) N t1 σ w i) : TS N t σ w i := by
  rw [Enf.tryPullingGuard] at hp
  dsimp only at hp
  split at hp
  · cases hp; exact hs
  · have hb : GOk (S := S) N (if t.guards.isEmpty then [[]] else t.guards) := by
      split
      · intro l hl g hg; simp at hl; subst hl; cases hg
      · exact h.1
    have hbne : (if t.guards.isEmpty then [[]] else t.guards) ≠ [] := by
      split
      · simp
      · rename_i hne; simpa using hne
    obtain ⟨gg, e, rv⟩ := pr_aux hN m x aT t h _ hb hbne t.filter true t1 h.2 hq hp
    have hF : T N t.filter σ w i := by simpa using rv σ w i hs.1 (by simpa using hs.2)
    refine ⟨?_, hF⟩
    by_cases hg0 : t.guards = []
    · exact .inl hg0
    · right
      rcases hs.1 with h0 | ⟨l, hl, hall⟩
      · exact absurd (by simpa using hF) (e h0 σ w i)
      · obtain ⟨b, hb', hsub⟩ := gg l hl
        have : (if t.guards.isEmpty then [[]] else t.guards) = t.guards := by simp [hg0]
        rw [this] at hb'
        exact ⟨b, hb', fun g hg => hall g (hsub g hg)⟩

theorem pullGuard_rev {ctx : Enf.Ctx} {m : Enf.LetMap} {x : Efc.TVar} {t t' : Enf.Trigger} (h : TOk (S := S) N t)
    (hq : Enf.hasQuant t.filter = false) (hp : Enf.pullGuard ctx m x true t = some t')
    (σ : Draft.Str S.voc) (w : (S.voc.𝕍 → S.voc.𝔻)) (i : ℕ) (hs : TS (S := S) N t' σ w i) : TS N t σ w i := by
  rw [Enf.pullGuard] at hp
  simp only [Option.map_eq_some_iff] at hp
  obtain ⟨t1, h1, rfl⟩ := hp
  have hr1 : Enf.tryPullingGuard m x true t false = some t1 ∨
      Enf.tryPullingGuard m x true t true = some t1 := by
    cases hr : Enf.tryPullingGuard m x true t false with
    | none =>
      rw [hr] at h1
      by_cases ha : ctx.allowTable = true
      · simp only [ha, if_true] at h1; exact .inr h1
      · simp [ha] at h1
    | some r => rw [hr] at h1; cases h1; exact .inl rfl
  have hk : TOk (S := S) N t1 := by
    rcases hr1 with hr | hr
    · exact (tryPull_ok hN h hq hr).1
    · exact (tryPull_ok hN h hq hr).1
  have hs1 := dedup_rev hN hk σ w i hs
  rcases hr1 with hr | hr
  · exact tryPull_rev hN h hq hr σ w i hs1
  · exact tryPull_rev hN h hq hr σ w i hs1

/-- Where the trigger of a fold of `quantStep` holds, so does the first one. -/
theorem quantFold_rev {ctx : Enf.Ctx} {m : Enf.LetMap} : ∀ (vars : List Efc.TVar) {t0 t' : Enf.Trigger},
    TOk (S := S) N t0 → vars.foldr (Enf.quantStep ctx m true) (some t0) = some t' →
      ∀ (σ : Draft.Str S.voc) w i, TS N t' σ w i → TS N t0 σ w i
  | [], t0, t', h, hf, σ, w, i, hs => by cases hf; exact hs
  | x :: xs, t0, t', h, hf, σ, w, i, hs => by
    simp only [List.foldr_cons, Enf.quantStep, Option.bind_eq_some_iff] at hf
    obtain ⟨t1, h1, hs'⟩ := hf
    have k1 := quantFold_ok hN xs h h1
    split at hs'
    · cases hs'
    · rename_i hq
      simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hq
      exact quantFold_rev xs h h1 σ w i (pullGuard_rev hN k1.1 hq.1 hs' σ w i hs)
end rev

/-- The trigger of a plain trigger formula with a meaning is plain and has a meaning. -/
theorem tok_of_trig {t : Enf.Trigger} (hp : (EF.triggerFormula t).plain = true)
    (htr : Tr (S := S) N (EF.triggerFormula t)) : TOk (S := S) N t := by
  by_cases hg : t.guards = []
  · rw [triggerFormula_nil hg] at hp htr
    exact ⟨fun l hl => by rw [hg] at hl; simp at hl, hp, htr⟩
  · rw [triggerFormula_cons hg] at hp htr
    have hl := ok_and_inv (S := S) (N := N) (s := .N) (u := ()) ⟨hp, htr⟩
    have hG := hl _ (.head _)
    have hF := hl _ (.tail _ (.head _))
    have hor := ok_or_inv (S := S) (N := N) (s := .N) (u := ()) hG
    refine ⟨fun l hl' g hg' => ?_, hF⟩
    exact ok_and_inv (S := S) (N := N) (s := .N) (u := ()) (hor _ (List.mem_map.2 ⟨l, hl', rfl⟩)) g hg'

/-- A trigger that keeps the old one's meaning keeps the correspondence. -/
theorem corr_keeps {P : Draft.Str S.voc → Prop} {m : Enf.LetMap} {c : Logic.LClause S.voc} {cl : Enf.Clause}
    {e : Enf.Effect} {t' : Enf.Trigger} (hc : Corr P N ctx m c cl e)
    (hk : TOk (S := S) N cl.trigger → Keeps (S := S) N cl.trigger t') :
    Corr P N ctx m c { cl with trigger := t' } e := by
  obtain ⟨hp, heff, hfix, τ, hτ, hfv, hmon⟩ := hc
  have htok := tok_of_trig hp ⟨τ, hτ⟩
  obtain ⟨tok', tv', ts'⟩ := hk htok
  obtain ⟨⟨hp', τ', hτ'⟩, s', v'⟩ := trig_ok (S := S) (N := N) tok'
  obtain ⟨-, s0, v0⟩ := trig_ok (S := S) (N := N) htok
  refine ⟨hp', heff, hfix, τ', hτ', ?_, fun σ hP w i hs => ?_⟩
  · rw [← TV_of hτ', v']; refine tv'.trans ?_; rw [← v0, TV_of hτ]; exact hfv
  · have := (s0 σ w i).1 ((T_of hτ).2 (hmon σ hP w i hs))
    exact (T_of hτ').1 ((s' σ w i).2 (ts' σ w i this))

theorem mapM_forall₂ {α β : Type} {f : α → Option β} : ∀ {xs : List α} {ys : List β}, xs.mapM f = some ys →
    List.Forall₂ (fun x y => f x = some y) xs ys
  | [], ys, h => by simp only [List.mapM_nil, pure, Option.some.injEq] at h; subst h; exact .nil
  | x :: xs, ys, h => by
    simp only [List.mapM_cons, Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.some.injEq] at h
    obtain ⟨y, hy, ys', hys', rfl⟩ := h
    exact .cons hy (mapM_forall₂ hys')

theorem guardOwn_ok (hN : DomOk N) {ctx : Enf.Ctx} {m : Enf.LetMap} (x : Efc.TVar) {t : Enf.Trigger} (h : TOk (S := S) N t) :
    Keeps (S := S) N t (Enf.guardOwn ctx m true x t) := by
  unfold Enf.guardOwn
  split
  · cases hq : Enf.quantStep ctx m true x (some t) with
    | none => exact Keeps.refl h
    | some t' => exact quantFold_ok hN [x] h hq
  · exact Keeps.refl h

/-- Pulling the guards of the variables of the effects, and of the quantifier's, keeps the clauses covered. -/
theorem covers_quantCls (hN : DomOk N) {P : Draft.Str S.voc → Prop} {ctx : Enf.Ctx} {m : Enf.LetMap} {x : Efc.TVar}
    {C : Set (Logic.LClause S.voc)} {cs cs' : List Enf.Clause} (hcov : Covers P N ctx m C cs)
    (hq : Enf.quantCls ctx m true x cs = some cs') : Covers P N ctx m C cs' := by
  have R := mapM_forall₂ hq
  intro c hc
  obtain ⟨cl, hcl, e, he, hcorr⟩ := hcov c hc
  obtain ⟨cl', hcl', hf⟩ := forall₂_right R cl hcl
  split at hf
  · rename_i vars _
    simp only [Option.map_eq_some_iff] at hf
    obtain ⟨t', ht', rfl⟩ := hf
    exact ⟨_, hcl', e, he, corr_keeps hcorr fun htok =>
      have k := quantFold_ok hN vars htok ht'
      k.trans (guardOwn_ok hN x k.1)⟩
  · cases hf

end EnfflashVerified
