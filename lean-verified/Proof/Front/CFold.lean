/-
  **Constant folding keeps the meaning** (`cfold_sem`): the verified mode's simplification
  (`Efc.cfold`, before `unrollLet`) folds the lets whose bodies are `⊥` (no events) or a
  parameterless `⊤` (the empty tuple at every point) into their uses, and `⊤`/`⊥` through the
  connectives and the operators where the value follows. On every structure where the lets to come
  have no events, the folded formula means the formula, with fewer free variables. A let's body
  has only parameters free (`F.vsimpOk`), so a body with fewer free variables has the same events.
-/
import Proof.Front.Unroll

namespace EnfflashVerified.Front
open Paper Efc

variable {V : Type} {S : EnfflashCore.Sem V}

section CR
variable {Voc : Vocabulary}

/-- `φ'` means `φ` on the structures where `C` holds, with fewer free variables. -/
def CR (C : Str Voc.toSignature → Prop) (φ φ' : UFormula Voc) : Prop :=
  φ'.fv ⊆ φ.fv ∧ ∀ σ, C σ → ∀ v i, φ'.sat σ v i ↔ φ.sat σ v i

variable {C C' : Str Voc.toSignature → Prop}

theorem cr_refl (φ : UFormula Voc) : CR C φ φ := ⟨fun _ h => h, fun _ _ _ _ => Iff.rfl⟩

theorem cr_mono {φ φ' : UFormula Voc} (h : CR C φ φ') (hC : ∀ σ, C' σ → C σ) : CR C' φ φ' :=
  ⟨h.1, fun σ hσ => h.2 σ (hC σ hσ)⟩

theorem cr_trans {φ φ' φ'' : UFormula Voc} (h : CR C φ φ') (h' : CR C φ' φ'') : CR C φ φ'' :=
  ⟨fun _ hy => h.1 (h'.1 hy), fun σ hσ v i => (h'.2 σ hσ v i).trans (h.2 σ hσ v i)⟩

theorem cr_neg {φ φ' : UFormula Voc} (h : CR C φ φ') : CR C (.neg φ) (.neg φ') :=
  ⟨h.1, fun σ hσ v i => by simp only [UFormula.sat]; exact not_congr (h.2 σ hσ v i)⟩

theorem cr_and {φ φ' ψ ψ' : UFormula Voc} (h : CR C φ φ') (h' : CR C ψ ψ') : CR C (.and φ ψ) (.and φ' ψ') :=
  ⟨Set.union_subset_union h.1 h'.1, fun σ hσ v i => by
    simp only [UFormula.sat]; exact and_congr (h.2 σ hσ v i) (h'.2 σ hσ v i)⟩

theorem cr_ex (x : Voc.𝕍) {φ φ' : UFormula Voc} (h : CR C φ φ') : CR C (.ex x φ) (.ex x φ') :=
  ⟨Set.diff_subset_diff_left h.1, fun σ hσ v i => by
    simp only [UFormula.sat]; exact exists_congr fun d => h.2 σ hσ _ i⟩

theorem cr_next (I : Paper.Interval) {φ φ' : UFormula Voc} (h : CR C φ φ') : CR C (.next I φ) (.next I φ') :=
  ⟨h.1, fun σ hσ v i => by simp only [UFormula.sat]; rw [h.2 σ hσ v]⟩

theorem cr_prev (I : Paper.Interval) {φ φ' : UFormula Voc} (h : CR C φ φ') : CR C (.prev I φ) (.prev I φ') :=
  ⟨h.1, fun σ hσ v i => by simp only [UFormula.sat]; rw [h.2 σ hσ v]⟩

theorem cr_since (I : Paper.Interval) {φ φ' ψ ψ' : UFormula Voc} (h : CR C φ φ') (h' : CR C ψ ψ') :
    CR C (.since I φ ψ) (.since I φ' ψ') :=
  ⟨Set.union_subset_union h.1 h'.1, fun σ hσ v i => by
    simp only [UFormula.sat]
    exact exists_congr fun j => and_congr Iff.rfl (and_congr Iff.rfl (and_congr (h'.2 σ hσ v j)
      (forall_congr' fun k => imp_congr_right fun _ => imp_congr_right fun _ => h.2 σ hσ v k)))⟩

theorem cr_until (I : Paper.Interval) {φ φ' ψ ψ' : UFormula Voc} (h : CR C φ φ') (h' : CR C ψ ψ') :
    CR C (.«until» I φ ψ) (.«until» I φ' ψ') :=
  ⟨Set.union_subset_union h.1 h'.1, fun σ hσ v i => by
    simp only [UFormula.sat]
    exact exists_congr fun j => and_congr Iff.rfl (and_congr Iff.rfl (and_congr (h'.2 σ hσ v j)
      (forall_congr' fun k => imp_congr_right fun _ => imp_congr_right fun _ => h.2 σ hσ v k)))⟩

/-- To `⊥`, where `φ` never holds. -/
theorem cr_bot {φ : UFormula Voc} (h : ∀ σ, C σ → ∀ v i, ¬ φ.sat σ v i) : CR C φ (.neg .top) :=
  ⟨fun _ h => by simp [UFormula.fv] at h, fun σ hσ v i => by
    simp only [UFormula.sat, not_true_eq_false, false_iff]; exact h σ hσ v i⟩

/-- To `⊤`, where `φ` always holds. -/
theorem cr_top {φ : UFormula Voc} (h : ∀ σ, C σ → ∀ v i, φ.sat σ v i) : CR C φ .top :=
  ⟨fun _ h => by simp [UFormula.fv] at h, fun σ hσ v i => by
    simp only [UFormula.sat, true_iff]; exact h σ hσ v i⟩

theorem cr_conjU : ∀ {φs φs' : List (UFormula Voc)}, List.Forall₂ (CR C) φs φs' → CR C (conjU φs) (conjU φs')
  | [], [], _ => cr_refl _
  | [_], [_], .cons h .nil => h
  | _ :: _ :: _, _ :: _ :: _, .cons h hs => cr_and h (cr_conjU hs)
  | [_], _ :: _ :: _, .cons _ h => by cases h
  | _ :: _ :: _, [_], .cons _ h => by cases h

theorem cr_disjU : ∀ {φs φs' : List (UFormula Voc)}, List.Forall₂ (CR C) φs φs' → CR C (disjU φs) (disjU φs')
  | [], [], _ => cr_refl _
  | [_], [_], .cons h .nil => h
  | _ :: _ :: _, _ :: _ :: _, .cons h hs => cr_neg (cr_and (cr_neg h) (cr_neg (cr_disjU hs)))
  | [_], _ :: _ :: _, .cons _ h => by cases h
  | _ :: _ :: _, [_], .cons _ h => by cases h

end CR

section Fold
variable {N : Names TVar V} {EN : Set String} {α : Type}

/-- `cfold`'s environment holds on `σ`: a let folded to `⊥` has no events, one folded to `⊤`
    the empty tuple at every point. -/
def CEnv (N : Names TVar V) (EN : Set String) (env : AMap Bool) (σ : Str S.voc.toSignature) : Prop :=
  ∀ r b, env.find r = some b → r ∈ EN ∧ (b = false → ∀ i, ∀ ev ∈ σ.D i, ev.e ≠ N.ev r) ∧
    (b = true → ∀ i, ∃ ev ∈ σ.D i, ev.e = N.ev r ∧ ev.args = [])

/-- The structures `cfold env` is read on, for a part with the lets `ls`. -/
abbrev CS (N : Names TVar V) (EN : Set String) (env : AMap Bool) (ls : List String) (σ : Str S.voc.toSignature) : Prop :=
  CEnv N EN env σ ∧ NoEv σ (evs N ls)

theorem cs_sub {env : AMap Bool} {ls ls' : List String} (h : ∀ n ∈ ls', n ∈ ls) :
    ∀ σ, CS (S := S) N EN env ls σ → CS N EN env ls' σ :=
  fun _ hσ => ⟨hσ.1, hσ.2.mono fun _ ⟨s, hs, he⟩ => ⟨s, h s hs, he⟩⟩

theorem constOf_ff {f : Form TVar Unit} : constOf f = some false ↔ f = .FF := by
  cases f <;> simp [constOf]

theorem constOf_tt {f : Form TVar Unit} : constOf f = some true ↔ f = .TT := by
  cases f <;> simp [constOf]

theorem formula_ff {g : G TVar} (hg : g.form = .FF) {φ : UFormula S.voc} (h : formula N g = some φ) :
    φ = .neg .top := by
  obtain ⟨f, u⟩ := g; change f = _ at hg; subst hg
  simp only [formula, form, Option.some.injEq, UFormula.bot] at h; exact h.symm

theorem formula_tt {g : G TVar} (hg : g.form = .TT) {φ : UFormula S.voc} (h : formula N g = some φ) :
    φ = .top := by
  obtain ⟨f, u⟩ := g; change f = _ at hg; subst hg
  simp only [formula, form, Option.some.injEq, UFormula.bot] at h; exact h.symm

/-- The result of `and`'s folding, read as the conjunction of its list. -/
theorem form_finAnd (s : Side) (l : List (G TVar)) :
    form (S := S) N (match l with | [] => .TT | [g] => g.form | gs => .and s gs) = conj N l := by
  match l with
  | [] => rfl
  | [g] => obtain ⟨f, u⟩ := g; rfl
  | _ :: _ :: _ => rfl

theorem form_finOr (s : Side) (l : List (G TVar)) :
    form (S := S) N (match l with | [] => .FF | [g] => g.form | gs => .or s gs) = disj N l := by
  match l with
  | [] => rfl
  | [g] => obtain ⟨f, u⟩ := g; rfl
  | _ :: _ :: _ => rfl

/-- Leaving out the `⊤`s of a list: their meanings are `⊤`. -/
theorem filter_tt : ∀ {fs : List (G TVar)} {φs : List (UFormula S.voc)},
    List.Forall₂ (fun f φ => formula N f = some φ) fs φs →
    ∃ φs', List.Forall₂ (fun f φ => formula N f = some φ) (fs.filter fun g => constOf g.form != some true) φs' ∧
      (∀ φ ∈ φs', φ ∈ φs) ∧ (∀ φ ∈ φs, φ ∈ φs' ∨ φ = .top)
  | [], [], .nil => ⟨[], .nil, by simp, by simp⟩
  | f :: fs, φ :: φs, .cons hf h => by
    obtain ⟨φs', h', h1, h2⟩ := filter_tt h
    by_cases ht : constOf f.form = some true
    · have hφ := formula_tt (constOf_tt.1 ht) hf
      refine ⟨φs', ?_, fun ψ hψ => .tail _ (h1 ψ hψ), ?_⟩
      · simp only [List.filter_cons, ht, bne_self_eq_false, Bool.false_eq_true, if_false]; exact h'
      · intro ψ hψ; rcases List.mem_cons.1 hψ with rfl | hψ
        · exact .inr hφ
        · exact h2 ψ hψ
    · refine ⟨φ :: φs', ?_, ?_, ?_⟩
      · have : (constOf f.form != some true) = true := by simpa using ht
        simp only [List.filter_cons, this, if_true]; exact .cons hf h'
      · intro ψ hψ; rcases List.mem_cons.1 hψ with rfl | hψ
        · exact .head _
        · exact .tail _ (h1 ψ hψ)
      · intro ψ hψ; rcases List.mem_cons.1 hψ with rfl | hψ
        · exact .inl (.head _)
        · exact (h2 ψ hψ).imp (.tail _) id

/-- Leaving out the `⊥`s of a list: their meanings are `⊥`. -/
theorem filter_ff : ∀ {fs : List (G TVar)} {φs : List (UFormula S.voc)},
    List.Forall₂ (fun f φ => formula N f = some φ) fs φs →
    ∃ φs', List.Forall₂ (fun f φ => formula N f = some φ) (fs.filter fun g => constOf g.form != some false) φs' ∧
      (∀ φ ∈ φs', φ ∈ φs) ∧ (∀ φ ∈ φs, φ ∈ φs' ∨ φ = .neg .top)
  | [], [], .nil => ⟨[], .nil, by simp, by simp⟩
  | f :: fs, φ :: φs, .cons hf h => by
    obtain ⟨φs', h', h1, h2⟩ := filter_ff h
    by_cases ht : constOf f.form = some false
    · have hφ := formula_ff (constOf_ff.1 ht) hf
      refine ⟨φs', ?_, fun ψ hψ => .tail _ (h1 ψ hψ), ?_⟩
      · simp only [List.filter_cons, ht, bne_self_eq_false, Bool.false_eq_true, if_false]; exact h'
      · intro ψ hψ; rcases List.mem_cons.1 hψ with rfl | hψ
        · exact .inr hφ
        · exact h2 ψ hψ
    · refine ⟨φ :: φs', ?_, ?_, ?_⟩
      · have : (constOf f.form != some false) = true := by simpa using ht
        simp only [List.filter_cons, this, if_true]; exact .cons hf h'
      · intro ψ hψ; rcases List.mem_cons.1 hψ with rfl | hψ
        · exact .head _
        · exact .tail _ (h1 ψ hψ)
      · intro ψ hψ; rcases List.mem_cons.1 hψ with rfl | hψ
        · exact .inl (.head _)
        · exact (h2 ψ hψ).imp (.tail _) id

/-- A list with a `⊥` (`⊤`) has `⊥` (`⊤`) among its meanings. -/
theorem any_const {b : Bool} : ∀ {fs : List (G TVar)} {φs : List (UFormula S.voc)},
    List.Forall₂ (fun f φ => formula N f = some φ) fs φs →
    fs.any (fun g => constOf g.form == some b) = true → (if b then .top else .neg .top) ∈ φs
  | [], [], .nil, h => by simp at h
  | f :: fs, φ :: φs, .cons hf hr, h => by
    simp only [List.any_cons, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with h | h
    · cases b
      · rw [formula_ff (constOf_ff.1 h) hf]; exact .head _
      · rw [formula_tt (constOf_tt.1 h) hf]; exact .head _
    · exact .tail _ (any_const hr h)

theorem cr_conj_drop {φs φs' : List (UFormula S.voc)} {C : Str S.voc.toSignature → Prop}
    (h1 : ∀ φ ∈ φs', φ ∈ φs) (h2 : ∀ φ ∈ φs, φ ∈ φs' ∨ φ = .top) : CR C (conjU φs) (conjU φs') := by
  refine ⟨fun y hy => ?_, fun σ _ v i => ?_⟩
  · rw [fv_conjU] at hy ⊢; obtain ⟨φ, hφ, hy⟩ := hy; exact ⟨φ, h1 φ hφ, hy⟩
  · rw [conjU_sat, conjU_sat]
    refine ⟨fun h φ hφ => ?_, fun h φ hφ => h φ (h1 φ hφ)⟩
    rcases h2 φ hφ with h' | rfl
    · exact h φ h'
    · trivial

theorem cr_disj_drop {φs φs' : List (UFormula S.voc)} {C : Str S.voc.toSignature → Prop}
    (h1 : ∀ φ ∈ φs', φ ∈ φs) (h2 : ∀ φ ∈ φs, φ ∈ φs' ∨ φ = .neg .top) : CR C (disjU φs) (disjU φs') := by
  refine ⟨fun y hy => ?_, fun σ _ v i => ?_⟩
  · rw [fv_disjU] at hy ⊢; obtain ⟨φ, hφ, hy⟩ := hy; exact ⟨φ, h1 φ hφ, hy⟩
  · rw [disjU_sat, disjU_sat]
    refine ⟨fun ⟨φ, hφ, hs⟩ => ⟨φ, h1 φ hφ, hs⟩, fun ⟨φ, hφ, hs⟩ => ?_⟩
    rcases h2 φ hφ with h' | rfl
    · exact ⟨φ, h', hs⟩
    · simp [UFormula.sat] at hs

theorem find_set (m : AMap α) (k n : String) (a : α) :
    (m.set k a).find n = if n = k then some a else m.find n := by
  by_cases h : n = k
  · subst h; simp [AMap.set, AMap.find]
  · rw [if_neg h]
    simp only [AMap.set, AMap.find, List.find?_cons]
    have h' : ((k, a).1 == n) = false := by simp [Ne.symm h]
    rw [h']
    simp only [Bool.false_eq_true, if_false]
    congr 1
    induction m with
    | nil => rfl
    | cons p m ih =>
      simp only [List.filter_cons]
      by_cases hp : p.1 = k
      · have : (p.1 != k) = false := by simp [hp]
        rw [this]; simp only [Bool.false_eq_true, if_false, ih, List.find?_cons]
        have : (p.1 == n) = false := by simp [hp, Ne.symm h]
        rw [this]
      · have : (p.1 != k) = true := by simp [hp]
        rw [this]; simp only [if_true, List.find?_cons, ih]

theorem find_filter (m : AMap α) (k n : String) :
    AMap.find (m.filter (·.1 != k)) n = if n = k then none else m.find n := by
  induction m with
  | nil => simp [AMap.find]
  | cons p m ih =>
    simp only [AMap.find] at ih ⊢
    by_cases hp : p.1 = k
    · have : (p.1 != k) = false := by simp [hp]
      simp only [List.filter_cons, this, Bool.false_eq_true, if_false, ih]
      by_cases hn : n = k
      · simp [hn]
      · simp only [hn, if_false, List.find?_cons]
        have : (p.1 == n) = false := by simp [hp]; exact fun e => hn e.symm
        rw [this]
    · have : (p.1 != k) = true := by simp [hp]
      simp only [List.filter_cons, this, if_true, List.find?_cons]
      by_cases hpn : p.1 = n
      · subst hpn; simp [hp]
      · have : (p.1 == n) = false := by simp [hpn]
        rw [this]; simp only [Bool.false_eq_true]; exact ih

/-- How the environment of a let's scope (`env'`) comes from the outer one: a folded let `r`
    whose body `G'` never holds, or always holds with no parameters. -/
def EnvStep (N : Names TVar V) (env env' : AMap Bool) (r : String) (G' : UFormula S.voc) (xs : List Aeneas.Std.U32) : Prop :=
  ∀ r' b, env'.find r' = some b → (r' ≠ r ∧ env.find r' = some b) ∨
    (r' = r ∧ (b = false → ∀ σ v i, ¬ G'.sat σ v i) ∧
      (b = true → xs = [] ∧ S.voc.ι (N.ev r) = 0 ∧ ∀ σ v i, G'.sat σ v i))

theorem envStep_cfold (env : AMap Bool) (r : String) {g' : G TVar} {G' : UFormula S.voc}
    (hg' : formula N g' = some G') {vs : List (TVar × Option Efc.Ty)} (har : S.voc.ι (N.ev r) = vs.length) :
    EnvStep N env (cfoldEnv env r g'.form vs) r G' (vs.map fun p => N.var p.1) := by
  intro r' b hf
  have hfil : ∀ {b}, AMap.find (env.filter (·.1 != r)) r' = some b → r' ≠ r ∧ env.find r' = some b := by
    intro b h; rw [find_filter] at h
    split at h
    · cases h
    · exact ⟨by assumption, h⟩
  have hset : ∀ {b0 b}, (env.set r b0).find r' = some b → (r' ≠ r ∧ env.find r' = some b) ∨ (r' = r ∧ b = b0) := by
    intro b0 b h; rw [find_set] at h
    split at h
    · exact .inr ⟨by assumption, (Option.some.inj h).symm⟩
    · exact .inl ⟨by assumption, h⟩
  revert hf
  simp only [cfoldEnv]
  cases hc : constOf g'.form with
  | none => intro hf; exact .inl (hfil hf)
  | some c =>
    cases c with
    | false =>
      intro hf
      rcases hset hf with h | ⟨rfl, rfl⟩
      · exact .inl h
      · refine .inr ⟨rfl, (fun _ σ v i => ?_), (fun h => by cases h)⟩
        rw [formula_ff (constOf_ff.1 hc) hg']; simp [UFormula.sat]
    | true =>
      simp only
      split
      · rename_i hv
        intro hf
        rcases hset hf with h | ⟨rfl, rfl⟩
        · exact .inl h
        · have hv' : vs = [] := List.isEmpty_iff.1 hv
          subst hv'
          refine .inr ⟨rfl, (fun h => by cases h), fun _ => ⟨rfl, by simpa using har, fun σ v i => ?_⟩⟩
          rw [formula_tt (constOf_tt.1 hc) hg']; trivial
      · intro hf; exact .inl (hfil hf)

theorem covers_of_map {Voc : Vocabulary} {v : Val Voc} {xs : List Voc.𝕍} {ds : List Voc.𝔻}
    (h : xs.map v = ds.map some) : ∀ y ∈ xs, (v y).isSome := by
  intro y hy
  have : v y ∈ ds.map some := h ▸ List.mem_map_of_mem hy
  obtain ⟨d, -, hd⟩ := List.mem_map.1 this
  rw [← hd]; rfl

/-- **A folded let**: the body `G'` has the events of `G` (its free variables are parameters), and
    the scope is read with the environment `env'`. -/
theorem cr_flet (hEN : EvInj N EN) {env env' : AMap Bool} {r : String} {lg lh : List String}
    {xs : List Aeneas.Std.U32} {G G' H H' : UFormula S.voc}
    (hrE : r ∈ EN) (hlhE : ∀ n ∈ lh, n ∈ EN) (hrh : r ∉ lh) (hGx : ∀ y ∈ G.fv, y ∈ xs)
    (iG : CR (CS N EN env lg) G G') (hstep : EnvStep N env env' r G' xs) (iH : CR (CS N EN env' lh) H H') :
    CR (CS N EN env (r :: (lg ++ lh))) (.letin (N.ev r) xs G H) (.letin (N.ev r) xs G' H') := by
  refine ⟨iH.1, fun σ hσ v i => ?_⟩
  simp only [UFormula.sat]
  have hσg : CS N EN env lg σ := cs_sub (fun n hn => .tail _ (List.mem_append_left _ hn)) σ hσ
  have heq : σ.extend (N.ev r) xs G.fv (fun v' j => G.sat σ v' j) =
      σ.extend (N.ev r) xs G'.fv (fun v' j => G'.sat σ v' j) := by
    simp only [Str.extend, Str.mk.injEq, true_and]
    funext j; ext ev
    simp only [Set.mem_union, Set.mem_setOf_eq]
    refine or_congr_right (and_congr_right fun _ => exists_congr fun v' => ?_)
    constructor
    · rintro ⟨-, hm, hs⟩
      have hc := covers_of_map hm
      exact ⟨fun y hy => hc y (hGx y (iG.1 hy)), hm, (iG.2 σ hσg v' j).2 hs⟩
    · rintro ⟨-, hm, hs⟩
      have hc := covers_of_map hm
      exact ⟨fun y hy => hc y (hGx y hy), hm, (iG.2 σ hσg v' j).1 hs⟩
  rw [heq]
  refine iH.2 _ ⟨fun r' b hf => ?_, fun j ev hev he => ?_⟩ v i
  · rcases hstep r' b hf with ⟨hne, hf'⟩ | ⟨rfl, hb0, hb1⟩
    · obtain ⟨hr'E, h0, h1⟩ := hσ.1 r' b hf'
      refine ⟨hr'E, fun hb j ev hev => ?_, fun hb j => ?_⟩
      · rcases hev with hev | ⟨he, -⟩
        · exact h0 hb j ev hev
        · rw [he]; exact fun e => hne (hEN _ hrE _ hr'E e).symm
      · obtain ⟨ev, hev, he⟩ := h1 hb j; exact ⟨ev, .inl hev, he⟩
    · have hnoR : ∀ j, ∀ ev ∈ σ.D j, ev.e ≠ N.ev r' := fun j ev hev he =>
        hσ.2 j ev hev ⟨r', .head _, he.symm⟩
      refine ⟨hrE, fun hb j ev hev => ?_, fun hb j => ?_⟩
      · rcases hev with hev | ⟨-, v', -, -, hs⟩
        · exact hnoR j ev hev
        · exact absurd hs (hb0 hb σ v' j)
      · obtain ⟨hx0, hι, hs⟩ := hb1 hb
        refine ⟨⟨N.ev r', [], by simpa using hι.symm⟩, .inr ⟨rfl, fun _ => none, fun y hy => ?_, ?_, hs σ _ j⟩, rfl, rfl⟩
        · exact absurd (hGx y (iG.1 hy)) (by rw [hx0]; simp)
        · rw [hx0]; rfl
  · rcases hev with hev | ⟨he', -⟩
    · exact hσ.2 j ev hev (by obtain ⟨s, hs, e⟩ := he; exact ⟨s, .tail _ (List.mem_append_right _ hs), e⟩)
    · obtain ⟨s, hs, e⟩ := he
      rw [he'] at e
      exact hrh ((hEN _ (hlhE s hs) _ hrE e) ▸ hs)

end Fold

section Main
variable {N : Names TVar V} {EN : Set String}

/-- What the induction needs of a part with the names `fn`, the lets `ln` and the lets' arities
    `la`. -/
structure CH (N : Names TVar V) (EN : Set String) (fn ln : List String) (la : List (String × Nat)) : Prop where
  hfn : ∀ n ∈ fn, n ∈ EN
  hln : ∀ n ∈ ln, n ∈ EN
  hnd : ln.Nodup
  har : ∀ p ∈ la, S.voc.ι (N.ev p.1) = p.2

theorem CH.sub {fn ln fn' ln' : List String} {la la' : List (String × Nat)} (h : CH (S := S) N EN fn ln la)
    (hfn : ∀ n ∈ fn', n ∈ fn) (hln : ln'.Sublist ln) (hla : ∀ p ∈ la', p ∈ la) : CH (S := S) N EN fn' ln' la' :=
  ⟨fun n hn => h.hfn n (hfn n hn), fun n hn => h.hln n (hln.subset hn), h.hnd.sublist hln,
    fun p hp => h.har p (hla p hp)⟩

theorem CH.left {fn fn' ln ln' : List String} {la la' : List (String × Nat)}
    (h : CH (S := S) N EN (fn ++ fn') (ln ++ ln') (la ++ la')) : CH (S := S) N EN fn ln la :=
  h.sub (fun _ hn => List.mem_append_left _ hn) (List.sublist_append_left _ _) (fun _ hp => List.mem_append_left _ hp)

theorem CH.right {fn fn' ln ln' : List String} {la la' : List (String × Nat)}
    (h : CH (S := S) N EN (fn ++ fn') (ln ++ ln') (la ++ la')) : CH (S := S) N EN fn' ln' la' :=
  h.sub (fun _ hn => List.mem_append_right _ hn) (List.sublist_append_right _ _) (fun _ hp => List.mem_append_right _ hp)

theorem crs {env : AMap Bool} {l l' : List String} {φ φ' : UFormula S.voc} (h : CR (CS N EN env l) φ φ')
    (hl : ∀ n ∈ l, n ∈ l') : CR (CS N EN env l') φ φ' := cr_mono h (cs_sub hl)

variable (hid : ∀ x y : TVar, x.1 = y.1 → N.var x = N.var y) (hEN : EvInj N EN)
include hid hEN

mutual
/-- **Constant folding keeps the meaning** of a part, where the environment holds and its lets
    have no events. -/
theorem cf_form : ∀ (f : Form TVar Unit) (u : Unit) (env : AMap Bool) {φ : UFormula S.voc},
    CH (S := S) N EN (formNames f) (Form.letNames f) (Form.letArs f) → F.vsimpOk (.mk f u) = true →
    form N f = some φ →
    ∃ φ', form N (cfoldForm env f) = some φ' ∧ CR (CS N EN env (Form.letNames f)) φ φ'
  | .TT, _, _, φ, _, _, hφ => ⟨φ, hφ, cr_refl φ⟩
  | .FF, _, _, φ, _, _, hφ => ⟨φ, hφ, cr_refl φ⟩
  | .eqConst .., _, _, φ, _, _, hφ => ⟨φ, hφ, cr_refl φ⟩
  | .pred' .., _, _, φ, _, _, hφ => ⟨φ, hφ, cr_refl φ⟩
  | .flet' .., _, _, φ, _, _, hφ => ⟨φ, hφ, cr_refl φ⟩
  | .agg .., _, _, φ, _, _, hφ => ⟨φ, hφ, cr_refl φ⟩
  | .top .., _, _, φ, _, _, hφ => ⟨φ, hφ, cr_refl φ⟩
  | .pred r ts, _, env, φ, _, _, hφ => by
    simp only [form, Option.some.injEq] at hφ; subst hφ
    simp only [cfoldForm]
    cases hf : env.find r with
    | none => exact ⟨_, rfl, cr_refl _⟩
    | some b =>
      cases b with
      | false =>
        refine ⟨_, rfl, cr_bot fun σ hσ v i hs => ?_⟩
        obtain ⟨-, h0, -⟩ := hσ.1 r false hf
        obtain ⟨ds, -, ev, hev, he, -⟩ := hs
        exact h0 rfl i ev hev he
      | true =>
        simp only
        split
        · rename_i hts
          have : ts = [] := List.isEmpty_iff.1 hts
          subst this
          refine ⟨_, rfl, cr_top fun σ hσ v i => ?_⟩
          obtain ⟨-, -, h1⟩ := hσ.1 r true hf
          obtain ⟨ev, hev, he, ha⟩ := h1 rfl i
          exact ⟨[], rfl, ev, hev, he, ha⟩
        · exact ⟨_, rfl, cr_refl _⟩
  | .flet r e vs (.mk g gu) (.mk h hu), _, env, φ, hc, hv, hφ => by
    simp only [form, Option.bind_eq_bind] at hφ
    obtain ⟨G, hG, hφ⟩ := bsome hφ
    obtain ⟨H, hH, hφ⟩ := bsome hφ
    simp only [Option.some.injEq] at hφ; subst hφ
    simp only [F.vsimpOk, Bool.and_eq_true] at hv
    obtain ⟨⟨hsub, hvg⟩, hvh⟩ := hv
    simp only [formNames, Form.letNames, Form.letArs] at hc
    have hc' : CH (S := S) N EN (fNames (.mk g gu) ++ fNames (.mk h hu)) (F.letNames (.mk g gu) ++ F.letNames (.mk h hu))
        (F.letArs (.mk g gu) ++ F.letArs (.mk h hu)) :=
      hc.sub (fun n hn => .tail _ hn) (List.sublist_cons_self _ _) (fun p hp => .tail _ hp)
    obtain ⟨G', hG', iG⟩ := cf_formula (.mk g gu) env hc'.left hvg hG
    obtain ⟨H', hH', iH⟩ := cf_formula (.mk h hu) (cfoldEnv env r (cfold env (.mk g gu)).form vs) hc'.right hvh hH
    refine ⟨_, by simp only [cfoldForm, form, hG', hH']; rfl, ?_⟩
    have hnd := hc.hnd
    rw [List.nodup_cons] at hnd
    exact cr_flet hEN (hc.hln r (.head _)) (fun n hn => hc.hln n (.tail _ (List.mem_append_right _ hn)))
      (fun hm => hnd.1 (List.mem_append_right _ hm))
      (fun y hy => by
        obtain ⟨x, hx, rfl⟩ := formula_efv (N := N) hid (.mk g gu) hG y hy
        simp only [isSub, List.all_eq_true, List.contains_iff_mem] at hsub
        obtain ⟨p, hp, rfl⟩ := List.mem_map.1 (hsub x hx)
        exact List.mem_map_of_mem hp)
      iG (envStep_cfold env r hG' (hc.har (r, vs.length) (.head _))) iH
  | .neg g, _, env, φ, hc, hv, hφ => by
    simp only [form, Option.bind_eq_bind] at hφ
    obtain ⟨G, hG, hφ⟩ := bsome hφ
    simp only [Option.some.injEq] at hφ; subst hφ
    obtain ⟨G', hG', iG⟩ := cf_formula g env hc hv hG
    cases hk : constOf (cfold env g).form with
    | none => exact ⟨_, by simp only [cfoldForm, hk, form, hG']; rfl, cr_neg iG⟩
    | some b =>
      cases b with
      | false =>
        have := formula_ff (constOf_ff.1 hk) hG'; subst this
        refine ⟨_, by simp only [cfoldForm, hk, ofConst]; rfl, cr_top fun σ hσ v i => ?_⟩
        simp only [UFormula.sat]; rw [← iG.2 σ hσ v i]; simp [UFormula.sat]
      | true =>
        have := formula_tt (constOf_tt.1 hk) hG'; subst this
        refine ⟨_, by simp only [cfoldForm, hk, ofConst]; rfl, cr_bot fun σ hσ v i => ?_⟩
        simp only [UFormula.sat]; rw [← iG.2 σ hσ v i]; simp [UFormula.sat]
  | .and sd fs, _, env, φ, hc, hv, hφ => by
    simp only [form] at hφ
    obtain ⟨φs, hφs, rfl⟩ := conj_some (N := N) (S := S) hφ
    obtain ⟨φs', hφs', iφ⟩ := cf_list fs env hc hv hφs
    simp only [cfoldForm]
    split
    · rename_i hany
      have hbot := any_const (b := false) hφs' hany
      refine ⟨_, rfl, cr_bot fun σ hσ v i hs => ?_⟩
      have := ((cr_conjU iφ).2 σ hσ v i).2 hs
      rw [conjU_sat] at this
      simpa [UFormula.sat] using this _ hbot
    · obtain ⟨φs'', h'', h1, h2⟩ := filter_tt hφs'
      refine ⟨conjU φs'', ?_, cr_trans (cr_conjU iφ) (cr_conj_drop h1 h2)⟩
      have hcj := conj_of (N := N) (S := S) h''
      generalize List.filter (fun g => constOf g.form != some true) (cfoldList env fs) = l at hcj ⊢
      rcases l with _ | ⟨⟨g, gu⟩, _ | ⟨g2, gs⟩⟩ <;> exact hcj
  | .or sd fs, _, env, φ, hc, hv, hφ => by
    simp only [form] at hφ
    obtain ⟨φs, hφs, rfl⟩ := disj_some (N := N) (S := S) hφ
    obtain ⟨φs', hφs', iφ⟩ := cf_list fs env hc hv hφs
    simp only [cfoldForm]
    split
    · rename_i hany
      have htop := any_const (b := true) hφs' hany
      refine ⟨_, rfl, cr_top fun σ hσ v i => ?_⟩
      exact ((cr_disjU iφ).2 σ hσ v i).1 ((disjU_sat _ σ v i).2 ⟨_, htop, trivial⟩)
    · obtain ⟨φs'', h'', h1, h2⟩ := filter_ff hφs'
      refine ⟨disjU φs'', ?_, cr_trans (cr_disjU iφ) (cr_disj_drop h1 h2)⟩
      have hcj := disj_of (N := N) (S := S) h''
      generalize List.filter (fun g => constOf g.form != some false) (cfoldList env fs) = l at hcj ⊢
      rcases l with _ | ⟨⟨g, gu⟩, _ | ⟨g2, gs⟩⟩ <;> exact hcj
  | .exists x g, _, env, φ, hc, hv, hφ => by
    simp only [form, Option.bind_eq_bind] at hφ
    obtain ⟨G, hG, hφ⟩ := bsome hφ
    simp only [Option.some.injEq] at hφ; subst hφ
    obtain ⟨G', hG', iG⟩ := cf_formula g env hc hv hG
    simp only [cfoldForm]
    split
    · rename_i hk
      have := formula_ff (constOf_ff.1 (by simpa using hk)) hG'; subst this
      refine ⟨_, rfl, cr_bot fun σ hσ v i hs => ?_⟩
      obtain ⟨d, hd⟩ := hs
      have := (iG.2 σ hσ _ i).2 hd; simp [UFormula.sat] at this
    · exact ⟨_, by simp only [form, hG']; rfl, cr_ex _ iG⟩
  | .forall x g, _, env, φ, hc, hv, hφ => by
    simp only [form, Option.bind_eq_bind] at hφ
    obtain ⟨G, hG, hφ⟩ := bsome hφ
    simp only [Option.some.injEq] at hφ; subst hφ
    obtain ⟨G', hG', iG⟩ := cf_formula g env hc hv hG
    simp only [cfoldForm]
    split
    · rename_i hk
      have := formula_tt (constOf_tt.1 (by simpa using hk)) hG'; subst this
      refine ⟨_, rfl, cr_top fun σ hσ v i => ?_⟩
      simp only [UFormula.all, UFormula.sat, not_exists, not_not]
      intro d; exact (iG.2 σ hσ _ i).1 trivial
    · exact ⟨_, by simp only [form, hG']; rfl, cr_neg (cr_ex _ (cr_neg iG))⟩
  | .imp sd g h, _, env, φ, hc, hv, hφ => by
    simp only [form, Option.bind_eq_bind] at hφ
    obtain ⟨G, hG, hφ⟩ := bsome hφ
    obtain ⟨H, hH, hφ⟩ := bsome hφ
    simp only [Option.some.injEq] at hφ; subst hφ
    simp only [F.vsimpOk, Bool.and_eq_true] at hv
    obtain ⟨G', hG', iG⟩ := cf_formula g env hc.left hv.1 hG
    obtain ⟨H', hH', iH⟩ := cf_formula h env hc.right hv.2 hH
    exact ⟨_, by simp only [cfoldForm, form, hG', hH']; rfl,
      cr_neg (cr_and (crs iG fun n hn => List.mem_append_left _ hn) (cr_neg (crs iH fun n hn => List.mem_append_right _ hn)))⟩
  | .prev itv g, _, env, φ, hc, hv, hφ => by
    simp only [form, Option.bind_eq_bind] at hφ
    obtain ⟨I, hI, hφ⟩ := bsome hφ
    obtain ⟨G, hG, hφ⟩ := bsome hφ
    simp only [Option.some.injEq] at hφ; subst hφ
    obtain ⟨G', hG', iG⟩ := cf_formula g env hc hv hG
    exact ⟨_, by simp only [cfoldForm, form, hI, hG']; rfl, cr_prev I iG⟩
  | .next itv g, _, env, φ, hc, hv, hφ => by
    simp only [form, Option.bind_eq_bind] at hφ
    obtain ⟨I, hI, hφ⟩ := bsome hφ
    obtain ⟨G, hG, hφ⟩ := bsome hφ
    simp only [Option.some.injEq] at hφ; subst hφ
    obtain ⟨G', hG', iG⟩ := cf_formula g env hc hv hG
    exact ⟨_, by simp only [cfoldForm, form, hI, hG']; rfl, cr_next I iG⟩
  | .once itv g, _, env, φ, hc, hv, hφ => by
    simp only [form, Option.bind_eq_bind] at hφ
    obtain ⟨I, hI, hφ⟩ := bsome hφ
    obtain ⟨G, hG, hφ⟩ := bsome hφ
    simp only [Option.some.injEq] at hφ; subst hφ
    obtain ⟨G', hG', iG⟩ := cf_formula g env hc hv hG
    simp only [cfoldForm]
    split
    · rename_i hk
      have := formula_ff (constOf_ff.1 (by simpa using hk)) hG'; subst this
      refine ⟨_, rfl, cr_bot fun σ hσ v i hs => ?_⟩
      obtain ⟨j, -, -, hj, -⟩ := hs
      have := (iG.2 σ hσ v j).2 hj; simp [UFormula.sat] at this
    · exact ⟨_, by simp only [form, hI, hG']; rfl, cr_since I (cr_refl _) iG⟩
  | .eventually itv g, _, env, φ, hc, hv, hφ => by
    simp only [form, Option.bind_eq_bind] at hφ
    obtain ⟨I, hI, hφ⟩ := bsome hφ
    obtain ⟨G, hG, hφ⟩ := bsome hφ
    simp only [Option.some.injEq] at hφ; subst hφ
    obtain ⟨G', hG', iG⟩ := cf_formula g env hc hv hG
    simp only [cfoldForm]
    split
    · rename_i hk
      have := formula_ff (constOf_ff.1 (by simpa using hk)) hG'; subst this
      refine ⟨_, rfl, cr_bot fun σ hσ v i hs => ?_⟩
      obtain ⟨j, -, -, hj, -⟩ := hs
      have := (iG.2 σ hσ v j).2 hj; simp [UFormula.sat] at this
    · exact ⟨_, by simp only [form, hI, hG']; rfl, cr_until I (cr_refl _) iG⟩
  | .historically itv g, _, env, φ, hc, hv, hφ => by
    simp only [form, Option.bind_eq_bind] at hφ
    obtain ⟨I, hI, hφ⟩ := bsome hφ
    obtain ⟨G, hG, hφ⟩ := bsome hφ
    simp only [Option.some.injEq] at hφ; subst hφ
    obtain ⟨G', hG', iG⟩ := cf_formula g env hc hv hG
    exact ⟨_, by simp only [cfoldForm, form, hI, hG']; rfl, cr_neg (cr_since I (cr_refl _) (cr_neg iG))⟩
  | .always itv g, _, env, φ, hc, hv, hφ => by
    simp only [form, Option.bind_eq_bind] at hφ
    obtain ⟨I, hI, hφ⟩ := bsome hφ
    obtain ⟨G, hG, hφ⟩ := bsome hφ
    simp only [Option.some.injEq] at hφ; subst hφ
    obtain ⟨G', hG', iG⟩ := cf_formula g env hc hv hG
    exact ⟨_, by simp only [cfoldForm, form, hI, hG']; rfl, cr_neg (cr_until I (cr_refl _) (cr_neg iG))⟩
  | .since sd itv g h, _, env, φ, hc, hv, hφ => by
    simp only [form, Option.bind_eq_bind] at hφ
    obtain ⟨I, hI, hφ⟩ := bsome hφ
    obtain ⟨G, hG, hφ⟩ := bsome hφ
    obtain ⟨H, hH, hφ⟩ := bsome hφ
    simp only [Option.some.injEq] at hφ; subst hφ
    simp only [F.vsimpOk, Bool.and_eq_true] at hv
    obtain ⟨G', hG', iG⟩ := cf_formula g env hc.left hv.1 hG
    obtain ⟨H', hH', iH⟩ := cf_formula h env hc.right hv.2 hH
    have iG' : CR (CS N EN env (Form.letNames (.since sd itv g h))) G G' :=
      crs iG fun n hn => List.mem_append_left _ hn
    have iH' : CR (CS N EN env (Form.letNames (.since sd itv g h))) H H' :=
      crs iH fun n hn => List.mem_append_right _ hn
    simp only [cfoldForm]
    split
    · rename_i hk
      have := formula_ff (constOf_ff.1 (by simpa using hk)) hH'; subst this
      refine ⟨_, rfl, cr_bot fun σ hσ v i hs => ?_⟩
      obtain ⟨j, -, -, hj, -⟩ := hs
      have := (iH'.2 σ hσ v j).2 hj; simp [UFormula.sat] at this
    · exact ⟨_, by simp only [form, hI, hG', hH']; rfl, cr_since I iG' iH'⟩
  | .until sd itv g h, _, env, φ, hc, hv, hφ => by
    simp only [form, Option.bind_eq_bind] at hφ
    obtain ⟨I, hI, hφ⟩ := bsome hφ
    obtain ⟨G, hG, hφ⟩ := bsome hφ
    obtain ⟨H, hH, hφ⟩ := bsome hφ
    simp only [Option.some.injEq] at hφ; subst hφ
    simp only [F.vsimpOk, Bool.and_eq_true] at hv
    obtain ⟨G', hG', iG⟩ := cf_formula g env hc.left hv.1 hG
    obtain ⟨H', hH', iH⟩ := cf_formula h env hc.right hv.2 hH
    have iG' : CR (CS N EN env (Form.letNames (.until sd itv g h))) G G' :=
      crs iG fun n hn => List.mem_append_left _ hn
    have iH' : CR (CS N EN env (Form.letNames (.until sd itv g h))) H H' :=
      crs iH fun n hn => List.mem_append_right _ hn
    simp only [cfoldForm]
    split
    · rename_i hk
      have := formula_ff (constOf_ff.1 (by simpa using hk)) hH'; subst this
      refine ⟨_, rfl, cr_bot fun σ hσ v i hs => ?_⟩
      obtain ⟨j, -, -, hj, -⟩ := hs
      have := (iH'.2 σ hσ v j).2 hj; simp [UFormula.sat] at this
    · exact ⟨_, by simp only [form, hI, hG', hH']; rfl, cr_until I iG' iH'⟩
  | .type g ty, _, env, φ, hc, hv, hφ => by
    simp only [form] at hφ
    obtain ⟨G', hG', iG⟩ := cf_formula g env hc hv hφ
    exact ⟨G', by simp only [cfoldForm, form]; exact hG', iG⟩
  | .label l g, _, env, φ, hc, hv, hφ => by
    simp only [form] at hφ
    obtain ⟨G', hG', iG⟩ := cf_formula g env hc hv hφ
    exact ⟨G', by simp only [cfoldForm, form]; exact hG', iG⟩

theorem cf_formula : ∀ (f : G TVar) (env : AMap Bool) {φ : UFormula S.voc},
    CH (S := S) N EN (fNames f) (F.letNames f) (F.letArs f) → F.vsimpOk f = true → formula N f = some φ →
    ∃ φ', formula N (cfold env f) = some φ' ∧ CR (CS N EN env (F.letNames f)) φ φ'
  | .mk f u, env, _, hc, hv, hφ => cf_form f u env hc hv hφ

theorem cf_list : ∀ (fs : List (G TVar)) (env : AMap Bool) {φs : List (UFormula S.voc)},
    CH (S := S) N EN (fNamesL fs) (F.letNamesL fs) (F.letArsL fs) → F.vsimpOkL fs = true →
    List.Forall₂ (fun f φ => formula N f = some φ) fs φs →
    ∃ φs', List.Forall₂ (fun f φ => formula N f = some φ) (cfoldList env fs) φs' ∧
      List.Forall₂ (CR (CS N EN env (F.letNamesL fs))) φs φs'
  | [], _, _, _, _, h => by cases h; exact ⟨[], .nil, .nil⟩
  | f :: fs, env, _, hc, hv, h => by
    cases h with
    | cons hf hr =>
      simp only [F.vsimpOkL, Bool.and_eq_true] at hv
      obtain ⟨φ', h1, i1⟩ := cf_formula f env hc.left hv.1 hf
      obtain ⟨φs', h2, i2⟩ := cf_list fs env hc.right hv.2 hr
      exact ⟨φ' :: φs', .cons h1 h2, .cons (crs i1 fun n hn => List.mem_append_left _ hn)
        (i2.imp fun _ _ h => crs h fun n hn => List.mem_append_right _ hn)⟩
end

/-- **`cfold []` keeps the meaning** on the structures where the lets have no events. -/
theorem cfold_sem {f : G TVar} {φ : UFormula S.voc} (hfn : ∀ n ∈ fNames f, n ∈ EN)
    (hln : ∀ n ∈ F.letNames f, n ∈ EN) (hnd : (F.letNames f).Nodup)
    (har : ∀ p ∈ F.letArs f, S.voc.ι (N.ev p.1) = p.2) (hv : F.vsimpOk f = true) (hφ : formula N f = some φ) :
    ∃ φ', formula N (cfold [] f) = some φ' ∧ φ'.fv ⊆ φ.fv ∧
      ∀ σ : Str S.voc.toSignature, NoEv σ (evs N (F.letNames f)) → ∀ v i, φ'.sat σ v i ↔ φ.sat σ v i := by
  obtain ⟨φ', h', i⟩ := cf_formula hid hEN f [] ⟨hfn, hln, hnd, har⟩ hv hφ
  exact ⟨φ', h', i.1, fun σ hno => i.2 σ ⟨fun r b h => by simp [AMap.find] at h, hno⟩⟩
end Main

end EnfflashVerified.Front
