/-
  **All variables of a clause get a guard, one after the other** (C7, C8). `pullGuardC` is `pullGuard` with the case for equations
  (`p21` in Trig.lean: it is the compiler's).
-/
import Proof.New.Typing.KeepPull
import Proof.New.Typing.GuardPull
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open Efc Efc.Enf
namespace GuardKeep

/-- `Enf.eqGuarded`. -/
def eqGuarded (x : TVar) (trigger : Trigger) : Bool :=
  !trigger.guards.isEmpty && trigger.guards.all fun fs => fs.any fun g =>
    match g.form with
    | .eqConst trm _ => trm == dummyVar x
    | _ => false
/-- `Enf.pullGuard`, spelled out. -/
def pullGuardC (ctx : Ctx) (m : LetMap) (x : TVar) (p : Bool) (trigger : Trigger) : Option Trigger :=
  let r := tryPullingGuard m x p trigger false
  let r := match r with
    | none => if ctx.allowTable then tryPullingGuard m x p trigger true else none
    | _ => r
  let r := match r with
    | none => if eqGuarded x trigger then some trigger else none
    | _ => r
  r.map Trigger.dedup
def quantStepC (ctx : Ctx) (m : LetMap) (p : Bool) (x : TVar) (v : Option Trigger) : Option Trigger :=
  v.bind fun t => if hasQuant t.filter || t.guards.any (·.any hasQuant) then none else pullGuardC ctx m x p t

/-- The names that `pullGuardAux` takes as guards. -/
def Gq (m : LetMap) (al : Bool) (r : String) : Prop := (guardQuality m r).1 = false ∧ ((guardQuality m r).2 = true → al = true)

structure Tok (p : Bool) (t : Trigger) : Prop where
  n : N p t.filter
  leaf : ∀ κ ∈ t.guards, ∀ g ∈ κ, Leaf g

theorem any_mem {ts : List TT} {x : TVar} (h : (ts.any (· == dummyVar x)) = true) : dummyVar x ∈ ts := by
  obtain ⟨t, ht, h⟩ := List.any_eq_true.1 h
  have : t = dummyVar x := by
    change Efc.Term.beq t (.var x) = true at h
    cases t <;> simp only [Efc.Term.beq, Bool.false_eq_true] at h
    rename_i u
    obtain ⟨a, b⟩ := u; obtain ⟨c, d⟩ := x
    change (a == c && b == d) = true at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, rfl⟩ := h; rfl
  exact this ▸ ht

mutual
/-- With `N`, the rule Vac is not needed. -/
theorem grd {m : LetMap} {al : Bool} {x : TVar} : ∀ (f : TF) (p : Bool), N p f → V (Gq m al) x p f → GuardPull.Grd m x al p f
  | .mk f i, p, h, hv => by
    rw [n_mk] at h; rw [v_mk] at hv
    cases f with
    | TT | FF => cases p <;> simp_all [NF, VF]
    | eqConst t c =>
      simp only [VF] at hv
      obtain ⟨rfl, h2⟩ := hv
      have := any_mem (ts := [t]) (x := x) (by simpa using h2)
      rw [← List.mem_singleton.1 this]; exact .eq
    | pred r ts => simp only [VF] at hv; obtain ⟨rfl, h1, h2⟩ := hv; exact .ev (any_mem h2) h1.1 h1.2
    | neg f => simp only [NF] at h; simp only [VF] at hv; exact .neg (grd f _ h hv)
    | label s f => simp only [NF] at h; simp only [VF] at hv; exact .label (grd f _ h hv)
    | and s fs =>
      simp only [NF, nl_iff] at h
      cases p
      · exact .andN (grdL fs false h.2 |>.1 (and_f.1 (v_mk (i := i).2 hv)))
      · obtain ⟨f, hf, hv⟩ := (grdL fs true h.2).2 (and_t.1 (v_mk (i := i).2 hv)); exact .andP hf hv
    | or s fs =>
      simp only [NF, nl_iff] at h
      cases p
      · obtain ⟨f, hf, hv⟩ := (grdL fs false h.2).2 (or_f.1 (v_mk (i := i).2 hv)); exact .orN hf hv
      · exact .orP (grdL fs true h.2 |>.1 (or_t.1 (v_mk (i := i).2 hv)))
    | imp s f g =>
      simp only [NF] at h; simp only [VF] at hv
      cases p
      · exact hv.elim (fun hv => .impL (grd f _ h.1 hv)) fun hv => .impR (grd g _ h.2 hv)
      · exact .impP (grd f _ h.1 hv.1) (grd g _ h.2 hv.2)
    | _ => simp [VF, NF] at hv h
theorem grdL {m : LetMap} {al : Bool} {x : TVar} : ∀ (fs : List TF) (p : Bool), (∀ f ∈ fs, N p f) →
    ((∀ f ∈ fs, V (Gq m al) x p f) → ∀ f ∈ fs, GuardPull.Grd m x al p f) ∧
    ((∃ f ∈ fs, V (Gq m al) x p f) → ∃ f ∈ fs, GuardPull.Grd m x al p f)
  | [], p, _ => by simp
  | f :: fs, p, h => by
    have h1 := grd (m := m) (al := al) (x := x) f p (h f (.head _))
    have h2 := grdL (m := m) (al := al) (x := x) fs p fun g hg => h g (.tail _ hg)
    refine ⟨fun hv g hg => ?_, fun ⟨g, hg, hv⟩ => ?_⟩
    · rcases List.mem_cons.1 hg with rfl | hg
      · exact h1 (hv _ (.head _))
      · exact h2.1 (fun g hg => hv g (.tail _ hg)) g hg
    · rcases List.mem_cons.1 hg with rfl | hg
      · exact ⟨_, .head _, h1 hv⟩
      · obtain ⟨k, hk, h⟩ := h2.2 ⟨g, hg, hv⟩; exact ⟨k, .tail _ hk, h⟩
end

theorem e_beq {y} {f g : TF} (h : (f == g) = true) : E y f ↔ E y g := v_beq f g true h
theorem pd_beq {G y} {f g : TF} (h : (f == g) = true) : Pd G y f ↔ Pd G y g := and_congr (v_beq f g true h) (not_congr (e_beq h))

theorem dedup_mem {t : Trigger} {κ} (h : κ ∈ t.dedup.guards) : ∃ κ0 ∈ t.guards, κ = stableDedupBy (· == ·) κ0 := by
  simp only [Trigger.dedup, List.mem_map, List.mem_filter] at h
  obtain ⟨⟨g', i⟩, ⟨hm, -⟩, rfl⟩ := h
  have h1 := (EnfflashVerified.stableDedupBy_spec _ _).1 _ (List.of_mem_zip hm).1
  obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 h1
  exact ⟨g0, hg0, rfl⟩

theorem dedup_gd {G y} {t : Trigger} (h : Gd G y t.guards) : Gd G y t.dedup.guards := by
  refine ⟨fun h0 => h.1 (EnfflashVerified.dedup_nil h0), ?_⟩
  have key : ∀ {P : TF → Prop}, (∀ f g : TF, (f == g) = true → (P f ↔ P g)) → (∀ κ ∈ t.guards, ∃ g ∈ κ, P g) → ∀ κ ∈ t.dedup.guards, ∃ g ∈ κ, P g := by
    intro P hP h κ hκ
    obtain ⟨κ0, h0, rfl⟩ := dedup_mem hκ
    obtain ⟨g, hg, hp⟩ := h κ0 h0
    obtain ⟨g', hg', he⟩ := (EnfflashVerified.stableDedupBy_spec _ κ0).2 g hg
    rcases he with rfl | he
    · exact ⟨_, hg', hp⟩
    · exact ⟨g', hg', (hP _ _ he).2 hp⟩
  exact h.2.imp (key fun _ _ => pd_beq) (key fun _ _ => e_beq)

theorem dedup_tok {p} {t : Trigger} (h : Tok p t) : Tok p t.dedup := ⟨h.n, fun κ hκ g hg => by
  obtain ⟨κ0, h0, rfl⟩ := dedup_mem hκ
  exact h.leaf κ0 h0 g ((EnfflashVerified.stableDedupBy_spec _ _).1 g hg)⟩

/-- `t'` is as good as `t` for every variable. -/
def Le (p : Bool) (t t' : Trigger) : Prop := Tok p t' ∧ ∀ G y, Q G y p t → Q G y p t'

theorem try_le {m x p t al t'} (h : Tok p t) (e : tryPullingGuard m x p t al = some t') : Le p t t' := by
  unfold tryPullingGuard at e
  dsimp only at e
  split at e
  · cases e; exact ⟨h, fun _ _ h => h⟩
  · have hb : (if t.guards.isEmpty = true then [[]] else t.guards) ≠ [] := by
      split
      · simp
      · rename_i h; intro h0; exact h (by rw [h0]; rfl)
    have hl : ∀ κ ∈ (if t.guards.isEmpty = true then [[]] else t.guards), ∀ g ∈ κ, Leaf g := by
      split
      · intro κ hκ g hg; rw [List.mem_singleton.1 hκ] at hg; cases hg
      · exact h.leaf
    have hg := got m x al t _ hb hl p t.filter h.n _ e
    refine ⟨⟨hg.n, hg.leaf⟩, fun G y hq => hq.elim (hg.keep G y) fun hq => .inr ⟨hg.ne, ?_⟩⟩
    have key : ∀ {P : TF → Prop}, (∀ κ ∈ t.guards, ∃ g ∈ κ, P g) → ∀ κ ∈ t'.guards, ∃ g ∈ κ, P g := by
      intro P h κ hκ
      obtain ⟨κ0, h0, hs⟩ := hg.sup κ hκ
      rw [if_neg (by rw [List.isEmpty_iff]; exact hq.1)] at h0
      obtain ⟨g, hg, hp⟩ := h κ0 h0
      exact ⟨g, hs hg, hp⟩
    exact hq.2.imp key key

theorem gd_try {m x p t al} (h : t.guards ≠ [] ∧ ∀ κ ∈ t.guards, ∃ g ∈ κ, Pd (Gq m al) x g) (hl : ∀ κ ∈ t.guards, ∀ g ∈ κ, Leaf g) :
    ∃ t', tryPullingGuard m x p t al = some t' := by
  unfold tryPullingGuard
  dsimp only
  rw [if_pos]
  · exact ⟨_, rfl⟩
  · simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff, List.all_eq_true]
    refine ⟨h.1, fun κ hκ => ?_⟩
    obtain ⟨g, hg, hv, he⟩ := h.2 κ hκ
    refine List.any_eq_true.2 ⟨g, hg, ?_⟩
    have hf := hl κ hκ g hg
    cases g with | mk f i => ?_
    rw [v_mk] at hv
    unfold E at he
    rw [v_mk] at he
    cases f <;> simp only [Leaf, LeafF, F.form] at hf
    · simp only [VF] at hv he; exact absurd ⟨trivial, hv.2⟩ he
    · rename_i r ts
      simp only [VF] at hv
      obtain ⟨-, ⟨h1, h2⟩, h3⟩ := hv
      simp only [F.form]
      rw [if_neg]
      · exact h3
      · rw [h1]; cases h : (guardQuality m r).2 <;> simp_all

theorem e_eq {x t} (h : t.guards ≠ [] ∧ ∀ κ ∈ t.guards, ∃ g ∈ κ, E x g) (hl : ∀ κ ∈ t.guards, ∀ g ∈ κ, Leaf g) : eqGuarded x t = true := by
  unfold eqGuarded
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff, List.all_eq_true]
  refine ⟨h.1, fun κ hκ => ?_⟩
  obtain ⟨g, hg, he⟩ := h.2 κ hκ
  refine List.any_eq_true.2 ⟨g, hg, ?_⟩
  have hf := hl κ hκ g hg
  cases g with | mk f i => ?_
  unfold E at he
  rw [v_mk] at he
  cases f <;> simp only [Leaf, LeafF, F.form] at hf
  · simp only [VF] at he; exact he.2
  · simp only [VF] at he; exact absurd he.2.1 id

theorem try_ready {m x p t al} (h : Tok p t) (hq : Q (Gq m al) x p t) : (∃ t', tryPullingGuard m x p t al = some t') ∨ eqGuarded x t = true := by
  rcases hq with hv | ⟨h1, h2 | h2⟩
  · refine .inl ?_
    unfold tryPullingGuard; dsimp only
    split
    · exact ⟨_, rfl⟩
    · exact GuardPull.pull_some (grd _ _ h.n hv)
  · exact .inl (gd_try ⟨h1, h2⟩ h.leaf)
  · exact .inr (e_eq ⟨h1, h2⟩ h.leaf)

/-- **One variable gets its guard, and all others keep theirs.** -/
theorem pull_ready {ctx : Ctx} {m x p t} (h : Tok p t) (hq : Q (Gq m ctx.allowTable) x p t) :
    ∃ t', pullGuardC ctx m x p t = some t' ∧ Le p t t' := by
  have fin : ∀ {t1}, Le p t t1 → Le p t t1.dedup := fun h => ⟨dedup_tok h.1, fun G y hq => (h.2 G y hq).imp id dedup_gd⟩
  have self : Le p t t := ⟨h, fun _ _ h => h⟩
  unfold pullGuardC
  dsimp only
  cases h0 : tryPullingGuard m x p t false with
  | some t1 => exact ⟨_, rfl, fin (try_le h h0)⟩
  | none =>
    dsimp only
    have h2 := try_ready h hq
    cases ha : ctx.allowTable with
    | false =>
      rw [ha, h0] at h2
      rcases h2 with ⟨t', h2⟩ | h2
      · cases h2
      · simp only [Bool.false_eq_true, if_false, h2, if_true]; exact ⟨_, rfl, fin self⟩
    | true =>
      rw [ha] at h2
      simp only [if_true]
      cases h1 : tryPullingGuard m x p t true with
      | some t1 => exact ⟨_, rfl, fin (try_le h h1)⟩
      | none =>
        rw [h1] at h2
        rcases h2 with ⟨t', h2⟩ | h2
        · cases h2
        · simp only [h2, if_true]; exact ⟨_, rfl, fin self⟩

theorem step_ready {ctx : Ctx} {m x p t} (h : Tok p t) (hq : Q (Gq m ctx.allowTable) x p t) :
    ∃ t', quantStepC ctx m p x (some t) = some t' ∧ Le p t t' := by
  unfold quantStepC
  simp only [Option.bind_some]
  rw [if_neg]
  · exact pull_ready h hq
  · rw [noQuant _ _ h.n, Bool.false_or, Bool.not_eq_true, List.any_eq_false]
    intro κ hκ h0
    obtain ⟨g, hg, h1⟩ := List.any_eq_true.1 h0
    rw [noQuant g true (leaf_n (h.leaf κ hκ g hg))] at h1; cases h1

/-- **All variables get their guards**, in any order. -/
theorem fold_ready {ctx : Ctx} {m p t} (h : Tok p t) : ∀ (vars : List TVar), (∀ y ∈ vars, Q (Gq m ctx.allowTable) y p t) →
    ∃ t', vars.foldr (quantStepC ctx m p) (some t) = some t' ∧ Le p t t'
  | [], _ => ⟨t, rfl, h, fun _ _ h => h⟩
  | y :: vars, hq => by
    obtain ⟨t1, h1, h2⟩ := fold_ready h vars fun z hz => hq z (.tail _ hz)
    obtain ⟨t2, h3, h4⟩ := step_ready h2.1 (h2.2 _ y (hq y (.head _)))
    exact ⟨t2, by rw [List.foldr_cons, h1, h3], h4.1, fun G y hq => h4.2 G y (h2.2 G y hq)⟩
end GuardKeep
