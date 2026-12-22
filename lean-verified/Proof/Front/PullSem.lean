/-
  **What `pullLets` gives means the formula** (case lemmas; the induction is `pull_sem`): the
  pulled formula, on the structure extended by the lets, holds where the formula holds
  (`PullGood`).
-/
import Proof.Front.PullCount
import Proof.Front.PullRel
import Proof.Front.QuantFvRev

namespace EnfflashVerified.Front
open Paper Logic Efc

set_option linter.unusedSectionVars false

variable {V : Type} {S : EnfflashCore.Sem V} {ν : Type} [VarLike ν] [LawfulBEq ν] {N : Names ν V}

/-- The let of a compiled let. -/
def letB (N : Names ν V) (d : LetDef ν) : Option (LetB S.voc) := do
  some (N.ev d.name, d.args.map (N.var ·.1), ← formula N d.body)

def letsB (N : Names ν V) (ds : List (LetDef ν)) : Option (List (LetB S.voc)) := ds.mapM (letB N)

/-- The numbers of the names `l`. -/
def evs (N : Names ν V) (l : List String) : Set Aeneas.Std.U32 := {e | ∃ s ∈ l, N.ev s = e}

/-- **`g` and the lets mean `f`.** -/
def PullGood (S : EnfflashCore.Sem V) (N : Names ν V) (f g : G ν) (lets : List (LetDef ν)) : Prop :=
  ∀ φ : UFormula S.voc, formula N f = some φ → ∃ (L : List (LetB S.voc)) (ψ : UFormula S.voc),
    letsB N lets = some L ∧ formula N g = some ψ ∧ ψ.fv = φ.fv ∧ ψ.names ⊆ evs N (F.freeEv f) ∪ lnames L ∧
    WfL (evs N (F.freeEv f)) L ∧ ∀ σ, NoEv σ (lnames L) → Rel (extL L σ) σ φ ψ

theorem letsB_append (a b : List (LetDef ν)) :
    letsB (S := S) N (a ++ b) = (do some ((← letsB N a) ++ (← letsB N b))) := by
  simp only [letsB, List.mapM_append]
  cases letsB (S := S) N a <;> cases letsB (S := S) N b <;> rfl

/-- A unary connective that the translation maps to `op`. -/
theorem good_unary {mk : G ν → Form ν Unit} (op : UFormula S.voc → UFormula S.voc)
    (hfv : ∀ ψ, (op ψ).fv = ψ.fv) (hnm : ∀ ψ, (op ψ).names = ψ.names)
    (hrel : ∀ σ₁ σ₂ φ ψ, σ₁.τ = σ₂.τ → Rel σ₁ σ₂ φ ψ → Rel σ₁ σ₂ (op φ) (op ψ))
    (hf : ∀ x i (φ : UFormula S.voc), formula N (F.mk (mk x) i) = some φ ↔ ∃ ψ, formula N x = some ψ ∧ φ = op ψ)
    (hev : ∀ x i, F.freeEv (F.mk (mk x) i) = F.freeEv x)
    {f g : G ν} {lets : List (LetDef ν)} (info : Unit) (h : PullGood S N f g lets) :
    PullGood S N (.mk (mk f) info) (dummy (mk g)) lets := by
  intro φ hφ
  obtain ⟨ψ0, h0, rfl⟩ := (hf f info φ).1 hφ
  obtain ⟨L, ψ, hL, hψ, hfv', hn, hwf, hr⟩ := h ψ0 h0
  refine ⟨L, op ψ, hL, (hf g () _).2 ⟨ψ, hψ, rfl⟩, by rw [hfv, hfv, hfv'], ?_, ?_, ?_⟩
  · rw [hnm, hev]; exact hn
  · rw [hev]; exact hwf
  · intro σ hno; exact hrel _ _ _ _ (extL_τ L σ) (hr σ hno)

/-- A connective the translation forgets (`type`, `label`). -/
theorem good_same {mk : G ν → Form ν Unit}
    (hf : ∀ x i, formula (S := S) N (F.mk (mk x) i) = formula N x)
    (hev : ∀ x i, F.freeEv (F.mk (mk x) i) = F.freeEv x)
    {f g : G ν} {lets : List (LetDef ν)} (info : Unit) (h : PullGood S N f g lets) :
    PullGood S N (.mk (mk f) info) g lets := by
  intro φ hφ; rw [hf] at hφ; rw [hev]; exact h φ hφ

/-- Nothing pulled. -/
theorem good_refl (f : G ν) (hn : ∀ φ : UFormula S.voc, formula N f = some φ → φ.names ⊆ evs N (F.freeEv f)) :
    PullGood S N f f [] := by
  intro φ hφ
  refine ⟨[], φ, rfl, hφ, rfl, ?_, trivial, fun σ _ => ?_⟩
  · intro e he; exact .inl (hn φ hφ he)
  · exact rel_refl σ φ

theorem letsB_names : ∀ {lets : List (LetDef ν)} {L : List (LetB S.voc)}, letsB N lets = some L →
    L.map (·.1) = lets.map fun d => N.ev d.name
  | [], L, h => by simp [letsB] at h; subst h; rfl
  | d :: ds, L, h => by
    simp only [letsB, List.mapM_cons, letB, Option.bind_eq_bind] at h
    cases hb : formula (S := S) N d.body with
    | none => simp [hb] at h
    | some B =>
      cases hr : letsB (S := S) N ds with
      | none => simp [letsB] at hr; simp [hb, hr] at h
      | some L' =>
        simp only [letsB] at hr
        simp [hb, hr, pure] at h; subst h
        simp only [List.map_cons, letsB_names (by simpa [letsB] using hr)]

theorem mem_lnames {lets : List (LetDef ν)} {L : List (LetB S.voc)} (h : letsB N lets = some L) {e : Aeneas.Std.U32} :
    e ∈ lnames L ↔ ∃ d ∈ lets, N.ev d.name = e := by
  simp only [lnames, Set.mem_setOf_eq, letsB_names h, List.mem_map]

/-- Names not of the lets have numbers not of the lets. -/
theorem evs_apart (hev : Function.Injective N.ev) {lets : List (LetDef ν)} {L : List (LetB S.voc)}
    (h : letsB N lets = some L) {l : List String} (hl : ∀ d ∈ lets, d.name ∉ l) : ∀ e ∈ evs N l, e ∉ lnames L := by
  rintro e ⟨s, hs, rfl⟩ he
  obtain ⟨d, hd, he⟩ := (mem_lnames h).1 he
  exact hl d hd (hev he ▸ hs)

theorem nodup_lnames (hev : Function.Injective N.ev) {lets : List (LetDef ν)} {L : List (LetB S.voc)}
    (h : letsB N lets = some L) (hnd : (lets.map (·.name)).Nodup) : (L.map (·.1)).Nodup := by
  rw [letsB_names h]
  have : (lets.map fun d => N.ev d.name) = (lets.map (·.name)).map N.ev := by simp
  rw [this]; exact hnd.map hev

theorem evs_append (a b : List String) : evs N (a ++ b) = evs N a ∪ evs N b := by
  ext e; simp only [evs, List.mem_append, Set.mem_setOf_eq, Set.mem_union]
  constructor
  · rintro ⟨s, hs | hs, rfl⟩
    · exact .inl ⟨s, hs, rfl⟩
    · exact .inr ⟨s, hs, rfl⟩
  · rintro (⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩)
    · exact ⟨s, .inl hs, rfl⟩
    · exact ⟨s, .inr hs, rfl⟩

/-- **Two parts, each with its lets**, on the lets of both. -/
theorem combine {Voc : Vocabulary} {L1 L2 : List (LetB Voc)} {F1 F2 F : Set Voc.ℰ} (hF1 : F1 ⊆ F) (hF2 : F2 ⊆ F)
    (hnd : ((L1 ++ L2).map (·.1)).Nodup) (hap : ∀ e ∈ F, e ∉ lnames (L1 ++ L2))
    (hw1 : WfL F1 L1) (hw2 : WfL F2 L2) {φ1 ψ1 φ2 ψ2 : UFormula Voc}
    (hn1 : ψ1.names ⊆ F1 ∪ lnames L1) (hn2 : ψ2.names ⊆ F2 ∪ lnames L2)
    (hr1 : ∀ σ, NoEv σ (lnames L1) → Rel (extL L1 σ) σ φ1 ψ1)
    (hr2 : ∀ σ, NoEv σ (lnames L2) → Rel (extL L2 σ) σ φ2 ψ2) :
    WfL F (L1 ++ L2) ∧ ψ1.names ∪ ψ2.names ⊆ F ∪ lnames (L1 ++ L2) ∧
    ∀ σ, NoEv σ (lnames (L1 ++ L2)) → Rel (extL (L1 ++ L2) σ) σ φ1 ψ1 ∧ Rel (extL (L1 ++ L2) σ) σ φ2 ψ2 := by
  rw [lnames_append] at hap ⊢
  refine ⟨WfL.append (hw1.mono hF1) (hw2.mono (hF2.trans Set.subset_union_left)), ?_, fun σ hno => ⟨?_, ?_⟩⟩
  · rintro e (he | he)
    · rcases hn1 he with h | h
      · exact .inl (hF1 h)
      · exact .inr (.inl h)
    · rcases hn2 he with h | h
      · exact .inl (hF2 h)
      · exact .inr (.inr h)
  · refine rel_widen (List.sublist_append_left L1 L2) hnd (fun e he => ?_) hw1 hn1 hr1 σ ?_
    · rw [lnames_append]; exact hap e (hF1 he)
    · rw [lnames_append]; exact hno
  · refine rel_widen (List.sublist_append_right L1 L2) hnd (fun e he => ?_) hw2 hn2 hr2 σ ?_
    · rw [lnames_append]; exact hap e (hF2 he)
    · rw [lnames_append]; exact hno

/-- A binary connective that the translation maps to `op`. -/
theorem good_binary {mk : G ν → G ν → Form ν Unit} (op : UFormula S.voc → UFormula S.voc → UFormula S.voc)
    (hfv : ∀ ψ ψ', (op ψ ψ').fv = ψ.fv ∪ ψ'.fv) (hnm : ∀ ψ ψ', (op ψ ψ').names = ψ.names ∪ ψ'.names)
    (hrel : ∀ σ₁ σ₂ φ ψ φ' ψ', σ₁.τ = σ₂.τ → Rel σ₁ σ₂ φ ψ → Rel σ₁ σ₂ φ' ψ' → Rel σ₁ σ₂ (op φ φ') (op ψ ψ'))
    (hf : ∀ x y i (φ : UFormula S.voc), formula N (F.mk (mk x y) i) = some φ ↔
      ∃ ψ ψ', formula N x = some ψ ∧ formula N y = some ψ' ∧ φ = op ψ ψ')
    (hev : ∀ x y i, F.freeEv (F.mk (mk x y) i) = F.freeEv x ++ F.freeEv y)
    (hinj : Function.Injective N.ev)
    {f f2 g g2 : G ν} {l1 l2 : List (LetDef ν)} (info : Unit) (h1 : PullGood S N f g l1) (h2 : PullGood S N f2 g2 l2)
    (hnd : ((l1 ++ l2).map (·.name)).Nodup) (hap : ∀ d ∈ l1 ++ l2, d.name ∉ F.freeEv (F.mk (mk f f2) info)) :
    PullGood S N (.mk (mk f f2) info) (dummy (mk g g2)) (l1 ++ l2) := by
  intro φ hφ
  obtain ⟨φ1, φ2, e1, e2, rfl⟩ := (hf f f2 info φ).1 hφ
  obtain ⟨L1, ψ1, hL1, hψ1, hfv1, hn1, hw1, hr1⟩ := h1 φ1 e1
  obtain ⟨L2, ψ2, hL2, hψ2, hfv2, hn2, hw2, hr2⟩ := h2 φ2 e2
  have hL : letsB (S := S) N (l1 ++ l2) = some (L1 ++ L2) := by rw [letsB_append, hL1, hL2]; rfl
  rw [hev] at hap ⊢
  rw [evs_append]
  obtain ⟨hw, hn, hr⟩ := combine Set.subset_union_left Set.subset_union_right (nodup_lnames hinj hL hnd)
    (by rw [← evs_append]; exact evs_apart hinj hL hap) hw1 hw2 hn1 hn2 hr1 hr2
  refine ⟨L1 ++ L2, op ψ1 ψ2, hL, (hf g g2 () _).2 ⟨ψ1, ψ2, hψ1, hψ2, rfl⟩, by rw [hfv, hfv, hfv1, hfv2],
    by rw [hnm]; exact hn, hw, fun σ hno => ?_⟩
  obtain ⟨r1, r2⟩ := hr σ hno
  exact hrel _ _ _ _ _ _ (extL_τ _ σ) r1 r2

theorem varsList_vars {Voc : Vocabulary} : ∀ (xs : List Voc.𝕍), Term.varsList (xs.map Term.var) = {x | x ∈ xs}
  | [] => by simp [Term.varsList]
  | x :: xs => by
    simp only [List.map_cons, Term.varsList, Term.vars, varsList_vars xs]
    ext y; simp [or_comm, eq_comm]

/-- **A lifted let**, from its body: the event at the body's free variables. -/
theorem lift_step {Voc : Vocabulary} {La : List (LetB Voc)} {F : Set Voc.ℰ} {φ B : UFormula Voc} (E : Voc.ℰ)
    (xs : List Voc.𝕍) (hw : WfL F La) (hnB : B.names ⊆ F ∪ lnames La)
    (hr : ∀ σ, NoEv σ (lnames La) → Rel (extL La σ) σ φ B) (hB : B.fv = {x | x ∈ xs}) (hφ : φ.fv = B.fv)
    (hE : E ∉ lnames La) (hι : Voc.ι E = xs.length) :
    WfL F (La ++ [(E, xs, B)]) ∧ (UFormula.pred E (xs.map Term.var)).names ⊆ F ∪ lnames (La ++ [(E, xs, B)]) ∧
    (UFormula.pred E (xs.map Term.var)).fv = φ.fv ∧
    ∀ σ, NoEv σ (lnames (La ++ [(E, xs, B)])) →
      Rel (extL (La ++ [(E, xs, B)]) σ) σ φ (UFormula.pred E (xs.map Term.var)) := by
  refine ⟨WfL.append hw ⟨hnB, trivial⟩, ?_, ?_, fun σ hno v hv i => ?_⟩
  · intro e he
    simp only [UFormula.names, Set.mem_singleton_iff] at he; subst he
    exact .inr (by simp [lnames])
  · simp only [UFormula.fv]; rw [varsList_vars, hφ, hB]
  · rw [lnames_append] at hno
    have hσ : NoEv σ (lnames La) := fun j ev hev he => hno j ev hev (.inl he)
    have hσE : NoEv σ {E} := fun j ev hev he => hno j ev hev (.inr (by simp [lnames, he]))
    rw [lift_sat La E xs B σ v i hE hσE (by rw [hB]) (fun x hx => hv x (by rw [hφ, hB]; exact hx)) hι]
    exact hr σ hσ v hv i

theorem terms_vars : ∀ (xs : List ν), terms (S := S) N (xs.map Efc.Term.var) = (xs.map N.var).map Paper.Term.var
  | [] => rfl
  | x :: xs => by simp only [List.map_cons, terms, term, terms_vars xs]

theorem formula_liftPred (p : String) (i : Nat) (xs : List ν) :
    formula (S := S) N (liftPred p i xs) = some (.pred (N.ev (p ++ toString i)) ((xs.map N.var).map Paper.Term.var)) := by
  simp only [liftPred, dummy, formula, form, terms_vars]

theorem letB_lift (p : String) (i : Nat) (xs : List ν) (body : Form ν Unit) (o : G ν) {B : UFormula S.voc}
    (hB : formula N (dummy body) = some B) :
    letB (S := S) N (liftDef p i xs body o) = some (N.ev (p ++ toString i), xs.map N.var, B) := by
  simp only [letB, liftDef, hB, List.map_map, Option.bind_eq_bind, Option.bind_some]
  rfl

theorem letsB_single {d : LetDef ν} {b : LetB S.voc} (h : letB N d = some b) : letsB (S := S) N [d] = some [b] := by
  simp [letsB, h, pure]

/-- The name of the last let is not of the others. -/
theorem last_apart (hinj : Function.Injective N.ev) {la : List (LetDef ν)} {d : LetDef ν} {La : List (LetB S.voc)}
    (hL : letsB N la = some La) (hnd : ((la ++ [d]).map (·.name)).Nodup) : N.ev d.name ∉ lnames La := by
  intro h
  obtain ⟨d', hd', he⟩ := (mem_lnames hL).1 h
  have := hinj he
  simp only [List.map_append, List.map_cons, List.map_nil] at hnd
  have := List.nodup_append.1 hnd
  exact this.2.2 d'.name (List.mem_map_of_mem hd') d.name (by simp) ‹_›

theorem fv_list_set (xs : List ν) : {y | ∃ x ∈ xs, N.var x = y} = {x | x ∈ xs.map N.var} := by
  ext y; simp

/-- A past connective the compiler lifts to a let (`prev`, `once`, `historically`). -/
theorem good_lift {mk : G ν → Form ν Unit} (op : UFormula S.voc → UFormula S.voc)
    (hfv : ∀ ψ, (op ψ).fv = ψ.fv) (hnm : ∀ ψ, (op ψ).names = ψ.names)
    (hrel : ∀ σ₁ σ₂ φ ψ, σ₁.τ = σ₂.τ → Rel σ₁ σ₂ φ ψ → Rel σ₁ σ₂ (op φ) (op ψ))
    (hf : ∀ x i (φ : UFormula S.voc), formula N (F.mk (mk x) i) = some φ ↔ ∃ ψ, formula N x = some ψ ∧ φ = op ψ)
    (hev : ∀ x i, F.freeEv (F.mk (mk x) i) = F.freeEv x) (hinj : Function.Injective N.ev)
    {f f' : G ν} {la : List (LetDef ν)} {p : String} {n : Nat} {o : G ν} (info : Unit) (h : PullGood S N f f' la)
    (hfvc : ∀ ψ : UFormula S.voc, formula N f' = some ψ → ψ.fv = {y | ∃ x ∈ fv f', N.var x = y})
    (hnd : ((la ++ [liftDef p n (fv f') (mk f') o]).map (·.name)).Nodup)
    (hι : S.voc.ι (N.ev (p ++ toString n)) = (fv f').length) :
    PullGood S N (.mk (mk f) info) (liftPred p n (fv f')) (la ++ [liftDef p n (fv f') (mk f') o]) := by
  intro φ hφ
  obtain ⟨φ', h0, rfl⟩ := (hf f info φ).1 hφ
  obtain ⟨La, ψ', hL, hψ, hfv', hn, hw, hr⟩ := h φ' h0
  have hB : formula N (dummy (mk f')) = some (op ψ') := (hf f' () _).2 ⟨ψ', hψ, rfl⟩
  have hL' : letsB (S := S) N (la ++ [liftDef p n (fv f') (mk f') o]) =
      some (La ++ [(N.ev (p ++ toString n), (fv f').map N.var, op ψ')]) := by
    rw [letsB_append, hL, letsB_single (letB_lift p n (fv f') (mk f') o hB)]; rfl
  have hE := last_apart hinj hL hnd
  simp only [liftDef] at hE
  have hfvB : (op ψ').fv = {x | x ∈ (fv f').map N.var} := by rw [hfv, hfvc ψ' hψ, fv_list_set]
  obtain ⟨hw', hn', hfv'', hr'⟩ := lift_step (F := evs N (F.freeEv f)) (φ := op φ') _ ((fv f').map N.var) hw
    (by rw [hnm]; exact hn) (fun σ hno => hrel _ _ _ _ (extL_τ La σ) (hr σ hno)) hfvB
    (by rw [hfv, hfv, hfv']) hE (by rw [hι, List.length_map])
  refine ⟨_, _, hL', formula_liftPred p n (fv f'), hfv'', ?_, ?_, hr'⟩
  · rw [hev]; exact hn'
  · rw [hev]; exact hw'

theorem isSub_mem {a b : List ν} (h : isSub a b = true) : ∀ x ∈ a, x ∈ b := by
  intro x hx
  simp only [isSub, List.all_eq_true] at h
  simpa using h x hx

/-- The columns of a lifted `since`: the free variables of both sides, which are the same. -/
theorem since_cols {a b : List ν} (h : setEq a b = true) :
    {y | ∃ x ∈ a, N.var x = y} ∪ {y | ∃ x ∈ b, N.var x = y} = {x | x ∈ (a.filter b.contains).map N.var} := by
  simp only [setEq, Bool.and_eq_true] at h
  have h1 := isSub_mem h.1; have h2 := isSub_mem h.2
  ext y
  simp only [Set.mem_union, Set.mem_setOf_eq, List.mem_map, List.mem_filter, List.contains_iff_mem]
  constructor
  · rintro (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
    · exact ⟨x, ⟨hx, by simpa using h1 x hx⟩, rfl⟩
    · exact ⟨x, ⟨h2 x hx, by simpa using hx⟩, rfl⟩
  · rintro ⟨x, ⟨hx, -⟩, rfl⟩; exact .inl ⟨x, hx, rfl⟩

theorem formula_since {s : Side} {itv : Efc.Interval} {a b : G ν} {i : Unit} {φ : UFormula S.voc} :
    formula N (F.mk (.since s itv a b) i) = some φ ↔
      ∃ I ψ ψ', interval itv = some I ∧ formula N a = some ψ ∧ formula N b = some ψ' ∧ φ = .since I ψ ψ' := by
  simp only [formula, form, Option.bind_eq_bind]
  cases interval itv <;> cases formula (S := S) N a <;> cases formula (S := S) N b <;>
    simp [eq_comm]

theorem fv_since (I : Paper.Interval) (ψ ψ' : UFormula S.voc) : (UFormula.since I ψ ψ').fv = ψ.fv ∪ ψ'.fv := rfl

/-- **`since`**: both sides pulled, then the `since` lifted. -/
theorem good_since (hinj : Function.Injective N.ev) {s : Side} {itv : Efc.Interval} {f f2 g1 g2 : G ν}
    {l1 l2 : List (LetDef ν)} {n : Nat} {o : G ν} (info : Unit) (h1 : PullGood S N f g1 l1) (h2 : PullGood S N f2 g2 l2)
    (hfvc1 : ∀ ψ : UFormula S.voc, formula N g1 = some ψ → ψ.fv = {y | ∃ x ∈ fv g1, N.var x = y})
    (hfvc2 : ∀ ψ : UFormula S.voc, formula N g2 = some ψ → ψ.fv = {y | ∃ x ∈ fv g2, N.var x = y})
    (hs : setEq (fv g1) (fv g2) = true)
    (hnd : ((l1 ++ l2 ++ [liftDef "Since" n ((fv g1).filter (fv g2).contains) (.since s itv g1 g2) o]).map
      (·.name)).Nodup)
    (hap : ∀ d ∈ l1 ++ l2, d.name ∉ F.freeEv (F.mk (.since s itv f f2) info))
    (hι : S.voc.ι (N.ev ("Since" ++ toString n)) = ((fv g1).filter (fv g2).contains).length) :
    PullGood S N (.mk (.since s itv f f2) info) (liftPred "Since" n ((fv g1).filter (fv g2).contains))
      (l1 ++ l2 ++ [liftDef "Since" n ((fv g1).filter (fv g2).contains) (.since s itv g1 g2) o]) := by
  intro φ hφ
  obtain ⟨I, φ1, φ2, hI, e1, e2, rfl⟩ := formula_since.1 hφ
  obtain ⟨L1, ψ1, hL1, hψ1, hfv1, hn1, hw1, hr1⟩ := h1 φ1 e1
  obtain ⟨L2, ψ2, hL2, hψ2, hfv2, hn2, hw2, hr2⟩ := h2 φ2 e2
  have hL12 : letsB (S := S) N (l1 ++ l2) = some (L1 ++ L2) := by rw [letsB_append, hL1, hL2]; rfl
  have hev : F.freeEv (F.mk (.since s itv f f2) info) = F.freeEv f ++ F.freeEv f2 := rfl
  rw [hev] at hap ⊢
  rw [evs_append]
  have hnd12 : ((l1 ++ l2).map (·.name)).Nodup := by
    rw [List.map_append] at hnd; exact (List.nodup_append.1 hnd).1
  obtain ⟨hw, hn, hr⟩ := combine Set.subset_union_left Set.subset_union_right (nodup_lnames hinj hL12 hnd12)
    (by rw [← evs_append]; exact evs_apart hinj hL12 hap) hw1 hw2 hn1 hn2 hr1 hr2
  set cols := (fv g1).filter (fv g2).contains
  have hB : formula N (dummy (.since s itv g1 g2)) = some (.since I ψ1 ψ2) :=
    formula_since.2 ⟨I, ψ1, ψ2, hI, hψ1, hψ2, rfl⟩
  have hL : letsB (S := S) N (l1 ++ l2 ++ [liftDef "Since" n cols (.since s itv g1 g2) o]) =
      some (L1 ++ L2 ++ [(N.ev ("Since" ++ toString n), cols.map N.var, .since I ψ1 ψ2)]) := by
    rw [letsB_append, hL12, letsB_single (letB_lift "Since" n cols _ o hB)]; rfl
  have hE := last_apart hinj hL12 hnd
  simp only [liftDef] at hE
  have hfvB : (UFormula.since I ψ1 ψ2).fv = {x | x ∈ cols.map N.var} := by
    rw [fv_since, hfvc1 ψ1 hψ1, hfvc2 ψ2 hψ2, since_cols hs]
  obtain ⟨hw', hn', hfv'', hr'⟩ := lift_step (φ := .since I φ1 φ2) (B := .since I ψ1 ψ2) _ (cols.map N.var) hw hn
    (fun σ hno => rel_since (extL_τ _ σ) (hr σ hno).1 (hr σ hno).2) hfvB
    (by rw [fv_since, fv_since, hfv1, hfv2]) hE (by rw [hι, List.length_map])
  exact ⟨_, _, hL, formula_liftPred "Since" n cols, hfv'', hn', hw', hr'⟩

/-- Extending by the pulled body agrees with extending by the body, off the body's lets. -/
theorem flet_agree {Voc : Vocabulary} (La : List (LetB Voc)) (σ : Str Voc.toSignature) (E : Voc.ℰ)
    (xs : List Voc.𝕍) {A A' : UFormula Voc} (hfv : A'.fv = A.fv) (hr : Rel (extL La σ) σ A A') :
    Agree ((extL La σ).extend E xs A'.fv (fun v j => A'.sat (extL La σ) v j))
      (σ.extend E xs A.fv (fun v j => A.sat σ v j)) {x | x ∉ lnames La} := by
  refine ⟨extL_τ La σ, fun i ev he => ?_⟩
  simp only [Str.extend, Set.mem_union, Set.mem_setOf_eq]
  rw [extL_other La σ i ev he, hfv]
  refine or_congr Iff.rfl (and_congr Iff.rfl (exists_congr fun v' => ?_))
  constructor
  · rintro ⟨hc, hm, hs⟩; exact ⟨hc, hm, (hr v' hc i).1 hs⟩
  · rintro ⟨hc, hm, hs⟩; exact ⟨hc, hm, (hr v' hc i).2 hs⟩

/-- A user's let, as `pullLets` keeps it. -/
def userDef (e : String) (ty : Enftype) (vars : List (ν × Option Efc.Ty)) (a' : G ν) : LetDef ν :=
  ⟨e, some ty, vars, a', a'⟩

theorem formula_flet {e : String} {ty : Enftype} {vars : List (ν × Option Efc.Ty)} {a b : G ν} {i : Unit}
    {φ : UFormula S.voc} :
    formula N (F.mk (.flet e ty vars a b) i) = some φ ↔
      ∃ A B, formula N a = some A ∧ formula N b = some B ∧ φ = .letin (N.ev e) (vars.map fun p => N.var p.1) A B := by
  simp only [formula, form, Option.bind_eq_bind]
  cases formula (S := S) N a <;> cases formula (S := S) N b <;> simp [eq_comm]

/-- **A user's let**, kept as a let. -/
theorem good_flet (hinj : Function.Injective N.ev) {e : String} {ty : Enftype} {vars : List (ν × Option Efc.Ty)}
    {a b a' g : G ν} {la lb : List (LetDef ν)} (info : Unit) (ha : PullGood S N a a' la) (hb : PullGood S N b g lb)
    (hnd : ((la ++ userDef e ty vars a' :: lb).map (·.name)).Nodup)
    (hap : ∀ d ∈ la ++ userDef e ty vars a' :: lb, d.name ∉ F.freeEv (F.mk (.flet e ty vars a b) info)) :
    PullGood S N (.mk (.flet e ty vars a b) info) g
      (la ++ userDef e ty vars a' :: lb) := by
  intro φ hφ
  obtain ⟨A, Bφ, eA, eB, rfl⟩ := formula_flet.1 hφ
  obtain ⟨La, A', hLa, hA', hfvA, hnA, hwA, hrA⟩ := ha A eA
  obtain ⟨Lb, ψ, hLb, hψ, hfvB, hnB, hwB, hrB⟩ := hb Bφ eB
  set E := N.ev e
  set xs := vars.map fun p => N.var p.1
  have hev : F.freeEv (F.mk (.flet e ty vars a b) info) = F.freeEv a ++ (F.freeEv b).filter (· != e) := rfl
  rw [hev] at hap ⊢
  have hd : letB (S := S) N (userDef e ty vars a') =
      some (E, xs, A') := by simp [letB, userDef, hA', E, xs]
  have hL : letsB (S := S) N (la ++ userDef e ty vars a' :: lb) =
      some (La ++ (E, xs, A') :: Lb) := by
    rw [letsB_append, hLa]; simp only [letsB, List.mapM_cons, hd]; simp only [letsB] at hLb; simp [hLb, pure]
  have hndL := nodup_lnames hinj hL hnd
  -- names facts
  have hEa : E ∉ lnames La := by
    intro h; obtain ⟨d, hd', he⟩ := (mem_lnames hLa).1 h
    have := hinj he
    simp only [List.map_append, List.map_cons] at hnd
    exact (List.nodup_append.1 hnd).2.2 d.name (List.mem_map_of_mem hd') e List.mem_cons_self this
  have hEb : E ∉ lnames Lb := by
    intro h; obtain ⟨d, hd', he⟩ := (mem_lnames hLb).1 h
    have := hinj he
    simp only [List.map_append, List.map_cons] at hnd
    have hm : d.name ∈ lb.map (·.name) := List.mem_map_of_mem hd'
    rw [this] at hm
    exact (List.nodup_cons.1 (List.nodup_append.1 hnd).2.1).1 hm
  have hab : ∀ x ∈ lnames Lb, x ∉ lnames La := by
    intro x hxb hxa
    obtain ⟨d1, hd1, rfl⟩ := (mem_lnames hLb).1 hxb
    obtain ⟨d2, hd2, he⟩ := (mem_lnames hLa).1 hxa
    have := hinj he
    simp only [List.map_append, List.map_cons] at hnd
    exact (List.nodup_append.1 hnd).2.2 d2.name (List.mem_map_of_mem hd2) d1.name
      (List.mem_cons_of_mem _ (List.mem_map_of_mem hd1)) this
  have hFb : ∀ x ∈ evs N (F.freeEv b), x = E ∨ x ∈ evs N (F.freeEv a ++ (F.freeEv b).filter (· != e)) := by
    rintro x ⟨s, hs, rfl⟩
    by_cases hse : s = e
    · exact .inl (by rw [hse])
    · exact .inr ⟨s, List.mem_append_right _ (List.mem_filter.2 ⟨hs, by simpa using hse⟩), rfl⟩
  have hapF := evs_apart hinj hL hap
  set Fs := evs N (F.freeEv a ++ (F.freeEv b).filter (· != e))
  have hmemL : ∀ x, x ∈ lnames (La ++ (E, xs, A') :: Lb) ↔ x ∈ lnames La ∨ x = E ∨ x ∈ lnames Lb := by
    intro x
    simp only [lnames, List.map_append, List.map_cons, Set.mem_setOf_eq, List.mem_append, List.mem_cons]
  have hFa : evs N (F.freeEv a) ⊆ Fs := by
    show _ ⊆ evs N _; rw [evs_append]; exact Set.subset_union_left
  refine ⟨_, ψ, hL, hψ, hfvB, ?_, ?_, ?_⟩
  · intro x hx
    rcases hnB hx with hx | hx
    · rcases hFb x hx with rfl | hx
      · exact .inr ((hmemL _).2 (.inr (.inl rfl)))
      · exact .inl hx
    · exact .inr ((hmemL _).2 (.inr (.inr hx)))
  · refine WfL.append (hwA.mono hFa) ⟨fun x hx => ?_, hwB.mono fun x hx => ?_⟩
    · rcases hnA hx with hx | hx
      · exact .inl (hFa hx)
      · exact .inr hx
    · rcases hFb x hx with rfl | hx
      · exact .inr rfl
      · exact .inl (.inl hx)
  · intro σ hno v hv i
    have hnoA : NoEv σ (lnames La) := fun j ev hev he => hno j ev hev ((hmemL _).2 (.inl he))
    have hnoB : NoEv σ (lnames Lb) := fun j ev hev he => hno j ev hev ((hmemL _).2 (.inr (.inr he)))
    have hnoB' := noEv_extend hnoB E hEb xs A.fv (fun v' j => A.sat σ v' j)
    have hag := flet_agree La σ E xs hfvA (hrA σ hnoA)
    have hag' := hag.mono (G' := evs N (F.freeEv b) ∪ lnames Lb) (by
      rintro x (hx | hx)
      · rcases hFb x hx with rfl | hx
        · exact hEa
        · exact fun h => hapF x hx ((hmemL _).2 (.inl h))
      · exact hab x hx)
    have hext := ext_agree Lb hag' hwB
    rw [extL_append]
    simp only [extL, UFormula.sat]
    rw [hext.sat ψ hnB v i]
    exact hrB _ hnoB' v hv i

theorem allExists_len : ∀ (h : G ν), (allExists h).1.length = (allExists h).2.length
  | .mk (.exists x g) _ => by simp only [allExists, List.length_cons, allExists_len g]
  | .mk (.TT) _ | .mk .FF _ | .mk (.eqConst ..) _ | .mk (.pred ..) _ | .mk (.pred' ..) _
  | .mk (.flet ..) _ | .mk (.flet' ..) _ | .mk (.agg ..) _ | .mk (.top ..) _ | .mk (.neg ..) _
  | .mk (.and ..) _ | .mk (.or ..) _ | .mk (.imp ..) _ | .mk (.forall ..) _ | .mk (.prev ..) _
  | .mk (.next ..) _ | .mk (.once ..) _ | .mk (.eventually ..) _ | .mk (.historically ..) _
  | .mk (.always ..) _ | .mk (.since ..) _ | .mk (.until ..) _ | .mk (.type ..) _
  | .mk (.label ..) _ => rfl

theorem names_exB {Voc : Vocabulary} : ∀ (B : List Voc.𝕍) (φ : UFormula Voc), (exB B φ).names = φ.names
  | [], _ => rfl
  | x :: B, φ => by rw [exB_cons]; exact names_exB B φ

theorem allExists_formula : ∀ (h : G ν), (allExists h).2 ≠ [] → ∀ φ : UFormula S.voc, formula N h = some φ →
    ∃ φb, formula N (allExists h).2.getLast! = some φb ∧ φ = exB ((allExists h).1.map N.var) φb
  | .mk (.exists x g) i, _, φ, hφ => by
    simp only [formula, form, Option.bind_eq_bind] at hφ
    cases hg : formula (S := S) N g with
    | none => simp [hg] at hφ
    | some φg =>
      simp only [hg, Option.bind_some, Option.some.injEq] at hφ; subst hφ
      simp only [allExists]
      by_cases hn : (allExists g).2 = []
      · have h1 : (allExists g).1 = [] := List.eq_nil_of_length_eq_zero (by rw [allExists_len, hn]; rfl)
        simp only [hn, h1, getLast!_one, List.map_cons, List.map_nil]
        exact ⟨φg, hg, rfl⟩
      · obtain ⟨φb, hb, rfl⟩ := allExists_formula g hn φg hg
        rw [getLast!_cons' _ hn]
        exact ⟨φb, hb, rfl⟩
  | .mk (.TT) _, h, _, _ | .mk .FF _, h, _, _ | .mk (.eqConst ..) _, h, _, _ | .mk (.pred ..) _, h, _, _
  | .mk (.pred' ..) _, h, _, _ | .mk (.flet ..) _, h, _, _ | .mk (.flet' ..) _, h, _, _
  | .mk (.agg ..) _, h, _, _ | .mk (.top ..) _, h, _, _ | .mk (.neg ..) _, h, _, _ | .mk (.and ..) _, h, _, _
  | .mk (.or ..) _, h, _, _ | .mk (.imp ..) _, h, _, _ | .mk (.forall ..) _, h, _, _ | .mk (.prev ..) _, h, _, _
  | .mk (.next ..) _, h, _, _ | .mk (.once ..) _, h, _, _ | .mk (.eventually ..) _, h, _, _
  | .mk (.historically ..) _, h, _, _ | .mk (.always ..) _, h, _, _ | .mk (.since ..) _, h, _, _
  | .mk (.until ..) _, h, _, _ | .mk (.type ..) _, h, _, _ | .mk (.label ..) _, h, _, _ => by
    simp [allExists] at h

theorem addBack_formula {b' : G ν} {ψb : UFormula S.voc} (hb : formula N b' = some ψb) :
    ∀ (xs : List ν) (fs : List (G ν)), xs.length = fs.length →
      formula N (addBackExists b' xs fs) = some (exB (xs.map N.var) ψb)
  | [], [], _ => by simp only [addBackExists, List.zip_nil_left, List.foldr_nil]; exact hb
  | x :: xs, f :: fs, hl => by
    have ih := addBack_formula hb xs fs (by simpa using hl)
    simp only [addBackExists, List.zip_cons_cons, List.foldr_cons] at ih ⊢
    simp only [formula, form, Option.bind_eq_bind] at ih ⊢
    rw [ih]; rfl
  | [], _ :: _, hl | _ :: _, [], hl => by simp at hl

theorem formula_mk_form (g : G ν) (i : Unit) : formula (S := S) N (.mk g.form i) = formula N g := by
  cases g; rfl

/-- **`∃`**: the body of the `∃` chain pulled, then the chain lifted. -/
theorem good_exists (hinj : Function.Injective N.ev) {x : ν} {f b' : G ν} {lb : List (LetDef ν)} {n1 : Nat}
    (info : Unit) (h : PullGood S N (allExists (.mk (.exists x f) info)).2.getLast! b' lb)
    (hfvc : ∀ φ : UFormula S.voc, formula N (F.mk (.exists x f) info) = some φ →
      φ.fv = {y | ∃ z ∈ fv (F.mk (.exists x f) info), N.var z = y})
    (hnd : ((lb ++ [existsDef n1 (.mk (.exists x f) info) b']).map (·.name)).Nodup)
    (hι : S.voc.ι (N.ev ("Exists" ++ toString n1)) = (fv (F.mk (.exists x f) info)).length) :
    PullGood S N (.mk (.exists x f) info) (liftPred "Exists" n1 (fv (F.mk (.exists x f) info)))
      (lb ++ [existsDef n1 (.mk (.exists x f) info) b']) := by
  intro φ hφ
  set form : G ν := .mk (.exists x f) info
  have hne : (allExists form).2 ≠ [] := by simp [form, allExists]
  obtain ⟨φb, hb, rfl⟩ := allExists_formula form hne φ hφ
  obtain ⟨Lb, ψb, hLb, hψb, hfvb, hnb, hwb, hrb⟩ := h φb hb
  have hevq : F.freeEv (allExists form).2.getLast! = F.freeEv form := allExists_inv F.freeEv (fun _ _ _ => rfl) _ hne
  rw [hevq] at hnb hwb
  set ys := (allExists form).1.map N.var
  have hB : formula (S := S) N (existsDef n1 form b').body = some (exB ys ψb) := by
    simp only [existsDef, formula_mk_form]
    exact addBack_formula hψb _ _ (allExists_len form)
  have hd : letB (S := S) N (existsDef n1 form b') = some (N.ev ("Exists" ++ toString n1), (fv form).map N.var, exB ys ψb) := by
    simp only [letB, hB, Option.bind_eq_bind, Option.bind_some]
    simp [existsDef, List.map_map]
  have hL : letsB (S := S) N (lb ++ [existsDef n1 form b']) =
      some (Lb ++ [(N.ev ("Exists" ++ toString n1), (fv form).map N.var, exB ys ψb)]) := by
    rw [letsB_append, hLb, letsB_single hd]; rfl
  have hE := last_apart hinj hLb hnd
  simp only [existsDef] at hE
  have hφfv := hfvc _ hφ
  have hfvB : (exB ys ψb).fv = {z | z ∈ (fv form).map N.var} := by
    rw [fv_exB, hfvb, ← fv_exB, hφfv, fv_list_set]
  obtain ⟨hw', hn', hfv'', hr'⟩ := lift_step (φ := exB ys φb) (B := exB ys ψb) _ ((fv form).map N.var) hwb
    (by rw [names_exB]; exact hnb) (fun σ hno => rel_exB ys (hrb σ hno)) hfvB
    (by rw [fv_exB, fv_exB, hfvb]) hE (by rw [hι, List.length_map])
  exact ⟨_, _, hL, formula_liftPred "Exists" n1 (fv form), hfv'', hn', hw', hr'⟩

theorem names_qU {Voc : Vocabulary} : ∀ (qs : List (Bool × Voc.𝕍)) (φ : UFormula Voc), (qU qs φ).names = φ.names
  | [], _ => rfl
  | (b, x) :: qs, φ => by cases b <;> simp only [qU, quant] <;> simp [UFormula.names, names_qU qs φ]

theorem allForall_formula : ∀ (h : G ν) (φ : UFormula S.voc), formula N h = some φ →
    ∃ φb, formula N (allForall h).2 = some φb ∧ φ = qU ((allForall h).1.map fun y => (true, N.var y)) φb
  | .mk (.forall x g) i, φ, hφ => by
    simp only [formula, form, Option.bind_eq_bind] at hφ
    cases hg : formula (S := S) N g with
    | none => simp [hg] at hφ
    | some φg =>
      simp only [hg, Option.bind_some, Option.some.injEq] at hφ; subst hφ
      obtain ⟨φb, hb, rfl⟩ := allForall_formula g φg hg
      exact ⟨φb, hb, rfl⟩
  | .mk (.TT) _, φ, h | .mk .FF _, φ, h | .mk (.eqConst ..) _, φ, h | .mk (.pred ..) _, φ, h
  | .mk (.pred' ..) _, φ, h | .mk (.flet ..) _, φ, h | .mk (.flet' ..) _, φ, h | .mk (.agg ..) _, φ, h
  | .mk (.top ..) _, φ, h | .mk (.neg ..) _, φ, h | .mk (.and ..) _, φ, h | .mk (.or ..) _, φ, h
  | .mk (.imp ..) _, φ, h | .mk (.exists ..) _, φ, h | .mk (.prev ..) _, φ, h | .mk (.next ..) _, φ, h
  | .mk (.once ..) _, φ, h | .mk (.eventually ..) _, φ, h | .mk (.historically ..) _, φ, h
  | .mk (.always ..) _, φ, h | .mk (.since ..) _, φ, h | .mk (.until ..) _, φ, h | .mk (.type ..) _, φ, h
  | .mk (.label ..) _, φ, h => ⟨φ, h, rfl⟩

theorem foldr_ex_formula (b : G ν) : ∀ (ys : List ν),
    formula (S := S) N (ys.foldr (fun y g => F.mk (.exists y g) ()) b) = (formula N b).map (exB (ys.map N.var))
  | [] => by simp only [List.foldr_nil, List.map_nil]; cases formula (S := S) N b <;> rfl
  | y :: ys => by
    have ih := foldr_ex_formula b ys
    simp only [List.foldr_cons]
    simp only [formula, form, Option.bind_eq_bind] at ih ⊢
    rw [ih]
    cases formula (S := S) N b <;> rfl

/-- `forallForm` means the `∀`. -/
theorem forallForm_formula {x : ν} {f : G ν} {info : Unit} {φ : UFormula S.voc}
    (hφ : formula N (F.mk (.forall x f) info) = some φ) :
    ∃ φ', formula N (forallForm x f) = some φ' ∧ Equiv φ' φ ∧ φ'.names = φ.names := by
  have hφ' : formula N (dummy (.forall x f)) = some φ := by cases info; exact hφ
  obtain ⟨φb, hb, rfl⟩ := allForall_formula _ φ hφ'
  set ys := (allForall (dummy (.forall x f))).1
  refine ⟨.neg (exB (ys.map N.var) (.neg φb)), ?_, ?_, ?_⟩
  · have e0 : formula (S := S) N (forallForm x f) =
        (formula N (ys.foldr (fun y g => F.mk (.exists y g) ()) (F.mk (.neg (allForall (dummy (.forall x f))).2) ()))).bind
          fun ψ => some (.neg ψ) := by
      simp only [forallForm, dummy, ys]; rfl
    rw [e0, foldr_ex_formula]
    have e2 : formula (S := S) N (F.mk (.neg (allForall (dummy (.forall x f))).2) ()) = some (.neg φb) := by
      simp only [formula, form, Option.bind_eq_bind] at hb ⊢; rw [hb]; rfl
    rw [e2]; rfl
  · have h1 := neg_qU (ys.map fun y => (true, N.var y)) (.neg φb)
    have e1 : negq (Voc := S.voc) (ys.map fun y => (true, N.var y)) = (ys.map N.var).map fun y => (false, y) := by
      simp [negq]
    rw [e1] at h1
    exact h1.trans (qU_congr _ (neg_neg φb))
  · simp [UFormula.names, names_exB, names_qU]

/-- **`∀`**, which `pullLets` rewrites to `¬∃¬`. -/
theorem good_forall {x : ν} {f g : G ν} {lets : List (LetDef ν)} (info : Unit)
    (h : PullGood S N (forallForm x f) g lets) : PullGood S N (.mk (.forall x f) info) g lets := by
  intro φ hφ
  obtain ⟨φ', h', he, hn⟩ := forallForm_formula hφ
  obtain ⟨L, ψ, hL, hψ, hfv, hnm, hw, hr⟩ := h φ' h'
  have hev : F.freeEv (forallForm x f) = F.freeEv (F.mk (.forall x f) info) :=
    forallForm_inv F.freeEv (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ => rfl) x f info
  rw [hev] at hnm hw
  exact ⟨L, ψ, hL, hψ, hfv.trans he.1, hnm, hw,
    fun σ hno => rel_equiv (fun v i => he.2 σ v i) he.1 (hr σ hno)⟩

end EnfflashVerified.Front
