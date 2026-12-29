/-
  **The solutions of `Enf.aux` are the derivations that `replay` accepts**, for the formulas of `Total` (no quantifier, no future): each
  solution has the clauses that `replay` rebuilds, and each derivation by the rules (`By`) is among the solutions. So the clauses of a
  rule are known: they are those of `replay`.
-/
import Proof.New.Typing.Rules
import Mathlib.Data.List.Forall2
open Efc Efc.Enf

namespace AuxRules
variable {ctx : Ctx} {m : LetMap}

/-- What is asked of the constraints of the solutions that are looked for: nothing (`trivial`), or that an assignment of types satisfies
    them (Sat.lean). -/
class CC where
  C : Constr → Prop
  tt : C .TT
  conj : ∀ {cs}, (∀ c ∈ cs, C c) → C (.conj cs)

def CC.trivial : CC := ⟨fun _ => True, True.intro, fun _ => True.intro⟩

/-- `v` has a solution with the clauses `cs` and the derivation `d`, and a constraint as `CC` wants it. -/
def In [CC] (v : Sols) (cs : List Clause) (d : Deriv) : Prop := ∃ sols c, v = .possible sols ∧ (cs, c, d) ∈ sols ∧ CC.C c

/-- There is such a solution. -/
def GoodC [CC] (v : Sols) : Prop := ∃ cs d, In v cs d
/-- The constraint of an event, of type `et` in the signature, that is caused or suppressed (`t`). -/
def evC (e : String) (et t : Enftype) : Constr := .conj [.leq e et, .geq e t]

/-- A solution, whatever its constraint. -/
abbrev InT (v : Sols) (cs : List Clause) (d : Deriv) : Prop := @In CC.trivial v cs d

variable {cc : CC}
theorem In.triv {v cs d} (h : @In cc v cs d) : InT v cs d := by
  obtain ⟨sols, c, h1, h2, -⟩ := h; exact ⟨sols, c, h1, h2, True.intro⟩

theorem not_in_imp {e cs d} : ¬ In (.impossible e) cs d := fun ⟨_, _, h, _⟩ => by cases h

theorem in_possible {sols cs d} : In (.possible sols) cs d ↔ ∃ c, (cs, c, d) ∈ sols ∧ CC.C c :=
  ⟨fun ⟨_, c, h, hm⟩ => by cases h; exact ⟨c, hm⟩, fun ⟨c, h⟩ => ⟨_, c, rfl, h⟩⟩

/-- The names of `fixSols` on one list of clauses. -/
def fixC (m : LetMap) (cs : List Clause) : List Clause := (fixSols m [(cs, .TT, .leaf)]).head!.1

theorem in_map {v : Sols} {f : List Sol → List Sol} {g : List Clause → List Clause} {k : Deriv → Deriv}
    (hf : ∀ sols, ∀ s, s ∈ f sols ↔ ∃ s' ∈ sols, s.1 = g s'.1 ∧ s.2.1 = s'.2.1 ∧ s.2.2 = k s'.2.2) {cs d} :
    In (v.map f) cs d ↔ ∃ cs' d', In v cs' d' ∧ cs = g cs' ∧ d = k d' := by
  cases v with
  | impossible e => exact ⟨fun h => (not_in_imp h).elim, fun ⟨_, _, h, _⟩ => (not_in_imp h).elim⟩
  | possible sols =>
    rw [Verdict.map, in_possible]
    constructor
    · rintro ⟨c, h, hc⟩
      obtain ⟨⟨cs', c', d'⟩, h1, h2, h3, h4⟩ := (hf _ _).1 h
      exact ⟨cs', d', in_possible.2 ⟨c', h1, (show c = c' from h3) ▸ hc⟩, h2, h4⟩
    · rintro ⟨cs', d', h, rfl, rfl⟩
      obtain ⟨c, h, hc⟩ := in_possible.1 h
      exact ⟨c, (hf _ _).2 ⟨_, h, rfl, rfl, rfl⟩, hc⟩

theorem in_fix {v : Sols} {cs d} : In (v.map (fixSols m)) cs d ↔ ∃ cs', In v cs' d ∧ cs = fixC m cs' := by
  rw [in_map (g := fixC m) (k := id)]
  · simp
  · rintro sols ⟨a, b, c⟩
    simp only [fixSols, List.mem_map]
    constructor
    · rintro ⟨⟨a', b', c'⟩, h, h'⟩; cases h'; exact ⟨_, h, rfl, rfl, rfl⟩
    · rintro ⟨⟨a', b', c'⟩, h, h1, h2, h3⟩; exact ⟨_, h, by simp only [Prod.mk.injEq]; exact ⟨h1.symm, h2.symm, h3.symm⟩⟩

theorem in_wrap {v : Sols} {f cs d} : In (wrapS f v) cs d ↔ ∃ d', In v cs d' ∧ d = f d' := by
  unfold wrapS
  rw [in_map (g := id) (k := f)]
  · exact ⟨fun ⟨_, d', h, h1, h2⟩ => ⟨d', by rw [h1]; exact h, h2⟩, fun ⟨d', h, h2⟩ => ⟨_, d', h, rfl, h2⟩⟩
  · rintro sols ⟨a, b, c⟩
    simp only [List.mem_map]
    constructor
    · rintro ⟨⟨a', b', c'⟩, h, h'⟩; cases h'; exact ⟨_, h, rfl, rfl, rfl⟩
    · rintro ⟨⟨a', b', c'⟩, h, h1, h2, h3⟩; exact ⟨_, h, by simp only [Prod.mk.injEq]; exact ⟨h1.symm, h2.symm, h3.symm⟩⟩

theorem in_filter {v : Sols} {f cs d} : In (v.map (withFilter f)) cs d ↔ ∃ cs', In v cs' d ∧ cs = filterCls f cs' := by
  rw [in_map (g := filterCls f) (k := id)]
  · simp
  · rintro sols ⟨a, b, c⟩
    simp only [withFilter, List.mem_map]
    constructor
    · rintro ⟨⟨a', b', c'⟩, h, h'⟩; cases h'; exact ⟨_, h, rfl, rfl, rfl⟩
    · rintro ⟨⟨a', b', c'⟩, h, h1, h2, h3⟩; exact ⟨_, h, by simp only [Prod.mk.injEq]; exact ⟨h1.symm, h2.symm, h3.symm⟩⟩

theorem in_label {v : Sols} {s cs d} : In (addClauseLabel s v) cs d ↔
    ∃ cs', In v cs' d ∧ cs = cs'.map fun cl => { cl with labels := s :: cl.labels } := by
  unfold addClauseLabel
  rw [in_map (g := List.map fun cl => { cl with labels := s :: cl.labels }) (k := id)]
  · simp
  · rintro sols ⟨a, b, c⟩
    simp only [List.mem_map]
    constructor
    · rintro ⟨⟨a', b', c'⟩, h, h'⟩; cases h'; exact ⟨_, h, rfl, rfl, rfl⟩
    · rintro ⟨⟨a', b', c'⟩, h, h1, h2, h3⟩; exact ⟨_, h, by simp only [Prod.mk.injEq]; exact ⟨h1.symm, h2.symm, h3.symm⟩⟩

theorem in_disj {v w : Sols} {cs d} : In (v.disj w) cs d ↔ In v cs d ∨ In w cs d := by
  cases v <;> cases w <;> simp [Verdict.disj, in_possible, not_in_imp, or_and_right, exists_or]

theorem in_foldl {cs d} : ∀ {l : List Sols} {v : Sols}, In (l.foldl Verdict.disj v) cs d ↔ In v cs d ∨ ∃ w ∈ l, In w cs d
  | [], v => by simp
  | w :: l, v => by rw [List.foldl_cons, in_foldl, in_disj]; simp [or_assoc]

theorem in_disjs {l : List Sols} {cs d} : In (Verdict.disjs l) cs d ↔ ∃ w ∈ l, In w cs d := by
  cases l with
  | nil => simp [Verdict.disjs, not_in_imp]
  | cons v l => rw [Verdict.disjs, in_foldl]; simp

theorem mem_cartesian {α} : ∀ {ls : List (List α)} {ss : List α}, ss ∈ cartesian ls ↔ List.Forall₂ (· ∈ ·) ss ls
  | [], ss => by simp [cartesian]
  | l :: ls, ss => by
    simp only [cartesian, List.mem_flatMap, List.mem_map]
    constructor
    · rintro ⟨x, hx, ss', h, rfl⟩; exact .cons hx (mem_cartesian.1 h)
    · intro h; cases h with | cons hx h => exact ⟨_, hx, _, mem_cartesian.2 h, rfl⟩

/-- One solution of each. -/
theorem all_in {vs : List Sols} {ls} (h : Verdict.all vs = .possible ls) {ss : List Sol} :
    ss ∈ cartesian ls ↔ List.Forall₂ (fun s v => ∃ sols, v = .possible sols ∧ s ∈ sols) ss vs := by
  rw [mem_cartesian]
  induction vs generalizing ls ss with
  | nil => cases h; simp
  | cons v vs ih =>
    cases v with
    | impossible e => rw [Verdict.all] at h; split at h <;> cases h
    | possible xs =>
      rw [Verdict.all] at h
      split at h
      · rename_i ls' h'
        cases h
        constructor
        · intro h; cases h with | cons h1 h2 => exact .cons ⟨_, rfl, h1⟩ ((ih h').1 h2)
        · intro h; cases h with | cons h1 h2 => obtain ⟨_, h1, h3⟩ := h1; cases h1; exact .cons h3 ((ih h').2 h2)
      · cases h

/-- `s` is a solution of `v`, with a constraint as `CC` wants it. -/
def Pk [CC] (s : Sol) (v : Sols) : Prop := ∃ sols, v = .possible sols ∧ s ∈ sols ∧ CC.C s.2.1
theorem pk_iff {ss : List Sol} {vs : List Sols} : List.Forall₂ Pk ss vs ↔
    List.Forall₂ (fun s v => ∃ sols, v = .possible sols ∧ s ∈ sols) ss vs ∧ ∀ s ∈ ss, CC.C s.2.1 := by
  constructor
  · intro h
    induction h with
    | nil => exact ⟨.nil, by simp⟩
    | cons h _ ih => obtain ⟨sols, h1, h2, h3⟩ := h; exact ⟨.cons ⟨sols, h1, h2⟩ ih.1, by simpa using ⟨h3, by simpa using ih.2⟩⟩
  · rintro ⟨h, hc⟩
    induction h with
    | nil => exact .nil
    | cons h _ ih =>
      obtain ⟨sols, h1, h2⟩ := h
      exact .cons ⟨sols, h1, h2, hc _ (by simp)⟩ (ih fun s hs => hc s (List.mem_cons_of_mem _ hs))

theorem all_not {vs : List Sols} {e} (h : Verdict.all vs = .impossible e) {ss : List Sol} :
    ¬ List.Forall₂ (fun s v => ∃ sols, v = .possible sols ∧ s ∈ sols) ss vs := by
  induction vs generalizing e ss with
  | nil => cases h
  | cons v vs ih =>
    intro hf
    cases hf with
    | cons h1 h2 =>
      obtain ⟨sols, rfl, -⟩ := h1
      rw [Verdict.all] at h
      split at h
      · cases h
      · rename_i h'; exact ih h' h2

theorem mapM_attach' {α β} (l : List α) (g : α → Option β) : l.attach.mapM (fun x => g x.1) = l.mapM g := by
  rw [List.mapM_subtype (g := g) (fun _ _ => rfl), List.unattach_attach]

/-- The clauses of `.all ds`. -/
theorem replay_all {t} : ∀ {fs : List TF} {ds : List Deriv} {css : List (List Clause)},
    List.Forall₂ (fun (p : TF × Deriv) cs => replay ctx m t p.1 p.2 = some cs) (fs.zip ds) css →
    ((fs.zip ds).attach.mapM fun (x : {x // x ∈ fs.zip ds}) => replay ctx m t x.1.1 x.1.2) = some css := by
  intro fs ds css h
  rw [mapM_attach' (fs.zip ds) fun x => replay ctx m t x.1 x.2]
  generalize fs.zip ds = l at h
  induction h with
  | nil => rfl
  | cons h1 _ ih => rw [List.mapM_cons, h1, ih]; rfl

theorem in_single {cs c d cs' d'} : In (.possible [(cs, c, d)]) cs' d' ↔ CC.C c ∧ cs' = cs ∧ d' = d := by
  rw [in_possible]; simp only [List.mem_singleton, Prod.mk.injEq]
  exact ⟨fun ⟨_, ⟨a, b, e⟩, h⟩ => ⟨b ▸ h, a, e⟩, fun ⟨h, a, e⟩ => ⟨c, ⟨a, rfl, e⟩, h⟩⟩

/-- A let: `aux` gives one solution for each solution of the let, all with the same clauses. -/
theorem in_let {v : Sols} {cl : List Clause} {cs d} :
    In (v.map fun sols => sols.map fun s => (cl, s.2.1, Deriv.leaf)) cs d ↔ GoodC v ∧ cs = cl ∧ d = .leaf := by
  rw [in_map (g := fun _ => cl) (k := fun _ => .leaf)]
  · unfold GoodC; tauto
  · rintro sols ⟨a, b, c⟩
    simp only [List.mem_map]
    constructor
    · rintro ⟨⟨a', b', c'⟩, h, h'⟩; cases h'; exact ⟨_, h, rfl, rfl, rfl⟩
    · rintro ⟨⟨a', b', c'⟩, h, h1, h2, h3⟩; exact ⟨_, h, by simp only [Prod.mk.injEq]; exact ⟨h1.symm, h2.symm, h3.symm⟩⟩

theorem sig_ok {e p} (hs : ctx.sg.find? e = some (.pred p)) : sigEnftype ctx.sg e = .ok p.enftype := by
  unfold sigEnftype Sig.findExn; rw [hs]; rfl

end AuxRules
