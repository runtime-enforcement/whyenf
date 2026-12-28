/-
  The assumptions of `engine_correct` do not contradict each other.  They hold for

      table t(x) [window 0 5] := add {a(x)};
      section fixpoint;
      rule +b(x) := trigger {t(x)};

  which causes `b(x)` whenever `a(x)` has happened within 5 time units.
-/
import EnfflashCore.EngineRun

namespace EnfflashCore.Example
open Aeneas Aeneas.Std Result
open enfflash_core enfflash_core.eval enfflash_core.table enfflash_core.engine

variable {R V : Type}

def vec {α : Type} (l : List α) (h : l.length ≤ 100 := by simp) : alloc.vec.Vec α :=
  .from l (by have : (100 : ℕ) ≤ Usize.max := by scalar_tac
              omega)

@[simp] theorem vec_val {α : Type} (l : List α) (h : l.length ≤ 100) : (vec l h).val = l := by
  simp [vec]

/-- `p(x)`, for the events `a = 0` and `b = 1`, the table `t = 2`, and the variable `x = 0`. -/
def clause (p : U32) : eval.Clause V :=
  ⟨vec [vec [eval.Atom.Pred p (vec [eval.Arg.Var 0#u32])]], .True⟩

def rule : engine.Rule V := ⟨true, 1#u32, .Cons (.Var 0#u32) .Nil, .Now, clause 2#u32⟩

def prog : engine.Program V where
  defs := vec [.Table 2#u32 (vec [0#u32]) (clause 0#u32) none]
  sections := vec [⟨true, vec [rule]⟩]
  readers := vec [vec [0#usize], vec [], vec []]
  excuses := vec [vec []]

variable (S : Sem V)

/-- The same in the syntax of the semantics. -/
def clause' (p : U32) : Draft.Clause S.voc.toNames :=
  .guarded ⟨⟨.pred p [.var 0#u32], []⟩, []⟩ (some .tt)

def rule' : Draft.Item S.voc.toNames := .rule none .plus 1#u32 [.var 0#u32] none none (clause' S 2#u32) .tt

def prog' (ty : Draft.Ty) : Ext.XProgram S.voc where
  prog := ⟨[], none, [], [],
    [.table none false 2#u32 [⟨0#u32, ty⟩] (some (0, some 5)) (clause' S 0#u32) none, .sec .fixpoint, rule' S]⟩
  excuse := fun _ => 0
  applies := fun _ _ _ => False
  fixed := fun _ => ∅

def setup (cells : R → List V) (t : Table V R) : Setup R V where
  S := S
  cells := cells
  prog := prog
  kinds := [.Rows t, .Rows t, .Rows t]
  ts := []
  ar := fun _ => 1
  win := fun p => if p = 2#u32 then some (0, some 5) else none

theorem clauseIs (p : U32) : ClauseIs S (clause p) (clause' S p) := by
  intro RI
  symm
  exact clauseSem_guarded RI (clause p) ⟨⟨.pred p [.var 0#u32], []⟩, []⟩ (by
    simp [clause, Draft.NList.toList, Atom.abs, Arg.abs])
    ⟨fun _ _ h => h.elim, fun _ _ _ h => h.elim⟩

theorem creads_clause (p q : U32) (h : q ∈ creads (clause (V := V) p)) : q = p := by
  rcases h with ⟨κ, hκ, args, ha⟩ | h
  · simp [clause] at hκ
    subst hκ
    simp at ha
    exact ha.1
  · exact h.elim

theorem clauseOk (p : U32) : ClauseOk S (clause p) := by
  intro h; simp [clause] at h

theorem isEvent (cells : R → List V) (t : Table V R) {p : U32} (h : p = 0#u32 ∨ p = 1#u32) :
    IsEvent (setup S cells t) p := by
  refine ⟨⟨t, by rcases h with rfl | rfl <;> rfl⟩, fun d hd => ?_⟩
  simp [setup, prog] at hd
  subst hd
  rcases h with rfl | rfl <;> simp [defName]

theorem readsOk (cells : R → List V) (t : Table V R) {p : U32} (h : p = 0#u32 ∨ p = 2#u32) :
    ReadsOk S (setup S cells t).kinds (setup S cells t).kinds.length (clause p) := by
  refine ⟨fun κ hκ q args ha => ?_, fun q hq => hq.elim, trivial⟩
  have := creads_clause p q (.inl ⟨κ, hκ, args, ha⟩)
  subst this
  exact ⟨t, by rcases h with rfl | rfl <;> rfl⟩

theorem good (cells : R → List V) (t : Table V R) : Good (setup S cells t) := by
  have hdef : ∀ {i : ℕ} {d}, (setup S cells t).prog.defs.val[i]? = some d →
      i = 0 ∧ d = .Table 2#u32 (vec [0#u32]) (clause 0#u32) none := by
    intro i d h
    cases i with
    | zero => simp [setup, prog] at h; exact ⟨rfl, h.symm⟩
    | succ i => simp [setup, prog] at h
  have hno : ∀ (q : ℕ) a c, (setup S cells t).kinds[q]? ≠ some (Relation.Test a c) := by
    intro q a c h
    rcases q with _ | _ | _ | q <;> simp [setup] at h
  refine ⟨by simp [setup], ?_, trivial, ?_, fun p a c h => absurd h (hno _ _ _), ?_, ?_, ?_, by simp [setup, prog],
    ?_, ?_, ?_, ?_, ?_⟩
  · intro q a c
    exact ⟨fun h => by simp [setup] at h, fun ⟨a', _, h⟩ => absurd h (hno _ _ _)⟩
  · intro d hd
    obtain ⟨i, hi⟩ := List.getElem?_of_mem hd
    obtain ⟨_, rfl⟩ := hdef hi
    exact ⟨t, rfl⟩
  · intro d hd c hc
    obtain ⟨i, hi⟩ := List.getElem?_of_mem hd
    obtain ⟨_, rfl⟩ := hdef hi
    simp only [defClauses, List.mem_singleton] at hc; subst hc
    exact readsOk S cells t (.inl rfl)
  · intro cs hcs c hc
    simp [setup, prog] at hcs
    subst hcs; simp at hc
  · intro rs hrs j hj
    simp [setup, prog] at hrs
    rcases hrs with rfl | rfl | rfl <;> simp at hj
    subst hj; simp [setup, prog]
  · intro i j d d' hi hj _
    rw [(hdef hi).1, (hdef hj).1]
  · intro d hd
    obtain ⟨i, hi⟩ := List.getElem?_of_mem hd
    obtain ⟨_, rfl⟩ := hdef hi
    exact ⟨by simp [setup], clauseOk S _, by simp⟩
  · intro i d q p rs hi hq hp hrs
    obtain ⟨rfl, rfl⟩ := hdef hi
    have hq : q = 0#u32 := by
      rcases hq with hq | ⟨c, hc, _⟩
      · exact creads_clause _ _ hq
      · cases hc
    subst hq
    cases hp with
    | refl =>
      simp [setup, prog] at hrs
      subst hrs; exact ⟨0#usize, by simp, rfl⟩
    | step h => simp [setup] at h
  · intro i d rs hi _ hrs j hj
    obtain ⟨rfl, rfl⟩ := hdef hi
    simp [setup, prog, defName] at hrs
    subst hrs; simp at hj
  · intro p f h
    obtain ⟨q, hq⟩ : ∃ q : ℕ, q = p.val := ⟨_, rfl⟩
    rw [← hq] at h
    rcases q with _ | _ | _ | q <;> simp [setup] at h

theorem defs_eq (ty : Draft.Ty) : defsOf (prog' S ty).prog =
    [(2#u32, .table none false 2#u32 [⟨0#u32, ty⟩] (some (0, some 5)) (clause' S 0#u32) none)] := rfl

theorem ordered (ty : Draft.Ty) (T : Draft.Tables S.voc) (τ : ℕ) :
    Ordered ((defsOf (prog' S ty).prog).map fun d => itemDefn T τ d.1 d.2) := by
  rw [defs_eq]
  refine ⟨?_, by simp, trivial⟩
  rintro (h | ⟨c, hc, _⟩)
  · have h02 : (2#u32 : U32) ≠ 0#u32 := by simp
    rcases h with ⟨κ, hκ, γ, hγ, h⟩ | ⟨f, hf, h⟩
    · cases List.mem_singleton.1 hκ
      cases List.mem_singleton.1 hγ
      exact h02 h
    · cases hf; exact h.elim
  · cases hc

theorem programIs (cells : R → List V) (t : Table V R) (ty : Draft.Ty) :
    ProgramIs (setup S cells t) (prog' S ty) := by
  have hitem : ItemIs S (some (0, some 5)) (.Table 2#u32 (vec [0#u32]) (clause 0#u32) none)
      (.table none false 2#u32 [⟨0#u32, ty⟩] (some (0, some 5)) (clause' S 0#u32) none) :=
    ⟨rfl, by simp [ColsAre], clauseIs S _, rfl, trivial⟩
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro x hx
    have hx := List.mem_singleton.1 hx
    subst hx
    exact Or.inl ⟨.Table 2#u32 (vec [0#u32]) (clause 0#u32) none, by simp [setup, prog], rfl, hitem⟩
  · intro d hd
    simp [setup, prog] at hd
    subst hd
    exact ⟨_, List.mem_singleton.2 rfl, hitem⟩
  · intro t ht; simp [setup] at ht
  · exact ordered S ty
  · intro i cs hi RI E
    cases i with
    | zero =>
      simp [setup, prog] at hi
      subst hi; simp [prog']
    | succ i => simp [setup, prog] at hi
  · intro cs hcs c hc
    simp [setup, prog] at hcs
    subst hcs; simp at hc
  · intro p
    show (∅ : Set (List V)) = fixedRows (setup S cells t) p
    unfold fixedRows
    split
    · rename_i f h
      have := List.mem_of_getElem? h
      simp [setup] at this
    · rfl
  · show List.Forall₂ _ (vec [_]).val [(Draft.SecKind.fixpoint, [rule' S])]
    rw [vec_val]
    refine .cons ⟨rfl, ?_⟩ .nil
    show List.Forall₂ _ (vec [rule]).val _
    rw [vec_val]
    exact .cons ⟨rfl, rfl, rfl, trivial, clauseIs S _⟩ .nil
  · intro s hs r hr
    simp [setup, prog] at hs
    subst hs
    simp at hr
    subst hr
    exact ⟨clauseOk S _, isEvent S cells t (Or.inr rfl), rfl, ⟨trivial, trivial⟩, readsOk S cells t (.inr rfl), by simp [rule]⟩

theorem windowsAre (cells : R → List V) (t : Table V R) :
    WindowsAre (setup S cells t) [(2#u32, 0#u64, some 5#u64)] := by
  refine ⟨?_, ?_⟩
  · intro w hw
    rw [List.mem_singleton] at hw
    subst hw
    exact ⟨⟨_, _, _, by simp [setup, prog]; exact ⟨rfl, rfl, rfl⟩⟩, by simp, by simp [setup]⟩
  · intro p xs a r hd h
    simp [setup, prog] at hd
    exact absurd hd.1.symm (h _ (List.mem_singleton.2 rfl))

end EnfflashCore.Example
