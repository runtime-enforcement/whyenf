/-
  `join` (`enfflash/core/src/eval.rs`) computes `⋈ ⟦γ⟧_R`.
-/
import EnfflashCore.EvalMatch

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace EnfflashCore
open Aeneas Aeneas.Std Result ControlFlow
open enfflash_core enfflash_core.eval enfflash_core.table
open Classical

variable {R V F : Type} {S : Sem V}

/-! ### Unification -/

theorem agrees_spec (K : coll.Key V) (e : Env V) (x : U32) (v : V) :
    Ret (agrees K e x v) fun o => o = (envVal e x).map fun w => decide (v = w) := by
  unfold agrees
  refine (env_get_spec K e x).bind ?_
  rintro o rfl
  cases envVal e x with
  | none => exact ret_ok.2 rfl
  | some w => exact rgo (x := decide (v = w)) rfl (ret_ok.2 rfl)

theorem unify_spec (K : coll.Key V) (e : Env V) (x : U32) (v : V) :
    Ret (unify K e x v) fun r => (r.1 = true ↔ envVal e x = none ∨ envVal e x = some v) ∧
      (r.1 = true → envVal r.2 = Function.update (envVal e) x (some v)) := by
  unfold unify
  refine (agrees_spec K e x v).bind ?_
  rintro o rfl
  cases h : envVal e x with
  | none =>
    refine rgo (x := v) rfl ?_
    refine (env_bind_spec K e x v h).bind ?_
    intro e' he'
    exact ret_ok.2 ⟨by simp, fun _ => he'⟩
  | some w =>
    refine ret_ok.2 ⟨?_, ?_⟩
    · simp [eq_comm]
    · intro hv
      have hv : v = w := by simpa using hv
      subst hv
      rw [← h, Function.update_eq_self]

theorem unify_args_spec (K : coll.Key V) (e : Env V) (args : alloc.vec.Vec (eval.Arg V))
    (c : Slice V) (hl : c.val.length = args.val.length) :
    Ret (unify_args K e args c) fun r =>
      (r.1 = true → Binds (envVal e) args.val c.val (envVal r.2)) ∧
      (r.1 = false → ∀ E', ¬ Binds (envVal e) args.val c.val E') := by
  unfold unify_args unify_args_loop
  refine Ret.vec_loop args
    (fun n (e' : Env V) => Binds (envVal e) (args.val.take n) (c.val.take n) (envVal e')) _ ?_ ?_ ?_
  · intro e' i h hI
    unfold unify_args_loop.body
    simp only [(lt_len _ i).2 h, if_true]
    refine rgo (index_eq _ i h) ?_
    have hc : i.val < c.val.length := by omega
    have ha := List.take_append_getElem h
    have hcc := List.take_append_getElem hc
    -- what one argument does
    refine Ret.bind (p := fun r : Env V × Bool =>
      (r.2 = true → Binds (envVal e') [args.val[i.val]] [c.val[i.val]] (envVal r.1)) ∧
      (r.2 = false → ∀ E', ¬ Binds (envVal e') [args.val[i.val]] [c.val[i.val]] E')) ?_ ?_
    · cases hx : args.val[i.val] with
      | Var x =>
        refine rgo (slice_index_eq c i hc) ?_
        refine (unify_spec K e' x c.val[i.val]).bind ?_
        rintro ⟨b, e''⟩ ⟨h₁, h₂⟩
        refine ret_ok.2 ⟨fun hb => ?_, fun hb E' hE => ?_⟩
        · have hb : b = true := hb
          show Binds _ _ _ (envVal e'')
          rw [h₂ hb]
          exact binds_var (h₁.1 hb)
        · have hb : b = false := hb
          have : b = true := h₁.2 (binds_one hE)
          rw [hb] at this; cases this
      | Val v =>
        refine rgo (slice_index_eq c i hc) ?_
        refine rgo (x := decide (v = c.val[i.val])) rfl ?_
        refine ret_ok.2 ⟨fun hb => ?_, fun hb E' hE => ?_⟩
        · have hb : v = c.val[i.val] := by simpa using hb
          rw [← hb]; exact binds_val
        · have hb : v ≠ c.val[i.val] := by simpa using hb
          exact hb (binds_one hE)
    · rintro ⟨e'', b⟩ ⟨h₁, h₂⟩
      refine rgo_if (fun hb => ?_) (fun hb => ?_)
      · refine (ret_succ i).bind fun j hj => ret_ok.2 ⟨hj, ?_⟩
        rw [← ha, ← hcc]
        exact hI.snoc (h₁ hb)
      · refine ret_ok.2 ⟨fun h => (by cases h), fun _ E' hE => ?_⟩
        have hb : b = false := by simpa using hb
        -- the arguments up to `i` already disagree
        have hE₁ : ∃ E₂, Binds (envVal e) (args.val.take (i.val + 1)) (c.val.take (i.val + 1)) E₂ := by
          have hsplit : Binds (envVal e) (args.val.take (i.val + 1) ++ args.val.drop (i.val + 1))
              (c.val.take (i.val + 1) ++ c.val.drop (i.val + 1)) E' := by
            rw [List.take_append_drop, List.take_append_drop]; exact hE
          clear * - hsplit hl h hc
          have : ∀ (bs' : List (eval.Arg V)) (ds' : List V) (bs : List (eval.Arg V)) (ds : List V) E E',
              bs.length = ds.length → bs'.length = ds'.length →
              Binds E (bs ++ bs') (ds ++ ds') E' → ∃ E₂, Binds E bs ds E₂ := by
            intro bs'
            induction bs' using List.reverseRecOn with
            | nil =>
              intro ds' bs ds E E' hl hl' hB
              have : ds' = [] := List.length_eq_zero_iff.1 hl'.symm
              subst this
              exact ⟨E', by simpa using hB⟩
            | append_singleton bs' a ih =>
              intro ds' bs ds E E' hl hl' hB
              rcases List.eq_nil_or_concat ds' with h | ⟨ds'', d, h⟩
              · subst h; simp at hl'
              · subst h
                rw [List.concat_eq_append] at hB hl'
                rw [← List.append_assoc, ← List.append_assoc] at hB
                have hl'' : bs'.length = ds''.length := by simpa using hl'
                obtain ⟨E₁, h₁, _⟩ := hB.prefix (by simp [hl, hl''])
                exact ih ds'' bs ds E E₁ hl hl'' h₁
          exact this _ _ _ _ _ _ (by simp; omega) (by simp; omega) hsplit
        obtain ⟨E₂, hE₂⟩ := hE₁
        rw [← ha, ← hcc] at hE₂
        obtain ⟨E₁, h₃, h₄⟩ := hE₂.prefix (by simp; omega)
        have := h₃.unique hI
        subst this
        exact h₂ hb E₂ h₄
  · intro e' i hI h
    unfold unify_args_loop.body
    simp only [(lt_len _ i).not.2 h, if_false]
    rw [List.take_length, ← hl, List.take_length] at hI
    exact ret_ok.2 ⟨fun _ => hI, fun h => by cases h⟩
  · simpa using Binds.nil _

/-- `E'` is the valuation of one of `l`. -/
def InVals (l : List (Env V)) (E' : Val V) : Prop := ∃ e ∈ l, envVal e = E'

theorem inVals_append (l l' : List (Env V)) (E' : Val V) :
    InVals (l ++ l') E' ↔ InVals l E' ∨ InVals l' E' := by
  unfold InVals
  simp only [List.mem_append]
  constructor
  · rintro ⟨e, h | h, he⟩
    · exact Or.inl ⟨e, h, he⟩
    · exact Or.inr ⟨e, h, he⟩
  · rintro (⟨e, h, he⟩ | ⟨e, h, he⟩)
    · exact ⟨e, Or.inl h, he⟩
    · exact ⟨e, Or.inr h, he⟩

theorem with_cells_spec (K : coll.Key V) (e : Env V) (args : alloc.vec.Vec (eval.Arg V))
    (c : Slice V) :
    Ret (with_cells K e args c) fun o => ∀ E',
      (∃ e', o = some e' ∧ envVal e' = E') ↔ Binds (envVal e) args.val c.val E' := by
  unfold with_cells
  refine rgo_if (fun h => ?_) (fun h => ?_)
  · refine ret_ok.2 fun E' => ⟨(by rintro ⟨_, h, _⟩; cases h), fun hB => ?_⟩
    exfalso
    have hl := congrArg List.length hB.vals
    simp only [List.length_map] at hl
    have h : Slice.len c ≠ alloc.vec.Vec.len args := bne_iff_ne.1 h
    exact h (UScalar.eq_of_val_eq (by scalar_tac))
  · have hl : c.val.length = args.val.length := by
      have h : Slice.len c = alloc.vec.Vec.len args := not_ne_iff.1 fun hn => h (bne_iff_ne.2 hn)
      have := congrArg (·.val) h
      scalar_tac
    refine (env_copy_spec K e).bind fun e₁ he₁ => ?_
    refine (unify_args_spec K e₁ args c hl).bind ?_
    rintro ⟨b, e₂⟩ ⟨h₁, h₂⟩
    rw [he₁] at h₁ h₂
    refine rgo_if (fun hb => ?_) (fun hb => ?_)
    · refine ret_ok.2 fun E' => ⟨?_, fun hB => ⟨e₂, rfl, (h₁ hb).unique hB⟩⟩
      rintro ⟨_, h, rfl⟩
      cases h; exact h₁ hb
    · have hb : b = false := by simpa using hb
      refine ret_ok.2 fun E' => ⟨?_, fun hB => absurd hB (h₂ hb E')⟩
      rintro ⟨_, h, _⟩; cases h

theorem with_rows_spec (K : coll.Key V) (I : coll.Tuple R V) {cells : R → List V} (hC : Cells I cells)
    (e : Env V) (args : alloc.vec.Vec (eval.Arg V)) (rows : alloc.vec.Vec R)
    (out : alloc.vec.Vec (Env V)) :
    Ret (with_rows K I e args rows out) fun out' => ∀ E', InVals out'.val E' ↔
      InVals out.val E' ∨ ∃ r ∈ rows.val, Binds (envVal e) args.val (cells r) E' := by
  unfold with_rows with_rows_loop
  refine Ret.vec_loop rows (fun n (o : alloc.vec.Vec (Env V)) => ∀ E', InVals o.val E' ↔
      InVals out.val E' ∨ ∃ r ∈ rows.val.take n, Binds (envVal e) args.val (cells r) E') _ ?_ ?_ ?_
  · intro o i h hI
    unfold with_rows_loop.body
    simp only [(lt_len _ i).2 h, if_true]
    refine Ret.bind (p := fun x : Option (Env V) => ∀ E',
      (∃ e', x = some e' ∧ envVal e' = E') ↔ Binds (envVal e) args.val (cells rows.val[i.val]) E') ?_ ?_
    · unfold with_row
      refine rgo (index_eq _ i h) ?_
      obtain ⟨c, hc, hcv⟩ := hC rows.val[i.val]
      refine rgo hc ?_
      rw [← hcv]
      exact with_cells_spec K e args c
    · intro x hx
      refine Ret.bind (p := fun o' : alloc.vec.Vec (Env V) => ∀ E', InVals o'.val E' ↔
        InVals o.val E' ∨ ∃ e', x = some e' ∧ envVal e' = E') ?_ ?_
      · unfold push_some
        cases x with
        | none => exact ret_ok.2 fun E' => by simp
        | some e' =>
          refine (ret_push o e').mono fun o' ho E' => ?_
          rw [ho, inVals_append]
          simp [InVals]
      · intro o' ho
        refine (ret_succ i).bind fun j hj => ret_ok.2 ⟨hj, fun E' => ?_⟩
        rw [ho, hI, hx, or_assoc, ← List.take_append_getElem h]
        refine or_congr_right ?_
        simp only [List.mem_append, List.mem_singleton, or_and_right, exists_or, exists_eq_left]
  · intro o i hI h
    unfold with_rows_loop.body
    simp only [(lt_len _ i).not.2 h, if_false]
    rw [List.take_length] at hI
    exact ret_ok.2 hI
  · simp

/-! ### Candidates -/

theorem constraints_spec (K : coll.Key V) (e : Env V) (args : alloc.vec.Vec (eval.Arg V)) :
    Ret (constraints K e args) fun cs => ∀ c ∈ cs.val, ∃ a, args.val[c.1.val]? = some a ∧
      argVal (envVal e) a = some c.2 := by
  unfold constraints constraints_loop
  refine Ret.vec_loop args (fun _ (cs : alloc.vec.Vec (Usize × V)) => ∀ c ∈ cs.val,
    ∃ a, args.val[c.1.val]? = some a ∧ argVal (envVal e) a = some c.2) _ ?_ ?_ (by simp)
  · intro cs i h hI
    unfold constraints_loop.body
    simp only [(lt_len _ i).2 h, if_true]
    refine rgo (index_eq _ i h) ?_
    refine Ret.bind (p := fun o => o = argVal (envVal e) args.val[i.val]) ?_ ?_
    · unfold known
      cases args.val[i.val] with
      | Var x =>
        refine (env_get_spec K e x).bind ?_
        rintro o rfl
        show Ret _ fun o => o = envVal e x
        cases envVal e x with
        | none => exact ret_ok.2 rfl
        | some v => exact rgo (x := v) rfl (ret_ok.2 rfl)
      | Val v => exact rgo (x := v) rfl (ret_ok.2 rfl)
    · rintro o ho
      refine Ret.bind (p := fun cs' : alloc.vec.Vec (Usize × V) => ∀ c ∈ cs'.val,
        ∃ a, args.val[c.1.val]? = some a ∧ argVal (envVal e) a = some c.2) ?_ ?_
      · cases o with
        | none => exact ret_ok.2 hI
        | some v =>
          refine (ret_push cs (i, v)).mono fun cs' hcs => ?_
          rw [hcs]
          intro c hc
          rcases List.mem_append.1 hc with hc | hc
          · exact hI c hc
          · rw [List.mem_singleton] at hc; subst hc
            exact ⟨_, List.getElem?_eq_getElem h, ho.symm⟩
      · intro cs' hcs
        exact (ret_succ i).bind fun j hj => ret_ok.2 ⟨hj, hcs⟩
  · intro cs i hI h
    unfold constraints_loop.body
    simp only [(lt_len _ i).not.2 h, if_false]
    exact ret_ok.2 hI

/-- A row that fits the arguments satisfies the constraints. -/
theorem binds_matches {E E' : Val V} {args : List (eval.Arg V)} {row : List V}
    (h : Binds E args row E') {cs : List (Usize × V)}
    (hc : ∀ c ∈ cs, ∃ a, args[c.1.val]? = some a ∧ argVal E a = some c.2) : Matches row cs := by
  intro c hcm
  obtain ⟨a, ha, hv⟩ := hc c hcm
  have e := congrArg (·[c.1.val]?) h.vals
  simp only [List.getElem?_map, ha, Option.map_some] at e
  have hv' : argVal E' a = some c.2 := by
    cases a with
    | Val v => exact hv
    | Var x => exact h.ext x _ hv
  rw [hv'] at e
  cases hr : row[c.1.val]? with
  | none => rw [hr] at e; cases e
  | some d => rw [hr] at e; simpa using (Option.some.inj e).symm

theorem matching_spec (K : coll.Key V) (I : coll.Tuple R V) {cells : R → List V}
    (hC : Cells I cells) (rows : alloc.vec.Vec R) (cs : Slice (Usize × V)) :
    Ret (Table.matching K I rows cs) fun out => (∀ r ∈ out.val, r ∈ rows.val) ∧
      ∀ r ∈ rows.val, Matches (cells r) cs.val → r ∈ out.val := by
  unfold Table.matching Table.matching_loop
  refine Ret.vec_loop rows (fun n (out : alloc.vec.Vec R) => (∀ r ∈ out.val, r ∈ rows.val) ∧
    ∀ r ∈ rows.val.take n, Matches (cells r) cs.val → r ∈ out.val) _ ?_ ?_
    ⟨by simp [alloc.vec.Vec.new], by simp⟩
  · rintro out i h ⟨hI₁, hI₂⟩
    unfold Table.matching_loop.body
    simp only [(lt_len _ i).2 h, if_true]
    refine rgo (index_eq _ i h) ?_
    refine (ret_of_spec (matches_spec K I hC rows.val[i.val] cs)).bind fun b hb => ?_
    refine Ret.bind (p := fun out' : alloc.vec.Vec R => (∀ r ∈ out'.val, r ∈ rows.val) ∧
        ∀ r ∈ rows.val.take (i.val + 1), Matches (cells r) cs.val → r ∈ out'.val) ?_ ?_
    · refine rgo_if (fun hbt => ?_) (fun hbf => ret_ok.2 ⟨hI₁, fun r hr hm => ?_⟩)
      · refine rgo (x := rows.val[i.val]) rfl ?_
        refine (ret_push out _).mono fun out' ho => ⟨fun r hr => ?_, fun r hr hm => ?_⟩
        · rw [ho, List.mem_append, List.mem_singleton] at hr
          rcases hr with hr | rfl
          · exact hI₁ r hr
          · exact List.getElem_mem h
        · rw [ho, List.mem_append]
          rw [← List.take_append_getElem h, List.mem_append, List.mem_singleton] at hr
          rcases hr with hr | rfl
          · exact Or.inl (hI₂ r hr hm)
          · exact Or.inr (List.mem_singleton.2 rfl)
      · rw [← List.take_append_getElem h, List.mem_append, List.mem_singleton] at hr
        rcases hr with hr | rfl
        · exact hI₂ r hr hm
        · exact absurd (hb.2 hm) (by simpa using hbf)
    · intro out' ho
      exact (ret_succ i).bind fun j hj => ret_ok.2 ⟨hj, ho⟩
  · intro out i hI h
    unfold Table.matching_loop.body
    simp only [(lt_len _ i).not.2 h, if_false]
    rw [List.take_length] at hI
    exact ret_ok.2 hI

theorem candidates_spec (K : coll.Key V) (I : coll.Tuple R V) {cells : R → List V}
    (hC : Cells I cells)
    (t : Table V R) {S : Finset R} {seen : List (Set R)} (h : RowsOk cells t S seen)
    (cs : Slice (Usize × V)) :
    Ret (Table.candidates K I t cs) fun rows => (∀ r ∈ rows.val, r ∈ S) ∧
      ∀ r ∈ S, Matches (cells r) cs.val → r ∈ rows.val := by
  unfold Table.candidates
  refine (ret_of_spec (scan_spec K I t h cs)).bind ?_
  intro x hx
  cases x with
  | Nothing => exact ret_ok.2 ⟨by simp, fun r hr hm => absurd hm (hx r hr)⟩
  | Bucket b =>
    change Ret (Bind.bind (coll.Set.to_vec I.KeyInst b) _) _
    unfold coll.Set.to_vec
    split_ifs with hf hl
    · refine rgo rfl ((matching_spec K I hC _ cs).mono fun out ⟨h₁, h₂⟩ => ⟨fun r hr => ?_, fun r hr hm => ?_⟩)
      · have : r ∈ b := by simpa using h₁ r hr
        simpa using hx.1 this
      · exact h₂ r (by simpa using hx.2 r hr hm) hm
    · exact Ret.bind (p := fun _ => False) ret_fail fun _ h => h.elim
    · exact Ret.bind (p := fun _ => False) ret_fail fun _ h => h.elim
  | All =>
    have hall : ∀ v : alloc.vec.Vec R, v.val = t.rows.toList →
        (∀ r ∈ v.val, r ∈ S) ∧ ∀ r ∈ S, r ∈ v.val := fun v hv =>
      ⟨fun r hr => by rw [← h.rows]; simpa [hv] using hr, fun r hr => by rw [← h.rows] at hr; simpa [hv] using hr⟩
    dsimp only
    unfold coll.Rows.to_vec
    split_ifs with hc hl hl
    · exact ret_ok.2 ⟨(hall _ (by simp)).1, fun r hr _ => (hall _ (by simp)).2 r hr⟩
    · exact ret_fail
    · refine rgo rfl ((matching_spec K I hC _ cs).mono fun out ⟨h₁, h₂⟩ =>
        ⟨fun r hr => (hall _ (by simp)).1 r (h₁ r hr), fun r hr hm => h₂ r ((hall _ (by simp)).2 r hr) hm⟩)
    · exact Ret.bind (p := fun _ => False) ret_fail fun _ h => h.elim

end EnfflashCore
