/-
  **The engine in the state file.**
-/
import Proof.Named.State.Lives

namespace EnfflashVerified.Gen.State
open Named Aeneas Aeneas.Std Result ControlFlow enfflash_core EnfflashCore
open Classical

variable {V : Type} [Vals V]

variable {H : Host V} {o : alloc.vec.Vec U8} {t : Ts V}

abbrev Rel (V : Type) := eval.Relation V (Row V)
abbrev Eng (V : Type) := engine.Engine V (Row V)

/-- `restore` can put `r` in the place of `r₀`. -/
def RelFit (r r₀ : Rel V) : Prop :=
  (∃ x x₀, r = .Rows x ∧ r₀ = .Rows x₀ ∧ x₀.width.val = x.width.val) ∨ ((∀ x, r ≠ .Rows x) ∧ ∀ x, r₀ ≠ .Rows x)

/-- `r'`, in the place of `r₀`, is as good as `r`. -/
def LikeRel (r r₀ r' : Rel V) : Prop :=
  (∃ x x₀ x', r = .Rows x ∧ r₀ = .Rows x₀ ∧ r' = .Rows x' ∧ LikeTable x x₀ x') ∨ ((∀ x, r ≠ .Rows x) ∧ (∀ x, r₀ ≠ .Rows x) ∧ r' = r₀)

/-- The same for all relations. -/
def LikeRels (rs rs₀ rs' : List (Rel V)) : Prop :=
  rs'.length = rs.length ∧ rs₀.length = rs.length ∧ ∀ (i : ℕ) r r₀, rs[i]? = some r → rs₀[i]? = some r₀ → ∃ r', rs'[i]? = some r' ∧ LikeRel r r₀ r'

theorem LikeRels.width {rs rs₀ rs' : List (Rel V)} (h : LikeRels rs rs₀ rs') {i n : ℕ} (hx : ∃ x, rs₀[i]? = some (.Rows x) ∧ x.width.val = n) :
    ∃ x, rs'[i]? = some (.Rows x) ∧ x.width.val = n := by
  obtain ⟨x, hx, hw⟩ := hx
  have hl := (List.getElem?_eq_some_iff.1 hx).1
  obtain ⟨r', hr', ⟨y, y₀, y', -, h0, rfl, hlk⟩ | ⟨-, h0, -⟩⟩ := h.2.2 i _ _ (List.getElem?_eq_getElem (by rw [← h.2.1]; exact hl)) hx
  · cases h0; exact ⟨y', hr', by rw [hlk.width]; exact hw⟩
  · exact absurd rfl (h0 x)

/-- What the engine needs to be written, and read into the place of the new engine `e₀`. -/
structure EngineFits (prog : engine.Program V) (e e₀ : Eng V) : Prop where
  rels : List.Forall₂ RelFit e.rels.val e₀.rels.val
  tables : ∀ x, .Rows x ∈ e.rels.val → TableFits x
  dirty : e₀.dirty.val.length = e.dirty.val.length
  active : e₀.active.val.length = e.active.val.length
  filled : e₀.filled.val.length = e.filled.val.length
  timed : ∀ u, ∀ q ∈ e.timed u, Accepts e₀.rels.val prog.excuses.val.length q
  counted : ∀ u, ∀ q ∈ e.counted u, Accepts e₀.rels.val prog.excuses.val.length q
  lives : prog.defs.val.length ≤ e.live.val.length
  live : ∀ (i : ℕ) l, i < prog.defs.val.length → e.live.val[i]? = some (some l) → LiveFits l ∧
    (∃ x, e₀.rels.val[l.source.val]? = some (.Rows x) ∧ x.width.val = l.cols.val.length) ∧
    ∀ d : Usize, d.val = i → Ret (restore.fits prog d l.cols) (· = true)

/-- The engine `e'`, restored in the place of `e₀`, is as good as `e`. -/
structure LikeEngine (prog : engine.Program V) (e e₀ e' : Eng V) : Prop where
  rels : LikeRels e.rels.val e₀.rels.val e'.rels.val
  dirty : e'.dirty = e.dirty
  active : e'.active = e.active
  filled : e'.filled = e.filled
  timed : e'.timed = e.timed
  counted : e'.counted = e.counted
  len : e'.len = e.len
  live : e'.live.val = e.live.val.take prog.defs.val.length
  input : e'.input = e₀.input
  caused : e'.caused = e₀.caused
  suppressed : e'.suppressed = e₀.suppressed
  eventful : e'.eventful = e₀.eventful

/-! ### Writing -/

def RelB (H : Host V) : (Rel V) → List V → List ℕ → Prop
  | .Rows x => Just [1] ⋆ TableB H x
  | _ => Just [0]

def LiveOB (H : Host V) : Option (engine.Live (Row V)) → List V → List ℕ → Prop
  | none => Just [0]
  | some l => Just [1] ⋆ LiveB H l

/-- Two steps written as one. -/
theorem Ret.two {α β γ : Type} {m : Result α} {k : α → Result β} {g : β → Result γ} {p₀ : α → Prop} {p : β → Prop} {q : γ → Prop}
    (hm : Ret m p₀) (h : Ret (do let x ← m; k x) p) (hg : ∀ y, p y → Ret (g y) q) : Ret (do let x ← m; let y ← k x; g y) q := by
  rcases ret_iff.1 hm with ⟨x, rfl, -⟩ | ⟨e, rfl, he⟩
  · refine rgo rfl (Ret.bind (p := p) ?_ hg)
    exact ret_iff.2 (by simpa using ret_iff.1 h)
  · exact Ret.bind (p := fun _ => False) (ret_fail he) fun _ h => h.elim

def EngineB (H : Host V) (prog : engine.Program V) (e : Eng V) : List V → List ℕ → Prop :=
  Just (num e.rels.val.length) ⋆ Each (RelB H) e.rels.val ⋆ Just (listB (fun b => [bit b]) e.dirty.val) ⋆
  Just (listB (fun b => [bit b]) e.active.val) ⋆ Just (listB (fun x => opt (x.map (·.val))) e.filled.val) ⋆ AgendaB H e.timed ⋆ AgendaB H e.counted ⋆
  Just (num e.len.val) ⋆ Just (num prog.defs.val.length) ⋆ Each (LiveOB H) (e.live.val.take prog.defs.val.length)

theorem engine_writes (hf : H.Ok) (ht : TOk H t) {prog : engine.Program V} {e e₀ : Eng V} (hx : EngineFits prog e e₀) :
    Ret (save.engine H.key H.insp H.row o t e prog) (Step H o t (EngineB H prog e)) := by
  unfold save.engine
  refine (usize_writes _ _).bind fun o1 h1 => ?_
  rw [vlen] at h1
  have s1 := Step.start (o' := o1) ht h1
  refine Ret.bind (p := Step H o1 t (Each (RelB H) e.rels.val)) ?_ ?_
  · unfold save.engine_loop0
    refine writes_loop _ ?_ ?_ ht
    · intro o t i hi ht
      refine rgo_if (fun _ => rgo (index_eq _ i hi) ?_) (fun h => absurd ((lt_len _ i).2 hi) h)
      refine Ret.bind (p := Step H o t (RelB H e.rels.val[i.val])) ?_ ?_
      · have hmem := List.getElem_mem hi
        generalize e.rels.val[i.val] = r at hmem ⊢
        cases r with
        | Rows x =>
          refine (push_writes _ _).bind fun o2 h2 => ?_
          exact (table_writes hf ht (hx.tables x hmem)).mono fun r h => (Step.start ht h2).andThen h
        | Test a c => exact (push_writes _ _).bind fun o2 h2 => ret_ok.2 (Step.start ht h2)
        | Check a => exact (push_writes _ _).bind fun o2 h2 => ret_ok.2 (Step.start ht h2)
      · rintro ⟨o', t'⟩ h
        exact (ret_succ i).bind fun j hj => ret_ok.2 ⟨o', t', j, rfl, hj, h⟩
    · intro o t i hi
      exact rgo_if (fun h => absurd ((lt_len _ i).1 h) (by omega)) (fun _ => ret_ok.2 rfl)
  rintro ⟨o2, t2⟩ s2
  refine (bools_writes _ _).bind fun o3 h3 => (bools_writes _ _).bind fun o4 h4 => ?_
  refine Ret.two (usize_writes _ _) (filled_writes o4 e.filled) fun o6 h6 => ?_
  have ht2 := s2.tok
  refine (agenda_writes hf ht2 e.timed).bind ?_
  rintro ⟨o7, t7⟩ s7
  refine (agenda_writes hf s7.tok e.counted).bind ?_
  rintro ⟨o8, t8⟩ s8
  refine (number_writes _ _).bind fun o9 h9 => (usize_writes _ _).bind fun o10 h10 => ?_
  rw [vlen] at h10
  have ht8 := s8.tok
  have hlen : (e.live.val.take prog.defs.val.length).length = prog.defs.val.length := by rw [List.length_take]; exact Nat.min_eq_left hx.lives
  refine Ret.mono (p := Step H o10 t8 (Each (LiveOB H) (e.live.val.take prog.defs.val.length))) ?_ fun r h =>
    s1.andThen (s2.andThen ((Step.start ht2 h3).andThen ((Step.start ht2 h4).andThen ((Step.start ht2 h6).andThen (s7.andThen (s8.andThen
      ((Step.start ht8 h9).andThen ((Step.start ht8 h10).andThen h))))))))
  unfold save.engine_loop2
  refine writes_loop _ ?_ ?_ ht8
  · intro o t i hi ht
    have hi1 : i.val < prog.defs.val.length := by rwa [hlen] at hi
    have hi2 : i.val < e.live.val.length := lt_of_lt_of_le hi1 hx.lives
    refine rgo_if (fun _ => rgo (index_eq _ i hi2) ?_) (fun h => absurd ((lt_len _ i).2 hi1) h)
    refine Ret.bind (p := Step H o t (LiveOB H (e.live.val.take prog.defs.val.length)[i.val])) ?_ ?_
    · rw [List.getElem_take]
      have hl := fun l h => (hx.live i.val l hi1 h).1
      rw [List.getElem?_eq_getElem hi2] at hl
      generalize e.live.val[i.val] = l at hl ⊢
      cases l with
      | none => exact (push_writes _ _).bind fun o2 h2 => ret_ok.2 (Step.start ht h2)
      | some l =>
        refine (push_writes _ _).bind fun o2 h2 => ?_
        exact (live_writes hf ht (hl l rfl)).mono fun r h => (Step.start ht h2).andThen h
    · rintro ⟨o', t'⟩ h
      exact (ret_succ i).bind fun j hj => ret_ok.2 ⟨o', t', j, rfl, hj, h⟩
  · intro o t i hi
    exact rgo_if (fun h => absurd ((lt_len _ i).1 h) (by omega)) (fun _ => ret_ok.2 rfl)

/-! ### Reading -/

theorem relation_reads {r r₀ : Rel V} (hr : RelFit r r₀) {tsv : alloc.vec.Vec V} {bs : List ℕ} (h : RelB H r tsv.val bs) {s : Slice U8} {i : Usize}
    (hat : At s i.val bs) : Ret (restore.relation H.key H.const H.row s tsv i r₀) fun q =>
      ∃ (j : Usize) (r' : Rel V), q = (some j, r') ∧ j.val = i.val + bs.length ∧ LikeRel r r₀ r' := by
  unfold restore.relation
  rcases hr with ⟨x, x₀, rfl, rfl, hw⟩ | ⟨h1, h2⟩
  · obtain ⟨_, b, rfl, rfl, hq⟩ := h
    refine read_byte (x := 1#u8) hat fun j hj hat => ?_
    refine (hq x₀ tsv s j hw rfl hat).bind ?_
    rintro _ ⟨k, x', rfl, hk, hlk⟩
    exact ret_ok.2 ⟨k, _, rfl, by simp only [List.length_append, List.length_singleton]; omega, .inl ⟨x, x₀, x', rfl, rfl, rfl, hlk⟩⟩
  · have hb : bs = [0] := by
      cases r with
      | Rows x => exact absurd rfl (h1 x)
      | Test a c => exact h
      | Check a => exact h
    subst hb
    refine read_byte (x := 0#u8) (bs := []) hat fun j hj _ => ?_
    cases r₀ with
    | Rows x => exact absurd rfl (h2 x)
    | Test a c => exact ret_ok.2 ⟨j, _, rfl, hj, .inr ⟨h1, h2, rfl⟩⟩
    | Check a => exact ret_ok.2 ⟨j, _, rfl, hj, .inr ⟨h1, h2, rfl⟩⟩

theorem forall₂_get {α β : Type} {P : α → β → Prop} {l : List α} {l' : List β} (h : List.Forall₂ P l l') {i : ℕ} {a : α} {b : β}
    (ha : l[i]? = some a) (hb : l'[i]? = some b) : P a b := by
  induction h generalizing i with
  | nil => simp at ha
  | cons h _ ih => cases i with
    | zero => simp at ha hb; subst ha hb; exact h
    | succ i => exact ih (by simpa using ha) (by simpa using hb)

theorem rels_reads {rs : List (Rel V)} {rs₀ : alloc.vec.Vec (Rel V)} (hr : List.Forall₂ RelFit rs rs₀.val) {tsv : alloc.vec.Vec V} {bs : List ℕ}
    (h : Each (RelB H) rs tsv.val bs) {n : Usize} (hn : n.val = rs.length) {s : Slice U8} {i : Usize} (hat : At s i.val bs) :
    Ret (restore.engine_loop0 H.key H.const H.row s tsv rs₀ n i 0#usize true) fun q =>
      ∃ (v : alloc.vec.Vec (Rel V)) (j : Usize), q = (v, j, true) ∧ LikeRels rs rs₀.val v.val ∧ j.val = i.val + bs.length := by
  obtain ⟨bss, rfl, hb⟩ := h
  have hlen := hr.length_eq
  unfold restore.engine_loop0
  refine (reads_fold (fun pre (v : alloc.vec.Vec (Rel V)) => v.val.length = rs.length ∧ (∀ j, pre.length ≤ j → v.val[j]? = rs₀.val[j]?) ∧
      ∀ (j : ℕ) r r₀, j < pre.length → rs[j]? = some r → rs₀.val[j]? = some r₀ → ∃ r', v.val[j]? = some r' ∧ LikeRel r r₀ r') hb hn ?_ ?_
      ⟨hlen.symm, fun _ _ => rfl, by simp⟩ hat).mono ?_
  · rintro pre r suf v i p bs hx hp hk ⟨h1, h2, h3⟩ hq hat
    have hpv : p.val < v.val.length := by omega
    refine rgo_if (fun _ => rgo_if (fun _ => (index_mut_ret v p hpv).bind ?_) (fun h => absurd hk h)) (fun h => absurd rfl h)
    rintro ⟨r₀, back⟩ ⟨hr0, hback⟩
    dsimp only at hr0 hback ⊢
    rw [h2 _ (by omega)] at hr0
    have hrp : rs[p.val]? = some r := by rw [hx, hp]; simp
    refine (relation_reads (forall₂_get hr hrp hr0) hq hat).bind ?_
    rintro _ ⟨j, r', rfl, hj, hlk⟩
    refine (ret_succ p).bind fun p' hp' => ret_ok.2 ⟨_, j, p', rfl, hp', hj, ?_, ?_, ?_⟩
    · rw [hback, List.length_set]; exact h1
    · intro k hk
      rw [List.length_append, List.length_singleton] at hk
      rw [hback, List.getElem?_set_ne (by omega)]; exact h2 k (by omega)
    · intro k a a₀ hk ha ha0
      rw [List.length_append, List.length_singleton] at hk
      by_cases hkp : k = p.val
      · subst hkp
        rw [hrp] at ha; rw [hr0] at ha0; cases ha; cases ha0
        exact ⟨r', by rw [hback, List.getElem?_set_self hpv], hlk⟩
      · rw [hback, List.getElem?_set_ne (by omega)]; exact h3 k a a₀ (by omega) ha ha0
  · intro v i p hp
    exact rgo_if (fun _ => rgo_if (fun h => absurd (show p.val < _ from h) (by omega)) (fun _ => ret_ok.2 rfl)) (fun h => absurd rfl h)
  · rintro _ ⟨v, j, rfl, ⟨h1, -, h3⟩, hj⟩
    exact ⟨v, j, rfl, ⟨h1, hlen.symm, fun i r r₀ hi => h3 i r r₀ (List.getElem?_eq_some_iff.1 hi).1 hi⟩, hj⟩

theorem lives_reads {prog : engine.Program V} {ls : List (Option (engine.Live (Row V)))} {rels : alloc.vec.Vec (Rel V)}
    (hl : ∀ (i : ℕ) l, ls[i]? = some (some l) → (∃ x, rels.val[l.source.val]? = some (.Rows x) ∧ x.width.val = l.cols.val.length) ∧
      ∀ d : Usize, d.val = i → Ret (restore.fits prog d l.cols) (· = true))
    {tsv : alloc.vec.Vec V} {bs : List ℕ} (h : Each (LiveOB H) ls tsv.val bs) {n : Usize} (hn : n.val = ls.length) {s : Slice U8} {i : Usize} (hat : At s i.val bs) :
    Ret (restore.engine_loop1 H.key H.const H.row s tsv rels prog.defs prog.sections prog.readers prog.excuses true n (alloc.vec.Vec.new _) i) fun q =>
      ∃ (v : alloc.vec.Vec (Option (engine.Live (Row V)))) (j : Usize), q = (true, v, j) ∧ v.val = ls ∧ j.val = i.val + bs.length := by
  obtain ⟨bss, rfl, hb⟩ := h
  unfold restore.engine_loop1
  refine reads_loop (s := s) (Good := fun pre p (x : Bool × alloc.vec.Vec (Option (engine.Live (Row V))) × Usize) => x.1 = true ∧ x.2.1.val = pre ∧ x.2.2.val = p)
    (Post := fun p q => ∃ (v : alloc.vec.Vec (Option (engine.Live (Row V)))) (j : Usize), q = (true, v, j) ∧ v.val = ls ∧ j.val = p) hb ?_ ?_
    (st := (true, alloc.vec.Vec.new _, i)) (p := i.val) ⟨rfl, by simp, rfl⟩ hat
  · rintro pre l suf p ⟨b, v, i⟩ bs hx hq ⟨h1, h2, h3⟩ hat
    dsimp only at h1 h2 h3; subst h1 h2 h3
    have hv : v.val.length < n.val := by rw [hn, hx]; simp
    refine rgo_if (fun _ => rgo_if (fun _ => ?_) (fun h => absurd (len_lt hv) h)) (fun h => absurd rfl h)
    refine Ret.bind (p := fun r => ∃ j : Usize, r = some (l, j) ∧ j.val = i.val + bs.length) ?_ ?_
    · unfold restore.aggregation
      cases l with
      | none =>
        obtain rfl : bs = [0] := hq
        refine read_byte (x := 0#u8) (bs := []) hat fun j hj _ => ?_
        show Ret (Result.ok (some (none, j))) _
        exact ret_ok.2 ⟨j, rfl, hj⟩
      | some l =>
        obtain ⟨_, b, rfl, rfl, hq⟩ := hq
        obtain ⟨hw, hfit⟩ := hl v.val.length l (by rw [hx]; simp)
        refine read_byte (x := 1#u8) hat fun j hj hat => ?_
        refine (hq rels prog _ hw (hfit (alloc.vec.Vec.len v) (vlen v)) tsv rfl).last hat ?_
        rintro _ k rfl hk
        exact ret_ok.2 ⟨k, rfl, by simp only [List.length_append, List.length_singleton]; omega⟩
    · rintro _ ⟨j, rfl, hj⟩
      exact (ret_push _ _).bind fun v' hv' => ret_ok.2 ⟨_, rfl, rfl, hv', hj⟩
  · rintro p ⟨b, v, i⟩ ⟨h1, h2, h3⟩
    dsimp only at h1 h2 h3; subst h1 h3
    exact rgo_if (fun _ => rgo_if (fun h => absurd h (not_lt_len (by rw [h2, hn]))) (fun _ => ret_ok.2 ⟨_, rfl, v, i, rfl, h2, rfl⟩)) (fun h => absurd rfl h)

theorem engine_reads {prog : engine.Program V} {e e₀ : Eng V} (hx : EngineFits prog e e₀) {tsv : alloc.vec.Vec V} {bs : List ℕ}
    (h : EngineB H prog e tsv.val bs) {s : Slice U8} {i : Usize} (hat : At s i.val bs) :
    Ret (restore.engine H.key H.const H.row s tsv i e₀ prog) fun q =>
      ∃ (j : Usize) (e' : Eng V), q = (some j, e') ∧ j.val = i.val + bs.length ∧ LikeEngine prog e e₀ e' := by
  obtain ⟨_, _, rfl, rfl, b2, _, rfl, q2, _, _, rfl, rfl, _, _, rfl, rfl, _, _, rfl, rfl, b6, _, rfl, q6, b7, _, rfl, q7, _, _, rfl, rfl, _, b10, rfl, rfl, q10⟩ := h
  have hlen := hx.rels.length_eq
  unfold restore.engine
  refine (usize_reads (alloc.vec.Vec.len e₀.rels)).step (by rw [vlen, ← hlen]; exact hat) ?_
  rintro _ j1 rfl hj1 hat
  rw [vlen, ← hlen] at hj1
  refine rgo_if (fun h => absurd h (by simp)) fun _ => ?_
  refine (rels_reads hx.rels q2 (by rw [vlen, hlen]) hat.left).bind ?_
  rintro _ ⟨v1, j2, rfl, hv1, hj2⟩
  have hat := hat.right
  rw [← hj2] at hat
  refine (bools_reads e.dirty (n := alloc.vec.Vec.len e₀.dirty) (by rw [vlen]; exact hx.dirty)).step hat ?_
  rintro _ j3 rfl hj3 hat
  refine (bools_reads e.active (n := alloc.vec.Vec.len e₀.active) (by rw [vlen]; exact hx.active)).step hat ?_
  rintro _ j4 rfl hj4 hat
  refine (filled_reads e.filled (n := alloc.vec.Vec.len e₀.filled) (by rw [vlen]; exact hx.filled)).step hat ?_
  rintro _ j5 rfl hj5 hat
  have hacc : ∀ q, Accepts e₀.rels.val prog.excuses.val.length q → Accepts v1.val (alloc.vec.Vec.len prog.excuses).val q := by
    rintro q ⟨h1, h2⟩; exact ⟨hv1.width h1, by rw [vlen]; exact h2⟩
  refine (q6 v1 (alloc.vec.Vec.len prog.excuses) (fun u q hq => hacc q (hx.timed u q hq)) tsv rfl).step hat ?_
  rintro _ j6 rfl hj6 hat
  refine (q7 v1 (alloc.vec.Vec.len prog.excuses) (fun u q hq => hacc q (hx.counted u q hq)) tsv rfl).step hat ?_
  rintro _ j7 rfl hj7 hat
  refine (number_reads e.len).step hat ?_
  rintro _ j8 rfl hj8 hat
  refine (usize_reads (alloc.vec.Vec.len prog.defs)).step (by rw [vlen]; exact hat) ?_
  rintro _ j9 rfl hj9 hat
  rw [vlen] at hj9
  refine rgo_if (fun h => absurd h (by simp)) fun _ => ?_
  refine (lives_reads (prog := prog) (rels := v1) ?_ q10 ?_ hat).bind ?_
  · intro i l hi
    have hlt := (List.getElem?_eq_some_iff.1 hi).1
    rw [List.length_take] at hlt
    rw [List.getElem?_take_of_lt (by omega)] at hi
    obtain ⟨-, h1, h2⟩ := hx.live i l (by omega) hi
    exact ⟨hv1.width h1, h2⟩
  · rw [vlen, List.length_take]; exact (Nat.min_eq_left hx.lives).symm
  rintro _ ⟨v, j10, rfl, hv, hj10⟩
  refine ret_ok.2 ⟨j10, _, rfl, ?_, ⟨hv1, rfl, rfl, rfl, rfl, rfl, rfl, hv, rfl, rfl, rfl, rfl⟩⟩
  simp only [List.length_append]; omega

end EnfflashVerified.Gen.State
