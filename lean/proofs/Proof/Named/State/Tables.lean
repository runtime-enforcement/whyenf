/-
  **Tables and plans in the state file.**
-/
import Proof.Named.State.Windows
import Proof.Named.Engine

namespace EnfflashVerified.Gen.State
open Named Aeneas Aeneas.Std Result ControlFlow enfflash_core EnfflashCore
open Classical

variable {V : Type} [Vals V]

variable {H : Host V} {o : alloc.vec.Vec U8} {t : Ts V}

/-! ### Lists of small things -/

/-- The bytes of a list: its length and its elements. -/
def listB {α : Type} (f : α → List ℕ) (xs : List α) : List ℕ := num xs.length ++ (xs.map f).flatten

theorem forall₂_map {α β : Type} (f : α → β) (xs : List α) : List.Forall₂ (fun x b => b = f x) xs (xs.map f) := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih => exact .cons rfl ih

theorem bools_writes (o : alloc.vec.Vec U8) (v : alloc.vec.Vec Bool) :
    Ret (save.bools o v) fun o' => vals o'.val = vals o.val ++ listB (fun b => [bit b]) v.val := by
  unfold save.bools
  refine (usize_writes _ _).bind fun o1 h1 => ?_
  rw [vlen] at h1
  unfold save.bools_loop
  refine (writes_loop0 (xs := v.val) (fun b => [bit b]) ?_ ?_ o1).mono fun o2 h2 => by rw [h2, h1, List.append_assoc]; rfl
  · intro o i hi
    exact rgo_if (fun _ => rgo (index_eq _ i hi) ((bool_writes _ _).bind fun o' h => (ret_succ i).bind fun j hj => ret_ok.2 ⟨o', j, rfl, hj, h⟩))
      (fun h => absurd ((lt_len _ i).2 hi) h)
  · intro o i hi
    exact rgo_if (fun h => absurd ((lt_len _ i).1 h) (by omega)) (fun _ => ret_ok.2 rfl)

theorem bools_reads (v : alloc.vec.Vec Bool) {n : Usize} (hn : n.val = v.val.length) :
    Gives (fun s i => restore.bools s i n) (listB (fun b => [bit b]) v.val) (· = v) := by
  intro s i hat
  unfold restore.bools
  refine (usize_reads n).step (by rw [hn]; exact hat) ?_
  rintro b j rfl hj hat
  refine rgo_if (fun h => absurd h (by simp)) fun _ => ?_
  unfold restore.bools_loop
  refine Ret.bind (reads_vec (forall₂_map _ _) hn ?_ ?_ hat) ?_
  · rintro v i x _ hv hx rfl hat
    refine rgo_if (fun _ => rgo_if (fun _ => (bool_reads x).last hat ?_) (fun h => absurd (len_lt hv) h)) (fun h => absurd rfl h)
    rintro _ j rfl hj
    exact (ret_push _ _).bind fun v' hv' => ret_ok.2 ⟨v', j, rfl, hv', hj⟩
  · intro v i hv
    exact rgo_if (fun _ => rgo_if (fun h => absurd h (not_lt_len hv)) (fun _ => ret_ok.2 rfl)) (fun h => absurd rfl h)
  · rintro _ ⟨v', k, rfl, hv, hk⟩
    refine ret_ok.2 ⟨v', k, rfl, ?_, alloc.vec.Vec.ext _ _ hv⟩
    simp only [listB, List.length_append]; rw [← hn]; omega

theorem filled_writes (o : alloc.vec.Vec U8) (v : alloc.vec.Vec (Option U64)) :
    Ret (do let o1 ← save.usize_ o (alloc.vec.Vec.len v); save.engine_loop1 o1 v 0#usize) fun o' =>
      vals o'.val = vals o.val ++ listB (fun x => opt (x.map (·.val))) v.val := by
  refine (usize_writes _ _).bind fun o1 h1 => ?_
  rw [vlen] at h1
  unfold save.engine_loop1
  refine (writes_loop0 (xs := v.val) (fun x => opt (x.map (·.val))) ?_ ?_ o1).mono fun o2 h2 => by rw [h2, h1, List.append_assoc]; rfl
  · intro o i hi
    exact rgo_if (fun _ => rgo (index_eq _ i hi) ((opt_writes _ _).bind fun o' h => (ret_succ i).bind fun j hj => ret_ok.2 ⟨o', j, rfl, hj, h⟩))
      (fun h => absurd ((lt_len _ i).2 hi) h)
  · intro o i hi
    exact rgo_if (fun h => absurd ((lt_len _ i).1 h) (by omega)) (fun _ => ret_ok.2 rfl)

theorem filled_reads (v : alloc.vec.Vec (Option U64)) {n : Usize} (hn : n.val = v.val.length) :
    Gives (fun s i => restore.filled s i n) (listB (fun x => opt (x.map (·.val))) v.val) (· = v) := by
  intro s i hat
  unfold restore.filled
  refine (usize_reads n).step (by rw [hn]; exact hat) ?_
  rintro b j rfl hj hat
  refine rgo_if (fun h => absurd h (by simp)) fun _ => ?_
  unfold restore.filled_loop
  refine Ret.bind (reads_vec (forall₂_map _ _) hn ?_ ?_ hat) ?_
  · rintro v i x _ hv hx rfl hat
    refine rgo_if (fun _ => rgo_if (fun _ => (opt_reads x).last hat ?_) (fun h => absurd (len_lt hv) h)) (fun h => absurd rfl h)
    rintro _ j rfl hj
    exact (ret_push _ _).bind fun v' hv' => ret_ok.2 ⟨v', j, rfl, hv', hj⟩
  · intro v i hv
    exact rgo_if (fun _ => rgo_if (fun h => absurd h (not_lt_len hv)) (fun _ => ret_ok.2 rfl)) (fun h => absurd rfl h)
  · rintro _ ⟨v', k, rfl, hv, hk⟩
    refine ret_ok.2 ⟨v', k, rfl, ?_, alloc.vec.Vec.ext _ _ hv⟩
    simp only [listB, List.length_append]; rw [← hn]; omega

theorem vars_writes (o : alloc.vec.Vec U8) (v : alloc.vec.Vec U32) :
    Ret (do let o1 ← save.usize_ o (alloc.vec.Vec.len v); save.live_loop0 o1 v 0#usize) fun o' =>
      vals o'.val = vals o.val ++ listB (fun x => num x.val) v.val := by
  refine (usize_writes _ _).bind fun o1 h1 => ?_
  rw [vlen] at h1
  unfold save.live_loop0
  refine (writes_loop0 (xs := v.val) (fun x => num x.val) ?_ ?_ o1).mono fun o2 h2 => by rw [h2, h1, List.append_assoc]; rfl
  · intro o i hi
    exact rgo_if (fun _ => rgo (index_eq _ i hi) (rgo rfl ((u32_writes _ _).bind fun o' h => (ret_succ i).bind fun j hj => ret_ok.2 ⟨o', j, rfl, hj, h⟩)))
      (fun h => absurd ((lt_len _ i).2 hi) h)
  · intro o i hi
    exact rgo_if (fun h => absurd ((lt_len _ i).1 h) (by omega)) (fun _ => ret_ok.2 rfl)

theorem vars_reads (v : alloc.vec.Vec U32) : Gives restore.vars (listB (fun x => num x.val) v.val) (· = v) := by
  intro s i hat
  unfold restore.vars
  refine (usize_reads (alloc.vec.Vec.len v)).step (by rw [vlen]; exact hat) ?_
  rintro b j rfl hj hat
  unfold restore.vars_loop
  refine Ret.bind (reads_vec (forall₂_map _ _) (vlen v) ?_ ?_ hat) ?_
  · rintro v i x _ hv hx rfl hat
    refine rgo_if (fun _ => rgo_if (fun _ => (u32_reads x).last hat ?_) (fun h => absurd (len_lt hv) h)) (fun h => absurd rfl h)
    rintro _ j rfl hj
    exact (ret_push _ _).bind fun v' hv' => ret_ok.2 ⟨v', j, rfl, hv', hj⟩
  · intro v i hv
    exact rgo_if (fun _ => rgo_if (fun h => absurd h (not_lt_len hv)) (fun _ => ret_ok.2 rfl)) (fun h => absurd rfl h)
  · rintro _ ⟨v', k, rfl, hv, hk⟩
    refine ret_ok.2 ⟨v', k, rfl, ?_, alloc.vec.Vec.ext _ _ hv⟩
    rw [vlen] at hj
    simp only [listB, List.length_append]; omega

/-! ### A table -/

abbrev RowTable (V : Type) := table.Table V (Row V)

theorem build_index_only {R V : Type} (K : coll.Key V) (I : coll.Tuple R V) (x : table.Table V R) :
    May (table.Table.build_index K I x) fun y => ∃ ix, y = { x with index := ix } := by
  unfold table.Table.build_index
  refine may_if (fun _ => may_ok.2 ⟨_, rfl⟩) (fun _ => (may_true _).bind fun _ _ => ?_)
  refine may_if (fun _ => ?_) (fun _ => may_ok.2 ⟨_, rfl⟩)
  exact (may_true _).bind fun _ _ => (may_true _).bind fun _ _ => (may_true _).bind fun ix _ => may_ok.2 ⟨ix, rfl⟩

/-- What a table needs to be written and read. -/
structure TableFits (x : RowTable V) : Prop where
  rows : ∀ r ∈ x.rows, r.val.length = x.width.val
  window : ∀ w, x.window = some w → WindowFits w x.width.val

/-- The table `x'`, restored in the place of the new table `x₀`, is as good as `x`. -/
structure LikeTable (x x₀ x' : RowTable V) : Prop where
  ok : ∃ seen, RowsOk (fun r : (Row V) => r.val) x' x.rows seen
  window : (x.window = none ∧ x'.window = none) ∨ ∃ w w', x.window = some w ∧ x'.window = some w' ∧ LikeWindow w w'
  added : x'.added = x.added
  width : x'.width = x₀.width
  changed : x'.changed = x₀.changed
  journal : x'.journal = x₀.journal

def TableB (H : Host V) (x : RowTable V) : List V → List ℕ → Prop := fun ts bs => ∀ (x₀ : RowTable V) (tsv : alloc.vec.Vec V) (s : Slice U8) (i : Usize),
  x₀.width.val = x.width.val → tsv.val = ts → At s i.val bs → Ret (restore.table H.key H.const H.row s tsv i x₀) fun r =>
    ∃ (j : Usize) (x' : RowTable V), r = (some j, x') ∧ j.val = i.val + bs.length ∧ LikeTable x x₀ x'

theorem stale_ret (v : alloc.vec.Vec (table.Feed (Row V))) :
    Ret (restore.table_loop0 v 0#usize) fun v' => ∀ f ∈ v'.val, f = .Stale := by
  unfold restore.table_loop0
  refine Ret.loop (fun x : alloc.vec.Vec (table.Feed (Row V)) × Usize => x.1.val.length = v.val.length ∧ x.2.val ≤ v.val.length ∧
      ∀ (j : ℕ) f, j < x.2.val → x.1.val[j]? = some f → f = .Stale)
    (fun x => v.val.length - x.2.val) _ ?_ ⟨rfl, by simp, by intro j f h; simp at h⟩
  rintro ⟨a, k⟩ ⟨h1, h2, h3⟩
  dsimp only at h1 h2 h3 ⊢
  unfold restore.table_loop0.body
  refine rgo_if (fun h => ?_) (fun h => ret_ok.2 ?_)
  · have h := (lt_len _ k).1 h
    refine (index_mut_ret a k h).bind ?_
    rintro ⟨y, back⟩ ⟨-, hb⟩
    refine (ret_succ k).bind fun k' hk' => ret_ok.2 ⟨⟨by dsimp only; rw [hb]; simpa using h1, by dsimp only; omega, ?_⟩, by dsimp only; omega⟩
    intro j f hj hf
    dsimp only at hj hf hb
    rw [hb, List.getElem?_set] at hf
    split_ifs at hf with hc
    · exact (Option.some.inj hf).symm
    · exact h3 j f (by omega) hf
  · have h : ¬ k.val < a.val.length := fun h' => h ((lt_len _ k).2 h')
    intro f hf
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hf
    exact h3 j _ (by omega) (List.getElem?_eq_getElem hj)

theorem feeds_stale {S : Set (Row V)} {l : List (table.Feed (Row V))} (h : ∀ f ∈ l, f = .Stale) : ∃ seen, FeedsOk S seen l := by
  induction l with
  | nil => exact ⟨[], .nil⟩
  | cons f l ih =>
    obtain ⟨seen, hs⟩ := ih fun f hf => h f (List.mem_cons_of_mem _ hf)
    obtain rfl := h f (by simp)
    exact ⟨∅ :: seen, .cons trivial hs⟩

/-- The end of `table`: the readers and the index are made anew. -/
theorem table_end {x x₀ : RowTable V} (hx : TableFits x) (hsmall : x.rows.card ≤ Usize.max) (hw : x₀.width.val = x.width.val) (win : Option (window.Window (Row V)))
    (hwin : (x.window = none ∧ win = none) ∨ ∃ w w', x.window = some w ∧ win = some w' ∧ LikeWindow w w')
    {j : Usize} {n : ℕ} (hj : j.val = n) {k : alloc.vec.Vec (table.Feed (Row V)) → Result (Option Usize × (RowTable V))}
    (hk : ∀ f, k f = do
      let t1 ← table.Table.build_index H.key H.row { x₀ with rows := x.rows, index := alloc.vec.Vec.new (coll.Buckets V (Row V)), window := win, added := x.added, feeds := f }
      ok (some j, t1)) :
    Ret (do let f ← restore.table_loop0 x₀.feeds 0#usize; k f) fun r =>
      ∃ (j : Usize) (x' : RowTable V), r = (some j, x') ∧ j.val = n ∧ LikeTable x x₀ x' := by
  refine (stale_ret _).bind fun f hf => ?_
  rw [hk]
  obtain ⟨seen, hs⟩ := feeds_stale (S := (↑x.rows : Set (Row V))) hf
  have hok : RowsOk (fun r : (Row V) => r.val) { x₀ with rows := x.rows, index := alloc.vec.Vec.new (coll.Buckets V (Row V)), window := win, added := x.added, feeds := f }
      x.rows seen := ⟨rfl, fun r hr => by dsimp only; rw [hw]; exact hx.rows r hr, .inl (by simp), hs, hsmall⟩
  refine Ret.bind ((ret_of_spec (build_index_spec H.key H.row (OnLoaded.rowlike_host H).rows _ hok)).and (build_index_only _ _ _)) ?_
  · rintro y ⟨⟨h1, -, -⟩, ix, rfl⟩
    exact ret_ok.2 ⟨j, _, rfl, hj, ⟨⟨seen, h1⟩, hwin, rfl, rfl, rfl, rfl⟩⟩

theorem table_writes (hf : H.Ok) (ht : TOk H t) {x : RowTable V} (hx : TableFits x) :
    Ret (save.table H.key H.insp H.row o t x) (Step H o t (TableB H x)) := by
  unfold save.table
  -- the rows fit in a vector, or `rows` has stopped
  refine Ret.bind (p := fun r => x.rows.card ≤ Usize.max ∧ Step H o t (FinB H x.rows) r) ?_ ?_
  · by_cases hs : x.rows.card ≤ Usize.max
    · exact (rows_writes hf ht _).mono fun r h => ⟨hs, h⟩
    · unfold save.rows coll.Rows.sorted ofList
      rw [dif_neg (by rwa [Finset.length_toList])]
      exact Ret.bind (p := fun _ => False) ret_fail fun _ h => h.elim
  rintro ⟨o1, t1⟩ ⟨hsmall, h1⟩
  cases hw : x.window with
  | none =>
    refine Ret.bind (p := Step H o t (FinB H x.rows ⋆ Just [0])) ((push_writes _ _).bind fun o2 h2 => ret_ok.2 (h1.just h2)) ?_
    rintro ⟨o2, t2⟩ h2
    refine (usize_writes _ _).bind fun o3 h3 => ret_ok.2 ((h2.just h3).mono ?_)
    rintro ts _ ⟨_, _, rfl, ⟨b1, _, rfl, q1, rfl⟩, rfl⟩ x₀ tsv s i hx₀ rfl hat
    simp only [List.append_assoc] at hat
    unfold restore.table
    refine (q1 x₀.width (fun r hr => by rw [hx₀]; exact hx.rows r hr) tsv rfl).step hat ?_
    rintro _ j1 rfl hj1 hat
    refine read_byte (x := 0#u8) hat fun j2 hj2 hat => ?_
    refine (usize_reads x.added).last hat ?_
    rintro _ j3 rfl hj3
    exact table_end hx hsmall hx₀ none (.inl ⟨hw, rfl⟩) (by simp only [List.length_append, List.length_singleton]; omega) fun f => rfl
  | some w =>
    refine Ret.bind (p := Step H o t ((FinB H x.rows ⋆ Just [1]) ⋆ WindowB H w x.width.val)) ((push_writes _ _).bind fun o2 h2 => ?_) ?_
    · have h2 := h1.just h2
      exact (window_writes hf h2.tok (hx.window w hw)).mono fun r h => h2.andThen h
    rintro ⟨o2, t2⟩ h2
    refine (usize_writes _ _).bind fun o3 h3 => ret_ok.2 ((h2.just h3).mono ?_)
    rintro ts _ ⟨_, _, rfl, ⟨_, b2, rfl, ⟨b1, _, rfl, q1, rfl⟩, q2⟩, rfl⟩ x₀ tsv s i hx₀ rfl hat
    simp only [List.append_assoc] at hat
    unfold restore.table
    refine (q1 x₀.width (fun r hr => by rw [hx₀]; exact hx.rows r hr) tsv rfl).step hat ?_
    rintro _ j1 rfl hj1 hat
    refine read_byte (x := 1#u8) hat fun j2 hj2 hat => ?_
    refine (q2 x₀.width hx₀ tsv rfl).step hat ?_
    rintro w' j hw' hj hat
    refine (usize_reads x.added).last hat ?_
    rintro _ j3 rfl hj3
    exact table_end hx hsmall hx₀ (some w') (.inr ⟨w, w', hw, rfl, hw'⟩) (by simp only [List.length_append, List.length_singleton]; omega) fun f => rfl

/-! ### Plans -/

abbrev Ob (V : Type) := engine.Obligation V (Row V)

theorem env_writes (hf : H.Ok) (ht : TOk H t) (e : eval.Env V) :
    Ret (save.env H.key H.insp o t e) (Step H o t (Read (fun ts s i => restore.env H.key H.const s ts i) (· = e))) := by
  unfold save.env
  refine (usize_writes _ _).bind fun o1 h1 => ?_
  rw [vlen] at h1
  have hs := Step.start (o' := o1) ht h1
  unfold save.env_loop
  refine (writes_loop (xs := e.vars.val) (fun x => Just (num x.1.val) ⋆ ValB H x.2) ?_ ?_ ht).mono fun r' h => (hs.andThen h).mono ?_
  · intro o t i hi ht
    refine rgo_if (fun _ => rgo (index_eq _ i hi) (rgo rfl ((u32_writes _ _).bind fun o2 h2 => (value_writes hf ht _).bind ?_))) (fun h => absurd ((lt_len _ i).2 hi) h)
    rintro ⟨o', t'⟩ h
    exact (ret_succ i).bind fun j hj => ret_ok.2 ⟨o', t', j, rfl, hj, (Step.start ht h2).andThen h⟩
  · intro o t i hi
    exact rgo_if (fun h => absurd ((lt_len _ i).1 h) (by omega)) (fun _ => ret_ok.2 rfl)
  rintro ts _ ⟨_, _, rfl, rfl, bss, rfl, hb⟩ tsv rfl s i hat
  unfold restore.env
  refine (usize_reads (alloc.vec.Vec.len e.vars)).step (by rw [vlen]; exact hat) ?_
  rintro b j rfl hj hat
  unfold restore.env_loop
  refine Ret.bind (reads_vec hb (vlen _) ?_ ?_ hat) ?_
  · rintro v i ⟨a, y⟩ _ hv hx ⟨_, _, rfl, rfl, hq⟩ hat
    refine rgo_if (fun _ => rgo_if (fun _ => (u32_reads a).step hat ?_) (fun h => absurd (len_lt hv) h)) (fun h => absurd rfl h)
    rintro b j rfl hj hat
    refine (hq tsv rfl).last hat ?_
    rintro b' j' rfl hj'
    exact (ret_push _ _).bind fun v' hv' => ret_ok.2 ⟨v', j', rfl, hv', by simp only [List.length_append]; omega⟩
  · intro v i hv
    exact rgo_if (fun _ => rgo_if (fun h => absurd h (not_lt_len hv)) (fun _ => ret_ok.2 rfl)) (fun h => absurd rfl h)
  · rintro _ ⟨v', k, rfl, hv, hk⟩
    refine ret_ok.2 ⟨_, k, rfl, ?_, by rw [alloc.vec.Vec.ext _ _ hv]⟩
    rw [vlen] at hj
    simp only [List.length_append]; omega

/-- `restore` accepts the obligation, with these relations and this number of excuses. -/
def Accepts (rels : List (eval.Relation V (Row V))) (ex : ℕ) (q : Ob V) : Prop :=
  (∃ x, rels[q.event.val]? = some (.Rows x) ∧ x.width.val = q.row.val.length) ∧ q.excuse.val < ex

theorem width_ret {rels : alloc.vec.Vec (eval.Relation V (Row V))} {p : U32} {x : RowTable V} (h : rels.val[p.val]? = some (.Rows x)) :
    Ret (restore.width rels (UScalar.cast .Usize p)) (· = some x.width) := by
  obtain ⟨hl, hx⟩ := List.getElem?_eq_some_iff.1 h
  have hp := cast_val p
  have hl' : (UScalar.cast .Usize p).val < rels.val.length := by rwa [hp]
  unfold restore.width
  refine rgo_if (fun h => absurd h (by rw [ge_iff_le, not_le]; exact (lt_len _ _).2 hl')) (fun _ => rgo (index_eq rels _ hl') ?_)
  have : rels.val[(UScalar.cast .Usize p).val] = .Rows x := by simp only [hp]; exact hx
  rw [this]; exact ret_ok.2 rfl

def ObB (H : Host V) (q : Ob V) : List V → List ℕ → Prop := fun ts bs => ∀ (rels : alloc.vec.Vec (eval.Relation V (Row V))) (ex : Usize), Accepts rels.val ex.val q →
  Read (fun ts s i => restore.obligation H.key H.const H.row s ts i rels ex) (· = q) ts bs

theorem obligation_writes (hf : H.Ok) (ht : TOk H t) (q : Ob V) :
    Ret (save.obligation H.key H.insp H.row o t q) (Step H o t (ObB H q)) := by
  unfold save.obligation
  refine (bool_writes _ _).bind fun o1 h1 => rgo rfl ((u32_writes _ _).bind fun o2 h2 => ?_)
  have s2 := (Step.start ht h1).just h2
  refine (row_writes hf ht q.row).bind ?_
  rintro ⟨o3, t3⟩ h3
  have s3 := s2.andThen h3
  refine (usize_writes _ _).bind fun o4 h4 => ?_
  have s4 := s3.just h4
  refine (env_writes (H := H) hf s4.tok q.env).mono fun r h => (s4.andThen h).mono ?_
  rintro ts _ ⟨_, _, rfl, ⟨_, _, rfl, ⟨_, _, rfl, ⟨_, _, rfl, rfl, rfl⟩, q3⟩, rfl⟩, q5⟩ rels ex ⟨⟨x, hx, hxw⟩, hex⟩ tsv rfl s i hat
  simp only [List.append_assoc] at hat
  unfold restore.obligation
  refine (bool_reads _).step hat ?_
  rintro _ j1 rfl hj1 hat
  refine (u32_reads _).step hat ?_
  rintro _ j2 rfl hj2 hat
  refine rgo rfl ((width_ret hx).bind ?_)
  rintro _ rfl
  refine (q3 (some x.width) (by rintro _ ⟨⟩; exact hxw) tsv rfl).step hat ?_
  rintro _ j3 rfl hj3 hat
  refine (usize_reads _).step hat ?_
  rintro _ j4 rfl hj4 hat
  refine rgo_if (fun h => absurd h (by rw [ge_iff_le, not_le]; exact hex)) fun _ => ?_
  refine (q5 tsv rfl).last hat ?_
  rintro _ j5 rfl hj5
  exact ret_ok.2 ⟨_, j5, rfl, by simp only [List.length_append]; omega, rfl⟩

/-- The plans of one time. -/
theorem obligations_reads {os : List (Ob V)} {tsv : alloc.vec.Vec V} {bs : List ℕ} (h : (Just (num os.length) ⋆ Each (ObB H) os) tsv.val bs)
    (hmax : os.length ≤ Usize.max) {rels : alloc.vec.Vec (eval.Relation V (Row V))} {ex : Usize} (hacc : ∀ q ∈ os, Accepts rels.val ex.val q)
    (u : U64) (a : coll.Agenda (Ob V)) {s : Slice U8} {i : Usize} (hat : At s i.val bs) :
    Ret (restore.obligations H.key H.const H.row s tsv i rels ex u a) fun r => ∃ (j : Usize) (a' : coll.Agenda (Ob V)), r = (some j, a') ∧
      j.val = i.val + bs.length ∧ a' = Function.update a u (a u ++ os) := by
  obtain ⟨_, _, rfl, rfl, bss, rfl, hb⟩ := h
  obtain ⟨n, hn⟩ := ret_usize_of hmax
  unfold restore.obligations
  refine (usize_reads n).step (bs := bss.flatten) (by rw [hn]; exact hat) ?_
  rintro _ j rfl hj hat
  unfold restore.obligations_loop
  refine Ret.bind (reads_fold (fun pre a' => a' = Function.update a u (a u ++ pre)) hb hn ?_ ?_ (by simp) hat) ?_
  · intro pre x suf a' i k bs hx _ hk ha hq hat
    refine rgo_if (fun _ => rgo_if (fun _ => (hq rels ex (hacc x (by rw [hx]; simp)) tsv rfl).last hat ?_) (fun h => absurd hk h)) (fun h => absurd rfl h)
    rintro b j rfl hj
    refine rgo rfl ((ret_succ k).bind fun k' hk' => ret_ok.2 ⟨_, j, k', rfl, hk', hj, ?_⟩)
    rw [ha]; simp
  · intro a i k hk
    exact rgo_if (fun _ => rgo_if (fun h => absurd (show k.val < _ from h) (by omega)) (fun _ => ret_ok.2 rfl)) (fun h => absurd rfl h)
  · rintro _ ⟨a', k, rfl, ha, hk⟩
    refine ret_ok.2 ⟨k, a', rfl, ?_, ha⟩
    rw [hn] at hj
    simp only [List.length_append]; omega

def AgendaB (H : Host V) (a : coll.Agenda (Ob V)) : List V → List ℕ → Prop := fun ts bs => ∀ (rels : alloc.vec.Vec (eval.Relation V (Row V))) (ex : Usize),
  (∀ u, ∀ q ∈ a u, Accepts rels.val ex.val q) → Read (fun ts s i => restore.agenda H.key H.const H.row s ts i rels ex) (· = a) ts bs

theorem agenda_writes (hf : H.Ok) (ht : TOk H t) (a : coll.Agenda (Ob V)) :
    Ret (save.agenda H.key H.insp H.row o t a) (Step H o t (AgendaB H a)) := by
  unfold save.agenda coll.Agenda.times
  refine Ret.bind (ret_listOf (Set.toFinite _)) fun v hv => (usize_writes _ _).bind fun o1 h1 => ?_
  rw [vlen] at h1
  have hs := Step.start (o' := o1) ht h1
  unfold save.agenda_loop0
  refine (writes_loop (xs := v.val) (fun u ts bs => (a u).length ≤ Usize.max ∧ (Just (num u.val) ⋆ (Just (num (a u).length) ⋆ Each (ObB H) (a u))) ts bs) ?_ ?_ ht).mono
    fun r' h => (hs.andThen h).mono ?_
  · intro o t i hi ht
    refine rgo_if (fun _ => rgo (index_eq _ i hi) ((number_writes _ _).bind fun o2 h2 => ?_)) (fun h => absurd ((lt_len _ i).2 hi) h)
    generalize v.val[i.val] = u at h2 ⊢
    refine Ret.bind (p := fun os : Slice (Ob V) => os.val = a u) ?_ fun os hos => (usize_writes _ _).bind fun o3 h3 => ?_
    · unfold coll.Agenda.at
      split
      · exact ret_ok.2 (by simp [Slice.from, Slice.val, Data.ListN.ListN.from_to_inverse])
      · exact ret_fail
    have hlen : (Slice.len os).val = (a u).length := by rw [← hos]; simp
    rw [hlen] at h3
    have s2 := Step.start ht h2
    have s3 := Step.start (t := t) ht h3
    refine Ret.bind (p := Step H o3 t (Each (ObB H) (a u))) ?_ ?_
    · unfold save.agenda_loop0_loop0
      refine writes_loop (xs := a u) (ObB H) ?_ ?_ ht
      · intro o t j hj ht
        have hj' : j.val < os.val.length := by rw [hos]; exact hj
        refine rgo_if (fun _ => rgo (slice_index_eq _ j hj') ((obligation_writes hf ht _).bind ?_)) (fun h => absurd ((slice_lt _ j).2 hj') h)
        rintro ⟨o', t'⟩ h
        refine (ret_succ j).bind fun j' hj'' => ret_ok.2 ⟨o', t', j', rfl, hj'', ?_⟩
        simpa only [hos] using h
      · intro o t j hj
        exact rgo_if (fun h => absurd ((slice_lt _ j).1 h) (by rw [hos]; omega)) (fun _ => ret_ok.2 rfl)
    · rintro ⟨o4, t4⟩ h4
      refine (ret_succ i).bind fun j hj => ret_ok.2 ⟨o4, t4, j, rfl, hj, (s2.andThen (s3.andThen h4)).mono fun ts bs h => ⟨?_, h⟩⟩
      rw [← hos]; exact os.property
  · intro o t i hi
    exact rgo_if (fun h => absurd ((lt_len _ i).1 h) (by omega)) (fun _ => ret_ok.2 rfl)
  rintro ts _ ⟨_, _, rfl, rfl, bss, rfl, hb⟩ rels ex hacc tsv rfl s i hat
  unfold restore.agenda
  refine (usize_reads (alloc.vec.Vec.len v)).step (bs := bss.flatten) (by rw [vlen]; exact hat) ?_
  rintro _ j rfl hj hat
  refine rgo (x := fun _ => []) rfl ?_
  unfold restore.agenda_loop
  refine Ret.bind (reads_fold (fun pre a' => ∀ u, a' u = if u ∈ pre then a u else []) hb (vlen v) ?_ ?_ (by simp) hat) ?_
  · rintro pre u suf a' i k _ hx _ hk ha ⟨hmax, _, a2, rfl, rfl, hq⟩ hat
    have hnew : u ∉ pre := by
      have hnd := hv.1
      rw [hx, List.nodup_append] at hnd
      intro h
      exact hnd.2.2 _ h _ (by simp) rfl
    refine rgo_if (fun _ => rgo_if (fun _ => (number_reads u).step hat ?_) (fun h => absurd hk h)) (fun h => absurd rfl h)
    rintro b j rfl hj hat
    refine (obligations_reads hq hmax (rels := rels) (ex := ex) (hacc _) b a' hat).bind ?_
    rintro _ ⟨j', a'', rfl, hj', rfl⟩
    refine (ret_succ k).bind fun k' hk' => ret_ok.2 ⟨_, j', k', rfl, hk', by simp only [List.length_append] at hj' ⊢; omega, ?_⟩
    intro u'
    by_cases hu : u' = b
    · subst hu
      rw [Function.update_self, ha, if_neg hnew, if_pos (by simp)]; rfl
    · rw [Function.update_of_ne hu, ha]; simp [hu]
  · intro a i k hk
    exact rgo_if (fun _ => rgo_if (fun h => absurd (show k.val < _ from h) (by omega)) (fun _ => ret_ok.2 rfl)) (fun h => absurd rfl h)
  · rintro _ ⟨a', k, rfl, ha, hk⟩
    refine ret_ok.2 ⟨a', k, rfl, ?_, ?_⟩
    · rw [vlen] at hj
      simp only [List.length_append]; omega
    · funext u
      rw [ha]
      split_ifs with h
      · rfl
      · symm; by_contra hc; exact h ((hv.2 u).2 hc)

end EnfflashVerified.Gen.State
