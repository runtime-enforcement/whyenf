/-
  **Aggregations in the state file.**
-/
import Proof.Named.State.Tables

namespace EnfflashVerified.Gen.State
open Named Aeneas Aeneas.Std Result ControlFlow enfflash_core EnfflashCore
open Classical

variable {V : Type} [Vals V]

variable {H : Host V} {o : alloc.vec.Vec U8} {t : Ts V}

/-! ### The columns have all variables of the groups and arguments -/

theorem among_ret (xs : alloc.vec.Vec U32) (x : U32) : Ret (restore.among xs x) fun b => x ∈ xs.val → b = true := by
  unfold restore.among restore.among_loop
  refine Ret.loop (fun y : Bool × Usize => y.2.val ≤ xs.val.length ∧ (x ∈ xs.val.take y.2.val → y.1 = true)) (fun y => xs.val.length - y.2.val) _ ?_ ⟨by simp, by simp⟩
  rintro ⟨b, i⟩ ⟨hi, hb⟩
  dsimp only at hi hb ⊢
  unfold restore.among_loop.body
  refine rgo_if (fun h => ?_) (fun h => ret_ok.2 ?_)
  · have h := (lt_len _ i).1 h
    refine rgo (index_eq _ i h) (Ret.bind (p := fun b' : Bool => x ∈ xs.val.take (i.val + 1) → b' = true) ?_ fun b' hb' =>
      (ret_succ i).bind fun j hj => ret_ok.2 ⟨⟨by dsimp only; omega, by dsimp only; rw [hj]; exact hb'⟩, by dsimp only; omega⟩)
    refine rgo_if (fun _ => ret_ok.2 fun _ => rfl) (fun hne => ret_ok.2 fun hx => ?_)
    rcases (mem_take_succ h x).1 hx with hx | hx
    · exact hb hx
    · exact absurd hx.symm hne
  · have : xs.val.length ≤ i.val := by by_contra hc; exact h ((lt_len _ i).2 (by omega))
    rwa [List.take_of_length_le this] at hb

theorem all_among_ret (xs ys : alloc.vec.Vec U32) (h : ∀ x ∈ xs.val, x ∈ ys.val) : Ret (restore.all_among xs ys) (· = true) := by
  unfold restore.all_among restore.all_among_loop
  refine Ret.loop (fun y : Bool × Usize => y.2.val ≤ xs.val.length ∧ y.1 = true) (fun y => xs.val.length - y.2.val) _ ?_ ⟨by simp, rfl⟩
  rintro ⟨b, i⟩ ⟨hi, hb⟩
  dsimp only at hi hb ⊢
  subst hb
  unfold restore.all_among_loop.body
  refine rgo_if (fun hlt => ?_) (fun _ => ret_ok.2 rfl)
  have hlt := (lt_len _ i).1 hlt
  refine rgo (index_eq _ i hlt) ((among_ret ys _).bind fun b hb => ?_)
  obtain rfl := hb (h _ (List.getElem_mem hlt))
  exact rgo (x := true) rfl ((ret_succ i).bind fun j hj => ret_ok.2 ⟨⟨by dsimp only; omega, rfl⟩, by dsimp only; omega⟩)

section
variable {S : Sem V} {w : U32 → Option V} {cols : alloc.vec.Vec U32} (hw : ∀ x, w x ≠ none → x ∈ cols.val)
include hw

mutual
theorem term_in_ret (x : eval.Term V) (h : Draft.Term.eval? (V := S.voc) w (Term.abs S x) ≠ none) : Ret (restore.term_in x cols) (· = true) := by
  cases x with
  | Var x =>
    rw [restore.term_in]
    exact (among_ret _ _).mono fun b hb => hb (hw x fun hn => h (by simp only [Term.abs]; rw [eval?_var]; exact hn))
  | Const c => rw [restore.term_in]; exact ret_ok.2 rfl
  | App f ts =>
    rw [restore.term_in]
    refine terms_in_ret ts fun hn => h ?_
    simp only [Term.abs]; rw [eval?_app, hn]; rfl
termination_by structural x

theorem terms_in_ret (xs : eval.Terms V) (h : Draft.evalList? (V := S.voc) w (Terms.abs S xs) ≠ none) : Ret (restore.terms_in xs cols) (· = true) := by
  cases xs with
  | Nil => rw [restore.terms_in]; exact ret_ok.2 rfl
  | Cons x xs =>
    rw [restore.terms_in]
    simp only [Terms.abs, evalList?_cons] at h
    refine (term_in_ret x fun hn => h (by rw [hn]; rfl)).bind ?_
    rintro _ rfl
    refine terms_in_ret xs fun hn => h ?_
    rw [hn]; cases Draft.Term.eval? (V := S.voc) w (Term.abs S x) <;> rfl
termination_by structural xs
end
end

theorem fits_ret {S : Sem V} {prog : engine.Program V} {d : Usize} {cols : alloc.vec.Vec U32} {p f args groups vars c}
    (hd : prog.defs.val[d.val]? = some (.Agg p f args groups vars c)) (h : AggOk S cols.val groups.val args) :
    Ret (restore.fits prog d cols) (· = true) := by
  obtain ⟨hl, he⟩ := List.getElem?_eq_some_iff.1 hd
  have h := h.1 (fun x => if x ∈ cols.val then some (Vals.of (.int 0)) else none) (fun x hx => by simp [hx])
  have hw : ∀ x, (if x ∈ cols.val then some (Vals.of (.int 0) : V) else none) ≠ none → x ∈ cols.val := by
    intro x hx; by_contra hc; exact hx (if_neg hc)
  unfold restore.fits
  refine rgo_if (fun h => absurd h (by rw [ge_iff_le, not_le]; exact (lt_len _ _).2 hl)) (fun _ => rgo (index_eq _ d hl) ?_)
  rw [he]
  refine (all_among_ret groups cols fun x hx => hw x (h.1 x hx)).bind ?_
  rintro _ rfl
  exact terms_in_ret (S := S) hw args h.2

/-! ### Maps -/

theorem insert_new {K T : Type} (I : coll.Key K) (m : List (K × T)) {k : K} (h : k ∉ m.map Prod.fst) (x : T) :
    ∃ y, coll.Map.insert I m k x = ok (y, m ++ [(k, x)]) := by
  refine ⟨_, congrArg ok (Prod.ext rfl ?_)⟩
  show m.filter (·.1 ≠ k) ++ [(k, x)] = _
  rw [List.filter_eq_self.2]
  intro a ha
  simp only [decide_not, Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not]
  rintro rfl; exact h (List.mem_map_of_mem ha)

theorem rows_at_ret {K R : Type} (I : coll.Key K) (J : coll.Key R) {m : List (K × Finset R)} (h : (m.map Prod.fst).Nodup) {k : K} {rs : Finset R}
    (hk : (k, rs) ∈ m) : Ret (coll.MapKRows.rows_at I J m k) fun v => v.val = rs.toList := by
  unfold coll.MapKRows.rows_at
  rw [show List.lookup k m = some rs from (lookup_iff h k rs).2 hk]
  exact ret_ofList _

theorem vec_at_eq {K R : Type} (I : coll.Key K) (C : core.clone.Clone R) {m : List (K × alloc.vec.Vec R)} (h : (m.map Prod.fst).Nodup) {k : K}
    {rs : alloc.vec.Vec R} (hk : (k, rs) ∈ m) : coll.MapKVec.vec_at I C m k = ok rs := by
  unfold coll.MapKVec.vec_at
  rw [show List.lookup k m = some rs from (lookup_iff h k rs).2 hk]; rfl

/-- The key of the next element is new. -/
theorem key_new {K T : Type} {m pre suf : List (K × T)} {x : K × T} (h : (m.map Prod.fst).Nodup) (hx : m = pre ++ x :: suf) : x.1 ∉ pre.map Prod.fst := by
  rw [hx, List.map_append, List.nodup_append] at h
  intro hc
  exact h.2.2 _ hc _ (by simp) rfl

/-! ### An aggregation -/

/-- What the state of an aggregation needs to be written and read. -/
structure LiveFits (l : engine.Live (Row V)) : Prop where
  snap : ∀ r ∈ l.snap, r.val.length = l.cols.val.length
  members : (l.members.map Prod.fst).Nodup
  widths : ∀ x ∈ l.members, ∀ r ∈ x.2, r.val.length = l.cols.val.length
  results : (l.results.map Prod.fst).Nodup

def LiveB (H : Host V) (l : engine.Live (Row V)) : List V → List ℕ → Prop := fun ts bs =>
  ∀ (rels : alloc.vec.Vec (eval.Relation V (Row V))) (prog : engine.Program V) (d : Usize),
    (∃ x, rels.val[l.source.val]? = some (.Rows x) ∧ x.width.val = l.cols.val.length) → Ret (restore.fits prog d l.cols) (· = true) →
      Read (fun ts s i => restore.live H.key H.const H.row s ts i rels prog d) (· = l) ts bs

theorem live_writes (hf : H.Ok) (ht : TOk H t) {l : engine.Live (Row V)} (hl : LiveFits l) :
    Ret (save.live H.key H.insp H.row o t l) (Step H o t (LiveB H l)) := by
  unfold save.live
  refine rgo rfl ((u32_writes _ _).bind fun o1 h1 => ?_)
  have hv := vars_writes o1 l.cols
  -- the columns are written in two steps
  refine Ret.bind (p := fun o2 => Ret (save.live_loop0 o2 l.cols 0#usize) fun o3 => vals o3.val = vals o1.val ++ listB (fun x => num x.val) l.cols.val) ?_ fun o2 h2 => h2.bind fun o3 h3 => ?_
  · rcases ret_iff.1 (usize_writes o1 (alloc.vec.Vec.len l.cols)) with ⟨x, hx, -⟩ | ⟨e, he, hs⟩
    · rw [hx]; exact ret_ok.2 (by rw [hx] at hv; exact ret_iff.2 (by simpa using ret_iff.1 hv))
    · rw [he]; exact ret_fail hs
  have s3 := (Step.start ht h1).just h3
  refine (rows_writes hf ht l.snap).bind ?_
  rintro ⟨o4, t4⟩ h4
  have s4 := s3.andThen h4
  refine (ret_ofList _).bind fun keys hkeys => (usize_writes _ _).bind fun o5 h5 => ?_
  have hklen : keys.val.length = l.members.length := by rw [hkeys, List.length_map]
  rw [vlen, hklen] at h5
  have s5 := s4.just h5
  refine Ret.bind (p := Step H o5 t4 (Each (fun x : (Row V) × Finset (Row V) => RowB H x.1 ⋆ FinB H x.2) l.members)) ?_ ?_
  · unfold save.live_loop1
    refine writes_loop _ ?_ ?_ s4.tok
    · intro o t i hi ht
      have hi' : i.val < keys.val.length := by omega
      have hk : keys.val[i.val] = l.members[i.val].1 := by simp only [hkeys]; exact List.getElem_map ..
      refine rgo_if (fun _ => rgo (index_eq _ i hi') ((row_writes hf ht _).bind ?_)) (fun h => absurd ((lt_len _ i).2 hi') h)
      rw [hk]
      rintro ⟨o', t'⟩ h
      refine (rows_at_ret _ _ hl.members (List.getElem_mem hi)).bind fun v hv => (rows_list_writes0 hf h.tok v).bind ?_
      rintro ⟨o'', t''⟩ h'
      exact (ret_succ i).bind fun j hj => ret_ok.2 ⟨o'', t'', j, rfl, hj, h.andThen (h'.mono fun _ _ => rows_reads hv)⟩
    · intro o t i hi
      exact rgo_if (fun h => absurd ((lt_len _ i).1 h) (by omega)) (fun _ => ret_ok.2 rfl)
  rintro ⟨o6, t6⟩ h6
  have s6 := s5.andThen h6
  refine (ret_ofList _).bind fun keys' hkeys' => (usize_writes _ _).bind fun o7 h7 => ?_
  have hklen' : keys'.val.length = l.results.length := by rw [hkeys', List.length_map]
  rw [vlen, hklen'] at h7
  have s7 := s6.just h7
  unfold save.live_loop2
  refine (writes_loop (xs := l.results) (fun x : (Row V) × alloc.vec.Vec (Row V) => RowB H x.1 ⋆ RowsListB H x.2) ?_ ?_ s6.tok).mono fun r h => (s7.andThen h).mono ?_
  · intro o t i hi ht
    have hi' : i.val < keys'.val.length := by omega
    have hk : keys'.val[i.val] = l.results[i.val].1 := by simp only [hkeys']; exact List.getElem_map ..
    refine rgo_if (fun _ => rgo (index_eq _ i hi') ((row_writes hf ht _).bind ?_)) (fun h => absurd ((lt_len _ i).2 hi') h)
    rw [hk]
    rintro ⟨o', t'⟩ h
    refine rgo (vec_at_eq _ _ hl.results (List.getElem_mem hi)) ((rows_list_writes0 hf h.tok _).bind ?_)
    rintro ⟨o'', t''⟩ h'
    exact (ret_succ i).bind fun j hj => ret_ok.2 ⟨o'', t'', j, rfl, hj, h.andThen (h'.mono fun _ _ => rows_list_reads)⟩
  · intro o t i hi
    exact rgo_if (fun h => absurd ((lt_len _ i).1 h) (by omega)) (fun _ => ret_ok.2 rfl)
  -- reading
  rintro ts _ ⟨_, _, rfl, ⟨_, _, rfl, ⟨_, _, rfl, ⟨_, _, rfl, ⟨_, _, rfl, ⟨_, _, rfl, rfl, rfl⟩, q4⟩, rfl⟩, ⟨bs6, rfl, q6⟩⟩, rfl⟩, ⟨bs8, rfl, q8⟩⟩
    rels prog d ⟨x, hx, hxw⟩ hfits tsv rfl s i hat
  simp only [List.append_assoc] at hat
  unfold restore.live
  refine (u32_reads _).step hat ?_
  rintro b1 j1 rfl hj1 hat
  refine (vars_reads l.cols).step hat ?_
  rintro b2 j2 rfl hj2 hat
  refine rgo rfl ((width_ret hx).bind ?_)
  rintro _ rfl
  have hwc : x.width = alloc.vec.Vec.len l.cols := UScalar.eq_of_val_eq (by rw [vlen]; exact hxw)
  refine rgo_if (fun h => absurd h (by simp [hwc])) (fun _ => hfits.bind ?_)
  rintro _ rfl
  refine (q4 x.width (fun r hr => by rw [hxw]; exact hl.snap r hr) tsv rfl).step hat ?_
  rintro b3 j3 rfl hj3 hat
  -- the groups
  refine Gives.step (dec := fun s i => restore.members H.key H.const H.row s tsv i x.width) (a := num l.members.length ++ bs6.flatten) (P := (· = l.members)) ?_
    (by rw [List.append_assoc]; exact hat) ?_
  · intro s i hat
    obtain ⟨n, hn⟩ := ret_usize_of (show l.members.length ≤ Usize.max by rw [← hklen]; exact keys.property)
    unfold restore.members
    refine (usize_reads n).step (by rw [hn]; exact hat) ?_
    rintro b j rfl hj hat
    refine rgo (x := []) rfl ?_
    unfold restore.members_loop
    refine Ret.bind (reads_fold (fun pre m => m = pre) q6 hn ?_ ?_ rfl hat) ?_
    · rintro pre ⟨k, rs⟩ suf m i q _ hx' _ hk rfl ⟨_, _, rfl, hq1, hq2⟩ hat
      refine rgo_if (fun _ => rgo_if (fun _ => (hq1 none (by simp) tsv rfl).step hat ?_) (fun h => absurd hk h)) (fun h => absurd rfl h)
      rintro k' j rfl hj hat
      refine (hq2 x.width (fun r hr => by rw [hxw]; exact hl.widths _ (by rw [hx']; simp) r hr) tsv rfl).last hat ?_
      rintro rs' j' rfl hj'
      obtain ⟨y, hy⟩ := insert_new H.row.KeyInst m (key_new hl.members hx') rs'
      exact rgo hy ((ret_succ q).bind fun q' hq' => ret_ok.2 ⟨_, j', q', rfl, hq', by simp only [List.length_append]; omega, rfl⟩)
    · intro a i k hk
      exact rgo_if (fun _ => rgo_if (fun h => absurd (show k.val < _ from h) (by omega)) (fun _ => ret_ok.2 rfl)) (fun h => absurd rfl h)
    · rintro _ ⟨m, k, rfl, rfl, hk⟩
      refine ret_ok.2 ⟨_, k, rfl, ?_, rfl⟩
      rw [hn] at hj
      simp only [List.length_append]; omega
  rintro b4 j4 rfl hj4 hat
  -- the results
  refine Gives.last (dec := fun s i => restore.results H.key H.const H.row s tsv i) (a := num l.results.length ++ bs8.flatten) (P := (· = l.results)) ?_ hat ?_
  · intro s i hat
    obtain ⟨n, hn⟩ := ret_usize_of (show l.results.length ≤ Usize.max by rw [← hklen']; exact keys'.property)
    unfold restore.results
    refine (usize_reads n).step (by rw [hn]; exact hat) ?_
    rintro b j rfl hj hat
    refine rgo (x := []) rfl ?_
    unfold restore.results_loop
    refine Ret.bind (reads_fold (fun pre m => m = pre) q8 hn ?_ ?_ rfl hat) ?_
    · rintro pre ⟨k, rs⟩ suf m i q _ hx' _ hk rfl ⟨_, _, rfl, hq1, hq2⟩ hat
      refine rgo_if (fun _ => rgo_if (fun _ => (hq1 none (by simp) tsv rfl).step hat ?_) (fun h => absurd hk h)) (fun h => absurd rfl h)
      rintro k' j rfl hj hat
      refine (hq2 none (by intro w hw; cases hw) tsv rfl).last hat ?_
      rintro rs' j' rfl hj'
      obtain ⟨y, hy⟩ := insert_new H.row.KeyInst m (key_new hl.results hx') rs'
      exact rgo hy ((ret_succ q).bind fun q' hq' => ret_ok.2 ⟨_, j', q', rfl, hq', by simp only [List.length_append]; omega, rfl⟩)
    · intro a i k hk
      exact rgo_if (fun _ => rgo_if (fun h => absurd (show k.val < _ from h) (by omega)) (fun _ => ret_ok.2 rfl)) (fun h => absurd rfl h)
    · rintro _ ⟨m, k, rfl, rfl, hk⟩
      refine ret_ok.2 ⟨_, k, rfl, ?_, rfl⟩
      rw [hn] at hj
      simp only [List.length_append]; omega
  rintro b5 j5 rfl hj5
  refine ret_ok.2 ⟨_, j5, rfl, ?_, rfl⟩
  simp only [List.length_append] at *; omega

end EnfflashVerified.Gen.State
