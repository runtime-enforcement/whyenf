/-
  **The types of the program**: their readers give back what `Efc/Encode.lean` writes, in the engine's types.
-/
import Proof.Named.Bytes.Terms
import Spec.OnLoaded

namespace EnfflashVerified.Named.Bytes
open Aeneas Aeneas.Std Efc.Bytes enfflash_core Efc

theorem At.assoc {s : Slice U8} {i : ℕ} {xs ys zs : List UInt8} (h : At s i (xs ++ (ys ++ zs))) : At s i ((xs ++ ys) ++ zs) := by
  rwa [List.append_assoc]

theorem At.assoc3 {s : Slice U8} {i : ℕ} {xs ys zs ws : List UInt8} (h : At s i (xs ++ (ys ++ (zs ++ ws)))) :
    At s i ((xs ++ (ys ++ zs)) ++ ws) := by simpa [List.append_assoc] using h

theorem At.nil {s : Slice U8} {i : ℕ} {xs : List UInt8} (h : At s i xs) : At s i (xs ++ []) := by simpa using h

section
variable {A B C : Type} (CA : load.Code A) (CB : load.Code B) (CC : load.Code C) {xs ys zs : List UInt8} {a : A} {b : B} {c : C}

theorem pair_reads (h1 : Reads CA.read xs a) (h2 : Reads CB.read ys b) :
    Reads (Pair.Insts.Enfflash_coreLoadCode.read CA CB) (xs ++ ys) (a, b) := by
  intro s i hs
  obtain ⟨j, hj, e1, hs⟩ := h1.next hs
  obtain ⟨k, hk, e2⟩ := h2 s j hs
  exact ⟨k, by simp; omega, go e1 (go e2 rfl)⟩

theorem trip_reads (h1 : Reads CA.read xs a) (h2 : Reads CB.read ys b) (h3 : Reads CC.read zs c) :
    Reads (TupleABC.Insts.Enfflash_coreLoadCode.read CA CB CC) (xs ++ (ys ++ zs)) (a, b, c) := by
  intro s i hs
  obtain ⟨j, hj, e1, hs⟩ := h1.next hs
  obtain ⟨k, hk, e2, hs⟩ := h2.next hs
  obtain ⟨m, hm, e3⟩ := h3 s k hs
  exact ⟨m, by simp; omega, go e1 (go e2 (go e3 rfl))⟩
end

theorem usize_reads {n : ℕ} {v : Usize} (h : usize n = some v) :
    Reads Usize.Insts.Enfflash_coreLoadCode.read (nat 4 n) v := by
  unfold usize at h
  split at h
  swap; · simp at h
  rename_i hn
  simp only [Option.some.injEq] at h
  have hv : v.val = n := by rw [← h]; exact UScalar.ofNatCore_val_eq _
  obtain ⟨u, hu⟩ : ∃ u, u32 n = some u := ⟨_, dif_pos hn⟩
  intro s i hs
  obtain ⟨j, hj, e⟩ := reads32 hu s i hs
  refine ⟨j, hj, go e (go rfl ?_)⟩
  have : UScalar.cast .Usize u = v := by
    apply UScalar.eq_of_val_eq
    rw [UScalar.cast_val_eq, hv, ← u32_eq hu]
    exact Nat.mod_eq_of_lt (lt_of_lt_of_le hn pow32_le_usize)
  show Result.ok (some (UScalar.cast .Usize u, j)) = _
  rw [this]

macro "opts" "at" h:ident : tactic => `(tactic| simp only [Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff,
  Option.some.injEq, Option.map_eq_map, Option.map_eq_some_iff] at $h:ident)

variable (hf : Floats)
include hf

theorem arg_reads (x : Core.Arg) (b : eval.Arg V) (h : liftArg x = some b) (hv : Fits.arg x = true) :
    Reads (eval.Arg.Insts.Enfflash_coreLoadCode.read constant) (Encode.arg x) b := by
  cases x with
  | var x =>
    simp only [liftArg] at h; opts at h
    obtain ⟨u, hu, rfl⟩ := h
    refine Reads.tag fun s i j e hs => ?_
    obtain ⟨k, hk, e1⟩ := reads32 hu s j hs
    exact ⟨k, hk, go e (go e1 rfl)⟩
  | val v =>
    simp only [liftArg, Option.some.injEq] at h
    subst h
    refine Reads.tag fun s i j e hs => ?_
    obtain ⟨k, hk, e1⟩ := constant_reads hf v hv s j hs
    exact ⟨k, hk, go e (go e1 rfl)⟩

theorem atom_reads (x : Core.Atom) (b : eval.Atom V) (h : liftAtom x = some b) (hv : Fits.atom x = true) :
    Reads (eval.Atom.Insts.Enfflash_coreLoadCode.read constant) (Encode.atom x) b := by
  cases x with
  | pred p args =>
    simp only [liftAtom] at h; opts at h
    obtain ⟨u, hu, xs, has, rfl⟩ := h
    simp only [Fits.atom, List.all_eq_true] at hv
    refine Reads.tag fun s i j e hs => ?_
    obtain ⟨k, hk, e1, hs⟩ := (reads32 hu).next hs
    obtain ⟨m, hm, e2⟩ := list_reads (eval.Arg.Insts.Enfflash_coreLoadCode constant) Encode.arg has
      (fun a ha b hb => arg_reads hf a b hb (hv a ha)) s k hs
    exact ⟨m, by simp; omega, go e (go e1 (go e2 rfl))⟩
  | eq x v =>
    simp only [liftAtom] at h; opts at h
    obtain ⟨u, hu, rfl⟩ := h
    refine Reads.tag fun s i j e hs => ?_
    obtain ⟨k, hk, e1, hs⟩ := (reads32 hu).next hs
    obtain ⟨m, hm, e2⟩ := constant_reads hf v hv s k hs
    exact ⟨m, by simp; omega, go e (go e1 (go e2 rfl))⟩

theorem filter_reads : ∀ (x : Core.Filter) (b : eval.Filter V), liftFilter x = some b → Fits.filter x = true →
    Reads (load.filter constant) (Encode.filter x) b
  | .tt, b, h, _ | .ff, b, h, _ => by
    simp only [liftFilter, Option.some.injEq] at h
    subst h
    refine Reads.tag fun s i j e hs => ⟨j, by simp, ?_⟩
    rw [load.filter]; exact go e rfl
  | .pred p ts, b, h, hv => by
    simp only [liftFilter] at h; opts at h
    obtain ⟨u, hu, us, hus, rfl⟩ := h
    refine Reads.tag fun s i j e hs => ?_
    obtain ⟨k, hk, e1, hs⟩ := (reads32 hu).next hs
    obtain ⟨m, hm, e2⟩ := terms_reads hf ts us hus hv s k hs
    refine ⟨m, by simp; omega, ?_⟩
    rw [load.filter]; exact go e (go e1 (go e2 rfl))
  | .and x y, b, h, hv | .or x y, b, h, hv => by
    simp only [liftFilter] at h; opts at h
    obtain ⟨u, hu, w, hw, rfl⟩ := h
    simp only [Fits.filter, Bool.and_eq_true] at hv
    refine Reads.tag fun s i j e hs => ?_
    obtain ⟨k, hk, e1, hs⟩ := (filter_reads x u hu hv.1).next hs
    obtain ⟨m, hm, e2⟩ := filter_reads y w hw hv.2 s k hs
    refine ⟨m, by simp; omega, ?_⟩
    rw [load.filter]; exact go e (go e1 (go e2 rfl))
  | .not x, b, h, hv => by
    simp only [liftFilter] at h; opts at h
    obtain ⟨u, hu, rfl⟩ := h
    refine Reads.tag fun s i j e hs => ?_
    obtain ⟨k, hk, e1⟩ := filter_reads x u hu hv s j hs
    refine ⟨k, hk, ?_⟩
    rw [load.filter]; exact go e (go e1 rfl)

theorem clause_reads (x : Core.Clause) (b : eval.Clause V) (h : liftClause x = some b) (hv : Fits.clause x = true) :
    Reads (eval.Clause.Insts.Enfflash_coreLoadCode.read constant) (Encode.clause x) b := by
  simp only [liftClause] at h; opts at h
  obtain ⟨gs, hg, f, hfl, rfl⟩ := h
  simp only [Fits.clause, Bool.and_eq_true, List.all_eq_true] at hv
  intro s i hs
  obtain ⟨j, hj, e1, hs⟩ := (list_reads (alloc.vec.Vec.Insts.Enfflash_coreLoadCode
    (eval.Atom.Insts.Enfflash_coreLoadCode constant)) (list Encode.atom) hg fun k hk b hb =>
      list_reads (eval.Atom.Insts.Enfflash_coreLoadCode constant) Encode.atom hb fun a ha c hc =>
        atom_reads hf a c hc (hv.1 k hk a ha)).next hs
  obtain ⟨k, hk, e2⟩ := filter_reads hf _ f hfl hv.2 s j hs
  exact ⟨k, by simp [Encode.clause]; omega, go e1 (go e2 rfl)⟩

omit hf in
theorem when_reads (x : Core.When) (b : engine.When) (h : liftWhen x = some b) :
    Reads engine.When.Insts.Enfflash_coreLoadCode.read (Encode.when x) b := by
  cases x with
  | now =>
    simp only [liftWhen, Option.some.injEq] at h
    subst h
    exact Reads.tag fun s i j e hs => ⟨j, by simp, go e rfl⟩
  | delay n x | next n x =>
    simp only [liftWhen] at h; opts at h
    obtain ⟨u, hu, w, hw, rfl⟩ := h
    refine Reads.tag fun s i j e hs => ?_
    obtain ⟨k, hk, e1⟩ := pair_reads U64.Insts.Enfflash_coreLoadCode Usize.Insts.Enfflash_coreLoadCode
      (reads64 hu) (usize_reads hw) s j hs
    exact ⟨k, hk, go e (go e1 rfl)⟩

theorem rule_reads (x : Core.Rule) (b : engine.Rule V) (h : liftRule x = some b)
    (hv : (Fits.terms x.args && Fits.clause x.trigger) = true) :
    Reads (engine.Rule.Insts.Enfflash_coreLoadCode.read constant) (Encode.rule x) b := by
  simp only [liftRule] at h; opts at h
  obtain ⟨ev, h1, xs, h2, w, h3, c, h4, rfl⟩ := h
  simp only [Bool.and_eq_true] at hv
  intro s i hs
  obtain ⟨j, hj, e1, hs⟩ := (pair_reads Bool.Insts.Enfflash_coreLoadCode U32.Insts.Enfflash_coreLoadCode
    (bool_reads x.cause) (reads32 h1)).next (At.assoc hs)
  obtain ⟨k, hk, e2, hs⟩ := (terms_reads hf _ xs h2 hv.1).next hs
  obtain ⟨m, hm, e3⟩ := pair_reads engine.When.Insts.Enfflash_coreLoadCode (eval.Clause.Insts.Enfflash_coreLoadCode constant)
    (when_reads _ w h3) (clause_reads hf _ c h4 hv.2) s k hs
  exact ⟨m, by simp [Encode.rule] at *; omega, go e1 (go e2 (go e3 rfl))⟩

theorem section_reads (x : Core.Section) (b : engine.Section V) (h : liftSection x = some b)
    (hv : (x.rules.all fun r => Fits.terms r.args && Fits.clause r.trigger) = true) :
    Reads (engine.Section.Insts.Enfflash_coreLoadCode.read constant) (Encode.section_ x) b := by
  simp only [liftSection] at h; opts at h
  obtain ⟨rs, h1, rfl⟩ := h
  rw [List.all_eq_true] at hv
  intro s i hs
  obtain ⟨j, hj, e1⟩ := pair_reads Bool.Insts.Enfflash_coreLoadCode
    (alloc.vec.Vec.Insts.Enfflash_coreLoadCode (engine.Rule.Insts.Enfflash_coreLoadCode constant))
    (bool_reads x.fixpoint) (list_reads (engine.Rule.Insts.Enfflash_coreLoadCode constant) Encode.rule h1
      fun r hr b hb => rule_reads hf r b hb (hv r hr)) s i hs
  exact ⟨j, hj, go e1 rfl⟩

omit hf in
theorem cols_reads {l : List ℕ} {w : alloc.vec.Vec U32} (h : liftList u32 l = some w) :
    Reads (alloc.vec.Vec.Insts.Enfflash_coreLoadCode.read U32.Insts.Enfflash_coreLoadCode) (list (nat 4) l) w :=
  list_reads U32.Insts.Enfflash_coreLoadCode (nat 4) h fun _ _ _ hb => reads32 hb

theorem def_reads (x : Core.Def) (b : engine.Def V) (h : liftDef x = some b) (hv : Fits.def_ x = true) :
    Reads (engine.Def.Insts.Enfflash_coreLoadCode.read constant) (Encode.def_ x) b := by
  cases x with
  | table p cols a r =>
    simp only [liftDef] at h; opts at h
    obtain ⟨p', h1, cs, h2, c, h3, o, h4, rfl⟩ := h
    simp only [Fits.def_, Bool.and_eq_true] at hv
    refine Reads.tag fun s i j e hs => ?_
    obtain ⟨k, hk, e1, hs⟩ := (pair_reads U32.Insts.Enfflash_coreLoadCode
      (alloc.vec.Vec.Insts.Enfflash_coreLoadCode U32.Insts.Enfflash_coreLoadCode) (reads32 h1) (cols_reads h2)).next (At.assoc hs)
    obtain ⟨m, hm, e2⟩ := pair_reads (eval.Clause.Insts.Enfflash_coreLoadCode constant)
      (core.option.Option.Insts.Enfflash_coreLoadCode (eval.Clause.Insts.Enfflash_coreLoadCode constant))
      (clause_reads hf a c h3 hv.1) (opt_reads (eval.Clause.Insts.Enfflash_coreLoadCode constant) Encode.clause h4
        fun q hq b hb => clause_reads hf q b hb (by have := hv.2; rw [hq] at this; exact this)) s k hs
    exact ⟨m, by simp at *; omega, go e (go e1 (go e2 rfl))⟩
  | lagged p cols a b c =>
    simp only [liftDef] at h; opts at h
    obtain ⟨p', h1, cs, h2, a', h3, o, h4, c', h5, rfl⟩ := h
    refine Reads.tag fun s i j e hs => ?_
    obtain ⟨k, hk, e1, hs⟩ := (pair_reads U32.Insts.Enfflash_coreLoadCode
      (alloc.vec.Vec.Insts.Enfflash_coreLoadCode U32.Insts.Enfflash_coreLoadCode) (reads32 h1) (cols_reads h2)).next (At.assoc hs)
    obtain ⟨m, hm, e2⟩ := trip_reads U64.Insts.Enfflash_coreLoadCode
      (core.option.Option.Insts.Enfflash_coreLoadCode U64.Insts.Enfflash_coreLoadCode)
      (eval.Clause.Insts.Enfflash_coreLoadCode constant)
      (reads64 h3) (opt_reads U64.Insts.Enfflash_coreLoadCode (nat 8) h4 fun _ _ _ hb => reads64 hb)
      (clause_reads hf c c' h5 hv) s k hs
    exact ⟨m, by simp at *; omega, go e (go e1 (go e2 rfl))⟩
  | let_ p cols c =>
    simp only [liftDef] at h; opts at h
    obtain ⟨p', h1, cs, h2, c', h5, rfl⟩ := h
    refine Reads.tag fun s i j e hs => ?_
    obtain ⟨m, hm, e2⟩ := trip_reads U32.Insts.Enfflash_coreLoadCode
      (alloc.vec.Vec.Insts.Enfflash_coreLoadCode U32.Insts.Enfflash_coreLoadCode)
      (eval.Clause.Insts.Enfflash_coreLoadCode constant) (reads32 h1) (cols_reads h2) (clause_reads hf c c' h5 hv) s j hs
    exact ⟨m, hm, go e (go e2 rfl)⟩
  | agg p f args groups vars c =>
    simp only [liftDef] at h; opts at h
    obtain ⟨p', h1, f', h2, xs, h3, gs, h4, vs, h5, c', h6, rfl⟩ := h
    simp only [Fits.def_, Bool.and_eq_true] at hv
    refine Reads.tag fun s i j e hs => ?_
    obtain ⟨k, hk, e1, hs⟩ := (pair_reads U32.Insts.Enfflash_coreLoadCode U32.Insts.Enfflash_coreLoadCode
      (reads32 h1) (reads32 h2)).next (At.assoc hs)
    obtain ⟨m, hm, e2, hs⟩ := (terms_reads hf args xs h3 hv.1).next hs
    obtain ⟨n, hn, e3⟩ := trip_reads (alloc.vec.Vec.Insts.Enfflash_coreLoadCode U32.Insts.Enfflash_coreLoadCode)
      (alloc.vec.Vec.Insts.Enfflash_coreLoadCode U32.Insts.Enfflash_coreLoadCode)
      (eval.Clause.Insts.Enfflash_coreLoadCode constant) (cols_reads h4) (cols_reads h5) (clause_reads hf c c' h6 hv.2) s m hs
    exact ⟨n, by simp at *; omega, go e (go e1 (go e2 (go e3 rfl)))⟩

/-- The bytes of the program without the relations and the windows, nested as they are read. -/
def progBytes (p : Core.Program) : List UInt8 :=
  (list Encode.def_ p.defs ++ list Encode.section_ p.sections) ++
    (list (list (nat 4)) p.readers ++ list (list Encode.clause) p.excuses)

theorem prog_reads (p : Core.Program) (b : engine.Program V) (h : liftProgram p = some b)
    (h1 : p.defs.all Fits.def_ = true)
    (h2 : (p.sections.all (·.rules.all fun r => Fits.terms r.args && Fits.clause r.trigger)) = true)
    (h3 : p.excuses.all (·.all Fits.clause) = true) :
    Reads (engine.Program.Insts.Enfflash_coreLoadCode.read constant) (progBytes p) b := by
  simp only [liftProgram] at h; opts at h
  obtain ⟨ds, k1, ss, k2, rs, k3, es, k4, rfl⟩ := h
  simp only [List.all_eq_true] at h1 h3
  rw [List.all_eq_true] at h2
  intro s i hs
  obtain ⟨j, hj, e1, hs⟩ := (pair_reads
    (alloc.vec.Vec.Insts.Enfflash_coreLoadCode (engine.Def.Insts.Enfflash_coreLoadCode constant))
    (alloc.vec.Vec.Insts.Enfflash_coreLoadCode (engine.Section.Insts.Enfflash_coreLoadCode constant))
    (list_reads (engine.Def.Insts.Enfflash_coreLoadCode constant) Encode.def_ k1 fun d hd b hb => def_reads hf d b hb (h1 d hd))
    (list_reads (engine.Section.Insts.Enfflash_coreLoadCode constant) Encode.section_ k2
      fun d hd b hb => section_reads hf d b hb (h2 d hd))).next hs
  obtain ⟨k, hk, e2⟩ := pair_reads
    (alloc.vec.Vec.Insts.Enfflash_coreLoadCode (alloc.vec.Vec.Insts.Enfflash_coreLoadCode Usize.Insts.Enfflash_coreLoadCode))
    (alloc.vec.Vec.Insts.Enfflash_coreLoadCode (alloc.vec.Vec.Insts.Enfflash_coreLoadCode
      (eval.Clause.Insts.Enfflash_coreLoadCode constant)))
    (list_reads (alloc.vec.Vec.Insts.Enfflash_coreLoadCode Usize.Insts.Enfflash_coreLoadCode) (list (nat 4)) k3
      fun _ _ _ hb => list_reads Usize.Insts.Enfflash_coreLoadCode (nat 4) hb fun _ _ _ hc => usize_reads hc)
    (list_reads (alloc.vec.Vec.Insts.Enfflash_coreLoadCode (eval.Clause.Insts.Enfflash_coreLoadCode constant))
      (list Encode.clause) k4 fun cs hcs _ hb => list_reads (eval.Clause.Insts.Enfflash_coreLoadCode constant) Encode.clause hb
        fun c hc d hd => clause_reads hf c d hd (h3 cs hcs c hc)) s j hs
  exact ⟨k, by simp [progBytes] at *; omega, go e1 (go e2 rfl)⟩

/-! ## The relations, with their new tables -/

theorem rel_reads (H : Host) (tb : ℕ → table.Table V Row) (p : ℕ) (r : Core.Rel)
    (b : eval.Relation V Row) (h : liftRel tb p r = some b) (ht : OnLoaded.newTable H r = .ok (tb p))
    (hv : Fits.rel r = true) :
    Reads (eval.Relation.Insts.Enfflash_coreLoadCode.read H.key constant H.row) (Encode.rel r) b := by
  cases r with
  | rows w sparse =>
    simp only [liftRel, Option.some.injEq] at h
    subst h
    cases hw : usize w with
    | none => rw [OnLoaded.newTable, hw] at ht; simp [Result.ofOption] at ht
    | some u =>
      have ht : (if sparse then table.Table.sparse H.key H.row u core.num.Usize.MAX else table.Table.new H.key H.row u) = Result.ok (tb p) := by
        rw [OnLoaded.newTable, hw] at ht; simpa [Result.ofOption] using ht
      refine Reads.tag fun s i j e hs => ?_
      obtain ⟨k, hk, e1⟩ := pair_reads Usize.Insts.Enfflash_coreLoadCode Bool.Insts.Enfflash_coreLoadCode
        (usize_reads hw) (bool_reads sparse) s j hs
      refine ⟨k, hk, go e (go e1 ?_)⟩
      cases sparse
      · exact go (by simpa using ht) rfl
      · exact go (by simpa using ht) rfl
  | test args c =>
    simp only [liftRel] at h; opts at h
    obtain ⟨xs, h1, c', h2, rfl⟩ := h
    simp only [Fits.rel, Bool.and_eq_true, List.all_eq_true] at hv
    refine Reads.tag fun s i j e hs => ?_
    obtain ⟨k, hk, e1⟩ := pair_reads
      (alloc.vec.Vec.Insts.Enfflash_coreLoadCode (eval.Arg.Insts.Enfflash_coreLoadCode constant))
      (eval.Clause.Insts.Enfflash_coreLoadCode constant)
      (list_reads (eval.Arg.Insts.Enfflash_coreLoadCode constant) Encode.arg h1 fun a ha b hb => arg_reads hf a b hb (hv.1 a ha))
      (clause_reads hf c c' h2 hv.2) s j hs
    exact ⟨k, hk, go e (go e1 rfl)⟩
  | check f =>
    simp only [liftRel] at h; opts at h
    obtain ⟨u, hu, rfl⟩ := h
    refine Reads.tag fun s i j e hs => ?_
    obtain ⟨k, hk, e1⟩ := reads32 hu s j hs
    exact ⟨k, hk, go e (go e1 rfl)⟩

omit hf in
theorem window_reads (w : ℕ × ℕ × Option ℕ) (b : U32 × U64 × Option U64) (h : liftWindow w = some b) :
    Reads (TupleABC.Insts.Enfflash_coreLoadCode.read U32.Insts.Enfflash_coreLoadCode U64.Insts.Enfflash_coreLoadCode
      (core.option.Option.Insts.Enfflash_coreLoadCode U64.Insts.Enfflash_coreLoadCode)) (Encode.window w) b := by
  simp only [liftWindow] at h; opts at h
  obtain ⟨p, h1, a, h2, o, h3, rfl⟩ := h
  exact trip_reads _ _ _ (reads32 h1) (reads64 h2)
    (opt_reads U64.Insts.Enfflash_coreLoadCode (nat 8) h3 fun _ _ _ hb => reads64 hb)
end EnfflashVerified.Named.Bytes
