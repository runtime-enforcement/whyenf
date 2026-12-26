/-
  **A program that passes the engine's check can be copied into the engine's types**
  (`engineOf_exists`), if its lists are shorter than `2³²` and the bounds of its lagged tables
  below `2⁶⁴` (`sizesOk`, which `Efc.Check.ok` does not check): with new tables of the widths of
  its relations, as the end theorem asks (`EngineOf`, `Blank`).
-/
import Proof.Passes
import Proof.Compiler.Order
import Spec.Final

namespace EnfflashVerified.LiftExists
open Aeneas Aeneas.Std enfflash_core enfflash_core.eval enfflash_core.engine EnfflashCore
open Efc.Core Efc.Check

variable {V : Type} [Vals V]

/-! ### The sizes that `Efc.Check.ok` does not check -/

def atomSizes : Efc.Core.Atom → Bool
  | .pred _ args => decide (args.length < big)
  | .eq .. => true

def clauseSizes (c : Efc.Core.Clause) : Bool :=
  decide (c.guards.length < big) && c.guards.all fun k => decide (k.length < big) && k.all atomSizes

def defSizes : Efc.Core.Def → Bool
  | .table _ cols a r => decide (cols.length < big) && clauseSizes a && r.all clauseSizes
  | .lagged _ cols a b c =>
    decide (cols.length < big) && decide (a < big * big) && b.all (fun b => decide (b < big * big)) && clauseSizes c
  | .let_ _ cols c => decide (cols.length < big) && clauseSizes c
  | .agg _ _ _ groups vars c => decide (groups.length < big) && decide (vars.length < big) && clauseSizes c

def relSizes : Efc.Core.Rel → Bool
  | .rows w _ => decide (w < big)
  | .test args c => decide (args.length < big) && clauseSizes c
  | .check _ => true

/-- The lists are shorter than `2³²`, the widths below it, and the bounds of the lagged tables
    below `2⁶⁴`. -/
def sizesOk (l : Loaded) : Bool :=
  l.prog.defs.all defSizes && l.rels.all relSizes &&
    decide (l.prog.sections.length < big) &&
    l.prog.sections.all (fun s => decide (s.rules.length < big) && s.rules.all fun r => clauseSizes r.trigger) &&
    decide (l.prog.excuses.length < big) &&
    l.prog.excuses.all (fun cs => decide (cs.length < big) && cs.all clauseSizes)

/-! ### Lifts exist -/

theorem big_eq : big = 2 ^ 32 := rfl

theorem u32_ex {n : ℕ} (h : n < big) : ∃ x, u32 n = some x := ⟨_, dif_pos h⟩
theorem usize_ex {n : ℕ} (h : n < big) : ∃ x, usize n = some x := ⟨_, dif_pos h⟩
theorem u64_ex {n : ℕ} (h : n < big * big) : ∃ x, u64? n = some x := ⟨_, dif_pos (by rw [big_eq] at h; omega)⟩

theorem lt_usize {n : ℕ} (h : n < big) : n ≤ Usize.max := by
  rcases Usize.bounds_eq with e | e <;> rw [e] <;> simp only [big, U32.max, U64.max, U32.numBits, U64.numBits] at * <;>
    simp at * <;> omega

theorem mapM_ex {α β : Type} {f : α → Option β} {l : List α} (h : ∀ a ∈ l, ∃ b, f a = some b) :
    ∃ l', l.mapM f = some l' ∧ l'.length = l.length := by
  induction l with
  | nil => exact ⟨[], rfl, rfl⟩
  | cons a l ih =>
    obtain ⟨b, hb⟩ := h a List.mem_cons_self
    obtain ⟨l', hl, hn⟩ := ih fun a ha => h a (List.mem_cons_of_mem _ ha)
    exact ⟨b :: l', by simp [List.mapM_cons, hb, hl], by simp [hn]⟩

theorem list_ex {α β : Type} {f : α → Option β} {l : List α} (hl : l.length < big)
    (h : ∀ a ∈ l, ∃ b, f a = some b) : ∃ v, liftList f l = some v := by
  obtain ⟨l', h1, h2⟩ := mapM_ex h
  refine ⟨alloc.vec.Vec.from l' (lt_usize (h2 ▸ hl)), ?_⟩
  unfold liftList vec
  rw [h1]
  exact dif_pos (lt_usize (h2 ▸ hl))

theorem opt_ex {α β : Type} {f : α → Option β} {o : Option α} (h : ∀ a ∈ o, ∃ b, f a = some b) :
    ∃ v, liftOpt f o = some v := by
  cases o with
  | none => exact ⟨none, rfl⟩
  | some a => obtain ⟨b, hb⟩ := h a rfl; exact ⟨some b, by simp [liftOpt, hb]⟩

mutual
theorem term_ex : ∀ (t : Efc.Core.Term), (∀ n ∈ termNums t, n < big) → ∃ t' : eval.Term V, liftTerm t = some t'
  | .var x, h => by
    obtain ⟨y, hy⟩ := u32_ex (h x (by simp [termNums])); exact ⟨_, by rw [liftTerm, hy]; rfl⟩
  | .const v, _ => ⟨_, by rw [liftTerm]⟩
  | .app f ts, h => by
    obtain ⟨g, hg⟩ := u32_ex (h f (by simp [termNums]))
    obtain ⟨ts', ht⟩ := terms_ex ts fun n hn => h n (by simp [termNums, hn])
    exact ⟨_, by rw [liftTerm, hg, ht]; rfl⟩
theorem terms_ex : ∀ (ts : List Efc.Core.Term), (∀ n ∈ termsNums ts, n < big) → ∃ ts' : eval.Terms V, liftTerms ts = some ts'
  | [], _ => ⟨_, by rw [liftTerms]⟩
  | t :: ts, h => by
    obtain ⟨t', h1⟩ := term_ex t fun n hn => h n (by simp [termsNums, hn])
    obtain ⟨ts', h2⟩ := terms_ex ts fun n hn => h n (by simp [termsNums, hn])
    exact ⟨_, by rw [liftTerms, h1, h2]; rfl⟩
end

theorem arg_ex : ∀ {xs : List Efc.Core.Arg}, (∀ n ∈ argVars xs, n < big) → ∀ a ∈ xs, ∃ b : eval.Arg V, liftArg a = some b
  | .var x :: xs, h, a, ha => by
    rcases List.mem_cons.1 ha with rfl | ha
    · obtain ⟨y, hy⟩ := u32_ex (h x (by simp [argVars])); exact ⟨_, by simp only [liftArg, hy]; rfl⟩
    · exact arg_ex (fun n hn => h n (by simp [argVars, hn])) a ha
  | .val v :: xs, h, a, ha => by
    rcases List.mem_cons.1 ha with rfl | ha
    · exact ⟨_, rfl⟩
    · exact arg_ex (fun n hn => h n (by simpa [argVars] using hn)) a ha

theorem atom_ex {a : Efc.Core.Atom} (h : ∀ n ∈ Efc.Check.atomReads a ++ Efc.Check.atomVars a, n < big) (hs : atomSizes a = true) :
    ∃ b : eval.Atom V, liftAtom a = some b := by
  cases a with
  | pred p args =>
    obtain ⟨q, hq⟩ := u32_ex (h p (by simp [Efc.Check.atomReads]))
    obtain ⟨xs, ha⟩ := list_ex (f := liftArg (V := V)) (of_decide_eq_true hs)
      (arg_ex (V := V) fun n hn => h n (by simp [Efc.Check.atomVars, hn]))
    exact ⟨_, by simp only [liftAtom, hq, ha]; rfl⟩
  | eq x v =>
    obtain ⟨q, hq⟩ := u32_ex (h x (by simp [Efc.Check.atomVars]))
    exact ⟨_, by simp only [liftAtom, hq]; rfl⟩

theorem filter_ex : ∀ (f : Efc.Core.Filter), (∀ n ∈ filterNums f, n < big) → ∃ g : eval.Filter V, liftFilter f = some g
  | .tt, _ | .ff, _ => ⟨_, rfl⟩
  | .pred p ts, h => by
    obtain ⟨q, hq⟩ := u32_ex (h p (by simp [filterNums]))
    obtain ⟨xs, ha⟩ := terms_ex (V := V) ts fun n hn => h n (by simp [filterNums, hn])
    exact ⟨_, by simp only [liftFilter, hq, ha]; rfl⟩
  | .and a b, h | .or a b, h => by
    obtain ⟨a', ha⟩ := filter_ex a fun n hn => h n (by simp [filterNums, hn])
    obtain ⟨b', hb⟩ := filter_ex b fun n hn => h n (by simp [filterNums, hn])
    exact ⟨_, by simp only [liftFilter, ha, hb]; rfl⟩
  | .not a, h => by
    obtain ⟨a', ha⟩ := filter_ex a fun n hn => h n (by simp [filterNums, hn])
    exact ⟨_, by simp only [liftFilter, ha]; rfl⟩

theorem clause_ex {c : Efc.Core.Clause} (h : ∀ n ∈ clauseNums c, n < big) (hs : clauseSizes c = true) :
    ∃ d : eval.Clause V, liftClause c = some d := by
  simp only [clauseSizes, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hs
  obtain ⟨g, hg⟩ := list_ex (f := liftList (liftAtom (V := V))) hs.1 fun k hk =>
    list_ex (hs.2 k hk).1 fun a ha => atom_ex (V := V) (fun n hn => h n (by
      simp only [clauseNums, List.mem_append]
      exact .inl (List.mem_flatMap.2 ⟨k, hk, List.mem_flatMap.2 ⟨a, ha, hn⟩⟩))) ((hs.2 k hk).2 a ha)
  obtain ⟨f, hf⟩ := filter_ex (V := V) c.filter fun n hn => h n (by simp [clauseNums, hn])
  exact ⟨_, by simp only [liftClause, hg, hf]; rfl⟩

theorem def_ex {d : Efc.Core.Def} (h : ∀ n ∈ defNums d, n < big) (hs : defSizes d = true) :
    ∃ d' : engine.Def V, liftDef d = some d' := by
  cases d with
  | table p cols a r =>
    simp only [defSizes, Bool.and_eq_true, decide_eq_true_eq] at hs
    have h' : ∀ n ∈ p :: cols ++ clauseNums a, n < big := fun n hn => h n (by
      cases r <;> simp only [defNums, List.mem_append] at hn ⊢ <;> tauto)
    obtain ⟨p', h1⟩ := u32_ex (h' p (by simp))
    obtain ⟨c', h2⟩ := list_ex (f := u32) hs.1.1 fun n hn => u32_ex (h' n (by simp [hn]))
    obtain ⟨a', h3⟩ := clause_ex (V := V) (c := a) (fun n hn => h' n (by simp [hn])) hs.1.2
    obtain ⟨r', h4⟩ := opt_ex (f := liftClause (V := V)) (o := r) fun r₀ hr => by
      cases hr
      exact clause_ex (V := V) (fun n hn => h n (by simp [defNums, hn])) (by simpa using hs.2)
    exact ⟨_, by simp only [liftDef, h1, h2, h3, h4]; rfl⟩
  | lagged p cols a b c =>
    simp only [defSizes, Bool.and_eq_true, decide_eq_true_eq] at hs
    obtain ⟨p', h1⟩ := u32_ex (h p (by simp [defNums]))
    obtain ⟨c', h2⟩ := list_ex (f := u32) hs.1.1.1 fun n hn => u32_ex (h n (by simp [defNums, hn]))
    obtain ⟨a', h3⟩ := u64_ex hs.1.1.2
    obtain ⟨b', h4⟩ := opt_ex (f := u64?) (o := b) fun b₀ hb => by
      cases hb
      exact u64_ex (by simpa using hs.1.2)
    obtain ⟨d', h5⟩ := clause_ex (V := V) (c := c) (fun n hn => h n (by simp [defNums, hn])) hs.2
    exact ⟨_, by simp only [liftDef, h1, h2, h3, h4, h5]; rfl⟩
  | let_ p cols c =>
    simp only [defSizes, Bool.and_eq_true, decide_eq_true_eq] at hs
    obtain ⟨p', h1⟩ := u32_ex (h p (by simp [defNums]))
    obtain ⟨c', h2⟩ := list_ex (f := u32) hs.1 fun n hn => u32_ex (h n (by simp [defNums, hn]))
    obtain ⟨d', h5⟩ := clause_ex (V := V) (c := c) (fun n hn => h n (by simp [defNums, hn])) hs.2
    exact ⟨_, by simp only [liftDef, h1, h2, h5]; rfl⟩
  | agg p f args groups vars c =>
    simp only [defSizes, Bool.and_eq_true, decide_eq_true_eq] at hs
    obtain ⟨p', h1⟩ := u32_ex (h p (by simp [defNums]))
    obtain ⟨f', h2⟩ := u32_ex (h f (by simp [defNums]))
    obtain ⟨as', h3⟩ := terms_ex (V := V) args fun n hn => h n (by simp [defNums, hn])
    obtain ⟨g', h4⟩ := list_ex (f := u32) hs.1.1 fun n hn => u32_ex (h n (by simp [defNums, hn]))
    obtain ⟨v', h5⟩ := list_ex (f := u32) hs.1.2 fun n hn => u32_ex (h n (by simp [defNums, hn]))
    obtain ⟨d', h6⟩ := clause_ex (V := V) (c := c) (fun n hn => h n (by simp [defNums, hn])) hs.2
    exact ⟨_, by simp only [liftDef, h1, h2, h3, h4, h5, h6]; rfl⟩

theorem rel_ex {R : Type} (table : ℕ → table.Table V R) (p : ℕ) {r : Efc.Core.Rel} (h : ∀ n ∈ relNums r, n < big)
    (hs : relSizes r = true) : ∃ k, liftRel table p r = some k := by
  cases r with
  | rows => exact ⟨_, rfl⟩
  | test args c =>
    simp only [relSizes, Bool.and_eq_true, decide_eq_true_eq] at hs
    obtain ⟨xs, h1⟩ := list_ex (f := liftArg (V := V)) hs.1 (arg_ex (V := V) fun n hn => h n (by simp [relNums, hn]))
    obtain ⟨c', h2⟩ := clause_ex (V := V) (c := c) (fun n hn => h n (by simp [relNums, hn])) hs.2
    exact ⟨_, by simp only [liftRel, h1, h2]; rfl⟩
  | check f =>
    obtain ⟨f', h1⟩ := u32_ex (h f (by simp [relNums]))
    exact ⟨_, by simp only [liftRel, h1]; rfl⟩

theorem rule_ex {r : Efc.Core.Rule} (h : ∀ n ∈ ruleNums r, n < big) (hs : clauseSizes r.trigger = true)
    (hw : (match r.when with
      | .now => true | .delay m e | .next m e => decide (m < big * big) && decide (e < big)) = true) :
    ∃ r' : engine.Rule V, liftRule r = some r' := by
  obtain ⟨e, h1⟩ := u32_ex (h r.event (by simp [ruleNums]))
  obtain ⟨xs, h2⟩ := terms_ex (V := V) r.args fun n hn => h n (by simp [ruleNums, hn])
  obtain ⟨c, h3⟩ := clause_ex (V := V) (c := r.trigger) (fun n hn => h n (by simp [ruleNums, hn])) hs
  have hw' : ∃ w, liftWhen r.when = some w := by
    cases hr : r.when with
    | now => exact ⟨_, rfl⟩
    | delay m x | next m x =>
      rw [hr] at hw
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hw
      obtain ⟨m', hm⟩ := u64_ex hw.1
      obtain ⟨x', hx⟩ := usize_ex hw.2
      exact ⟨_, by simp only [liftWhen, hm, hx]; rfl⟩
  obtain ⟨w, h4⟩ := hw'
  exact ⟨_, by simp only [liftRule, h1, h2, h3, h4]; rfl⟩

/-! ### New tables -/

section
variable {R : Type}

theorem table_ex (K : coll.Key V) (I : coll.Tuple R V) (cells : R → List V) (w : Usize) :
    ∃ t : table.Table V R, Blank cells t ∧ t.width = w := by
  obtain ⟨t, ht⟩ : ∃ t, table.Table.new K I w = .ok t := by
    unfold table.Table.new
    rw [show coll.Rows.new I.KeyInst = .ok ∅ from rfl]
    exact ⟨_, bind_tc_ok _ _⟩
  have := blank_new K I cells w
  rw [ht] at this
  exact ⟨t, (ret_ok (p := fun t : table.Table V R => Blank cells t ∧ t.width = w)).1 this⟩

/-- **The program, its relations and its windows can be copied into the engine's types**, with new
    tables of the widths of its relations. -/
theorem engineOf_exists (K : coll.Key V) (I : coll.Tuple R V) (cells : R → List V) {l : Loaded}
    (hok : ok l = true) (hs : sizesOk l = true) :
    ∃ (table : ℕ → table.Table V R) (prog : engine.Program V) (kinds : List (eval.Relation V R))
      (ws : List (U32 × U64 × Option U64)), EngineOf table l prog kinds ws ∧
      (∀ p < l.rels.length, Blank cells (table p) ∧ (table p).width.val = (width l.rels p).getD 0) ∧
      ∃ (rels : alloc.vec.Vec (eval.Relation V R)) (windows : alloc.vec.Vec (U32 × U64 × Option U64)),
        rels.val = kinds ∧ windows.val = ws := by
  have hP := passes hok
  simp only [sizesOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hs
  obtain ⟨⟨⟨⟨⟨hdefs, hrels⟩, hsecl⟩, hsecs⟩, hexl⟩, hexs⟩ := hs
  simp only [ok, conds, List.cons_append, List.all_cons, Bool.and_eq_true] at hok
  obtain ⟨-, ⟨⟨⟨h32, hdl⟩, hrdl⟩, -⟩, ⟨hw64, hr64⟩, -⟩ := hok
  simp only [List.all_eq_true, decide_eq_true_eq, List.mem_append] at h32 hdl hrdl hw64 hr64
  have hwidth : ∀ p, (width l.rels p).getD 0 < big := by
    intro p
    unfold width
    split
    · rename_i w _ hp
      have := hrels _ (List.mem_of_getElem? hp)
      simpa [relSizes] using this
    · exact (by decide : 0 < big)
  choose us hus using fun p => usize_ex (hwidth p)
  have husv : ∀ p, (us p).val = (width l.rels p).getD 0 := by
    intro p
    have := hus p
    unfold usize at this
    rw [dif_pos (show _ < 2 ^ 32 from hwidth p)] at this
    rw [← Option.some.inj this]; exact UScalar.ofNatCore_val_eq _
  choose table ht1 ht2 using fun p => table_ex K I cells (us p)
  -- the program
  obtain ⟨defs', e1⟩ := list_ex (f := liftDef (V := V)) (l := l.prog.defs) hdl fun d hd =>
    def_ex (V := V) (fun n hn => h32 n (.inl (.inl (.inl (.inl (List.mem_flatMap.2 ⟨d, hd, hn⟩)))))) (hdefs d hd)
  obtain ⟨secs', e2⟩ := list_ex (f := liftSection (V := V)) (l := l.prog.sections) hsecl fun s hsm => by
    obtain ⟨rs, hrs⟩ := list_ex (f := liftRule (V := V)) (hsecs s hsm).1 fun r hr => by
      have hrm : r ∈ rules l.prog := List.mem_flatMap.2 ⟨s, hsm, hr⟩
      refine rule_ex (V := V) (fun n hn => h32 n (.inl (.inl (.inr (List.mem_flatMap.2 ⟨r, hrm, hn⟩))))) ((hsecs s hsm).2 r hr) ?_
      have := hr64 r hrm
      cases hw : r.when <;> simp_all
    exact ⟨_, by simp only [liftSection, hrs]; rfl⟩
  obtain ⟨rds', e3⟩ := list_ex (f := liftList usize) (l := l.prog.readers)
    (by rw [hP.readersLen]; exact hP.small) fun is his => list_ex (hrdl is his) fun i hi =>
      usize_ex (h32 i (.inr (List.mem_flatten.2 ⟨is, his, hi⟩)))
  obtain ⟨exs', e4⟩ := list_ex (f := liftList (liftClause (V := V))) (l := l.prog.excuses) hexl fun cs hcs =>
    list_ex (hexs cs hcs).1 fun c hc => clause_ex (V := V) (fun n hn => h32 n (.inl (.inr (List.mem_flatMap.2
      ⟨c, List.mem_flatten.2 ⟨cs, hcs, hc⟩, hn⟩)))) ((hexs cs hcs).2 c hc)
  -- the relations
  obtain ⟨kinds, e5, hkl⟩ := mapM_ex (f := fun (x : Efc.Core.Rel × ℕ) => liftRel table x.2 x.1)
    (l := l.rels.zip (List.range l.rels.length)) fun x hx => by
      have hm : x.1 ∈ l.rels := (List.of_mem_zip (a := x.1) (b := x.2) hx).1
      exact rel_ex table x.2 (fun n hn => h32 n (.inl (.inl (.inl (.inr (List.mem_flatMap.2 ⟨x.1, hm, hn⟩))))))
        (hrels _ hm)
  have hkl' : kinds.length < big := by
    rw [hkl, List.length_zip, List.length_range, min_self]; exact hP.small
  -- the windows
  obtain ⟨ws, e6, hwl⟩ := mapM_ex (f := liftWindow) (l := l.windows) fun w hw => by
    obtain ⟨⟨d, hd, cols, a, r, hda⟩, -⟩ := hP.winTables w hw
    have hn : w.1 < big := h32 _ (.inl (.inl (.inl (.inl (List.mem_flatMap.2 ⟨d, hd, by
      subst hda; cases r <;> simp [defNums]⟩)))))
    have h64 := hw64 w hw
    obtain ⟨p', h1⟩ := u32_ex hn
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h64
    obtain ⟨a', h2⟩ := u64_ex h64.1
    obtain ⟨b', h3⟩ := opt_ex (f := u64?) (o := w.2.2) fun b hb => by
      have := h64.2
      rw [Option.mem_def] at hb
      rw [hb] at this
      exact u64_ex (by simpa using this)
    exact ⟨_, by simp only [liftWindow, h1, h2, h3]; rfl⟩
  have hwl' : ws.length < big := by
    have hsub : l.windows.map (fun w => w.1) ⊆ l.prog.defs.map Efc.Check.defName := by
      intro p hp
      obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hp
      obtain ⟨⟨d, hd, cols, a, r, hda⟩, -⟩ := hP.winTables w hw
      exact List.mem_map.2 ⟨d, hd, by rw [hda]; rfl⟩
    have := (List.subperm_of_subset hP.winNodup hsub).length_le
    rw [List.length_map, List.length_map] at this
    rw [hwl]; omega
  obtain ⟨vk, hvk⟩ : ∃ v, vec kinds = some v := ⟨_, dif_pos (lt_usize hkl')⟩
  obtain ⟨vw, hvw⟩ : ∃ v, vec ws = some v := ⟨_, dif_pos (lt_usize hwl')⟩
  refine ⟨table, _, kinds, ws, ⟨by simp only [liftProgram, e1, e2, e3, e4]; rfl, e5, e6⟩,
    fun p _ => ⟨ht1 p, by rw [ht2 p]; exact husv p⟩,
    vk, vw, vec_some hvk, vec_some hvw⟩
end

end EnfflashVerified.LiftExists
