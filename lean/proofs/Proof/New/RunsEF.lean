/-
  **The two theorems about `.ef` files** (`runsEF`, `keepsRunningEF`), for exactly the text of `trusted/Ef/RunsEF.lean`: from
  what the tool does with the loader's `Source` (`ef_output_at`, `ef_keepsRunning`), whose program is the reader's
  (`toSource_di`), and whose enforcer has the runs of EF's (`run_draft`).
-/
import trusted.Ef.RunsEF
import Proof.New.EfFeed
import Proof.Named.EfDraft

noncomputable section
/-! ## The reader gives no empty conjunction of guards -/

namespace EfRead
open Draft Efc.EF.Src

theorem mapM_mem {α β : Type} {f : α → Option β} : ∀ {l : List α} {l' : List β}, l.mapM f = some l' →
    ∀ y ∈ l', ∃ x ∈ l, f x = some y
  | [], l', h, y, hy => by simp at h; subst h; cases hy
  | a :: l, l', h, y, hy => by
    simp only [List.mapM_cons, Option.bind_eq_some_iff, bind, pure,
      Option.some.injEq] at h
    obtain ⟨b, hb, bs, hbs, rfl⟩ := h
    rcases List.mem_cons.1 hy with rfl | hy
    · exact ⟨a, List.mem_cons_self, hb⟩
    · obtain ⟨x, hx, hfx⟩ := mapM_mem hbs y hy
      exact ⟨x, List.mem_cons_of_mem _ hx, hfx⟩

theorem tK_ne {κ : EGuard N} {l : List GP} (h : tK κ = some l) : l ≠ [] := by
  intro h'
  subst h'
  have := (mapM_some h).length_eq
  simp at this

theorem tCl_noEmpty {c : Clause N} {e : EClause} (h : tCl c = some e) : EnfflashVerified.Gen.Ef.EfProof.Full e := by
  cases c with
  | filter φ =>
    simp only [tCl, Option.map_eq_some_iff] at h
    obtain ⟨_, _, rfl⟩ := h
    intro κ hκ; cases hκ
  | guarded π φ =>
    cases φ with
    | none => simp [tCl] at h
    | some φ =>
      simp only [tCl, Option.bind_eq_some_iff, bind, pure,
        Option.some.injEq] at h
      obtain ⟨ps, hps, f, -, rfl⟩ := h
      intro κ hκ
      obtain ⟨g, -, hg⟩ := mapM_mem hps κ hκ
      exact tK_ne hg

theorem tIt_noEmpty {it : Item N} {d : SrcItem} (h : tIt it = some d) :
    ∀ c ∈ Efc.EfLoad.clausesOf d, EnfflashVerified.Gen.Ef.EfProof.Full c := by
  unfold tIt at h
  split at h <;> simp only [Option.bind_eq_some_iff, bind, pure,
    Option.some.injEq, reduceCtorEq] at h
  · obtain ⟨cs, -, a', ha, r', hr, rfl⟩ := h
    intro c hc
    simp only [Efc.EfLoad.clausesOf, List.mem_cons] at hc
    rcases hc with rfl | hc
    · exact tCl_noEmpty ha
    · rename_i r
      cases r with
      | none => simp only [tOptCl, Option.some.injEq] at hr; subst hr; cases hc
      | some c0 =>
        simp only [tOptCl, Option.map_eq_some_iff] at hr
        obtain ⟨c1, hc1, rfl⟩ := hr
        simp only [Option.toList_some, List.mem_singleton] at hc
        subst hc
        exact tCl_noEmpty hc1
  · obtain ⟨cs, -, c', hc', rfl⟩ := h
    intro c hc
    simp only [Efc.EfLoad.clausesOf, List.mem_singleton] at hc
    subst hc; exact tCl_noEmpty hc'
  · obtain ⟨cs, -, ts', -, c', hc', rfl⟩ := h
    intro c hc
    simp only [Efc.EfLoad.clausesOf, List.mem_singleton] at hc
    subst hc; exact tCl_noEmpty hc'
  · obtain ⟨ts', -, c', hc', φ', -, rfl⟩ := h
    intro c hc
    simp only [Efc.EfLoad.clausesOf, List.mem_singleton] at hc
    subst hc; exact tCl_noEmpty hc'
  · subst h
    intro c hc; cases hc

/-- **The reader's programs have no empty conjunction of guards.** -/
theorem toSource_noEmpty {P : Draft.Program N} {s : Source} (h : toSource P = some s) :
    ∀ d ∈ s.items, ∀ c ∈ Efc.EfLoad.clausesOf d, EnfflashVerified.Gen.Ef.EfProof.Full c := by
  simp only [toSource, Option.bind_eq_some_iff, bind, pure,
    Option.some.injEq] at h
  obtain ⟨_, _, _, _, items, hitems, rfl⟩ := h
  intro d hd
  obtain ⟨it, -, hit⟩ := mapM_mem hitems d hd
  exact tIt_noEmpty hit

end EfRead

namespace EnfflashVerified.New.EfText
open Draft Efc.EF.Src EfRead Aeneas Aeneas.Std
open Named (hidden)
open Gen.Ef (VE)
open Gen.Ef.EfProof (prg Facts arS lookup_of_mem lookup_none one_arity find_of sig_eq img hid evs tpF draftEnforcer)

/-! ## The program that the reader gives -/

theorem toSource_full {P : Draft.Program N} {s : Source} (h : toSource P = some s) :
    ∀ d ∈ s.items, ∀ c ∈ Efc.EfLoad.clausesOf d, Gen.Ef.EfProof.Full c := toSource_noEmpty h

theorem lookup_map {α β : Type} (g : α → β) : ∀ (L : List (String × α)) (n : String),
    (L.map fun e => (e.1, g e.2)).lookup n = (L.lookup n).map g
  | [], _ => rfl
  | (a, b) :: L, n => by
    simp only [List.map_cons, List.lookup]
    split <;> simp [lookup_map g L n]

theorem find_eq_lookup {α : Type} : ∀ (L : List (String × α)) (n : String),
    L.find? (·.1 = n) = ((L.lookup n).map fun b => (n, b))
  | [], _ => rfl
  | (a, b) :: L, n => by
    by_cases h : a = n
    · subst h; simp [List.lookup]
    · have : (n == a) = false := by simp [Ne.symm h]
      simp [List.find?, List.lookup, h, this, find_eq_lookup L n]

/-- The statement's numbers of arguments are those of the loaded `Source`. -/
theorem evArity_eq {P : EfNew.Prog} {s : Source} (h : toSource P = some s) : EfNew.evArity P = arS s := by
  funext n
  have he := (toSource_di h).2.1
  unfold EfNew.evArity arS
  rw [find_eq_lookup, ← he, lookup_map (List.map dty)]
  cases s.events.lookup n <;> simp

theorem filter_map_fst {α β : Type} (p : String → Bool) (g : α → β) (l : List (String × α)) :
    List.filter (fun x => p x.1) (l.map fun e => (e.1, g e.2)) = (List.filter (fun x => p x.1) l).map fun e => (e.1, g e.2) := by
  induction l with
  | nil => rfl
  | cons a l ih => by_cases h : p a.1 = true <;> simp [List.filter_cons, h, ih]

theorem sigOf_eq {P : EfNew.Prog} {s : Source} (h : EfRead.toSource P = some s) :
    EfNew.sigOf P = New.efSig s := by
  have he := (EfRead.toSource_di h).2.1
  unfold EfNew.sigOf New.efSig
  rw [← he]
  have key := filter_map_fst (fun n => !EfNew.hidden n) (List.map EfRead.dty) s.events
  erw [key, List.map_map]
  rw [show EfNew.hidden = Named.hidden from rfl]
  congr 1
  apply List.map_congr_left
  intro x _
  simp [List.length_map]

theorem filterMap_ite {α β : Type} (p : α → Bool) (g : α → β) (l : List α) :
    l.filterMap (fun x => if p x then some (g x) else none) = (l.filter p).map g := by
  induction l with
  | nil => rfl
  | cons a l ih => by_cases h : p a = true <;> simp [List.filterMap_cons, List.filter_cons, h, ih]

theorem stable_eq {P : EfNew.Prog} {s : Source} (h : EfRead.toSource P = some s) (f : String) :
    EfNew.stable P f = Named.stable s f := by
  unfold EfNew.stable Named.stable
  rw [(EfRead.toSource_di h).2.2.2]
  congr 2
  exact filterMap_ite (fun x => x.2.2.2) (fun x => x.1) P.funs

theorem setting_of {F : Type} {P : EfNew.Prog} {B : EnfflashVerified.Program}
    {M : EnfflashVerified.Meaning} {I : EnfflashVerified.Funs F} {funs : F} {log : ℕ → EnfflashVerified.Entry}
    (S : EfNew.EfSetting P B M I funs log) {s : Source} {c : Efc.Core.Compiled}
    (hts : EfRead.toSource P = some s) (hL : Efc.EfLoad.Loads s c)
    (hb1 : B.1.val = c.program.map (fun b => (Aeneas.Std.UScalar.ofNatCore b.toNat b.toNat_lt : Aeneas.Std.U8)))
    (hb2 : B.2.val = c.tables.map (fun b => (Aeneas.Std.UScalar.ofNatCore b.toNat b.toNat_lt : Aeneas.Std.U8))) :
    New.EfSetting s B M I funs log where
  loads := ⟨c, hL, hb1, hb2⟩
  eq := S.eq
  stable := by
    obtain ⟨le, h1, h2, h3⟩ := S.stable
    refine ⟨le, h1, h2, fun f ts t hm hs args hl => ?_⟩
    have hf := (EfRead.toSource_di hts).2.2.1
    have hm' : (f, ts.map EfRead.dty, EfRead.dty t) ∈
        P.funs.map (fun f => (f.1, f.2.1.map (·.ty), f.2.2.1)) := by
      erw [← hf]; exact List.mem_map.2 ⟨_, hm, rfl⟩
    obtain ⟨x, hx, hxe⟩ := List.mem_map.1 hm'
    simp only [Prod.mk.injEq] at hxe
    obtain ⟨rfl, hcols, -⟩ := hxe
    have hlen : x.2.1.length = ts.length := by
      have := congrArg List.length hcols; simpa using this
    exact h3 x hx (by rw [stable_eq hts]; exact hs) args (hl.trans hlen.symm)
  full := toSource_full hts
  functions := S.functions
  progress := S.progress

/-! ## The names -/

theorem const_eq (d : Efc.EF.Val) : Const.value (ofVal d) = Vals.of d := by
  cases d with
  | int i =>
    simp only [ofVal, Const.value, Vals.of, New.i64]
    split_ifs with h
    · congr 1
    · rfl
  | bool b => rfl
  | str s => rfl
  | float f =>
    simp only [ofVal, Const.value, Vals.of]
    congr 1

theorem ofVal_nat (n : ℕ) (h : n < 2 ^ 63) : ofVal (.int n) = .Int (Int64.ofNat n) := by
  have h1 : (-2 ^ 63 : ℤ) ≤ n := by
    have : (0 : ℤ) ≤ n := Int.natCast_nonneg n
    linarith [show (0 : ℤ) ≤ 2 ^ 63 by positivity]
  have h2 : (n : ℤ) < 2 ^ 63 := by exact_mod_cast h
  simp only [ofVal]
  rw [if_pos ⟨h1, h2⟩]
  congr 1

theorem ofVal_nat' (n : ℕ) : ofVal (.int n) = .Int (if n < 2 ^ 63 then Int64.ofNat n else 0) := by
  by_cases h : n < 2 ^ 63
  · rw [ofVal_nat n h, if_pos h]
  · have : ¬ ((-2 ^ 63 : ℤ) ≤ n ∧ (n : ℤ) < 2 ^ 63) := fun h' => h (by exact_mod_cast h'.2)
    simp only [ofVal]
    rw [if_neg this, if_neg h]

theorem events_nodup {s : Source} {l : Efc.Core.Loaded} (F : Facts s l) : (s.events.map (·.1)).Nodup := by
  have := F.nodup
  unfold Efc.EfLoad.names at this
  exact (this.of_append_left).of_append_left

/-- What the names of a file mean, at the tool's values. -/
@[reducible] def names (M : Meaning) (ar ι ιF : String → ℕ) (ι' : String → ℕ × ℕ) : Gen.Ef.NamesOf (Bridge.gen M ar) where
  const := Const.value
  const_of := const_eq
  agg ω m X := (M.agg (str ω) m X).filter (·.length = m)
  agg_of op n m X _ _ w := by
    rw [Finset.mem_filter]
    have : EfRead.opName op = Bridge.opName op := by rcases op with (a | f) <;> [cases a; skip] <;> rfl
    rw [this]; exact Iff.rfl
  ι := ι
  ιF := ιF
  ι' := ι'

/-- **`_tp(n)`** of the statement is that of the proofs. -/
theorem tp_eq (n : ℕ) : EfNew.intOf n = (Vals.of (.int n) : Value) := by
  rw [← const_eq, ofVal_nat']; rfl

/-- The events that the output may show. -/
theorem allowed_eq {P : EfNew.Prog} {s : Source} (hts : toSource P = some s) {l : Efc.Core.Loaded} (F : Facts s l) (M : Meaning)
    {ok : Efc.Enftype → Bool} (hok : ok (.Sup, .Cau) = true) (n : String) :
    (∃ d ∈ (EfNew.sigOf P).events, d.event = n) ↔
      n ∈ img (Bridge.gen M (efArity s)) (Gen.evT (Efc.EfLoad.sig s) [])
        (Gen.allowed (Bridge.gen M (efArity s)) (Gen.evT (Efc.EfLoad.sig s) []) (Named.sigOf s) ok) := by
  rw [sigOf_eq hts]
  constructor
  · rintro ⟨d, hd, rfl⟩
    obtain ⟨ts, h1, h2, h3⟩ := mem_efSig.1 hd
    have hk : (d.event, ts.length) ∈ Gen.evT (Efc.EfLoad.sig s) [] :=
      Gen.evT_event ((Gen.Ef.EfProof.isEvent_sig s _ _).2
        ((ef_decl_iff F).1 (.inl ⟨d, hd, rfl, congrArg EventDecl.arity h3⟩)))
    exact ⟨⟨(d.event, ts.length), hk⟩, ⟨_, (find_event F).2 ⟨ts, h1, h2, rfl⟩, hok⟩, rfl⟩
  · rintro ⟨e, ⟨p, hp, -⟩, he⟩
    obtain ⟨ts, h1, h2, rfl⟩ := (find_event F).1 hp
    exact ⟨⟨e.1.1, ts.length, true, true⟩, mem_efSig.2 ⟨ts, h1, h2, rfl⟩, he⟩

theorem all_ok {P : EfNew.Prog} {s : Source} (hts : toSource P = some s) {d : EventDecl} (hd : d ∈ (EfNew.sigOf P).events) :
    d.causable = true ∧ d.suppressable = true := by
  rw [sigOf_eq hts] at hd
  obtain ⟨ts, -, -, h⟩ := mem_efSig.1 hd
  rw [h]; exact ⟨rfl, rfl⟩

theorem cau_eq {P : EfNew.Prog} {s : Source} (hts : toSource P = some s) {l : Efc.Core.Loaded} (F : Facts s l) (M : Meaning) :
    EfNew.cau P = img (Bridge.gen M (efArity s)) (Gen.evT (Efc.EfLoad.sig s) [])
      (Gen.Causable (Bridge.gen M (efArity s)) (Gen.evT (Efc.EfLoad.sig s) []) (Named.sigOf s)) := by
  ext n
  exact Iff.trans ⟨fun ⟨d, h1, h2, _⟩ => ⟨d, h1, h2⟩, fun ⟨d, h1, h2⟩ => ⟨d, h1, h2, (all_ok hts h1).1⟩⟩
    (allowed_eq hts F M (ok := Efc.Enftype.isCausable) rfl n)

theorem sup_eq {P : EfNew.Prog} {s : Source} (hts : toSource P = some s) {l : Efc.Core.Loaded} (F : Facts s l) (M : Meaning) :
    EfNew.sup P = img (Bridge.gen M (efArity s)) (Gen.evT (Efc.EfLoad.sig s) [])
      (Gen.Suppressable (Bridge.gen M (efArity s)) (Gen.evT (Efc.EfLoad.sig s) []) (Named.sigOf s)) := by
  ext n
  exact Iff.trans ⟨fun ⟨d, h1, h2, _⟩ => ⟨d, h1, h2⟩, fun ⟨d, h1, h2⟩ => ⟨d, h1, h2, (all_ok hts h1).2⟩⟩
    (allowed_eq hts F M (ok := Efc.Enftype.isSuppressable) rfl n)

/-- **Each rule has as many arguments as the file declares for its event** (the loader's check `badRule`). -/
theorem rules_arity {s : Source} {l : Efc.Core.Loaded} (hload : Efc.EfLoad.efLoad s = .ok l) : Gen.Ef.EfProof.RulesAr s := by
  have Ck := Gen.Ef.EfProof.checked hload
  have Fa := Ck.facts
  have hR : (Efc.EfLoad.badRule s).isNone = true :=
    Ck.conds ((Efc.EfLoad.badRule s).getD "", (Efc.EfLoad.badRule s).isNone) (by simp [Efc.EfLoad.conds])
  rw [Option.isNone_iff_eq_none] at hR
  intro cause p ts delay next c φ hm hi
  have h1 := List.findSome?_eq_none_iff.1 hR _ hm
  have hd := Fa.declared _ hm
  simp only [Efc.EfLoad.declared, Bool.and_eq_true] at hd
  obtain ⟨⟨q, ts'⟩, hq, rfl⟩ := List.mem_map.1 (List.contains_iff_mem.1 hd.2.1)
  have hf := find_of ((find_event Fa).2 ⟨ts', hq, hi, rfl⟩)
  simp only [hf] at h1
  rw [lookup_of_mem (events_nodup Fa) hq, Option.map_some]
  by_cases hl : ts'.length = ts.length
  · exact congrArg some hl
  · simp [hl] at h1

/-- The events of a database, with the names of EF. -/
theorem undb_g {M : Meaning} {ar : String → ℕ} [Gen.Ef.NamesOf (Bridge.gen M ar)] {E : Finset (String × ℕ)}
    (hE : ∀ x ∈ E, Gen.Ef.NamesOf.ι (Bridge.gen M ar) x.1 = x.2) (hfit : ∀ x ∈ E, Bridge.Fits x.1) (D : DB (Bridge.voc M ar E).toSignature) :
    {e : EnfflashVerified.Event | ∃ ev ∈ Gen.Ef.EfProof.g (Bridge.gen M ar) E hE '' D, e.1 = str ev.e ∧ e.2.val = ev.args} = Bridge.undb D := by
  ext e
  simp only [Set.mem_setOf_eq, Set.mem_image, Bridge.undb, Bridge.IsEv]
  constructor
  · rintro ⟨_, ⟨ev, hev, rfl⟩, h1, h2⟩
    exact ⟨ev, hev, by rw [h1]; exact Bridge.str_val (hfit _ ev.e.2), h2⟩
  · rintro ⟨ev, hev, h1, h2⟩
    exact ⟨_, ⟨ev, hev, rfl⟩, alloc.vec.Vec.ext _ _ (h1.trans (Bridge.str_val (hfit _ ev.e.2)).symm), h2⟩

/-- The runs of EF's enforcer depend on the items, `_tp`, and the names that may be caused and suppressed. -/
theorem runA_eq {V : Vocabulary} {P Q : Draft.Program V.toNames} (h : P.items = Q.items) {TP TP' : ℕ → Set (REv V)} (hT : TP = TP')
    (H : Set V.ℰ) {C S C' S' : Set V.ℰ} (hC : C = C') (hS : S = S') (ρ : EfNew.Trace V.toSignature) (k : ℕ) :
    (EfNew.runA (Draft.Program.enforcer P TP H C S) ρ k : Option (Option (EState V) × EfNew.Trace V.toSignature)) =
      EfNew.runA (Draft.Program.enforcer Q TP' H C' S') ρ k := by
  subst hT hC hS
  obtain ⟨e1, p1, f1, t1, I1⟩ := P
  obtain ⟨e2, p2, f2, t2, I2⟩ := Q
  cases h
  rfl

/-! ## The theorems -/

/-- **2. The tool does not stop without a reason**, for exactly the text. -/
theorem keepsRunningEF : EfNew.KeepsRunningEF := by
  intro P B M F I funs log S label stops
  obtain ⟨s, c, hts, hL, hb1, hb2⟩ := S.loads
  letI := names M (efArity s) (EfNew.evArity P) (fun _ => 0) (fun _ => (0, 0))
  have K := ef_keepsRunning (setting_of S hts hL hb1 hb2) label stops
  rw [sigOf_eq hts]
  exact K

open Gen.Ef.EfProof EfNew.RunSim in
/-- **1. The output is that of Algorithm 1 with EF's enforcer of the file**, for exactly the text. -/
theorem runsEF : EfNew.RunsEF := by
  intro P B M F I funs log ιF ι' S
  obtain ⟨s, c, hts, hL, hb1, hb2⟩ := S.loads
  letI inst := names M (efArity s) (EfNew.evArity P) ιF ι'
  obtain ⟨E, hEv, ρ, ⟨f, hf1, hf2, hf3⟩, σ', hrun, hout⟩ := ef_output_at (setting_of S hts hL hb1 hb2)
  subst hEv
  obtain ⟨l, hload, -⟩ := id hL
  have Fa := (checked hload).facts
  have hfit := fits_names hL hb1 hb2
  have hE : ∀ x ∈ Gen.evT (Efc.EfLoad.sig s) [], Gen.Ef.NamesOf.ι (Bridge.gen M (efArity s)) x.1 = x.2 := fun x hx => by
    show EfNew.evArity P x.1 = x.2
    rw [evArity_eq hts]; exact one_arity Fa x hx
  have hin : ∀ p ∈ evs s, p ∉ hid → p ∈ EfNew.cau P ∧ p ∈ EfNew.sup P := by
    intro p hm hp
    obtain ⟨⟨q, ts⟩, hq, rfl⟩ := List.mem_map.1 hm
    have h2 : Named.hidden q = false := by simpa [hid] using hp
    have hd := (mem_efSig (s := s) (d := ⟨q, ts.length, true, true⟩)).2 ⟨ts, hq, h2, rfl⟩
    rw [← sigOf_eq hts] at hd
    exact ⟨⟨_, hd, rfl, rfl⟩, ⟨_, hd, rfl, rfl⟩⟩
  have hcau := cau_eq hts Fa M
  have hsup := sup_eq hts Fa M
  have hRule := rules_ok (Bridge.gen M (efArity s)) Fa (rules_arity hload) (fun p _ => congrFun (evArity_eq hts) p)
    (Cau := img _ _ (Gen.Causable (Bridge.gen M (efArity s)) (Gen.evT (Efc.EfLoad.sig s) []) (Named.sigOf s)))
    (Sup := img _ _ (Gen.Suppressable (Bridge.gen M (efArity s)) (Gen.evT (Efc.EfLoad.sig s) []) (Named.sigOf s)))
    (by rw [← hcau, ← hsup]; exact hin)
  let g' := g (Bridge.gen M (efArity s)) (Gen.evT (Efc.EfLoad.sig s) []) hE
  -- the enforcer of the text is `draftEnforcer`
  have hTP : EfNew.tpOf M P ιF ι' = tpF (Bridge.gen M (efArity s)) := funext fun n => by
    show ({("_tp", [EfNew.intOf n])} : Set (String × List Value)) = {("_tp", [Vals.of (.int n)])}
    rw [tp_eq]
  have henf : ∀ k, EfNew.runA (EfNew.enforcerOf M P ιF ι') (mapT g' ρ) k =
      EfNew.runA (draftEnforcer (Bridge.gen M (efArity s)) (Gen.evT (Efc.EfLoad.sig s) []) s) (mapT g' ρ) k := by
    intro k
    exact runA_eq (V := VE (Bridge.gen M (efArity s))) (P := P) (Q := prg _ s.items) (toSource_di hts).1.symm hTP hid hcau hsup _ k
  have hget : ∀ (σ : EfNew.Trace (Gen.voc (Bridge.gen M (efArity s)) (Gen.evT (Efc.EfLoad.sig s) [])).toSignature) i,
      (mapT g' σ).seq.get? i = (σ.seq.get? i).map (mp g') := fun σ i => get?_mapSeq _ σ.seq i
  rw [sigOf_eq hts]
  refine ⟨mapT g' ρ, ⟨f, hf1, hf2, fun j => ?_⟩, mapT g' σ', fun k => ?_, fun label stops n t out h => ?_⟩
  · obtain ⟨D, hD, hb⟩ := hf3 j
    refine ⟨g' '' D, (hget ρ j).trans (by rw [hD]; rfl), fun h1 h2 => ?_⟩
    exact (undb_g hE hfit D).trans (hb h1 h2)
  · obtain ⟨st, l, σ, hr, hl, hk, hlσ⟩ := hrun k
    have hrel := run_draft (Bridge.gen M (efArity s)) (Gen.evT (Efc.EfLoad.sig s) []) hE s hRule ρ k
    rw [hr, ← henf k] at hrel
    generalize EfNew.runA (EfNew.enforcerOf M P ιF ι') (mapT g' ρ) k = x at hrel ⊢
    cases hrel with
    | some h =>
      rename_i b
      obtain ⟨b1, b2⟩ := b
      obtain ⟨hR, h2⟩ := h
      simp only at hR h2
      subst h2
      rcases b1 with _ | st2
      · exact absurd hR (by simp [Rst])
      refine ⟨st2, l.map (mp g'), _, rfl, by simp [mapT, mapSeq, hl]; rfl, by simpa using hk, fun i x hx => ?_⟩
      rw [List.getElem?_map, Option.map_eq_some_iff] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      exact (hget σ' i).trans (by rw [hlσ i y hy]; rfl)
  · obtain ⟨h1, h2⟩ := hout label stops n t out h
    refine ⟨fun i p hp => ?_, h2⟩
    obtain ⟨D, hD, hu⟩ := h1 i p hp
    exact ⟨g' '' D, (hget σ' i).trans (by rw [hD]; rfl), (undb_g hE hfit D).trans hu⟩

end EnfflashVerified.New.EfText
end
