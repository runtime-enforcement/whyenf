/-
  **The semantics of an interpretation** (`semOf`, `Spec/Final.lean`): with the compiler's check
  `Efc.Arity.fnOk`, `semOf sg f0 o I` types the functions and operators as the proofs ask
  (`VocOk`) and its tests are the comparisons (`CmpsOk`), when `I` has the properties `InterpOk`.
-/
import Proof.ArityOf
import Proof.ReadMean
import Proof.RulesBack

namespace EnfflashVerified
open Draft (Vocabulary Program Item Clause Interpretation Tables REv Eval Interp rows window Col Sign SecKind DKind Term Atom Filter Val EGuard EGuards GArg Label Formula Str
  WorkingSet evalList? Enforcer DB DBOf InDB shown Event repeatUntilUnchanged)
open EnfflashVerified.EfNew (Trace Seq runA proLoop proRange iter)
open Efc Aeneas Aeneas.Std enfflash_core enfflash_core.eval enfflash_core.engine EnfflashCore

variable {V : Type} [Vals V]

theorem lookup_key' {α β : Type} [BEq α] [LawfulBEq α] : ∀ {L : List (α × β)},
    (∀ x ∈ L, ∀ y ∈ L, x.1 = y.1 → x.2 = y.2) → ∀ {p : α} {a : β}, (p, a) ∈ L → L.lookup p = some a
  | [], _, _, _, h => by cases h
  | (q, b) :: L, hk, p, a, h => by
    by_cases hpq : p = q
    · subst hpq
      have hb : b = a := hk (p, b) List.mem_cons_self (p, a) h rfl
      simp [List.lookup, hb]
    · have hm : (p, a) ∈ L := by
        rcases List.mem_cons.1 h with h | h
        · exact absurd (Prod.ext_iff.1 h).1 hpq
        · exact h
      have hne : (p == q) = false := by simpa using hpq
      simp only [List.lookup, hne]
      exact lookup_key' (fun x hx y hy => hk x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy)) hm

section
variable {sg : Sig} {f0 : TyFormula} {o : Fragment.Out}

/-- The parts of `fnOk`. -/
structure FnParts (sg : Sig) (f0 : TyFormula) (o : Fragment.Out) : Prop where
  fn : ∀ {k a}, (k, a) ∈ Arity.fnClaims sg f0 o.sf o.l → Arity.fnOf sg f0 o.sf o.l k = a
  lt : ∀ q ∈ Arity.fnClaims sg f0 o.sf o.l, q.1 < 2 ^ 32
  calls : o.l.calls = o.sf.calls.toList
  nums : ∀ g k, (g, k) ∈ o.sf.calls.toList.zipIdx → Arity.fnNum sg o.sf g = k
  front : ∀ p ∈ frontFuns false f0 (sg.usedNames f0), p.1 ∈ Arity.sigFuns sg
  cmps : ∀ g ∈ ["eq", "neq", "lt", "leq", "gt", "geq"], g ∈ Arity.sigFuns sg ∧ Arity.sigArity sg g = some 2
  ops : ∀ x ∈ Arity.opClaims o.l, ∀ y ∈ Arity.opClaims o.l, x.1 = y.1 → x.2 = y.2
  aggs : ∀ p f args groups vars c, Core.Def.agg p f args groups vars c ∈ o.l.prog.defs → f < o.l.operators.length
  aggFns : ∀ p f args groups vars c, Core.Def.agg p f args groups vars c ∈ o.l.prog.defs →
    ∀ q ∈ Arity.termsApps args, Arity.fnOf sg f0 o.sf o.l q.1 = q.2

theorem fnParts (h : Arity.fnOk sg f0 o.sf o.l = true) : FnParts sg f0 o := by
  unfold Arity.fnOk at h
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq, Bool.or_eq_true,
    bne_iff_ne, ne_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hf, hlt⟩, hc⟩, hn⟩, hfr⟩, hcm⟩, hops⟩, hag⟩ := h
  refine ⟨fun hk => ?_, hlt, hc, fun g k hm => hn (g, k) hm, fun p hp => ?_, fun g hg => ?_,
    fun x hx y hy e => ?_, fun p f args groups vars c hd => ?_,
    fun p f args groups vars c hd q hq => ?_⟩
  · unfold Arity.fnOf; rw [lookup_functional hf hk]; rfl
  · simpa using hfr p hp
  · have := hcm g hg; simp only [List.contains_iff_mem, Option.some.injEq] at this
    exact ⟨this.1, by simpa using this.2⟩
  · rcases hops x hx y hy with h | h
    · exact absurd e h
    · exact h
  · have := hag _ hd
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this; exact this.1
  · have := hag _ hd
    simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at this
    unfold Arity.fnOf; rw [this.2 q hq]; rfl

theorem mem_sigFuns {g : String} {fn : Func} (h : sg.find? g = some (.func fn)) :
    g ∈ Arity.sigFuns sg ∧ Arity.sigArity sg g = some fn.arity := by
  refine ⟨?_, by simp [Arity.sigArity, h]⟩
  unfold Sig.find? at h
  obtain ⟨⟨g', e⟩, hfd, he⟩ := Option.map_eq_some_iff.1 h
  have hm := List.mem_of_find?_eq_some hfd
  have hg : g' = g := by simpa using List.find?_some hfd
  simp only at he; subst he; subst hg
  exact List.mem_filterMap.2 ⟨(g', .func fn), hm, rfl⟩

theorem sig_claim {g : String} {a : ℕ} (hg : g ∈ Arity.sigFuns sg) (ha : Arity.sigArity sg g = some a) :
    (Arity.fnNum sg o.sf g, a) ∈ Arity.fnClaims sg f0 o.sf o.l := by
  unfold Arity.fnClaims
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_filterMap.2 ⟨g, hg, by simp [ha]⟩))

theorem front_claim {p : String × ℕ} (hp : p ∈ frontFuns false f0 (sg.usedNames f0)) :
    (Arity.fnNum sg o.sf p.1, p.2) ∈ Arity.fnClaims sg f0 o.sf o.l := by
  unfold Arity.fnClaims
  exact List.mem_append_right _ (List.mem_map.2 ⟨p, hp, rfl⟩)

theorem rule_claim {r : Core.Rule} (hr : r ∈ Check.rules o.l.prog) {q : ℕ × ℕ} (hq : q ∈ Arity.termsApps r.args) :
    q ∈ Arity.fnClaims sg f0 o.sf o.l := by
  unfold Arity.fnClaims
  exact List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨r, hr, hq⟩))

theorem fnName_fnNum {g : String} (hg : g ∈ Arity.sigFuns sg) :
    Arity.fnName sg o.sf (Arity.fnNum sg o.sf g) = g := by
  unfold Arity.fnNum Arity.fnName
  cases hk : o.sf.calls.findIdx? (· == g) with
  | some k =>
    obtain ⟨hlt, heq, -⟩ := Array.findIdx?_eq_some_iff_getElem.1 hk
    simp only [Option.getD_some, Array.getElem?_eq_getElem hlt]
    simpa using heq
  | none =>
    simp only [Option.getD_none]
    have : o.sf.calls[o.sf.calls.size + (Arity.sigFuns sg).idxOf g]? = none :=
      Array.getElem?_eq_none (by omega)
    rw [this]
    simp only [Nat.add_sub_cancel_left, List.getD_eq_getElem?_getD]
    rw [List.getElem?_idxOf hg]
    rfl

end

/-! ### The old hypotheses -/

section
variable {sg : Sig} {f0 : TyFormula} {o : Fragment.Out} {I : Interp V}

mutual
theorem term_arity :
    ∀ (t : Core.Term), (∀ q ∈ Arity.termApps t, Arity.fnOf sg f0 o.sf o.l q.1 = q.2) → ∀ {et : eval.Term V},
      liftTerm t = some et → TermArity (Term.abs (semOf sg f0 o I) et)
  | .var x, _, et, h => by
    simp only [liftTerm, Option.map_eq_map, Option.map_eq_some_iff] at h
    obtain ⟨_, -, rfl⟩ := h; trivial
  | .const c, _, et, h => by
    simp only [liftTerm, Option.some.injEq] at h; subst h; trivial
  | .app f ts, hs, et, h => by
    simp only [liftTerm, Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.some.injEq] at h
    obtain ⟨f', hf', ets, hets, rfl⟩ := h
    refine ⟨?_, terms_arity ts (fun q hq => hs q (by simp [Arity.termApps, hq])) hets⟩
    show (Terms.abs _ ets).length = Arity.fnOf sg f0 o.sf o.l f'.val
    rw [(u32_some hf').1, hs (f, ts.length) (by simp [Arity.termApps]), sem_terms_length hets]
theorem terms_arity :
    ∀ (ts : List Core.Term), (∀ q ∈ Arity.termsApps ts, Arity.fnOf sg f0 o.sf o.l q.1 = q.2) → ∀ {ets : eval.Terms V},
      liftTerms ts = some ets → TermsArity (Terms.abs (semOf sg f0 o I) ets)
  | [], _, ets, h => by simp only [liftTerms, Option.some.injEq] at h; subst h; trivial
  | t :: ts, hs, ets, h => by
    simp only [liftTerms, Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.some.injEq] at h
    obtain ⟨et, het, ets', hets', rfl⟩ := h
    exact ⟨term_arity t (fun q hq => hs q (by simp [Arity.termsApps, hq])) het,
      terms_arity ts (fun q hq => hs q (by simp [Arity.termsApps, hq])) hets'⟩
theorem sem_terms_length : ∀ {ts : List Core.Term} {ets : eval.Terms V}, liftTerms ts = some ets →
    (Terms.abs (semOf sg f0 o I) ets).length = ts.length
  | [], ets, h => by simp only [liftTerms, Option.some.injEq] at h; subst h; rfl
  | t :: ts, ets, h => by
    simp only [liftTerms, Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.some.injEq] at h
    obtain ⟨et, -, ets', hets', rfl⟩ := h
    simp only [Terms.abs, List.length_cons, sem_terms_length hets']
end

theorem opArity_some {op : Core.Operator} {a : ℕ × ℕ} (hP : FnParts sg f0 o) (h : (op, a) ∈ Arity.opClaims o.l) :
    opArity o.l (some op) = a := by
  simp only [opArity, Arity.opOf]; rw [lookup_key' hP.ops h]; rfl

/-- **The compiler's checks bind the filters** of definitions, filter lets and triggers. -/
theorem bindsOk_of {l : Core.Loaded} (hM : Check.meaningOk l = true) (hR : Check.ruleOk l = true) : BindsOk l := by
  have M := meaningPasses hM
  refine ⟨fun d hd c hc => ?_, fun r hr => ?_, fun r hr => ?_⟩
  · have := M.defs d hd
    cases d with
    | table p cols a r =>
      cases r with
      | none =>
        simp only [Check.defClauses, Option.toList_none, List.mem_cons, List.not_mem_nil, or_false] at hc
        subst hc; exact bindsFilter_of_cols this
      | some r =>
        simp only [Check.defBinds, Bool.and_eq_true] at this
        simp only [Check.defClauses, Option.toList_some, List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl
        · exact bindsFilter_of_cols this.1
        · exact bindsFilter_of_cols this.2
    | _ =>
      simp only [Check.defClauses, List.mem_cons, List.not_mem_nil, or_false] at hc
      subst hc; exact bindsFilter_of_cols this
  · have := M.rels r hr
    cases r <;> first | trivial | exact this
  · have := (rulePasses hR).binds r hr
    unfold Check.ruleBinds at this
    split at this
    · rename_i hg
      simp only [Bool.and_eq_true, List.isEmpty_iff] at this
      simp [Check.bindsFilter, hg, this.1]
    · simp only [Bool.and_eq_true] at this
      exact bindsFilter_of_cols this.1.2

/-- **`semOf` meets the old hypotheses on the functions.** -/
theorem vocOk_semOf (hP : FnParts sg f0 o) (hI : InterpOk sg I) (hN : RunCheck.callNumsOk o.l = true)
    (hC : RunCheck.callArOk sg o.l = true) (hT : RunCheck.checksOk o.l = true)
    (hM : Check.meaningOk o.l = true) (hR : Check.ruleOk o.l = true) :
    VocOk (withArities sg f0 o (semOf sg f0 o I)) sg f0 o where
  agg := by
    refine ⟨fun p f args groups vars c hd f' hf' => ?_, fun p f args groups vars c hd args' ha =>
      terms_arity args (hP.aggFns p f args groups vars c hd) ha, ⟨fun t ht q hq f hf => ?_, fun p k hk f hf => ?_,
        fun p k args groups vars c hd f hf => ?_, bindsOk_of hM hR, fun f _ M w hw => ?_⟩⟩
    rotate_left
    · unfold RunCheck.callNumsOk at hN
      have := decide_eq_true_iff.1 (List.all_eq_true.1 (List.all_eq_true.1 hN t ht) q hq)
      refine ⟨by rw [← (u32_some hf).1] at this; exact this, ?_⟩
      unfold RunCheck.callArOk at hC
      have h2 := beq_iff_eq.1 (List.all_eq_true.1 (List.all_eq_true.1 hC t ht) q hq)
      obtain ⟨g, hg, hga⟩ := Option.bind_eq_some_iff.1 h2
      have hgs : g ∈ Arity.sigFuns sg := by
        unfold Arity.sigArity at hga
        cases hfd : sg.find? g with
        | none => rw [hfd] at hga; cases hga
        | some e => cases e with
          | func fn => exact (mem_sigFuns hfd).1
          | _ => rw [hfd] at hga; cases hga
      rw [hP.calls] at hg
      have hnum : Arity.fnNum sg o.sf g = q.1 := hP.nums g q.1 (List.mk_mem_zipIdx_iff_getElem?.2 hg)
      show q.2 = Arity.fnOf sg f0 o.sf o.l f.val
      rw [(u32_some hf).1, ← hnum]; exact (hP.fn (sig_claim hgs hga)).symm
    · unfold RunCheck.checksOk at hT
      have := decide_eq_true_iff.1 (List.all_eq_true.1 hT _ (List.mem_of_getElem? hk))
      rw [← (u32_some hf).1] at this; exact this
    · have := hP.aggs p k args groups vars c hd
      rw [← (u32_some hf).1] at this; exact this
    · have hw : w ∈ opMeaning o.l I o.l.operators[f.val]? _ M := hw
      unfold opMeaning at hw
      split at hw
      · have := (Finset.mem_filter.1 hw).2; simpa using this
      · exact absurd hw (Finset.notMem_empty _)
    show opArity o.l o.l.operators[f'.val]? = _
    have hlt := hP.aggs p f args groups vars c hd
    rw [(u32_some hf').1, List.getElem?_eq_getElem hlt]
    apply opArity_some hP
    unfold Arity.opClaims
    exact List.mem_filterMap.2 ⟨_, hd, by simp [List.getElem?_eq_getElem hlt]⟩
  fns r hr ets hets := terms_arity r.args (fun q hq => hP.fn (rule_claim hr hq)) hets
  funs p hp := by
    show Arity.fnOf sg f0 o.sf o.l (toU32 (Arity.fnNum sg o.sf p.1)).val = p.2
    have hq := front_claim (sg := sg) (o := o) hp
    rw [toU32_val (hP.lt _ hq)]; exact hP.fn hq
  stable := by
    obtain ⟨le, htr, hfin, hst⟩ := hI.stable
    refine ⟨⟨le, htr, hfin⟩, fun f hf a ha => ?_⟩
    simp only [stabOf, Set.mem_setOf_eq, Check.stableOf] at hf
    split at hf
    · rename_i g hg
      split at hf
      · rename_i fn hfn
        obtain ⟨hgs, hga⟩ := mem_sigFuns hfn
        rw [hP.calls] at hg
        have hlt : f.val < o.sf.calls.size := by
          have := (List.getElem?_eq_some_iff.1 hg).1; simpa using this
        have hnum : Arity.fnNum sg o.sf g = f.val := hP.nums g f.val
          (List.mk_mem_zipIdx_iff_getElem?.2 hg)
        have har : Arity.fnOf sg f0 o.sf o.l f.val = fn.arity := by
          rw [← hnum]; exact hP.fn (sig_claim hgs hga)
        have hname : Arity.fnName sg o.sf f.val = g := by rw [← hnum]; exact fnName_fnNum hgs
        obtain ⟨x, hx, hle⟩ := hst g fn hfn hf a (ha.trans har)
        refine ⟨x, hx, ?_⟩
        show le (I.fn (Arity.fnName sg o.sf f.val) a) x
        rw [hname]; exact hle
      · cases hf
    · cases hf
  ops k k' h _ := by
    have : ∀ x y : Option Core.Operator, x = y →
        opArity o.l x = opArity o.l y ∧ HEq (opMeaning o.l I x) (opMeaning o.l I y) := by
      rintro _ _ rfl; exact ⟨rfl, HEq.rfl⟩
    exact this _ _ h

/-- **`semOf`'s tests are the comparisons.** -/
theorem cmpsOk_semOf (hP : FnParts sg f0 o) (hI : InterpOk sg I) :
    CmpsOk (withArities sg f0 o (semOf sg f0 o I)) sg f0 o I.cmp where
  eq := hI.eq
  fn op x y v := by
    obtain ⟨hg, ha⟩ := hP.cmps (opFn op) (by cases op <;> simp [opFn])
    have hq := sig_claim (f0 := f0) (o := o) hg ha
    have hk := hP.lt _ hq
    rw [hI.cmp]
    show _ ↔ Draft.Term.eval (withArities sg f0 o (semOf sg f0 o I)).voc v (.app (toU32 (Arity.fnNum sg o.sf (opFn op))) [.const x, .const y]) = Vals.of (EF.domToEf (.int 1))
    simp only [Draft.Term.eval, List.map_cons, List.map_nil]
    show _ ↔ I.fn (Arity.fnName sg o.sf (toU32 (Arity.fnNum sg o.sf (opFn op))).val) [x, y] = _
    rw [toU32_val hk, fnName_fnNum hg]
  test f' op h ds := by
    show (∃ op', o.l.tests[f'.val]? = some op' ∧ _) ↔ _
    rw [h]; simp

end

end EnfflashVerified
