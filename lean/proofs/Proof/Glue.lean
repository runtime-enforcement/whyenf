/-
  **The parts of the end theorem put together**: what the enforcer gives the engine is an input of the engine (`input_is`),
  for any list of events of the signature followed by the `_tp(n)` of the place; the formula given means what the typed copy of its
  simplification does (`front_link'`).
-/
import Proof.AlgRun
import Proof.TextFront
import Proof.FrontLink
import Proof.Front.MergeImps
import Proof.EndFinal
import Proof.Engine
import Spec.Engine
import Efc.Export

namespace EnfflashVerified
open Paper Efc Aeneas Aeneas.Std enfflash_core enfflash_core.eval enfflash_core.engine EnfflashCore

variable {V : Type} [Vals V]

section
variable {R : Type} (S : Sem V) (cells : R → List V) {sg : Sig} {l : Efc.Core.Loaded}
  {prog : engine.Program V} {table : ℕ → table.Table V R} {kinds : List (eval.Relation V R)}
  {ws : List (U32 × U64 × Option U64)}

theorem isEvent_of (hp : liftProgram l.prog = some prog) (hk : liftRels table l.rels = some kinds) {p : U32}
    (hrow : ∃ w sp, l.rels[p.val]? = some (.rows w sp)) (hdef : ∀ d ∈ l.prog.defs, Efc.Check.defName d ≠ p.val) :
    IsEvent (setupOf S cells l prog kinds ws) p := by
  refine ⟨?_, fun d hd he => ?_⟩
  · obtain ⟨w, sp, hr⟩ := hrow
    show ∃ t, kinds[p.val]? = some (.Rows t)
    rcases liftRels_get hk p.val with ⟨h1, _⟩ | ⟨r, k, h1, h2, h3⟩
    · rw [h1] at hr; cases hr
    · rw [h1] at hr; cases hr; simp only [liftRel, Option.some.injEq] at h3; subst h3; exact ⟨_, h2⟩
  · obtain ⟨d₀, h₀, hl⟩ := forall₂_mem_right (liftProgram_some hp).1 hd
    have := liftDef_name hl
    apply hdef d₀ h₀
    rw [← he, this]; cases d₀ <;> rfl

theorem inputs_of (h : Sizes.inputsOk sg l = true) {p : ℕ} {n : String} (hn : l.names[p]? = some n)
    (he : Arity.isEvent sg n = true ∨ (n = "_tp" ∧ l.builtins.2.2 = true)) :
    (∃ w sp, l.rels[p]? = some (.rows w sp)) ∧ ∀ d ∈ l.prog.defs, Efc.Check.defName d ≠ p := by
  unfold Sizes.inputsOk at h
  have hm : (n, p) ∈ l.names.zipIdx := by rw [List.mem_zipIdx_iff_getElem?]; simpa using hn
  have h' := List.all_eq_true.1 h _ hm
  have hor : (Arity.isEvent sg n || (n == "_tp" && l.builtins.2.2)) = true := by
    rcases he with he | ⟨rfl, hb⟩ <;> simp [*]
  simp only at h'
  rw [hor, Bool.not_true, Bool.false_or, Bool.and_eq_true] at h'
  obtain ⟨h1, h2⟩ := h'
  refine ⟨?_, fun d hd => by simpa using List.all_eq_true.1 h2 d hd⟩
  revert h1
  cases hr : l.rels[p]? with
  | none => simp
  | some r => cases r <;> simp

theorem sigArity_of (h : Sizes.sigArity sg l = true) {p : ℕ} {m : String} {q : Pred} (hn : l.names[p]? = some m)
    (hf : sg.find? m = some (.pred q)) : Efc.Check.width l.rels p = some q.arity := by
  unfold Sizes.sigArity at h
  have hm : (m, p) ∈ l.names.zipIdx := by rw [List.mem_zipIdx_iff_getElem?]; simpa using hn
  have h' := List.all_eq_true.1 h _ hm
  simp only [hf, Bool.and_eq_true, beq_iff_eq] at h'
  exact h'.1

/-- **The driver's input to the engine is an input of the engine** (`InputIs`): any list of
    events of the signature, of their arities, followed by the `_tp(n)` of the place. -/
theorem input_is (hp : liftProgram l.prog = some prog) (hk : liftRels table l.rels = some kinds)
    (hins : Sizes.inputsOk sg l = true) (hsa : Sizes.sigArity sg l = true) (htpA : RunCheck.tpArOk l = true)
    (hnd : l.names.Nodup) (pl : Ext.Place) (xs : List (U32 × List V)) (ev : alloc.vec.Vec (U32 × R))
    (hxs : ∀ x ∈ xs, ∃ m q, l.names[x.1.val]? = some m ∧ sg.find? m = some (.pred q) ∧ q.arity = x.2.length)
    (hev : ev.val.map (fun y => (y.1, cells y.2)) = xs ++ outTpEv l pl.2.1) :
    InputIs (setupOf S cells l prog kinds ws)
      ({x | x ∈ xs} ∪ fixedEvents (readback S l prog kinds ws (fun a => Vals.of (Efc.EF.domToEf (.int a.2.1)))) pl) ev := by
  have hX1 : ∀ x ∈ xs, IsEvent (setupOf S cells l prog kinds ws) x.1 ∧
      x.2.length = (setupOf S cells l prog kinds ws).ar x.1 := by
    intro x hx
    obtain ⟨m, q, hm, hf, ha⟩ := hxs x hx
    have hie : Arity.isEvent sg m = true := by simp [Arity.isEvent, hf]
    obtain ⟨hrow, hdef⟩ := inputs_of hins hm (.inl hie)
    refine ⟨isEvent_of S cells hp hk hrow hdef, ?_⟩
    show _ = (Efc.Check.width l.rels x.1.val).getD 0
    rw [sigArity_of hsa hm hf]; simp [ha]
  have hTp : ∀ x ∈ outTpEv (V := V) l pl.2.1, IsEvent (setupOf S cells l prog kinds ws) x.1 ∧
      x.2.length = (setupOf S cells l prog kinds ws).ar x.1 ∧ l.names[x.1.val]? = some "_tp" ∧
      l.builtins.2.2 = true ∧ x.2 = [Vals.of (Efc.EF.domToEf (.int pl.2.1))] := by
    intro x hx
    unfold outTpEv at hx
    split at hx
    · rename_i hb
      rw [Option.mem_toList, Option.map_eq_some_iff] at hx
      obtain ⟨p, hp', rfl⟩ := hx
      unfold number at hp'
      split at hp'
      · rename_i hm
        have hv := (u32_some hp').1
        have hn : l.names[p.val]? = some "_tp" := by rw [hv]; exact List.getElem?_idxOf hm
        obtain ⟨hrow, hdef⟩ := inputs_of hins hn (.inr ⟨rfl, hb⟩)
        refine ⟨isEvent_of S cells hp hk hrow hdef, ?_, hn, hb, rfl⟩
        have hw : Efc.Check.width l.rels p.val = some 1 := by
          unfold RunCheck.tpArOk at htpA
          have := List.all_eq_true.1 htpA p.val
            (List.mem_range.2 (List.getElem?_eq_some_iff.1 hn).1)
          simp only [hn, bne_self_eq_false, Bool.false_or, beq_iff_eq] at this
          exact this
        show _ = (Efc.Check.width l.rels p.val).getD 0
        rw [hw]; rfl
      · cases hp'
    · cases hx
  have hOut : ∀ x, x ∈ (readback S l prog kinds ws (fun a => Vals.of (Efc.EF.domToEf (.int a.2.1)))).outTp pl ↔ x ∈ outTpEv l pl.2.1 := by
    intro x
    constructor
    · rintro ⟨hb, hn, h2⟩
      have hm : "_tp" ∈ l.names := List.mem_of_getElem? hn
      have hidx : l.names.idxOf "_tp" = x.1.val := by
        obtain ⟨hlt, he⟩ := List.getElem?_eq_some_iff.1 hn
        rw [← he]; exact hnd.idxOf_getElem _ hlt
      unfold outTpEv number
      rw [if_pos hb, if_pos hm, hidx, u32_val]
      obtain ⟨a, b⟩ := x
      simp only at h2; subst h2
      simp
    · intro hx
      obtain ⟨-, -, hn, hb, h2⟩ := hTp x hx
      exact ⟨hb, hn, h2⟩
  have hRows : ∀ p, IsEvent (setupOf S cells l prog kinds ws) p → ∀ f,
      kinds[p.val]? ≠ some (.Check f) := by
    rintro p ⟨⟨t, ht⟩, -⟩ f hf
    have : kinds[p.val]? = some (.Rows t) := ht
    rw [this] at hf; cases hf
  have hfix : ∀ (p : U32) r, r ∈ (readback S l prog kinds ws (fun a => Vals.of (Efc.EF.domToEf (.int a.2.1)))).fixed p ↔
      ∃ f, kinds[p.val]? = some (.Check f) ∧ r ∈ S.test f := by
    intro p r
    show r ∈ (match kinds[p.val]? with | some (.Check f) => S.test f | _ => ∅) ↔ _
    cases hk' : kinds[p.val]? with
    | none => simp
    | some k => cases k <;> simp
  have hmem : ∀ x, x ∈ evsOf cells ev.val ↔ x ∈ xs ∨ x ∈ outTpEv l pl.2.1 := by
    intro x
    unfold evsOf
    rw [← List.mem_append, ← hev, List.mem_map]
    simp only [Set.mem_setOf_eq]
  have hD : ∀ x, x ∈ ({x | x ∈ xs} ∪ fixedEvents (readback S l prog kinds ws (fun a => Vals.of (Efc.EF.domToEf (.int a.2.1)))) pl) ↔
      x ∈ xs ∨ x.2 ∈ (readback S l prog kinds ws (fun a => Vals.of (Efc.EF.domToEf (.int a.2.1)))).fixed x.1 ∨
        x ∈ (readback S l prog kinds ws (fun a => Vals.of (Efc.EF.domToEf (.int a.2.1)))).outTp pl := fun _ => Iff.rfl
  have hRows' : ∀ p, IsEvent (setupOf S cells l prog kinds ws) p → ∀ f,
      ¬ (setupOf S cells l prog kinds ws).kinds[p.val]? = some (.Check f) := hRows
  refine ⟨⟨fun p f hpf r => ?_, fun p r hpr => ?_⟩, fun x hx => ?_, fun p r hpe => ?_⟩
  · have hpf' : kinds[p.val]? = some (.Check f) := hpf
    rw [hD]
    constructor
    · rintro (h | h | h)
      · exact absurd hpf (hRows' _ (hX1 _ h).1 f)
      · obtain ⟨f', hf', hr⟩ := (hfix p r).1 h
        rw [hpf'] at hf'; cases hf'; exact hr
      · exact absurd hpf (hRows' _ (hTp _ ((hOut _).1 h)).1 f)
    · intro hr; exact .inr (.inl ((hfix p r).2 ⟨f, hpf', hr⟩))
  · rcases (hD _).1 hpr with h | h | h
    · obtain ⟨⟨t, ht⟩, -⟩ := (hX1 _ h).1
      show kinds[p.val]? ≠ none
      rw [show kinds[p.val]? = _ from ht]; simp
    · obtain ⟨f', hf', -⟩ := (hfix p r).1 h
      show kinds[p.val]? ≠ none
      rw [hf']; simp
    · obtain ⟨⟨t, ht⟩, -⟩ := (hTp _ ((hOut _).1 h)).1
      show kinds[p.val]? ≠ none
      rw [show kinds[p.val]? = _ from ht]; simp
  · have hx' : (x.1, cells x.2) ∈ xs ++ outTpEv l pl.2.1 := by rw [← hev]; exact List.mem_map_of_mem hx
    rcases List.mem_append.1 hx' with h | h
    · exact hX1 _ h
    · exact ⟨(hTp _ h).1, (hTp _ h).2.1⟩
  · show _ ↔ (p, r) ∈ evsOf cells ev.val
    rw [hmem, hD]
    constructor
    · rintro (h | h | h)
      · exact .inl h
      · obtain ⟨f', hf', -⟩ := (hfix p r).1 h
        exact absurd hf' (hRows p hpe f')
      · exact .inr ((hOut _).1 h)
    · rintro (h | h)
      · exact .inl h
      · exact .inr (.inr ((hOut _).2 h))

end

/-! ### The front end -/

/-- **The formula given means what the typed copy of its simplification does** (`firstPass_sem`,
    `front_equiv`), with numbers `r` for the variables of both. -/
theorem front_link' {S : Sem V} (N0 : Names String V) {f : Efc.Formula} {f0 : Efc.TyFormula}
    (hfront : ∃ merge, Efc.frontOk (Efc.firstPass merge f) f0 = true)
    (hinj0 : ∀ x ∈ Efc.F.allVars f0, ∀ y ∈ Efc.F.allVars f0, N0.var x.1 = N0.var y.1 → x.1 = y.1)
    (hlen : (Efc.F.allVars f).length + (Efc.F.allVars f0).length < 4294967296) :
    ∃ r : String → U32, (∀ x ∈ Efc.F.allVars f0, r x.1 = N0.var x.1) ∧
      (∀ x ∈ Efc.F.allVars f, ∀ y ∈ Efc.F.allVars f, r x = r y → x = y) ∧
      ((∀ a b : Efc.Dom, Efc.Dom.beq a b = true → N0.dom a = N0.dom b) → ∀ (φ ψ : UFormula S.voc),
        formula { N0 with var := r } f = some φ → formula (Front.liftN N0) f0 = some ψ →
        ∀ σ v i, φ.sat σ v i ↔ ψ.sat σ v i) := by
  obtain ⟨merge, hfront⟩ := hfront
  have hvars : Efc.F.allVars (Efc.erase f0) = (Efc.F.allVars f0).map Prod.fst := formula_vars_mapV _ f0
  obtain ⟨r, hrA, hrI⟩ := fresh_ext (Efc.F.allVars f) (Efc.F.allVars (Efc.erase f0)) N0.var (fun x hx y hy e => by
      rw [hvars, List.mem_map] at hx hy
      obtain ⟨x, hx, rfl⟩ := hx
      obtain ⟨y, hy, rfl⟩ := hy
      exact hinj0 x hx y hy e) (by rw [hvars, List.length_map]; norm_num; exact hlen)
  refine ⟨r, fun x hx => hrA x.1 (by rw [hvars]; exact List.mem_map_of_mem hx),
    fun x hx y hy e => hrI x (.inr hx) y (.inr hy) e, fun hfl φ ψ hφ hψ => ?_⟩
  obtain ⟨φ1, hφ1, -, h1⟩ := Front.firstPass_sem (N := { N0 with var := r }) merge
    (fun x hx y hy e => hrI x (.inr hx) y (.inr hy) e) hfl hφ
  obtain ⟨ψ', hψ', he⟩ := Front.front_equiv (N := { N0 with var := r })
    (X := {x | x ∈ Efc.F.allVars (Efc.erase f0) ∨ x ∈ Efc.F.allVars f}) (fun x hx y hy e => hrI x hx y hy e) hfl
    (fun x hx => .inr (Front.firstPass_vars merge f hx)) (fun x hx => .inl hx) hfront hφ1
  rw [Front.formula_erase] at hψ hψ'
  have hc := formula_var_congr (S := S) N0 r (Efc.erase f0) hrA
  have : some ψ' = some ψ := hψ'.symm.trans (hc.trans hψ)
  cases this
  exact fun σ v i => (h1 σ v i).symm.trans (he.2 σ v i)

theorem formula_closed_f {S : Sem V} (N : Names String V) {f : Efc.Formula} (hc : (Efc.fv f).isEmpty = true)
    {φ : UFormula S.voc} (hφ : formula N f = some φ) : φ.fv = ∅ := by
  ext y
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hy
  obtain ⟨x, hx, -⟩ := Front.formula_efv (N := N) (fun a b e => congrArg N.var e) f hφ y hy
  rw [List.isEmpty_iff.1 hc] at hx; cases hx

theorem names_nodup {o : Fragment.Out} (hU : o.l.names = o.sf.names.toList) (hA : Arity.namesApart o.sf = true) :
    o.l.names.Nodup := by
  rw [hU, List.nodup_iff_injective_get]
  intro i j hij
  have hi : o.sf.names[i.val]? = some (o.sf.names.toList.get i) := by
    rw [← Array.getElem?_toList]; exact List.getElem?_eq_getElem i.2
  have hj : o.sf.names[j.val]? = some (o.sf.names.toList.get i) := by
    rw [← Array.getElem?_toList, hij]; exact List.getElem?_eq_getElem j.2
  have := (find_of_names hA hi).symm.trans (find_of_names hA hj)
  exact Fin.ext (Option.some.inj this)

end EnfflashVerified
