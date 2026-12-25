/-
  **Step 8: `Verified`** (`Spec/Verified.lean`), from the end theorem `endToEnd`, the front end
  (`front_link`), and the driver's simulation of Algorithm 1 (`driver_sim`).

  This part: what the driver gives the engine is an input of the engine (`input_is`), for any
  list of events of the signature followed by `_tp(n)`.
-/
import Proof.DriverRun
import Proof.Hide
import Proof.TextFront
import Proof.NotInternal
import Proof.FrontLink
import Proof.EndFinal
import Proof.Engine
import Spec.Verified

namespace EnfflashVerified
open Paper Efc Aeneas Aeneas.Std enfflash_core enfflash_core.eval enfflash_core.engine EnfflashCore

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
  simp only [hf, beq_iff_eq] at h'
  exact h'

/-- **The driver's input to the engine is an input of the engine** (`InputIs`): any list of
    events of the signature, of their arities, followed by `_tp(n)`. -/
theorem input_is (hp : liftProgram l.prog = some prog) (hk : liftRels table l.rels = some kinds)
    (hins : Sizes.inputsOk sg l = true) (hsa : Sizes.sigArity sg l = true) (htpA : RunCheck.tpArOk l = true)
    (hnd : l.names.Nodup) (n : ℕ) (xs : List (U32 × List V)) (ev : alloc.vec.Vec (U32 × R))
    (hxs : ∀ x ∈ xs, ∃ m q, l.names[x.1.val]? = some m ∧ sg.find? m = some (.pred q) ∧ q.arity = x.2.length)
    (hev : ev.val.map (fun y => (y.1, cells y.2)) = xs ++ outTpEv l n) :
    InputIs (setupOf S cells l prog kinds ws)
      ({x | x ∈ xs} ∪ fixedEvents (readback S l prog kinds ws (fun n => Efc.EF.domToEf (.int n))) n) ev := by
  have hX1 : ∀ x ∈ xs, IsEvent (setupOf S cells l prog kinds ws) x.1 ∧
      x.2.length = (setupOf S cells l prog kinds ws).ar x.1 := by
    intro x hx
    obtain ⟨m, q, hm, hf, ha⟩ := hxs x hx
    have hie : Arity.isEvent sg m = true := by simp [Arity.isEvent, hf]
    obtain ⟨hrow, hdef⟩ := inputs_of hins hm (.inl hie)
    refine ⟨isEvent_of S cells hp hk hrow hdef, ?_⟩
    show _ = (Efc.Check.width l.rels x.1.val).getD 0
    rw [sigArity_of hsa hm hf]; simp [ha]
  have hTp : ∀ x ∈ outTpEv l n, IsEvent (setupOf S cells l prog kinds ws) x.1 ∧
      x.2.length = (setupOf S cells l prog kinds ws).ar x.1 ∧ l.names[x.1.val]? = some "_tp" ∧
      l.builtins.2.2 = true ∧ x.2 = [Efc.EF.domToEf (.int n)] := by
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
  have hOut : ∀ x, x ∈ (readback S l prog kinds ws (fun n => Efc.EF.domToEf (.int n))).outTp n ↔ x ∈ outTpEv l n := by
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
  have hfix : ∀ (p : U32) r, r ∈ (readback S l prog kinds ws (fun n => Efc.EF.domToEf (.int n))).fixed p ↔
      ∃ f, kinds[p.val]? = some (.Check f) ∧ r ∈ S.test f := by
    intro p r
    show r ∈ (match kinds[p.val]? with | some (.Check f) => S.test f | _ => ∅) ↔ _
    cases hk' : kinds[p.val]? with
    | none => simp
    | some k => cases k <;> simp
  have hmem : ∀ x, x ∈ evsOf cells ev.val ↔ x ∈ xs ∨ x ∈ outTpEv l n := by
    intro x
    unfold evsOf
    rw [← List.mem_append, ← hev, List.mem_map]
    simp only [Set.mem_setOf_eq]
  have hD : ∀ x, x ∈ ({x | x ∈ xs} ∪ fixedEvents (readback S l prog kinds ws (fun n => Efc.EF.domToEf (.int n))) n) ↔
      x ∈ xs ∨ x.2 ∈ (readback S l prog kinds ws (fun n => Efc.EF.domToEf (.int n))).fixed x.1 ∨
        x ∈ (readback S l prog kinds ws (fun n => Efc.EF.domToEf (.int n))).outTp n := fun _ => Iff.rfl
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
  · have hx' : (x.1, cells x.2) ∈ xs ++ outTpEv l n := by rw [← hev]; exact List.mem_map_of_mem hx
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

end EnfflashVerified
