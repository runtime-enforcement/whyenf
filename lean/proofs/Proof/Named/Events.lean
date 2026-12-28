/-
  **The events of a signature** and the checks of the compiler about them: which names are events (`isEvent_iff`), which
  events the engine may cause or suppress (`sigEvWith_iff`), and what a passed check says of the table of an event
  (`inputs_of`, `sigArity_of`). For policies and for `.ef` files.
-/
import Spec.OnLoaded
import Efc.Arity
import Efc.Sizes

namespace EnfflashVerified.Gen.OnLoaded

/-- The events of the signature and those of the formula. -/
def evE (sg : Efc.Sig) (L : List Efc.Item) : Finset (String × ℕ) :=
  ((sg.filterMap fun x => match x.2 with | .pred p => some (x.1, p.arity) | _ => none) ++
    L.filterMap fun | .ev e n | .letd e n => some (e, n) | _ => none).toFinset

theorem evE_sig {sg : Efc.Sig} {L : List Efc.Item} {n : String} {p : Efc.Pred} (h : sg.find? n = some (.pred p)) :
    (n, p.arity) ∈ evE sg L := by
  unfold Efc.Sig.find? at h
  obtain ⟨⟨g', e⟩, hfd, he⟩ := Option.map_eq_some_iff.1 h
  have hm := List.mem_of_find?_eq_some hfd
  have hg : g' = n := by simpa using List.find?_some hfd
  simp only at he; subst he; subst hg
  exact List.mem_toFinset.2 (List.mem_append_left _ (List.mem_filterMap.2 ⟨_, hm, rfl⟩))

theorem evE_item {sg : Efc.Sig} {L : List Efc.Item} {e : String} {n : ℕ} (h : .ev e n ∈ L ∨ .letd e n ∈ L) :
    (e, n) ∈ evE sg L := by
  refine List.mem_toFinset.2 (List.mem_append_right _ (List.mem_filterMap.2 ?_))
  rcases h with h | h
  · exact ⟨_, h, rfl⟩
  · exact ⟨_, h, rfl⟩

theorem isEvent_iff {sg : Efc.Sig} {n : String} :
    Efc.Arity.isEvent sg n = true ↔ ∃ q, sg.find? n = some (.pred q) := by
  unfold Efc.Arity.isEvent
  cases h : sg.find? n with
  | none => simp
  | some e => cases e <;> simp

theorem sigEvWith_iff {sg : Efc.Sig} {n : String} {ok : Efc.Enftype → Bool} :
    Efc.Arity.sigEvWith sg n ok = true ↔ ∃ q, sg.find? n = some (.pred q) ∧ ok q.enftype = true := by
  unfold Efc.Arity.sigEvWith
  cases h : sg.find? n with
  | none => simp
  | some e => cases e <;> simp

end EnfflashVerified.Gen.OnLoaded

namespace EnfflashVerified
open Efc

variable {sg : Sig} {l : Core.Loaded}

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

end EnfflashVerified
