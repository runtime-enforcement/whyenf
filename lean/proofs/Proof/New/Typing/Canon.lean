/- `==` on formulas is reflexive, and is equality if the floats are canonical (`x = Float.ofBits x.toBits`), as those of a representable policy. -/
import Efc.Enforce
open Efc
namespace Canon

instance : LawfulBEq (TVar) where
  eq_of_beq {a b} h := by
    obtain ⟨a1, a2⟩ := a; obtain ⟨b1, b2⟩ := b
    change (a1 == b1 && a2 == b2) = true at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    rw [h.1, h.2]
  rfl {a} := by
    obtain ⟨a1, a2⟩ := a
    change (a1 == a1 && a2 == a2) = true
    simp

instance : ReflBEq Enftype where
  rfl {a} := by
    obtain ⟨a1, a2⟩ := a
    first
      | (cases a1 <;> cases a2 <;> rfl)
      | (cases a1 <;> cases a2 <;> decide)

theorem dom_refl (d : Dom) : (d == d) = true := by
  cases d <;> simp [BEq.beq, Dom.beq]

mutual
theorem tbeq_refl : ∀ t : Efc.Term TVar, Term.beq t t = true
  | .var x => by simp [Term.beq]
  | .const d => by rw [Term.beq]; exact dom_refl d
  | .app f ts => by simp [Term.beq, tbeqL_refl ts]
theorem tbeqL_refl : ∀ ts : List (Efc.Term TVar), Term.beqList ts ts = true
  | [] => by simp [Term.beqList]
  | t :: ts => by simp [Term.beqList, tbeq_refl t, tbeqL_refl ts]
end

instance : ReflBEq (Efc.Term TVar) := ⟨fun {t} => tbeq_refl t⟩

mutual
theorem fbeq_refl : ∀ f : F TVar Unit, F.beq f f = true
  | .mk f _ => by simp [F.beq, gbeq_refl f]
theorem gbeq_refl : ∀ f : Form TVar Unit, Form.beq f f = true
  | .TT | .FF => by simp [Form.beq]
  | .eqConst t d => by simp [Form.beq, dom_refl d]
  | .pred p ts => by simp [Form.beq]
  | .pred' p ts f => by simp [Form.beq, fbeq_refl f]
  | .flet r ty vs f g | .flet' r ty vs f g => by simp [Form.beq, fbeq_refl f, fbeq_refl g]
  | .agg s op x y f => by simp [Form.beq, fbeq_refl f]
  | .top s op x y f => by simp [Form.beq, fbeq_refl f]
  | .neg f | .exists _ f | .forall _ f | .prev _ f | .next _ f | .once _ f | .eventually _ f | .historically _ f
  | .always _ f | .type f _ | .label _ f => by simp [Form.beq, fbeq_refl f]
  | .and _ fs | .or _ fs => by simp [Form.beq, fbeqL_refl fs]
  | .imp _ f g | .since _ _ f g | .until _ _ f g => by simp [Form.beq, fbeq_refl f, fbeq_refl g]
theorem fbeqL_refl : ∀ fs : List (F TVar Unit), listBeq fs fs = true
  | [] => by simp [listBeq]
  | f :: fs => by simp [listBeq, fbeq_refl f, fbeqL_refl fs]
end

instance : ReflBEq (F TVar Unit) := ⟨fun {f} => fbeq_refl f⟩

theorem enf_listBeq_refl {α} [BEq α] [ReflBEq α] (l : List α) : Enf.listBeq l l = true := by
  simp only [Enf.listBeq, beq_self_eq_true, Bool.true_and, List.all_eq_true]
  intro p hp
  obtain ⟨n, h1, rfl⟩ := List.mem_iff_getElem.1 hp
  simp

instance : ReflBEq Enf.Trigger where
  rfl {t} := by
    show (Enf.listBeq t.guards t.guards && t.filter == t.filter) = true
    simp [enf_listBeq_refl]

/-! Canonical formulas: floats that keep their bits; no LET inside and no type annotation (`==` compares types by their printed text). -/

def dom : Dom → Prop
  | .float x => x = Float.ofBits x.toBits
  | _ => True

mutual
def term : Efc.Term TVar → Prop
  | .var _ => True
  | .const d => dom d
  | .app _ ts => terms ts
def terms : List (Efc.Term TVar) → Prop
  | [] => True
  | t :: ts => term t ∧ terms ts
end

mutual
def form : F TVar Unit → Prop
  | .mk f _ => frm f
def frm : Form TVar Unit → Prop
  | .TT | .FF => True
  | .eqConst t d => term t ∧ dom d
  | .pred _ ts => terms ts
  | .pred' _ ts f => terms ts ∧ form f
  | .flet .. | .flet' .. | .type .. => False
  | .agg _ _ x _ f => term x ∧ form f
  | .top _ _ x _ f => terms x ∧ form f
  | .neg f | .exists _ f | .forall _ f | .prev _ f | .next _ f | .once _ f | .eventually _ f | .historically _ f
  | .always _ f | .label _ f => form f
  | .and _ fs | .or _ fs => forms fs
  | .imp _ f g | .since _ _ f g | .until _ _ f g => form f ∧ form g
def forms : List (F TVar Unit) → Prop
  | [] => True
  | f :: fs => form f ∧ forms fs
end

theorem dom_eq : ∀ {a b : Dom}, (a == b) = true → dom a → dom b → a = b
  | .int a, .int b, h, _, _ => by simpa [BEq.beq, Dom.beq] using h
  | .str a, .str b, h, _, _ => by simpa [BEq.beq, Dom.beq] using h
  | .float a, .float b, h, ha, hb => by
    have h : a.toBits = b.toBits := by
      change (a.toBits == b.toBits) = true at h; exact eq_of_beq h
    simp only [dom] at ha hb
    rw [ha, hb, h]
  | .int _, .str _, h, _, _ | .int _, .float _, h, _, _ | .str _, .int _, h, _, _ | .str _, .float _, h, _, _
  | .float _, .int _, h, _, _ | .float _, .str _, h, _, _ => by exact absurd h (by simp [BEq.beq, Dom.beq])

mutual
theorem term_eq : ∀ a b : Efc.Term TVar, Term.beq a b = true → term a → term b → a = b
  | .var x, b, h, ha, hb => by cases b <;> simp_all [Term.beq]
  | .const d, b, h, ha, hb => by
    cases b <;> simp only [Term.beq, Bool.false_eq_true] at h
    rw [dom_eq h (by simpa [term] using ha) (by simpa [term] using hb)]
  | .app f ts, b, h, ha, hb => by
    cases b <;> simp only [Term.beq, Bool.false_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    rw [h.1, terms_eq ts _ h.2 (by simpa [term] using ha) (by simpa [term] using hb)]
theorem terms_eq : ∀ a b : List (Efc.Term TVar), Term.beqList a b = true → terms a → terms b → a = b
  | [], b, h, _, _ => by cases b <;> simp_all [Term.beqList]
  | t :: ts, b, h, ha, hb => by
    cases b <;> simp only [Term.beqList, Bool.false_eq_true, Bool.and_eq_true] at h
    simp only [terms] at ha hb
    rw [term_eq t _ h.1 ha.1 hb.1, terms_eq ts _ h.2 ha.2 hb.2]
end

theorem terms_eq' : ∀ {a b : List (Efc.Term TVar)}, (a == b) = true → terms a → terms b → a = b
  | [], [], _, _, _ => rfl
  | [], _ :: _, h, _, _ | _ :: _, [], h, _, _ => by simp at h
  | t :: ts, u :: us, h, ha, hb => by
    simp only [List.cons_beq_cons, Bool.and_eq_true] at h
    simp only [terms] at ha hb
    rw [term_eq t u h.1 ha.1 hb.1, terms_eq' h.2 ha.2 hb.2]

mutual
theorem form_eq : ∀ f g : F TVar Unit, F.beq f g = true → form f → form g → f = g
  | .mk f _, .mk g _, h, hf, hg => by
    simp only [F.beq, Bool.and_eq_true] at h
    simp only [form] at hf hg
    rw [frm_eq f g h.1 hf hg]
theorem frm_eq : ∀ f g : Form TVar Unit, Form.beq f g = true → frm f → frm g → f = g
  | .TT, g, h, _, _ | .FF, g, h, _, _ => by cases g <;> simp_all [Form.beq]
  | .eqConst t d, g, h, hf, hg => by
    cases g <;> simp only [Form.beq, Bool.false_eq_true, Bool.and_eq_true] at h
    simp only [frm] at hf hg
    rw [term_eq _ _ h.1 hf.1 hg.1, dom_eq h.2 hf.2 hg.2]
  | .pred p ts, g, h, hf, hg => by
    cases g <;> simp only [Form.beq, Bool.false_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    simp only [frm] at hf hg
    rw [h.1, terms_eq' h.2 hf hg]
  | .pred' p ts f, g, h, hf, hg => by
    cases g <;> simp only [Form.beq, Bool.false_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    simp only [frm] at hf hg
    rw [h.1.1, terms_eq' h.1.2 hf.1 hg.1, form_eq f _ h.2 hf.2 hg.2]
  | .flet .., _, _, hf, _ | .flet' .., _, _, hf, _ | .type .., _, _, hf, _ => by simp [frm] at hf
  | .agg s op x y f, g, h, hf, hg => by
    cases g <;> simp only [Form.beq, Bool.false_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    simp only [frm] at hf hg
    obtain ⟨⟨⟨⟨rfl, rfl⟩, h0⟩, rfl⟩, h1⟩ := h
    rw [term_eq _ _ h0 hf.1 hg.1, form_eq f _ h1 hf.2 hg.2]
  | .top s op x y f, g, h, hf, hg => by
    cases g <;> simp only [Form.beq, Bool.false_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    simp only [frm] at hf hg
    obtain ⟨⟨⟨⟨rfl, rfl⟩, h0⟩, rfl⟩, h1⟩ := h
    rw [terms_eq' h0 hf.1 hg.1, form_eq f _ h1 hf.2 hg.2]
  | .neg f, g, h, hf, hg => by
    cases g <;> simp only [Form.beq, Bool.false_eq_true] at h
    simp only [frm] at hf hg
    rw [form_eq f _ h hf hg]
  | .exists _ f, g, h, hf, hg | .forall _ f, g, h, hf, hg | .prev _ f, g, h, hf, hg | .next _ f, g, h, hf, hg
  | .once _ f, g, h, hf, hg | .eventually _ f, g, h, hf, hg | .historically _ f, g, h, hf, hg | .always _ f, g, h, hf, hg
  | .label _ f, g, h, hf, hg => by
    cases g <;> simp only [Form.beq, Bool.false_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    simp only [frm] at hf hg
    rw [h.1, form_eq f _ h.2 hf hg]
  | .and _ fs, g, h, hf, hg | .or _ fs, g, h, hf, hg => by
    cases g <;> simp only [Form.beq, Bool.false_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    simp only [frm] at hf hg
    rw [h.1, forms_eq fs _ h.2 hf hg]
  | .imp _ f f2, g, h, hf, hg => by
    cases g <;> simp only [Form.beq, Bool.false_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    simp only [frm] at hf hg
    rw [h.1.1, form_eq f _ h.1.2 hf.1 hg.1, form_eq f2 _ h.2 hf.2 hg.2]
  | .since _ _ f f2, g, h, hf, hg | .until _ _ f f2, g, h, hf, hg => by
    cases g <;> simp only [Form.beq, Bool.false_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    simp only [frm] at hf hg
    rw [h.1.1.1, h.1.1.2, form_eq f _ h.1.2 hf.1 hg.1, form_eq f2 _ h.2 hf.2 hg.2]
theorem forms_eq : ∀ fs gs : List (F TVar Unit), listBeq fs gs = true → forms fs → forms gs → fs = gs
  | [], gs, h, _, _ => by cases gs <;> simp_all [listBeq]
  | f :: fs, gs, h, hf, hg => by
    cases gs <;> simp only [listBeq, Bool.false_eq_true, Bool.and_eq_true] at h
    simp only [forms] at hf hg
    rw [form_eq f _ h.1 hf.1 hg.1, forms_eq fs _ h.2 hf.2 hg.2]
end

/-- A representable constant is canonical. -/
theorem of_bits {b : UInt64} (h : ((Float.ofBits b).toBits == b) = true) : dom (.float (Float.ofBits b)) := by
  simp only [dom]; rw [eq_of_beq h]

end Canon
