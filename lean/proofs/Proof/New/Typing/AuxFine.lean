/- **`aux` and `replay` agree on the policy's formulas, held tables included.** -/
import Proof.New.Typing.AllMain
import Proof.New.Typing.HeldCongr
open Efc Efc.Enf
namespace AuxAll
open AuxRules (CC)
variable [CC]

/-- Without a premise about held tables: from any state in which the held lets are tables of the policy (`HeldAll.Inv`, true of the
    empty state, and kept when more lets are typed: `HeldAll.Inv.lets`). -/
theorem exact_held {ctx : Ctx} {m : LetMap} {P : String → Prop} {f : TF} (h : Total ctx m (fun _ g => HeldAll.Good P g) f) :
    Exact ctx m (HeldAll.Inv ctx m P) f := exact HeldAll.fine h

theorem inv_empty {ctx : Ctx} {m : LetMap} {P : String → Prop} : HeldAll.Inv ctx m P {} := fun _ h => nomatch h

/-- For every derivation of the rules, `aux` has a solution whose constraint is as `CC` wants it, and whose clauses `replay` gives back with the held lets made. -/
theorem solution {ctx : Ctx} {m : LetMap} {P : String → Prop} {f : TF} {d : Deriv} (h : Total ctx m (fun _ g => HeldAll.Good P g) f)
    (hd : By ctx m true f d) : ∃ sols st, aux ctx m .cau f {} = .ok (.possible sols, st) ∧
      ∃ cs c d', (cs, c, d') ∈ sols ∧ CC.C c ∧ er d' = d ∧ replay { ctx with held := st.held } m .cau f d' = some cs := by
  obtain ⟨v, st, h1, -, -, h2, h3⟩ := exact_held h true .cau (by first | exact .inl rfl | exact .inr rfl) {} inv_empty
  obtain ⟨cs, d', hi, he⟩ := h3 d hd
  have hi' := hi
  obtain ⟨sols, c, rfl, hm, hC⟩ := hi
  exact ⟨sols, st, h1, cs, c, d', hm, hC, he, (h2 cs d' hi'.triv).1 st.held (List.Subset.refl _)⟩
end AuxAll
