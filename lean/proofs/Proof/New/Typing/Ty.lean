/-
  **The paper's Figure 7 on the compiler's formulas.** The interface between B4 and C10.
  B4: a policy with a type by the paper gives `Ty` for `lf.formula` and for the lets. C10: `Ty` gives `By` (ByOf.lean).
-/
import Proof.New.Typing.KeepN
import Proof.New.Typing.AllExact
open Efc Efc.Enf
namespace GuardKeep

/-- What the names are. `G`: lets whose rows the tool has, and events. `C`, `S`: may be caused, suppressed (events and lets). -/
structure Caps where
  (G C S : String → Prop)

/-- `Ty K b u f D W`: `f` can be caused (`b = true`) or suppressed. For each clause there is an `i`: its trigger guards the variables of `D i`,
    and its effects use only variables of `W i`. `u`: every clause has no condition, and there is one. `N` (KeepN.lean): no `⊥` where the condition is wanted,
    no `⊤` where it is not, and no quantifier, aggregation, LET or type annotation. -/
inductive Ty (K : Caps) : Bool → Bool → TF → (Nat → TVar → Prop) → (Nat → TVar → Prop) → Prop
  | tt {W i} : Ty K true false (.mk .TT i) (fun _ _ => False) W
  | ff {W i} : Ty K false false (.mk .FF i) (fun _ _ => False) W
  | cau {e ts u i} : K.C e → Ty K true u (.mk (.pred e ts) i) (fun _ _ => False) (fun _ x => x ∈ Efc.Term.fvList ts)
  | sup {e ts i} : K.S e → Ty K false false (.mk (.pred e ts) i) (fun _ x => (ts.any (· == dummyVar x)) = true) (fun _ x => x ∈ Efc.Term.fvList ts)
  | neg {b u f D W i} : Ty K (!b) u f D W → Ty K b u (.mk (.neg f) i) D W
  | label {b u s f D W i} : Ty K b u f D W → Ty K b u (.mk (.label s f) i) D W
  | weaken {b f D D' W W'} {u : Bool} : Ty K b u f D W → (∀ i, ∃ j, (∀ x, D' j x → D i x) ∧ ∀ x, W i x → W' j x) → Ty K b u f D' W'
  | cond {b f D W} : Ty K b true f D W → Ty K b false f D W
  | andAll {fs u D W i} : fs ≠ [] → (∀ f ∈ fs, Ty K true u f D W) → Ty K true u (.mk (.and .N fs) i) D W
  | orAll {fs u D W i} : fs ≠ [] → (∀ f ∈ fs, Ty K false u f D W) → Ty K false u (.mk (.or .N fs) i) D W
  | orOne {fs f k D W i} : fs[k]? = some f → Ty K true false f D W → (∀ (j : Nat) (g : TF), j ≠ k → fs[j]? = some g → N false g) →
      Ty K true false (.mk (.or .N fs) i) (fun i x => D i x ∨ ∃ (j : Nat) (g : TF), j ≠ k ∧ fs[j]? = some g ∧ V K.G x false g) W
  | andOne {fs f k D W i} : fs[k]? = some f → Ty K false false f D W → (∀ (j : Nat) (g : TF), j ≠ k → fs[j]? = some g → N true g) →
      Ty K false false (.mk (.and .N fs) i) (fun i x => D i x ∨ ∃ (j : Nat) (g : TF), j ≠ k ∧ fs[j]? = some g ∧ V K.G x true g) W
  | impL {f g D W i} : Ty K false false f D W → N false g → Ty K true false (.mk (.imp .N f g) i) (fun i x => D i x ∨ V K.G x false g) W
  | impR {f g D W i} : Ty K true false g D W → N true f → Ty K true false (.mk (.imp .N f g) i) (fun i x => D i x ∨ V K.G x true f) W
  | impAll {f g u D W i} : Ty K true u f D W → Ty K false u g D W → Ty K false u (.mk (.imp .N f g) i) D W
  | exC {x u g g' D W i} : subst [(x, dummyForVar x)] g = .ok g' → Ty K true u g' D W → Ty K true u (.mk (.exists x g) i) D W
  | exS {x g D W i} : Ty K false false g D W → (∀ i y, W i y → D i y) → Ty K false false (.mk (.exists x g) i) D W
  | ev {I g D W i} : Ty K true true g D W → Ty K true false (.mk (.eventually I g) i) (fun _ _ => False) W
  | next {I g D W i} : (!Interval.isZero I && I.hasZero) = true → AuxAll.chainC I g = true → Ty K true true (Enf.lastNext g) D W →
      Ty K true false (.mk (.next I g) i) (fun _ _ => False) W

end GuardKeep
