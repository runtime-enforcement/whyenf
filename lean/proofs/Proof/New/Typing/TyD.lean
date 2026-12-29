/-
  **The spec's types on the compiler's formulas** (`TyD`), with the clauses `Δ` that the derivation chooses: each with its condition as one formula, and its
  effect. The compiler splits the condition into guards and filter in its own way, so `Δ` does not say how.
-/
import Proof.New.Typing.Ty
import Proof.New.Typing.Clause
open Efc Efc.Enf
namespace GuardKeep

/-- An effect: suppress (`sup`) or cause `e(ts)`; `later`: a causation that EVENTUALLY or NEXT puts off. -/
structure Eff where
  (sup later : Bool)
  e : String
  ts : List TT

/-- A clause: when `cond` holds, `eff`. -/
structure DC where
  cond : TF
  eff : Eff

/-- `fs` without the formula at `k`. -/
def without (fs : List TF) (k : Nat) : List TF := fs.eraseIdx k
/-- The condition, and `gs`. -/
def DC.and (gs : List TF) (c : DC) : DC := { c with cond := mkF (.and .N (c.cond :: gs)) }
/-- The effect put off; the condition is `⊤` (rule `ev`, `next`: the clauses have none). -/
def DC.put (c : DC) : DC := { cond := mkF .TT, eff := { c.eff with later := true } }

/-- `TyD K b u f D W Δ`: `f` can be made true (`b = true`) or false, by clauses `Δ` of the kind `u`. For each clause there is an `i`: its trigger guards the variables
    of `D i`, and its effects use only variables of `W i`. `N` (KeepN.lean): no `⊥` where the condition is wanted, no `⊤` where it is not, and no quantifier,
    aggregation, LET or type annotation. -/
inductive TyD (K : Caps) : Bool → Kind → TF → (Nat → TVar → Prop) → (Nat → TVar → Prop) → List DC → Prop
  | tt {W i} : TyD K true .free (.mk .TT i) (fun _ _ => False) W []
  | ff {W i} : TyD K false .free (.mk .FF i) (fun _ _ => False) W []
  | cau {e ts i} : K.C e → TyD K true .act (.mk (.pred e ts) i) (fun _ _ => False) (fun _ x => x ∈ Efc.Term.fvList ts) [⟨mkF .TT, ⟨false, false, e, ts⟩⟩]
  | sup {e ts i} : K.S e → TyD K false .any (.mk (.pred e ts) i) (fun _ x => (ts.any (· == dummyVar x)) = true) (fun _ x => x ∈ Efc.Term.fvList ts)
      [⟨mkF (.pred e ts), ⟨true, false, e, ts⟩⟩]
  | supE {e ts i} : K.S e → K.E e → TyD K false .nxt (.mk (.pred e ts) i) (fun _ x => (ts.any (· == dummyVar x)) = true) (fun _ x => x ∈ Efc.Term.fvList ts)
      [⟨mkF (.pred e ts), ⟨true, false, e, ts⟩⟩]
  | neg {b u f D W i Δ} : TyD K (!b) u f D W Δ → TyD K b u (.mk (.neg f) i) D W Δ
  | label {b u s f D W i Δ} : TyD K b u f D W Δ → TyD K b u (.mk (.label s f) i) D W Δ
  | weaken {b f D D' W W' Δ} {u : Kind} : TyD K b u f D W Δ → (∀ i, ∃ j, (∀ x, D' j x → D i x) ∧ ∀ x, W i x → W' j x) → TyD K b u f D' W' Δ
  | cond {b f D W Δ} {u u' : Kind} : TyD K b u' f D W Δ → u.Le u' → TyD K b u f D W Δ
  | andAll {fs u D W i} (Δ : TF → List DC) : fs ≠ [] → (∀ f ∈ fs, TyD K true u f D W (Δ f)) → TyD K true u (.mk (.and .N fs) i) D W (fs.flatMap Δ)
  | orAll {fs u D W i} (Δ : TF → List DC) : fs ≠ [] → (∀ f ∈ fs, TyD K false u f D W (Δ f)) → TyD K false u (.mk (.or .N fs) i) D W (fs.flatMap Δ)
  | orOne {fs f k D W i Δ} : fs[k]? = some f → TyD K true .any f D W Δ → (∀ (j : Nat) (g : TF), j ≠ k → fs[j]? = some g → N false g) →
      TyD K true .any (.mk (.or .N fs) i) (fun i x => D i x ∨ ∃ (j : Nat) (g : TF), j ≠ k ∧ fs[j]? = some g ∧ V K.G x false g) W
        (Δ.map (DC.and ((without fs k).map negF)))
  | andOne {fs f k D W i Δ} : fs[k]? = some f → TyD K false .any f D W Δ → (∀ (j : Nat) (g : TF), j ≠ k → fs[j]? = some g → N true g) →
      TyD K false .any (.mk (.and .N fs) i) (fun i x => D i x ∨ ∃ (j : Nat) (g : TF), j ≠ k ∧ fs[j]? = some g ∧ V K.G x true g) W
        (Δ.map (DC.and (without fs k)))
  | impL {f g D W i Δ} : TyD K false .any f D W Δ → N false g →
      TyD K true .any (.mk (.imp .N f g) i) (fun i x => D i x ∨ V K.G x false g) W (Δ.map (DC.and [negF g]))
  | impR {f g D W i Δ} : TyD K true .any g D W Δ → N true f →
      TyD K true .any (.mk (.imp .N f g) i) (fun i x => D i x ∨ V K.G x true f) W (Δ.map (DC.and [f]))
  | impAll {f g u D W i Δ Δ'} : TyD K true u f D W Δ → TyD K false u g D W Δ' → TyD K false u (.mk (.imp .N f g) i) D W (Δ ++ Δ')
  | exC {x u g g' D W i Δ} : subst [(x, dummyForVar x)] g = .ok g' → TyD K true u g' D W Δ → TyD K true u (.mk (.exists x g) i) D W Δ
  | exS {x g D W i Δ} : TyD K false .any g D W Δ → (∀ i y, W i y → D i y) → TyD K false .any (.mk (.exists x g) i) D W Δ
  | ev {I g u D W i Δ} : TyD K true u g D W Δ → (u = .act ∨ u = .free ∧ I.hasZero = true) →
      TyD K true .any (.mk (.eventually I g) i) (fun _ _ => False) W (Δ.map DC.put)
  | alw {I g u D W i Δ} : TyD K false u g D W Δ → (u = .act ∨ u = .free ∧ I.hasZero = true) →
      TyD K false .any (.mk (.always I g) i) (fun _ _ => False) W (Δ.map DC.put)
  | next {I g D W i Δ} : (!Interval.isZero I && I.hasZero) = true → AuxAll.chainC I g = true → TyD K true .nxt (Enf.lastNext g) D W Δ →
      TyD K true .any (.mk (.next I g) i) (fun _ _ => False) W (Δ.map DC.put)
  | nextS {I g D W i Δ} : (!Interval.isZero I && I.hasZero) = true → AuxAll.chainS I g = true → TyD K false .nxt (Enf.lastNext g) D W Δ →
      TyD K false .any (.mk (.next I g) i) (fun _ _ => False) W (Δ.map DC.put)
  /-- `TRUE UNTIL h` is `EVENTUALLY h`. -/
  | untilEv {I g h u D W i Δ} : g.form = .TT → TyD K true u (.mk (.eventually I h) i) D W Δ → TyD K true u (.mk (.until .N I g h) i) D W Δ
  | untilNow {I g h u D W i Δ} : g.form ≠ .TT → I.hasZero = true → TyD K true u h D W Δ → TyD K true u (.mk (.until .N I g h) i) D W Δ
  | untilBoth {I g h u D W i Δ} : I.hasZero = true → TyD K false u (.mk (.or .N [g, h]) i) D W Δ → TyD K false u (.mk (.until .N I g h) i) D W Δ
  | untilLeft {I g h u D W i Δ} : I.hasZero = false → TyD K false u g D W Δ → TyD K false u (.mk (.until .N I g h) i) D W Δ
end GuardKeep
