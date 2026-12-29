/-
  **`Ty` with the clauses** (for B4, D4 and check 32): `TyD K b u f D W Δ`: as `Ty`, and `Δ` are the clauses of Figure 7 that the derivation chooses:
  each with its condition as one formula and its effect. The compiler splits the condition into guards and filter in its own way, so `Δ` does not
  say how. `ty_iff`: `Ty` is `TyD` for some `Δ`, so nothing is lost and what is proved of `Ty` stays.
-/
import Proof.New.Typing.Ty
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

inductive TyD (K : Caps) : Bool → Bool → TF → (Nat → TVar → Prop) → (Nat → TVar → Prop) → List DC → Prop
  | tt {W i} : TyD K true false (.mk .TT i) (fun _ _ => False) W []
  | ff {W i} : TyD K false false (.mk .FF i) (fun _ _ => False) W []
  | cau {e ts u i} : K.C e → TyD K true u (.mk (.pred e ts) i) (fun _ _ => False) (fun _ x => x ∈ Efc.Term.fvList ts) [⟨mkF .TT, ⟨false, false, e, ts⟩⟩]
  | sup {e ts i} : K.S e → TyD K false false (.mk (.pred e ts) i) (fun _ x => (ts.any (· == dummyVar x)) = true) (fun _ x => x ∈ Efc.Term.fvList ts)
      [⟨mkF (.pred e ts), ⟨true, false, e, ts⟩⟩]
  | neg {b u f D W i Δ} : TyD K (!b) u f D W Δ → TyD K b u (.mk (.neg f) i) D W Δ
  | label {b u s f D W i Δ} : TyD K b u f D W Δ → TyD K b u (.mk (.label s f) i) D W Δ
  | weaken {b f D D' W W' Δ} {u : Bool} : TyD K b u f D W Δ → (∀ i, ∃ j, (∀ x, D' j x → D i x) ∧ ∀ x, W i x → W' j x) → TyD K b u f D' W' Δ
  | cond {b f D W Δ} : TyD K b true f D W Δ → TyD K b false f D W Δ
  | andAll {fs u D W i} (Δ : TF → List DC) : fs ≠ [] → (∀ f ∈ fs, TyD K true u f D W (Δ f)) → TyD K true u (.mk (.and .N fs) i) D W (fs.flatMap Δ)
  | orAll {fs u D W i} (Δ : TF → List DC) : fs ≠ [] → (∀ f ∈ fs, TyD K false u f D W (Δ f)) → TyD K false u (.mk (.or .N fs) i) D W (fs.flatMap Δ)
  | orOne {fs f k D W i Δ} : fs[k]? = some f → TyD K true false f D W Δ → (∀ (j : Nat) (g : TF), j ≠ k → fs[j]? = some g → N false g) →
      TyD K true false (.mk (.or .N fs) i) (fun i x => D i x ∨ ∃ (j : Nat) (g : TF), j ≠ k ∧ fs[j]? = some g ∧ V K.G x false g) W
        (Δ.map (DC.and ((without fs k).map negF)))
  | andOne {fs f k D W i Δ} : fs[k]? = some f → TyD K false false f D W Δ → (∀ (j : Nat) (g : TF), j ≠ k → fs[j]? = some g → N true g) →
      TyD K false false (.mk (.and .N fs) i) (fun i x => D i x ∨ ∃ (j : Nat) (g : TF), j ≠ k ∧ fs[j]? = some g ∧ V K.G x true g) W
        (Δ.map (DC.and (without fs k)))
  | impL {f g D W i Δ} : TyD K false false f D W Δ → N false g →
      TyD K true false (.mk (.imp .N f g) i) (fun i x => D i x ∨ V K.G x false g) W (Δ.map (DC.and [negF g]))
  | impR {f g D W i Δ} : TyD K true false g D W Δ → N true f →
      TyD K true false (.mk (.imp .N f g) i) (fun i x => D i x ∨ V K.G x true f) W (Δ.map (DC.and [f]))
  | impAll {f g u D W i Δ Δ'} : TyD K true u f D W Δ → TyD K false u g D W Δ' → TyD K false u (.mk (.imp .N f g) i) D W (Δ ++ Δ')
  | exC {x u g g' D W i Δ} : subst [(x, dummyForVar x)] g = .ok g' → TyD K true u g' D W Δ → TyD K true u (.mk (.exists x g) i) D W Δ
  | exS {x g D W i Δ} : TyD K false false g D W Δ → (∀ i y, W i y → D i y) → TyD K false false (.mk (.exists x g) i) D W Δ
  | ev {I g D W i Δ} : TyD K true true g D W Δ → TyD K true false (.mk (.eventually I g) i) (fun _ _ => False) W (Δ.map DC.put)
  | next {I g D W i Δ} : (!Interval.isZero I && I.hasZero) = true → AuxAll.chainC I g = true → TyD K true true (Enf.lastNext g) D W Δ →
      TyD K true false (.mk (.next I g) i) (fun _ _ => False) W (Δ.map DC.put)

theorem TyD.ty {K b u f D W Δ} (h : TyD K b u f D W Δ) : Ty K b u f D W := by
  induction h with
  | tt => exact .tt
  | ff => exact .ff
  | cau h => exact .cau h
  | sup h => exact .sup h
  | neg _ ih => exact .neg ih
  | label _ ih => exact .label ih
  | weaken _ a ih => exact .weaken ih a
  | cond _ ih => exact .cond ih
  | andAll _ a _ ih => exact .andAll a ih
  | orAll _ a _ ih => exact .orAll a ih
  | orOne a _ b ih => exact .orOne a ih b
  | andOne a _ b ih => exact .andOne a ih b
  | impL _ a ih => exact .impL ih a
  | impR _ a ih => exact .impR ih a
  | impAll _ _ ih ih' => exact .impAll ih ih'
  | exC a _ ih => exact .exC a ih
  | exS _ a ih => exact .exS ih a
  | ev _ ih => exact .ev ih
  | next a b _ ih => exact .next a b ih

theorem Ty.tyD {K b u f D W} (h : Ty K b u f D W) : ∃ Δ, TyD K b u f D W Δ := by
  classical
  have pick : ∀ {fs : List TF} {b u D W}, (∀ f ∈ fs, ∃ Δ, TyD K b u f D W Δ) → ∃ Δ : TF → List DC, ∀ f ∈ fs, TyD K b u f D W (Δ f) := by
    intro fs b u D W h
    refine ⟨fun f => if h' : ∃ Δ, TyD K b u f D W Δ then h'.choose else [], fun f hf => ?_⟩
    dsimp only; rw [dif_pos (h f hf)]; exact (h f hf).choose_spec
  induction h with
  | tt => exact ⟨_, .tt⟩
  | ff => exact ⟨_, .ff⟩
  | cau h => exact ⟨_, .cau h⟩
  | sup h => exact ⟨_, .sup h⟩
  | neg _ ih => exact ih.imp fun _ => .neg
  | label _ ih => exact ih.imp fun _ => .label
  | weaken _ a ih => exact ih.imp fun _ h => .weaken h a
  | cond _ ih => exact ih.imp fun _ => .cond
  | andAll a _ ih => obtain ⟨Δ, h⟩ := pick ih; exact ⟨_, .andAll Δ a h⟩
  | orAll a _ ih => obtain ⟨Δ, h⟩ := pick ih; exact ⟨_, .orAll Δ a h⟩
  | orOne a _ b ih => obtain ⟨Δ, h⟩ := ih; exact ⟨_, .orOne a h b⟩
  | andOne a _ b ih => obtain ⟨Δ, h⟩ := ih; exact ⟨_, .andOne a h b⟩
  | impL _ a ih => obtain ⟨Δ, h⟩ := ih; exact ⟨_, .impL h a⟩
  | impR _ a ih => obtain ⟨Δ, h⟩ := ih; exact ⟨_, .impR h a⟩
  | impAll _ _ ih ih' => obtain ⟨Δ, h⟩ := ih; obtain ⟨Δ', h'⟩ := ih'; exact ⟨_, .impAll h h'⟩
  | exC a _ ih => obtain ⟨Δ, h⟩ := ih; exact ⟨_, .exC a h⟩
  | exS _ a ih => obtain ⟨Δ, h⟩ := ih; exact ⟨_, .exS h a⟩
  | ev _ ih => obtain ⟨Δ, h⟩ := ih; exact ⟨_, .ev h⟩
  | next a b _ ih => obtain ⟨Δ, h⟩ := ih; exact ⟨_, .next a b h⟩

theorem ty_iff {K b u f D W} : Ty K b u f D W ↔ ∃ Δ, TyD K b u f D W Δ := ⟨Ty.tyD, fun ⟨_, h⟩ => h.ty⟩
end GuardKeep
