/-
  **From the spec's conditions on a LET to the compiler's** (`letD_of`): what `LetOk` (Accepts.lean) asks of a LET gives `LetOkD` (TypeLet.lean).
  `NormB` is what is still to be shown of the bodies that the front end makes.
-/
import Proof.New.Typing.TyOf
import Proof.New.Typing.TypeLet
import Proof.Compiler.PastOnly
import Proof.New.Mean
set_option linter.unusedVariables false
set_option autoImplicit false
open Efc Efc.Enf
open EnfflashVerified (MFOTL)
open EnfflashVerified.Accept
open EnfflashVerified.Front (mem_setOfList mem_setUnion)
namespace GuardKeep

/-! ## Free variables -/

mutual
theorem vars_of : ∀ (t : EnfflashVerified.Term) {x}, x ∈ varsOf t → x ∈ t.vars (EnfflashVerified.Meaning.voc ⟨fun _ _ => .Bool false, fun _ _ _ => ∅⟩)
  | .var y, x, h => by
    have e : x = y := by simpa [varsOf] using h
    exact (Set.ext_iff.1 (EnfflashVerified.vars_var (V := EnfflashVerified.Meaning.voc ⟨fun _ _ => .Bool false, fun _ _ _ => ∅⟩) (x := y)) x).2 e
  | .const _, x, h => by simp [varsOf] at h
  | .app f ts, x, h => by
    simp only [varsOf] at h
    obtain ⟨t, h1, h2⟩ := varss_of ts h
    exact (Set.ext_iff.1 (EnfflashVerified.vars_app (V := EnfflashVerified.Meaning.voc ⟨fun _ _ => .Bool false, fun _ _ _ => ∅⟩) (f := f) (ts := ts)) x).2 ⟨t, h1, h2⟩
theorem varss_of : ∀ (ts : List EnfflashVerified.Term) {x}, x ∈ varsOfs ts → ∃ t ∈ ts, x ∈ t.vars (EnfflashVerified.Meaning.voc ⟨fun _ _ => .Bool false, fun _ _ _ => ∅⟩)
  | [], x, h => by simp [varsOfs] at h
  | t :: ts, x, h => by
    simp only [varsOfs, List.mem_append] at h
    rcases h with h | h
    · exact ⟨t, .head _, vars_of t h⟩
    · obtain ⟨u, h1, h2⟩ := varss_of ts h; exact ⟨u, .tail _ h1, h2⟩
end

theorem fv_bigAnd {x : String} : ∀ {φs : List MFOTL} {φ}, φ ∈ φs → x ∈ MFOTL.fv φ → x ∈ MFOTL.fv (bigAnd φs)
  | [φ], _, h, hx => by rw [List.mem_singleton.1 h] at hx; exact hx
  | φ :: ψ :: φs, χ, h, hx => by
    rcases List.mem_cons.1 h with rfl | h
    · exact Or.inl hx
    · exact Or.inr (fv_bigAnd h hx)
theorem fv_disj {x : String} : ∀ {φs : List MFOTL} {φ}, φ ∈ φs → x ∈ MFOTL.fv φ → x ∈ MFOTL.fv (Pol.disj φs)
  | [φ], _, h, hx => by rw [List.mem_singleton.1 h] at hx; exact hx
  | φ :: ψ :: φs, χ, h, hx => by
    rcases List.mem_cons.1 h with rfl | h
    · exact Or.inl hx
    · exact Or.inr (fv_disj h hx)

mutual
/-- The free variables of the compiler's formula are free in the spec's. `ho`: each name has one type. -/
theorem fv_tr : ∀ (f : TF) {φ : MFOTL}, Tr f φ → (∀ y ∈ F.allVars f, ∀ z ∈ F.allVars f, y.1 = z.1 → y = z) → ∀ x ∈ Efc.fv f, x.1 ∈ MFOTL.fv φ
  | .mk f u, φ, h, ho, x, hx => by
    rw [fv] at hx
    rw [F.allVars] at ho
    cases f with
    | TT | FF => simp [fvForm] at hx
    | eqConst t d =>
      cases h with
      | eqConst h1 h2 => rw [fvForm, mem_setOfList] at hx; exact vars_of _ (tm_vars t h1 x hx).1
    | pred e ts =>
      cases h with
      | pred h1 => rw [fvForm, mem_setOfList] at hx; exact varss_of _ (tms_vars ts h1 x hx).1
    | flet e ty ps f g =>
      cases h with
      | flet h1 h2 =>
        rw [fvForm] at hx
        simp only [Form.allVars, List.mem_append] at ho
        exact fv_tr g h2 (fun y hy z hz => ho y (.inr hy) z (.inr hz)) x hx
    | agg s op t ys f =>
      cases h with
      | agg h1 h2 =>
        rw [fvForm, mem_setOfList] at hx
        rcases List.mem_cons.1 hx with rfl | hx
        · exact Or.inr (show x.1 ∈ [x.1] from .head _)
        · exact Or.inl (List.mem_map_of_mem (f := (·.1)) hx)
    | top ss op ts ys f =>
      cases h with
      | top h1 h2 =>
        rw [fvForm, mem_setOfList] at hx
        rcases List.mem_append.1 hx with hx | hx
        · exact Or.inr (List.mem_map_of_mem (f := (·.1)) hx)
        · exact Or.inl (List.mem_map_of_mem (f := (·.1)) hx)
    | neg f => cases h with | neg h => rw [fvForm] at hx; exact fv_tr f h ho x hx
    | label _ f => cases h with | label h => rw [fvForm] at hx; exact fv_tr f h ho x hx
    | prev _ f => cases h with | prev _ h => rw [fvForm] at hx; exact fv_tr f h ho x hx
    | next _ f => cases h with | next _ h => rw [fvForm] at hx; exact fv_tr f h ho x hx
    | once _ f => cases h with | once _ h => rw [fvForm] at hx; exact Or.inr (fv_tr f h ho x hx)
    | eventually _ f => cases h with | eventually _ h => rw [fvForm] at hx; exact Or.inr (fv_tr f h ho x hx)
    | historically _ f => cases h with | historically _ h => rw [fvForm] at hx; exact Or.inr (fv_tr f h ho x hx)
    | always _ f => cases h with | always _ h => rw [fvForm] at hx; exact Or.inr (fv_tr f h ho x hx)
    | and _ fs =>
      cases h with
      | and h =>
        rw [fvForm, mem_setOfList] at hx
        obtain ⟨φ, h1, h2⟩ := fvs_tr fs h ho x hx; exact fv_bigAnd h1 h2
    | or _ fs =>
      cases h with
      | or h =>
        rw [fvForm, mem_setOfList] at hx
        obtain ⟨φ, h1, h2⟩ := fvs_tr fs h ho x hx; exact fv_disj h1 h2
    | imp _ f g =>
      cases h with
      | imp h1 h2 =>
        rw [fvForm, mem_setUnion] at hx
        simp only [Form.allVars, List.mem_append] at ho
        exact hx.imp (fv_tr f h1 (fun y hy z hz => ho y (.inl hy) z (.inl hz)) x) (fv_tr g h2 (fun y hy z hz => ho y (.inr hy) z (.inr hz)) x)
    | since _ _ f g =>
      cases h with
      | since _ h1 h2 =>
        rw [fvForm, mem_setUnion] at hx
        simp only [Form.allVars, List.mem_append] at ho
        exact hx.imp (fv_tr f h1 (fun y hy z hz => ho y (.inl hy) z (.inl hz)) x) (fv_tr g h2 (fun y hy z hz => ho y (.inr hy) z (.inr hz)) x)
    | «until» _ _ f g =>
      cases h with
      | «until» _ h1 h2 =>
        rw [fvForm, mem_setUnion] at hx
        simp only [Form.allVars, List.mem_append] at ho
        exact hx.imp (fv_tr f h1 (fun y hy z hz => ho y (.inl hy) z (.inl hz)) x) (fv_tr g h2 (fun y hy z hz => ho y (.inr hy) z (.inr hz)) x)
    | «exists» y f =>
      cases h with
      | «exists» h =>
        rw [fvForm, List.mem_filter] at hx
        simp only [Form.allVars] at ho
        refine ⟨fv_tr f h (fun a ha b hb => ho a (.tail _ ha) b (.tail _ hb)) x hx.1, fun e => ?_⟩
        have := ho x (.tail _ (EnfflashVerified.Front.fv_allVars f x hx.1)) y (.head _) e
        simp [this] at hx
    | «forall» y f =>
      cases h with
      | «forall» h =>
        rw [fvForm, List.mem_filter] at hx
        simp only [Form.allVars] at ho
        refine ⟨fv_tr f h (fun a ha b hb => ho a (.tail _ ha) b (.tail _ hb)) x hx.1, fun e => ?_⟩
        have := ho x (.tail _ (EnfflashVerified.Front.fv_allVars f x hx.1)) y (.head _) e
        simp [this] at hx
    | pred' | flet' | type => cases h
theorem fvs_tr : ∀ (fs : List TF) {φs : List MFOTL}, TrL fs φs → (∀ y ∈ F.allVarsL fs, ∀ z ∈ F.allVarsL fs, y.1 = z.1 → y = z) →
    ∀ x ∈ Efc.fvs fs, ∃ φ ∈ φs, x.1 ∈ MFOTL.fv φ
  | [], _, _, _, x, hx => by simp [fvs] at hx
  | f :: fs, _, .cons (φ := φ) h h', ho, x, hx => by
    rw [fvs, List.mem_append] at hx
    simp only [F.allVarsL, List.mem_append] at ho
    rcases hx with hx | hx
    · exact ⟨φ, .head _, fv_tr f h (fun y hy z hz => ho y (.inl hy) z (.inl hz)) x hx⟩
    · obtain ⟨ψ, h1, h2⟩ := fvs_tr fs h' (fun y hy z hz => ho y (.inr hy) z (.inr hz)) x hx; exact ⟨ψ, .tail _ h1, h2⟩
end

/-! ## Guards -/

/-- Figure 4 gives a value to each variable of `X`. -/
theorem ext_all {m p X φ π ψ} (h : Extract m p X φ π ψ) : ∀ x ∈ X, Grd m x p φ := by
  induction h with
  | None => exact fun _ h => h.elim
  | Vac => exact fun _ _ => .Vac
  | Pred X e ts he ha => exact fun x hx => .Pred he (ha x hx)
  | Eq X x c hs => intro y hy; obtain rfl := hs hy; exact .Eq
  | And_pos _ _ hs ih ih' => exact fun x hx => (hs hx).elim (fun h => .And_pos_L (ih x h)) fun h => .And_pos_R (ih' x h)
  | And_neg _ _ ih ih' => exact fun x hx => .And_neg (ih x hx) (ih' x hx)
  | Neg _ ih => exact fun x hx => .Neg (ih x hx)

/-! ## The quantifiers on top -/

/-- No label, and no conjunction or disjunction of one formula. -/
def NoWrap (g : TF) : Prop := (∀ l h, g.form ≠ .label l h) ∧ ∀ s fs, g.form = .and s fs ∨ g.form = .or s fs → 2 ≤ fs.length

theorem two_and {φs : List MFOTL} (h : 2 ≤ φs.length) : ∃ a b, bigAnd φs = Lang.Formula.and a b := by
  match φs, h with | φ :: ψ :: φs, _ => exact ⟨_, _, rfl⟩
theorem two_or {φs : List MFOTL} (h : 2 ≤ φs.length) : ∃ a, Pol.disj φs = Lang.Formula.neg a := by
  match φs, h with | φ :: ψ :: φs, _ => exact ⟨_, rfl⟩

/-- What the formula is in the words of the spec, as far as LETs go by it. -/
theorem kind_tr {g : TF} {χ : MFOTL} (h : Tr g χ) (hw : NoWrap g) (he : ∀ x h, g.form ≠ .exists x h) : (∀ x ψ, χ ≠ Lang.Formula.ex x ψ) ∧
    (Temporal χ → (∃ s I f g', g.form = .since s I f g') ∨ (∃ I f, g.form = .once I f) ∨ (∃ I f, g.form = .prev I f) ∨ (∃ y op t gs f, g.form = .agg y op t gs f) ∨
      ∃ ys op ts gs f, g.form = .top ys op ts gs f) := by
  obtain ⟨f, i⟩ := g
  cases h with
  | and h =>
    obtain ⟨a, b, e⟩ := two_and (by rw [trL_len h]; exact hw.2 _ _ (.inl rfl)); rw [e]
    exact ⟨fun _ _ h => (nomatch h), fun h => h.elim⟩
  | or h =>
    obtain ⟨a, e⟩ := two_or (by rw [trL_len h]; exact hw.2 _ _ (.inr rfl)); rw [e]
    exact ⟨fun _ _ h => (nomatch h), fun h => h.elim⟩
  | label => exact absurd rfl (hw.1 _ _)
  | «exists» => exact absurd rfl (he _ _)
  | since => exact ⟨fun _ _ h => (nomatch h), fun _ => .inl ⟨_, _, _, _, rfl⟩⟩
  | once => exact ⟨fun _ _ h => (nomatch h), fun _ => .inr (.inl ⟨_, _, rfl⟩)⟩
  | prev => exact ⟨fun _ _ h => (nomatch h), fun _ => .inr (.inr (.inl ⟨_, _, rfl⟩))⟩
  | agg => exact ⟨fun _ _ h => (nomatch h), fun _ => .inr (.inr (.inr (.inl ⟨_, _, _, _, _, rfl⟩)))⟩
  | top => exact ⟨fun _ _ h => (nomatch h), fun _ => .inr (.inr (.inr (.inr ⟨_, _, _, _, _, rfl⟩)))⟩
  | _ => exact ⟨fun _ _ h => (nomatch h), fun h => h.elim⟩

theorem tmp {f : Form TVar Unit} {i} {χ : MFOTL} (h : Tr (.mk f i) χ) (hf : (∃ s I a b, f = .since s I a b) ∨ (∃ I a, f = .once I a) ∨ (∃ I a, f = .prev I a) ∨
    (∃ y op t gs a, f = .agg y op t gs a) ∨ ∃ ys op ts gs a, f = .top ys op ts gs a) : Temporal χ := by
  rcases hf with ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ <;> cases h <;> trivial

theorem strip_ne {φ : MFOTL} (h : ∀ x ψ, φ ≠ Lang.Formula.ex x ψ) : EnfflashVerified.Accept.stripExists φ = φ := by
  cases φ with
  | ex x ψ => exact absurd rfl (h x ψ)
  | _ => rfl

/-- The two `stripExists` agree. -/
theorem strip_tr : ∀ (f : TF) {φ : MFOTL}, Tr f φ → NoWrap (Enf.stripExists f) →
    Tr (Enf.stripExists f) (EnfflashVerified.Accept.stripExists φ) ∧ (∀ x h, (Enf.stripExists f).form ≠ .exists x h) ∧
      (∀ x ∈ F.allVars (Enf.stripExists f), x ∈ F.allVars f) ∧ ∀ x ∈ Efc.fv (Enf.stripExists f), x ∈ Efc.fv f ∨ x.1 ∈ stripVars φ
  | .mk f i, φ, h, hw => by
    by_cases he : ∃ x g, f = .exists x g
    · obtain ⟨x, g, rfl⟩ := he
      rw [EnfflashVerified.stripExists_ex] at hw ⊢
      cases h with
      | «exists» h =>
        obtain ⟨h1, h2, h3, h4⟩ := strip_tr g h hw
        refine ⟨h1, h2, fun y hy => ?_, fun y hy => ?_⟩
        · rw [F.allVars, Form.allVars]; exact .tail _ (h3 y hy)
        · rcases h4 y hy with h | h
          · by_cases e : y.1 = x.1
            · exact .inr (by rw [e]; exact .head _)
            · exact .inl (by rw [fv, fvForm, List.mem_filter]; exact ⟨h, by simpa [VarLike.ident] using e⟩)
          · exact .inr (.tail _ h)
    · push_neg at he
      rw [(EnfflashVerified.stripExists_other f i he).1] at hw ⊢
      have := kind_tr h hw fun x h => he x h
      rw [strip_ne this.1]
      exact ⟨h, fun x h => he x h, fun _ h => h, fun _ h => .inl h⟩

/-! ## The LET -/

section
variable (val : String → EnfflashVerified.Const) (A : String → Prop) (X : TVar → Prop)
/-- **The normal form of a LET's body.** -/
def NormB (body : TF) : Prop :=
  NoWrap (Enf.stripExists body) ∧ match (Enf.stripExists body).form with
  | .since _ _ f g => Enf.stripExists body = body ∧ N false f ∧ N true g ∧ Ok val A X false f ∧ Ok val A X true g ∧ Ok val A X false g
  | .once _ f => Enf.stripExists body = body ∧ N true f ∧ Ok val A X true f
  | .prev _ f => Enf.stripExists body = body ∧ N true f
  | .agg _ _ _ _ f | .top _ _ _ _ f => N true f
  | _ => N true (Enf.stripExists body) ∧ Ok val A X true body ∧ Ok val A X false body
end

variable {sg : EnfflashVerified.Sig} {val : String → EnfflashVerified.Const} {Γ : EnfflashVerified.Accept.Ctx} {A : String → Prop} {X : TVar → Prop} {K : Caps}

/-- **From the spec's LET to the compiler's.** `cG`, `cC`, `cS`: its rows are read, it is caused, suppressed. -/
theorem letD_of (hG : ∀ e, e ∈ rows sg Γ → K.G e) (hC : ∀ e, e ∈ Cau sg ∨ .C ∈ Γ e → K.C e) (hS : ∀ e, e ∈ Sup sg ∨ .S ∈ Γ e → K.S e) (hE : ∀ e, e ∈ Sup sg → K.E e)
    (huq : ∀ x y, X x → X y → x.1 = y.1 → x = y) {args : List TVar} {body : TF} {d : EnfflashVerified.Accept.Let} (ht : Tr body d.φ) (ha : d.xs = args.map (·.1))
    (hp : ∀ x, x ∈ d.xs ↔ x ∈ d.φ.fv) (hX : ∀ y ∈ F.allVars body, X y) (hX' : ∀ a ∈ args, X a) (nb : NormB val A X body) {cG cC cS : Prop}
    (hg : cG ∨ cC ∨ cS ∨ Temporal (EnfflashVerified.Accept.stripExists d.φ) → (∃ π, LetGuards sg Γ d π) ∧
      ∀ I φl φr, EnfflashVerified.Accept.stripExists d.φ = .since I φl φr → ∀ x ∈ d.xs, Grd (rows sg Γ) x .neg φl)
    (hb : ¬ Temporal (EnfflashVerified.Accept.stripExists d.φ) → ∀ y ∈ stripVars d.φ, y ∉ d.xs → Grd (rows sg Γ) y .pos (EnfflashVerified.Accept.stripExists d.φ))
    {Δc Δs : List SC} (hc : cC → ∃ φ, target d.φ .C = some φ ∧ Typ sg val Γ .C φ Δc) (hs : cS → ∃ φ, target d.φ .S = some φ ∧ Typ sg val Γ .S φ Δs) :
    ∃ ΔC ΔS, LetOkD K cG cC cS args body ΔC ΔS ∧ (cC → EffsR sg Γ ΔC Δc) ∧ (cS → EffsR sg Γ ΔS Δs) := by
  have T : ∀ {b : Bool} {f : TF} {φ Δ}, Ok val A X b f → Tr f φ → Typ sg val Γ (md b) φ Δ → ∃ Δd, (∃ D W, TyD K b .any f D W Δd) ∧ EffsR sg Γ Δd Δ := fun ho ht h => by
    obtain ⟨Δd, h1, h2⟩ := (tyD_of hG hC hS hE huq ho ht h).2 .any trivial (.inl rfl)
    exact ⟨Δd, ⟨_, _, h1⟩, h2⟩
  have opt : ∀ {c : Prop} {P : List DC → Prop}, (c → ∃ Δ, P Δ) → ∃ Δ, c → P Δ := fun {c P} h => by
    by_cases hc : c
    · obtain ⟨Δ, h⟩ := h hc; exact ⟨Δ, fun _ => h⟩
    · exact ⟨[], fun h => absurd h hc⟩
  obtain ⟨nw, nb⟩ := nb
  obtain ⟨t1, t2, t3, t4⟩ := strip_tr body ht nw
  have k := kind_tr t1 nw t2
  have hXs : ∀ y ∈ F.allVars (Enf.stripExists body), X y := fun y hy => hX y (t3 y hy)
  have V' : ∀ {p : Bool} {f : TF} {φ} {x : TVar}, (∀ y ∈ F.allVars f, X y) → X x → Tr f φ → Grd (rows sg Γ) x.1 (pol p) φ → V K.G x p f := fun {p f φ x} h hx ht hg =>
    v_of_grd (G := K.G) p ht (fun y hy e => huq y x (h y hy) hx e) (grd_sub hG hg)
  have hfv : ∀ x ∈ Efc.fv body, x.1 ∈ d.xs := fun x hx => (hp _).2 (fv_tr body ht (fun y hy z hz => huq y z (hX y hy) (hX z hz)) x hx)
  generalize eg : Enf.stripExists body = g at *
  obtain ⟨form, i⟩ := g
  have ef : (Enf.stripExists body).form = form := by rw [eg]; rfl
  unfold LetOkD
  simp only [eg, F.form] at nb ⊢
  by_cases tm : Temporal (EnfflashVerified.Accept.stripExists d.φ)
  · obtain ⟨⟨π, ψ, hx⟩, hl⟩ := hg (.inr (.inr (.inr tm)))
    have hx := ext_all hx
    rw [F.allVars] at hXs
    rcases k.2 tm with ⟨s, I, f, g, e⟩ | ⟨I, f, e⟩ | ⟨I, f, e⟩ | ⟨y, op, t, gs, f, e⟩ | ⟨ys, op, ts, gs, f, e⟩ <;> simp only [F.form] at e <;> subst e <;> dsimp only at nb ⊢
    · obtain ⟨ns, n1, n2, o1, o2, o3⟩ := nb
      simp only [Form.allVars, List.mem_append] at hXs
      generalize es : EnfflashVerified.Accept.stripExists d.φ = χ at *
      cases t1 with
      | @since _ _ J _ _ a b _ hI ha' hb' =>
        have hx : ∀ x ∈ d.xs, Grd (rows sg Γ) x .pos b := by simpa only [needed, hat, es, Set.mem_setOf_eq] using hx
        have fvs : ∀ x : TVar, x ∈ fv f ∨ x ∈ fv g → x.1 ∈ d.xs := fun x h => hfv x (by rw [← ns, fv, fvForm, mem_setUnion]; exact h)
        have hXx : ∀ x : TVar, x ∈ fv f ∨ x ∈ fv g → X x := fun x h =>
          hXs x (h.imp (EnfflashVerified.Front.fv_allVars f x) (EnfflashVerified.Front.fv_allVars g x))
        obtain ⟨ΔC, h1⟩ := opt (P := fun Δ => I.hasZero = true ∧ (∃ D W, TyD K true .any g D W Δ) ∧ EffsR sg Γ Δ Δc) fun h => by
          obtain ⟨φ, h1, h2⟩ := hc h
          simp only [target, es] at h1
          split at h1
          · cases h1
            obtain ⟨Δd, h3, h4⟩ := T (b := true) o2 hb' h2
            exact ⟨Δd, ival_zero hI ‹_›, h3, h4⟩
          · cases h1
        obtain ⟨ΔS, h2⟩ := opt (P := fun Δ => (∃ Δ1 Δ2, Δ = Δ1 ++ Δ2 ∧ (∃ D W, TyD K false .any f D W Δ1) ∧ (I.hasZero = true → ∃ D W, TyD K false .any g D W Δ2) ∧
            (I.hasZero = false → Δ2 = [])) ∧ EffsR sg Γ Δ Δs) fun h => by
          obtain ⟨φ, h1, h2⟩ := hs h
          simp only [target, es] at h1
          split at h1
          · cases h1
            have h2 := bigAnd_C (φs := [Lang.Formula.neg a, Lang.Formula.neg b]) (by simp) (neg_S h2)
            obtain ⟨Δ₁, k1, s1⟩ := h2 (Lang.Formula.neg a) (by simp)
            obtain ⟨Δ₂, k2, s2⟩ := h2 (Lang.Formula.neg b) (by simp)
            obtain ⟨Δd, h3, h4⟩ := T (b := false) o1 ha' (neg_C k1)
            obtain ⟨Δd', h3', h4'⟩ := T (b := false) o3 hb' (neg_C k2)
            refine ⟨Δd ++ Δd', ⟨Δd, Δd', rfl, h3, fun _ => h3', fun h0 => ?_⟩, fun d hd => ?_⟩
            · rw [ival_zero hI ‹_›] at h0; cases h0
            · rcases List.mem_append.1 hd with hd | hd
              · obtain ⟨c, h5, h6⟩ := h4 d hd; exact ⟨c, s1 c h5, h6⟩
              · obtain ⟨c, h5, h6⟩ := h4' d hd; exact ⟨c, s2 c h5, h6⟩
          · cases h1
            obtain ⟨Δd, h3, h4⟩ := T (b := false) o1 ha' h2
            refine ⟨Δd, ⟨Δd, [], by simp, h3, fun h0 => absurd (ival_zero' hI h0) ‹_›, fun _ => rfl⟩, h4⟩
        exact ⟨ΔC, ΔS, ⟨fun x h => ⟨V' (p := false) (fun y hy => hXs y (.inl hy)) (hXx x h) ha' (hl J a b rfl _ (fvs x h)),
            V' (p := true) (fun y hy => hXs y (.inr hy)) (hXx x h) hb' (hx _ (fvs x h))⟩, n1, n2, fun h => ⟨(h1 h).1, .any, (h1 h).2.1⟩, fun h => (h2 h).1⟩,
          fun h => (h1 h).2.2, fun h => (h2 h).2⟩
    · obtain ⟨ns, n1, o1⟩ := nb
      generalize es : EnfflashVerified.Accept.stripExists d.φ = χ at *
      cases t1 with
      | @once _ J _ b _ hI hb' =>
        have hx : ∀ x ∈ d.xs, Grd (rows sg Γ) x .pos b := by simpa only [needed, hat, es, Set.mem_setOf_eq] using hx
        obtain ⟨ΔC, h1⟩ := opt (P := fun Δ => I.hasZero = true ∧ (∃ D W, TyD K true .any f D W Δ) ∧ EffsR sg Γ Δ Δc) fun h => by
          obtain ⟨φ, h1, h2⟩ := hc h
          simp only [target, es] at h1
          split at h1
          · cases h1
            obtain ⟨Δd, h3, h4⟩ := T (b := true) o1 hb' h2
            exact ⟨Δd, ival_zero hI ‹_›, h3, h4⟩
          · cases h1
        have h2 : ¬ cS := fun h => by
          obtain ⟨φ, h1, h2⟩ := hs h
          simp only [target, es] at h1
          split at h1
          · cases h1
            obtain ⟨Δ₁, k1, -⟩ := bigAnd_C (φs := [Lang.Formula.neg .top, Lang.Formula.neg b]) (by simp) (neg_S h2) (Lang.Formula.neg .top) (by simp)
            cases (top_inv (neg_C k1)).1
          · cases h1; cases (top_inv h2).1
        exact ⟨ΔC, [], ⟨⟨fun x h => V' (p := true) hXs (hXs x (EnfflashVerified.Front.fv_allVars f x h)) hb' (hx _ (hfv x (by rw [← ns, fv, fvForm]; exact h))), n1⟩,
          fun h => ⟨(h1 h).1, .any, (h1 h).2.1⟩, h2⟩, fun h => (h1 h).2.2, fun h => absurd h h2⟩
    · obtain ⟨ns, n1⟩ := nb
      generalize es : EnfflashVerified.Accept.stripExists d.φ = χ at *
      cases t1 with
      | @prev _ J _ b _ hI hb' =>
        have hx : ∀ x ∈ d.xs, Grd (rows sg Γ) x .pos b := by simpa only [needed, hat, es, Set.mem_setOf_eq] using hx
        have h1 : ¬ cC := fun h => by obtain ⟨φ, h1, -⟩ := hc h; simp only [target, es] at h1; cases h1
        have h2 : ¬ cS := fun h => by obtain ⟨φ, h1, -⟩ := hs h; simp only [target, es] at h1; cases h1
        exact ⟨[], [], ⟨⟨fun x h => V' (p := true) hXs (hXs x (EnfflashVerified.Front.fv_allVars f x h)) hb' (hx _ (hfv x (by rw [← ns, fv, fvForm]; exact h))), n1⟩, h1, h2⟩,
          fun h => absurd h h1, fun h => absurd h h2⟩
    · generalize es : EnfflashVerified.Accept.stripExists d.φ = χ at *
      have hXf : ∀ y ∈ F.allVars f, X y := fun y hy => hXs y (by simp only [Form.allVars, List.mem_append]; tauto)
      cases t1 with
      | @agg _ _ _ _ _ t' b _ h0 hb' =>
        have hx : ∀ x ∈ MFOTL.fv b, Grd (rows sg Γ) x .pos b := by simpa only [needed, hat, es] using hx
        have h1 : ¬ cC := fun h => by obtain ⟨φ, h1, -⟩ := hc h; simp only [target, es] at h1; cases h1
        have h2 : ¬ cS := fun h => by obtain ⟨φ, h1, -⟩ := hs h; simp only [target, es] at h1; cases h1
        exact ⟨[], [], ⟨⟨fun x h => V' (p := true) hXf (hXf x (EnfflashVerified.Front.fv_allVars f x h)) hb'
            (hx _ (fv_tr f hb' (fun y hy z hz => huq y z (hXf y hy) (hXf z hz)) x h)), nb⟩, h1, h2⟩,
          fun h => absurd h h1, fun h => absurd h h2⟩
    · generalize es : EnfflashVerified.Accept.stripExists d.φ = χ at *
      have hXf : ∀ y ∈ F.allVars f, X y := fun y hy => hXs y (by simp only [Form.allVars, List.mem_append]; tauto)
      cases t1 with
      | @top _ _ _ _ _ ts' b _ h0 hb' =>
        have hx : ∀ x ∈ MFOTL.fv b, Grd (rows sg Γ) x .pos b := by simpa only [needed, hat, es] using hx
        have h1 : ¬ cC := fun h => by obtain ⟨φ, h1, -⟩ := hc h; simp only [target, es] at h1; cases h1
        have h2 : ¬ cS := fun h => by obtain ⟨φ, h1, -⟩ := hs h; simp only [target, es] at h1; cases h1
        exact ⟨[], [], ⟨⟨fun x h => V' (p := true) hXf (hXf x (EnfflashVerified.Front.fv_allVars f x h)) hb'
            (hx _ (fv_tr f hb' (fun y hy z hz => huq y z (hXf y hy) (hXf z hz)) x h)), nb⟩, h1, h2⟩,
          fun h => absurd h h1, fun h => absurd h h2⟩
  · -- a LET without a table
    have tg : ∀ {α φ}, target d.φ α = some φ → φ = d.φ := fun {α φ} h => by
      cases α <;> simp only [target] at h <;> split at h
      all_goals first
        | (split at h <;> cases h; rfl)
        | (rename_i e; rw [e] at tm; exact absurd trivial tm)
    have fin : N true (.mk form i) → Ok val A X true body → Ok val A X false body → ∃ ΔC ΔS,
        ((∀ x ∈ fv (.mk form i : TF), x ∉ args → V K.G x true (.mk form i)) ∧ N true (.mk form i) ∧ (cG ∨ cC ∨ cS → ∀ a ∈ args, V K.G a true (.mk form i)) ∧
          (cC → ∃ u D W, TyD K true u body D W ΔC) ∧ (cS → ∃ D W, TyD K false .any body D W ΔS)) ∧ (cC → EffsR sg Γ ΔC Δc) ∧ (cS → EffsR sg Γ ΔS Δs) := by
      intro n1 o1 o2
      obtain ⟨ΔC, h1⟩ := opt (P := fun Δ => (∃ D W, TyD K true .any body D W Δ) ∧ EffsR sg Γ Δ Δc) fun h => by
        obtain ⟨φ, h1, h2⟩ := hc h
        rw [tg h1] at h2; exact T (b := true) o1 ht h2
      obtain ⟨ΔS, h2⟩ := opt (P := fun Δ => (∃ D W, TyD K false .any body D W Δ) ∧ EffsR sg Γ Δ Δs) fun h => by
        obtain ⟨φ, h1, h2⟩ := hs h
        rw [tg h1] at h2; exact T (b := false) o2 ht h2
      refine ⟨ΔC, ΔS, ⟨fun x hx hn => ?_, n1, fun h a ha' => ?_, fun h => ⟨.any, (h1 h).1⟩, fun h => (h2 h).1⟩, fun h => (h1 h).2, fun h => (h2 h).2⟩
      · have hXx := hXs x (EnfflashVerified.Front.fv_allVars _ x hx)
        have hnx : x.1 ∉ d.xs := fun h => by
          rw [ha] at h
          obtain ⟨a, h1, h2⟩ := List.mem_map.1 h
          exact hn (huq a x (hX' a h1) hXx h2 ▸ h1)
        rcases t4 x hx with h | h
        · exact absurd (hfv x h) hnx
        · exact V' (p := true) hXs hXx t1 (hb tm _ h hnx)
      · obtain ⟨⟨π, ψ, hx⟩, -⟩ := hg (h.imp id fun h => h.imp id .inl)
        have hx := ext_all hx
        refine V' (p := true) hXs (hX' a ha') t1 ?_
        have h1 : a.1 ∈ d.xs := by rw [ha]; exact List.mem_map_of_mem (f := (·.1)) ha'
        generalize es : EnfflashVerified.Accept.stripExists d.φ = χ at *
        cases χ with
        | since | prev | agg => exact absurd trivial tm
        | _ => exact hx _ (by simp only [needed, es]; exact List.mem_append_left _ h1)
    cases form with
    | since => exact absurd (tmp t1 (by exact .inl ⟨_, _, _, _, rfl⟩)) tm
    | once => exact absurd (tmp t1 (by exact .inr (.inl ⟨_, _, rfl⟩))) tm
    | prev => exact absurd (tmp t1 (by exact .inr (.inr (.inl ⟨_, _, rfl⟩)))) tm
    | agg => exact absurd (tmp t1 (by exact .inr (.inr (.inr (.inl ⟨_, _, _, _, _, rfl⟩))))) tm
    | top => exact absurd (tmp t1 (by exact .inr (.inr (.inr (.inr ⟨_, _, _, _, _, rfl⟩))))) tm
    | _ => exact fin nb.1 nb.2.1 nb.2.2
end GuardKeep
