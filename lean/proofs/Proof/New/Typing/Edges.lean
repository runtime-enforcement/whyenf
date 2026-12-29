/-
  **The compiler's flows are those of `Δ`** (D4, the edges): if levels fit the flows of the clauses `Δ` of the typing (main clauses, clauses of the LETs)
  and of the formulas of the LETs, then levels fit each edge of `flowEdges`, so the search does not refuse the solution (`noViolation`).
-/
import Proof.New.Typing.Types
import Proof.New.Typing.FlowOk
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option autoImplicit false
open Efc Efc.Enf AuxAll AuxRules AtomsOf EnfflashVerified.LoadProof EnfflashVerified.LetMapOrder
namespace GuardKeep

/-! ## The names in the clauses of the typing -/

theorem andN_in {A : String → Prop} {c : TF} {gs : List TF} (h : NamesIn A c) (h' : ∀ g ∈ gs, NamesIn A g) : NamesIn A (mkF (.and .N (c :: gs))) :=
  gf_mk.2 (gparts.2 (gl_cons.2 ⟨h, h'⟩))
theorem neg_in {A : String → Prop} {c : TF} (h : NamesIn A c) : NamesIn A (negF c) := gf_mk.2 (gparts.2 h)

/-- The names in the clauses `Δ` are names of the formula. -/
theorem tyD_names {A : String → Prop} {K : Caps} {b} {u : Kind} {f D W Δ} (h : TyD K b u f D W Δ) :
    NamesIn A f → ∀ d ∈ Δ, A d.eff.e ∧ NamesIn A d.cond := by
  have tt : NamesIn A (mkF .TT) := gf_mk.2 (gparts.2 trivial)
  have hw : ∀ {fs : List TF} {k}, AllA (fun e _ => A e) fs → ∀ g ∈ without fs k, NamesIn A g := fun h g hg => h g (List.mem_of_mem_eraseIdx hg)
  have hand : ∀ {Δ : List DC} {gs : List TF}, (∀ d ∈ Δ, A d.eff.e ∧ NamesIn A d.cond) → (∀ g ∈ gs, NamesIn A g) →
      ∀ d ∈ Δ.map (DC.and gs), A d.eff.e ∧ NamesIn A d.cond := fun h h' d hd => by
    obtain ⟨d0, h0, rfl⟩ := List.mem_map.1 hd; exact ⟨(h d0 h0).1, andN_in (h d0 h0).2 h'⟩
  have hput : ∀ {Δ : List DC}, (∀ d ∈ Δ, A d.eff.e ∧ NamesIn A d.cond) → ∀ d ∈ Δ.map DC.put, A d.eff.e ∧ NamesIn A d.cond := fun h d hd => by
    obtain ⟨d0, h0, rfl⟩ := List.mem_map.1 hd; exact ⟨(h d0 h0).1, tt⟩
  induction h with
  | tt | ff => exact fun _ _ h => nomatch h
  | cau _ => intro hn d hd; rw [List.mem_singleton.1 hd]; exact ⟨gparts.1 (gf_mk.1 hn), tt⟩
  | sup _ | supE _ _ => intro hn d hd; rw [List.mem_singleton.1 hd]; exact ⟨gparts.1 (gf_mk.1 hn), gf_mk.2 (gparts.2 (gparts.1 (gf_mk.1 hn)))⟩
  | neg _ ih | label _ ih => exact fun hn => ih (gparts.1 (gf_mk.1 hn))
  | weaken _ _ ih | cond _ _ ih => exact ih
  | andAll Δ _ _ ih | orAll Δ _ _ ih =>
    intro hn d hd
    obtain ⟨f, hf, h⟩ := List.mem_flatMap.1 hd
    exact ih f hf ((show AllA _ _ from gparts.1 (gf_mk.1 hn)) f hf) d h
  | orOne a _ _ ih =>
    intro hn
    have hn : AllA (fun e _ => A e) _ := gparts.1 (gf_mk.1 hn)
    exact hand (ih (in_mem hn a)) fun g hg => by obtain ⟨g0, h0, rfl⟩ := List.mem_map.1 hg; exact neg_in (hw hn g0 h0)
  | andOne a _ _ ih =>
    intro hn
    have hn : AllA (fun e _ => A e) _ := gparts.1 (gf_mk.1 hn)
    exact hand (ih (in_mem hn a)) (hw hn)
  | impL _ _ ih =>
    intro hn
    have hn := gparts.1 (gf_mk.1 hn)
    exact hand (ih hn.1) fun g hg => by rw [List.mem_singleton.1 hg]; exact neg_in hn.2
  | impR _ _ ih =>
    intro hn
    have hn := gparts.1 (gf_mk.1 hn)
    exact hand (ih hn.2) fun g hg => by rw [List.mem_singleton.1 hg]; exact hn.1
  | impAll _ _ ih ih' =>
    intro hn d hd
    have hn := gparts.1 (gf_mk.1 hn)
    exact (List.mem_append.1 hd).elim (ih hn.1 d) (ih' hn.2 d)
  | exC a _ ih => exact fun hn => ih (sb _ _ (gparts.1 (gf_mk.1 hn)) _ a)
  | exS _ _ ih => exact fun hn => ih (gparts.1 (gf_mk.1 hn))
  | ev _ _ ih | alw _ _ ih => exact fun hn => hput (ih (gparts.1 (gf_mk.1 hn)))
  | untilEv _ _ ih => exact fun hn => ih (gf_mk.2 (gparts.2 (gparts.1 (gf_mk.1 hn)).2))
  | untilNow _ _ _ ih => exact fun hn => ih (gparts.1 (gf_mk.1 hn)).2
  | untilBoth _ _ ih => exact fun hn => ih (gf_mk.2 (gparts.2 (gl_cons.2 ⟨(gparts.1 (gf_mk.1 hn)).1, gl_cons.2 ⟨(gparts.1 (gf_mk.1 hn)).2, fun _ h => nomatch h⟩⟩)))
  | untilLeft _ _ ih => exact fun hn => ih (gparts.1 (gf_mk.1 hn)).1
  | next _ _ _ ih | nextS _ _ _ ih => exact fun hn => hput (ih (last_in _ (gparts.1 (gf_mk.1 hn))))

/-- The same for the clauses of a LET. -/
theorem letOk_names {A : String → Prop} {K : Caps} {cG cC cS : Prop} {args : List TVar} {body : TF} {ΔC ΔS : List DC}
    (h : LetOkD K cG cC cS args body ΔC ΔS) (sh : ShB A body) :
    (cC → ∀ d ∈ ΔC, A d.eff.e ∧ NamesIn A d.cond) ∧ (cS → ∀ d ∈ ΔS, A d.eff.e ∧ NamesIn A d.cond) := by
  unfold ShB at sh
  unfold LetOkD at h
  split at sh
  · rename_i hf; rw [hf] at h; exact ⟨fun c => (h.2.1 c).elim, fun c => (h.2.2 c).elim⟩
  · rename_i hf; rw [hf] at h; exact ⟨fun c => (h.2.1 c).elim, fun c => (h.2.2 c).elim⟩
  · rename_i hf; rw [hf] at h
    exact ⟨fun c => let ⟨_, _, _, _, ty⟩ := h.2.1 c; tyD_names ty (sh_names _ sh), fun c => (h.2.2 c).elim⟩
  · rename_i hf; rw [hf] at h; exact ⟨fun c => (h.2.1 c).elim, fun c => (h.2.2 c).elim⟩
  · rename_i s i f g hf; rw [hf] at h
    obtain ⟨-, -, -, oc, os⟩ := h
    refine ⟨fun c => let ⟨_, _, _, _, ty⟩ := oc c; tyD_names ty (sh_names _ sh.2), fun c d hd => ?_⟩
    obtain ⟨Δ1, Δ2, rfl, ⟨_, _, ty⟩, h2, h3⟩ := os c
    refine (List.mem_append.1 hd).elim (tyD_names ty (sh_names _ sh.1) d) fun hd => ?_
    cases z : i.hasZero with
    | false => rw [h3 z] at hd; cases hd
    | true => obtain ⟨_, _, ty'⟩ := h2 z; exact tyD_names ty' (sh_names _ sh.2) d hd
  · rename_i n1 n2 n3 n4 n5
    split at h
    · exact (n5 _ _ _ _ ‹_›).elim
    · exact (n3 _ _ ‹_›).elim
    · exact (n4 _ _ ‹_›).elim
    · exact (n1 _ _ _ _ _ ‹_›).elim
    · exact (n2 _ _ _ _ _ ‹_›).elim
    dsimp only at h
    obtain ⟨-, -, -, oc, os⟩ := h
    exact ⟨fun c => let ⟨_, _, _, ty⟩ := oc c; tyD_names ty (sh_names _ sh), fun c => let ⟨_, _, ty⟩ := os c; tyD_names ty (sh_names _ sh)⟩

/-- The names of a LET's formula. -/
theorem shB_names {A : String → Prop} {body : TF} (sh : ShB A body) : NamesIn A body := by
  have back : NamesIn A (stripExists body) → NamesIn A body := by
    have key : ∀ (n : Nat) (f : TF), sizeOf f ≤ n → NamesIn A (stripExists f) → NamesIn A f := by
      intro n
      induction n with
      | zero => intro f hf; obtain ⟨g, i⟩ := f; simp at hf
      | succ n ih =>
        intro f hf h
        obtain ⟨g, i⟩ := f
        cases g with
        | «exists» x f =>
          refine gf_mk.2 (gparts.2 (ih f (by simp at hf; omega) ?_))
          have : stripExists (.mk (.exists x f) i) = stripExists f := by
            unfold stripExists
            simp only [allExists]
            cases e : (allExists f).2 with
            | nil => simp
            | cons a l => simp [List.getLast?_cons]
          rw [← this]; exact h
        | _ => exact h
    exact key _ body (Nat.le_refl _)
  unfold ShB at sh
  split at sh
  · rename_i hf; exact back (gf_form.1 (by rw [hf]; exact gparts.2 (sh_names _ sh)))
  · rename_i hf; exact back (gf_form.1 (by rw [hf]; exact gparts.2 (sh_names _ sh)))
  · rename_i hf; exact back (gf_form.1 (by rw [hf]; exact gparts.2 (sh_names _ sh)))
  · rename_i hf; exact back (gf_form.1 (by rw [hf]; exact gparts.2 (sh_names _ sh)))
  · rename_i hf; exact back (gf_form.1 (by rw [hf]; exact gparts.2 ⟨sh_names _ sh.1, sh_names _ sh.2⟩))
  · exact sh_names _ sh

/-! ## The names with endings -/

/-- `r` without the ending that the compiler gives to a LET with two switches. -/
noncomputable def bs (lets : List (LetDef TVar)) (n : String) : String :=
  open Classical in if h : ∃ r ∈ lets, n = r.name ++ "_pos" ∨ n = r.name ++ "_neg" then h.choose.name else n

/-- **The names of the policy are apart from those with endings** (`renameLets` renames a LET for which this fails). -/
structure EndsOk (lets : List (LetDef TVar)) (Ev : String → Prop) : Prop where
  ev : ∀ r ∈ lets, ¬ Ev (r.name ++ "_pos") ∧ ¬ Ev (r.name ++ "_neg")
  req : ∀ r ∈ lets, EF.reservedName (r.name ++ "_pos") = false ∧ EF.reservedName (r.name ++ "_neg") = false

/-- The name of the request for the LET `n`. -/
def req (k : Bool) (n : String) : String := if k then s!"Cau_{n}" else s!"Sup_{n}"
theorem req_res (k : Bool) (n : String) : EF.reservedName (req k n) = true := by
  have a : ∀ p : String, (s!"{p}_{n}").toList = p.toList ++ '_' :: n.toList := fun p => by simp [toString, String.toList_append]
  cases k <;> simp only [req, Bool.false_eq_true, if_false, if_true, EF.reservedName, EF.san, EF.isPrefix, Bool.or_eq_true]
  · right; rw [show s!"Sup_{n}" = "Sup_" ++ n by simp [toString], String.toList_append]; exact List.isPrefixOf_iff_prefix.2 (List.prefix_append _ _)
  · left; rw [show s!"Cau_{n}" = "Cau_" ++ n by simp [toString], String.toList_append]; exact List.isPrefixOf_iff_prefix.2 (List.prefix_append _ _)

section
variable {ctx : Ctx} {lets : List (LetDef TVar)} {K : Caps} {v : String → Enftype} {Ev : String → Prop} {dC dS : String → List DC} {I : String → Bool → Nat}

/-- A name of the policy, or a request for one of its LETs. -/
def Nm (lets : List (LetDef TVar)) (Ev : String → Prop) (n : String) : Prop := Allow Ev lets n ∨ ∃ k x, n = req k x

theorem nm_ends (E : Env ctx lets K v Ev dC dS) (H : EndsOk lets Ev) {n : String} (h : Nm lets Ev n) {r} (hr : r ∈ lets) :
    n ≠ r.name ++ "_pos" ∧ n ≠ r.name ++ "_neg" := by
  rcases h with (h | h) | ⟨k, x, rfl⟩
  · exact ⟨fun e => (H.ev r hr).1 (e ▸ h), fun e => (H.ev r hr).2 (e ▸ h)⟩
  · exact ⟨fun e => E.parts r hr _ (.inl rfl) (e ▸ h), fun e => E.parts r hr _ (.inr rfl) (e ▸ h)⟩
  · exact ⟨fun e => (by have := req_res k x; rw [e, (H.req r hr).1] at this; exact absurd this Bool.false_ne_true),
      fun e => by have := req_res k x; rw [e, (H.req r hr).2] at this; exact absurd this Bool.false_ne_true⟩

theorem bs_self (E : Env ctx lets K v Ev dC dS) (H : EndsOk lets Ev) {n : String} (h : Nm lets Ev n) : bs lets n = n := by
  unfold bs
  rw [dif_neg]
  rintro ⟨r, hr, e⟩
  exact e.elim (nm_ends E H h hr).1 (nm_ends E H h hr).2

theorem app_inj {a b c : String} (h : a ++ c = b ++ c) : a = b := by
  have := congrArg String.toList h
  rw [String.toList_append, String.toList_append] at this
  exact String.toList_inj.1 (List.append_cancel_right this)
theorem pos_neg {a b : String} : a ++ "_pos" ≠ b ++ "_neg" := fun h => by
  have := congrArg (fun s => s.toList.getLast?) h
  simp [String.toList_append] at this

theorem bs_end {r : LetDef TVar} (hr : r ∈ lets) : bs lets (r.name ++ "_pos") = r.name ∧ bs lets (r.name ++ "_neg") = r.name := by
  have key : ∀ n, n = r.name ++ "_pos" ∨ n = r.name ++ "_neg" → bs lets n = r.name := fun n hn => by
    have h : ∃ r ∈ lets, n = r.name ++ "_pos" ∨ n = r.name ++ "_neg" := ⟨r, hr, hn⟩
    unfold bs
    rw [dif_pos h]
    rcases h.choose_spec.2 with e | e <;> rcases hn with e' | e' <;> rw [e] at e'
    · exact app_inj e'
    · exact (pos_neg e').elim
    · exact (pos_neg e'.symm).elim
    · exact app_inj e'
  exact ⟨key _ (.inl rfl), key _ (.inr rfl)⟩

/-- A renaming adds an ending at most once, and only to a LET. -/
theorem rn_form {m : LetMap} (E : Env ctx lets K v Ev dC dS) (hm : ∀ n, m.find n ≠ none → n ∈ nms lets) {a e : String} (h : RN m a e) :
    e = a ∨ a ∈ nms lets ∧ (e = a ++ "_pos" ∨ e = a ++ "_neg") := by
  induction h with
  | refl => exact .inl rfl
  | step pol _ ih =>
    unfold fixPredicateNames
    split
    · rename_i d hd
      have hin := hm _ (by rw [hd]; simp)
      rcases ih with rfl | ⟨h1, h2⟩
      · right; exact ⟨hin, by cases pol <;> simp⟩
      · obtain ⟨r, hr, rfl⟩ := List.mem_map.1 h1
        rcases h2 with rfl | rfl
        · exact (E.parts r hr _ (.inl rfl) hin).elim
        · exact (E.parts r hr _ (.inr rfl) hin).elim
    · exact ih

theorem rn_bs {m : LetMap} (E : Env ctx lets K v Ev dC dS) (H : EndsOk lets Ev) (hm : ∀ n, m.find n ≠ none → n ∈ nms lets) {a e : String}
    (ha : Nm lets Ev a) (h : RN m a e) : bs lets e = a := by
  rcases rn_form E hm h with rfl | ⟨h1, h2⟩
  · exact bs_self E H ha
  · obtain ⟨r, hr, rfl⟩ := List.mem_map.1 h1
    rcases h2 with rfl | rfl
    · exact (bs_end hr).1
    · exact (bs_end hr).2

theorem held_us (j : Nat) : '_' ∉ (heldName j).toList := by
  have : heldName j = "Held" ++ toString j := by unfold heldName; simp [toString]
  rw [this, String.toList_append, List.mem_append]
  rintro (h | h)
  · revert h; decide
  · have := digits j _ h; revert this; decide

theorem nm_held (E : Env ctx lets K v Ev dC dS) {m : LetMap} (hm : ∀ n, m.find n ≠ none → n ∈ nms lets) {a e : String}
    (ha : Nm lets Ev a) (h : RN m a e) (j : Nat) (hj : start ctx ≤ j) : e ≠ heldName j := by
  have us : '_' ∈ e.toList → e ≠ heldName j := fun h1 h2 => held_us j (h2 ▸ h1)
  rcases rn_form E hm h with rfl | ⟨h1, rfl | rfl⟩
  · rcases ha with (h | h) | ⟨k, x, rfl⟩
    · exact (E.ev _ h).2.2.1 j hj
    · obtain ⟨r, hr, rfl⟩ := List.mem_map.1 h; exact E.held r hr j hj
    · refine us ?_
      cases k
      · rw [show req false x = "Sup_" ++ x by simp [req, toString], String.toList_append]; exact List.mem_append_left _ (by decide)
      · rw [show req true x = "Cau_" ++ x by simp [req, toString], String.toList_append]; exact List.mem_append_left _ (by decide)
  · exact us (by rw [String.toList_append]; exact List.mem_append_right _ (by decide))
  · exact us (by rw [String.toList_append]; exact List.mem_append_right _ (by decide))
end
end GuardKeep
