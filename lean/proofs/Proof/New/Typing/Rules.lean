/-
  **The rules of the paper's types that `Enf.aux` follows**: `⊤`, `⊥`, events, lets, negation, AND, OR, IMPLIES. `aux` never fails on
  the formulas of `Total`, and it finds a solution where a rule applies (`Rule`). Quantifiers and the future are not here.
-/
import Efc.Enforce
import Mathlib.Tactic.Tauto
open Efc Efc.Enf

namespace AuxRules

/-- There is a solution. -/
def Good {α} (v : Verdict α) : Prop := ∃ s l, v = .possible (s :: l)

theorem Good.map {α β} {v : Verdict α} (h : Good v) (f : List α → List β) (hf : ∀ s l, ∃ s' l', f (s :: l) = s' :: l') :
    Good (v.map f) := by
  obtain ⟨s, l, rfl⟩ := h
  obtain ⟨s', l', h⟩ := hf s l
  exact ⟨s', l', by rw [Verdict.map, h]⟩

theorem Good.disjL {α} {v w : Verdict α} (h : Good v) : Good (v.disj w) := by
  obtain ⟨s, l, rfl⟩ := h
  cases w with
  | possible xs => exact ⟨s, l ++ xs, rfl⟩
  | impossible e => exact ⟨s, l, rfl⟩

theorem Good.disjR {α} {v w : Verdict α} (h : Good w) : Good (v.disj w) := by
  obtain ⟨s, l, rfl⟩ := h
  cases v with
  | possible xs => cases xs with
    | nil => exact ⟨s, l, rfl⟩
    | cons x xs => exact ⟨x, xs ++ s :: l, rfl⟩
  | impossible e => exact ⟨s, l, rfl⟩

theorem Good.foldl {α} {v : Verdict α} (h : Good v) (l : List (Verdict α)) : Good (l.foldl Verdict.disj v) := by
  induction l generalizing v with
  | nil => exact h
  | cons a l ih => exact ih h.disjL

theorem Good.fix {v : Sols} (h : Good v) (m) : Good (v.map (fixSols m)) := h.map _ fun _ _ => ⟨_, _, rfl⟩
theorem Good.wrap {v : Sols} (h : Good v) (f) : Good (wrapS f v) := h.map _ fun _ _ => ⟨_, _, rfl⟩
theorem Good.filter {v : Sols} (h : Good v) (f) : Good (v.map (withFilter f)) := h.map _ fun _ _ => ⟨_, _, rfl⟩
theorem Good.label {v : Sols} (h : Good v) (s) : Good (addClauseLabel s v) := h.map _ fun _ _ => ⟨_, _, rfl⟩

theorem cartesian_ne {α} : ∀ {ls : List (List α)}, (∀ l ∈ ls, l ≠ []) → cartesian ls ≠ []
  | [], _ => by simp [cartesian]
  | [] :: ls, h => absurd rfl (h [] (by simp))
  | (x :: l) :: ls, h => by
    have := cartesian_ne (ls := ls) fun l hl => h l (List.mem_cons_of_mem _ hl)
    simp [cartesian, this]

theorem all_good {α} : ∀ {vs : List (Verdict α)}, (∀ v ∈ vs, Good v) → ∃ ls, Verdict.all vs = .possible ls ∧ ∀ l ∈ ls, l ≠ []
  | [], _ => ⟨[], rfl, by simp⟩
  | v :: vs, h => by
    obtain ⟨s, l, rfl⟩ := h v (by simp)
    obtain ⟨ls, h1, h2⟩ := all_good (vs := vs) fun w hw => h w (List.mem_cons_of_mem _ hw)
    refine ⟨(s :: l) :: ls, by rw [Verdict.all, h1], fun x hx => ?_⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · simp
    · exact h2 x hx

/-! ## The state monad -/

theorem sbind {α β} {x : EM α} {k : α → EM β} {st st' a} (h : x st = .ok (a, st')) : (x >>= k) st = k a st' := by
  show (x st >>= fun p => k p.1 p.2) = _
  rw [h]; rfl

/-! ## The rules -/

/-- `t` is a type to cause (`true`: `cau` or `caubot`) or to suppress (`false`: `sup`). -/
def Pol : Bool → Enftype → Prop
  | true, t => t = Enftype.cau ∨ t = Enftype.caubot
  | false, t => t = Enftype.sup

theorem Pol.neg {b t} (h : Pol b t) : Pol (!b) t.neg := by
  cases b
  · cases h; exact .inl rfl
  · rcases h with rfl | rfl <;> rfl

theorem Pol.cau {t} (h : Pol true t) : t.isCausable = true ∧ t.isSuppressable = false := by rcases h with rfl | rfl <;> decide
theorem Pol.sup {t} (h : Pol false t) : t.isCausable = false ∧ t.isSuppressable = true := by cases h; decide

/-- `aux` cannot fail on `f`: no quantifier and no future, no side given, and each event is one. -/
inductive Total (sg : Sig) (m : LetMap) : TF → Prop
  | tt {i} : Total sg m (.mk .TT i)
  | ff {i} : Total sg m (.mk .FF i)
  | eq {t c i} : Total sg m (.mk (.eqConst t c) i)
  | pred {e ts i} : (m.find e = none → ∀ x, sg.find? e = some x → ∃ p, x = .pred p) → Total sg m (.mk (.pred e ts) i)
  | neg {f i} : Total sg m f → Total sg m (.mk (.neg f) i)
  | and {fs i} : (∀ f ∈ fs, Total sg m f) → Total sg m (.mk (.and .N fs) i)
  | or {fs i} : (∀ f ∈ fs, Total sg m f) → Total sg m (.mk (.or .N fs) i)
  | imp {f g i} : Total sg m f → Total sg m g → Total sg m (.mk (.imp .N f g) i)
  | once {I f i} : Total sg m (.mk (.once I f) i)
  | prev {I f i} : Total sg m (.mk (.prev I f) i)
  | since {s I f g i} : Total sg m (.mk (.since s I f g) i)
  | historically {I f i} : Total sg m (.mk (.historically I f) i)
  | label {s f i} : Total sg m f → Total sg m (.mk (.label s f) i)

/-- **The rules**: `Rule true f`: `f` can be caused; `Rule false f`: it can be suppressed. -/
inductive Rule (sg : Sig) (m : LetMap) : Bool → TF → Prop
  | tt {i} : Rule sg m true (.mk .TT i)
  | ff {i} : Rule sg m false (.mk .FF i)
  | cau {e ts i p} : m.find e = none → sg.find? e = some (.pred p) → p.enftype.isCausable = true → Rule sg m true (.mk (.pred e ts) i)
  | sup {e ts i p} : m.find e = none → sg.find? e = some (.pred p) → p.enftype.isSuppressable = true → Rule sg m false (.mk (.pred e ts) i)
  | letCau {e ts i d} : m.find e = some d → Good d.cauSols → Rule sg m true (.mk (.pred e ts) i)
  | letSup {e ts i d} : m.find e = some d → Good d.supSols → Rule sg m false (.mk (.pred e ts) i)
  | neg {b f i} : Rule sg m (!b) f → Rule sg m b (.mk (.neg f) i)
  | andAll {fs i} : (∀ f ∈ fs, Rule sg m true f) → Rule sg m true (.mk (.and .N fs) i)
  | orAll {fs i} : (∀ f ∈ fs, Rule sg m false f) → Rule sg m false (.mk (.or .N fs) i)
  | orOne {fs f i} : f ∈ fs → Rule sg m true f → Rule sg m true (.mk (.or .N fs) i)
  | andOne {fs f i} : f ∈ fs → Rule sg m false f → Rule sg m false (.mk (.and .N fs) i)
  | impL {f g i} : Rule sg m false f → Rule sg m true (.mk (.imp .N f g) i)
  | impR {f g i} : Rule sg m true g → Rule sg m true (.mk (.imp .N f g) i)
  | impAll {f g i} : Rule sg m true f → Rule sg m false g → Rule sg m false (.mk (.imp .N f g) i)
  | label {b s f i} : Rule sg m b f → Rule sg m b (.mk (.label s f) i)

/-- What is proved of one formula. -/
def Fine (ctx : Ctx) (m : LetMap) (f : TF) : Prop :=
  ∀ b t, Pol b t → ∀ st, ∃ v, aux ctx m t f st = .ok (v, st) ∧ (Rule ctx.sg m b f → Good v)

variable {ctx : Ctx} {m : LetMap}

theorem fine_list : ∀ {fs : List TF}, (∀ f ∈ fs, Fine ctx m f) → ∀ b t, Pol b t → ∀ st, ∃ vs, auxL ctx m t fs st = .ok (vs, st) ∧
    ((∀ f ∈ fs, Rule ctx.sg m b f) → ∀ v ∈ vs, Good v)
  | [], _, _, _, _, _ => ⟨[], by rw [auxL]; rfl, by simp⟩
  | f :: fs, h, b, t, ht, st => by
    obtain ⟨v, h1, h2⟩ := h f (by simp) b t ht st
    obtain ⟨vs, h3, h4⟩ := fine_list (fs := fs) (fun g hg => h g (List.mem_cons_of_mem _ hg)) b t ht st
    refine ⟨v :: vs, by rw [auxL, sbind h1, sbind h3]; rfl, fun hr w hw => ?_⟩
    rcases List.mem_cons.1 hw with rfl | hw
    · exact h2 (hr f (by simp))
    · exact h4 (fun g hg => hr g (List.mem_cons_of_mem _ hg)) w hw

theorem fine_or : ∀ {fs : List TF} (left : List TF), (∀ f ∈ fs, Fine ctx m f) → ∀ t, Pol true t → ∀ st,
    ∃ v, runOr ctx m t left fs st = .ok (v, st) ∧ ((∃ f ∈ fs, Rule ctx.sg m true f) → Good v)
  | [], left, _, _, _, _ => ⟨_, by rw [runOr]; rfl, by simp⟩
  | f :: fs, left, h, t, ht, st => by
    obtain ⟨v, h1, h2⟩ := h f (by simp) true t ht st
    obtain ⟨w, h3, h4⟩ := fine_or (fs := fs) (f :: left) (fun g hg => h g (List.mem_cons_of_mem _ hg)) t ht st
    refine ⟨_, by rw [runOr, sbind h3, sbind h1]; rfl, ?_⟩
    rintro ⟨g, hg, hr⟩
    rcases List.mem_cons.1 hg with rfl | hg
    · exact (((h2 hr).wrap _).filter _).disjL
    · exact (h4 ⟨g, hg, hr⟩).disjR

theorem fine_and : ∀ {fs : List TF} (left : List TF), (∀ f ∈ fs, Fine ctx m f) → ∀ t, Pol false t → ∀ st,
    ∃ v, runAnd ctx m t left fs st = .ok (v, st) ∧ ((∃ f ∈ fs, Rule ctx.sg m false f) → Good v)
  | [], left, _, _, _, _ => ⟨_, by rw [runAnd]; rfl, by simp⟩
  | f :: fs, left, h, t, ht, st => by
    obtain ⟨v, h1, h2⟩ := h f (by simp) false t ht st
    obtain ⟨w, h3, h4⟩ := fine_and (fs := fs) (f :: left) (fun g hg => h g (List.mem_cons_of_mem _ hg)) t ht st
    refine ⟨_, by rw [runAnd, sbind h3, sbind h1]; rfl, ?_⟩
    rintro ⟨g, hg, hr⟩
    rcases List.mem_cons.1 hg with rfl | hg
    · exact (((h2 hr).wrap _).filter _).disjL
    · exact (h4 ⟨g, hg, hr⟩).disjR

/-- What `aux` does with an event or a let. -/
theorem fine_pred {e ts i} (h : m.find e = none → ∀ x, ctx.sg.find? e = some x → ∃ p, x = .pred p) :
    Fine ctx m (.mk (.pred e ts) i) := by
  intro b t ht st
  cases hm : m.find e with
  | some d => cases b with
    | true =>
      refine ⟨_, by unfold aux; simp only [ht.cau.1, ht.cau.2, F.form, hm]; rfl, ?_⟩
      rintro (_ | _)
      · simp_all
      · rename_i d' hg hd
        rw [hm] at hd; cases hd
        refine Good.fix ?_ m
        exact hg.map _ fun _ _ => by simp only [List.map_cons]; exact ⟨_, _, rfl⟩
    | false =>
      refine ⟨_, by unfold aux; simp only [ht.sup.1, ht.sup.2, F.form, hm]; rfl, ?_⟩
      rintro (_ | _)
      · simp_all
      · rename_i d' hg hd
        rw [hm] at hd; cases hd
        refine Good.fix ?_ m
        exact hg.map _ fun _ _ => by simp only [List.map_cons]; exact ⟨_, _, rfl⟩
  | none =>
    cases hs : ctx.sg.find? e with
    | none => cases b with
      | true =>
        refine ⟨_, by unfold aux; simp only [ht.cau.1, ht.cau.2, F.form, hm, hs]; rfl, ?_⟩
        rintro (_ | _) <;> simp_all
      | false =>
        refine ⟨_, by unfold aux; simp only [ht.sup.1, ht.sup.2, F.form, hm, hs]; rfl, ?_⟩
        rintro (_ | _) <;> simp_all
    | some x =>
      obtain ⟨p, rfl⟩ := h hm x hs
      have he : (liftE (sigEnftype ctx.sg e) : EM Enftype) st = .ok (p.enftype, st) := by
        show ((sigEnftype ctx.sg e) >>= fun a => pure (a, st) : Except String _) = _
        rw [show sigEnftype ctx.sg e = .ok p.enftype by unfold sigEnftype Sig.findExn; rw [hs]; rfl]; rfl
      cases b with
      | true =>
        cases hc : p.enftype.isCausable with
        | true =>
          refine ⟨_, by unfold aux; simp only [ht.cau.1, ht.cau.2, F.form, hm, hs, Option.isSome_some, if_true]; rw [sbind he]; simp only [hc, if_true]; rfl, fun _ => ⟨_, _, rfl⟩⟩
        | false =>
          refine ⟨_, by unfold aux; simp only [ht.cau.1, ht.cau.2, F.form, hm, hs, Option.isSome_some, if_true]; rw [sbind he]; simp only [hc, Bool.false_eq_true, if_false]; rfl, ?_⟩
          rintro (_ | _) <;> simp_all
      | false =>
        cases hc : p.enftype.isSuppressable with
        | true =>
          refine ⟨_, by unfold aux; simp only [ht.sup.1, ht.sup.2, F.form, hm, hs, Option.isSome_some, if_true]; rw [sbind he]; simp only [hc, if_true]; rfl, fun _ => ⟨_, _, rfl⟩⟩
        | false =>
          refine ⟨_, by unfold aux; simp only [ht.sup.1, ht.sup.2, F.form, hm, hs, Option.isSome_some, if_true]; rw [sbind he]; simp only [hc, Bool.false_eq_true, if_false]; rfl, ?_⟩
          rintro (_ | _) <;> simp_all

local macro "stepC" ht:term : tactic => `(tactic| (unfold aux; simp only [($ht).cau.1, ($ht).cau.2, F.form]))
local macro "stepS" ht:term : tactic => `(tactic| (unfold aux; simp only [($ht).sup.1, ($ht).sup.2, F.form]))

theorem disjs_good {α β} {f : β → α} : ∀ {l : List β}, l ≠ [] → Good (Verdict.disjs (l.map fun s => .possible [f s]))
  | a :: l, _ => by
    rw [List.map_cons, Verdict.disjs]
    exact Good.foldl ⟨_, _, rfl⟩ _

/-- **`aux` never fails on a formula of `Total`, and finds a solution where a rule applies.** -/
theorem fine {f : TF} (h : Total ctx.sg m f) : Fine ctx m f := by
  induction h with
  | pred h => exact fine_pred h
  | tt =>
    intro b t ht st
    cases b
    · exact ⟨_, by stepS ht; rfl, fun h => by cases h⟩
    · exact ⟨_, by stepC ht; rfl, fun _ => ⟨_, _, rfl⟩⟩
  | ff =>
    intro b t ht st
    cases b
    · exact ⟨_, by stepS ht; rfl, fun _ => ⟨_, _, rfl⟩⟩
    · exact ⟨_, by stepC ht; rfl, fun h => by cases h⟩
  | eq | once | prev | since | historically =>
    intro b t ht st
    cases b
    · exact ⟨_, by stepS ht; rfl, fun h => by cases h⟩
    · exact ⟨_, by stepC ht; rfl, fun h => by cases h⟩
  | neg _ ih =>
    intro b t ht st
    obtain ⟨v, h1, h2⟩ := ih (!b) _ ht.neg st
    cases b
    · exact ⟨_, by stepS ht; rw [sbind h1]; rfl, fun h => by cases h with | neg h => exact ((h2 h).wrap _).fix m⟩
    · exact ⟨_, by stepC ht; rw [sbind h1]; rfl, fun h => by cases h with | neg h => exact ((h2 h).wrap _).fix m⟩
  | label _ ih =>
    intro b t ht st
    obtain ⟨v, h1, h2⟩ := ih b _ ht st
    cases b
    · exact ⟨_, by stepS ht; rw [sbind h1]; rfl, fun h => by cases h with | label h => exact (((h2 h).wrap _).label _).fix m⟩
    · exact ⟨_, by stepC ht; rw [sbind h1]; rfl, fun h => by cases h with | label h => exact (((h2 h).wrap _).label _).fix m⟩
  | and _ ih =>
    intro b t ht st
    cases b
    · obtain ⟨v, h1, h2⟩ := fine_and [] ih t ht st
      exact ⟨_, by stepS ht; rw [sbind h1]; rfl, fun h => by cases h with | andOne h h' => exact (h2 ⟨_, h, h'⟩).fix m⟩
    · obtain ⟨vs, h1, h2⟩ := fine_list ih true t ht st
      refine ⟨_, by stepC ht; rw [sbind h1]; rfl, fun h => ?_⟩
      cases h with
      | andAll h =>
        obtain ⟨ls, h3, h4⟩ := all_good (h2 h)
        rw [h3]
        exact (disjs_good (cartesian_ne h4)).fix m
  | or _ ih =>
    intro b t ht st
    cases b
    · obtain ⟨vs, h1, h2⟩ := fine_list ih false t ht st
      refine ⟨_, by stepS ht; rw [sbind h1]; rfl, fun h => ?_⟩
      cases h with
      | orAll h =>
        obtain ⟨ls, h3, h4⟩ := all_good (h2 h)
        rw [h3]
        have h5 := cartesian_ne h4
        cases hc : cartesian ls with
        | nil => exact absurd hc h5
        | cons a l => exact ⟨_, _, by simp only [Verdict.map, hc, List.map_cons, fixSols]; rfl⟩
    · obtain ⟨v, h1, h2⟩ := fine_or [] ih t ht st
      exact ⟨_, by stepC ht; rw [sbind h1]; rfl, fun h => by cases h with | orOne h h' => exact (h2 ⟨_, h, h'⟩).fix m⟩
  | imp _ _ ih1 ih2 =>
    intro b t ht st
    obtain ⟨v, h1, h2⟩ := ih1 (!b) _ ht.neg st
    obtain ⟨w, h3, h4⟩ := ih2 b _ ht st
    cases b
    · refine ⟨_, by stepS ht; rw [sbind h1, sbind h3]; rfl, fun h => ?_⟩
      cases h with
      | impAll h h' =>
        obtain ⟨a, l, rfl⟩ := h2 h
        obtain ⟨a', l', rfl⟩ := h4 h'
        exact ⟨_, _, rfl⟩
    · refine ⟨_, by stepC ht; rw [sbind h3, sbind h1]; rfl, fun h => ?_⟩
      cases h with
      | impL h => exact (((h2 h).wrap _).filter _).disjL.fix m
      | impR h => exact (((h4 h).wrap _).filter _).disjR.fix m

end AuxRules
