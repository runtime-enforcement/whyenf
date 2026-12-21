/-
  For a program that passes the check: the windows are those of tables (`WindowsAre`), and
  the rules cause and suppress events with the right number of arguments (`RuleOk`).
-/
import Proof.Good

namespace EnfflashVerified
open Aeneas Aeneas.Std enfflash_core enfflash_core.eval enfflash_core.engine EnfflashCore
open Efc.Core (Loaded)

variable {R : Type} (S : Sem V) (cells : R → List V) (table : ℕ → table.Table V R) {l : Loaded}
  {prog : engine.Program V} {kinds : List (eval.Relation V R)}

theorem liftWindow_some {w : ℕ × ℕ × Option ℕ} {w' : U32 × U64 × Option U64}
    (h : liftWindow w = some w') :
    u32 w.1 = some w'.1 ∧ w'.2.1.val = w.2.1 ∧ (∀ b ∈ w'.2.2, ∃ b₀ ∈ w.2.2, b.val = b₀) := by
  simp only [liftWindow, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at h
  obtain ⟨p, hp, a, ha, b, hb, rfl⟩ := h
  refine ⟨hp, u64_some ha, fun b' hb' => ?_⟩
  cases hw : w.2.2 with
  | none => rw [hw] at hb; simp [liftOpt] at hb; subst hb; cases hb'
  | some b₀ =>
    rw [hw] at hb
    simp only [liftOpt, Option.map_eq_map, Option.map_eq_some_iff] at hb
    obtain ⟨b₁, hb₁, rfl⟩ := hb
    cases hb'
    exact ⟨b₀, rfl, u64_some hb₁⟩

theorem windowsAre (hok : Efc.Check.ok l = true) (hp : liftProgram l.prog = some prog)
    {ws : List (U32 × U64 × Option U64)} (hw : l.windows.mapM liftWindow = some ws) :
    WindowsAre (setupOf S cells l prog kinds ws) ws := by
  have P := passes hok
  have hf := mapM_some hw
  obtain ⟨hdefs, _, _⟩ := liftProgram_some hp
  -- the windows of the engine are for distinct tables
  have hnd : (ws.map (·.1)).Nodup := by
    have h1 := P.winNodup
    have hf' : List.Forall₂ (fun n x => u32 n = some x) (l.windows.map (·.1)) (ws.map (·.1)) := by
      rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
      exact hf.imp fun _ _ h => (liftWindow_some h).1
    clear hw hf
    generalize l.windows.map (·.1) = A at h1 hf'
    generalize ws.map (·.1) = B at hf'
    induction hf' with
    | nil => exact .nil
    | @cons a b l₁ l₂ hab _ ih =>
      rw [List.nodup_cons] at h1 ⊢
      refine ⟨fun hb => h1.1 ?_, ih h1.2⟩
      obtain ⟨a', ha', h'⟩ := forall₂_mem_right ‹List.Forall₂ _ l₁ l₂› hb
      rw [← (u32_inj hab h').1 rfl] at ha'; exact ha'
  have hfind : ∀ w ∈ ws, ws.find? (·.1 == w.1) = some w := by
    intro w hw'
    obtain ⟨i, hi⟩ := List.getElem?_of_mem hw'
    rw [List.find?_eq_some_iff_getElem]
    refine ⟨by simp, i, (List.getElem?_eq_some_iff.1 hi).1, (List.getElem?_eq_some_iff.1 hi).2, ?_⟩
    intro j hj
    have hji : j < ws.length := by have := (List.getElem?_eq_some_iff.1 hi).1; omega
    have hne : ws[j].1 ≠ w.1 := by
      intro he
      have := (List.nodup_iff_injective_get.1 hnd)
      have hlt : j < (ws.map (·.1)).length := by simp; omega
      have hlti : i < (ws.map (·.1)).length := by simp; exact (List.getElem?_eq_some_iff.1 hi).1
      have := this (a₁ := ⟨j, hlt⟩) (a₂ := ⟨i, hlti⟩) (by simp [he, (List.getElem?_eq_some_iff.1 hi).2])
      simp at this; omega
    simpa using hne
  refine ⟨fun w hw' => ⟨?_, ?_, ?_⟩, fun p xs a r hd hne => ?_⟩
  · obtain ⟨w₀, hw₀, hl⟩ := forall₂_mem_right hf hw'
    obtain ⟨hp1, _, _⟩ := liftWindow_some hl
    obtain ⟨⟨d₀, hd₀, cols, a, r, rfl⟩, _⟩ := P.winTables w₀ hw₀
    obtain ⟨d, hd, hdd⟩ := forall₂_mem_left hdefs hd₀
    cases defLift hdd with
    | table h1 _ _ _ =>
      rw [hp1] at h1; cases h1
      exact ⟨_, _, _, hd⟩
  · intro b hb
    obtain ⟨w₀, hw₀, hl⟩ := forall₂_mem_right hf hw'
    obtain ⟨_, ha, hb'⟩ := liftWindow_some hl
    obtain ⟨b₀, hb₀, hbb⟩ := hb' b hb
    rw [ha, hbb]
    exact (P.winTables w₀ hw₀).2 b₀ hb₀
  · show winOf ws w.1 = _
    unfold winOf; rw [hfind w hw']; rfl
  · show winOf ws p = (0, ⊤)
    unfold winOf
    rw [List.find?_eq_none.2 (fun w hw' => by simpa using hne w hw')]

theorem ruleOk (hok : Efc.Check.ok l = true) (hp : liftProgram l.prog = some prog)
    (hk : liftRels table l.rels = some kinds) (ws : List (U32 × U64 × Option U64)) :
    ∀ s ∈ prog.sections.val, ∀ r ∈ s.rules.val, RuleOk (setupOf S cells l prog kinds ws) r := by
  have P := passes hok
  obtain ⟨hdefs, hsecs, _⟩ := liftProgram_some hp
  intro s hs r hr
  obtain ⟨s₀, hs₀, hss⟩ := forall₂_mem_right hsecs hs
  simp only [liftSection, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at hss
  obtain ⟨rs, hrs, rfl⟩ := hss
  obtain ⟨r₀, hr₀, hrr⟩ := forall₂_mem_right (liftList_some hrs) hr
  simp only [liftRule, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at hrr
  obtain ⟨e, he, args, hargs, w, _, c, hc, rfl⟩ := hrr
  obtain ⟨hcok, hw, hnd⟩ := P.rules r₀ (by simp only [Efc.Check.rules, List.mem_flatMap]; exact ⟨s₀, hs₀, hr₀⟩)
  have hev := (u32_some he).1
  refine ⟨clauseOk_lift S hc hcok, ⟨?_, fun d hd hn => ?_⟩, ?_⟩
  · show ∃ t, kinds[e.val]? = some (.Rows t)
    rw [hev]
    simp only [Efc.Check.width] at hw
    rcases liftRels_get hk r₀.event with ⟨h1, _⟩ | ⟨rl, k, h1, h2, h3⟩
    · rw [h1] at hw; cases hw
    · rw [h1] at hw
      cases rl with
      | rows => simp only [liftRel, Option.some.injEq] at h3; subst h3; exact ⟨_, h2⟩
      | test => cases hw
      | check => cases hw
  · obtain ⟨d₀, hd₀, hdd⟩ := forall₂_mem_right hdefs hd
    have := (u32_inj (defLift hdd).name he).1 hn
    exact hnd d₀ hd₀ this
  · show (Terms.abs S args).length = (Efc.Check.width l.rels e.val).getD 0
    rw [terms_length S hargs, hev, hw]; rfl

end EnfflashVerified
