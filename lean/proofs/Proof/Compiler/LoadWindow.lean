/-
  The windows the loader gives the engine (`ItemsAcc.windows`): one per table without lag that
  has a window, with the table's number (`items_windows`).
-/
import Proof.Compiler.LoadProg

namespace EnfflashVerified.LoadProof
open Efc Efc.Load

/-- The windows an item adds, with the numbers of `sf`. -/
def winEntries (sf : St) : EF.Item → List (Nat × Nat × Option Nat)
  | .table td =>
    if td.lagged then [] else
    match td.window, sf.numbers.find td.name with
    | some (a, b), some p => [(p, a.toNat, b.map Int.toNat)]
    | _, _ => []
  | _ => []

theorem item_windows {acc acc' : ItemsAcc} {it : EF.Item} {s t sf : St}
    (h : Runs (item acc it) s acc' t) (hs : Ok s) (hf : Step t sf) :
    acc'.windows.toList = acc.windows.toList ++ winEntries sf it := by
  have hst := item_step h
  cases it with
  | table td =>
    simp only [item] at h
    obtain ⟨s', t0, hg, hh⟩ := runs_bind h
    obtain ⟨hs', ht0⟩ := runs_get hg
    subst s' t0
    split at hh
    · exact (runs_throw hh).elim
    obtain ⟨p, t1, h1, h2⟩ := runs_bind hh
    obtain ⟨ht1, hp⟩ := number_le h1
    subst t1
    obtain ⟨cols, t2, h3, h4⟩ := runs_bind h2
    obtain ⟨s2, hcols⟩ := vars_cols (fun c : String × Efc.Ty => c.1) h3 hs
    obtain ⟨ar, t3, h5, h6⟩ := runs_bind h4
    have s3 := clause_step h5
    have hrest : Step t3 t := by
      split at h6
      · split at h6
        · obtain ⟨u, t4, hu, _⟩ := runs_bind h6; exact (runs_throw hu).elim
        · obtain ⟨u, t4, hu, h7⟩ := runs_bind h6
          obtain ⟨-, rfl⟩ := runs_pure hu
          exact pure_step h7
      · split at h6
        · obtain ⟨rr, t4, h7, h8⟩ := runs_bind h6
          exact (pure_step h7).trans (pure_step h8)
        · obtain ⟨cr, t4, h7, h8⟩ := runs_bind h6
          obtain ⟨rr, t5, h9, h10⟩ := runs_bind h8
          exact (removeClause_step h7).trans ((pure_step h9).trans (pure_step h10))
    have hpf : sf.numbers.find td.name = some p :=
      ((s2.trans (s3.trans (hrest.trans hf))) hs).1.numbers _ _ hp
    split at h6
    · rename_i hlag
      split at h6
      · obtain ⟨u, t4, hu, _⟩ := runs_bind h6; exact (runs_throw hu).elim
      · obtain ⟨u, t4, hu, h7⟩ := runs_bind h6
        obtain ⟨rfl, -⟩ := runs_pure h7
        simp [winEntries, hlag]
    · rename_i hlag
      have hlag' : td.lagged = false := by simpa using hlag
      have hw : ∀ acc'' : ItemsAcc, acc''.windows = (match td.window with
          | some (a, b) => acc.windows.push (p, a.toNat, b.map Int.toNat)
          | none => acc.windows) →
          acc''.windows.toList = acc.windows.toList ++ winEntries sf (.table td) := by
        intro acc'' he
        rw [he]; simp only [winEntries, hlag', Bool.false_eq_true, if_false, hpf]
        cases td.window with
        | none => simp
        | some ab => obtain ⟨a, b⟩ := ab; simp
      split at h6
      · obtain ⟨rr, t4, h7, h8⟩ := runs_bind h6
        obtain ⟨rfl, -⟩ := runs_pure h7
        obtain ⟨rfl, -⟩ := runs_pure h8
        exact hw _ rfl
      · obtain ⟨cr, t4, h7, h8⟩ := runs_bind h6
        obtain ⟨rr, t5, h9, h10⟩ := runs_bind h8
        obtain ⟨rfl, -⟩ := runs_pure h9
        obtain ⟨rfl, rfl⟩ := runs_pure h10
        exact hw _ rfl
  | let_ d =>
    simp only [item] at h
    split at h
    · obtain ⟨args, t1, h1, h2⟩ := runs_bind h
      obtain ⟨br, t2, h3, h4⟩ := runs_bind h2
      obtain ⟨p, t3, h5, h6⟩ := runs_bind h4
      obtain ⟨u, t4, h7, h8⟩ := runs_bind h6
      obtain ⟨rfl, rfl⟩ := runs_pure h8
      simp [winEntries]
    · obtain ⟨cols, t1, h1, h2⟩ := runs_bind h
      obtain ⟨br, t2, h3, h4⟩ := runs_bind h2
      obtain ⟨p, t3, h5, h6⟩ := runs_bind h4
      obtain ⟨rfl, rfl⟩ := runs_pure h6
      simp [winEntries]
  | agg d =>
    simp only [item] at h
    obtain ⟨r, t1, h1, h2⟩ := runs_bind h
    obtain ⟨rfl, rfl⟩ := runs_pure h2
    simp [winEntries]
  | top d =>
    simp only [item] at h
    obtain ⟨r, t1, h1, h2⟩ := runs_bind h
    obtain ⟨rfl, rfl⟩ := runs_pure h2
    simp [winEntries]

/-- **The windows of the items**, in order. -/
theorem items_windows : ∀ {its : List EF.Item} {acc acc' : ItemsAcc} {s t sf : St},
    Runs (items its acc) s acc' t → Ok s → Step t sf →
    acc'.windows.toList = acc.windows.toList ++ its.flatMap (winEntries sf)
  | [], acc, acc', s, t, sf, h, hs, hf => by
    simp only [items] at h
    obtain ⟨rfl, rfl⟩ := runs_pure h
    simp
  | it :: its, acc, acc', s, t, sf, h, hs, hf => by
    simp only [items] at h
    obtain ⟨a1, t1, h1, h2⟩ := runs_bind h
    have s1 := item_step h1
    have hok1 := (s1 hs).2.1
    have hst2 := items_step h2
    rw [items_windows h2 hok1 hf, item_windows h1 hs (hst2.trans hf)]
    simp

end EnfflashVerified.LoadProof
