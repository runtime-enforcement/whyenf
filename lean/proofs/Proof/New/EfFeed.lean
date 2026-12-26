/-
  **`Tool.feed` on `.ef` programs is the loop** (`ef_feed`): for what the loader makes of a `.ef` file, `Tool.start`, `restart` and
  `Tool.feed` of the Rust library do what the loop of `Spec/Tool.lean` (`Gen.start`, `Gen.resumes`, `Gen.turns`) does, with
  the values of the Rust library. (`RunsEF` is about the same loop with the values of the compiler; that the loop does the same
  with both is not proved here.)
-/
import Proof.New.Feed
import Proof.Named.Bytes.Final
import Efc.EfLoad

namespace EnfflashVerified.New
open Aeneas Aeneas.Std Result enfflash_core EnfflashCore Gen
open Named (Same bytes outcome)
open value (Value)
open Classical

/-- What the loader writes, the tool reads. -/
theorem ef_reads {s : Efc.EF.Src.Source} {c : Efc.Core.Compiled} (h : Efc.EfLoad.Loads s c) {P : alloc.vec.Vec U8 × alloc.vec.Vec U8}
    (h1 : P.1.val = bytes c.program) (h2 : P.2.val = bytes c.tables) : ∃ T N, Reads P c T N ∧ Same T c ∧ NamesOf T N := by
  obtain ⟨l, -, hchk⟩ := h
  obtain ⟨rfl, -, hck1, hck2, hck3, -, hck5⟩ := Gen.checked_ok hchk
  obtain ⟨v, T, hv, ht, hs⟩ := Gen.Bytes.load_tables hck1 hck2 hck3 rfl hck5
  obtain rfl : P.2 = v := Result.ok_injective ((vecOf_eq h2).symm.trans hv)
  obtain ⟨N, hN, hn⟩ := names_tot T
  exact ⟨T, N, ⟨h1, h2, by rw [deref_slice]; exact ht, hN⟩, hs, hn⟩

/-- **The tool on a `.ef` program**: its start, a stop with a new start, and an entry are those of the loop. -/
theorem ef_feed {s : Efc.EF.Src.Source} {c : Efc.Core.Compiled} (h : Efc.EfLoad.Loads s c) {P : alloc.vec.Vec U8 × alloc.vec.Vec U8}
    (h1 : P.1.val = bytes c.program) (h2 : P.2.val = bytes c.tables) :
    ∃ T N, Same T c ∧ NamesOf T N ∧ ∀ {F : Type} (I : tool.Funs F) (funs : F) (label : Bool),
      Agree (mk T N) (accepted (tool.Tool.start Rows P label)) (outcome (Gen.start (host I funs T N) c label)) ∧
      (∀ k e, Agree (mk T N) (restart P label k (mk T N e)) (Gen.resumes (host I funs T N) c label k e)) ∧
      ∀ (stops : ℕ → ℕ) (inp : ℕ → Gen.Entry Value) (m : ℕ) (d : Gen.Tool Value),
        turns (host I funs T N) c label stops inp m = .ok d → Quiet d.enf → d.enf.names = T.names →
        ∀ e, Gen.resumes (host I funs T N) c label (stops d.begun) d.enf = .ok e →
        ∀ ts evs time, inp d.begun = entry ts evs → u64Of ts = ok time →
          FeedRes I funs c T N label stops inp ⟨d.enf, d.begun + 1, d.outs⟩ [] (tool.Tool.feed Rows I (mk T N e) funs time evs) := by
  obtain ⟨T, N, hR, hS, hN⟩ := ef_reads h h1 h2
  exact ⟨T, N, hS, hN, fun I funs label => ⟨start_agree I funs hR label, restart_agree I funs hR label,
    fun stops inp m d hd hq hn e he ts evs time hi ht => feed_sim I funs hR hd hq hn he hi ht⟩⟩

end EnfflashVerified.New
