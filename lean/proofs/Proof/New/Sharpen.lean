import Proof.New.LetNames
import Efc.Sharpen

/-! # Reading the future: a stronger formula that does not

The parts `E = EVENTUALLY[0,b] e` of `T` are only read. At the time-point `i`, each is true or false; `T` says which.
`Sharp` is the replacement: `lo = true` gives a lower bound (it implies the formula), `lo = false` an upper one.
`Efc.Pol.go` follows these rules (`go_sharp`, in `SharpenGo`). -/
namespace EnfflashVerified.Sharpen
open MFOTL
open Efc.Pol (Pos Part names)

/-- `A` implies `B`, as far as it matters at the position. -/
def Imp (i : ℕ) : Pos → (ℕ → Prop) → (ℕ → Prop) → Prop
  | .now, A, B => A i → B i
  | .prev, A, B => 0 < i → A (i - 1) → B (i - 1)
  | .late true, A, B => ∀ j ≤ i, A j → ∃ k, j ≤ k ∧ k ≤ i ∧ B k
  | .late false, A, B => ∀ j ≤ i, ¬ B j → ∃ k, j ≤ k ∧ k ≤ i ∧ ¬ A k
  | .any, A, B => ∀ j, A j → B j

def Bound (i : ℕ) (c : Pos) (lo : Bool) (A A' : ℕ → Prop) : Prop := if lo then Imp i c A' A else Imp i c A A'

def upTo (b : Option ℕ) : Interval := ⟨0, b⟩

/-- One version of a let: where it is used, which bound it is, its name and its body. -/
structure Version where
  pos : Pos
  lo : Bool
  nm : String
  body : MFOTL

/-- The names in scope: `plain` ones mean the same in both formulas, `lets r c lo r'` says that `r'` bounds the let `r`, and
    `free` ones have no events yet. -/
structure Scope where
  plain : Set String
  lets : String → Pos → Bool → String → Prop
  free : Set String

def Scope.add (Γ : Scope) (r : String) (vs : List Version) : Scope where
  plain := Γ.plain
  lets q c lo q' := if q = r then ∃ w ∈ vs, w.pos = c ∧ w.lo = lo ∧ w.nm = q' else Γ.lets q c lo q'
  free := {q | q ∈ Γ.free ∧ str q ≠ str r ∧ ∀ w ∈ vs, str q ≠ str w.nm}

def Scope.keep (Γ : Scope) (r : String) : Scope := ⟨insert r Γ.plain, Γ.lets, {q | q ∈ Γ.free ∧ str q ≠ str r}⟩

/-- `LET` of every version, in front of `ψ`. -/
def lets (h : String) (xs : List String) (vs : List Version) (ψ : MFOTL) : MFOTL :=
  vs.foldr (fun w χ => note h (letin w.nm xs w.body χ)) ψ

/-- The parameters say everything: true if the free variables of `φ` are among `xs`. -/
def Local (M : Meaning) (xs : List String) (φ : MFOTL) : Prop :=
  ∀ σ v v' j, xs.map v = xs.map v' → φ.sat M σ v j → φ.sat M σ v' j

inductive Sharp (M : Meaning) (T : List Part) : Scope → Pos → Bool → MFOTL → MFOTL → Prop
  | same {Γ c lo φ} (h : Uses (Γ.plain ∪ Γ.free) φ) : Sharp M T Γ c lo φ φ
  | any {Γ c lo φ φ'} : Sharp M T Γ .any lo φ φ' → Sharp M T Γ c lo φ φ'
  -- the future
  | lower {Γ x} (hx : x ∈ T) : Sharp M T Γ .any true (eventually (upTo x.b) x.e) x.e
  /-- another `EVENTUALLY`, `UNTIL` that may be met now -/
  | early {Γ a χ φ φ'} : Sharp M T Γ .any true φ φ' → Sharp M T Γ .any true («until» (upTo a) χ φ) φ'
  | evAny {Γ lo I φ φ'} : Sharp M T Γ .any lo φ φ' → Sharp M T Γ .any lo (eventually I φ) (eventually I φ')
  | nextAny {Γ lo I φ φ'} : Sharp M T Γ .any lo φ φ' → Sharp M T Γ .any lo (next I φ) (next I φ')
  | upper {Γ φ} : Sharp M T Γ .any false φ top
  | bot {Γ φ} : Sharp M T Γ .any true φ bot
  | nowT {Γ lo x} (hx : x ∈ T) (h : x.t = true) : Sharp M T Γ .now lo (eventually (upTo x.b) x.e) top
  | lateT {Γ x} (hx : x ∈ T) (h : x.t = true) : Sharp M T Γ (.late true) true (eventually (upTo x.b) x.e) top
  | falseE {Γ c lo x} (hx : x ∈ T) (h : x.t = false) (hc : c ≠ .any) : Sharp M T Γ c lo (eventually (upTo x.b) x.e) x.e
  /-- `NEXT` and `EVENTUALLY` in the past that are over -/
  | onceNext {Γ a a' J φ φ'} (ha : 0 < a) : Sharp M T Γ .any false φ φ' →
      Sharp M T Γ .any false (once ⟨a, a'⟩ (next J φ)) (once ⟨0, a'⟩ (and φ' (prev ⟨0, none⟩ top)))
  | onceEv {Γ a a' l d φ φ'} (ha : d < a) : Sharp M T Γ .any false φ φ' →
      Sharp M T Γ .any false (once ⟨a, a'⟩ (eventually ⟨l, some d⟩ φ)) (once ⟨a - d, a'.map (· - l)⟩ φ')
  | prevNext {Γ c lo I J K φ φ'} (hK : ∀ n, n ∈ K ↔ n ∈ I ∧ n ∈ J) (hc : c = .now ∨ c = .any) : Sharp M T Γ c lo φ φ' →
      Sharp M T Γ c lo (prev I (next J φ)) (and φ' (prev K top))
  /-- Notes, and `NOT NOT` -/
  | means {Γ c lo φ φ' χ χ'} : Sharp M T Γ c lo χ χ' → (∀ σ v j, χ.sat M σ v j ↔ φ.sat M σ v j) →
      (∀ σ v j, χ'.sat M σ v j ↔ φ'.sat M σ v j) → Sharp M T Γ c lo φ φ'
  -- the operators
  | pred {Γ c lo r r' ts} (h : Γ.lets r c lo r') : Sharp M T Γ c lo (pred r ts) (pred r' ts)
  | neg {Γ c lo φ φ'} : Sharp M T Γ c.neg (!lo) φ φ' → Sharp M T Γ c lo (neg φ) (neg φ')
  | and {Γ c lo φ φ' ψ ψ'} (hc : c ≠ .late true) : Sharp M T Γ c lo φ φ' → Sharp M T Γ c lo ψ ψ' →
      Sharp M T Γ c lo (and φ ψ) (and φ' ψ')
  | ex {Γ c lo x φ φ'} (hc : c ≠ .late false) : Sharp M T Γ c lo φ φ' → Sharp M T Γ c lo (ex x φ) (ex x φ')
  | prev {Γ lo I φ φ'} : Sharp M T Γ .prev lo φ φ' → Sharp M T Γ .now lo (prev I φ) (prev I φ')
  | prevAny {Γ lo I φ φ'} : Sharp M T Γ .any lo φ φ' → Sharp M T Γ .any lo (prev I φ) (prev I φ')
  | since {Γ lo a φ φ' ψ ψ'} : Sharp M T Γ (.late false) lo φ φ' → Sharp M T Γ (.late true) lo ψ ψ' →
      Sharp M T Γ .now lo (since (upTo a) φ ψ) (since (upTo a) φ' ψ')
  | sinceL {Γ lo I φ φ' ψ ψ'} : Sharp M T Γ (.late false) lo φ φ' → Sharp M T Γ .any lo ψ ψ' →
      Sharp M T Γ .now lo (since I φ ψ) (since I φ' ψ')
  | sinceAny {Γ lo I φ φ' ψ ψ'} : Sharp M T Γ .any lo φ φ' → Sharp M T Γ .any lo ψ ψ' →
      Sharp M T Γ .any lo (since I φ ψ) (since I φ' ψ')
  | onceLate {Γ lo a φ φ'} : Sharp M T Γ (.late true) lo φ φ' →
      Sharp M T Γ (.late true) lo (once (upTo a) φ) (once (upTo a) φ')
  /-- An obligation in the past is met at once. -/
  | drop {Γ a φ ψ ψ'} : Sharp M T Γ .now true ψ ψ' → Sharp M T Γ .now true (since (upTo a) φ ψ) ψ'
  /-- A let that does not read the future stays. -/
  | letSame {Γ c lo r xs φ ψ ψ'} (hr : r ∈ Γ.free) (hu : Uses (Γ.plain ∪ Γ.free) φ) :
      Sharp M T (Γ.keep r) c lo ψ ψ' → Sharp M T Γ c lo (letin r xs φ ψ) (letin r xs φ ψ')
  /-- A let gets a version for each position and bound. -/
  | letin {Γ c lo h r xs φ ψ ψ'} (vs : List Version) (hr : r ∈ Γ.free)
      (hv : ∀ w ∈ vs, w.nm ∈ Γ.free ∧ ∀ q ∈ names w.body, ∀ w' ∈ vs, str q ≠ str w'.nm) (hd : vs.Pairwise (fun w w' => str w.nm ≠ str w'.nm))
      (hl : ∀ w ∈ vs, w.pos = .late false → Local M xs φ ∧ Local M xs w.body)
      (hb : ∀ w ∈ vs, Sharp M T Γ w.pos w.lo φ w.body) :
      Sharp M T (Γ.add r vs) c lo ψ ψ' → Sharp M T Γ c lo (letin r xs φ ψ) (lets h xs vs ψ')

/-! ## Proof -/

variable {M : Meaning} {i : ℕ}

theorem Imp.of_any {c A B} (h : ∀ j, A j → B j) : Imp i c A B := by
  cases c with
  | late s => cases s with
    | true => exact fun j hj ha => ⟨j, le_rfl, hj, h j ha⟩
    | false => exact fun j hj hb => ⟨j, le_rfl, hj, fun ha => hb (h j ha)⟩
  | now => exact h i
  | prev => exact fun _ => h _
  | any => exact h

theorem Bound.of_iff {c lo A B} (h : ∀ j, A j ↔ B j) : Bound i c lo A B := by
  cases lo
  · exact Imp.of_any fun j => (h j).1
  · exact Imp.of_any fun j => (h j).2

theorem Bound.neg {c lo A B} (h : Bound i c.neg (!lo) A B) : Bound i c lo (fun j => ¬ A j) (fun j => ¬ B j) := by
  cases lo <;> cases c with
  | late s => cases s <;> simpa [Bound, Imp, Pos.neg] using h
  | _ => simp only [Bound, Imp, Pos.neg, Bool.not_true, Bool.not_false, if_true, if_false, Bool.false_eq_true] at h ⊢; tauto

theorem Bound.and {c lo A A' B B'} (hc : c ≠ .late true) (h : Bound i c lo A A') (g : Bound i c lo B B') :
    Bound i c lo (fun j => A j ∧ B j) (fun j => A' j ∧ B' j) := by
  cases c with
  | late s => cases s with
    | true => exact absurd rfl hc
    | false =>
      have key : ∀ {A A' B B' : ℕ → Prop}, Imp i (.late false) A A' → Imp i (.late false) B B' →
          Imp i (.late false) (fun j => A j ∧ B j) (fun j => A' j ∧ B' j) := fun h g j hj hn => by
        rcases not_and_or.1 hn with hn | hn
        · obtain ⟨k, h1, h2, h3⟩ := h j hj hn; exact ⟨k, h1, h2, fun x => h3 x.1⟩
        · obtain ⟨k, h1, h2, h3⟩ := g j hj hn; exact ⟨k, h1, h2, fun x => h3 x.2⟩
      cases lo
      · exact key h g
      · exact key h g
  | _ =>
    cases lo <;> simp only [Bound, Imp, if_true, if_false, Bool.false_eq_true] at h g ⊢
    all_goals first | exact fun j x => ⟨h j x.1, g j x.2⟩ | exact fun x => ⟨h x.1, g x.2⟩

theorem Bound.ex {α} {c lo} {A A' : α → ℕ → Prop} (hc : c ≠ .late false) (h : ∀ d, Bound i c lo (A d) (A' d)) :
    Bound i c lo (fun j => ∃ d, A d j) (fun j => ∃ d, A' d j) := by
  cases c with
  | late s => cases s with
    | false => exact absurd rfl hc
    | true =>
      cases lo <;> simp only [Bound, Imp, if_true, if_false, Bool.false_eq_true] at h ⊢ <;> rintro j hj ⟨d, hd⟩ <;>
        obtain ⟨k, h1, h2, h3⟩ := h d j hj hd <;> exact ⟨k, h1, h2, d, h3⟩
  | _ =>
    cases lo <;> simp only [Bound, Imp, if_true, if_false, Bool.false_eq_true] at h ⊢
    all_goals first
      | exact fun j ⟨d, x⟩ => ⟨d, h d j x⟩
      | exact fun ⟨d, x⟩ => ⟨d, h d x⟩

def Since (τ : ℕ → ℕ) (I : Interval) (A B : ℕ → Prop) (i : ℕ) : Prop :=
  ∃ j ≤ i, τ i - τ j ∈ I ∧ B j ∧ ∀ k, j < k → k ≤ i → A k

theorem mem_upTo {n m b} (h : n ∈ upTo b) (hm : m ≤ n) : m ∈ upTo b :=
  ⟨Nat.zero_le _, fun x hx => hm.trans (h.2 x hx)⟩

/-- The left part. -/
theorem since_left {τ I} {A A' B : ℕ → Prop} (h : Imp i (.late false) A A') (hs : Since τ I A B i) : Since τ I A' B i := by
  obtain ⟨j, hj, ht, hB, hA⟩ := hs
  refine ⟨j, hj, ht, hB, fun k h1 h2 => ?_⟩
  by_contra hn
  obtain ⟨m, h3, h4, h5⟩ := h k h2 hn
  exact h5 (hA m (h1.trans_le h3) h4)

/-- The right part. -/
theorem since_right {τ : ℕ → ℕ} (hτ : Monotone τ) {a} {A B B' : ℕ → Prop} (h : Imp i (.late true) B B')
    (hs : Since τ (upTo a) A B i) : Since τ (upTo a) A B' i := by
  obtain ⟨j, hj, ht, hB, hA⟩ := hs
  obtain ⟨m, h3, h4, h5⟩ := h j hj hB
  exact ⟨m, h4, mem_upTo ht (Nat.sub_le_sub_left (hτ h3) _), h5, fun k h1 h2 => hA k (h3.trans_lt h1) h2⟩

theorem once_late {τ : ℕ → ℕ} (hτ : Monotone τ) {a} {B B' : ℕ → Prop} (h : Imp i (.late true) B B') :
    Imp i (.late true) (Since τ (upTo a) (fun _ => True) B) (Since τ (upTo a) (fun _ => True) B') := by
  rintro j hj ⟨l, hl, ht, hB, -⟩
  obtain ⟨m, h1, h2, h3⟩ := h l (hl.trans hj) hB
  rcases le_total m j with hm | hm
  · exact ⟨j, le_rfl, hj, m, hm, mem_upTo ht (Nat.sub_le_sub_left (hτ h1) _), h3, fun _ _ _ => trivial⟩
  · exact ⟨m, hm, h2, m, le_rfl, mem_upTo ht (by simp), h3, fun _ _ _ => trivial⟩

/-- The two traces that the formulas are read on. -/
structure Env (i : ℕ) (Γ : Scope) (σ σ' : Trace) : Prop where
  time : σ.τ = σ'.τ
  plain : ∀ r ∈ Γ.plain, ∀ a j, (str r, a) ∈ σ.D j ↔ (str r, a) ∈ σ'.D j
  lets : ∀ r c lo r', Γ.lets r c lo r' → ∀ a, Bound i c lo (fun j => (str r, a) ∈ σ.D j) (fun j => (str r', a) ∈ σ'.D j)
  free : ∀ r ∈ Γ.free, ∀ a j, (str r, a) ∉ σ.D j ∧ (str r, a) ∉ σ'.D j
  apart : ∀ r ∈ Γ.free, (∀ q ∈ Γ.plain, str q ≠ str r) ∧ ∀ q c lo q', Γ.lets q c lo q' → str q ≠ str r ∧ str q' ≠ str r

/-- The trace with all the versions. -/
def exts (M : Meaning) (σ₀ : Trace) (xs : List String) : List Version → Trace → Trace
  | [], σ => σ
  | w :: vs, σ => exts M σ₀ xs vs (ext M σ w.nm xs w.body σ₀)

theorem exts_time {σ₀ xs} : ∀ {vs σ}, (exts M σ₀ xs vs σ).τ = σ.τ
  | [], _ => rfl
  | w :: vs, σ => exts_time (vs := vs) (σ := ext M σ w.nm xs w.body σ₀)

theorem mem_exts {σ₀ xs q a j} : ∀ {vs σ}, (str q, a) ∈ (exts M σ₀ xs vs σ).D j ↔
    (str q, a) ∈ σ.D j ∨ ∃ w ∈ vs, str q = str w.nm ∧ ∃ v', a.val = xs.map v' ∧ w.body.sat M σ₀ v' j
  | [], σ => by simp [exts]
  | w :: vs, σ => by rw [exts, mem_exts, mem_ext]; simp [or_assoc]

theorem sat_lets {h σ₀ xs ψ v} : ∀ {vs : List Version} {σ : Trace}, σ.τ = σ₀.τ →
    (∀ w ∈ vs, ∀ r ∈ names w.body, ∀ a j, (str r, a) ∈ σ.D j ↔ (str r, a) ∈ σ₀.D j) →
    (∀ w ∈ vs, ∀ q ∈ names w.body, ∀ w' ∈ vs, str q ≠ str w'.nm) →
    ∀ j, (lets h xs vs ψ).sat M σ v j ↔ ψ.sat M (exts M σ₀ xs vs σ) v j
  | [], _, _, _, _, _ => Iff.rfl
  | w :: vs, σ, ht, hP, hv, j => by
      have : ext M σ w.nm xs w.body σ = ext M σ w.nm xs w.body σ₀ := by
        unfold ext; congr; funext j
        simp only [uses_sat (P := {q | q ∈ names w.body}) (φ := w.body) (fun _ h => h) ht (hP w (by simp))]
      show (lets h xs vs ψ).sat M (ext M σ w.nm xs w.body σ) v j ↔ _
      rw [this]
      exact sat_lets (vs := vs) (σ := ext M σ w.nm xs w.body σ₀) ht
        (fun w' h r hr a j => by rw [mem_ext, ← hP w' (by simp [h]) r hr]; simp [hv w' (by simp [h]) r hr w (by simp)])
        (fun w' h q hq w'' h' => hv w' (by simp [h]) q hq w'' (by simp [h'])) j

theorem Bound.congr {c lo} {A A' B B' : ℕ → Prop} (h : Bound i c lo A A') (hA : ∀ j, A j ↔ B j) (hB : ∀ j, A' j ↔ B' j) :
    Bound i c lo B B' := by
  obtain rfl : A = B := funext fun j => propext (hA j)
  obtain rfl : A' = B' := funext fun j => propext (hB j)
  exact h

theorem Env.same {Γ : Scope} {σ σ' : Trace} (H : Env i Γ σ σ') : ∀ r ∈ Γ.plain ∪ Γ.free, ∀ a j,
    (str r, a) ∈ σ.D j ↔ (str r, a) ∈ σ'.D j :=
  fun r hr a j => hr.elim (fun hr => H.plain r hr a j) fun hr => iff_of_false (H.free r hr a j).1 (H.free r hr a j).2

/-- The traces after a let and its versions. -/
theorem Env.add {Γ : Scope} {σ σ' : Trace} (H : Env i Γ σ σ') {r xs φ} {vs : List Version} (hr : r ∈ Γ.free)
    (hl : ∀ w ∈ vs, w.pos = .late false → Local M xs φ ∧ Local M xs w.body) (hv : ∀ w ∈ vs, w.nm ∈ Γ.free) (hd : vs.Pairwise fun w w' => str w.nm ≠ str w'.nm)
    (hb : ∀ w ∈ vs, ∀ v, Bound i w.pos w.lo (fun j => φ.sat M σ v j) (fun j => w.body.sat M σ' v j)) :
    Env i (Γ.add r vs) (ext M σ r xs φ σ) (exts M σ' xs vs σ') where
  time := H.time.trans exts_time.symm
  plain q hq a j := by
    rw [mem_ext, mem_exts, H.plain q hq]
    have h1 : str q ≠ str r := (H.apart r hr).1 q hq
    have h2 : ∀ w ∈ vs, str q ≠ str w.nm := fun w hw => (H.apart _ (hv w hw)).1 q hq
    constructor
    · rintro (h | ⟨h, _⟩)
      exacts [.inl h, absurd h h1]
    · rintro (h | ⟨w, hw, h, _⟩)
      exacts [.inl h, absurd h (h2 w hw)]
  lets q c lo q' h a := by
    by_cases hq : q = r
    · subst hq
      simp only [Scope.add, if_true] at h
      obtain ⟨w, hw, rfl, rfl, rfl⟩ := h
      have key : Bound i w.pos w.lo (fun j => ∃ v', a.val = xs.map v' ∧ φ.sat M σ v' j)
          (fun j => ∃ v', a.val = xs.map v' ∧ w.body.sat M σ' v' j) := by
        by_cases hp : w.pos = .late false
        · obtain ⟨l1, l2⟩ := hl w hw hp
          by_cases hx : ∃ v', a.val = xs.map v'
          · obtain ⟨u, hu⟩ := hx
            exact (hb w hw u).congr (fun j => ⟨fun h => ⟨u, hu, h⟩, fun ⟨v', h1, h2⟩ => l1 _ _ _ _ (h1.symm.trans hu) h2⟩)
              fun j => ⟨fun h => ⟨u, hu, h⟩, fun ⟨v', h1, h2⟩ => l2 _ _ _ _ (h1.symm.trans hu) h2⟩
          · exact Bound.of_iff fun j => ⟨fun ⟨v', h, _⟩ => absurd ⟨v', h⟩ hx, fun ⟨v', h, _⟩ => absurd ⟨v', h⟩ hx⟩
        · refine Bound.ex hp fun v' => ?_
          by_cases hx : a.val = xs.map v'
          · simpa only [hx, true_and] using hb w hw v'
          · exact Bound.of_iff fun j => by simp [hx]
      refine key.congr (fun j => ?_) (fun j => ?_)
      · rw [mem_ext]; exact ⟨fun h => .inr ⟨rfl, h⟩, fun h => h.elim (fun h => absurd h (H.free _ hr a j).1) (·.2)⟩
      · rw [mem_exts]
        refine ⟨fun h => .inr ⟨w, hw, rfl, h⟩, fun h => h.elim (fun h => absurd h (H.free _ (hv w hw) a j).2) ?_⟩
        rintro ⟨w', hw', he, h⟩
        obtain rfl : w = w' := by
          by_contra hne
          have hs : Std.Symm fun w w' : Version => str w.nm ≠ str w'.nm := ⟨fun _ _ h => h.symm⟩
          exact hd.forall hw hw' hne he
        exact h
    · simp only [Scope.add, if_neg hq] at h
      have h1 := ((H.apart r hr).2 q c lo q' h).1
      have h2 : ∀ w ∈ vs, str q' ≠ str w.nm := fun w hw => ((H.apart _ (hv w hw)).2 q c lo q' h).2
      refine (H.lets q c lo q' h a).congr (fun j => ?_) (fun j => ?_)
      · rw [mem_ext]; simp [h1]
      · rw [mem_exts]; exact ⟨.inl, fun h => h.elim id fun ⟨w, hw, he, _⟩ => absurd he (h2 w hw)⟩
  free q hq a j := by
    obtain ⟨h0, h1, h2⟩ := hq
    rw [mem_ext, mem_exts]
    have := H.free q h0 a j
    exact ⟨fun h => h.elim this.1 fun h => h1 h.1, fun h => h.elim this.2 fun ⟨w, hw, he, _⟩ => h2 w hw he⟩
  apart q hq := by
    obtain ⟨h0, h1, h2⟩ := hq
    refine ⟨(H.apart q h0).1, fun p c lo p' h => ?_⟩
    by_cases hp : p = r
    · subst hp
      simp only [Scope.add, if_true] at h
      obtain ⟨w, hw, rfl, rfl, rfl⟩ := h
      exact ⟨h1.symm, (h2 w hw).symm⟩
    · simp only [Scope.add, if_neg hp] at h
      exact (H.apart q h0).2 p c lo p' h

theorem Env.keep {Γ : Scope} {σ σ' : Trace} (H : Env i Γ σ σ') {r xs φ} (hr : r ∈ Γ.free) (hu : Uses (Γ.plain ∪ Γ.free) φ) :
    Env i (Γ.keep r) (ext M σ r xs φ σ) (ext M σ' r xs φ σ') where
  time := H.time
  plain q hq a j := by
    rw [mem_ext, mem_ext]
    simp only [uses_sat hu H.time H.same]
    rcases hq with rfl | hq
    · simp [H.free _ hr a j]
    · rw [H.plain q hq]
  lets q c lo q' h a := by
    have h1 := (H.apart r hr).2 q c lo q' h
    exact (H.lets q c lo q' h a).congr (fun j => by rw [mem_ext]; simp [h1.1]) fun j => by rw [mem_ext]; simp [h1.2]
  free q hq a j := by
    rw [mem_ext, mem_ext]; simp [H.free q hq.1 a j, hq.2]
  apart q hq := by
    refine ⟨fun p hp => ?_, (H.apart q hq.1).2⟩
    rcases hp with rfl | hp
    exacts [hq.2.symm, (H.apart q hq.1).1 p hp]

theorem Uses.mono {P Q : Set String} (h : P ⊆ Q) {φ : MFOTL} (h1 : Uses P φ) : Uses Q φ := fun q hq => h (h1 q hq)

theorem Uses.ev {P : Set String} {e b} (h : Uses P e) : Uses P (eventually (upTo b) e) :=
  fun q hq => h q (by simpa [eventually, names] using hq)

variable {b : Option ℕ} {e : MFOTL} {T : List Part}

/-- If `E` holds at `j`, it holds at `i`, or `e` held in between. -/
theorem later {σ : Trace} {v j} (hj : j ≤ i) (h : (eventually (upTo b) e).sat M σ v j) :
    (eventually (upTo b) e).sat M σ v i ∨ ∃ k, j ≤ k ∧ k ≤ i ∧ e.sat M σ v k := by
  obtain ⟨m, h1, h2, h3, -⟩ := h
  rcases le_total m i with hm | hm
  · exact .inr ⟨m, h1, hm, h3⟩
  · exact .inl ⟨m, hm, mem_upTo h2 (Nat.sub_le_sub_left (σ.mono hj) _), h3, fun _ _ _ => trivial⟩

theorem now_sat {σ : Trace} {v j} (h : e.sat M σ v j) : (eventually (upTo b) e).sat M σ v j :=
  ⟨j, le_rfl, by simpa using mem_upTo (n := 0) (b := b) ⟨le_rfl, by simp⟩ le_rfl, h, fun _ h1 h2 => absurd h1 (not_le.2 h2)⟩

/-- **The replacement is a bound.** -/
theorem Sharp.bound {Γ c lo φ φ'} (h : Sharp M T Γ c lo φ φ') : ∀ {σ σ' : Trace}, Env i Γ σ σ' →
    (∀ x ∈ T, Uses Γ.plain x.e) → (∀ x ∈ T, ∀ v, x.t = true ↔ (eventually (upTo x.b) x.e).sat M σ v i) → ∀ v, Bound i c lo (φ.sat M σ v) (φ'.sat M σ' v) := by
  induction h with
  | same h =>
    exact fun {σ σ'} H _ _ v => Bound.of_iff (uses_sat h H.time H.same v)
  | any _ ih =>
    exact fun {σ σ'} H he ht v => by
      have := ih H he ht v
      rename_i lo _ _ _
      cases lo <;> exact Imp.of_any this
  | lower hx =>
    exact fun {σ σ'} H he _ v j h => now_sat ((uses_sat (he _ hx) H.time H.plain v j).2 h)
  | @early Γ a χ φ φ' _ ih =>
    exact fun {σ σ'} H he ht v j h => ⟨j, le_rfl, mem_upTo (n := 0) (by simp [upTo, Membership.mem]) (by simp),
      ih H he ht v j h, fun k h1 h2 => absurd h1 (not_le.2 h2)⟩
  | @evAny Γ lo I φ φ' _ ih =>
    exact fun {σ σ'} H he ht v => by
      have h1 := ih H he ht v
      cases lo
      · exact fun _ ⟨j, x, y, z, w⟩ => ⟨j, x, H.time ▸ y, h1 _ z, w⟩
      · exact fun _ ⟨j, x, y, z, w⟩ => ⟨j, x, H.time ▸ y, h1 _ z, w⟩
  | @nextAny Γ lo I φ φ' _ ih =>
    exact fun {σ σ'} H he ht v => by
      have h1 := ih H he ht v
      cases lo
      · exact fun _ ⟨x, y⟩ => ⟨h1 _ x, H.time ▸ y⟩
      · exact fun _ ⟨x, y⟩ => ⟨h1 _ x, H.time ▸ y⟩
  | upper =>
    exact fun {σ σ'} _ _ _ _ _ _ => trivial
  | bot =>
    exact fun {σ σ'} _ _ _ _ _ h => absurd trivial h
  | @nowT Γ lo x hx h =>
    exact fun {σ σ'} _ _ ht v => by
      cases lo
      · exact fun _ => trivial
      · exact fun _ => (ht x hx v).1 h
  | lateT hx h =>
    exact fun _ _ ht v j hj _ => ⟨i, hj, le_rfl, (ht _ hx v).1 h⟩
  | @falseE Γ c lo x hx h hc =>
    exact fun {σ σ'} H he ht v => by
      have hu := uses_sat (M := M) (he x hx) H.time H.plain v
      have hn : ¬ (eventually (upTo x.b) x.e).sat M σ v i := fun y => by have := (ht x hx v).2 y; simp [h] at this
      cases lo
      · cases c with
        | any => exact absurd rfl hc
        | now => exact fun x => absurd x hn
        | prev =>
          exact fun hi x => (later (Nat.sub_le i 1) x).elim (absurd · hn) fun ⟨k, h1, h2, h3⟩ => by
            rcases Nat.lt_or_ge k i with h4 | h4
            · obtain rfl : k = i - 1 := by omega
              exact (hu _).1 h3
            · obtain rfl : k = i := by omega
              exact absurd (now_sat h3) hn
        | late s => cases s with
          | true => exact fun j hj x => (later hj x).elim (absurd · hn) fun ⟨k, h1, h2, h3⟩ => ⟨k, h1, h2, (hu _).1 h3⟩
          | false => exact fun j hj _ => ⟨i, hj, le_rfl, hn⟩
      · exact Imp.of_any fun j x => now_sat ((hu j).2 x)
  | @onceNext Γ a a' J φ φ' ha _ ih =>
    exact fun {σ σ'} H he ht v j h => by
      have h1 := ih H he ht v
      obtain ⟨k, hk, hs, ⟨h2, _⟩, -⟩ := h
      have hlt : k < j := lt_of_le_of_ne hk (by rintro rfl; have := hs.1; simp at this; omega)
      refine ⟨k + 1, hlt, H.time ▸ ⟨Nat.zero_le _, fun x hx => ?_⟩,
        ⟨h1 _ h2, Nat.succ_pos _, trivial, Nat.zero_le _, by simp⟩, fun _ _ _ => trivial⟩
      exact (Nat.sub_le_sub_left (σ.mono (Nat.le_succ k)) _).trans (hs.2 x hx)
  | @onceEv Γ a a' l d φ φ' ha _ ih =>
    exact fun {σ σ'} H he ht v j h => by
      have hφ := ih H he ht v
      obtain ⟨m, hj, ht, ⟨k, hk, hs, he, -⟩, -⟩ := h
      have h1 : a ≤ σ.τ j - σ.τ m := ht.1
      have h2 : l ≤ σ.τ k - σ.τ m := hs.1
      have h3 : σ.τ k - σ.τ m ≤ d := hs.2 d rfl
      have h4 := σ.mono hk
      have hki : k ≤ j := by by_contra hn; have := σ.mono (le_of_not_ge hn); omega
      refine ⟨k, hki, H.time ▸ ⟨show a - d ≤ _ by omega, fun x hx => ?_⟩, hφ _ he, fun _ _ _ => trivial⟩
      obtain ⟨y, hy, rfl⟩ := Option.mem_map.1 hx
      have := ht.2 y hy
      omega
  | @prevNext Γ c lo I J K φ φ' hK hc _ ih =>
    exact fun {σ σ'} H he ht v => by
      have h1 : ∀ j, (MFOTL.prev I (next J φ)).sat M σ v j ↔ φ.sat M σ v j ∧ (MFOTL.prev K top).sat M σ v j := fun j => by
        constructor
        · rintro ⟨h0, ⟨h1, h2⟩, h3⟩
          rw [Nat.sub_add_cancel h0] at h1 h2
          exact ⟨h1, h0, trivial, (hK _).2 ⟨h3, h2⟩⟩
        · rintro ⟨h1, h0, -, h3⟩
          have h4 : j - 1 + 1 = j := Nat.sub_add_cancel h0
          exact ⟨h0, ⟨by rw [h4]; exact h1, by rw [h4]; exact ((hK _).1 h3).2⟩, ((hK _).1 h3).1⟩
      have h2 : Bound i c lo ((MFOTL.prev K top).sat M σ v) ((MFOTL.prev K top).sat M σ' v) :=
        Bound.of_iff fun j => by simp only [sat, H.time]
      exact ((ih H he ht v).and (by rcases hc with rfl | rfl <;> simp) h2).congr (fun j => (h1 j).symm) fun _ => Iff.rfl
  | means _ h h' ih => exact fun {σ σ'} H he ht v => (ih H he ht v).congr (fun _ => h _ _ _) fun _ => h' _ _ _
  | @pred Γ c lo r r' ts h =>
    exact fun {σ σ'} H _ _ v => by
      by_cases hx : ∃ a : Aeneas.Std.alloc.vec.Vec Value, a.val = ts.map (Term.eval M v)
      · obtain ⟨a, ha⟩ := hx
        have key : ∀ q (σ : Trace) j, (str q, a) ∈ σ.D j ↔ (MFOTL.pred q ts).sat M σ v j := fun q σ j =>
          ⟨fun h => ⟨_, h, rfl, ha⟩, by
            rintro ⟨⟨n, a'⟩, h1, rfl, h2⟩
            have h3 : a' = a := by apply Aeneas.Std.alloc.vec.Vec.ext; exact h2.trans ha.symm
            exact h3 ▸ h1⟩
        exact (H.lets r c lo r' h a).congr (key r σ) (key r' σ')
      · exact Bound.of_iff fun j => ⟨fun ⟨ev, _, _, h⟩ => absurd ⟨_, h⟩ hx, fun ⟨ev, _, _, h⟩ => absurd ⟨_, h⟩ hx⟩
  | neg _ ih =>
    exact fun {σ σ'} H he ht v => (ih H he ht v).neg
  | and hc _ _ ih1 ih2 =>
    exact fun {σ σ'} H he ht v => (ih1 H he ht v).and hc (ih2 H he ht v)
  | ex hc _ ih =>
    exact fun {σ σ'} H he ht v => Bound.ex hc fun d => ih H he ht _
  | @prev Γ lo I φ φ' _ ih =>
    exact fun {σ σ'} H he ht v => by
      have := ih H he ht v
      cases lo
      · exact fun ⟨h1, h2, h3⟩ => ⟨h1, this h1 h2, H.time ▸ h3⟩
      · exact fun ⟨h1, h2, h3⟩ => ⟨h1, this h1 h2, H.time ▸ h3⟩
  | @prevAny Γ lo I φ φ' _ ih =>
    exact fun {σ σ'} H he ht v => by
      have := ih H he ht v
      cases lo
      · exact fun j ⟨h1, h2, h3⟩ => ⟨h1, this _ h2, H.time ▸ h3⟩
      · exact fun j ⟨h1, h2, h3⟩ => ⟨h1, this _ h2, H.time ▸ h3⟩
  | @since Γ lo a φ φ' ψ ψ' _ _ ih1 ih2 =>
    exact fun {σ σ'} H he ht v => by
      have h1 := ih1 H he ht v; have h2 := ih2 H he ht v
      cases lo
      · exact fun h => (H.time ▸ since_left h1 (since_right σ.mono h2 h) : Since σ'.τ _ _ _ i)
      · exact fun h => (H.time.symm ▸ since_left h1 (since_right σ'.mono h2 h) : Since σ.τ _ _ _ i)
  | @sinceL Γ lo I φ φ' ψ ψ' _ _ ih1 ih2 =>
    exact fun {σ σ'} H he ht v => by
      have h1 := ih1 H he ht v; have h2 := ih2 H he ht v
      cases lo
      · exact fun ⟨j, x, y, z, w⟩ => (H.time ▸ since_left h1 ⟨j, x, y, h2 _ z, w⟩ : Since σ'.τ _ _ _ i)
      · exact fun ⟨j, x, y, z, w⟩ => (H.time.symm ▸ since_left h1 ⟨j, x, y, h2 _ z, w⟩ : Since σ.τ _ _ _ i)
  | @sinceAny Γ lo I φ φ' ψ ψ' _ _ ih1 ih2 =>
    exact fun {σ σ'} H he ht v => by
      have h1 := ih1 H he ht v; have h2 := ih2 H he ht v
      cases lo
      · exact fun _ ⟨j, x, y, z, w⟩ => ⟨j, x, H.time ▸ y, h2 _ z, fun k a b => h1 k (w k a b)⟩
      · exact fun _ ⟨j, x, y, z, w⟩ => ⟨j, x, H.time ▸ y, h2 _ z, fun k a b => h1 k (w k a b)⟩
  | @onceLate Γ lo a φ φ' _ ih =>
    exact fun {σ σ'} H he ht v => by
      have h1 := ih H he ht v
      cases lo
      · exact fun j hj h => by have := once_late σ.mono h1 j hj h; rwa [H.time] at this
      · exact fun j hj h => by have := once_late σ'.mono h1 j hj h; rwa [← H.time] at this
  | drop _ ih =>
    exact fun {σ σ'} H he ht v h => ⟨i, le_rfl, mem_upTo (n := 0) (by simp [upTo, Membership.mem]) (by simp),
      ih H he ht v h, fun k h1 h2 => absurd h1 (not_lt.2 h2)⟩
  | @letSame Γ c lo r xs φ ψ ψ' hr hu _ ih =>
    exact fun {σ σ'} H he ht v => by
      refine ih (H.keep hr hu) (fun x hx => (he x hx).mono (Set.subset_insert _ _))
        (fun x hx v => (ht x hx v).trans ?_) v
      exact uses_sat (σ := σ) (σ' := ext M σ r xs φ σ) (he x hx).ev rfl
        (fun q hq a j => by rw [mem_ext]; simp [(H.apart r hr).1 q hq]) v i
  | @letin Γ c lo h r xs φ ψ ψ' vs hr hv hd hl _ _ ih1 ih2 =>
    exact fun {σ σ'} H he ht v => by
      have hE : Env i (Γ.add r vs) (ext M σ r xs φ σ) (exts M σ' xs vs σ') :=
        H.add hr hl (fun w hw => (hv w hw).1) hd fun w hw => ih1 w hw H he ht
      have hp : ∀ q ∈ Γ.plain, ∀ a j, (str q, a) ∈ σ.D j ↔ (str q, a) ∈ (ext M σ r xs φ σ).D j :=
        fun q hq a j => by rw [mem_ext]; simp [(H.apart r hr).1 q hq]
      refine (ih2 hE he (fun x hx v => (ht x hx v).trans ?_) v).congr (fun _ => Iff.rfl) fun j => ?_
      · exact uses_sat (σ := σ) (σ' := ext M σ r xs φ σ) (he x hx).ev rfl hp v i
      · exact (sat_lets rfl (fun _ _ _ _ _ _ => Iff.rfl) (fun w hw => (hv w hw).2) j).symm

/-- The names of a formula without lets around it: the events, and names that no event of the trace has. -/
def outer (P N : Set String) : Scope := ⟨P, fun _ _ _ _ => False, N⟩

/-- **The lemma of `sharpen`.** If the form for the case that is true now holds, `φ` holds. -/
theorem Sharp.sound {P N : Set String} {φ φ' : MFOTL} (h : Sharp M T (outer P N) .now true φ φ')
    (he : ∀ x ∈ T, Uses P x.e) (hPN : ∀ r ∈ N, ∀ q ∈ P, str q ≠ str r) {σ : Trace}
    (hN : ∀ r ∈ N, ∀ a j, (str r, a) ∉ σ.D j)
    (ht : ∀ x ∈ T, ∀ v, x.t = true ↔ (eventually (upTo x.b) x.e).sat M σ v i) {v} (g : φ'.sat M σ v i) : φ.sat M σ v i :=
  h.bound (σ' := σ) ⟨rfl, fun _ _ _ _ => Iff.rfl, fun _ _ _ _ h => h.elim,
    fun r hr a j => ⟨hN r hr a j, hN r hr a j⟩, fun r hr => ⟨hPN r hr, fun _ _ _ _ h => h.elim⟩⟩ he ht v g

end EnfflashVerified.Sharpen
#print axioms EnfflashVerified.Sharpen.Sharp.sound
