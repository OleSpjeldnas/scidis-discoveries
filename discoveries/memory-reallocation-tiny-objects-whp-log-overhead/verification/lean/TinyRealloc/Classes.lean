import TinyRealloc.Model
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push
import Mathlib.Tactic.SplitIfs

/-!
# Size classes and positions

Objects of scale `i` have sizes in `[2 ^ i, 2 ^ (i + 1))`.  Each scale is divided into at most
`2 * t` classes.  The objects of a class get slots of a common width, which exceeds
the true size by a factor of at most `1 + 1 / t`.  Inside a class the objects are numbered
`0, 1, 2, …` and a deletion moves the last object into the vacated position.
-/

namespace TinyRealloc

open Finset

/-- Resolution of the classes of scale `i`. -/
def grain (t i : ℕ) : ℕ := 2 ^ i / t + 1

/-- The scale of a size. -/
def scale (x : ℕ) : ℕ := Nat.log 2 x

/-- The class of a size: its scale and its index inside the scale. -/
def cls (t x : ℕ) : ℕ × ℕ := (scale x, (x - 1) / grain t (scale x))

/-- Common slot width of a class. -/
def width (t : ℕ) (κ : ℕ × ℕ) : ℕ := min ((κ.2 + 1) * grain t κ.1) (2 ^ (κ.1 + 1))

theorem grain_pos (t i : ℕ) : 0 < grain t i := Nat.succ_pos _

theorem width_pos (t : ℕ) (κ : ℕ × ℕ) : 0 < width t κ :=
  lt_min (Nat.mul_pos (Nat.succ_pos _) (grain_pos _ _)) (by positivity)

theorem width_le_pow (t : ℕ) (κ : ℕ × ℕ) : width t κ ≤ 2 ^ (κ.1 + 1) := min_le_right _ _

theorem pow_scale_le {x : ℕ} (hx : 0 < x) : 2 ^ scale x ≤ x := Nat.pow_log_le_self 2 hx.ne'

theorem lt_pow_scale (x : ℕ) : x < 2 ^ (scale x + 1) := Nat.lt_pow_succ_log_self one_lt_two x

theorem le_width (t x : ℕ) : x ≤ width t (cls t x) := by
  refine le_min ?_ (lt_pow_scale x).le
  have h1 := Nat.div_add_mod (x - 1) (grain t (scale x))
  have h2 := Nat.mod_lt (x - 1) (grain_pos t (scale x))
  simp only [cls]
  have h3 : ((x - 1) / grain t (scale x) + 1) * grain t (scale x) =
      grain t (scale x) * ((x - 1) / grain t (scale x)) + grain t (scale x) := by ring
  omega

theorem mul_width_le (t : ℕ) {x : ℕ} (hx : 0 < x) :
    t * width t (cls t x) ≤ (t + 1) * x := by
  have h1 := Nat.div_mul_le_self (x - 1) (grain t (scale x))
  have h2 : width t (cls t x) ≤ x + 2 ^ scale x / t := by
    refine (min_le_left _ _).trans ?_
    simp only [cls]
    rw [Nat.add_mul, Nat.one_mul]
    have : grain t (scale x) = 2 ^ scale x / t + 1 := rfl
    omega
  have h3 := Nat.mul_div_le (2 ^ scale x) t
  have h4 := pow_scale_le hx
  calc t * width t (cls t x) ≤ t * (x + 2 ^ scale x / t) := Nat.mul_le_mul_left _ h2
    _ = t * x + t * (2 ^ scale x / t) := by ring
    _ ≤ t * x + x := by omega
    _ = (t + 1) * x := by ring

theorem pow_scale_succ_le {x : ℕ} (hx : 0 < x) : 2 ^ (scale x + 1) ≤ 2 * x := by
  have := pow_scale_le hx
  rw [pow_succ]
  omega

theorem cls_snd_lt {t : ℕ} (ht : 0 < t) (x : ℕ) : (cls t x).2 < 2 * t := by
  simp only [cls]
  rw [Nat.div_lt_iff_lt_mul (grain_pos _ _)]
  have h1 := lt_pow_scale x
  have h2 : 2 ^ scale x < t * grain t (scale x) := Nat.lt_mul_div_succ _ ht
  have h3 : 2 * t * grain t (scale x) = 2 * (t * grain t (scale x)) := by ring
  rw [pow_succ] at h1
  omega

/-! ## Adjacent live sets -/

/-- `F'` is `F` together with one new object `i` of size `x`. -/
structure Adj (F F' : Live) (i x : ℕ) : Prop where
  zero : F i = 0
  size : F' i = x
  pos : 0 < x
  same : ∀ j, j ≠ i → F' j = F j

namespace Adj

variable {F F' : Live} {i x : ℕ}

theorem notMem (h : Adj F F' i x) : i ∉ F.support := by simp [h.zero]

theorem ne (h : Adj F F' i x) {j : ℕ} (hj : j ∈ F.support) : j ≠ i :=
  fun he => h.notMem (he ▸ hj)

theorem support (h : Adj F F' i x) : F'.support = insert i F.support := by
  ext j
  by_cases hj : j = i
  · subst hj
    simp [h.size, h.pos.ne']
  · simp [hj, h.same j hj]

theorem mem (h : Adj F F' i x) {j : ℕ} (hj : j ∈ F.support) : j ∈ F'.support := by
  rw [h.support]; exact mem_insert_of_mem hj

theorem inter (h : Adj F F' i x) : F.support ∩ F'.support = F.support :=
  inter_eq_left.mpr fun _ hj => h.mem hj

theorem sum (h : Adj F F' i x) (g : ℕ → ℕ) :
    ∑ j ∈ F'.support, g (F' j) = ∑ j ∈ F.support, g (F j) + g x := by
  rw [h.support, sum_insert h.notMem, h.size, add_comm]
  congr 1
  exact sum_congr rfl fun j hj => by rw [h.same j (h.ne hj)]

theorem volume (h : Adj F F' i x) : volume F' = volume F + x := h.sum fun y => y

end Adj

theorem adj_insert {F : Live} {i x : ℕ} (h0 : F i = 0) (hx : 0 < x) :
    Adj F (F.apply (.insert i x)) i x :=
  ⟨h0, by simp [Live.apply], hx, fun j hj => by simp [Live.apply, Finsupp.update_apply, hj]⟩

theorem adj_delete {F : Live} {i : ℕ} (h0 : F i ≠ 0) :
    Adj (F.apply (.delete i)) F i (F i) :=
  ⟨by simp [Live.apply], rfl, Nat.pos_of_ne_zero h0, fun j hj => by
    simp [Live.apply, Finsupp.erase_ne hj]⟩

/-! ## Class counts and scale volumes -/

/-- Number of live objects in a class. -/
def cnt (t : ℕ) (F : Live) (κ : ℕ × ℕ) : ℕ := ∑ j ∈ F.support, if cls t (F j) = κ then 1 else 0

/-- Volume of the live objects of a scale. -/
def scaleVol (F : Live) (s : ℕ) : ℕ := ∑ j ∈ F.support, if scale (F j) = s then F j else 0

theorem Adj.cnt {F F' : Live} {i x : ℕ} (h : Adj F F' i x) (t : ℕ) (κ : ℕ × ℕ) :
    cnt t F' κ = cnt t F κ + if cls t x = κ then 1 else 0 :=
  h.sum fun y => if cls t y = κ then 1 else 0

theorem Adj.scaleVol {F F' : Live} {i x : ℕ} (h : Adj F F' i x) (s : ℕ) :
    scaleVol F' s = scaleVol F s + if scale x = s then x else 0 :=
  h.sum fun y => if scale y = s then y else 0

/-! ## Positions -/

/-- Positions inside the classes: distinct and below the class count. -/
structure PosInv (t : ℕ) (F : Live) (pos : ℕ → ℕ) : Prop where
  lt : ∀ j ∈ F.support, pos j < cnt t F (cls t (F j))
  inj : ∀ j ∈ F.support, ∀ j' ∈ F.support, cls t (F j) = cls t (F j') → pos j = pos j' → j = j'

theorem PosInv.insert {t : ℕ} {F F' : Live} {i x : ℕ} {pos : ℕ → ℕ} (hp : PosInv t F pos)
    (h : Adj F F' i x) :
    ∃ pos', PosInv t F' pos' ∧ ∀ j ∈ F.support, pos' j = pos j := by
  have hold : ∀ j ∈ F.support, Function.update pos i (cnt t F (cls t x)) j = pos j :=
    fun j hj => Function.update_of_ne (h.ne hj) _ _
  refine ⟨Function.update pos i (cnt t F (cls t x)), ⟨?_, ?_⟩, hold⟩
  · intro j hj
    rw [h.support] at hj
    rcases mem_insert.mp hj with rfl | hj
    · rw [Function.update_self, h.size, h.cnt]
      simp
    · rw [hold j hj, h.same j (h.ne hj), h.cnt]
      exact (hp.lt j hj).trans_le (Nat.le_add_right _ _)
  · intro j hj j' hj' hc he
    rw [h.support] at hj hj'
    by_cases e1 : j = i <;> by_cases e2 : j' = i
    · exact e1.trans e2.symm
    · have hm := (mem_insert.mp hj').resolve_left e2
      rw [hold j' hm, e1, Function.update_self] at he
      rw [e1, h.size, h.same j' e2] at hc
      have := hp.lt j' hm
      rw [← hc] at this
      omega
    · have hm := (mem_insert.mp hj).resolve_left e1
      rw [hold j hm, e2, Function.update_self] at he
      rw [e2, h.size, h.same j e1] at hc
      have := hp.lt j hm
      rw [hc] at this
      omega
    · have hm := (mem_insert.mp hj).resolve_left e1
      have hm' := (mem_insert.mp hj').resolve_left e2
      rw [hold j hm, hold j' hm'] at he
      rw [h.same j e1, h.same j' e2] at hc
      exact hp.inj j hm j' hm' hc he

theorem PosInv.delete {t : ℕ} {F F' : Live} {i x : ℕ} {pos : ℕ → ℕ} (hp : PosInv t F' pos)
    (h : Adj F F' i x) :
    ∃ pos', PosInv t F pos' ∧
      ∃ l, ∀ j ∈ F.support, pos' j ≠ pos j → j = l ∧ cls t (F j) = cls t x := by
  have hi : i ∈ F'.support := by rw [h.support]; exact mem_insert_self _ _
  have hpi := hp.lt i hi
  rw [h.size, h.cnt] at hpi
  simp only [ite_true] at hpi
  have hlt : ∀ j ∈ F.support, pos j < cnt t F (cls t (F j)) ∨
      (cls t (F j) = cls t x ∧ pos j = cnt t F (cls t x)) := by
    intro j hj
    have h1 := hp.lt j (h.mem hj)
    rw [h.same j (h.ne hj), h.cnt] at h1
    split_ifs at h1 with h2
    · rw [h2]
      rcases Nat.lt_succ_iff_lt_or_eq.mp h1 with h3 | h3
      · exact Or.inl h3
      · exact Or.inr ⟨rfl, h3⟩
    · exact Or.inl h1
  have hinj : ∀ j ∈ F.support, ∀ j' ∈ F.support, cls t (F j) = cls t (F j') →
      pos j = pos j' → j = j' := by
    intro j hj j' hj' hc he
    exact hp.inj j (h.mem hj) j' (h.mem hj')
      (by rw [h.same j (h.ne hj), h.same j' (h.ne hj')]; exact hc) he
  have hni : ∀ j ∈ F.support, cls t (F j) = cls t x → pos j ≠ pos i := by
    intro j hj hc he
    exact h.ne hj (hp.inj j (h.mem hj) i hi (by rw [h.same j (h.ne hj), h.size]; exact hc) he)
  by_cases hl : ∃ l ∈ F.support, cls t (F l) = cls t x ∧ pos l = cnt t F (cls t x)
  · obtain ⟨l, hl, hlc, hlp⟩ := hl
    refine ⟨Function.update pos l (pos i), ⟨?_, ?_⟩, l, ?_⟩
    · intro j hj
      by_cases hjl : j = l
      · subst hjl
        rw [Function.update_self, hlc]
        have := hni j hj hlc
        omega
      · rw [Function.update_of_ne hjl]
        rcases hlt j hj with h1 | ⟨h1, h2⟩
        · exact h1
        · exact absurd (hinj j hj l hl (h1.trans hlc.symm) (h2.trans hlp.symm)) hjl
    · intro j hj j' hj' hc he
      by_cases e1 : j = l <;> by_cases e2 : j' = l
      · exact e1.trans e2.symm
      · rw [e1, Function.update_self, Function.update_of_ne e2] at he
        exact absurd he.symm (hni j' hj' (by rw [← hc, e1, hlc]))
      · rw [e2, Function.update_self, Function.update_of_ne e1] at he
        exact absurd he (hni j hj (by rw [hc, e2, hlc]))
      · rw [Function.update_of_ne e1, Function.update_of_ne e2] at he
        exact hinj j hj j' hj' hc he
    · intro j _ hne
      by_cases hjl : j = l
      · exact ⟨hjl, by rw [hjl, hlc]⟩
      · exact absurd (Function.update_of_ne hjl _ _) hne
  · refine ⟨pos, ⟨fun j hj => ?_, hinj⟩, 0, fun j _ hne => absurd rfl hne⟩
    rcases hlt j hj with h1 | ⟨h1, h2⟩
    · exact h1
    · exact absurd ⟨j, hj, h1, h2⟩ hl

end TinyRealloc
