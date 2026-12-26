import TinyRealloc.Classes
import TinyRealloc.Region

/-!
# The layout

For a fixed random offset `θ`, the scales below `lo` use one arena per class at the start of the
memory.  The scales `lo ≤ i < hi` use one elastic region each, in decreasing order of the scale.
-/

namespace TinyRealloc

open Finset

/-- Parameters: `e` is the rounding precision, `n` the number of random offsets, and
the scales `lo ≤ i < hi` use elastic regions. -/
structure Par where
  e : ℕ
  n : ℕ
  lo : ℕ
  hi : ℕ

namespace Par

variable (P : Par)

/-- Class resolution. -/
def t : ℕ := 4 * P.e

/-- Slab length of scale `i`. -/
def S (i : ℕ) : ℕ := 8 * P.e * 2 ^ i

/-- Number of slots of a slab. -/
def slots (κ : ℕ × ℕ) : ℕ := P.S κ.1 / width P.t κ

/-- Active slabs of scale `i`. -/
def slabs (F : Live) (i : ℕ) : Finset Slab :=
  (range (2 * P.t)).biUnion fun k =>
    (range ((cnt P.t F (i, k) + P.slots (i, k) - 1) / P.slots (i, k))).image fun s => (k, s)

/-- Length of the region of scale `i`. -/
def T (F : Live) (i : ℕ) : ℕ :=
  scaleVol F i + scaleVol F i / P.e + (2 * P.t + 15) * P.S i

/-! ## Arenas of the very tiny scales -/

/-- Number of blocks of `n` slots in the arena of a class with `N` objects. -/
def cap (θ N : ℕ) : ℕ := (N + θ) / P.n + 1

/-- Rank of a class. -/
def code (κ : ℕ × ℕ) : ℕ := κ.1 * (2 * P.t) + κ.2

/-- The class of a given rank. -/
def decode (c : ℕ) : ℕ × ℕ := (c / (2 * P.t), c % (2 * P.t))

/-- Arena length of the class of rank `c`. -/
def len (θ : ℕ) (F : Live) (c : ℕ) : ℕ :=
  P.cap θ (cnt P.t F (P.decode c)) * P.n * width P.t (P.decode c)

/-- Start of the arena of the class of rank `c`. -/
def off (θ : ℕ) (F : Live) (c : ℕ) : ℕ := ∑ c' ∈ range c, P.len θ F c'

/-- Total length of the arenas. -/
def Y (θ : ℕ) (F : Live) : ℕ := P.off θ F (P.lo * (2 * P.t))

/-! ## Endpoints of the regions -/

/-- Left endpoint of the region of scale `i`. -/
def Lft (θ : ℕ) (F : Live) (i : ℕ) : ℕ := P.Y θ F + ∑ i' ∈ Ico (i + 1) P.hi, P.T F i'

/-- Right endpoint of the region of scale `i`. -/
def Rgt (θ : ℕ) (F : Live) (i : ℕ) : ℕ := P.Lft θ F i + P.T F i

/-- Total length of the layout. -/
def Tot (θ : ℕ) (F : Live) : ℕ := P.Y θ F + ∑ i ∈ Ico P.lo P.hi, P.T F i

/-! ## Addresses -/

/-- Slab of object `j`. -/
def slabOf (F : Live) (pos : ℕ → ℕ) (j : ℕ) : Slab :=
  ((cls P.t (F j)).2, pos j / P.slots (cls P.t (F j)))

/-- Offset of object `j` in its slab. -/
def offOf (F : Live) (pos : ℕ → ℕ) (j : ℕ) : ℕ :=
  pos j % P.slots (cls P.t (F j)) * width P.t (cls P.t (F j))

/-- Slot width of object `j`. -/
def widthOf (F : Live) (j : ℕ) : ℕ := width P.t (cls P.t (F j))

/-- Address of object `j`. -/
def addr (θ : ℕ) (F : Live) (pos : ℕ → ℕ) (reg : ℕ → Reg) (j : ℕ) : ℕ :=
  if scale (F j) < P.lo then
    P.off θ F (P.code (cls P.t (F j))) + pos j * P.widthOf F j
  else
    (reg (scale (F j))).addr (P.S (scale (F j))) (P.Lft θ F (scale (F j)))
      (P.Rgt θ F (scale (F j))) (P.slabOf F pos j) (P.offOf F pos j) (P.widthOf F j)

/-- Live objects of scale `i`. -/
def objs (F : Live) (i : ℕ) : Finset ℕ := F.support.filter fun j => scale (F j) = i

variable {P}

theorem t_pos (he : 0 < P.e) : 0 < P.t := by unfold t; omega

theorem S_pos (he : 0 < P.e) (i : ℕ) : 0 < P.S i := by unfold S; positivity

theorem pow_le_S (he : 0 < P.e) (i : ℕ) : 2 ^ (i + 1) ≤ P.S i := by
  unfold S
  rw [pow_succ, mul_comm]
  exact Nat.mul_le_mul_right _ (by omega)

theorem slots_pos (he : 0 < P.e) (κ : ℕ × ℕ) : 0 < P.slots κ :=
  Nat.div_pos ((width_le_pow _ _).trans (pow_le_S he _)) (width_pos _ _)

theorem slots_mul_le (κ : ℕ × ℕ) : P.slots κ * width P.t κ ≤ P.S κ.1 := Nat.div_mul_le_self _ _

theorem mem_slabs (he : 0 < P.e) {F : Live} {i k s : ℕ} :
    (k, s) ∈ P.slabs F i ↔ k < 2 * P.t ∧ s * P.slots (i, k) < cnt P.t F (i, k) := by
  have hm := slots_pos he (P := P) (i, k)
  unfold slabs
  simp only [mem_biUnion, mem_range, mem_image, Prod.mk.injEq]
  have key : s < (cnt P.t F (i, k) + P.slots (i, k) - 1) / P.slots (i, k) ↔
      s * P.slots (i, k) < cnt P.t F (i, k) := by
    rw [Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le hm, Nat.add_mul, Nat.one_mul]
    omega
  constructor
  · rintro ⟨k', hk', s', hs', rfl, rfl⟩
    exact ⟨hk', key.mp hs'⟩
  · rintro ⟨h1, h2⟩
    exact ⟨k, h1, s, key.mpr h2, rfl, rfl⟩

/-- One object of a class pays for its share of a slab. -/
theorem S_mul_le (he : 0 < P.e) {x : ℕ} (hx : 0 < x) :
    P.e * P.S (scale x) ≤ (P.e + 1) * (P.slots (cls P.t x) * x) := by
  set w := width P.t (cls P.t x) with hw
  set m := P.slots (cls P.t x) with hm
  have h1 : P.t * w ≤ (P.t + 1) * x := mul_width_le P.t hx
  have h2 : P.S (scale x) < m * w + w := Nat.lt_div_mul_add (width_pos _ _)
  have h3 : w ≤ 2 ^ (scale x + 1) := width_le_pow _ _
  have h4 : P.S (scale x) = 4 * P.e * 2 ^ (scale x + 1) := by unfold S; rw [pow_succ]; ring
  have h5 : 4 * P.e * w ≤ P.S (scale x) := by rw [h4]; exact Nat.mul_le_mul_left _ h3
  unfold t at h1
  generalize P.S (scale x) = s at *
  generalize P.e = e at *
  -- `(4e - 1) s ≤ 4e m w` and `4 e w ≤ (4 e + 1) x`
  have h6 : 4 * e * s ≤ 4 * e * (m * w) + s := by nlinarith
  have h7 : m * (4 * e * w) ≤ m * ((4 * e + 1) * x) := Nat.mul_le_mul_left _ h1
  have h8 : 4 * e * s ≤ (4 * e + 1) * (m * x) + s := by nlinarith
  generalize m * x = y at *
  -- `(4e - 1) s ≤ (4e + 1) y` gives `e s ≤ (e + 1) y`
  have h9 : (4 * e - 1) * s ≤ (4 * e + 1) * y := by
    rw [Nat.sub_mul, Nat.one_mul]; omega
  have h10 : (4 * e - 1) * (e * s) ≤ (4 * e - 1) * ((e + 1) * y) := by
    calc (4 * e - 1) * (e * s) = e * ((4 * e - 1) * s) := by ring
      _ ≤ e * ((4 * e + 1) * y) := Nat.mul_le_mul_left _ h9
      _ = (e * (4 * e + 1)) * y := by ring
      _ ≤ ((4 * e - 1) * (e + 1)) * y := by
          refine Nat.mul_le_mul_right _ ?_
          obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
          have : 4 * (e' + 1) - 1 = 4 * e' + 3 := by omega
          rw [this]
          nlinarith
      _ = (4 * e - 1) * ((e + 1) * y) := by ring
  exact Nat.le_of_mul_le_mul_left h10 (by omega)

/-- The slabs of a scale fit into the volume, the rounding slack and one slab per class. -/
theorem card_slabs (he : 0 < P.e) (F : Live) (i : ℕ) :
    (P.slabs F i).card * P.S i ≤ scaleVol F i + scaleVol F i / P.e + 2 * P.t * P.S i := by
  let v : ℕ → ℕ := fun k => ∑ j ∈ F.support, if cls P.t (F j) = (i, k) then F j else 0
  have h1 : ∀ k, P.e * ((cnt P.t F (i, k) + P.slots (i, k) - 1) / P.slots (i, k) * P.S i) ≤
      (P.e + 1) * v k + P.e * P.S i := by
    intro k
    have hm := slots_pos he (P := P) (i, k)
    set m := P.slots (i, k) with hmdef
    have h2 : P.e * P.S i * cnt P.t F (i, k) ≤ (P.e + 1) * m * v k := by
      simp only [cnt, v, mul_sum]
      refine sum_le_sum fun j hj => ?_
      split_ifs with hc
      · have hx : 0 < F j := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hj)
        have h3 := S_mul_le he hx
        have h4 : scale (F j) = i := congrArg Prod.fst hc
        rw [hc, h4] at h3
        calc P.e * P.S i * 1 = P.e * P.S i := by ring
          _ ≤ _ := h3
          _ = (P.e + 1) * m * F j := by ring
      · simp
    have h3 := Nat.div_mul_le_self (cnt P.t F (i, k) + m - 1) m
    set d := (cnt P.t F (i, k) + m - 1) / m
    refine Nat.le_of_mul_le_mul_left (c := m) ?_ hm
    calc m * (P.e * (d * P.S i)) = P.e * P.S i * (d * m) := by ring
      _ ≤ P.e * P.S i * (cnt P.t F (i, k) + m) := Nat.mul_le_mul_left _ (by omega)
      _ = P.e * P.S i * cnt P.t F (i, k) + m * (P.e * P.S i) := by ring
      _ ≤ (P.e + 1) * m * v k + m * (P.e * P.S i) := Nat.add_le_add_right h2 _
      _ = m * ((P.e + 1) * v k + P.e * P.S i) := by ring
  have h2 : ∑ k ∈ range (2 * P.t), v k = scaleVol F i := by
    simp only [v, scaleVol]
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    by_cases hs : scale (F j) = i
    · rw [ite_eq_left hs, sum_eq_single (cls P.t (F j)).2]
      · exact ite_eq_left (show cls P.t (F j) = (i, (cls P.t (F j)).2) from Prod.ext hs rfl)
      · intro k _ hk
        rw [ite_eq_right]
        intro hc
        exact hk (by rw [hc])
      · intro hk
        exact absurd (mem_range.mpr (cls_snd_lt (t_pos he) _)) hk
    · rw [ite_eq_right hs]
      refine sum_eq_zero fun k _ => ite_eq_right fun hc => hs (congrArg Prod.fst hc)
  have h3 : (P.slabs F i).card ≤ ∑ k ∈ range (2 * P.t),
      (cnt P.t F (i, k) + P.slots (i, k) - 1) / P.slots (i, k) := by
    refine card_biUnion_le.trans (sum_le_sum fun k _ => card_image_le.trans ?_)
    rw [card_range]
  have h4 : P.e * ((P.slabs F i).card * P.S i) ≤
      (P.e + 1) * scaleVol F i + 2 * P.t * (P.e * P.S i) := by
    calc P.e * ((P.slabs F i).card * P.S i)
        ≤ P.e * ((∑ k ∈ range (2 * P.t),
            (cnt P.t F (i, k) + P.slots (i, k) - 1) / P.slots (i, k)) * P.S i) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h3)
      _ = ∑ k ∈ range (2 * P.t),
            P.e * ((cnt P.t F (i, k) + P.slots (i, k) - 1) / P.slots (i, k) * P.S i) := by
          rw [sum_mul, mul_sum]
      _ ≤ ∑ k ∈ range (2 * P.t), ((P.e + 1) * v k + P.e * P.S i) :=
          sum_le_sum fun k _ => h1 k
      _ = _ := by
          rw [sum_add_distrib, ← mul_sum, h2, sum_const, card_range, smul_eq_mul]
  have h5 : scaleVol F i / P.e = (P.e + 1) * scaleVol F i / P.e - scaleVol F i := by
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_add_div he, Nat.add_sub_cancel_left]
  have h6 : (P.slabs F i).card * P.S i ≤
      ((P.e + 1) * scaleVol F i + 2 * P.t * (P.e * P.S i)) / P.e := by
    rw [Nat.le_div_iff_mul_le he, mul_comm]
    exact h4
  refine h6.trans (le_of_eq ?_)
  have h7 : (P.e + 1) * scaleVol F i + 2 * P.t * (P.e * P.S i) =
      P.e * (scaleVol F i + 2 * P.t * P.S i) + scaleVol F i := by ring
  rw [h7, Nat.mul_add_div he]
  ring

theorem room (he : 0 < P.e) (θ : ℕ) (F : Live) (i : ℕ) :
    P.Lft θ F i + ((P.slabs F i).card + 15) * P.S i ≤ P.Rgt θ F i := by
  have := card_slabs he F i
  unfold Rgt T
  rw [Nat.add_mul, Nat.add_mul]
  omega

/-! ## Items of a region -/

theorem slabOf_mem (he : 0 < P.e) {F : Live} {pos : ℕ → ℕ} (hp : PosInv P.t F pos) {i j : ℕ}
    (hj : j ∈ objs F i) : P.slabOf F pos j ∈ P.slabs F i := by
  obtain ⟨hj1, rfl⟩ := mem_filter.mp hj
  rw [slabOf, mem_slabs he]
  exact ⟨cls_snd_lt (t_pos he) _, (Nat.div_mul_le_self _ _).trans_lt (hp.lt j hj1)⟩

theorem items (he : 0 < P.e) {F : Live} {pos : ℕ → ℕ} (hp : PosInv P.t F pos) (i : ℕ) :
    Items (P.S i) (2 ^ (i + 1)) (P.slabs F i) (objs F i) (P.slabOf F pos) (P.offOf F pos)
      (P.widthOf F) where
  mem _ hj := slabOf_mem he hp hj
  pos _ _ := width_pos _ _
  wle j hj := by
    obtain ⟨-, rfl⟩ := mem_filter.mp hj
    exact width_le_pow _ _
  fit j hj := by
    obtain ⟨-, rfl⟩ := mem_filter.mp hj
    have h1 := Nat.mod_lt (pos j) (slots_pos he (cls P.t (F j)))
    have h2 := Nat.mul_le_mul_right (width P.t (cls P.t (F j))) (Nat.succ_le_iff.mpr h1)
    rw [Nat.succ_mul] at h2
    exact h2.trans (slots_mul_le _)
  disj j hj j' hj' hne hs := by
    obtain ⟨hj, hi⟩ := mem_filter.mp hj
    obtain ⟨hj', hi'⟩ := mem_filter.mp hj'
    simp only [slabOf, Prod.mk.injEq] at hs
    have hc : cls P.t (F j) = cls P.t (F j') := Prod.ext (hi.trans hi'.symm) hs.1
    have hd := hs.2
    unfold offOf widthOf
    rw [← hc] at hd ⊢
    have hm : pos j % P.slots (cls P.t (F j)) ≠ pos j' % P.slots (cls P.t (F j)) := by
      intro hm
      refine hne (hp.inj j hj j' hj' hc ?_)
      rw [← Nat.div_add_mod (pos j) (P.slots (cls P.t (F j))), hd, hm, Nat.div_add_mod]
    rcases Nat.lt_or_gt_of_ne hm with h | h
    · left
      have := Nat.mul_le_mul_right (width P.t (cls P.t (F j))) (Nat.succ_le_iff.mpr h)
      rwa [Nat.succ_mul] at this
    · right
      have := Nat.mul_le_mul_right (width P.t (cls P.t (F j))) (Nat.succ_le_iff.mpr h)
      rwa [Nat.succ_mul] at this

/-! ## Validity -/

/-- The full invariant for the live set `F`. -/
structure Inv (P : Par) (θ : ℕ) (F : Live) (pos : ℕ → ℕ) (reg : ℕ → Reg) : Prop where
  pos : PosInv P.t F pos
  reg : ∀ i, RegInv (P.S i) (P.slabs F i) (P.Lft θ F i) (P.Rgt θ F i) (reg i)

theorem cap_mul (hn : 0 < P.n) (θ N : ℕ) : N < P.cap θ N * P.n := by
  have := Nat.lt_div_mul_add (a := N + θ) hn
  unfold cap
  rw [Nat.add_mul, Nat.one_mul]
  omega

theorem decode_code (he : 0 < P.e) (x : ℕ) : P.decode (P.code (cls P.t x)) = cls P.t x := by
  have h1 := cls_snd_lt (t_pos he) x
  have h2 := t_pos he
  unfold decode code
  refine Prod.ext ?_ ?_
  · rw [mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt h1, Nat.add_zero]
  · rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt h1]

theorem code_lt (he : 0 < P.e) {x : ℕ} (hx : scale x < P.lo) :
    P.code (cls P.t x) < P.lo * (2 * P.t) := by
  have h1 := cls_snd_lt (t_pos he) x
  have h2 := Nat.mul_le_mul_right (2 * P.t) (Nat.succ_le_iff.mpr hx)
  rw [Nat.succ_mul] at h2
  unfold code
  have h3 : (cls P.t x).1 = scale x := rfl
  rw [h3]
  omega

theorem off_mono (θ : ℕ) (F : Live) {c c' : ℕ} (h : c ≤ c') : P.off θ F c ≤ P.off θ F c' :=
  sum_le_sum_of_subset (range_mono h)

theorem off_succ (θ : ℕ) (F : Live) (c : ℕ) : P.off θ F (c + 1) = P.off θ F c + P.len θ F c :=
  sum_range_succ _ _

variable {θ : ℕ} {F : Live} {pos : ℕ → ℕ} {reg : ℕ → Reg}

theorem tiny_end (he : 0 < P.e) (hn : 0 < P.n) (hp : PosInv P.t F pos) {j : ℕ}
    (hj : j ∈ F.support) :
    P.off θ F (P.code (cls P.t (F j))) + pos j * P.widthOf F j + P.widthOf F j ≤
      P.off θ F (P.code (cls P.t (F j)) + 1) := by
  rw [off_succ, len, decode_code he]
  have h1 := (Nat.succ_le_iff.mpr (hp.lt j hj)).trans (cap_mul hn θ _).le
  have h2 := Nat.mul_le_mul_right (P.widthOf F j) h1
  rw [Nat.succ_mul] at h2
  unfold widthOf at h2 ⊢
  omega

theorem addr_tiny (h : scale (F j) < P.lo) : P.addr θ F pos reg j =
    P.off θ F (P.code (cls P.t (F j))) + pos j * P.widthOf F j := ite_eq_left h

theorem addr_region (h : ¬ scale (F j) < P.lo) : P.addr θ F pos reg j =
    (reg (scale (F j))).addr (P.S (scale (F j))) (P.Lft θ F (scale (F j)))
      (P.Rgt θ F (scale (F j))) (P.slabOf F pos j) (P.offOf F pos j) (P.widthOf F j) := ite_eq_right h

theorem tiny_le_Y (he : 0 < P.e) (hn : 0 < P.n) (hp : PosInv P.t F pos) {j : ℕ}
    (hj : j ∈ F.support) (h : scale (F j) < P.lo) :
    P.addr θ F pos reg j + F j ≤ P.Y θ F := by
  rw [addr_tiny h]
  have h1 := tiny_end he hn (θ := θ) hp hj
  have h2 := off_mono (P := P) θ F (Nat.succ_le_iff.mpr (code_lt he h))
  have h3 : F j ≤ P.widthOf F j := le_width _ _
  unfold Y
  simp only [Nat.succ_eq_add_one] at h2
  omega

theorem region_mem (he : 0 < P.e) (hI : Inv P θ F pos reg) {j : ℕ} (hj : j ∈ F.support)
    (h : ¬ scale (F j) < P.lo) :
    P.Lft θ F (scale (F j)) ≤ P.addr θ F pos reg j ∧
      P.addr θ F pos reg j + F j ≤ P.Rgt θ F (scale (F j)) := by
  rw [addr_region h]
  have hj' : j ∈ objs F (scale (F j)) := mem_filter.mpr ⟨hj, rfl⟩
  have hm := slabOf_mem he hI.pos hj'
  have h1 := (hI.reg _).le_addr hm (P.offOf F pos j) (P.widthOf F j)
  have h2 := (hI.reg _).addr_le hm ((items he hI.pos _).fit j hj')
  have h3 : F j ≤ P.widthOf F j := le_width _ _
  exact ⟨h1, by omega⟩

theorem Rgt_le_Lft {i i' : ℕ} (h : i < i') (hi : i' < P.hi) : P.Rgt θ F i' ≤ P.Lft θ F i := by
  unfold Rgt Lft
  have h1 : ∑ i'' ∈ Ico i' P.hi, P.T F i'' ≤ ∑ i'' ∈ Ico (i + 1) P.hi, P.T F i'' :=
    sum_le_sum_of_subset (Ico_subset_Ico (Nat.succ_le_iff.mpr h) le_rfl)
  rw [sum_eq_sum_Ico_succ_bot hi] at h1
  omega

theorem Rgt_le_Tot {i : ℕ} (h : P.lo ≤ i) (hi : i < P.hi) : P.Rgt θ F i ≤ P.Tot θ F := by
  unfold Rgt Lft Tot
  have h1 : ∑ i'' ∈ Ico i P.hi, P.T F i'' ≤ ∑ i'' ∈ Ico P.lo P.hi, P.T F i'' :=
    sum_le_sum_of_subset (Ico_subset_Ico h le_rfl)
  rw [sum_eq_sum_Ico_succ_bot hi] at h1
  omega

/-- The layout stores the live objects disjointly in `[0, Tot)`. -/
theorem valid (he : 0 < P.e) (hn : 0 < P.n) (hI : Inv P θ F pos reg)
    (hhi : ∀ j ∈ F.support, scale (F j) < P.hi) {M : ℕ} (hM : P.Tot θ F ≤ M) :
    ValidPlacement M F (P.addr θ F pos reg) := by
  have key : ∀ j ∈ F.support, ∀ j' ∈ F.support, j ≠ j' → scale (F j') ≤ scale (F j) →
      P.addr θ F pos reg j + F j ≤ P.addr θ F pos reg j' ∨
        P.addr θ F pos reg j' + F j' ≤ P.addr θ F pos reg j := by
    intro j hj j' hj' hne hs
    by_cases h' : scale (F j') < P.lo
    · by_cases h : scale (F j) < P.lo
      · have h1 := tiny_end he hn (θ := θ) hI.pos hj
        have h2 := tiny_end he hn (θ := θ) hI.pos hj'
        have h3 : F j ≤ P.widthOf F j := le_width _ _
        have h4 : F j' ≤ P.widthOf F j' := le_width _ _
        rw [addr_tiny h, addr_tiny h']
        rcases lt_trichotomy (P.code (cls P.t (F j))) (P.code (cls P.t (F j'))) with hc | hc | hc
        · left
          have := off_mono (P := P) θ F (Nat.succ_le_iff.mpr hc)
          simp only [Nat.succ_eq_add_one] at this
          omega
        · have hcl : cls P.t (F j) = cls P.t (F j') := by
            rw [← decode_code he (F j), hc, decode_code he]
          have hpos : pos j ≠ pos j' := fun hp => hne (hI.pos.inj j hj j' hj' hcl hp)
          have hw : P.widthOf F j' = P.widthOf F j := by unfold widthOf; rw [hcl]
          rw [hw] at h4 ⊢
          rw [hc]
          rcases Nat.lt_or_gt_of_ne hpos with hp | hp
          · left
            have := Nat.mul_le_mul_right (P.widthOf F j) (Nat.succ_le_iff.mpr hp)
            rw [Nat.succ_mul] at this
            omega
          · right
            have := Nat.mul_le_mul_right (P.widthOf F j) (Nat.succ_le_iff.mpr hp)
            rw [Nat.succ_mul] at this
            omega
        · right
          have := off_mono (P := P) θ F (Nat.succ_le_iff.mpr hc)
          simp only [Nat.succ_eq_add_one] at this
          omega
      · right
        have h1 := tiny_le_Y he hn (θ := θ) (reg := reg) hI.pos hj' h'
        have h2 := (region_mem he hI hj h).1
        unfold Lft at h2
        omega
    · have h : ¬ scale (F j) < P.lo := by omega
      have h1 := region_mem he hI hj h
      have h2 := region_mem he hI hj' h'
      rcases Nat.lt_or_eq_of_le hs with hlt | heq
      · left
        have := Rgt_le_Lft (P := P) (θ := θ) (F := F) hlt (hhi j hj)
        omega
      · have hj1 : j ∈ objs F (scale (F j)) := mem_filter.mpr ⟨hj, rfl⟩
        have hj2 : j' ∈ objs F (scale (F j)) := mem_filter.mpr ⟨hj', heq⟩
        have hit := items he hI.pos (scale (F j))
        have h3 := (hI.reg (scale (F j))).addr_disjoint (hit.mem j hj1) (hit.mem j' hj2)
          (hit.fit j hj1) (hit.fit j' hj2) (hit.disj j hj1 j' hj2 hne)
        have h4 : F j ≤ P.widthOf F j := le_width _ _
        have h5 : F j' ≤ P.widthOf F j' := le_width _ _
        rw [addr_region h, addr_region h', heq]
        omega
  constructor
  · intro j hj
    refine le_trans ?_ hM
    by_cases h : scale (F j) < P.lo
    · exact (tiny_le_Y he hn hI.pos hj h).trans (Nat.le_add_right _ _)
    · exact (region_mem he hI hj h).2.trans (Rgt_le_Tot (not_lt.mp h) (hhi j hj))
  · intro j hj j' hj' hne
    have hd : P.addr θ F pos reg j + F j ≤ P.addr θ F pos reg j' ∨
        P.addr θ F pos reg j' + F j' ≤ P.addr θ F pos reg j := by
      rcases le_total (scale (F j')) (scale (F j)) with h | h
      · exact key j hj j' hj' hne h
      · exact (key j' hj' j hj hne.symm h).symm
    change Disjoint (Set.Ico _ _) (Set.Ico _ _)
    rw [Set.disjoint_left]
    intro a ha ha'
    rw [Set.mem_Ico] at ha ha'
    omega

end Par

end TinyRealloc
