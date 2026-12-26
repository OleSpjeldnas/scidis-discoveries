import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Prod
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push
import Mathlib.Tactic.SplitIfs

/-!
# One elastic region

A region is an address range `[L, R)` that holds slabs of `S` addresses each on the grid `S * ℕ`.
The endpoints move smoothly.  A slab owns a cell for each of the four zones determined by whether
an offset lies before the fractional position of `L` and before that of `R`.  Only one slab can
depend on the first bit and only one on the second, so moving an endpoint by `δ` moves
`O(δ + W)` volume, where `W` bounds the slot widths.
-/

namespace TinyRealloc

open Finset

/-- A slab: a size class inside the current scale and the index of the slab in that class. -/
abbrev Slab := ℕ × ℕ

/-- Grid position of the endpoints and the four zone maps from slabs to grid cells. -/
structure Reg where
  G : ℕ
  H : ℕ
  cell : Bool → Bool → Slab → ℕ

/-- Address of the slot at offset `o` with width `w` in slab `σ`. -/
def Reg.addr (S L R : ℕ) (r : Reg) (σ : Slab) (o w : ℕ) : ℕ :=
  r.cell (decide (r.G * S + o < L)) (decide (r.H * S + o + w ≤ R)) σ * S + o

/-- Region invariant for the set `U` of active slabs. -/
structure RegInv (S : ℕ) (U : Finset Slab) (L R : ℕ) (r : Reg) : Prop where
  Llo : r.G * S ≤ L
  Lhi : L ≤ (r.G + 1) * S
  Rlo : r.H * S ≤ R
  Rhi : R ≤ (r.H + 1) * S
  lo : ∀ a b, ∀ σ ∈ U, r.G + a.toNat ≤ r.cell a b σ
  hi : ∀ a b, ∀ σ ∈ U, r.cell a b σ < r.H + b.toNat
  inj : ∀ a b a' b', ∀ σ ∈ U, ∀ τ ∈ U, r.cell a b σ = r.cell a' b' τ → σ = τ
  uni : ∃ σF σE : Slab, ∀ σ ∈ U,
    (σ ≠ σF → ∀ b, r.cell false b σ = r.cell true b σ) ∧
    (σ ≠ σE → ∀ a, r.cell a false σ = r.cell a true σ)

variable {S W L R L' R' : ℕ} {U U' : Finset Slab} {r : Reg}

theorem RegInv.mono (h : RegInv S U L R r) (hU : U' ⊆ U) : RegInv S U' L R r where
  Llo := h.Llo
  Lhi := h.Lhi
  Rlo := h.Rlo
  Rhi := h.Rhi
  lo a b σ hσ := h.lo a b σ (hU hσ)
  hi a b σ hσ := h.hi a b σ (hU hσ)
  inj a b a' b' σ hσ τ hτ := h.inj a b a' b' σ (hU hσ) τ (hU hτ)
  uni := by
    obtain ⟨σF, σE, hu⟩ := h.uni
    exact ⟨σF, σE, fun σ hσ => hu σ (hU hσ)⟩

theorem RegInv.le_addr (h : RegInv S U L R r) {σ : Slab} (hσ : σ ∈ U) (o w : ℕ) :
    L ≤ r.addr S L R σ o w := by
  unfold Reg.addr
  by_cases hc : r.G * S + o < L
  · have h1 := h.lo true (decide (r.H * S + o + w ≤ R)) σ hσ
    have h2 := Nat.mul_le_mul_right S h1
    have h3 := h.Lhi
    simp only [Bool.toNat_true] at h2
    simp only [hc, decide_true]
    omega
  · have h1 := h.lo false (decide (r.H * S + o + w ≤ R)) σ hσ
    have h2 := Nat.mul_le_mul_right S h1
    simp only [Bool.toNat_false, Nat.add_zero] at h2
    simp only [hc, decide_false]
    omega

theorem RegInv.addr_le (h : RegInv S U L R r) {σ : Slab} (hσ : σ ∈ U) {o w : ℕ}
    (hw : o + w ≤ S) : r.addr S L R σ o w + w ≤ R := by
  unfold Reg.addr
  have hR := h.Rlo
  by_cases hc : r.H * S + o + w ≤ R
  · have h1 := h.hi (decide (r.G * S + o < L)) true σ hσ
    have h2 := Nat.mul_le_mul_right S (Nat.lt_succ_iff.mp h1)
    simp only [hc, decide_true]
    omega
  · have h1 := h.hi (decide (r.G * S + o < L)) false σ hσ
    simp only [Bool.toNat_false, Nat.add_zero] at h1
    have h2 := Nat.mul_le_mul_right S (Nat.succ_le_iff.mpr h1)
    rw [Nat.succ_mul] at h2
    simp only [hc, decide_false]
    omega

theorem RegInv.addr_disjoint (h : RegInv S U L R r) {σ τ : Slab} (hσ : σ ∈ U) (hτ : τ ∈ U)
    {o w o' w' : ℕ} (hw : o + w ≤ S) (hw' : o' + w' ≤ S)
    (hd : σ = τ → o + w ≤ o' ∨ o' + w' ≤ o) :
    r.addr S L R σ o w + w ≤ r.addr S L R τ o' w' ∨
      r.addr S L R τ o' w' + w' ≤ r.addr S L R σ o w := by
  unfold Reg.addr
  generalize ha : decide (r.G * S + o < L) = a
  generalize hb : decide (r.H * S + o + w ≤ R) = b
  generalize ha' : decide (r.G * S + o' < L) = a'
  generalize hb' : decide (r.H * S + o' + w' ≤ R) = b'
  rcases lt_trichotomy (r.cell a b σ) (r.cell a' b' τ) with hlt | heq | hgt
  · left
    have := Nat.mul_le_mul_right S (Nat.succ_le_iff.mpr hlt)
    rw [Nat.succ_mul] at this
    omega
  · have hst := h.inj a b a' b' σ hσ τ hτ heq
    rw [heq]
    rcases hd hst with h1 | h1
    · left; omega
    · right; omega
  · right
    have := Nat.mul_le_mul_right S (Nat.succ_le_iff.mpr hgt)
    rw [Nat.succ_mul] at this
    omega

/-! ## Volume of moved items -/

/-- Total width of the items of `J` on which two address maps differ. -/
def moved (J : Finset ℕ) (w f g : ℕ → ℕ) : ℕ := ∑ j ∈ J with f j ≠ g j, w j

theorem moved_trans (J : Finset ℕ) (w f g h : ℕ → ℕ) :
    moved J w f h ≤ moved J w f g + moved J w g h := by
  unfold moved
  rw [sum_filter, sum_filter, sum_filter, ← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  split_ifs <;> omega

theorem moved_eq_zero {J : Finset ℕ} {w f g : ℕ → ℕ} (h : ∀ j ∈ J, f j = g j) :
    moved J w f g = 0 := by
  unfold moved
  rw [filter_eq_empty_iff.mpr, sum_empty]
  intro j hj
  simp [h j hj]

/-- Pairwise disjoint intervals inside `[A, B)` have total length at most `B - A`. -/
theorem packing (K : Finset ℕ) (o w : ℕ → ℕ) (A B : ℕ)
    (hin : ∀ j ∈ K, A ≤ o j ∧ o j + w j ≤ B)
    (hd : ∀ j ∈ K, ∀ j' ∈ K, j ≠ j' → o j + w j ≤ o j' ∨ o j' + w j' ≤ o j) :
    ∑ j ∈ K, w j ≤ B - A := by
  have h1 : ∑ j ∈ K, w j = (K.biUnion fun j => Ico (o j) (o j + w j)).card := by
    rw [card_biUnion]
    · simp
    · intro j hj j' hj' hne
      change Disjoint (Ico _ _) (Ico _ _)
      rw [disjoint_left]
      intro x hx hx'
      rw [mem_Ico] at hx hx'
      rcases hd j hj j' hj' hne with h | h <;> omega
  rw [h1, ← Nat.card_Ico]
  apply card_le_card
  intro x hx
  rw [mem_biUnion] at hx
  obtain ⟨j, hj, hx⟩ := hx
  rw [mem_Ico] at hx ⊢
  have := hin j hj
  omega

/-- The items stored in a region: item `j` sits in slab `σ j` at offset `o j` with width `w j`. -/
structure Items (S W : ℕ) (U : Finset Slab) (J : Finset ℕ) (σ : ℕ → Slab) (o w : ℕ → ℕ) :
    Prop where
  mem : ∀ j ∈ J, σ j ∈ U
  pos : ∀ j ∈ J, 0 < w j
  wle : ∀ j ∈ J, w j ≤ W
  fit : ∀ j ∈ J, o j + w j ≤ S
  disj : ∀ j ∈ J, ∀ j' ∈ J, j ≠ j' → σ j = σ j' → o j + w j ≤ o j' ∨ o j' + w j' ≤ o j

variable {J : Finset ℕ} {σ : ℕ → Slab} {o w : ℕ → ℕ}

/-- Moving `L` inside its grid cell. -/
theorem shiftL (I : Items S W U J σ o w) (h : RegInv S U L R r) (h1 : r.G * S ≤ L')
    (h2 : L' ≤ (r.G + 1) * S) :
    RegInv S U L' R r ∧
      moved J w (fun j => r.addr S L R (σ j) (o j) (w j))
        (fun j => r.addr S L' R (σ j) (o j) (w j)) ≤ (L - L') + (L' - L) + W := by
  refine ⟨⟨h1, h2, h.Rlo, h.Rhi, h.lo, h.hi, h.inj, h.uni⟩, ?_⟩
  obtain ⟨σF, σE, hu⟩ := h.uni
  have hL := h.Llo
  have key : ∀ j ∈ J, r.addr S L R (σ j) (o j) (w j) ≠ r.addr S L' R (σ j) (o j) (w j) →
      σ j = σF ∧ min L L' ≤ r.G * S + o j ∧ r.G * S + o j < max L L' := by
    intro j hj hne
    by_cases hs : σ j = σF
    · refine ⟨hs, ?_⟩
      by_contra hcon
      apply hne
      unfold Reg.addr
      have : (r.G * S + o j < L) ↔ (r.G * S + o j < L') := by
        rcases le_total L L' with hle | hle <;> simp only [hle, min_eq_left, min_eq_right,
          max_eq_left, max_eq_right] at hcon <;> omega
      simp only [this]
    · exfalso
      apply hne
      unfold Reg.addr
      have h3 := (hu (σ j) (I.mem j hj)).1 hs
      cases decide (r.G * S + o j < L) <;> cases decide (r.G * S + o j < L') <;> simp [h3]
  unfold moved
  refine (packing _ o w (min L L' - r.G * S) (max L L' - r.G * S + W) ?_ ?_).trans ?_
  · intro j hj
    rw [mem_filter] at hj
    obtain ⟨-, h3, h4⟩ := key j hj.1 hj.2
    have := I.wle j hj.1
    omega
  · intro j hj j' hj' hne
    rw [mem_filter] at hj hj'
    exact I.disj j hj.1 j' hj'.1 hne
      ((key j hj.1 hj.2).1.trans (key j' hj'.1 hj'.2).1.symm)
  · omega

/-- Moving `R` inside its grid cell. -/
theorem shiftR (I : Items S W U J σ o w) (h : RegInv S U L R r) (h1 : r.H * S ≤ R')
    (h2 : R' ≤ (r.H + 1) * S) :
    RegInv S U L R' r ∧
      moved J w (fun j => r.addr S L R (σ j) (o j) (w j))
        (fun j => r.addr S L R' (σ j) (o j) (w j)) ≤ (R - R') + (R' - R) + W := by
  refine ⟨⟨h.Llo, h.Lhi, h1, h2, h.lo, h.hi, h.inj, h.uni⟩, ?_⟩
  obtain ⟨σF, σE, hu⟩ := h.uni
  have hR := h.Rlo
  have key : ∀ j ∈ J, r.addr S L R (σ j) (o j) (w j) ≠ r.addr S L R' (σ j) (o j) (w j) →
      σ j = σE ∧ min R R' < r.H * S + o j + w j ∧ r.H * S + o j + w j ≤ max R R' := by
    intro j hj hne
    by_cases hs : σ j = σE
    · refine ⟨hs, ?_⟩
      by_contra hcon
      apply hne
      unfold Reg.addr
      have : (r.H * S + o j + w j ≤ R) ↔ (r.H * S + o j + w j ≤ R') := by
        rcases le_total R R' with hle | hle <;> simp only [hle, min_eq_left, min_eq_right,
          max_eq_left, max_eq_right] at hcon <;> omega
      simp only [this]
    · exfalso
      apply hne
      unfold Reg.addr
      have h3 := (hu (σ j) (I.mem j hj)).2 hs
      cases decide (r.H * S + o j + w j ≤ R) <;> cases decide (r.H * S + o j + w j ≤ R') <;>
        simp [h3]
  unfold moved
  refine (packing _ o w (min R R' - r.H * S - W) (max R R' - r.H * S) ?_ ?_).trans ?_
  · intro j hj
    rw [mem_filter] at hj
    obtain ⟨-, h3, h4⟩ := key j hj.1 hj.2
    have := I.wle j hj.1
    omega
  · intro j hj j' hj' hne
    rw [mem_filter] at hj hj'
    exact I.disj j hj.1 j' hj'.1 hne
      ((key j hj.1 hj.2).1.trans (key j' hj'.1 hj'.2).1.symm)
  · omega

/-- A grid cell that no slab owns in any zone, away from both ends. -/
theorem RegInv.fresh (h : RegInv S U L R r) (hroom : r.G + U.card + 14 ≤ r.H) :
    ∃ f, r.G + 2 ≤ f ∧ f + 2 ≤ r.H ∧ ∀ a b, ∀ σ ∈ U, r.cell a b σ ≠ f := by
  obtain ⟨σF, σE, hu⟩ := h.uni
  let B : Finset ℕ := U.image (r.cell false false) ∪
    (univ : Finset (Bool × Bool × Bool)).image
      fun x => r.cell x.1 x.2.1 (if x.2.2 then σF else σE)
  have hB : B.card < (Ico (r.G + 2) (r.H - 1)).card := by
    have h1 : B.card ≤ U.card + 8 := by
      refine (card_union_le _ _).trans (Nat.add_le_add card_image_le ?_)
      exact card_image_le.trans (by simp)
    rw [Nat.card_Ico]
    omega
  obtain ⟨f, hf, hfB⟩ := exists_mem_notMem_of_card_lt_card hB
  rw [mem_Ico] at hf
  refine ⟨f, by omega, by omega, fun a b σ hσ hc => hfB ?_⟩
  by_cases h1 : σ = σF
  · exact mem_union_right _ (mem_image.mpr ⟨(a, b, true), mem_univ _, by simpa [← h1] using hc⟩)
  by_cases h2 : σ = σE
  · exact mem_union_right _ (mem_image.mpr ⟨(a, b, false), mem_univ _, by simpa [← h2] using hc⟩)
  refine mem_union_left _ (mem_image.mpr ⟨σ, hσ, ?_⟩)
  rw [← hc]
  have h3 := (hu σ hσ).1 h1
  have h4 := (hu σ hσ).2 h2
  cases a <;> cases b <;> simp [h3, h4]

/-- `L` crosses a grid line upwards: the slab on the new front cell gets a spare cell. -/
theorem wrapL_up (I : Items S W U J σ o w) (h : RegInv S U L R r) (hL : L = (r.G + 1) * S)
    (hroom : r.G + U.card + 14 ≤ r.H) :
    ∃ r' : Reg, r'.G = r.G + 1 ∧ r'.H = r.H ∧ RegInv S U L R r' ∧
      ∀ j ∈ J, r.addr S L R (σ j) (o j) (w j) = r'.addr S L R (σ j) (o j) (w j) := by
  obtain ⟨f, hf1, hf2, hf⟩ := h.fresh hroom
  obtain ⟨σF, σE, hu⟩ := h.uni
  let c : Bool → Bool → Slab → ℕ := fun a b τ =>
    if a = true ∧ r.cell true b τ = r.G + 1 then f else r.cell true b τ
  refine ⟨⟨r.G + 1, r.H, c⟩, rfl, rfl, ⟨?_, ?_, h.Rlo, h.Rhi, ?_, ?_, ?_, ?_⟩, ?_⟩
  · exact hL.ge
  · rw [hL]; exact Nat.mul_le_mul_right S (Nat.le_succ _)
  · intro a b τ hτ
    have h1 := h.lo true b τ hτ
    simp only [Bool.toNat_true] at h1
    simp only [c]
    cases a <;> simp only [Bool.toNat_true, Bool.toNat_false, true_and, false_and,
      Bool.false_eq_true, ite_false] <;> try split_ifs
    all_goals omega
  · intro a b τ hτ
    have h1 := h.hi true b τ hτ
    simp only [c]
    split_ifs <;> omega
  · intro a b a' b' τ hτ ρ hρ he
    simp only [c] at he
    split_ifs at he with h1 h2 h2
    · exact h.inj true b true b' τ hτ ρ hρ (h1.2.trans h2.2.symm)
    · exact absurd he.symm (hf _ _ _ hρ)
    · exact absurd he (hf _ _ _ hτ)
    · exact h.inj _ _ _ _ τ hτ ρ hρ he
  · by_cases hex : ∃ ρ ∈ U, ∃ b, r.cell true b ρ = r.G + 1
    · obtain ⟨ρ, hρ, b₀, hb₀⟩ := hex
      refine ⟨ρ, σE, fun τ hτ => ⟨fun hne b => ?_, fun hne a => ?_⟩⟩
      · have : r.cell true b τ ≠ r.G + 1 := fun hc =>
          hne (h.inj _ _ _ _ τ hτ ρ hρ (hc.trans hb₀.symm))
        simp [c, this]
      · have := (hu τ hτ).2 hne true
        simp only [c, this]
    · push Not at hex
      refine ⟨σF, σE, fun τ hτ => ⟨fun _ b => ?_, fun hne a => ?_⟩⟩
      · simp [c, hex τ hτ b]
      · have := (hu τ hτ).2 hne true
        simp only [c, this]
  · intro j hj
    have h1 := I.fit j hj
    have h2 := I.pos j hj
    have h3 : r.G * S + o j < L := by rw [hL, Nat.add_mul]; omega
    have h4 : ¬ ((r.G + 1) * S + o j < L) := by omega
    simp [Reg.addr, h3, h4, c]

/-- `L` crosses a grid line downwards. -/
theorem wrapL_down (_I : Items S W U J σ o w) (h : RegInv S U L R r) (hL : L = r.G * S)
    (hG : 0 < r.G) :
    ∃ r' : Reg, r'.G + 1 = r.G ∧ r'.H = r.H ∧ RegInv S U L R r' ∧
      ∀ j ∈ J, r.addr S L R (σ j) (o j) (w j) = r'.addr S L R (σ j) (o j) (w j) := by
  obtain ⟨σF, σE, hu⟩ := h.uni
  obtain ⟨g, hg⟩ : ∃ g, r.G = g + 1 := ⟨r.G - 1, by omega⟩
  refine ⟨⟨g, r.H, fun _ b τ => r.cell false b τ⟩, hg.symm, rfl,
    ⟨?_, ?_, h.Rlo, h.Rhi, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [hL, hg]; exact Nat.mul_le_mul_right S (Nat.le_succ _)
  · rw [hL, hg]
  · intro a b τ hτ
    have h1 := h.lo false b τ hτ
    simp only [Bool.toNat_false] at h1
    have : a.toNat ≤ 1 := Bool.toNat_le a
    simp only
    omega
  · intro a b τ hτ
    exact h.hi false b τ hτ
  · intro a b a' b' τ hτ ρ hρ he
    exact h.inj _ _ _ _ τ hτ ρ hρ he
  · exact ⟨σF, σE, fun τ hτ => ⟨fun _ b => rfl, fun hne a => (hu τ hτ).2 hne false⟩⟩
  · intro j hj
    have h3 : ¬ (r.G * S + o j < L) := by omega
    simp [Reg.addr, h3]

/-- `R` crosses a grid line upwards. -/
theorem wrapR_up (I : Items S W U J σ o w) (h : RegInv S U L R r) (hR : R = (r.H + 1) * S) :
    ∃ r' : Reg, r'.G = r.G ∧ r'.H = r.H + 1 ∧ RegInv S U L R r' ∧
      ∀ j ∈ J, r.addr S L R (σ j) (o j) (w j) = r'.addr S L R (σ j) (o j) (w j) := by
  obtain ⟨σF, σE, hu⟩ := h.uni
  refine ⟨⟨r.G, r.H + 1, fun a _ τ => r.cell a true τ⟩, rfl, rfl,
    ⟨h.Llo, h.Lhi, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · exact hR.ge
  · rw [hR]; exact Nat.mul_le_mul_right S (Nat.le_succ _)
  · intro a b τ hτ
    exact h.lo a true τ hτ
  · intro a b τ hτ
    have h1 := h.hi a true τ hτ
    simp only [Bool.toNat_true] at h1
    simp only
    omega
  · intro a b a' b' τ hτ ρ hρ he
    exact h.inj _ _ _ _ τ hτ ρ hρ he
  · exact ⟨σF, σE, fun τ hτ => ⟨fun hne b => (hu τ hτ).1 hne true, fun _ a => rfl⟩⟩
  · intro j hj
    have h1 := I.fit j hj
    have h3 : r.H * S + o j + w j ≤ R := by rw [hR, Nat.add_mul]; omega
    simp [Reg.addr, h3]

/-- `R` crosses a grid line downwards: the slab on the new last cell gets a spare cell. -/
theorem wrapR_down (I : Items S W U J σ o w) (h : RegInv S U L R r) (hR : R = r.H * S)
    (hroom : r.G + U.card + 14 ≤ r.H) :
    ∃ r' : Reg, r'.G = r.G ∧ r'.H + 1 = r.H ∧ RegInv S U L R r' ∧
      ∀ j ∈ J, r.addr S L R (σ j) (o j) (w j) = r'.addr S L R (σ j) (o j) (w j) := by
  obtain ⟨f, hf1, hf2, hf⟩ := h.fresh hroom
  obtain ⟨σF, σE, hu⟩ := h.uni
  obtain ⟨g, hg⟩ : ∃ g, r.H = g + 1 := ⟨r.H - 1, by omega⟩
  let c : Bool → Bool → Slab → ℕ := fun a b τ =>
    if b = false ∧ r.cell a false τ = g then f else r.cell a false τ
  refine ⟨⟨r.G, g, c⟩, rfl, hg.symm, ⟨h.Llo, h.Lhi, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [hR, hg]; exact Nat.mul_le_mul_right S (Nat.le_succ _)
  · rw [hR, hg]
  · intro a b τ hτ
    have h1 := h.lo a false τ hτ
    have : a.toNat ≤ 1 := Bool.toNat_le a
    simp only [c]
    split_ifs <;> omega
  · intro a b τ hτ
    have h1 := h.hi a false τ hτ
    simp only [Bool.toNat_false, Nat.add_zero] at h1
    simp only [c]
    cases b <;> simp only [Bool.toNat_true, Bool.toNat_false, true_and, false_and,
      Bool.true_eq_false, ite_false] <;> try split_ifs
    all_goals omega
  · intro a b a' b' τ hτ ρ hρ he
    simp only [c] at he
    split_ifs at he with h1 h2 h2
    · exact h.inj a false a' false τ hτ ρ hρ (h1.2.trans h2.2.symm)
    · exact absurd he.symm (hf _ _ _ hρ)
    · exact absurd he (hf _ _ _ hτ)
    · exact h.inj _ _ _ _ τ hτ ρ hρ he
  · by_cases hex : ∃ ρ ∈ U, ∃ a, r.cell a false ρ = g
    · obtain ⟨ρ, hρ, a₀, ha₀⟩ := hex
      refine ⟨σF, ρ, fun τ hτ => ⟨fun hne b => ?_, fun hne a => ?_⟩⟩
      · have := (hu τ hτ).1 hne false
        simp only [c, this]
      · have : r.cell a false τ ≠ g := fun hc =>
          hne (h.inj _ _ _ _ τ hτ ρ hρ (hc.trans ha₀.symm))
        simp [c, this]
    · push Not at hex
      refine ⟨σF, σE, fun τ hτ => ⟨fun hne b => ?_, fun _ a => ?_⟩⟩
      · have := (hu τ hτ).1 hne false
        simp only [c, this]
      · simp [c, hex τ hτ a]
  · intro j hj
    have h1 := I.fit j hj
    have h2 := I.pos j hj
    have h3 : ¬ (r.H * S + o j + w j ≤ R) := by omega
    have h4 : g * S + o j + w j ≤ R := by rw [hR, hg, Nat.add_mul]; omega
    simp [Reg.addr, h3, h4, c]

/-! ## Moving an endpoint over any distance -/

/-- The address map of a region on its items. -/
def Reg.map (S L R : ℕ) (r : Reg) (σ : ℕ → Slab) (o w : ℕ → ℕ) : ℕ → ℕ :=
  fun j => r.addr S L R (σ j) (o j) (w j)

theorem moveL_up (I : Items S W U J σ o w) (m : ℕ) : ∀ {L : ℕ} {r : Reg}, RegInv S U L R r →
    L ≤ L' → L' ≤ (r.G + 1 + m) * S → L' + (U.card + 14) * S ≤ R →
    ∃ r', RegInv S U L' R r' ∧
      moved J w (r.map S L R σ o w) (r'.map S L' R σ o w) ≤ (L' - L) + (m + 1) * W := by
  induction m with
  | zero =>
    intro L r h hle hm _
    obtain ⟨h1, h2⟩ := shiftL I h (h.Llo.trans hle) (by simpa using hm)
    refine ⟨r, h1, h2.trans ?_⟩
    rw [Nat.sub_eq_zero_of_le hle]
    simp
  | succ m ih =>
    intro L r h hle hm hroom
    by_cases hs : L' ≤ (r.G + 1) * S
    · obtain ⟨h1, h2⟩ := shiftL I h (h.Llo.trans hle) hs
      refine ⟨r, h1, h2.trans ?_⟩
      rw [Nat.sub_eq_zero_of_le hle]
      nlinarith [Nat.zero_le (m * W)]
    · push Not at hs
      obtain ⟨h1, h2⟩ := shiftL (L' := (r.G + 1) * S) I h
        (Nat.mul_le_mul_right S (Nat.le_succ _)) le_rfl
      have hH : r.G + U.card + 14 ≤ r.H := by
        by_contra hcon
        push Not at hcon
        have h3 := h.Rhi
        have h4 := Nat.mul_le_mul_right S (show r.H + 1 ≤ r.G + U.card + 14 by omega)
        have h5 : (r.G + 1) * S + (U.card + 14) * S = (r.G + U.card + 14) * S + S := by ring
        omega
      obtain ⟨r1, hG1, hH1, h3, h4⟩ := wrapL_up I h1 rfl hH
      obtain ⟨r2, h5, h6⟩ := ih h3 hs.le
        (hm.trans (Nat.mul_le_mul_right S (by omega))) hroom
      refine ⟨r2, h5, ?_⟩
      have h7 : moved J w (r.map S ((r.G + 1) * S) R σ o w)
          (r1.map S ((r.G + 1) * S) R σ o w) = 0 := moved_eq_zero h4
      have h8 := moved_trans J w (r.map S L R σ o w) (r.map S ((r.G + 1) * S) R σ o w)
        (r1.map S ((r.G + 1) * S) R σ o w)
      have h9 := moved_trans J w (r.map S L R σ o w) (r1.map S ((r.G + 1) * S) R σ o w)
        (r2.map S L' R σ o w)
      have h10 : moved J w (r.map S L R σ o w) (r.map S ((r.G + 1) * S) R σ o w) ≤ _ := h2
      have h11 := h.Lhi
      have h12 : (m + 1 + 1) * W = (m + 1) * W + W := by ring
      omega

theorem moveL_down (I : Items S W U J σ o w) (m : ℕ) : ∀ {L : ℕ} {r : Reg}, RegInv S U L R r →
    L' ≤ L → r.G * S ≤ L' + m * S →
    ∃ r', RegInv S U L' R r' ∧
      moved J w (r.map S L R σ o w) (r'.map S L' R σ o w) ≤ (L - L') + (m + 1) * W := by
  induction m with
  | zero =>
    intro L r h hle hm
    obtain ⟨h1, h2⟩ := shiftL I h (by simpa using hm) (hle.trans h.Lhi)
    refine ⟨r, h1, h2.trans ?_⟩
    rw [Nat.sub_eq_zero_of_le hle]
    simp
  | succ m ih =>
    intro L r h hle hm
    by_cases hs : r.G * S ≤ L'
    · obtain ⟨h1, h2⟩ := shiftL I h hs (hle.trans h.Lhi)
      refine ⟨r, h1, h2.trans ?_⟩
      rw [Nat.sub_eq_zero_of_le hle]
      nlinarith [Nat.zero_le (m * W)]
    · push Not at hs
      obtain ⟨h1, h2⟩ := shiftL (L' := r.G * S) I h le_rfl
        (Nat.mul_le_mul_right S (Nat.le_succ _))
      have hG : 0 < r.G := by
        rcases Nat.eq_zero_or_pos r.G with h0 | h0
        · rw [h0] at hs; simp at hs
        · exact h0
      obtain ⟨r1, hG1, hH1, h3, h4⟩ := wrapL_down I h1 rfl hG
      obtain ⟨r2, h5, h6⟩ := ih h3 hs.le (by
        rw [← hG1] at hm
        have e1 : (r1.G + 1) * S = r1.G * S + S := by ring
        have e2 : (m + 1) * S = m * S + S := by ring
        omega)
      refine ⟨r2, h5, ?_⟩
      have h7 : moved J w (r.map S (r.G * S) R σ o w)
          (r1.map S (r.G * S) R σ o w) = 0 := moved_eq_zero h4
      have h8 := moved_trans J w (r.map S L R σ o w) (r.map S (r.G * S) R σ o w)
        (r1.map S (r.G * S) R σ o w)
      have h9 := moved_trans J w (r.map S L R σ o w) (r1.map S (r.G * S) R σ o w)
        (r2.map S L' R σ o w)
      have h10 : moved J w (r.map S L R σ o w) (r.map S (r.G * S) R σ o w) ≤ _ := h2
      have h11 := h.Llo
      have h12 : (m + 1 + 1) * W = (m + 1) * W + W := by ring
      omega

theorem moveR_up (I : Items S W U J σ o w) (m : ℕ) : ∀ {R : ℕ} {r : Reg}, RegInv S U L R r →
    R ≤ R' → R' ≤ (r.H + 1 + m) * S →
    ∃ r', RegInv S U L R' r' ∧
      moved J w (r.map S L R σ o w) (r'.map S L R' σ o w) ≤ (R' - R) + (m + 1) * W := by
  induction m with
  | zero =>
    intro R r h hle hm
    obtain ⟨h1, h2⟩ := shiftR I h (h.Rlo.trans hle) (by simpa using hm)
    refine ⟨r, h1, h2.trans ?_⟩
    rw [Nat.sub_eq_zero_of_le hle]
    simp
  | succ m ih =>
    intro R r h hle hm
    by_cases hs : R' ≤ (r.H + 1) * S
    · obtain ⟨h1, h2⟩ := shiftR I h (h.Rlo.trans hle) hs
      refine ⟨r, h1, h2.trans ?_⟩
      rw [Nat.sub_eq_zero_of_le hle]
      nlinarith [Nat.zero_le (m * W)]
    · push Not at hs
      obtain ⟨h1, h2⟩ := shiftR (R' := (r.H + 1) * S) I h
        (Nat.mul_le_mul_right S (Nat.le_succ _)) le_rfl
      obtain ⟨r1, hG1, hH1, h3, h4⟩ := wrapR_up I h1 rfl
      obtain ⟨r2, h5, h6⟩ := ih h3 hs.le
        (hm.trans (Nat.mul_le_mul_right S (by omega)))
      refine ⟨r2, h5, ?_⟩
      have h7 : moved J w (r.map S L ((r.H + 1) * S) σ o w)
          (r1.map S L ((r.H + 1) * S) σ o w) = 0 := moved_eq_zero h4
      have h8 := moved_trans J w (r.map S L R σ o w) (r.map S L ((r.H + 1) * S) σ o w)
        (r1.map S L ((r.H + 1) * S) σ o w)
      have h9 := moved_trans J w (r.map S L R σ o w) (r1.map S L ((r.H + 1) * S) σ o w)
        (r2.map S L R' σ o w)
      have h10 : moved J w (r.map S L R σ o w) (r.map S L ((r.H + 1) * S) σ o w) ≤ _ := h2
      have h11 := h.Rhi
      have h12 : (m + 1 + 1) * W = (m + 1) * W + W := by ring
      omega

theorem moveR_down (I : Items S W U J σ o w) (m : ℕ) : ∀ {R : ℕ} {r : Reg}, RegInv S U L R r →
    R' ≤ R → r.H * S ≤ R' + m * S → L + (U.card + 14) * S ≤ R' →
    ∃ r', RegInv S U L R' r' ∧
      moved J w (r.map S L R σ o w) (r'.map S L R' σ o w) ≤ (R - R') + (m + 1) * W := by
  induction m with
  | zero =>
    intro R r h hle hm _
    obtain ⟨h1, h2⟩ := shiftR I h (by simpa using hm) (hle.trans h.Rhi)
    refine ⟨r, h1, h2.trans ?_⟩
    rw [Nat.sub_eq_zero_of_le hle]
    simp
  | succ m ih =>
    intro R r h hle hm hroom
    by_cases hs : r.H * S ≤ R'
    · obtain ⟨h1, h2⟩ := shiftR I h hs (hle.trans h.Rhi)
      refine ⟨r, h1, h2.trans ?_⟩
      rw [Nat.sub_eq_zero_of_le hle]
      nlinarith [Nat.zero_le (m * W)]
    · push Not at hs
      obtain ⟨h1, h2⟩ := shiftR (R' := r.H * S) I h le_rfl
        (Nat.mul_le_mul_right S (Nat.le_succ _))
      have hH : r.G + U.card + 14 ≤ r.H := by
        by_contra hcon
        push Not at hcon
        have h3 := h.Llo
        have h4 := Nat.mul_le_mul_right S hcon.le
        have h5 : r.G * S + (U.card + 14) * S = (r.G + U.card + 14) * S := by ring
        omega
      obtain ⟨r1, hG1, hH1, h3, h4⟩ := wrapR_down I h1 rfl hH
      obtain ⟨r2, h5, h6⟩ := ih h3 hs.le (by
        rw [← hH1] at hm
        have e1 : (r1.H + 1) * S = r1.H * S + S := by ring
        have e2 : (m + 1) * S = m * S + S := by ring
        omega) hroom
      refine ⟨r2, h5, ?_⟩
      have h7 : moved J w (r.map S L (r.H * S) σ o w)
          (r1.map S L (r.H * S) σ o w) = 0 := moved_eq_zero h4
      have h8 := moved_trans J w (r.map S L R σ o w) (r.map S L (r.H * S) σ o w)
        (r1.map S L (r.H * S) σ o w)
      have h9 := moved_trans J w (r.map S L R σ o w) (r1.map S L (r.H * S) σ o w)
        (r2.map S L R' σ o w)
      have h10 : moved J w (r.map S L R σ o w) (r.map S L (r.H * S) σ o w) ≤ _ := h2
      have h11 := h.Rlo
      have h12 : (m + 1 + 1) * W = (m + 1) * W + W := by ring
      omega

/-- Number of grid lines crossed over a distance `d`, charged to the distance. -/
theorem crossings {S W d : ℕ} (hS : 0 < S) (hW : W ≤ S) :
    ∃ m, d ≤ m * S ∧ m * W ≤ d + W := by
  refine ⟨(d + S - 1) / S, ?_, ?_⟩
  · have := Nat.lt_div_mul_add (a := d + S - 1) hS
    omega
  · rcases Nat.eq_zero_or_pos d with h0 | h0
    · subst h0
      rw [Nat.div_eq_of_lt (by omega)]
      simp
    · have h1 : (d + S - 1) / S = (d - 1) / S + 1 := by
        rw [← Nat.add_div_right _ hS]; congr 1; omega
      have h2 : (d - 1) / S * W ≤ (d - 1) / S * S := Nat.mul_le_mul_left _ hW
      have h3 := Nat.div_mul_le_self (d - 1) S
      rw [h1, Nat.add_mul, Nat.one_mul]
      omega

/-- **Elastic region.**  The endpoints can be moved to any new position that leaves room for the
active slabs, at a cost proportional to the distance plus the maximum slot width. -/
theorem moveLR (I : Items S W U J σ o w) (hS : 0 < S) (hW : W ≤ S) (h : RegInv S U L R r)
    (hroom : L' + (U.card + 14) * S ≤ R') :
    ∃ r', RegInv S U L' R' r' ∧
      moved J w (r.map S L R σ o w) (r'.map S L' R' σ o w) ≤
        2 * ((L - L') + (L' - L) + (R - R') + (R' - R)) + 8 * W := by
  obtain ⟨m1, hm1, hc1⟩ := crossings (d := L - min L L') hS hW
  obtain ⟨r1, h1, e1⟩ := moveL_down (L' := min L L') I m1 h (min_le_left _ _) (by
    have := h.Llo; omega)
  obtain ⟨m2, hm2, hc2⟩ := crossings (d := max R R' - R) hS hW
  obtain ⟨r2, h2, e2⟩ := moveR_up (R' := max R R') I m2 h1 (le_max_left _ _) (by
    have := h1.Rhi
    have e : (r1.H + 1 + m2) * S = (r1.H + 1) * S + m2 * S := by ring
    omega)
  obtain ⟨m3, hm3, hc3⟩ := crossings (d := L' - min L L') hS hW
  obtain ⟨r3, h3, e3⟩ := moveL_up (L' := L') I m3 h2 (min_le_right _ _) (by
    have := h2.Lhi
    have e : (r2.G + 1 + m3) * S = (r2.G + 1) * S + m3 * S := by ring
    omega) (hroom.trans (le_max_right _ _))
  obtain ⟨m4, hm4, hc4⟩ := crossings (d := max R R' - R') hS hW
  obtain ⟨r4, h4, e4⟩ := moveR_down (R' := R') I m4 h3 (le_max_right _ _) (by
    have := h3.Rlo; omega) hroom
  refine ⟨r4, h4, ?_⟩
  have t1 := moved_trans J w (r.map S L R σ o w) (r1.map S (min L L') R σ o w)
    (r2.map S (min L L') (max R R') σ o w)
  have t2 := moved_trans J w (r.map S L R σ o w) (r2.map S (min L L') (max R R') σ o w)
    (r3.map S L' (max R R') σ o w)
  have t3 := moved_trans J w (r.map S L R σ o w) (r3.map S L' (max R R') σ o w)
    (r4.map S L' R' σ o w)
  have a1 : (m1 + 1) * W = m1 * W + W := by ring
  have a2 : (m2 + 1) * W = m2 * W + W := by ring
  have a3 : (m3 + 1) * W = m3 * W + W := by ring
  have a4 : (m4 + 1) * W = m4 * W + W := by ring
  omega

/-- A new slab gets a spare cell; the cells of the other slabs are unchanged. -/
theorem addSlab (h : RegInv S U L R r) (hroom : L + (U.card + 15) * S ≤ R) (hS : 0 < S)
    (ρ : Slab) :
    ∃ r', RegInv S (insert ρ U) L R r' ∧
      ∀ τ ∈ U, ∀ o w, r.addr S L R τ o w = r'.addr S L R τ o w := by
  by_cases hρ : ρ ∈ U
  · exact ⟨r, by rwa [insert_eq_of_mem hρ], fun _ _ _ _ => rfl⟩
  have hH : r.G + U.card + 14 ≤ r.H := by
    by_contra hcon
    push Not at hcon
    have h1 := h.Llo
    have h2 := h.Rhi
    have h3 := Nat.mul_lt_mul_of_pos_right hcon hS
    have h4 : r.G * S + (U.card + 15) * S = (r.G + U.card + 14) * S + S := by ring
    have h5 : (r.H + 1) * S = r.H * S + S := by ring
    omega
  obtain ⟨f, hf1, hf2, hf⟩ := h.fresh hH
  obtain ⟨σF, σE, hu⟩ := h.uni
  have hne : ∀ τ ∈ U, τ ≠ ρ := fun τ hτ he => hρ (he ▸ hτ)
  refine ⟨⟨r.G, r.H, fun a b τ => if τ = ρ then f else r.cell a b τ⟩,
    ⟨h.Llo, h.Lhi, h.Rlo, h.Rhi, ?_, ?_, ?_, σF, σE, ?_⟩, ?_⟩
  · intro a b τ hτ
    have : a.toNat ≤ 1 := Bool.toNat_le a
    rcases mem_insert.mp hτ with rfl | hτ
    · simp; omega
    · simpa [hne τ hτ] using h.lo a b τ hτ
  · intro a b τ hτ
    rcases mem_insert.mp hτ with rfl | hτ
    · simp; omega
    · simpa [hne τ hτ] using h.hi a b τ hτ
  · intro a b a' b' τ hτ τ' hτ' he
    by_cases e1 : τ = ρ <;> by_cases e2 : τ' = ρ
    · exact e1.trans e2.symm
    · have hm := (mem_insert.mp hτ').resolve_left e2
      simp only [e1, e2, ite_true, ite_false] at he
      exact absurd he.symm (hf _ _ _ hm)
    · have hm := (mem_insert.mp hτ).resolve_left e1
      simp only [e1, e2, ite_true, ite_false] at he
      exact absurd he (hf _ _ _ hm)
    · simp only [e1, e2, ite_false] at he
      exact h.inj _ _ _ _ τ ((mem_insert.mp hτ).resolve_left e1) τ'
        ((mem_insert.mp hτ').resolve_left e2) he
  · intro τ hτ
    rcases mem_insert.mp hτ with rfl | hτ
    · simp
    · simpa [hne τ hτ] using hu τ hτ
  · intro τ hτ o w
    simp [Reg.addr, hne τ hτ]

/-- An empty region. -/
theorem exists_empty (hS : 0 < S) (L R : ℕ) : ∃ r, RegInv S ∅ L R r := by
  have key : ∀ x : ℕ, x / S * S ≤ x ∧ x ≤ (x / S + 1) * S := fun x => by
    have h1 := Nat.div_mul_le_self x S
    have h2 := Nat.lt_div_mul_add (a := x) hS
    rw [Nat.add_mul]
    omega
  exact ⟨⟨L / S, R / S, fun _ _ _ => 0⟩, (key L).1, (key L).2, (key R).1, (key R).2,
    by simp, by simp, by simp, (0, 0), (0, 0), by simp⟩

end TinyRealloc
