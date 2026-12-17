import MRGridH2Square.Reduction
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Explicit Single-Exponential Good Labeling over `𝔽₂^d`

We construct:
1. The Kane–Lovett–Rao (2017) simple-cycle-free labeling `klrLabel k` on `K_{2^{k+1}, 2^{k+1}}`
   of bit-length `klrDim k ≤ 3 * 2^{k+1}`.
2. Our 4-block recursive labeling `gammaLabel k` on `K_{2^{k+1}, 2^{k+1}}` of bit-length
   `gammaDim k ≤ 16 * 2^{k+1}`, and prove `GoodLabeling (2^{k+1}) (GammaSpace k) (gammaLabel k)`.
-/

namespace MrGridH2

/-- Bit-length of the KLR simple-cycle-free labeling on `K_{2^{k+1}, 2^{k+1}}`. -/
def klrDim : ℕ → ℕ
  | 0 => 1
  | k + 1 => 2 ^ (k + 2) + 2 ^ (k + 1) + klrDim k

/-- Bit-length of our 4-block labeling on `K_{2^{k+1}, 2^{k+1}}`. -/
def gammaDim : ℕ → ℕ
  | 0 => 1
  | k + 1 => 2 ^ (k + 2) + 2 ^ (k + 2) + 4 * klrDim k + gammaDim k

lemma klrDim_le (k : ℕ) : klrDim k ≤ 3 * 2 ^ (k + 1) := by
  induction k with
  | zero => decide
  | succ k ih =>
    simp only [klrDim]
    have hpow : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := by ring
    omega

lemma gammaDim_le (k : ℕ) : gammaDim k ≤ 16 * 2 ^ (k + 1) := by
  induction k with
  | zero => decide
  | succ k ih =>
    simp only [gammaDim]
    have hklr := klrDim_le k
    have hpow : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := by ring
    omega

lemma gammaDim_pos (k : ℕ) : 0 < gammaDim k := by
  cases k with
  | zero => decide
  | succ k => simp only [gammaDim]; positivity

/-- Ambient `𝔽₂`-vector space for the KLR labeling at scale `2^{k+1}`. -/
def KlrSpace : ℕ → Type
  | 0 => ZMod 2
  | k + 1 => (Fin (2 ^ (k + 2)) → ZMod 2) × (Fin (2 ^ (k + 1)) → ZMod 2) × KlrSpace k

/-- Ambient `𝔽₂`-vector space for our 4-block labeling at scale `2^{k+1}`. -/
def GammaSpace : ℕ → Type
  | 0 => ZMod 2
  | k + 1 =>
    (Fin (2 ^ (k + 2)) → ZMod 2) ×
    (Fin (2 ^ (k + 2)) → ZMod 2) ×
    (Bool × Bool → KlrSpace k) ×
    GammaSpace k

instance instAddCommGroupKlrSpace : ∀ k, AddCommGroup (KlrSpace k)
  | 0 => inferInstanceAs (AddCommGroup (ZMod 2))
  | k + 1 =>
    letI := instAddCommGroupKlrSpace k
    inferInstanceAs (AddCommGroup ((Fin (2 ^ (k + 2)) → ZMod 2) × (Fin (2 ^ (k + 1)) → ZMod 2) × KlrSpace k))

instance instModuleKlrSpace : ∀ k, Module (ZMod 2) (KlrSpace k)
  | 0 => inferInstanceAs (Module (ZMod 2) (ZMod 2))
  | k + 1 =>
    letI := instAddCommGroupKlrSpace k
    letI := instModuleKlrSpace k
    inferInstanceAs (Module (ZMod 2) ((Fin (2 ^ (k + 2)) → ZMod 2) × (Fin (2 ^ (k + 1)) → ZMod 2) × KlrSpace k))

instance instFintypeKlrSpace : ∀ k, Fintype (KlrSpace k)
  | 0 => inferInstanceAs (Fintype (ZMod 2))
  | k + 1 =>
    letI := instFintypeKlrSpace k
    inferInstanceAs (Fintype ((Fin (2 ^ (k + 2)) → ZMod 2) × (Fin (2 ^ (k + 1)) → ZMod 2) × KlrSpace k))

instance instAddCommGroupGammaSpace : ∀ k, AddCommGroup (GammaSpace k)
  | 0 => inferInstanceAs (AddCommGroup (ZMod 2))
  | k + 1 =>
    letI := instAddCommGroupKlrSpace k
    letI := instAddCommGroupGammaSpace k
    inferInstanceAs (AddCommGroup ((Fin (2 ^ (k + 2)) → ZMod 2) × (Fin (2 ^ (k + 2)) → ZMod 2) × (Bool × Bool → KlrSpace k) × GammaSpace k))

instance instModuleGammaSpace : ∀ k, Module (ZMod 2) (GammaSpace k)
  | 0 => inferInstanceAs (Module (ZMod 2) (ZMod 2))
  | k + 1 =>
    letI := instAddCommGroupKlrSpace k
    letI := instModuleKlrSpace k
    letI := instAddCommGroupGammaSpace k
    letI := instModuleGammaSpace k
    inferInstanceAs (Module (ZMod 2) ((Fin (2 ^ (k + 2)) → ZMod 2) × (Fin (2 ^ (k + 2)) → ZMod 2) × (Bool × Bool → KlrSpace k) × GammaSpace k))

instance instFintypeGammaSpace : ∀ k, Fintype (GammaSpace k)
  | 0 => inferInstanceAs (Fintype (ZMod 2))
  | k + 1 =>
    letI := instFintypeKlrSpace k
    letI := instFintypeGammaSpace k
    inferInstanceAs (Fintype ((Fin (2 ^ (k + 2)) → ZMod 2) × (Fin (2 ^ (k + 2)) → ZMod 2) × (Bool × Bool → KlrSpace k) × GammaSpace k))

lemma card_klrSpace (k : ℕ) : Fintype.card (KlrSpace k) = 2 ^ klrDim k := by
  induction k with
  | zero => decide
  | succ k ih =>
    change Fintype.card ((Fin (2 ^ (k + 2)) → ZMod 2) × (Fin (2 ^ (k + 1)) → ZMod 2) × KlrSpace k) =
      2 ^ (2 ^ (k + 2) + 2 ^ (k + 1) + klrDim k)
    simp only [Fintype.card_prod, Fintype.card_fun, ZMod.card, Fintype.card_fin, ih]
    rw [pow_add, pow_add]; ring

lemma card_gammaSpace (k : ℕ) : Fintype.card (GammaSpace k) = 2 ^ gammaDim k := by
  induction k with
  | zero => decide
  | succ k ih =>
    change Fintype.card ((Fin (2 ^ (k + 2)) → ZMod 2) × (Fin (2 ^ (k + 2)) → ZMod 2) ×
      (Bool × Bool → KlrSpace k) × GammaSpace k) =
      2 ^ (2 ^ (k + 2) + 2 ^ (k + 2) + 4 * klrDim k + gammaDim k)
    simp only [Fintype.card_prod, Fintype.card_fun, ZMod.card, Fintype.card_fin,
      Fintype.card_bool, card_klrSpace, ih]
    rw [← pow_mul]
    rw [show klrDim k * (2 * 2) = 4 * klrDim k by ring]
    rw [pow_add, pow_add, pow_add]
    ring

/-- Standard basis vector `e_i` in `Fin m → ZMod 2`. -/
def unitVec {m : ℕ} (i : Fin m) : Fin m → ZMod 2 :=
  fun x => if x = i then 1 else 0

/-- Quadrant indicator `(x < m, y < m) : Bool × Bool`. -/
def quadrant {m : ℕ} (e : BipartiteEdge (2 * m)) : Bool × Bool :=
  (decide (e.1.val < m), decide (e.2.val < m))

/-- Modulo-`m` projection of a vertex in `Fin (2 * m)` to `Fin m`. -/
def modHalf {m : ℕ} (hm : 0 < m) (x : Fin (2 * m)) : Fin m :=
  ⟨x.val % m, Nat.mod_lt _ hm⟩

/-- Modulo-`m` projection of an edge in `K_{2m, 2m}` to `K_{m, m}`. -/
def projEdge {m : ℕ} (hm : 0 < m) (e : BipartiteEdge (2 * m)) : BipartiteEdge m :=
  (modHalf hm e.1, modHalf hm e.2)

/-- Recursive KLR simple-cycle-free labeling on `K_{2^{k+1}, 2^{k+1}}`. -/
def klrLabel : (k : ℕ) → BipartiteEdge (2 ^ (k + 1)) → KlrSpace k
  | 0, e => if e = (⟨0, by decide⟩, ⟨0, by decide⟩) then (1 : ZMod 2) else (0 : ZMod 2)
  | k + 1, e =>
    let m := 2 ^ (k + 1)
    let hm : 0 < m := by positivity
    let b1 : Fin (2 ^ (k + 2)) → ZMod 2 :=
      if e.2.val < m then unitVec e.1 else 0
    let b2 : Fin (2 ^ (k + 1)) → ZMod 2 :=
      if e.1.val < m then unitVec ⟨e.2.val % m, Nat.mod_lt _ hm⟩ else 0
    let b3 : KlrSpace k :=
      klrLabel k (⟨e.1.val % m, Nat.mod_lt _ hm⟩, ⟨e.2.val % m, Nat.mod_lt _ hm⟩)
    (b1, b2, b3)

/-- Recursive 4-block labeling on `K_{2^{k+1}, 2^{k+1}}`. -/
def gammaLabel : (k : ℕ) → BipartiteEdge (2 ^ (k + 1)) → GammaSpace k
  | 0, e => if e = (⟨0, by decide⟩, ⟨0, by decide⟩) then (1 : ZMod 2) else (0 : ZMod 2)
  | k + 1, e =>
    let m := 2 ^ (k + 1)
    let hm : 0 < m := by positivity
    let b1 : Fin (2 ^ (k + 2)) → ZMod 2 :=
      if e.2.val < m then unitVec e.1 else 0
    let b2 : Fin (2 ^ (k + 2)) → ZMod 2 :=
      if e.1.val < m then unitVec e.2 else 0
    let q : Bool × Bool := (decide (e.1.val < m), decide (e.2.val < m))
    let e' : BipartiteEdge (2 ^ (k + 1)) :=
      (⟨e.1.val % m, Nat.mod_lt _ hm⟩, ⟨e.2.val % m, Nat.mod_lt _ hm⟩)
    let b3 : Bool × Bool → KlrSpace k :=
      fun q' => if q' = q then klrLabel k e' else 0
    let b4 : GammaSpace k := gammaLabel k e'
    (b1, b2, b3, b4)

/-! ### Transition Lemmas on Simple Cycles -/

/-- On a cyclic Boolean array `P : Fin len → Bool` that takes both `true` and `false`,
there exists an index `a` where `P` flips from `true` (at `prev`) to `false` (at `a`). -/
lemma exists_bool_flip {len : ℕ} (hlen : 2 ≤ len) (P : Fin len → Bool)
    (ht : ∃ i, P i = true) (hf : ∃ j, P j = false) :
    ∃ a : Fin len, P ⟨(a.val + len - 1) % len, Nat.mod_lt _ (by omega)⟩ = true ∧ P a = false := by
  obtain ⟨i, hi⟩ := ht
  obtain ⟨j, hj⟩ := hf
  -- Walk forward from `i` by `d` steps until hitting `j`
  let step (t : ℕ) : Fin len := ⟨(i.val + t) % len, Nat.mod_lt _ (by omega)⟩
  have hex : ∃ d, P (step d) = false := by
    refine ⟨(j.val + len - i.val) % len, ?_⟩
    have hstep : step ((j.val + len - i.val) % len) = j := by
      ext
      simp only [step]
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have h1 : i.val + (j.val + len - i.val) = j.val + len := by have := i.isLt; omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
    rw [hstep]; exact hj
  let d₀ := Nat.find hex
  have hd₀_false : P (step d₀) = false := Nat.find_spec hex
  have hd₀_pos : 0 < d₀ := by
    by_contra h0
    have hd : d₀ = 0 := by omega
    rw [hd] at hd₀_false
    have hs0 : step 0 = i := by ext; simp [step, Nat.mod_eq_of_lt i.isLt]
    rw [hs0, hi] at hd₀_false
    cases hd₀_false
  have hprev_true : P (step (d₀ - 1)) = true := by
    have hnot : P (step (d₀ - 1)) ≠ false := Nat.find_min hex (by omega)
    cases h : P (step (d₀ - 1))
    · exact absurd h hnot
    · rfl
  refine ⟨step d₀, ?_, hd₀_false⟩
  have hprev_eq : (⟨((step d₀).val + len - 1) % len, Nat.mod_lt _ (by omega)⟩ : Fin len) = step (d₀ - 1) := by
    ext
    simp only [step]
    have hpos : 0 < len := by omega
    have h1 : (i.val + d₀) % len = (i.val + (d₀ - 1) + 1) % len := by congr 1; omega
    rw [h1]
    have hlt := Nat.mod_lt (i.val + (d₀ - 1)) hpos
    by_cases hlt1 : (i.val + (d₀ - 1)) % len + 1 < len
    · have hmod : (i.val + (d₀ - 1) + 1) % len = (i.val + (d₀ - 1)) % len + 1 := by
        rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < len), Nat.mod_eq_of_lt hlt1]
      rw [hmod]
      have hsub : (i.val + (d₀ - 1)) % len + 1 + len - 1 = (i.val + (d₀ - 1)) % len + len := by omega
      rw [hsub, Nat.add_mod_right, Nat.mod_mod]
    · have heq : (i.val + (d₀ - 1)) % len + 1 = len := by omega
      have hmod : (i.val + (d₀ - 1) + 1) % len = 0 := by
        rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < len), heq, Nat.mod_self]
      rw [hmod, zero_add, Nat.mod_eq_of_lt (by omega : len - 1 < len)]
      omega
  rw [hprev_eq]; exact hprev_true

/-- If a simple cycle `C` in `K_{2m, 2m}` has column vertices both `< m` and `≥ m`,
then there exist two distinct rows `r₁ ≠ r₂` in `C.rowVertices` at which `C` has
an odd number (specifically 1) of edges with `col.val < m`. -/
lemma exists_two_row_transitions {m : ℕ} (C : SimpleCycle (2 * m))
    (hlt : ∃ i, (C.cols i).val < m) (hge : ∃ j, m ≤ (C.cols j).val) :
    ∃ r₁ r₂ : Fin (2 * m), r₁ ≠ r₂ ∧
      r₁ ∈ C.rowVertices ∧ r₂ ∈ C.rowVertices ∧
      (∑ e ∈ C.edges, if e.2.val < m then unitVec e.1 r₁ else 0) = 1 ∧
      (∑ e ∈ C.edges, if e.2.val < m then unitVec e.1 r₂ else 0) = 1 := by
  let P : Fin C.len → Bool := fun i => decide ((C.cols i).val < m)
  obtain ⟨i, hi⟩ := hlt
  obtain ⟨j, hj⟩ := hge
  have ht : ∃ i, P i = true := ⟨i, by simp [P, hi]⟩
  have hf : ∃ j, P j = false := ⟨j, by simp [P]; omega⟩
  obtain ⟨a₁, ha₁_prev, ha₁_cur⟩ := exists_bool_flip C.hlen P ht hf
  obtain ⟨a₂, ha₂_prev, ha₂_cur⟩ := exists_bool_flip C.hlen (fun x => !P x)
    ⟨j, by simp [P]; omega⟩ ⟨i, by simp [P, hi]⟩
  have ha₁_ne_a₂ : a₁ ≠ a₂ := by
    intro h; subst h; simp [ha₁_cur] at ha₂_cur
  have hsum_row : ∀ a : Fin C.len,
      (∑ e ∈ C.edges, if e.2.val < m then unitVec e.1 (C.rows a) else 0) =
      (if (C.cols a).val < m then (1 : ZMod 2) else 0) +
      (if (C.cols (C.prevIdx a)).val < m then (1 : ZMod 2) else 0) := by
    intro a
    -- Only the 2 edges of `C` in row `C.rows a` can have `unitVec e.1 (C.rows a) ≠ 0`
    have hsupp : ∑ e ∈ C.edges, (if e.2.val < m then unitVec e.1 (C.rows a) else 0) =
        ∑ e ∈ C.edges.filter (fun e => incident (Sum.inl (C.rows a)) e),
          (if e.2.val < m then (1 : ZMod 2) else 0) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun e _ => ?_
      simp only [incident, Sum.inl.injEq, reduceCtorEq, or_false, unitVec]
      by_cases h1 : C.rows a = e.1
      · simp [h1]
      · have h2 : e.1 ≠ C.rows a := Ne.symm h1
        simp [h1, h2]
    rw [hsupp, C.filter_row_eq (C.rows a), dif_pos ⟨a, rfl⟩]
    generalize_proofs hp
    have hch : hp.choose = a := C.rows_inj hp.choose_spec
    rw [hch, Finset.sum_pair]
    intro heq
    have hc : C.cols a = C.cols (C.prevIdx a) := congrArg Prod.snd heq
    have hidx : a = C.prevIdx a := C.cols_inj hc
    have hnxt : C.nextIdx a = a := by
      calc C.nextIdx a = C.nextIdx (C.prevIdx a) := congrArg C.nextIdx hidx
        _ = a := C.nextIdx_prevIdx a
    exact C.nextIdx_ne_self a hnxt
  refine ⟨C.rows a₁, C.rows a₂, fun h => ha₁_ne_a₂ (C.rows_inj h),
    Finset.mem_image_of_mem _ (Finset.mem_univ _),
    Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_, ?_⟩
  · rw [hsum_row a₁]
    have h1 : ¬ (C.cols a₁).val < m := by simpa [P] using ha₁_cur
    have h2 : (C.cols (C.prevIdx a₁)).val < m := by simpa [P, SimpleCycle.prevIdx] using ha₁_prev
    simp [h1, h2]
  · rw [hsum_row a₂]
    have h1 : (C.cols a₂).val < m := by simpa [P] using ha₂_cur
    have h2 : ¬ (C.cols (C.prevIdx a₂)).val < m := by simpa [P, SimpleCycle.prevIdx] using ha₂_prev
    simp [h1, h2]

/-- Symmetric lemma for column transitions: if `C` has row vertices both `< m` and `≥ m`,
then there exist two distinct columns `c₁ ≠ c₂` in `C.colVertices` at which `C` has
exactly 1 incident edge with `row.val < m`. -/
lemma exists_two_col_transitions {m : ℕ} (C : SimpleCycle (2 * m))
    (hlt : ∃ i, (C.rows i).val < m) (hge : ∃ j, m ≤ (C.rows j).val) :
    ∃ c₁ c₂ : Fin (2 * m), c₁ ≠ c₂ ∧
      c₁ ∈ C.colVertices ∧ c₂ ∈ C.colVertices ∧
      (∑ e ∈ C.edges, if e.1.val < m then unitVec e.2 c₁ else 0) = 1 ∧
      (∑ e ∈ C.edges, if e.1.val < m then unitVec e.2 c₂ else 0) = 1 := by
  let P : Fin C.len → Bool := fun i => decide ((C.rows i).val < m)
  obtain ⟨i, hi⟩ := hlt
  obtain ⟨j, hj⟩ := hge
  have ht : ∃ i, P i = true := ⟨i, by simp [P, hi]⟩
  have hf : ∃ j, P j = false := ⟨j, by simp [P]; omega⟩
  obtain ⟨a₁, ha₁_prev, ha₁_cur⟩ := exists_bool_flip C.hlen P ht hf
  obtain ⟨a₂, ha₂_prev, ha₂_cur⟩ := exists_bool_flip C.hlen (fun x => !P x)
    ⟨j, by simp [P]; omega⟩ ⟨i, by simp [P, hi]⟩
  let b₁ := C.prevIdx a₁
  let b₂ := C.prevIdx a₂
  have hb₁_ne_b₂ : b₁ ≠ b₂ := by
    intro h
    have : C.nextIdx b₁ = C.nextIdx b₂ := congrArg C.nextIdx h
    rw [C.nextIdx_prevIdx, C.nextIdx_prevIdx] at this
    subst this; simp [ha₁_cur] at ha₂_cur
  have hsum_col : ∀ b : Fin C.len,
      (∑ e ∈ C.edges, if e.1.val < m then unitVec e.2 (C.cols b) else 0) =
      (if (C.rows b).val < m then (1 : ZMod 2) else 0) +
      (if (C.rows (C.nextIdx b)).val < m then (1 : ZMod 2) else 0) := by
    intro b
    have hsupp : ∑ e ∈ C.edges, (if e.1.val < m then unitVec e.2 (C.cols b) else 0) =
        ∑ e ∈ C.edges.filter (fun e => incident (Sum.inr (C.cols b)) e),
          (if e.1.val < m then (1 : ZMod 2) else 0) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun e _ => ?_
      simp only [incident, Sum.inr.injEq, reduceCtorEq, false_or, unitVec]
      by_cases h1 : C.cols b = e.2
      · simp [h1]
      · have h2 : e.2 ≠ C.cols b := Ne.symm h1
        simp [h1, h2]
    rw [hsupp, C.filter_col_eq (C.cols b), dif_pos ⟨b, rfl⟩]
    generalize_proofs hp
    have hch : hp.choose = b := C.cols_inj hp.choose_spec
    rw [hch, Finset.sum_pair]
    intro heq
    have hr : C.rows b = C.rows (C.nextIdx b) := congrArg Prod.fst heq
    exact C.nextIdx_ne_self b (C.rows_inj hr).symm
  refine ⟨C.cols b₁, C.cols b₂, fun h => hb₁_ne_b₂ (C.cols_inj h),
    Finset.mem_image_of_mem _ (Finset.mem_univ _),
    Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_, ?_⟩
  · rw [hsum_col b₁, C.nextIdx_prevIdx]
    have h1 : (C.rows b₁).val < m := by simpa [P, b₁, SimpleCycle.prevIdx] using ha₁_prev
    have h2 : ¬ (C.rows a₁).val < m := by simpa [P] using ha₁_cur
    simp [h1, h2]
  · rw [hsum_col b₂, C.nextIdx_prevIdx]
    have h1 : ¬ (C.rows b₂).val < m := by simpa [P, b₂, SimpleCycle.prevIdx] using ha₂_prev
    have h2 : (C.rows a₂).val < m := by simpa [P] using ha₂_cur
    simp [h1, h2]

/-- Project a simple cycle `C` lying entirely in one quadrant of `K_{2m, 2m}` down to `K_{m, m}`. -/
def projectCycle {m : ℕ} (hm : 0 < m) (C : SimpleCycle (2 * m))
    (hrow_same : (∀ i, (C.rows i).val < m) ∨ (∀ i, m ≤ (C.rows i).val))
    (hcol_same : (∀ i, (C.cols i).val < m) ∨ (∀ i, m ≤ (C.cols i).val)) :
    SimpleCycle m where
  len := C.len
  hlen := C.hlen
  rows := fun i => ⟨(C.rows i).val % m, Nat.mod_lt _ hm⟩
  cols := fun i => ⟨(C.cols i).val % m, Nat.mod_lt _ hm⟩
  rows_inj := by
    intro i j hij
    have hv : (C.rows i).val % m = (C.rows j).val % m := congrArg Fin.val hij
    apply C.rows_inj; ext
    rcases hrow_same with hlt | hge
    · rw [Nat.mod_eq_of_lt (hlt i), Nat.mod_eq_of_lt (hlt j)] at hv; exact hv
    · have hi := (C.rows i).isLt; have hj := (C.rows j).isLt
      have hgei := hge i; have hgej := hge j
      have hmi : (C.rows i).val % m = (C.rows i).val - m := by
        rw [← Nat.mod_eq_of_lt (by omega : (C.rows i).val - m < m)]
        conv_lhs => rw [show (C.rows i).val = (C.rows i).val - m + m by omega, Nat.add_mod_right]
      have hmj : (C.rows j).val % m = (C.rows j).val - m := by
        rw [← Nat.mod_eq_of_lt (by omega : (C.rows j).val - m < m)]
        conv_lhs => rw [show (C.rows j).val = (C.rows j).val - m + m by omega, Nat.add_mod_right]
      rw [hmi, hmj] at hv; omega
  cols_inj := by
    intro i j hij
    have hv : (C.cols i).val % m = (C.cols j).val % m := congrArg Fin.val hij
    apply C.cols_inj; ext
    rcases hcol_same with hlt | hge
    · rw [Nat.mod_eq_of_lt (hlt i), Nat.mod_eq_of_lt (hlt j)] at hv; exact hv
    · have hi := (C.cols i).isLt; have hj := (C.cols j).isLt
      have hgei := hge i; have hgej := hge j
      have hmi : (C.cols i).val % m = (C.cols i).val - m := by
        rw [← Nat.mod_eq_of_lt (by omega : (C.cols i).val - m < m)]
        conv_lhs => rw [show (C.cols i).val = (C.cols i).val - m + m by omega, Nat.add_mod_right]
      have hmj : (C.cols j).val % m = (C.cols j).val - m := by
        rw [← Nat.mod_eq_of_lt (by omega : (C.cols j).val - m < m)]
        conv_lhs => rw [show (C.cols j).val = (C.cols j).val - m + m by omega, Nat.add_mod_right]
      rw [hmi, hmj] at hv; omega

lemma projectCycle_edges {m : ℕ} (hm : 0 < m) (C : SimpleCycle (2 * m))
    (hrow_same : (∀ i, (C.rows i).val < m) ∨ (∀ i, m ≤ (C.rows i).val))
    (hcol_same : (∀ i, (C.cols i).val < m) ∨ (∀ i, m ≤ (C.cols i).val)) :
    (projectCycle hm C hrow_same hcol_same).edges = C.edges.image (projEdge hm) := by
  ext e'
  simp only [SimpleCycle.mem_edges_iff, Finset.mem_image, projEdge, modHalf, projectCycle,
    SimpleCycle.nextIdx]
  constructor
  · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact ⟨(C.rows i, C.cols i), Or.inl ⟨i, rfl⟩, rfl⟩
    · exact ⟨(C.rows (C.nextIdx i), C.cols i), Or.inr ⟨i, rfl⟩, rfl⟩
  · rintro ⟨e, (⟨i, rfl⟩ | ⟨i, rfl⟩), rfl⟩
    · exact Or.inl ⟨i, rfl⟩
    · exact Or.inr ⟨i, rfl⟩

lemma projEdge_injOn_quadrant {m : ℕ} (hm : 0 < m) (q : Bool × Bool) :
    Set.InjOn (projEdge hm) {e : BipartiteEdge (2 * m) | quadrant e = q} := by
  intro e₁ he₁ e₂ he₂ hproj
  simp only [Set.mem_setOf_eq, quadrant] at he₁ he₂
  have h1 : e₁.1.val % m = e₂.1.val % m := congrArg (fun p => p.1.val) hproj
  have h2 : e₁.2.val % m = e₂.2.val % m := congrArg (fun p => p.2.val) hproj
  have hq1 : decide (e₁.1.val < m) = decide (e₂.1.val < m) := congrArg Prod.fst (he₁.trans he₂.symm)
  have hq2 : decide (e₁.2.val < m) = decide (e₂.2.val < m) := congrArg Prod.snd (he₁.trans he₂.symm)
  have hf : e₁.1 = e₂.1 := by
    ext
    by_cases hlt1 : e₁.1.val < m
    · have hlt2 : e₂.1.val < m := by simp [hlt1] at hq1; exact hq1
      rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at h1; exact h1
    · have hlt2 : ¬ e₂.1.val < m := by simp [hlt1] at hq1; omega
      have hi := e₁.1.isLt; have hj := e₂.1.isLt
      have hm1 : e₁.1.val % m = e₁.1.val - m := by
        rw [← Nat.mod_eq_of_lt (by omega : e₁.1.val - m < m)]
        conv_lhs => rw [show e₁.1.val = e₁.1.val - m + m by omega, Nat.add_mod_right]
      have hm2 : e₂.1.val % m = e₂.1.val - m := by
        rw [← Nat.mod_eq_of_lt (by omega : e₂.1.val - m < m)]
        conv_lhs => rw [show e₂.1.val = e₂.1.val - m + m by omega, Nat.add_mod_right]
      rw [hm1, hm2] at h1; omega
  have hs : e₁.2 = e₂.2 := by
    ext
    by_cases hlt1 : e₁.2.val < m
    · have hlt2 : e₂.2.val < m := by simp [hlt1] at hq2; exact hq2
      rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at h2; exact h2
    · have hlt2 : ¬ e₂.2.val < m := by simp [hlt1] at hq2; omega
      have hi := e₁.2.isLt; have hj := e₂.2.isLt
      have hm1 : e₁.2.val % m = e₁.2.val - m := by
        rw [← Nat.mod_eq_of_lt (by omega : e₁.2.val - m < m)]
        conv_lhs => rw [show e₁.2.val = e₁.2.val - m + m by omega, Nat.add_mod_right]
      have hm2 : e₂.2.val % m = e₂.2.val - m := by
        rw [← Nat.mod_eq_of_lt (by omega : e₂.2.val - m < m)]
        conv_lhs => rw [show e₂.2.val = e₂.2.val - m + m by omega, Nat.add_mod_right]
      rw [hm1, hm2] at h2; omega
  exact Prod.ext hf hs

/-- Helper: every simple cycle in `K_{2,2}` contains `(0, 0)`. -/
lemma simpleCycle_two_mem_zero (C : SimpleCycle 2) :
    (⟨0, by decide⟩, ⟨0, by decide⟩) ∈ C.edges := by
  have hlen_le : C.len ≤ 2 := by
    have := Fintype.card_le_of_injective C.rows C.rows_inj
    simpa using this
  have hlen2 : C.len = 2 := by have := C.hlen; omega
  have hrow_surj : Function.Surjective C.rows :=
    (Finite.injective_iff_surjective_of_equiv (finCongr hlen2)).mp C.rows_inj
  have hcol_surj : Function.Surjective C.cols :=
    (Finite.injective_iff_surjective_of_equiv (finCongr hlen2)).mp C.cols_inj
  obtain ⟨i, hi⟩ := hrow_surj ⟨0, by decide⟩
  obtain ⟨j, hj⟩ := hcol_surj ⟨0, by decide⟩
  rw [SimpleCycle.mem_edges_iff]
  by_cases hij : i = j
  · subst hij; exact Or.inl ⟨i, Prod.ext hi.symm hj.symm⟩
  · right
    refine ⟨j, Prod.ext ?_ hj.symm⟩
    have hnxt : C.nextIdx j = i := by
      have hne := C.nextIdx_ne_self j
      have : i.val < 2 := by omega
      have : j.val < 2 := by omega
      have : (C.nextIdx j).val < 2 := by omega
      ext; omega
    rw [hnxt, hi]

/-- Helper: there do not exist two edge-disjoint simple cycles in `K_{2,2}`. -/
lemma no_disjoint_cycles_two (C₁ C₂ : SimpleCycle 2) : ¬ Disjoint C₁.edges C₂.edges := by
  intro hd
  exact Finset.disjoint_left.mp hd (simpleCycle_two_mem_zero C₁) (simpleCycle_two_mem_zero C₂)

/-! ### Correctness of KLR Labeling `klrLabel` -/

/-- The KLR labeling `klrLabel k` is non-vanishing on every simple cycle in `K_{2^{k+1}, 2^{k+1}}`. -/
theorem klrLabel_ne_zero (k : ℕ) (C : SimpleCycle (2 ^ (k + 1))) :
    ∑ e ∈ C.edges, klrLabel k e ≠ 0 := by
  induction k with
  | zero =>
    intro hz
    let e₀ : BipartiteEdge (2 ^ (0 + 1)) := (⟨0, by decide⟩, ⟨0, by decide⟩)
    have h0 : e₀ ∈ C.edges := simpleCycle_two_mem_zero C
    have hsum : (∑ e ∈ C.edges, if e = e₀ then (1 : ZMod 2) else 0) = (1 : ZMod 2) := by
      rw [Finset.sum_eq_single e₀]
      · simp
      · intro e _ hne; simp [hne]
      · intro h; exact absurd h0 h
    have hz' : (∑ e ∈ C.edges, if e = e₀ then (1 : ZMod 2) else 0) = (0 : ZMod 2) := hz
    rw [hsum] at hz'
    exact one_ne_zero hz'
  | succ k ih =>
    intro hzero
    -- Rewrite `2^(k+2)` as `2 * 2^(k+1)`
    let m := 2 ^ (k + 1)
    have hm : 0 < m := by positivity
    have h2m : 2 ^ (k + 2) = 2 * m := by ring
    let C' : SimpleCycle (2 * m) :=
      ⟨C.len, C.hlen, fun i => Fin.cast h2m (C.rows i), fun i => Fin.cast h2m (C.cols i),
       fun _ _ h => C.rows_inj (Fin.cast_injective h2m h),
       fun _ _ h => C.cols_inj (Fin.cast_injective h2m h)⟩
    -- Extract the 3 block equations from `hzero`
    have hzero' : (∑ e ∈ C.edges,
        ((if e.2.val < m then unitVec e.1 else 0),
         (if e.1.val < m then unitVec ⟨e.2.val % m, Nat.mod_lt _ hm⟩ else 0),
         klrLabel k (⟨e.1.val % m, Nat.mod_lt _ hm⟩, ⟨e.2.val % m, Nat.mod_lt _ hm⟩)) :
        (Fin (2 ^ (k + 2)) → ZMod 2) × (Fin m → ZMod 2) × KlrSpace k) = (0, 0, 0) := hzero
    have hblk1 : ∀ r : Fin (2 ^ (k + 2)),
        ∑ e ∈ C.edges, (if e.2.val < m then unitVec e.1 r else 0) = 0 := by
      intro r
      have h1 := congrArg Prod.fst hzero'
      rw [Prod.fst_sum] at h1
      have h2 := congrFun h1 r
      rw [Finset.sum_apply] at h2
      simpa [ite_apply] using h2
    have hblk2 : ∀ c : Fin m,
        ∑ e ∈ C.edges, (if e.1.val < m then unitVec ⟨e.2.val % m, Nat.mod_lt _ hm⟩ c else 0) = 0 := by
      intro c
      have h1 := congrArg (fun x => x.2.1) hzero'
      rw [Prod.snd_sum, Prod.fst_sum] at h1
      have h2 := congrFun h1 c
      rw [Finset.sum_apply] at h2
      simpa [ite_apply] using h2
    have hblk3 : ∑ e ∈ C.edges, klrLabel k (⟨e.1.val % m, Nat.mod_lt _ hm⟩, ⟨e.2.val % m, Nat.mod_lt _ hm⟩) = 0 := by
      have h1 := congrArg (fun x => x.2.2) hzero'
      rw [Prod.snd_sum, Prod.snd_sum] at h1
      exact h1
    -- Step 1: Block 1 forces all columns of `C` to be `< m` or all `≥ m`
    have hcol_same : (∀ i, (C.cols i).val < m) ∨ (∀ i, m ≤ (C.cols i).val) := by
      by_contra hsplit; push_neg at hsplit
      rcases hsplit with ⟨⟨j, hj⟩, ⟨i, hi⟩⟩
      obtain ⟨r₁, _, _, _, _, hr1, _⟩ := exists_two_row_transitions C' ⟨i, hi⟩ ⟨j, hj⟩
      have hcast_eq : ∑ e ∈ C'.edges, (if e.2.val < m then unitVec e.1 r₁ else 0) =
          ∑ e ∈ C.edges, (if e.2.val < m then unitVec e.1 (Fin.cast h2m.symm r₁) else 0) := by
        refine Finset.sum_bij (fun e _ => (Fin.cast h2m.symm e.1, Fin.cast h2m.symm e.2)) ?_ ?_ ?_ ?_
        · intro e he; rw [SimpleCycle.mem_edges_iff] at he ⊢
          rcases he with ⟨t, rfl⟩ | ⟨t, rfl⟩
          · exact Or.inl ⟨t, by simp [C']⟩
          · exact Or.inr ⟨t, by simp [C', SimpleCycle.nextIdx]⟩
        · intro e₁ _ e₂ _ h
          exact Prod.ext (Fin.cast_injective h2m.symm (congrArg Prod.fst h))
            (Fin.cast_injective h2m.symm (congrArg Prod.snd h))
        · intro e he
          refine ⟨(Fin.cast h2m e.1, Fin.cast h2m e.2), ?_, by simp⟩
          rw [SimpleCycle.mem_edges_iff] at he ⊢
          rcases he with ⟨t, rfl⟩ | ⟨t, rfl⟩
          · exact Or.inl ⟨t, rfl⟩
          · exact Or.inr ⟨t, rfl⟩
        · intro e _
          simp only [Fin.val_cast, unitVec]
          congr 1
          have : (Fin.cast h2m.symm e.1 = Fin.cast h2m.symm r₁) ↔ (e.1 = r₁) :=
            ⟨fun h => Fin.cast_injective h2m.symm h, fun h => congrArg _ h⟩
          simp [this]
      rw [hcast_eq, hblk1] at hr1
      exact one_ne_zero hr1.symm
    -- Step 2: Block 2 forces all rows of `C` to be `< m` or all `≥ m`
    have hrow_same : (∀ i, (C.rows i).val < m) ∨ (∀ i, m ≤ (C.rows i).val) := by
      by_contra hsplit; push_neg at hsplit
      rcases hsplit with ⟨⟨j, hj⟩, ⟨i, hi⟩⟩
      obtain ⟨c₁, _, _, hc1_mem, _, hc1, _⟩ := exists_two_col_transitions C' ⟨i, hi⟩ ⟨j, hj⟩
      let c₁_mod : Fin m := ⟨c₁.val % m, Nat.mod_lt _ hm⟩
      -- Since all columns of `C` lie in the same half, `e.2.val % m = c₁.val % m ↔ e.2 = c₁` on `C.edges`!
      have hcast_eq : ∑ e ∈ C'.edges, (if e.1.val < m then unitVec e.2 c₁ else 0) =
          ∑ e ∈ C.edges, (if e.1.val < m then unitVec ⟨e.2.val % m, Nat.mod_lt _ hm⟩ c₁_mod else 0) := by
        refine Finset.sum_bij (fun e _ => (Fin.cast h2m.symm e.1, Fin.cast h2m.symm e.2)) ?_ ?_ ?_ ?_
        · intro e he; rw [SimpleCycle.mem_edges_iff] at he ⊢
          rcases he with ⟨t, rfl⟩ | ⟨t, rfl⟩
          · exact Or.inl ⟨t, by simp [C']⟩
          · exact Or.inr ⟨t, by simp [C', SimpleCycle.nextIdx]⟩
        · intro e₁ _ e₂ _ h
          exact Prod.ext (Fin.cast_injective h2m.symm (congrArg Prod.fst h))
            (Fin.cast_injective h2m.symm (congrArg Prod.snd h))
        · intro e he
          refine ⟨(Fin.cast h2m e.1, Fin.cast h2m e.2), ?_, by simp⟩
          rw [SimpleCycle.mem_edges_iff] at he ⊢
          rcases he with ⟨t, rfl⟩ | ⟨t, rfl⟩
          · exact Or.inl ⟨t, rfl⟩
          · exact Or.inr ⟨t, rfl⟩
        · intro e he
          simp only [Fin.val_cast, unitVec]
          congr 1
          -- Both `e.2` and `c₁` are in `C'.colVertices`, so same half!
          have he2_col : ∃ t, C'.cols t = e.2 := by
            rw [SimpleCycle.mem_edges_iff] at he
            rcases he with ⟨t, rfl⟩ | ⟨t, rfl⟩ <;> exact ⟨t, rfl⟩
          have hc1_col : ∃ t, C'.cols t = c₁ := by
            simpa [SimpleCycle.colVertices] using hc1_mem
          obtain ⟨t₁, ht₁⟩ := he2_col
          obtain ⟨t₂, ht₂⟩ := hc1_col
          have hiff : (e.2 = c₁) ↔ (⟨e.2.val % m, Nat.mod_lt _ hm⟩ = c₁_mod) := by
            constructor
            · intro h; subst h; rfl
            · intro h
              have hmod : e.2.val % m = c₁.val % m := congrArg Fin.val h
              ext
              rcases hcol_same with hlt | hge
              · have hlt1 : e.2.val < m := by rw [← ht₁]; exact hlt t₁
                have hlt2 : c₁.val < m := by rw [← ht₂]; exact hlt t₂
                rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hmod; exact hmod
              · have hge1 : m ≤ e.2.val := by rw [← ht₁]; exact hge t₁
                have hge2 : m ≤ c₁.val := by rw [← ht₂]; exact hge t₂
                have hl1 := e.2.isLt; have hl2 := c₁.isLt
                have hm1 : e.2.val % m = e.2.val - m := by
                  rw [← Nat.mod_eq_of_lt (by omega : e.2.val - m < m)]
                  conv_lhs => rw [show e.2.val = e.2.val - m + m by omega, Nat.add_mod_right]
                have hm2 : c₁.val % m = c₁.val - m := by
                  rw [← Nat.mod_eq_of_lt (by omega : c₁.val - m < m)]
                  conv_lhs => rw [show c₁.val = c₁.val - m + m by omega, Nat.add_mod_right]
                rw [hm1, hm2] at hmod; omega
          have hiff' : (c₁ = e.2) ↔ (c₁_mod = ⟨e.2.val % m, Nat.mod_lt _ hm⟩) := by
            rw [eq_comm, hiff, eq_comm]
          simp [hiff']
      rw [hcast_eq, hblk2] at hc1
      exact one_ne_zero hc1.symm
    -- Step 3: Project `C'` down to `K_{m,m}` and contradict `ih` via Block 3!
    let C_proj : SimpleCycle m := projectCycle hm C' hrow_same hcol_same
    have hq_const : ∃ q : Bool × Bool, ∀ e ∈ C'.edges, quadrant e = q := by
      rcases hrow_same with hr | hr <;> rcases hcol_same with hc | hc
      · refine ⟨(true, true), fun e he => ?_⟩
        rw [SimpleCycle.mem_edges_iff] at he
        rcases he with ⟨t, rfl⟩ | ⟨t, rfl⟩ <;> simp [quadrant, C', hr, hc]
      · refine ⟨(true, false), fun e he => ?_⟩
        rw [SimpleCycle.mem_edges_iff] at he
        rcases he with ⟨t, rfl⟩ | ⟨t, rfl⟩ <;> simp [quadrant, C', hr, Nat.not_lt.mpr (hc _)]
      · refine ⟨(false, true), fun e he => ?_⟩
        rw [SimpleCycle.mem_edges_iff] at he
        rcases he with ⟨t, rfl⟩ | ⟨t, rfl⟩ <;> simp [quadrant, C', Nat.not_lt.mpr (hr _), hc]
      · refine ⟨(false, false), fun e he => ?_⟩
        rw [SimpleCycle.mem_edges_iff] at he
        rcases he with ⟨t, rfl⟩ | ⟨t, rfl⟩ <;> simp [quadrant, C', Nat.not_lt.mpr (hr _), Nat.not_lt.mpr (hc _)]
    obtain ⟨q, hq⟩ := hq_const
    have hsum_proj : ∑ e' ∈ C_proj.edges, klrLabel k e' = 0 := by
      rw [projectCycle_edges hm C' hrow_same hcol_same]
      rw [Finset.sum_image (fun e₁ he₁ e₂ he₂ h => projEdge_injOn_quadrant hm q (hq e₁ he₁) (hq e₂ he₂) h)]
      rw [← hblk3]
      refine Finset.sum_bij (fun e _ => (Fin.cast h2m.symm e.1, Fin.cast h2m.symm e.2)) ?_ ?_ ?_ ?_
      · intro e he; rw [SimpleCycle.mem_edges_iff] at he ⊢
        rcases he with ⟨t, rfl⟩ | ⟨t, rfl⟩
        · exact Or.inl ⟨t, by simp [C']⟩
        · exact Or.inr ⟨t, by simp [C', SimpleCycle.nextIdx]⟩
      · intro e₁ _ e₂ _ h
        exact Prod.ext (Fin.cast_injective h2m.symm (congrArg Prod.fst h))
          (Fin.cast_injective h2m.symm (congrArg Prod.snd h))
      · intro e he
        refine ⟨(Fin.cast h2m e.1, Fin.cast h2m e.2), ?_, by simp⟩
        rw [SimpleCycle.mem_edges_iff] at he ⊢
        rcases he with ⟨t, rfl⟩ | ⟨t, rfl⟩
        · exact Or.inl ⟨t, rfl⟩
        · exact Or.inr ⟨t, rfl⟩
      · intro e _; rfl
    exact ih C_proj hsum_proj

/-! ### Correctness of Our 4-Block Labeling `gammaLabel` -/

/-- Helper: if a cycle `C` has all rows in one half and all cols in one half, all its edges
have the same quadrant `q`. -/
lemma cycle_quadrant_const {m : ℕ} (C : SimpleCycle (2 * m))
    (hrow : (∀ i, (C.rows i).val < m) ∨ (∀ i, m ≤ (C.rows i).val))
    (hcol : (∀ i, (C.cols i).val < m) ∨ (∀ i, m ≤ (C.cols i).val)) :
    ∃ q : Bool × Bool, ∀ e ∈ C.edges, quadrant e = q := by
  rcases hrow with hr | hr <;> rcases hcol with hc | hc
  · refine ⟨(true, true), fun e he => ?_⟩
    rw [SimpleCycle.mem_edges_iff] at he
    rcases he with ⟨t, rfl⟩ | ⟨t, rfl⟩ <;> simp [quadrant, hr, hc]
  · refine ⟨(true, false), fun e he => ?_⟩
    rw [SimpleCycle.mem_edges_iff] at he
    rcases he with ⟨t, rfl⟩ | ⟨t, rfl⟩ <;> simp [quadrant, hr, Nat.not_lt.mpr (hc _)]
  · refine ⟨(false, true), fun e he => ?_⟩
    rw [SimpleCycle.mem_edges_iff] at he
    rcases he with ⟨t, rfl⟩ | ⟨t, rfl⟩ <;> simp [quadrant, Nat.not_lt.mpr (hr _), hc]
  · refine ⟨(false, false), fun e he => ?_⟩
    rw [SimpleCycle.mem_edges_iff] at he
    rcases he with ⟨t, rfl⟩ | ⟨t, rfl⟩ <;> simp [quadrant, Nat.not_lt.mpr (hr _), Nat.not_lt.mpr (hc _)]

/-- Main combinatorial theorem: `gammaLabel k` is a `GoodLabeling` on `K_{2^{k+1}, 2^{k+1}}`. -/
theorem gammaLabel_good (k : ℕ) :
    GoodLabeling (2 ^ (k + 1)) (GammaSpace k) (gammaLabel k) := by
  induction k with
  | zero =>
    constructor
    · intro C hz
      let e₀ : BipartiteEdge (2 ^ (0 + 1)) := (⟨0, by decide⟩, ⟨0, by decide⟩)
      have h0 : e₀ ∈ C.edges := simpleCycle_two_mem_zero C
      have hsum : (∑ e ∈ C.edges, if e = e₀ then (1 : ZMod 2) else 0) = (1 : ZMod 2) := by
        rw [Finset.sum_eq_single e₀]
        · simp
        · intro e _ hne; simp [hne]
        · intro h; exact absurd h0 h
      have hz' : (∑ e ∈ C.edges, if e = e₀ then (1 : ZMod 2) else 0) = (0 : ZMod 2) := hz
      rw [hsum] at hz'
      exact one_ne_zero hz'
    · intro C₁ C₂ hdisj _
      exact absurd hdisj (no_disjoint_cycles_two C₁ C₂)
  | succ k ih =>
    let m := 2 ^ (k + 1)
    have hm : 0 < m := by positivity
    have h2m : 2 ^ (k + 2) = 2 * m := by ring
    let castC (C : SimpleCycle (2 ^ (k + 2))) : SimpleCycle (2 * m) :=
      ⟨C.len, C.hlen, fun i => Fin.cast h2m (C.rows i), fun i => Fin.cast h2m (C.cols i),
       fun _ _ h => C.rows_inj (Fin.cast_injective h2m h),
       fun _ _ h => C.cols_inj (Fin.cast_injective h2m h)⟩
    have hcast_sum_b1 : ∀ (C : SimpleCycle (2 ^ (k + 2))) (r : Fin (2 * m)),
        (∑ e ∈ (castC C).edges, if e.2.val < m then unitVec e.1 r else 0) =
        ∑ e ∈ C.edges, if e.2.val < m then unitVec e.1 (Fin.cast h2m.symm r) else 0 := by
      intro C r
      refine Finset.sum_bij (fun e _ => (Fin.cast h2m.symm e.1, Fin.cast h2m.symm e.2)) ?_ ?_ ?_ ?_
      · intro e he; rw [SimpleCycle.mem_edges_iff] at he ⊢
        rcases he with ⟨t, rfl⟩ | ⟨t, rfl⟩
        · exact Or.inl ⟨t, by simp [castC]⟩
        · exact Or.inr ⟨t, by simp [castC, SimpleCycle.nextIdx]⟩
      · intro e₁ _ e₂ _ h
        exact Prod.ext (Fin.cast_injective h2m.symm (congrArg Prod.fst h))
          (Fin.cast_injective h2m.symm (congrArg Prod.snd h))
      · intro e he
        refine ⟨(Fin.cast h2m e.1, Fin.cast h2m e.2), ?_, by simp⟩
        rw [SimpleCycle.mem_edges_iff] at he ⊢
        rcases he with ⟨t, rfl⟩ | ⟨t, rfl⟩
        · exact Or.inl ⟨t, rfl⟩
        · exact Or.inr ⟨t, rfl⟩
      · intro e _
        simp only [Fin.val_cast, unitVec]
        congr 1
        have : (Fin.cast h2m.symm e.1 = Fin.cast h2m.symm r) ↔ (e.1 = r) :=
          ⟨fun h => Fin.cast_injective h2m.symm h, fun h => congrArg _ h⟩
        simp [this]
    have hcast_sum_b2 : ∀ (C : SimpleCycle (2 ^ (k + 2))) (c : Fin (2 * m)),
        (∑ e ∈ (castC C).edges, if e.1.val < m then unitVec e.2 c else 0) =
        ∑ e ∈ C.edges, if e.1.val < m then unitVec e.2 (Fin.cast h2m.symm c) else 0 := by
      intro C c
      refine Finset.sum_bij (fun e _ => (Fin.cast h2m.symm e.1, Fin.cast h2m.symm e.2)) ?_ ?_ ?_ ?_
      · intro e he; rw [SimpleCycle.mem_edges_iff] at he ⊢
        rcases he with ⟨t, rfl⟩ | ⟨t, rfl⟩
        · exact Or.inl ⟨t, by simp [castC]⟩
        · exact Or.inr ⟨t, by simp [castC, SimpleCycle.nextIdx]⟩
      · intro e₁ _ e₂ _ h
        exact Prod.ext (Fin.cast_injective h2m.symm (congrArg Prod.fst h))
          (Fin.cast_injective h2m.symm (congrArg Prod.snd h))
      · intro e he
        refine ⟨(Fin.cast h2m e.1, Fin.cast h2m e.2), ?_, by simp⟩
        rw [SimpleCycle.mem_edges_iff] at he ⊢
        rcases he with ⟨t, rfl⟩ | ⟨t, rfl⟩
        · exact Or.inl ⟨t, rfl⟩
        · exact Or.inr ⟨t, rfl⟩
      · intro e _
        simp only [Fin.val_cast, unitVec]
        congr 1
        have : (Fin.cast h2m.symm e.2 = Fin.cast h2m.symm c) ↔ (e.2 = c) :=
          ⟨fun h => Fin.cast_injective h2m.symm h, fun h => congrArg _ h⟩
        simp [this]
    -- Part 1: single simple cycle
    constructor
    · intro C hzero
      have hzero' : (∑ e ∈ C.edges,
          ((if e.2.val < m then unitVec e.1 else 0),
           (if e.1.val < m then unitVec e.2 else 0),
           (fun q' => if q' = (decide (e.1.val < m), decide (e.2.val < m))
             then klrLabel k (⟨e.1.val % m, Nat.mod_lt _ hm⟩, ⟨e.2.val % m, Nat.mod_lt _ hm⟩) else 0),
           gammaLabel k (⟨e.1.val % m, Nat.mod_lt _ hm⟩, ⟨e.2.val % m, Nat.mod_lt _ hm⟩)) :
          (Fin (2 ^ (k + 2)) → ZMod 2) × (Fin (2 ^ (k + 2)) → ZMod 2) × (Bool × Bool → KlrSpace k) × GammaSpace k) =
          (0, 0, 0, 0) := hzero
      have hblk1 : ∀ r : Fin (2 ^ (k + 2)),
          ∑ e ∈ C.edges, (if e.2.val < m then unitVec e.1 r else 0) = 0 := by
        intro r
        have h1 := congrArg Prod.fst hzero'
        rw [Prod.fst_sum] at h1
        have h2 := congrFun h1 r
        rw [Finset.sum_apply] at h2
        simpa [ite_apply] using h2
      have hblk2 : ∀ c : Fin (2 ^ (k + 2)),
          ∑ e ∈ C.edges, (if e.1.val < m then unitVec e.2 c else 0) = 0 := by
        intro c
        have h1 := congrArg (fun x => x.2.1) hzero'
        rw [Prod.snd_sum, Prod.fst_sum] at h1
        have h2 := congrFun h1 c
        rw [Finset.sum_apply] at h2
        simpa [ite_apply] using h2
      have hblk4 : ∑ e ∈ C.edges, gammaLabel k (⟨e.1.val % m, Nat.mod_lt _ hm⟩, ⟨e.2.val % m, Nat.mod_lt _ hm⟩) = 0 := by
        have h1 := congrArg (fun x => x.2.2.2) hzero'
        rw [Prod.snd_sum, Prod.snd_sum, Prod.snd_sum] at h1
        exact h1
      have hcol_same : (∀ i, (C.cols i).val < m) ∨ (∀ i, m ≤ (C.cols i).val) := by
        by_contra hsplit; push_neg at hsplit
        rcases hsplit with ⟨⟨j, hj⟩, ⟨i, hi⟩⟩
        obtain ⟨r₁, _, _, _, _, hr1, _⟩ := exists_two_row_transitions (castC C) ⟨i, hi⟩ ⟨j, hj⟩
        rw [hcast_sum_b1, hblk1] at hr1; exact one_ne_zero hr1.symm
      have hrow_same : (∀ i, (C.rows i).val < m) ∨ (∀ i, m ≤ (C.rows i).val) := by
        by_contra hsplit; push_neg at hsplit
        rcases hsplit with ⟨⟨j, hj⟩, ⟨i, hi⟩⟩
        obtain ⟨c₁, _, _, _, _, hc1, _⟩ := exists_two_col_transitions (castC C) ⟨i, hi⟩ ⟨j, hj⟩
        rw [hcast_sum_b2, hblk2] at hc1; exact one_ne_zero hc1.symm
      obtain ⟨q, hq⟩ := cycle_quadrant_const (castC C) hrow_same hcol_same
      let C_proj := projectCycle hm (castC C) hrow_same hcol_same
      have hsum_proj : ∑ e' ∈ C_proj.edges, gammaLabel k e' = 0 := by
        rw [projectCycle_edges hm (castC C) hrow_same hcol_same]
        rw [Finset.sum_image (fun e₁ he₁ e₂ he₂ h => projEdge_injOn_quadrant hm q (hq e₁ he₁) (hq e₂ he₂) h)]
        rw [← hblk4]
        refine Finset.sum_bij (fun e _ => (Fin.cast h2m.symm e.1, Fin.cast h2m.symm e.2)) ?_ ?_ ?_ ?_
        · intro e he; rw [SimpleCycle.mem_edges_iff] at he ⊢
          rcases he with ⟨t, rfl⟩ | ⟨t, rfl⟩
          · exact Or.inl ⟨t, by simp [castC]⟩
          · exact Or.inr ⟨t, by simp [castC, SimpleCycle.nextIdx]⟩
        · intro e₁ _ e₂ _ h
          exact Prod.ext (Fin.cast_injective h2m.symm (congrArg Prod.fst h))
            (Fin.cast_injective h2m.symm (congrArg Prod.snd h))
        · intro e he
          refine ⟨(Fin.cast h2m e.1, Fin.cast h2m e.2), ?_, by simp⟩
          rw [SimpleCycle.mem_edges_iff] at he ⊢
          rcases he with ⟨t, rfl⟩ | ⟨t, rfl⟩
          · exact Or.inl ⟨t, rfl⟩
          · exact Or.inr ⟨t, rfl⟩
        · intro e _; rfl
      exact ih.1 C_proj hsum_proj
    -- Part 2: two edge-disjoint simple cycles sharing ≤ 1 vertex
    · intro C₁ C₂ hdisj hVle1 hzero
      have hzero' :
          ((∑ e ∈ C₁.edges,
            ((if e.2.val < m then unitVec e.1 else 0),
             (if e.1.val < m then unitVec e.2 else 0),
             (fun q' => if q' = (decide (e.1.val < m), decide (e.2.val < m))
               then klrLabel k (⟨e.1.val % m, Nat.mod_lt _ hm⟩, ⟨e.2.val % m, Nat.mod_lt _ hm⟩) else 0),
             gammaLabel k (⟨e.1.val % m, Nat.mod_lt _ hm⟩, ⟨e.2.val % m, Nat.mod_lt _ hm⟩))) +
           (∑ e ∈ C₂.edges,
            ((if e.2.val < m then unitVec e.1 else 0),
             (if e.1.val < m then unitVec e.2 else 0),
             (fun q' => if q' = (decide (e.1.val < m), decide (e.2.val < m))
               then klrLabel k (⟨e.1.val % m, Nat.mod_lt _ hm⟩, ⟨e.2.val % m, Nat.mod_lt _ hm⟩) else 0),
             gammaLabel k (⟨e.1.val % m, Nat.mod_lt _ hm⟩, ⟨e.2.val % m, Nat.mod_lt _ hm⟩))) :
          (Fin (2 ^ (k + 2)) → ZMod 2) × (Fin (2 ^ (k + 2)) → ZMod 2) × (Bool × Bool → KlrSpace k) × GammaSpace k) =
          (0, 0, 0, 0) := hzero
      have hblk1 : ∀ r : Fin (2 ^ (k + 2)),
          (∑ e ∈ C₁.edges, if e.2.val < m then unitVec e.1 r else 0) +
          (∑ e ∈ C₂.edges, if e.2.val < m then unitVec e.1 r else 0) = 0 := by
        intro r
        have h1 := congrArg Prod.fst hzero'
        rw [Prod.fst_add, Prod.fst_sum, Prod.fst_sum] at h1
        have h2 := congrFun h1 r
        rw [Pi.add_apply, Finset.sum_apply, Finset.sum_apply] at h2
        simpa [ite_apply] using h2
      have hblk2 : ∀ c : Fin (2 ^ (k + 2)),
          (∑ e ∈ C₁.edges, if e.1.val < m then unitVec e.2 c else 0) +
          (∑ e ∈ C₂.edges, if e.1.val < m then unitVec e.2 c else 0) = 0 := by
        intro c
        have h1 := congrArg (fun x => x.2.1) hzero'
        rw [Prod.snd_add, Prod.fst_add, Prod.snd_sum, Prod.fst_sum, Prod.snd_sum, Prod.fst_sum] at h1
        have h2 := congrFun h1 c
        rw [Pi.add_apply, Finset.sum_apply, Finset.sum_apply] at h2
        simpa [ite_apply] using h2
      have hblk3 : ∀ q : Bool × Bool,
          (∑ e ∈ C₁.edges, if q = (decide (e.1.val < m), decide (e.2.val < m))
            then klrLabel k (⟨e.1.val % m, Nat.mod_lt _ hm⟩, ⟨e.2.val % m, Nat.mod_lt _ hm⟩) else 0) +
          (∑ e ∈ C₂.edges, if q = (decide (e.1.val < m), decide (e.2.val < m))
            then klrLabel k (⟨e.1.val % m, Nat.mod_lt _ hm⟩, ⟨e.2.val % m, Nat.mod_lt _ hm⟩) else 0) = 0 := by
        intro q
        have h1 := congrArg (fun x => x.2.2.1) hzero'
        rw [Prod.snd_add, Prod.snd_add, Prod.fst_add,
            Prod.snd_sum, Prod.snd_sum, Prod.fst_sum,
            Prod.snd_sum, Prod.snd_sum, Prod.fst_sum] at h1
        have h2 := congrFun h1 q
        rw [Pi.add_apply, Finset.sum_apply, Finset.sum_apply] at h2
        simpa using h2
      have hblk4 :
          (∑ e ∈ C₁.edges, gammaLabel k (⟨e.1.val % m, Nat.mod_lt _ hm⟩, ⟨e.2.val % m, Nat.mod_lt _ hm⟩)) +
          (∑ e ∈ C₂.edges, gammaLabel k (⟨e.1.val % m, Nat.mod_lt _ hm⟩, ⟨e.2.val % m, Nat.mod_lt _ hm⟩)) = 0 := by
        have h1 := congrArg (fun x => x.2.2.2) hzero'
        rw [Prod.snd_add, Prod.snd_add, Prod.snd_add,
            Prod.snd_sum, Prod.snd_sum, Prod.snd_sum,
            Prod.snd_sum, Prod.snd_sum, Prod.snd_sum] at h1
        exact h1
      -- Helper: if `r ∉ C.rowVertices`, `C` contributes 0 to coordinate `r` of Block 1
      have hb1_zero_of_not_mem : ∀ (C : SimpleCycle (2 ^ (k + 2))) (r : Fin (2 ^ (k + 2))),
          r ∉ C.rowVertices → (∑ e ∈ C.edges, if e.2.val < m then unitVec e.1 r else 0) = 0 := by
        intro C r hr
        refine Finset.sum_eq_zero fun e he => ?_
        have hne : e.1 ≠ r := by
          intro h; apply hr; rw [← h]
          rw [SimpleCycle.mem_edges_iff] at he
          rcases he with ⟨t, rfl⟩ | ⟨t, rfl⟩ <;> exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
        simp [unitVec, hne.symm]
      have hb2_zero_of_not_mem : ∀ (C : SimpleCycle (2 ^ (k + 2))) (c : Fin (2 ^ (k + 2))),
          c ∉ C.colVertices → (∑ e ∈ C.edges, if e.1.val < m then unitVec e.2 c else 0) = 0 := by
        intro C c hc
        refine Finset.sum_eq_zero fun e he => ?_
        have hne : e.2 ≠ c := by
          intro h; apply hc; rw [← h]
          rw [SimpleCycle.mem_edges_iff] at he
          rcases he with ⟨t, rfl⟩ | ⟨t, rfl⟩ <;> exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
        simp [unitVec, hne.symm]
      -- Step 1: Block 1 forces every cycle's columns into one half
      have hcol_half : ∀ (A B : SimpleCycle (2 ^ (k + 2))),
          (A.vertices ∩ B.vertices).card ≤ 1 →
          (∀ r, (∑ e ∈ A.edges, if e.2.val < m then unitVec e.1 r else 0) +
                (∑ e ∈ B.edges, if e.2.val < m then unitVec e.1 r else 0) = 0) →
          (∀ i, (A.cols i).val < m) ∨ (∀ i, m ≤ (A.cols i).val) := by
        intro A B hAB hsum
        by_contra hsplit; push_neg at hsplit
        rcases hsplit with ⟨⟨j, hj⟩, ⟨i, hi⟩⟩
        obtain ⟨r₁, r₂, hr12, hr1A, hr2A, hs1, hs2⟩ := exists_two_row_transitions (castC A) ⟨i, hi⟩ ⟨j, hj⟩
        let r₁' := Fin.cast h2m.symm r₁
        let r₂' := Fin.cast h2m.symm r₂
        have hr12' : r₁' ≠ r₂' := fun h => hr12 (Fin.cast_injective h2m.symm h)
        have hr1A' : Sum.inl r₁' ∈ A.vertices := by
          simp only [SimpleCycle.vertices, SimpleCycle.rowVertices, Finset.mem_union, Finset.mem_map,
            Finset.mem_image, Finset.mem_univ, true_and, Function.Embedding.coeFn_mk]
          left; refine ⟨r₁', ?_, rfl⟩
          simp only [SimpleCycle.rowVertices, Finset.mem_image, Finset.mem_univ, true_and] at hr1A
          rcases hr1A with ⟨t, ht⟩; exact ⟨t, by simpa [r₁', castC] using congrArg (Fin.cast h2m.symm) ht⟩
        have hr2A' : Sum.inl r₂' ∈ A.vertices := by
          simp only [SimpleCycle.vertices, SimpleCycle.rowVertices, Finset.mem_union, Finset.mem_map,
            Finset.mem_image, Finset.mem_univ, true_and, Function.Embedding.coeFn_mk]
          left; refine ⟨r₂', ?_, rfl⟩
          simp only [SimpleCycle.rowVertices, Finset.mem_image, Finset.mem_univ, true_and] at hr2A
          rcases hr2A with ⟨t, ht⟩; exact ⟨t, by simpa [r₂', castC] using congrArg (Fin.cast h2m.symm) ht⟩
        -- At least one of `r₁', r₂'` is not in `B.rowVertices`
        have hnotB : r₁' ∉ B.rowVertices ∨ r₂' ∉ B.rowVertices := by
          by_contra hboth; push_neg at hboth
          have h1 : Sum.inl r₁' ∈ A.vertices ∩ B.vertices :=
            Finset.mem_inter.mpr ⟨hr1A', Finset.mem_union_left _ (Finset.mem_map.mpr ⟨r₁', hboth.1, rfl⟩)⟩
          have h2 : Sum.inl r₂' ∈ A.vertices ∩ B.vertices :=
            Finset.mem_inter.mpr ⟨hr2A', Finset.mem_union_left _ (Finset.mem_map.mpr ⟨r₂', hboth.2, rfl⟩)⟩
          have hgt : 1 < (A.vertices ∩ B.vertices).card :=
            Finset.one_lt_card.mpr ⟨Sum.inl r₁', h1, Sum.inl r₂', h2, fun h => hr12' (Sum.inl.inj h)⟩
          omega
        rcases hnotB with h1 | h2
        · have heq := hsum r₁'
          rw [hb1_zero_of_not_mem B r₁' h1, add_zero, ← hcast_sum_b1 A r₁, hs1] at heq
          exact one_ne_zero heq
        · have heq := hsum r₂'
          rw [hb1_zero_of_not_mem B r₂' h2, add_zero, ← hcast_sum_b1 A r₂, hs2] at heq
          exact one_ne_zero heq
      -- Step 2: Block 2 forces every cycle's rows into one half
      have hrow_half : ∀ (A B : SimpleCycle (2 ^ (k + 2))),
          (A.vertices ∩ B.vertices).card ≤ 1 →
          (∀ c, (∑ e ∈ A.edges, if e.1.val < m then unitVec e.2 c else 0) +
                (∑ e ∈ B.edges, if e.1.val < m then unitVec e.2 c else 0) = 0) →
          (∀ i, (A.rows i).val < m) ∨ (∀ i, m ≤ (A.rows i).val) := by
        intro A B hAB hsum
        by_contra hsplit; push_neg at hsplit
        rcases hsplit with ⟨⟨j, hj⟩, ⟨i, hi⟩⟩
        obtain ⟨c₁, c₂, hc12, hc1A, hc2A, hs1, hs2⟩ := exists_two_col_transitions (castC A) ⟨i, hi⟩ ⟨j, hj⟩
        let c₁' := Fin.cast h2m.symm c₁
        let c₂' := Fin.cast h2m.symm c₂
        have hc12' : c₁' ≠ c₂' := fun h => hc12 (Fin.cast_injective h2m.symm h)
        have hc1A' : Sum.inr c₁' ∈ A.vertices := by
          simp only [SimpleCycle.vertices, SimpleCycle.colVertices, Finset.mem_union, Finset.mem_map,
            Finset.mem_image, Finset.mem_univ, true_and, Function.Embedding.coeFn_mk]
          right; refine ⟨c₁', ?_, rfl⟩
          simp only [SimpleCycle.colVertices, Finset.mem_image, Finset.mem_univ, true_and] at hc1A
          rcases hc1A with ⟨t, ht⟩; exact ⟨t, by simpa [c₁', castC] using congrArg (Fin.cast h2m.symm) ht⟩
        have hc2A' : Sum.inr c₂' ∈ A.vertices := by
          simp only [SimpleCycle.vertices, SimpleCycle.colVertices, Finset.mem_union, Finset.mem_map,
            Finset.mem_image, Finset.mem_univ, true_and, Function.Embedding.coeFn_mk]
          right; refine ⟨c₂', ?_, rfl⟩
          simp only [SimpleCycle.colVertices, Finset.mem_image, Finset.mem_univ, true_and] at hc2A
          rcases hc2A with ⟨t, ht⟩; exact ⟨t, by simpa [c₂', castC] using congrArg (Fin.cast h2m.symm) ht⟩
        have hnotB : c₁' ∉ B.colVertices ∨ c₂' ∉ B.colVertices := by
          by_contra hboth; push_neg at hboth
          have h1 : Sum.inr c₁' ∈ A.vertices ∩ B.vertices :=
            Finset.mem_inter.mpr ⟨hc1A', Finset.mem_union_right _ (Finset.mem_map.mpr ⟨c₁', hboth.1, rfl⟩)⟩
          have h2 : Sum.inr c₂' ∈ A.vertices ∩ B.vertices :=
            Finset.mem_inter.mpr ⟨hc2A', Finset.mem_union_right _ (Finset.mem_map.mpr ⟨c₂', hboth.2, rfl⟩)⟩
          have hgt : 1 < (A.vertices ∩ B.vertices).card :=
            Finset.one_lt_card.mpr ⟨Sum.inr c₁', h1, Sum.inr c₂', h2, fun h => hc12' (Sum.inr.inj h)⟩
          omega
        rcases hnotB with h1 | h2
        · have heq := hsum c₁'
          rw [hb2_zero_of_not_mem B c₁' h1, add_zero, ← hcast_sum_b2 A c₁, hs1] at heq
          exact one_ne_zero heq
        · have heq := hsum c₂'
          rw [hb2_zero_of_not_mem B c₂' h2, add_zero, ← hcast_sum_b2 A c₂, hs2] at heq
          exact one_ne_zero heq
      have hcol1 := hcol_half C₁ C₂ hVle1 hblk1
      have hcol2 := hcol_half C₂ C₁ (by rwa [Finset.inter_comm]) (fun r => by rw [add_comm]; exact hblk1 r)
      have hrow1 := hrow_half C₁ C₂ hVle1 hblk2
      have hrow2 := hrow_half C₂ C₁ (by rwa [Finset.inter_comm]) (fun c => by rw [add_comm]; exact hblk2 c)
      obtain ⟨q₁, hq₁⟩ := cycle_quadrant_const (castC C₁) hrow1 hcol1
      obtain ⟨q₂, hq₂⟩ := cycle_quadrant_const (castC C₂) hrow2 hcol2
      let C₁_proj := projectCycle hm (castC C₁) hrow1 hcol1
      let C₂_proj := projectCycle hm (castC C₂) hrow2 hcol2
      -- Helper to relate projected sum over `C` to original sum
      have hproj_sum : ∀ {A : Type} [AddCommMonoid A] (f : BipartiteEdge m → A)
          (C : SimpleCycle (2 ^ (k + 2)))
          (hr : (∀ i, (C.rows i).val < m) ∨ (∀ i, m ≤ (C.rows i).val))
          (hc : (∀ i, (C.cols i).val < m) ∨ (∀ i, m ≤ (C.cols i).val))
          (q : Bool × Bool) (hq : ∀ e ∈ (castC C).edges, quadrant e = q),
          ∑ e' ∈ (projectCycle hm (castC C) hr hc).edges, f e' =
          ∑ e ∈ C.edges, f (⟨e.1.val % m, Nat.mod_lt _ hm⟩, ⟨e.2.val % m, Nat.mod_lt _ hm⟩) := by
        intro A _ f C hr hc q hq
        rw [projectCycle_edges hm (castC C) hr hc]
        rw [Finset.sum_image (fun e₁ he₁ e₂ he₂ h => projEdge_injOn_quadrant hm q (hq e₁ he₁) (hq e₂ he₂) h)]
        refine Finset.sum_bij (fun e _ => (Fin.cast h2m.symm e.1, Fin.cast h2m.symm e.2)) ?_ ?_ ?_ ?_
        · intro e he; rw [SimpleCycle.mem_edges_iff] at he ⊢
          rcases he with ⟨t, rfl⟩ | ⟨t, rfl⟩
          · exact Or.inl ⟨t, by simp [castC]⟩
          · exact Or.inr ⟨t, by simp [castC, SimpleCycle.nextIdx]⟩
        · intro e₁ _ e₂ _ h
          exact Prod.ext (Fin.cast_injective h2m.symm (congrArg Prod.fst h))
            (Fin.cast_injective h2m.symm (congrArg Prod.snd h))
        · intro e he
          refine ⟨(Fin.cast h2m e.1, Fin.cast h2m e.2), ?_, by simp⟩
          rw [SimpleCycle.mem_edges_iff] at he ⊢
          rcases he with ⟨t, rfl⟩ | ⟨t, rfl⟩
          · exact Or.inl ⟨t, rfl⟩
          · exact Or.inr ⟨t, rfl⟩
        · intro e _; rfl
      -- Step 3: Block 3 forces `q₁ = q₂`!
      have hq12 : q₁ = q₂ := by
        by_contra hne
        have h3 := hblk3 q₁
        have hC₁_all : ∀ e ∈ C₁.edges, (decide (e.1.val < m), decide (e.2.val < m)) = q₁ := by
          intro e he
          have he' : (Fin.cast h2m e.1, Fin.cast h2m e.2) ∈ (castC C₁).edges := by
            rw [SimpleCycle.mem_edges_iff] at he ⊢
            rcases he with ⟨t, rfl⟩ | ⟨t, rfl⟩
            · exact Or.inl ⟨t, rfl⟩
            · exact Or.inr ⟨t, rfl⟩
          simpa [quadrant] using hq₁ _ he'
        have hC₂_all : ∀ e ∈ C₂.edges, (decide (e.1.val < m), decide (e.2.val < m)) = q₂ := by
          intro e he
          have he' : (Fin.cast h2m e.1, Fin.cast h2m e.2) ∈ (castC C₂).edges := by
            rw [SimpleCycle.mem_edges_iff] at he ⊢
            rcases he with ⟨t, rfl⟩ | ⟨t, rfl⟩
            · exact Or.inl ⟨t, rfl⟩
            · exact Or.inr ⟨t, rfl⟩
          simpa [quadrant] using hq₂ _ he'
        have hs1 : (∑ e ∈ C₁.edges, if q₁ = (decide (e.1.val < m), decide (e.2.val < m))
            then klrLabel k (⟨e.1.val % m, Nat.mod_lt _ hm⟩, ⟨e.2.val % m, Nat.mod_lt _ hm⟩) else 0) =
            ∑ e' ∈ C₁_proj.edges, klrLabel k e' := by
          let fKlr : BipartiteEdge m → KlrSpace k := klrLabel k
          change _ = ∑ e' ∈ (projectCycle hm (castC C₁) hrow1 hcol1).edges, fKlr e'
          rw [hproj_sum fKlr C₁ hrow1 hcol1 q₁ hq₁]
          refine Finset.sum_congr rfl fun e he => by simp [hC₁_all e he, fKlr]
        have hs2 : (∑ e ∈ C₂.edges, if q₁ = (decide (e.1.val < m), decide (e.2.val < m))
            then klrLabel k (⟨e.1.val % m, Nat.mod_lt _ hm⟩, ⟨e.2.val % m, Nat.mod_lt _ hm⟩) else 0) = 0 := by
          refine Finset.sum_eq_zero fun e he => by simp [hC₂_all e he, hne]
        rw [hs1, hs2, add_zero] at h3
        exact klrLabel_ne_zero k C₁_proj h3
      -- Step 4: Since `q₁ = q₂`, `C₁_proj` and `C₂_proj` are edge-disjoint and share ≤ 1 vertex!
      subst hq12
      have hproj_disj : Disjoint C₁_proj.edges C₂_proj.edges := by
        rw [Finset.disjoint_left]
        intro e' he1 he2
        rw [projectCycle_edges hm (castC C₁) hrow1 hcol1, Finset.mem_image] at he1
        rw [projectCycle_edges hm (castC C₂) hrow2 hcol2, Finset.mem_image] at he2
        rcases he1 with ⟨e₁, he₁C1, rfl⟩
        rcases he2 with ⟨e₂, he₂C2, heq⟩
        have he12 : e₁ = e₂ := projEdge_injOn_quadrant hm q₁ (hq₁ e₁ he₁C1) (hq₂ e₂ he₂C2) heq.symm
        subst he12
        have h1 : (Fin.cast h2m.symm e₁.1, Fin.cast h2m.symm e₁.2) ∈ C₁.edges := by
          rw [SimpleCycle.mem_edges_iff] at he₁C1 ⊢
          rcases he₁C1 with ⟨t, rfl⟩ | ⟨t, rfl⟩
          · exact Or.inl ⟨t, by simp [castC]⟩
          · exact Or.inr ⟨t, by simp [castC, SimpleCycle.nextIdx]⟩
        have h2 : (Fin.cast h2m.symm e₁.1, Fin.cast h2m.symm e₁.2) ∈ C₂.edges := by
          rw [SimpleCycle.mem_edges_iff] at he₂C2 ⊢
          rcases he₂C2 with ⟨t, rfl⟩ | ⟨t, rfl⟩
          · exact Or.inl ⟨t, by simp [castC]⟩
          · exact Or.inr ⟨t, by simp [castC, SimpleCycle.nextIdx]⟩
        exact Finset.disjoint_left.mp hdisj h1 h2
      have hproj_Vle1 : (C₁_proj.vertices ∩ C₂_proj.vertices).card ≤ 1 := by
        -- Lifting a shared vertex in `C₁_proj ∩ C₂_proj` back to `q₁` gives a shared vertex in `C₁ ∩ C₂`!
        let liftV (v' : BipartiteVertex m) : BipartiteVertex (2 ^ (k + 2)) :=
          match v' with
          | Sum.inl r' => Sum.inl ⟨if q₁.1 then r'.val else r'.val + m, by have := r'.isLt; split_ifs <;> omega⟩
          | Sum.inr c' => Sum.inr ⟨if q₁.2 then c'.val else c'.val + m, by have := c'.isLt; split_ifs <;> omega⟩
        have hlift_inj : Function.Injective liftV := by
          intro v₁ v₂ h
          cases v₁ with
          | inl r₁ =>
            cases v₂ with
            | inl r₂ =>
              have hv := congrArg Fin.val (Sum.inl.inj h)
              dsimp at hv; split_ifs at hv <;> exact congrArg Sum.inl (Fin.ext (by omega))
            | inr _ => cases h
          | inr c₁ =>
            cases v₂ with
            | inl _ => cases h
            | inr c₂ =>
              have hv := congrArg Fin.val (Sum.inr.inj h)
              dsimp at hv; split_ifs at hv <;> exact congrArg Sum.inr (Fin.ext (by omega))
        have hlift_mem : ∀ v' ∈ C₁_proj.vertices ∩ C₂_proj.vertices, liftV v' ∈ C₁.vertices ∩ C₂.vertices := by
          intro v' hv'
          rw [Finset.mem_inter] at hv' ⊢
          -- Helper for a single cycle `C` in quadrant `q₁`
          have hlift_one : ∀ (C : SimpleCycle (2 ^ (k + 2)))
              (hr : (∀ i, (C.rows i).val < m) ∨ (∀ i, m ≤ (C.rows i).val))
              (hc : (∀ i, (C.cols i).val < m) ∨ (∀ i, m ≤ (C.cols i).val))
              (hq : ∀ e ∈ (castC C).edges, quadrant e = q₁),
              v' ∈ (projectCycle hm (castC C) hr hc).vertices → liftV v' ∈ C.vertices := by
            intro C hr hc hq hvC
            -- Extract quadrant info for rows and cols using any edge of `castC C`
            have hq_row : ∀ t, decide ((C.rows t).val < m) = q₁.1 := by
              intro t
              have he : (Fin.cast h2m (C.rows t), Fin.cast h2m (C.cols t)) ∈ (castC C).edges :=
                (SimpleCycle.mem_edges_iff _ _).mpr (Or.inl ⟨t, rfl⟩)
              simpa [quadrant] using congrArg Prod.fst (hq _ he)
            have hq_col : ∀ t, decide ((C.cols t).val < m) = q₁.2 := by
              intro t
              have he : (Fin.cast h2m (C.rows t), Fin.cast h2m (C.cols t)) ∈ (castC C).edges :=
                (SimpleCycle.mem_edges_iff _ _).mpr (Or.inl ⟨t, rfl⟩)
              simpa [quadrant] using congrArg Prod.snd (hq _ he)
            cases v' with
            | inl r' =>
              have hr_mem : r' ∈ (projectCycle hm (castC C) hr hc).rowVertices := by
                simp only [SimpleCycle.vertices, Finset.mem_union, Finset.mem_map] at hvC
                rcases hvC with ⟨a, ha, h⟩ | ⟨_, _, h⟩
                · exact Sum.inl.inj h ▸ ha
                · exact absurd h (by simp)
              simp only [SimpleCycle.rowVertices, Finset.mem_image, Finset.mem_univ, true_and] at hr_mem
              rcases hr_mem with ⟨t, rfl⟩
              have hlift_eq : liftV (Sum.inl ((projectCycle hm (castC C) hr hc).rows t)) = Sum.inl (C.rows t) := by
                dsimp [liftV, projectCycle, castC]
                congr 1; ext; dsimp
                have ht := hq_row t
                have hlt := (C.rows t).isLt
                cases hq1 : q₁.1
                · rw [hq1] at ht; simp only [decide_eq_false_iff_not, not_lt] at ht
                  simp only [Bool.false_eq_true, ↓reduceIte]
                  have hmod : (C.rows t).val % m = (C.rows t).val - m := by
                    rw [← Nat.mod_eq_of_lt (by omega : (C.rows t).val - m < m)]
                    conv_lhs => rw [show (C.rows t).val = (C.rows t).val - m + m by omega, Nat.add_mod_right]
                  omega
                · rw [hq1] at ht; simp only [decide_eq_true_eq] at ht
                  simp only [↓reduceIte, Nat.mod_eq_of_lt ht]
              rw [hlift_eq]
              simp only [SimpleCycle.vertices, Finset.mem_union, Finset.mem_map]
              left
              exact ⟨C.rows t, Finset.mem_image_of_mem _ (Finset.mem_univ t), rfl⟩
            | inr c' =>
              have hc_mem : c' ∈ (projectCycle hm (castC C) hr hc).colVertices := by
                simp only [SimpleCycle.vertices, Finset.mem_union, Finset.mem_map] at hvC
                rcases hvC with ⟨_, _, h⟩ | ⟨a, ha, h⟩
                · exact absurd h (by simp)
                · exact Sum.inr.inj h ▸ ha
              simp only [SimpleCycle.colVertices, Finset.mem_image, Finset.mem_univ, true_and] at hc_mem
              rcases hc_mem with ⟨t, rfl⟩
              have hlift_eq : liftV (Sum.inr ((projectCycle hm (castC C) hr hc).cols t)) = Sum.inr (C.cols t) := by
                dsimp [liftV, projectCycle, castC]
                congr 1; ext; dsimp
                have ht := hq_col t
                have hlt := (C.cols t).isLt
                cases hq2 : q₁.2
                · rw [hq2] at ht; simp only [decide_eq_false_iff_not, not_lt] at ht
                  simp only [Bool.false_eq_true, ↓reduceIte]
                  have hmod : (C.cols t).val % m = (C.cols t).val - m := by
                    rw [← Nat.mod_eq_of_lt (by omega : (C.cols t).val - m < m)]
                    conv_lhs => rw [show (C.cols t).val = (C.cols t).val - m + m by omega, Nat.add_mod_right]
                  omega
                · rw [hq2] at ht; simp only [decide_eq_true_eq] at ht
                  simp only [↓reduceIte, Nat.mod_eq_of_lt ht]
              rw [hlift_eq]
              simp only [SimpleCycle.vertices, Finset.mem_union, Finset.mem_map]
              right
              exact ⟨C.cols t, Finset.mem_image_of_mem _ (Finset.mem_univ t), rfl⟩
          exact ⟨hlift_one C₁ hrow1 hcol1 hq₁ hv'.1, hlift_one C₂ hrow2 hcol2 hq₂ hv'.2⟩
        calc (C₁_proj.vertices ∩ C₂_proj.vertices).card
            = ((C₁_proj.vertices ∩ C₂_proj.vertices).image liftV).card :=
              (Finset.card_image_of_injective _ hlift_inj).symm
          _ ≤ (C₁.vertices ∩ C₂.vertices).card :=
              Finset.card_le_card (Finset.image_subset_iff.mpr hlift_mem)
          _ ≤ 1 := hVle1
      -- Step 5: Block 4 contradicts `ih.2`!
      have hsum_proj4 : (∑ e' ∈ C₁_proj.edges, gammaLabel k e') +
          (∑ e' ∈ C₂_proj.edges, gammaLabel k e') = 0 := by
        let fGam : BipartiteEdge m → GammaSpace k := gammaLabel k
        change (∑ e' ∈ (projectCycle hm (castC C₁) hrow1 hcol1).edges, fGam e') +
          (∑ e' ∈ (projectCycle hm (castC C₂) hrow2 hcol2).edges, fGam e') = 0
        rw [hproj_sum fGam C₁ hrow1 hcol1 q₁ hq₁,
            hproj_sum fGam C₂ hrow2 hcol2 q₁ hq₂]
        exact hblk4
      exact ih.2 C₁_proj C₂_proj hproj_disj hproj_Vle1 hsum_proj4

end MrGridH2
