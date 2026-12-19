import OrdinalMMS5.Defs
import OrdinalMMS5.BaseCases
import OrdinalMMS5.HalfB
import OrdinalMMS5.HalfA_Helpers
import Mathlib.Algebra.BigOperators.Fin

/-!
# Half A: Divider's 5-Bundle Partition with Structural Property R / Almost-R

This module proves that for any reduced `UnitWitness m 6` (`m ≥ 12`, `v 0 < 1`, `v 5 + v 6 < 1`),
the divider can partition all `m` items into 5 bundles of value `≥ 1` each containing exactly one
item of `H1 = {0, 1, 2, 3, 4}`:
- `halfA_case1`: when `IsS1 ∧ IsK2`, every bundle satisfies `HasFullPropR`.
- `halfA_S1_not_K2`: when `IsS1 ∧ ¬IsK2`, every bundle satisfies `HasAlmostPropR`.
- `halfA_not_S1`: when `¬IsS1`, every bundle satisfies `HasAlmostPropR`.
- `halfA_case2`: combines `halfA_S1_not_K2` and `halfA_not_S1` when `¬(IsS1 ∧ IsK2)`.
-/

namespace OrdinalMMS5

/-! ## Shared Helpers for `HalfA` -/

lemma unitWitness_sum_univ_eq_six {m : ℕ} (w : UnitWitness m 6) :
    ∑ g : Fin m, w.val g = 6 := by
  have hpart := w.cell_part
  have h1 : ∑ c : Fin 6, bundleVal w.val (w.cell c) = ∑ g ∈ Finset.univ.biUnion w.cell, w.val g := by
    symm
    exact Finset.sum_biUnion (fun a _ b _ hab => hpart.1 a b hab)
  rw [hpart.2] at h1
  rw [← h1]
  simp [w.cell_val]

lemma unitWitness_sum_prefix_le_six {m : ℕ} (w : UnitWitness m 6) (S : Finset (Fin m)) :
    bundleVal w.val S ≤ 6 := by
  calc bundleVal w.val S
      ≤ ∑ g : Fin m, w.val g :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) (fun g _ _ => w.nonneg g)
    _ = 6 := unitWitness_sum_univ_eq_six w

lemma unitWitness_sum_range_le_six {m : ℕ} (w : UnitWitness m 6) (k : ℕ) (hk : k ≤ m) :
    ∑ i : Fin k, w.val ⟨i.val, by omega⟩ ≤ 6 := by
  let S : Finset (Fin m) := Finset.univ.filter (fun g : Fin m => g.val < k)
  have hS : ∑ i : Fin k, w.val ⟨i.val, by omega⟩ = bundleVal w.val S := by
    have hbij : S = Finset.univ.image (fun x : Fin k => (⟨x.val, by omega⟩ : Fin m)) := by
      ext g
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      exact ⟨fun hg => ⟨⟨g.val, hg⟩, rfl⟩, fun ⟨j, heq⟩ => by rw [← heq]; exact j.isLt⟩
    rw [bundleVal, hbij, Finset.sum_image (f := w.val)
      (g := fun x : Fin k => (⟨x.val, by omega⟩ : Fin m))
      (fun x _ y _ h => Fin.ext (Fin.mk.inj h))]
  rw [hS]
  exact unitWitness_sum_prefix_le_six w S

private lemma lptChoice_congr {k m : ℕ} (hk : 0 < k) (v : Fin m → ℝ)
    (init : Fin k → Finset (Fin m)) (start : ℕ) {n1 n2 : ℕ} (h1 : n1 < m) (h2 : n2 < m)
    (heq : n1 = n2) :
    lptChoice hk v init start n1 h1 = lptChoice hk v init start n2 h2 := by
  subst heq; rfl

private lemma lptRun_congr {k m : ℕ} (hk : 0 < k) (v : Fin m → ℝ)
    (init : Fin k → Finset (Fin m)) (start : ℕ) {n1 n2 : ℕ} (h1 : n1 ≤ m) (h2 : n2 ≤ m)
    (heq : n1 = n2) :
    lptRun hk v init start n1 h1 = lptRun hk v init start n2 h2 := by
  subst heq; rfl

/-- Sum of all bundle values in an `lptRun` equals `∑ g, w.val g = 6`. -/
lemma lptRun_sum_eq_six {m k : ℕ} (hk : 0 < k) (w : UnitWitness m 6)
    (init : Fin k → Finset (Fin m)) (start : ℕ) (hstart : start ≤ m)
    (hinit_disj : ∀ i j, i ≠ j → Disjoint (init i) (init j))
    (hinit_cov : Finset.univ.biUnion init = Finset.univ.filter (fun g : Fin m => g.val < start)) :
    ∑ r : Fin k, bundleVal w.val (lptRun hk w.val init start m le_rfl r) = 6 := by
  have hpart := lptRun_isPartition hk w.val init start hstart hinit_disj hinit_cov
  have h1 : ∑ r : Fin k, bundleVal w.val (lptRun hk w.val init start m le_rfl r) =
      ∑ g ∈ Finset.univ.biUnion (lptRun hk w.val init start m le_rfl), w.val g := by
    symm
    exact Finset.sum_biUnion (fun a _ b _ hab => hpart.1 a b hab)
  rw [h1, hpart.2]
  exact unitWitness_sum_univ_eq_six w

/-- Every element of `lptRun ... n ... r` has `.val < n` (when `start ≤ n`). -/
lemma lptRun_mem_lt {m k : ℕ} (hk : 0 < k) (v : Fin m → ℝ)
    (init : Fin k → Finset (Fin m)) (start : ℕ) (hstart : start ≤ m)
    (hinit_disj : ∀ i j, i ≠ j → Disjoint (init i) (init j))
    (hinit_cov : Finset.univ.biUnion init = Finset.univ.filter (fun g : Fin m => g.val < start))
    (n : ℕ) (hsn : start ≤ n) (hnm : n ≤ m) (r : Fin k) (g : Fin m)
    (hg : g ∈ lptRun hk v init start n hnm r) : g.val < n := by
  have hcov := (lptRun_partition_prefix hk v init start hstart hinit_disj hinit_cov n hnm hsn).2
  have hmem : g ∈ Finset.univ.biUnion (lptRun hk v init start n hnm) :=
    Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r, hg⟩
  rw [hcov] at hmem
  exact (Finset.mem_filter.mp hmem).2

/-- Every item `g` with `g.val < start` in `lptRun ... m ... r` must already be in `init r`. -/
lemma lptRun_inter_lt_start {m k : ℕ} (hk : 0 < k) (v : Fin m → ℝ)
    (init : Fin k → Finset (Fin m)) (start : ℕ) (hstart : start ≤ m)
    (hinit_disj : ∀ i j, i ≠ j → Disjoint (init i) (init j))
    (hinit_cov : Finset.univ.biUnion init = Finset.univ.filter (fun g : Fin m => g.val < start))
    (r : Fin k) :
    lptRun hk v init start m le_rfl r ∩ Finset.univ.filter (fun g : Fin m => g.val < start) =
    init r := by
  ext g
  simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hgm, hglt⟩
    have hgcov : g ∈ Finset.univ.biUnion init := by
      rw [hinit_cov]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ g, hglt⟩
    rcases Finset.mem_biUnion.mp hgcov with ⟨r', _, hgr'⟩
    have hgm' : g ∈ lptRun hk v init start m le_rfl r' := by
      have hsub := lptRun_mono hk v init start start m hstart le_rfl r'
      rw [lptRun_le_start hk v init start start le_rfl hstart] at hsub
      exact hsub hgr'
    by_cases hrr' : r = r'
    · subst hrr'; exact hgr'
    · exfalso
      have hdisj := (lptRun_isPartition hk v init start hstart hinit_disj hinit_cov).1 r r' hrr'
      exact Finset.disjoint_left.mp hdisj hgm hgm'
  · intro hgr
    refine ⟨?_, ?_⟩
    · have hsub := lptRun_mono hk v init start start m hstart le_rfl r
      rw [lptRun_le_start hk v init start start le_rfl hstart] at hsub
      exact hsub hgr
    · have hgcov : g ∈ Finset.univ.biUnion init := Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r, hgr⟩
      rw [hinit_cov] at hgcov
      exact (Finset.mem_filter.mp hgcov).2

/-- If `n ≥ start` and every bundle `r ≠ u` is already unchanged from step `n` to `m`,
    then every item `j ≥ n` lies in `B_m u`. -/
lemma lptRun_tail_in_unique_unfinished {m k : ℕ} (hk : 0 < k) (v : Fin m → ℝ)
    (init : Fin k → Finset (Fin m)) (start : ℕ) (hstart : start ≤ m)
    (hinit_disj : ∀ i j, i ≠ j → Disjoint (init i) (init j))
    (hinit_cov : Finset.univ.biUnion init = Finset.univ.filter (fun g : Fin m => g.val < start))
    (u : Fin k) (n : ℕ) (hsn : start ≤ n) (hnm : n ≤ m)
    (hfrozen : ∀ r : Fin k, r ≠ u →
      lptRun hk v init start m le_rfl r = lptRun hk v init start n hnm r) :
    ∀ j : Fin m, n ≤ j.val → j ∈ lptRun hk v init start m le_rfl u := by
  intro j hj
  have hcov := (lptRun_isPartition hk v init start hstart hinit_disj hinit_cov).2
  have hmem : j ∈ Finset.univ.biUnion (lptRun hk v init start m le_rfl) := by
    rw [hcov]; exact Finset.mem_univ j
  rcases Finset.mem_biUnion.mp hmem with ⟨r, _, hjr⟩
  by_cases hru : r = u
  · subst hru; exact hjr
  · exfalso
    rw [hfrozen r hru] at hjr
    have hlt := lptRun_mem_lt hk v init start hstart hinit_disj hinit_cov n hsn hnm r j hjr
    omega

/-- If a bundle `r` already has `1 ≤ bundleVal v (init r)` while some `u` ends `< 1`,
    then `r` never receives any item `≥ start`. -/
lemma lptRun_frozen_of_init_ge_one {m k : ℕ} (hk : 0 < k) (v : Fin m → ℝ) (hv : ∀ g, 0 ≤ v g)
    (init : Fin k → Finset (Fin m)) (start : ℕ) (hstart : start ≤ m)
    (u : Fin k) (hu : bundleVal v (lptRun hk v init start m le_rfl u) < 1)
    (r : Fin k) (hr : 1 ≤ bundleVal v (init r)) :
    lptRun hk v init start m le_rfl r = init r := by
  have hstep : ∀ n (hnm : n ≤ m), start ≤ n → lptRun hk v init start n hnm r = init r := by
    intro n
    induction n with
    | zero =>
      intro hnm hsn
      have : start = 0 := by omega
      subst this
      rw [lptRun_le_start hk v init 0 0 le_rfl hnm]
    | succ n ih =>
      intro hnm hsn
      by_cases hsn' : n < start
      · rw [lptRun_le_start hk v init start (n + 1) (by omega) hnm]
      · push_neg at hsn'
        have hprev := ih (Nat.le_of_lt hnm) hsn'
        rw [lptRun_succ_ge hk v init start n hsn' hnm]
        have hch : lptChoice hk v init start n hnm ≠ r := by
          intro heq
          have hspec := (lptChoice_spec hk v hv init start n hnm u hu).1
          rw [heq, hprev] at hspec
          linarith
        rw [Function.update_of_ne (Ne.symm hch), hprev]
  exact hstep m le_rfl hstart

/-- Wrapper around `lptRun_LPT_C1`: if `u` is the unique unfinished bundle, `0 ∈ init 0`,
    every `r ≠ u` is frozen by step `n`, and if `u ≠ 0` then `0` had trigger `t0 < n`,
    then `w.val 0 + w.val (n - 1) ≤ 1`. -/
lemma lptRun_C1_bound {m k : ℕ} (hk : 0 < k) (w : UnitWitness m 6)
    (init : Fin k → Finset (Fin m)) (start : ℕ) (hstart : start ≤ m)
    (hinit_disj : ∀ i j, i ≠ j → Disjoint (init i) (init j))
    (hinit_cov : Finset.univ.biUnion init = Finset.univ.filter (fun g : Fin m => g.val < start))
    (h0_in : ∀ (hm : 0 < m), (⟨0, hm⟩ : Fin m) ∈ init ⟨0, hk⟩)
    (u : Fin k) (hu : bundleVal w.val (lptRun hk w.val init start m le_rfl u) < 1)
    (n : ℕ) (hsn : start ≤ n) (hn0 : 0 < n) (hnm : n ≤ m)
    (hfrozen : ∀ r : Fin k, r ≠ u →
      lptRun hk w.val init start m le_rfl r = lptRun hk w.val init start n hnm r)
    (h0_trig : ⟨0, hk⟩ ≠ u → ∃ (t0 : ℕ) (ht0 : t0 < m), start ≤ t0 ∧ t0 < n ∧
      lptChoice hk w.val init start t0 ht0 = ⟨0, hk⟩) :
    w.val ⟨0, by omega⟩ + w.val ⟨n - 1, by omega⟩ ≤ 1 := by
  have htail := lptRun_tail_in_unique_unfinished hk w.val init start hstart hinit_disj hinit_cov
    u n hsn hnm hfrozen
  apply lptRun_LPT_C1 hk w init start hstart hinit_disj hinit_cov h0_in u hu n hn0 hnm htail
  intro h0ne
  obtain ⟨t0, ht0, hst0, ht0n, hch0⟩ := h0_trig h0ne
  have hmin0 : bundleVal w.val (lptRun hk w.val init start t0 (Nat.le_of_lt ht0) ⟨0, hk⟩) ≤
      bundleVal w.val (lptRun hk w.val init start t0 (Nat.le_of_lt ht0) u) := by
    have hu_t0 : bundleVal w.val (lptRun hk w.val init start t0 (Nat.le_of_lt ht0) u) < 1 :=
      lt_of_le_of_lt (lptRun_val_mono hk w.val w.nonneg init start t0 m (Nat.le_of_lt ht0) le_rfl u) hu
    have hspec := (lptChoice_spec hk w.val w.nonneg init start t0 ht0 u hu).2 u hu_t0
    rw [hch0] at hspec
    exact hspec
  have hinit0_le : bundleVal w.val (init ⟨0, hk⟩) ≤
      bundleVal w.val (lptRun hk w.val init start t0 (Nat.le_of_lt ht0) ⟨0, hk⟩) := by
    have hsub := lptRun_mono hk w.val init start start t0 hst0 (Nat.le_of_lt ht0) ⟨0, hk⟩
    rw [lptRun_le_start hk w.val init start start le_rfl hstart] at hsub
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun g _ _ => w.nonneg g)
  let tail : Finset (Fin m) := Finset.univ.filter (fun j : Fin m => n ≤ j.val)
  have hdisj : Disjoint (lptRun hk w.val init start t0 (Nat.le_of_lt ht0) u) tail := by
    rw [Finset.disjoint_left]
    intro g hgu hgt
    have hlt := lptRun_mem_lt hk w.val init start hstart hinit_disj hinit_cov t0 hst0
      (Nat.le_of_lt ht0) u g hgu
    have hge := (Finset.mem_filter.mp hgt).2
    omega
  have hunion_sub : lptRun hk w.val init start t0 (Nat.le_of_lt ht0) u ∪ tail ⊆
      lptRun hk w.val init start m le_rfl u := by
    intro g hg
    rcases Finset.mem_union.mp hg with hgu | hgt
    · exact lptRun_mono hk w.val init start t0 m (Nat.le_of_lt ht0) le_rfl u hgu
    · exact htail g (Finset.mem_filter.mp hgt).2
  have hsum_union : bundleVal w.val (lptRun hk w.val init start t0 (Nat.le_of_lt ht0) u) +
      (∑ j ∈ tail, w.val j) ≤ bundleVal w.val (lptRun hk w.val init start m le_rfl u) := by
    calc bundleVal w.val (lptRun hk w.val init start t0 (Nat.le_of_lt ht0) u) + ∑ j ∈ tail, w.val j
        = bundleVal w.val (lptRun hk w.val init start t0 (Nat.le_of_lt ht0) u ∪ tail) := by
          unfold bundleVal; rw [Finset.sum_union hdisj]
      _ ≤ bundleVal w.val (lptRun hk w.val init start m le_rfl u) :=
          Finset.sum_le_sum_of_subset_of_nonneg hunion_sub (fun g _ _ => w.nonneg g)
  linarith

/-- Helper: given `S : Finset ℕ` of cardinality `k` with all elements in `[start, m)`, extract
    `k` strictly increasing elements via `S.sort (· ≤ ·)`. -/
lemma finset_card_eq_one_lt {S : Finset ℕ} (hcard : S.card = 1) :
    ∃ a, S = {a} := Finset.card_eq_one.mp hcard

lemma finset_card_eq_two_lt {S : Finset ℕ} (hcard : S.card = 2) :
    ∃ a b, a < b ∧ S = {a, b} := by
  obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hcard
  rcases lt_or_gt_of_ne hxy with h | h
  · exact ⟨x, y, h, rfl⟩
  · exact ⟨y, x, h, Finset.pair_comm x y⟩

lemma finset_card_eq_three_lt {S : Finset ℕ} (hcard : S.card = 3) :
    ∃ a b c, a < b ∧ b < c ∧ S = {a, b, c} := by
  let l := S.sort (· ≤ ·)
  have hlen : l.length = 3 := by rw [Finset.length_sort, hcard]
  have hpw : l.Pairwise (· < ·) := by
    have hle := Finset.pairwise_sort S (· ≤ ·)
    have hnd := Finset.sort_nodup S (· ≤ ·)
    exact List.pairwise_iff_getElem.mpr (fun i j hi hj hij =>
      lt_of_le_of_ne (List.pairwise_iff_getElem.mp hle i j hi hj hij)
        (List.pairwise_iff_getElem.mp hnd i j hi hj hij))
  have hmem : ∀ w, w ∈ S ↔ w ∈ l := fun w => (Finset.mem_sort (r := (· ≤ ·))).symm
  rcases hl : l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | _⟩⟩⟩
  · simp [hl] at hlen
  · simp [hl] at hlen
  · simp [hl] at hlen
  · rw [hl] at hpw
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq] at hpw
    refine ⟨a, b, c, hpw.1.1, hpw.2.1, ?_⟩
    ext w; rw [hmem, hl]; simp
  · simp [hl] at hlen

lemma finset_card_eq_four_lt {S : Finset ℕ} (hcard : S.card = 4) :
    ∃ a b c d, a < b ∧ b < c ∧ c < d ∧ S = {a, b, c, d} := by
  let l := S.sort (· ≤ ·)
  have hlen : l.length = 4 := by rw [Finset.length_sort, hcard]
  have hpw : l.Pairwise (· < ·) := by
    have hle := Finset.pairwise_sort S (· ≤ ·)
    have hnd := Finset.sort_nodup S (· ≤ ·)
    exact List.pairwise_iff_getElem.mpr (fun i j hi hj hij =>
      lt_of_le_of_ne (List.pairwise_iff_getElem.mp hle i j hi hj hij)
        (List.pairwise_iff_getElem.mp hnd i j hi hj hij))
  have hmem : ∀ w, w ∈ S ↔ w ∈ l := fun w => (Finset.mem_sort (r := (· ≤ ·))).symm
  rcases hl : l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | _⟩⟩⟩⟩
  · simp [hl] at hlen
  · simp [hl] at hlen
  · simp [hl] at hlen
  · simp [hl] at hlen
  · rw [hl] at hpw
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq] at hpw
    refine ⟨a, b, c, d, hpw.1.1, hpw.2.1.1, hpw.2.2.1, ?_⟩
    ext w; rw [hmem, hl]; simp
  · simp [hl] at hlen

/-! ## Case 1: `IsS1 ∧ IsK2` (`halfA_case1`) -/

private def init5_case1 {m : ℕ} (hm : 12 ≤ m) : Fin 5 → Finset (Fin m)
  | ⟨0, _⟩ => {⟨0, by omega⟩, ⟨7, by omega⟩}
  | ⟨1, _⟩ => {⟨1, by omega⟩, ⟨6, by omega⟩}
  | ⟨2, _⟩ => {⟨2, by omega⟩, ⟨5, by omega⟩}
  | ⟨3, _⟩ => {⟨3, by omega⟩, ⟨10, by omega⟩, ⟨11, by omega⟩}
  | ⟨4, _⟩ => {⟨4, by omega⟩, ⟨8, by omega⟩, ⟨9, by omega⟩}

private lemma init5_case1_disj {m : ℕ} (hm : 12 ≤ m) :
    ∀ i j : Fin 5, i ≠ j → Disjoint (init5_case1 hm i) (init5_case1 hm j) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [init5_case1, Finset.disjoint_left, Fin.ext_iff] <;> omega

private lemma init5_case1_cov {m : ℕ} (hm : 12 ≤ m) :
    Finset.univ.biUnion (init5_case1 hm) = Finset.univ.filter (fun g : Fin m => g.val < 12) := by
  ext g
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
  constructor
  · rintro ⟨i, hi⟩
    fin_cases i <;> simp only [init5_case1, Finset.mem_insert, Finset.mem_singleton] at hi <;>
      rcases hi with rfl | rfl | rfl <;> simp <;> omega
  · intro hg
    rcases g with ⟨v, hv⟩
    dsimp only at hg
    have hv12 : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5 ∨ v = 6 ∨ v = 7 ∨ v = 8 ∨ v = 9 ∨ v = 10 ∨ v = 11 := by omega
    rcases hv12 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨⟨0, by decide⟩, by simp [init5_case1]⟩
    · exact ⟨⟨1, by decide⟩, by simp [init5_case1]⟩
    · exact ⟨⟨2, by decide⟩, by simp [init5_case1]⟩
    · exact ⟨⟨3, by decide⟩, by simp [init5_case1]⟩
    · exact ⟨⟨4, by decide⟩, by simp [init5_case1]⟩
    · exact ⟨⟨2, by decide⟩, by simp [init5_case1]⟩
    · exact ⟨⟨1, by decide⟩, by simp [init5_case1]⟩
    · exact ⟨⟨0, by decide⟩, by simp [init5_case1]⟩
    · exact ⟨⟨4, by decide⟩, by simp [init5_case1]⟩
    · exact ⟨⟨4, by decide⟩, by simp [init5_case1]⟩
    · exact ⟨⟨3, by decide⟩, by simp [init5_case1]⟩
    · exact ⟨⟨3, by decide⟩, by simp [init5_case1]⟩

private lemma init5_case1_val {m : ℕ} (hm : 12 ≤ m) (v : Fin m → ℝ) :
    bundleVal v (init5_case1 hm ⟨0, by decide⟩) = v ⟨0, by omega⟩ + v ⟨7, by omega⟩ ∧
    bundleVal v (init5_case1 hm ⟨1, by decide⟩) = v ⟨1, by omega⟩ + v ⟨6, by omega⟩ ∧
    bundleVal v (init5_case1 hm ⟨2, by decide⟩) = v ⟨2, by omega⟩ + v ⟨5, by omega⟩ ∧
    bundleVal v (init5_case1 hm ⟨3, by decide⟩) = v ⟨3, by omega⟩ + v ⟨10, by omega⟩ + v ⟨11, by omega⟩ ∧
    bundleVal v (init5_case1 hm ⟨4, by decide⟩) = v ⟨4, by omega⟩ + v ⟨8, by omega⟩ + v ⟨9, by omega⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [bundleVal, init5_case1]; rw [Finset.sum_pair (by intro h; simp [Fin.ext_iff] at h)]
  · simp only [bundleVal, init5_case1]; rw [Finset.sum_pair (by intro h; simp [Fin.ext_iff] at h)]
  · simp only [bundleVal, init5_case1]; rw [Finset.sum_pair (by intro h; simp [Fin.ext_iff] at h)]
  · simp only [bundleVal, init5_case1]
    rw [Finset.sum_insert (by simp [Fin.ext_iff]), Finset.sum_pair (by simp [Fin.ext_iff])]; ring
  · simp only [bundleVal, init5_case1]
    rw [Finset.sum_insert (by simp [Fin.ext_iff]), Finset.sum_pair (by simp [Fin.ext_iff])]; ring

set_option maxHeartbeats 800000 in
theorem halfA_case1 {m : ℕ} (hm : 12 ≤ m) (w : UnitWitness m 6)
    (hR1 : w.val ⟨0, by omega⟩ < 1)
    (hR2 : w.val ⟨5, by omega⟩ + w.val ⟨6, by omega⟩ < 1)
    (hS1 : IsS1 hm w) (hK2 : IsK2 hm w) :
    ∃ B : Fin 5 → Finset (Fin m),
      IsPartition 5 B ∧
      (∀ i : Fin 5, 1 ≤ bundleVal w.val (B i)) ∧
      (∀ i : Fin 5, B i ∩ H1 m = {⟨i.val, by omega⟩}) ∧
      (∀ i : Fin 5, HasFullPropR hm ⟨i.val, by omega⟩ (B i)) := by
  have hk5 : (0 : ℕ) < 5 := by decide
  let init := init5_case1 hm
  have hdisj := init5_case1_disj hm
  have hcov := init5_case1_cov hm
  have hvals := init5_case1_val hm w.val
  let Bm := lptRun hk5 w.val init 12 m le_rfl
  -- Step 1: Prove every bundle in `Bm` has value ≥ 1.
  have hall : ∀ i : Fin 5, 1 ≤ bundleVal w.val (Bm i) := by
    by_contra hnot
    push_neg at hnot
    obtain ⟨u, hu⟩ := hnot
    -- Monotonicity helper
    have hanti : ∀ (a b : ℕ) (ha : a < m) (hb : b < m), a ≤ b → w.val ⟨b, hb⟩ ≤ w.val ⟨a, ha⟩ :=
      fun a b ha hb hab => w.antitone (Fin.mk_le_mk.mpr hab)
    have hnn : ∀ (a : ℕ) (ha : a < m), 0 ≤ w.val ⟨a, ha⟩ := fun a ha => w.nonneg ⟨a, ha⟩
    have hsum12 : ∑ i : Fin 12, w.val ⟨i.val, by omega⟩ ≤ 6 := unitWitness_sum_range_le_six w 12 hm
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ, add_zero] at hsum12
    -- Bundles 3 and 4 start ≥ 1, hence are frozen at init 3 and init 4
    have h3_init : 1 ≤ bundleVal w.val (init ⟨3, by decide⟩) := by rw [hvals.2.2.2.1]; exact hK2.1
    have h4_init : 1 ≤ bundleVal w.val (init ⟨4, by decide⟩) := by rw [hvals.2.2.2.2]; exact hK2.2
    have h3_eq : Bm ⟨3, by decide⟩ = init ⟨3, by decide⟩ :=
      lptRun_frozen_of_init_ge_one hk5 w.val w.nonneg init 12 hm u hu ⟨3, by decide⟩ h3_init
    have h4_eq : Bm ⟨4, by decide⟩ = init ⟨4, by decide⟩ :=
      lptRun_frozen_of_init_ge_one hk5 w.val w.nonneg init 12 hm u hu ⟨4, by decide⟩ h4_init
    have h3_val : bundleVal w.val (Bm ⟨3, by decide⟩) =
        w.val ⟨3, by omega⟩ + w.val ⟨10, by omega⟩ + w.val ⟨11, by omega⟩ := by
      rw [h3_eq]; exact hvals.2.2.2.1
    have h4_val : bundleVal w.val (Bm ⟨4, by decide⟩) =
        w.val ⟨4, by omega⟩ + w.val ⟨8, by omega⟩ + w.val ⟨9, by omega⟩ := by
      rw [h4_eq]; exact hvals.2.2.2.2
    -- Partition {0, 1, 2} into K0 (init ≥ 1), F (init < 1 ∧ Bm ≥ 1), U (Bm < 1)
    let S012 : Finset (Fin 5) := {⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩}
    let K0 : Finset (Fin 5) := S012.filter (fun r => 1 ≤ bundleVal w.val (init r))
    let F : Finset (Fin 5) := S012.filter (fun r => bundleVal w.val (init r) < 1 ∧ 1 ≤ bundleVal w.val (Bm r))
    have hu012 : u ∈ S012 := by
      have hu3 : u ≠ ⟨3, by decide⟩ := by intro h; rw [h, h3_eq] at hu; linarith
      have hu4 : u ≠ ⟨4, by decide⟩ := by intro h; rw [h, h4_eq] at hu; linarith
      fin_cases u <;> simp_all [S012]
    have hK0_eq : ∀ r ∈ K0, Bm r = init r := fun r hr =>
      lptRun_frozen_of_init_ge_one hk5 w.val w.nonneg init 12 hm u hu r (Finset.mem_filter.mp hr).2
    have hK0F_disj : Disjoint K0 F := by
      rw [Finset.disjoint_left]; intro r hr1 hr2
      have h1 := (Finset.mem_filter.mp hr1).2
      have h2 := (Finset.mem_filter.mp hr2).2.1
      linarith
    have hu_not_K0F : u ∉ K0 ∪ F := by
      intro hmem
      rcases Finset.mem_union.mp hmem with h1 | h2
      · rw [hK0_eq u h1] at hu; linarith [(Finset.mem_filter.mp h1).2]
      · linarith [(Finset.mem_filter.mp h2).2.2]
    have hK0F_card : K0.card + F.card ≤ 2 := by
      have hsub : K0 ∪ F ⊆ S012.erase u := by
        intro r hr
        refine Finset.mem_erase.mpr ⟨fun h => hu_not_K0F (h ▸ hr), ?_⟩
        rcases Finset.mem_union.mp hr with h1 | h2
        · exact (Finset.mem_filter.mp h1).1
        · exact (Finset.mem_filter.mp h2).1
      have h1 : (K0 ∪ F).card ≤ (S012.erase u).card := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hK0F_disj, Finset.card_erase_of_mem hu012] at h1
      have hS012 : S012.card = 3 := by decide
      omega
    -- Triggers for F
    obtain ⟨trig, htrig_range, htrig_inj, htrig_lt, _⟩ :=
      lptRun_triggers_bound hk5 w.val w.nonneg init 12 hm u hu F
        (fun r hr => (Finset.mem_filter.mp hr).2.1)
        (fun r hr => (Finset.mem_filter.mp hr).2.2)
    -- Sum of all 5 bundles = 6
    have htot := lptRun_sum_eq_six hk5 w init 12 hm hdisj hcov
    have h5sum : ∑ r : Fin 5, bundleVal w.val (Bm r) =
        bundleVal w.val (Bm ⟨3, by decide⟩) + bundleVal w.val (Bm ⟨4, by decide⟩) +
        ∑ r ∈ S012, bundleVal w.val (Bm r) := by
      rw [Fin.sum_univ_five]
      have : ∑ r ∈ S012, bundleVal w.val (Bm r) =
          bundleVal w.val (Bm 0) + bundleVal w.val (Bm 1) +
          bundleVal w.val (Bm 2) := by
        simp only [S012]
        rw [Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
        change bundleVal w.val (Bm 0) + (bundleVal w.val (Bm 1) + bundleVal w.val (Bm 2)) = _
        ring
      change bundleVal w.val (Bm 0) + bundleVal w.val (Bm 1) + bundleVal w.val (Bm 2) +
          bundleVal w.val (Bm 3) + bundleVal w.val (Bm 4) =
          bundleVal w.val (Bm 3) + bundleVal w.val (Bm 4) + ∑ r ∈ S012, bundleVal w.val (Bm r)
      linarith
    -- Upper bound on ∑ r ∈ S012, bundleVal (Bm r)
    -- Every r ∈ S012 \ (K0 ∪ F) has bundleVal (Bm r) < 1; every r ∈ F has < 1 + v(trig r);
    -- every r ∈ K0 has = bundleVal (init r).
    have hS012_bound : ∑ r ∈ S012, bundleVal w.val (Bm r) <
        (3 - (K0.card : ℝ)) + (∑ r ∈ K0, bundleVal w.val (init r)) +
        ∑ r ∈ F, if h : trig r < m then w.val ⟨trig r, h⟩ else 0 := by
      have hpart_S : S012 = K0 ∪ (F ∪ (S012 \ (K0 ∪ F))) := by
        ext r; simp only [Finset.mem_union, Finset.mem_sdiff]
        constructor
        · intro hr
          by_cases h1 : r ∈ K0
          · exact Or.inl h1
          · by_cases h2 : r ∈ F
            · exact Or.inr (Or.inl h2)
            · exact Or.inr (Or.inr ⟨hr, by simp [h1, h2]⟩)
        · rintro (h1 | h2 | ⟨hr, _⟩)
          · exact (Finset.mem_filter.mp h1).1
          · exact (Finset.mem_filter.mp h2).1
          · exact hr
      have hd1 : Disjoint K0 (F ∪ (S012 \ (K0 ∪ F))) := by
        rw [Finset.disjoint_union_right]
        exact ⟨hK0F_disj, Disjoint.mono_left Finset.subset_union_left disjoint_sdiff_self_right⟩
      have hd2 : Disjoint F (S012 \ (K0 ∪ F)) :=
        Disjoint.mono_left Finset.subset_union_right disjoint_sdiff_self_right
      conv_lhs => rw [hpart_S, Finset.sum_union hd1, Finset.sum_union hd2]
      have hsumK : ∑ r ∈ K0, bundleVal w.val (Bm r) = ∑ r ∈ K0, bundleVal w.val (init r) :=
        Finset.sum_congr rfl (fun r hr => by rw [hK0_eq r hr])
      have hsumF : ∑ r ∈ F, bundleVal w.val (Bm r) ≤
          (F.card : ℝ) + ∑ r ∈ F, if h : trig r < m then w.val ⟨trig r, h⟩ else 0 := by
        have h1 : ∀ r ∈ F, bundleVal w.val (Bm r) ≤ 1 + (if h : trig r < m then w.val ⟨trig r, h⟩ else 0) := by
          intro r hr
          have hlt := (htrig_range r hr).2
          rw [dif_pos hlt]
          exact le_of_lt (htrig_lt r hr hlt)
        calc ∑ r ∈ F, bundleVal w.val (Bm r)
            ≤ ∑ r ∈ F, (1 + if h : trig r < m then w.val ⟨trig r, h⟩ else 0) := Finset.sum_le_sum h1
          _ = (F.card : ℝ) + ∑ r ∈ F, if h : trig r < m then w.val ⟨trig r, h⟩ else 0 := by
              rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hU_ne : (S012 \ (K0 ∪ F)).Nonempty := ⟨u, Finset.mem_sdiff.mpr ⟨hu012, hu_not_K0F⟩⟩
      have hsumU : ∑ r ∈ S012 \ (K0 ∪ F), bundleVal w.val (Bm r) <
          ((S012 \ (K0 ∪ F)).card : ℝ) := by
        have h1 : ∀ r ∈ S012 \ (K0 ∪ F), bundleVal w.val (Bm r) < 1 := by
          intro r hr
          have hrS := (Finset.mem_sdiff.mp hr).1
          have hrnot := (Finset.mem_sdiff.mp hr).2
          by_contra hge; push_neg at hge
          by_cases hi : 1 ≤ bundleVal w.val (init r)
          · exact hrnot (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hrS, hi⟩))
          · push_neg at hi
            exact hrnot (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hrS, hi, hge⟩))
        calc ∑ r ∈ S012 \ (K0 ∪ F), bundleVal w.val (Bm r)
            < ∑ _r ∈ S012 \ (K0 ∪ F), (1 : ℝ) := Finset.sum_lt_sum_of_nonempty hU_ne h1
          _ = ((S012 \ (K0 ∪ F)).card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      have hcard_eq : (K0.card : ℝ) + (F.card : ℝ) + ((S012 \ (K0 ∪ F)).card : ℝ) = 3 := by
        have hsub : K0 ∪ F ⊆ S012 := Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
        have h3 : (S012 \ (K0 ∪ F)).card + (K0 ∪ F).card = S012.card := Finset.card_sdiff_add_card_eq_card hsub
        rw [Finset.card_union_of_disjoint hK0F_disj] at h3
        have hS3 : S012.card = 3 := by decide
        have h4 : K0.card + F.card + (S012 \ (K0 ∪ F)).card = 3 := by omega
        exact_mod_cast h4
      linarith
    -- Master sum inequality: 3 + |K0| < (v3+v10+v11) + (v4+v8+v9) + ∑_{K0} init + ∑_F v(trig)
    have hmaster : 3 + (K0.card : ℝ) <
        (w.val ⟨3, by omega⟩ + w.val ⟨10, by omega⟩ + w.val ⟨11, by omega⟩) +
        (w.val ⟨4, by omega⟩ + w.val ⟨8, by omega⟩ + w.val ⟨9, by omega⟩) +
        (∑ r ∈ K0, bundleVal w.val (init r)) +
        (∑ r ∈ F, if h : trig r < m then w.val ⟨trig r, h⟩ else 0) := by
      linarith
    -- Bound on trigger sum by `F.card`:
    have hF_sum_0 : F.card = 0 → (∑ r ∈ F, if h : trig r < m then w.val ⟨trig r, h⟩ else 0) = 0 := by
      intro h0; rw [Finset.card_eq_zero.mp h0, Finset.sum_empty]
    have hF_sum_1 : F.card = 1 →
        ∃ (hm13 : 13 ≤ m), (∑ r ∈ F, if h : trig r < m then w.val ⟨trig r, h⟩ else 0) ≤ w.val ⟨12, by omega⟩ := by
      intro h1
      obtain ⟨r1, hFeq⟩ := Finset.card_eq_one.mp h1
      have hr1 := htrig_range r1 (hFeq.symm ▸ Finset.mem_singleton_self r1)
      refine ⟨by omega, ?_⟩
      rw [hFeq]
      simp only [Finset.sum_singleton, dif_pos hr1.2]
      exact hanti 12 (trig r1) (by omega) hr1.2 hr1.1
    have hF_sum_2 : F.card = 2 →
        ∃ (hm14 : 14 ≤ m),
          (∑ r ∈ F, if h : trig r < m then w.val ⟨trig r, h⟩ else 0) ≤
          w.val ⟨12, by omega⟩ + w.val ⟨13, by omega⟩ := by
      intro h2
      obtain ⟨r1, r2, hne, hFeq⟩ := Finset.card_eq_two.mp h2
      have hr1 := htrig_range r1 (hFeq.symm ▸ Finset.mem_insert_self _ _)
      have hr2 := htrig_range r2 (hFeq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      have htn : trig r1 ≠ trig r2 := fun h => hne (htrig_inj (hFeq.symm ▸ Finset.mem_insert_self _ _)
        (hFeq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) h)
      refine ⟨by omega, ?_⟩
      rw [hFeq, Finset.sum_pair hne, dif_pos hr1.2, dif_pos hr2.2]
      rcases lt_or_gt_of_ne htn with hlt | hlt
      · have h1 := hanti 12 (trig r1) (by omega) hr1.2 hr1.1
        have h2 := hanti 13 (trig r2) (by omega) hr2.2 (by omega)
        linarith
      · have h1 := hanti 12 (trig r2) (by omega) hr2.2 hr2.1
        have h2 := hanti 13 (trig r1) (by omega) hr1.2 (by omega)
        linarith
    -- Unpack S1, R2, monotonicity inequalities on 0..11
    rcases hS1 with ⟨hS1_18, hS1_27, hS1_36, hS1_45⟩
    have hv10_le6 := hanti 6 10 (by omega) (by omega) (by omega)
    have hv11_le6 := hanti 6 11 (by omega) (by omega) (by omega)
    have hv8_le6 := hanti 6 8 (by omega) (by omega) (by omega)
    have hv9_le6 := hanti 6 9 (by omega) (by omega) (by omega)
    have hv9_le7 := hanti 7 9 (by omega) (by omega) (by omega)
    have hv10_le8 := hanti 8 10 (by omega) (by omega) (by omega)
    have hv11_le9 := hanti 9 11 (by omega) (by omega) (by omega)
    have hv7_le6 := hanti 6 7 (by omega) (by omega) (by omega)
    have hv8_le7 := hanti 7 8 (by omega) (by omega) (by omega)
    have hv9_le8 := hanti 8 9 (by omega) (by omega) (by omega)
    have hv10_le9 := hanti 9 10 (by omega) (by omega) (by omega)
    have hv11_le10 := hanti 10 11 (by omega) (by omega) (by omega)
    have hv6_le5 := hanti 5 6 (by omega) (by omega) (by omega)
    have hv5_le4 := hanti 4 5 (by omega) (by omega) (by omega)
    have hv4_le3 := hanti 3 4 (by omega) (by omega) (by omega)
    have hv3_le2 := hanti 2 3 (by omega) (by omega) (by omega)
    have hv2_le1 := hanti 1 2 (by omega) (by omega) (by omega)
    have hv1_le0 := hanti 0 1 (by omega) (by omega) (by omega)
    -- Case split on membership of 0, 1, 2 in K0 (8 cases, filtered by |K0| + |F| ≤ 2)
    by_cases h0K : (⟨0, by decide⟩ : Fin 5) ∈ K0 <;>
    by_cases h1K : (⟨1, by decide⟩ : Fin 5) ∈ K0 <;>
    by_cases h2K : (⟨2, by decide⟩ : Fin 5) ∈ K0
    · -- K0 = {0, 1, 2}: impossible since |K0| ≤ 2
      have hK3 : K0 = S012 := by
        ext r; constructor
        · intro hr; exact (Finset.mem_filter.mp hr).1
        · intro hr; simp only [S012, Finset.mem_insert, Finset.mem_singleton] at hr
          rcases hr with rfl | rfl | rfl <;> assumption
      have : K0.card = 3 := by rw [hK3]; decide
      omega
    · -- K0 = {0, 1}, so F.card = 0
      have hKeq : K0 = {⟨0, by decide⟩, ⟨1, by decide⟩} := by
        ext r; constructor
        · intro hr; have hS := (Finset.mem_filter.mp hr).1
          simp only [S012, Finset.mem_insert, Finset.mem_singleton] at hS
          rcases hS with rfl | rfl | rfl <;> simp_all
        · intro hr; simp only [Finset.mem_insert, Finset.mem_singleton] at hr
          rcases hr with rfl | rfl <;> assumption
      have hKc : (K0.card : ℝ) = 2 := by rw [hKeq]; norm_num
      have hFc : F.card = 0 := by
        have : K0.card = 2 := by rw [hKeq]; decide
        omega
      have hsumK : ∑ r ∈ K0, bundleVal w.val (init r) =
          (w.val ⟨0, by omega⟩ + w.val ⟨7, by omega⟩) + (w.val ⟨1, by omega⟩ + w.val ⟨6, by omega⟩) := by
        rw [hKeq, Finset.sum_pair (by decide), hvals.1, hvals.2.1]
      rw [hKc, hsumK, hF_sum_0 hFc] at hmaster
      rcases top_split_triple w 0 (by omega) (by omega) with hts | hts <;> linarith
    · -- K0 = {0, 2}, so F.card = 0
      have hKeq : K0 = {⟨0, by decide⟩, ⟨2, by decide⟩} := by
        ext r; constructor
        · intro hr; have hS := (Finset.mem_filter.mp hr).1
          simp only [S012, Finset.mem_insert, Finset.mem_singleton] at hS
          rcases hS with rfl | rfl | rfl <;> simp_all
        · intro hr; simp only [Finset.mem_insert, Finset.mem_singleton] at hr
          rcases hr with rfl | rfl <;> assumption
      have hKc : (K0.card : ℝ) = 2 := by rw [hKeq]; norm_num
      have hFc : F.card = 0 := by
        have : K0.card = 2 := by rw [hKeq]; decide
        omega
      have hsumK : ∑ r ∈ K0, bundleVal w.val (init r) =
          (w.val ⟨0, by omega⟩ + w.val ⟨7, by omega⟩) + (w.val ⟨2, by omega⟩ + w.val ⟨5, by omega⟩) := by
        rw [hKeq, Finset.sum_pair (by decide), hvals.1, hvals.2.2.1]
      rw [hKc, hsumK, hF_sum_0 hFc] at hmaster
      rcases top_split_triple w 0 (by omega) (by omega) with hts | hts <;> linarith
    · -- K0 = {0}, so F.card ∈ {0, 1}
      have hKeq : K0 = {⟨0, by decide⟩} := by
        ext r; constructor
        · intro hr; have hS := (Finset.mem_filter.mp hr).1
          simp only [S012, Finset.mem_insert, Finset.mem_singleton] at hS
          rcases hS with rfl | rfl | rfl <;> simp_all
        · intro hr; rw [Finset.mem_singleton.mp hr]; exact h0K
      have hKc : (K0.card : ℝ) = 1 := by rw [hKeq]; norm_num
      have hsumK : ∑ r ∈ K0, bundleVal w.val (init r) = w.val ⟨0, by omega⟩ + w.val ⟨7, by omega⟩ := by
        rw [hKeq, Finset.sum_singleton, hvals.1]
      have hF01 : F.card = 0 ∨ F.card = 1 := by
        have : K0.card = 1 := by rw [hKeq]; decide
        omega
      rcases hF01 with hFc | hFc
      · rw [hKc, hsumK, hF_sum_0 hFc] at hmaster
        rcases top_split_triple w 0 (by omega) (by omega) with hts | hts <;> linarith
      · obtain ⟨hm13, hFle⟩ := hF_sum_1 hFc
        rw [hKc, hsumK] at hmaster
        have hgt4 : 4 < (w.val ⟨3, by omega⟩ + w.val ⟨10, by omega⟩ + w.val ⟨11, by omega⟩) +
            (w.val ⟨4, by omega⟩ + w.val ⟨8, by omega⟩ + w.val ⟨9, by omega⟩) +
            (w.val ⟨0, by omega⟩ + w.val ⟨7, by omega⟩) + w.val ⟨12, by omega⟩ := by linarith
        have hv12_le11 := hanti 11 12 (by omega) (by omega) (by omega)
        rcases six_cell_13_case1 hm13 w with h1 | h2 | h3 | ⟨h4a, h4b⟩
        · linarith
        · linarith
        · linarith
        · have h34 : 1 < w.val ⟨3, by omega⟩ + w.val ⟨4, by omega⟩ := by linarith
          have h4c := h4b h34
          linarith
    · -- K0 = {1, 2}, so F.card = 0
      have hKeq : K0 = {⟨1, by decide⟩, ⟨2, by decide⟩} := by
        ext r; constructor
        · intro hr; have hS := (Finset.mem_filter.mp hr).1
          simp only [S012, Finset.mem_insert, Finset.mem_singleton] at hS
          rcases hS with rfl | rfl | rfl <;> simp_all
        · intro hr; simp only [Finset.mem_insert, Finset.mem_singleton] at hr
          rcases hr with rfl | rfl <;> assumption
      have hKc : (K0.card : ℝ) = 2 := by rw [hKeq]; norm_num
      have hFc : F.card = 0 := by
        have : K0.card = 2 := by rw [hKeq]; decide
        omega
      have hsumK : ∑ r ∈ K0, bundleVal w.val (init r) =
          (w.val ⟨1, by omega⟩ + w.val ⟨6, by omega⟩) + (w.val ⟨2, by omega⟩ + w.val ⟨5, by omega⟩) := by
        rw [hKeq, Finset.sum_pair (by decide), hvals.2.1, hvals.2.2.1]
      rw [hKc, hsumK, hF_sum_0 hFc] at hmaster
      linarith
    · -- K0 = {1}, so F.card ∈ {0, 1}
      have hKeq : K0 = {⟨1, by decide⟩} := by
        ext r; constructor
        · intro hr; have hS := (Finset.mem_filter.mp hr).1
          simp only [S012, Finset.mem_insert, Finset.mem_singleton] at hS
          rcases hS with rfl | rfl | rfl <;> simp_all
        · intro hr; rw [Finset.mem_singleton.mp hr]; exact h1K
      have hKc : (K0.card : ℝ) = 1 := by rw [hKeq]; norm_num
      have hsumK : ∑ r ∈ K0, bundleVal w.val (init r) = w.val ⟨1, by omega⟩ + w.val ⟨6, by omega⟩ := by
        rw [hKeq, Finset.sum_singleton, hvals.2.1]
      have hF01 : F.card = 0 ∨ F.card = 1 := by
        have : K0.card = 1 := by rw [hKeq]; decide
        omega
      rcases hF01 with hFc | hFc
      · rw [hKc, hsumK, hF_sum_0 hFc] at hmaster; linarith
      · obtain ⟨hm13, hFle⟩ := hF_sum_1 hFc
        have hp3 := w.pigeonhole_three (by omega) (by omega : 2 * 6 < m)
        rw [hKc, hsumK] at hmaster
        linarith
    · -- K0 = {2}, so F.card ∈ {0, 1}
      have hKeq : K0 = {⟨2, by decide⟩} := by
        ext r; constructor
        · intro hr; have hS := (Finset.mem_filter.mp hr).1
          simp only [S012, Finset.mem_insert, Finset.mem_singleton] at hS
          rcases hS with rfl | rfl | rfl <;> simp_all
        · intro hr; rw [Finset.mem_singleton.mp hr]; exact h2K
      have hKc : (K0.card : ℝ) = 1 := by rw [hKeq]; norm_num
      have hsumK : ∑ r ∈ K0, bundleVal w.val (init r) = w.val ⟨2, by omega⟩ + w.val ⟨5, by omega⟩ := by
        rw [hKeq, Finset.sum_singleton, hvals.2.2.1]
      have hF01 : F.card = 0 ∨ F.card = 1 := by
        have : K0.card = 1 := by rw [hKeq]; decide
        omega
      rcases hF01 with hFc | hFc
      · rw [hKc, hsumK, hF_sum_0 hFc] at hmaster; linarith
      · obtain ⟨hm13, hFle⟩ := hF_sum_1 hFc
        have hp3 := w.pigeonhole_three (by omega) (by omega : 2 * 6 < m)
        rw [hKc, hsumK] at hmaster
        linarith
    · -- K0 = ∅, so F.card ∈ {0, 1, 2}
      have hKeq : K0 = ∅ := by
        ext r; simp only [Finset.notMem_empty, iff_false]
        intro hr; have hS := (Finset.mem_filter.mp hr).1
        simp only [S012, Finset.mem_insert, Finset.mem_singleton] at hS
        rcases hS with rfl | rfl | rfl
        · exact h0K hr
        · exact h1K hr
        · exact h2K hr
      have hKc : (K0.card : ℝ) = 0 := by rw [hKeq]; norm_num
      have hsumK : ∑ r ∈ K0, bundleVal w.val (init r) = 0 := by rw [hKeq]; rfl
      have hF012 : F.card = 0 ∨ F.card = 1 ∨ F.card = 2 := by
        have : K0.card = 0 := by rw [hKeq]; rfl
        omega
      rcases hF012 with hFc | hFc | hFc
      · rw [hKc, hsumK, hF_sum_0 hFc] at hmaster; linarith
      · obtain ⟨hm13, hFle⟩ := hF_sum_1 hFc
        have hp3 := w.pigeonhole_three (by omega) (by omega : 2 * 6 < m)
        rw [hKc, hsumK] at hmaster
        linarith
      · obtain ⟨hm14, hFle⟩ := hF_sum_2 hFc
        rw [hKc, hsumK] at hmaster
        rcases six_cell_14_case1 hm14 w with h1 | ⟨h2a, h2b⟩
        · linarith
        · have h34 : 1 < w.val ⟨3, by omega⟩ + w.val ⟨4, by omega⟩ := by linarith
          have h2c := h2b h34
          linarith
  -- Step 2: Construct B by moving any extra items (≥ 12) from Bm 3 and Bm 4 into Bm 0
  let extra3 : Finset (Fin m) := Bm 3 \ init 3
  let extra4 : Finset (Fin m) := Bm 4 \ init 4
  let B : Fin 5 → Finset (Fin m) := fun i =>
    if i = 0 then Bm 0 ∪ extra3 ∪ extra4
    else if i = 3 then init 3
    else if i = 4 then init 4
    else Bm i
  have hB0 : B 0 = Bm 0 ∪ extra3 ∪ extra4 := by dsimp only [B]; exact if_pos rfl
  have hB1 : B 1 = Bm 1 := by dsimp only [B]; rw [if_neg (by decide), if_neg (by decide), if_neg (by decide)]
  have hB2 : B 2 = Bm 2 := by dsimp only [B]; rw [if_neg (by decide), if_neg (by decide), if_neg (by decide)]
  have hB3 : B 3 = init 3 := by dsimp only [B]; rw [if_neg (by decide), if_pos rfl]
  have hB4 : B 4 = init 4 := by dsimp only [B]; rw [if_neg (by decide), if_neg (by decide), if_pos rfl]
  have hB0' : B ⟨0, by decide⟩ = Bm ⟨0, by decide⟩ ∪ extra3 ∪ extra4 := hB0
  have hB1' : B ⟨1, by decide⟩ = Bm ⟨1, by decide⟩ := hB1
  have hB2' : B ⟨2, by decide⟩ = Bm ⟨2, by decide⟩ := hB2
  have hB3' : B ⟨3, by decide⟩ = init ⟨3, by decide⟩ := hB3
  have hB4' : B ⟨4, by decide⟩ = init ⟨4, by decide⟩ := hB4
  have hpartBm := lptRun_isPartition hk5 w.val init 12 hm hdisj hcov
  have hinit_sub : ∀ r : Fin 5, init r ⊆ Bm r := fun r => by
    have hsub := lptRun_mono hk5 w.val init 12 12 m hm le_rfl r
    rw [lptRun_le_start hk5 w.val init 12 12 le_rfl hm] at hsub
    exact hsub
  have hextra_ge12 : ∀ g ∈ extra3 ∪ extra4, 12 ≤ g.val := by
    intro g hg
    by_contra hlt; push_neg at hlt
    rcases Finset.mem_union.mp hg with h3 | h4
    · have hmem : g ∈ Bm 3 ∩ Finset.univ.filter (fun x : Fin m => x.val < 12) :=
        Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp h3).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩⟩
      rw [lptRun_inter_lt_start hk5 w.val init 12 hm hdisj hcov 3] at hmem
      exact (Finset.mem_sdiff.mp h3).2 hmem
    · have hmem : g ∈ Bm 4 ∩ Finset.univ.filter (fun x : Fin m => x.val < 12) :=
        Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp h4).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩⟩
      rw [lptRun_inter_lt_start hk5 w.val init 12 hm hdisj hcov 4] at hmem
      exact (Finset.mem_sdiff.mp h4).2 hmem
  refine ⟨B, ?_, ?_, ?_, ?_⟩
  · -- IsPartition 5 B
    constructor
    · intro i j hij
      have hB_sub : ∀ k : Fin 5, k ≠ 0 → B k ⊆ Bm k := by
        intro k hk
        fin_cases k
        · exact absurd rfl hk
        · dsimp only; rw [hB1']
        · dsimp only; rw [hB2']
        · dsimp only; rw [hB3']; exact hinit_sub ⟨3, by decide⟩
        · dsimp only; rw [hB4']; exact hinit_sub ⟨4, by decide⟩
      have hdisj_0 : ∀ k : Fin 5, k ≠ 0 → Disjoint (B 0) (B k) := by
        intro k hk
        rw [hB0, Finset.disjoint_union_left, Finset.disjoint_union_left]
        refine ⟨⟨Disjoint.mono_right (hB_sub k hk) (hpartBm.1 0 k hk.symm), ?_⟩, ?_⟩
        · by_cases hk3 : k = 3
          · subst hk3
            rw [hB3]; exact disjoint_sdiff_self_left
          · exact Disjoint.mono Finset.sdiff_subset (hB_sub k hk) (hpartBm.1 3 k (Ne.symm hk3))
        · by_cases hk4 : k = 4
          · subst hk4
            rw [hB4]; exact disjoint_sdiff_self_left
          · exact Disjoint.mono Finset.sdiff_subset (hB_sub k hk) (hpartBm.1 4 k (Ne.symm hk4))
      by_cases hi0 : i = 0
      · subst hi0; exact hdisj_0 j hij.symm
      · by_cases hj0 : j = 0
        · subst hj0; exact (hdisj_0 i hi0).symm
        · exact Disjoint.mono (hB_sub i hi0) (hB_sub j hj0) (hpartBm.1 i j hij)
    · ext g
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
      have hg : g ∈ Finset.univ.biUnion Bm := by rw [hpartBm.2]; exact Finset.mem_univ g
      rcases Finset.mem_biUnion.mp hg with ⟨r, _, hgr⟩
      fin_cases r
      · exact ⟨0, by rw [hB0]; exact Finset.mem_union_left _ (Finset.mem_union_left _ hgr)⟩
      · exact ⟨1, by rw [hB1]; exact hgr⟩
      · exact ⟨2, by rw [hB2]; exact hgr⟩
      · by_cases hi : g ∈ init 3
        · exact ⟨3, by rw [hB3]; exact hi⟩
        · exact ⟨0, by rw [hB0]; exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hgr, hi⟩))⟩
      · by_cases hi : g ∈ init 4
        · exact ⟨4, by rw [hB4]; exact hi⟩
        · exact ⟨0, by rw [hB0]; exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hgr, hi⟩)⟩
  · -- ∀ i, 1 ≤ bundleVal w.val (B i)
    intro i
    fin_cases i
    · dsimp only; rw [hB0']
      calc (1 : ℝ) ≤ bundleVal w.val (Bm ⟨0, by decide⟩) := hall ⟨0, by decide⟩
        _ ≤ bundleVal w.val (Bm ⟨0, by decide⟩ ∪ extra3 ∪ extra4) :=
            Finset.sum_le_sum_of_subset_of_nonneg (fun x hx => Finset.mem_union_left _ (Finset.mem_union_left _ hx))
              (fun x _ _ => w.nonneg x)
    · dsimp only; rw [hB1']; exact hall ⟨1, by decide⟩
    · dsimp only; rw [hB2']; exact hall ⟨2, by decide⟩
    · dsimp only; rw [hB3']; exact hvals.2.2.2.1 ▸ hK2.1
    · dsimp only; rw [hB4']; exact hvals.2.2.2.2 ▸ hK2.2
  · -- ∀ i, B i ∩ H1 m = {i}
    intro i
    ext g
    simp only [Finset.mem_inter, H1, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    have hBm_H1 : ∀ r : Fin 5, g ∈ Bm r ∧ g.val < 5 → g ∈ init r := by
      intro r ⟨hgr, hglt⟩
      have hmem : g ∈ Bm r ∩ Finset.univ.filter (fun x : Fin m => x.val < 12) :=
        Finset.mem_inter.mpr ⟨hgr, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩⟩
      rw [lptRun_inter_lt_start hk5 w.val init 12 hm hdisj hcov r] at hmem
      exact hmem
    fin_cases i
    · constructor
      · rintro ⟨hgB, hglt⟩
        dsimp only at hgB; rw [hB0'] at hgB; simp only [Finset.mem_union] at hgB
        rcases hgB with (h0 | h3) | h4
        · have hi := hBm_H1 ⟨0, by decide⟩ ⟨h0, hglt⟩
          simp [init, init5_case1] at hi
          rcases hi with rfl | rfl
          · rfl
          · simp at hglt
        · have := hextra_ge12 g (Finset.mem_union_left _ h3); omega
        · have := hextra_ge12 g (Finset.mem_union_right _ h4); omega
      · rintro rfl
        refine ⟨?_, by simp⟩
        dsimp only; rw [hB0']
        exact Finset.mem_union_left _ (Finset.mem_union_left _ (hinit_sub ⟨0, by decide⟩ (by simp [init, init5_case1])))
    · constructor
      · rintro ⟨hgB, hglt⟩
        dsimp only at hgB; rw [hB1'] at hgB
        have hi := hBm_H1 ⟨1, by decide⟩ ⟨hgB, hglt⟩
        simp [init, init5_case1] at hi
        rcases hi with rfl | rfl
        · rfl
        · simp at hglt
      · rintro rfl
        refine ⟨?_, by simp⟩
        dsimp only; rw [hB1']
        exact hinit_sub ⟨1, by decide⟩ (by simp [init, init5_case1])
    · constructor
      · rintro ⟨hgB, hglt⟩
        dsimp only at hgB; rw [hB2'] at hgB
        have hi := hBm_H1 ⟨2, by decide⟩ ⟨hgB, hglt⟩
        simp [init, init5_case1] at hi
        rcases hi with rfl | rfl
        · rfl
        · simp at hglt
      · rintro rfl
        refine ⟨?_, by simp⟩
        dsimp only; rw [hB2']
        exact hinit_sub ⟨2, by decide⟩ (by simp [init, init5_case1])
    · constructor
      · rintro ⟨hgB, hglt⟩
        dsimp only at hgB; rw [hB3'] at hgB; simp [init, init5_case1] at hgB
        rcases hgB with rfl | rfl | rfl
        · rfl
        · simp at hglt
        · simp at hglt
      · rintro rfl
        exact ⟨by dsimp only; rw [hB3']; simp [init, init5_case1], by simp⟩
    · constructor
      · rintro ⟨hgB, hglt⟩
        dsimp only at hgB; rw [hB4'] at hgB; simp [init, init5_case1] at hgB
        rcases hgB with rfl | rfl | rfl
        · rfl
        · simp at hglt
        · simp at hglt
      · rintro rfl
        exact ⟨by dsimp only; rw [hB4']; simp [init, init5_case1], by simp⟩
  · -- ∀ i, HasFullPropR hm i (B i)
    intro i
    fin_cases i
    · left
      refine ⟨⟨7, by omega⟩, ?_, by simp, by simp⟩
      dsimp only; rw [hB0']
      exact Finset.mem_union_left _ (Finset.mem_union_left _ (hinit_sub ⟨0, by decide⟩ (by simp [init, init5_case1])))
    · left
      refine ⟨⟨6, by omega⟩, ?_, by simp, by simp⟩
      dsimp only; rw [hB1']
      exact hinit_sub ⟨1, by decide⟩ (by simp [init, init5_case1])
    · left
      refine ⟨⟨5, by omega⟩, ?_, by simp, by simp⟩
      dsimp only; rw [hB2']
      exact hinit_sub ⟨2, by decide⟩ (by simp [init, init5_case1])
    · right; left; dsimp only; rw [hB3']; simp [init, init5_case1]
    · right; right; dsimp only; rw [hB4']; simp [init, init5_case1]

/-! ## Case 2 Setup: `init5_case2 = {{0}, {1,8}, {2,7}, {3,6}, {4,5}}` -/

private def init5_case2 {m : ℕ} (hm : 9 ≤ m) : Fin 5 → Finset (Fin m)
  | ⟨0, _⟩ => {⟨0, by omega⟩}
  | ⟨1, _⟩ => {⟨1, by omega⟩, ⟨8, by omega⟩}
  | ⟨2, _⟩ => {⟨2, by omega⟩, ⟨7, by omega⟩}
  | ⟨3, _⟩ => {⟨3, by omega⟩, ⟨6, by omega⟩}
  | ⟨4, _⟩ => {⟨4, by omega⟩, ⟨5, by omega⟩}

private lemma init5_case2_disj {m : ℕ} (hm : 9 ≤ m) :
    ∀ i j : Fin 5, i ≠ j → Disjoint (init5_case2 hm i) (init5_case2 hm j) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [init5_case2, Finset.disjoint_left, Fin.ext_iff] <;> omega

private lemma init5_case2_cov {m : ℕ} (hm : 9 ≤ m) :
    Finset.univ.biUnion (init5_case2 hm) = Finset.univ.filter (fun g : Fin m => g.val < 9) := by
  ext g
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
  constructor
  · rintro ⟨i, hi⟩
    fin_cases i <;> simp only [init5_case2, Finset.mem_insert, Finset.mem_singleton] at hi
    · subst hi; simp
    · rcases hi with rfl | rfl <;> simp
    · rcases hi with rfl | rfl <;> simp
    · rcases hi with rfl | rfl <;> simp
    · rcases hi with rfl | rfl <;> simp
  · intro hg
    rcases g with ⟨v, hv⟩
    dsimp only at hg
    have hv9 : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5 ∨ v = 6 ∨ v = 7 ∨ v = 8 := by omega
    rcases hv9 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨⟨0, by decide⟩, by simp [init5_case2]⟩
    · exact ⟨⟨1, by decide⟩, by simp [init5_case2]⟩
    · exact ⟨⟨2, by decide⟩, by simp [init5_case2]⟩
    · exact ⟨⟨3, by decide⟩, by simp [init5_case2]⟩
    · exact ⟨⟨4, by decide⟩, by simp [init5_case2]⟩
    · exact ⟨⟨4, by decide⟩, by simp [init5_case2]⟩
    · exact ⟨⟨3, by decide⟩, by simp [init5_case2]⟩
    · exact ⟨⟨2, by decide⟩, by simp [init5_case2]⟩
    · exact ⟨⟨1, by decide⟩, by simp [init5_case2]⟩

private lemma init5_case2_val {m : ℕ} (hm : 9 ≤ m) (v : Fin m → ℝ) :
    bundleVal v (init5_case2 hm ⟨0, by decide⟩) = v ⟨0, by omega⟩ ∧
    bundleVal v (init5_case2 hm ⟨1, by decide⟩) = v ⟨1, by omega⟩ + v ⟨8, by omega⟩ ∧
    bundleVal v (init5_case2 hm ⟨2, by decide⟩) = v ⟨2, by omega⟩ + v ⟨7, by omega⟩ ∧
    bundleVal v (init5_case2 hm ⟨3, by decide⟩) = v ⟨3, by omega⟩ + v ⟨6, by omega⟩ ∧
    bundleVal v (init5_case2 hm ⟨4, by decide⟩) = v ⟨4, by omega⟩ + v ⟨5, by omega⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [bundleVal, init5_case2]
  · simp only [bundleVal, init5_case2]; rw [Finset.sum_pair (by intro h; simp [Fin.ext_iff] at h)]
  · simp only [bundleVal, init5_case2]; rw [Finset.sum_pair (by intro h; simp [Fin.ext_iff] at h)]
  · simp only [bundleVal, init5_case2]; rw [Finset.sum_pair (by intro h; simp [Fin.ext_iff] at h)]
  · simp only [bundleVal, init5_case2]; rw [Finset.sum_pair (by intro h; simp [Fin.ext_iff] at h)]

/-- Structural properties of `lptRun` on `init5_case2`: H1 intersection and `HasAlmostPropR`. -/
private lemma init5_case2_props {m : ℕ} (hm : 12 ≤ m) (w : UnitWitness m 6) :
    let B := lptRun (by decide : 0 < 5) w.val (init5_case2 (by omega)) 9 m le_rfl
    IsPartition 5 B ∧
    (∀ i : Fin 5, B i ∩ H1 m = {⟨i.val, by omega⟩}) ∧
    (∀ i : Fin 5, HasAlmostPropR hm ⟨i.val, by omega⟩ (B i)) := by
  have hk5 : (0 : ℕ) < 5 := by decide
  let init := init5_case2 (by omega : 9 ≤ m)
  have hdisj := init5_case2_disj (by omega : 9 ≤ m)
  have hcov := init5_case2_cov (by omega : 9 ≤ m)
  let B := lptRun hk5 w.val init 9 m le_rfl
  have hinit_sub : ∀ r : Fin 5, init r ⊆ B r := fun r => by
    have hsub := lptRun_mono hk5 w.val init 9 9 m (by omega) le_rfl r
    rw [lptRun_le_start hk5 w.val init 9 9 le_rfl (by omega)] at hsub
    exact hsub
  refine ⟨lptRun_isPartition hk5 w.val init 9 (by omega) hdisj hcov, ?_, ?_⟩
  · intro i
    ext g
    simp only [Finset.mem_inter, H1, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    have hBm_H1 : ∀ r : Fin 5, g ∈ B r ∧ g.val < 5 → g ∈ init r := by
      intro r ⟨hgr, hglt⟩
      have hmem : g ∈ B r ∩ Finset.univ.filter (fun x : Fin m => x.val < 9) :=
        Finset.mem_inter.mpr ⟨hgr, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩⟩
      rw [lptRun_inter_lt_start hk5 w.val init 9 (by omega) hdisj hcov r] at hmem
      exact hmem
    fin_cases i
    · constructor
      · rintro ⟨hgB, hglt⟩
        have hi := hBm_H1 ⟨0, by decide⟩ ⟨hgB, hglt⟩
        simp only [init, init5_case2, Finset.mem_singleton] at hi; exact hi
      · rintro rfl; exact ⟨hinit_sub ⟨0, by decide⟩ (by simp [init, init5_case2]), by simp⟩
    · constructor
      · rintro ⟨hgB, hglt⟩
        have hi := hBm_H1 ⟨1, by decide⟩ ⟨hgB, hglt⟩
        simp only [init, init5_case2, Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl
        · rfl
        · simp at hglt
      · rintro rfl; exact ⟨hinit_sub ⟨1, by decide⟩ (by simp [init, init5_case2]), by simp⟩
    · constructor
      · rintro ⟨hgB, hglt⟩
        have hi := hBm_H1 ⟨2, by decide⟩ ⟨hgB, hglt⟩
        simp only [init, init5_case2, Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl
        · rfl
        · simp at hglt
      · rintro rfl; exact ⟨hinit_sub ⟨2, by decide⟩ (by simp [init, init5_case2]), by simp⟩
    · constructor
      · rintro ⟨hgB, hglt⟩
        have hi := hBm_H1 ⟨3, by decide⟩ ⟨hgB, hglt⟩
        simp only [init, init5_case2, Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl
        · rfl
        · simp at hglt
      · rintro rfl; exact ⟨hinit_sub ⟨3, by decide⟩ (by simp [init, init5_case2]), by simp⟩
    · constructor
      · rintro ⟨hgB, hglt⟩
        have hi := hBm_H1 ⟨4, by decide⟩ ⟨hgB, hglt⟩
        simp only [init, init5_case2, Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl
        · rfl
        · simp at hglt
      · rintro rfl; exact ⟨hinit_sub ⟨4, by decide⟩ (by simp [init, init5_case2]), by simp⟩
  · intro i
    fin_cases i
    · right; rfl
    · left; left; exact ⟨⟨8, by omega⟩, hinit_sub ⟨1, by decide⟩ (by simp [init, init5_case2]), by simp, by simp⟩
    · left; left; exact ⟨⟨7, by omega⟩, hinit_sub ⟨2, by decide⟩ (by simp [init, init5_case2]), by simp, by simp⟩
    · left; left; exact ⟨⟨6, by omega⟩, hinit_sub ⟨3, by decide⟩ (by simp [init, init5_case2]), by simp, by simp⟩
    · left; left; exact ⟨⟨5, by omega⟩, hinit_sub ⟨4, by decide⟩ (by simp [init, init5_case2]), by simp, by simp⟩

/-! ## Case 2A: `IsS1 ∧ ¬IsK2` (`halfA_S1_not_K2`) -/

private lemma halfA_S1_t11_arith (v : Fin 15 → ℝ) (R T : ℝ)
    (hR : 0 < R) (hT : 0 ≤ T)
    (hnn : ∀ i : Fin 15, 0 ≤ v i)
    (hmono : ∀ i j : Fin 15, i ≤ j → v j ≤ v i)
    (hsum : v 0 + v 1 + v 2 + v 3 + v 4 + v 5 + v 6 + v 7 + v 8 + v 9 + v 10 + v 11 + v 12 + v 13 + v 14 + T = 6)
    (h5R : 1 + 5 * R + 4 * T ≤ v 11 + v 12 + v 13 + v 14)
    (hC1 : v 0 + v 14 ≤ 1)
    (h0_10 : v 0 + v 10 ≤ 1 - R - T)
    (hp1 : v 1 + v 8 ≤ 1 - R - T) (hp2 : v 2 + v 7 ≤ 1 - R - T)
    (hp3 : v 3 + v 6 ≤ 1 - R - T) (hp4 : v 4 + v 5 ≤ 1 - R - T)
    (hnotK2 : v 3 + v 10 + v 11 < 1 ∨ v 4 + v 8 + v 9 < 1)
    (hdich : v 2 + v 3 ≤ 1 ∨ v 3 + v 13 + v 14 ≤ 1)
    (hcases :
      ((1 - v 11 ≤ v 1 + v 8 ∧ 1 - v 11 ≤ v 2 + v 7 ∧ 1 - v 11 ≤ v 3 + v 6 ∧ 1 - v 11 ≤ v 4 + v 5) ∧
        v 0 + v 9 + v 10 ≤ 1 - R - T) ∨
      ((v 1 + v 8 + v 10 ≤ 1 - R - T ∧ 1 - v 11 ≤ v 2 + v 7 ∧ 1 - v 11 ≤ v 3 + v 6 ∧ 1 - v 11 ≤ v 4 + v 5) ∧
        v 0 + v 1 + v 8 + v 9 + v 10 ≤ 2 * (1 - R - T)) ∨
      ((1 - v 11 ≤ v 1 + v 8 ∧ v 2 + v 7 + v 10 ≤ 1 - R - T ∧ 1 - v 11 ≤ v 3 + v 6 ∧ 1 - v 11 ≤ v 4 + v 5) ∧
        v 0 + v 2 + v 7 + v 9 + v 10 ≤ 2 * (1 - R - T)) ∨
      ((1 - v 11 ≤ v 1 + v 8 ∧ 1 - v 11 ≤ v 2 + v 7 ∧ v 3 + v 6 + v 10 ≤ 1 - R - T ∧ 1 - v 11 ≤ v 4 + v 5) ∧
        v 0 + v 3 + v 6 + v 9 + v 10 ≤ 2 * (1 - R - T)) ∨
      ((1 - v 11 ≤ v 1 + v 8 ∧ 1 - v 11 ≤ v 2 + v 7 ∧ 1 - v 11 ≤ v 3 + v 6 ∧ v 4 + v 5 + v 10 ≤ 1 - R - T) ∧
        v 0 + v 4 + v 5 + v 9 + v 10 ≤ 2 * (1 - R - T))) : False := by
  have hm01 := hmono 0 1 (by decide); have hm12 := hmono 1 2 (by decide)
  have hm23 := hmono 2 3 (by decide); have hm34 := hmono 3 4 (by decide)
  have hm45 := hmono 4 5 (by decide); have hm56 := hmono 5 6 (by decide)
  have hm67 := hmono 6 7 (by decide); have hm78 := hmono 7 8 (by decide)
  have hm89 := hmono 8 9 (by decide); have hm910 := hmono 9 10 (by decide)
  have hm1011 := hmono 10 11 (by decide); have hm1112 := hmono 11 12 (by decide)
  have hm1213 := hmono 12 13 (by decide); have hm1314 := hmono 13 14 (by decide)
  have hnn14 := hnn 14
  rcases hnotK2 with hA | hB <;> rcases hdich with hD2 | hD3 <;>
    rcases hcases with ⟨⟨_, _, _, _⟩, _⟩ | ⟨⟨_, _, _, _⟩, _⟩ | ⟨⟨_, _, _, _⟩, _⟩ | ⟨⟨_, _, _, _⟩, _⟩ | ⟨⟨_, _, _, _⟩, _⟩ <;>
    linarith

private lemma halfA_S1_t12_arith (v : Fin 16 → ℝ) (R T : ℝ)
    (hR : 0 < R) (hT : 0 ≤ T)
    (hnn : ∀ i : Fin 16, 0 ≤ v i)
    (hmono : ∀ i j : Fin 16, i ≤ j → v j ≤ v i)
    (hsum : v 0 + v 1 + v 2 + v 3 + v 4 + v 5 + v 6 + v 7 + v 8 + v 9 + v 10 + v 11 + v 12 + v 13 + v 14 + v 15 + T = 6)
    (h5R : 1 + 5 * R + 4 * T ≤ v 12 + v 13 + v 14 + v 15)
    (hC1 : v 0 + v 15 ≤ 1)
    (h0_11 : v 0 + v 11 ≤ 1 - R - T)
    (hp1 : v 1 + v 8 ≤ 1 - R - T) (hp2 : v 2 + v 7 ≤ 1 - R - T)
    (hp3 : v 3 + v 6 ≤ 1 - R - T) (hp4 : v 4 + v 5 ≤ 1 - R - T)
    (hnotK2 : v 3 + v 10 + v 11 < 1 ∨ v 4 + v 8 + v 9 < 1)
    (hdich : v 1 + v 2 ≤ 1 ∨ v 2 + v 14 + v 15 ≤ 1)
    (b1 b2 b3 b4 : Bool)
    (hb1 : if b1 then v 1 + v 8 + v 11 ≤ 1 - R - T else 1 - v 12 ≤ v 1 + v 8)
    (hb2 : if b2 then v 2 + v 7 + v 11 ≤ 1 - R - T else 1 - v 12 ≤ v 2 + v 7)
    (hb3 : if b3 then v 3 + v 6 + v 11 ≤ 1 - R - T else 1 - v 12 ≤ v 3 + v 6)
    (hb4 : if b4 then v 4 + v 5 + v 11 ≤ 1 - R - T else 1 - v 12 ≤ v 4 + v 5)
    (hcard : (if b1 then (1 : ℕ) else 0) + (if b2 then 1 else 0) + (if b3 then 1 else 0) + (if b4 then 1 else 0) ≤ 2)
    (hsumS : v 0 + (if b1 then v 1 + v 8 else 0) + (if b2 then v 2 + v 7 else 0) +
        (if b3 then v 3 + v 6 else 0) + (if b4 then v 4 + v 5 else 0) + v 9 + v 10 + v 11 ≤
        (1 + (if b1 then (1 : ℝ) else 0) + (if b2 then 1 else 0) + (if b3 then 1 else 0) + (if b4 then 1 else 0)) * (1 - R - T)) :
    False := by
  have hm01 := hmono 0 1 (by decide); have hm12 := hmono 1 2 (by decide)
  have hm23 := hmono 2 3 (by decide); have hm34 := hmono 3 4 (by decide)
  have hm45 := hmono 4 5 (by decide); have hm56 := hmono 5 6 (by decide)
  have hm67 := hmono 6 7 (by decide); have hm78 := hmono 7 8 (by decide)
  have hm89 := hmono 8 9 (by decide); have hm910 := hmono 9 10 (by decide)
  have hm1011 := hmono 10 11 (by decide); have hm1112 := hmono 11 12 (by decide)
  have hm1213 := hmono 12 13 (by decide); have hm1314 := hmono 13 14 (by decide)
  have hm1415 := hmono 14 15 (by decide); have hnn15 := hnn 15
  cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;>
    simp only [Bool.false_eq_true, ↓reduceIte] at hb1 hb2 hb3 hb4 hcard hsumS
  all_goals first | omega | (rcases hnotK2 with hA | hB <;> rcases hdich with hD2 | hD3 <;> linarith)

private lemma halfA_S1_t13_arith (v : Fin 17 → ℝ) (R T : ℝ)
    (hR : 0 < R) (hT : 0 ≤ T)
    (hnn : ∀ i : Fin 17, 0 ≤ v i)
    (hmono : ∀ i j : Fin 17, i ≤ j → v j ≤ v i)
    (hsum : v 0 + v 1 + v 2 + v 3 + v 4 + v 5 + v 6 + v 7 + v 8 + v 9 + v 10 + v 11 + v 12 + v 13 + v 14 + v 15 + v 16 + T = 6)
    (h5R : 1 + 5 * R + 4 * T ≤ v 13 + v 14 + v 15 + v 16)
    (hC1 : v 0 + v 16 ≤ 1)
    (h0_12 : v 0 + v 12 ≤ 1 - R - T)
    (hp1 : v 1 + v 8 ≤ 1 - R - T) (hp2 : v 2 + v 7 ≤ 1 - R - T)
    (hp3 : v 3 + v 6 ≤ 1 - R - T) (hp4 : v 4 + v 5 ≤ 1 - R - T)
    (hnotK2 : v 3 + v 10 + v 11 < 1 ∨ v 4 + v 8 + v 9 < 1)
    (hdich : v 0 + v 1 ≤ 1 ∨ v 1 + v 15 + v 16 ≤ 1)
    (b1 b2 b3 b4 : Bool)
    (hb1 : if b1 then v 1 + v 8 + v 12 ≤ 1 - R - T else 1 - v 13 ≤ v 1 + v 8)
    (hb2 : if b2 then v 2 + v 7 + v 12 ≤ 1 - R - T else 1 - v 13 ≤ v 2 + v 7)
    (hb3 : if b3 then v 3 + v 6 + v 12 ≤ 1 - R - T else 1 - v 13 ≤ v 3 + v 6)
    (hb4 : if b4 then v 4 + v 5 + v 12 ≤ 1 - R - T else 1 - v 13 ≤ v 4 + v 5)
    (hcard : (if b1 then (1 : ℕ) else 0) + (if b2 then 1 else 0) + (if b3 then 1 else 0) + (if b4 then 1 else 0) ≤ 3)
    (hsumS : v 0 + (if b1 then v 1 + v 8 else 0) + (if b2 then v 2 + v 7 else 0) +
        (if b3 then v 3 + v 6 else 0) + (if b4 then v 4 + v 5 else 0) + v 9 + v 10 + v 11 + v 12 ≤
        (1 + (if b1 then (1 : ℝ) else 0) + (if b2 then 1 else 0) + (if b3 then 1 else 0) + (if b4 then 1 else 0)) * (1 - R - T)) :
    False := by
  have hm01 := hmono 0 1 (by decide); have hm12 := hmono 1 2 (by decide)
  have hm23 := hmono 2 3 (by decide); have hm34 := hmono 3 4 (by decide)
  have hm45 := hmono 4 5 (by decide); have hm56 := hmono 5 6 (by decide)
  have hm67 := hmono 6 7 (by decide); have hm78 := hmono 7 8 (by decide)
  have hm89 := hmono 8 9 (by decide); have hm910 := hmono 9 10 (by decide)
  have hm1011 := hmono 10 11 (by decide); have hm1112 := hmono 11 12 (by decide)
  have hm1213 := hmono 12 13 (by decide); have hm1314 := hmono 13 14 (by decide)
  have hm1415 := hmono 14 15 (by decide); have hm1516 := hmono 15 16 (by decide)
  have hnn16 := hnn 16
  cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;>
    simp only [Bool.false_eq_true, ↓reduceIte] at hb1 hb2 hb3 hb4 hcard hsumS
  all_goals first | omega | (rcases hnotK2 with hA | hB <;> rcases hdich with hD2 | hD3 <;> linarith)

private lemma halfA_S1_t14_arith (v : Fin 18 → ℝ) (R T : ℝ)
    (hR : 0 < R) (hT : 0 ≤ T)
    (hnn : ∀ i : Fin 18, 0 ≤ v i)
    (hmono : ∀ i j : Fin 18, i ≤ j → v j ≤ v i)
    (hsum : v 0 + v 1 + v 2 + v 3 + v 4 + v 5 + v 6 + v 7 + v 8 + v 9 + v 10 + v 11 + v 12 + v 13 + v 14 + v 15 + v 16 + v 17 + T = 6)
    (h5R : 1 + 5 * R + 4 * T ≤ v 14 + v 15 + v 16 + v 17)
    (hC1 : v 0 + v 17 ≤ 1)
    (h0_13 : v 0 + v 13 ≤ 1 - R - T)
    (hp1 : v 1 + v 8 ≤ 1 - R - T) (hp2 : v 2 + v 7 ≤ 1 - R - T)
    (hp3 : v 3 + v 6 ≤ 1 - R - T) (hp4 : v 4 + v 5 ≤ 1 - R - T)
    (hnotK2 : v 3 + v 10 + v 11 < 1 ∨ v 4 + v 8 + v 9 < 1)
    (hdich : v 0 + v 16 + v 17 ≤ 1)
    (b1 b2 b3 b4 : Bool)
    (hb1 : if b1 then v 1 + v 8 + v 13 ≤ 1 - R - T else 1 - v 14 ≤ v 1 + v 8)
    (hb2 : if b2 then v 2 + v 7 + v 13 ≤ 1 - R - T else 1 - v 14 ≤ v 2 + v 7)
    (hb3 : if b3 then v 3 + v 6 + v 13 ≤ 1 - R - T else 1 - v 14 ≤ v 3 + v 6)
    (hb4 : if b4 then v 4 + v 5 + v 13 ≤ 1 - R - T else 1 - v 14 ≤ v 4 + v 5)
    (hsumS : v 0 + (if b1 then v 1 + v 8 else 0) + (if b2 then v 2 + v 7 else 0) +
        (if b3 then v 3 + v 6 else 0) + (if b4 then v 4 + v 5 else 0) + v 9 + v 10 + v 11 + v 12 + v 13 ≤
        (1 + (if b1 then (1 : ℝ) else 0) + (if b2 then 1 else 0) + (if b3 then 1 else 0) + (if b4 then 1 else 0)) * (1 - R - T))
    (hall4 : b1 = true → b2 = true → b3 = true → b4 = true →
      v 1 + v 8 + v 10 ≤ 1 - R - T ∨ v 2 + v 7 + v 10 ≤ 1 - R - T ∨
      v 3 + v 6 + v 10 ≤ 1 - R - T ∨ v 4 + v 5 + v 10 ≤ 1 - R - T) :
    False := by
  have hm01 := hmono 0 1 (by decide); have hm12 := hmono 1 2 (by decide)
  have hm23 := hmono 2 3 (by decide); have hm34 := hmono 3 4 (by decide)
  have hm45 := hmono 4 5 (by decide); have hm56 := hmono 5 6 (by decide)
  have hm67 := hmono 6 7 (by decide); have hm78 := hmono 7 8 (by decide)
  have hm89 := hmono 8 9 (by decide); have hm910 := hmono 9 10 (by decide)
  have hm1011 := hmono 10 11 (by decide); have hm1112 := hmono 11 12 (by decide)
  have hm1213 := hmono 12 13 (by decide); have hm1314 := hmono 13 14 (by decide)
  have hm1415 := hmono 14 15 (by decide); have hm1516 := hmono 15 16 (by decide)
  have hm1617 := hmono 16 17 (by decide); have hnn17 := hnn 17
  cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;>
    simp only [Bool.false_eq_true, ↓reduceIte] at hb1 hb2 hb3 hb4 hsumS
  all_goals first
    | (rcases hnotK2 with hA | hB <;> linarith)
    | (have hk10 := hall4 rfl rfl rfl rfl
       rcases hnotK2 with hA | hB <;> rcases hk10 with h1 | h2 | h3 | h4 <;> linarith)

set_option maxHeartbeats 800000 in
theorem halfA_S1_not_K2 {m : ℕ} (hm : 12 ≤ m) (w : UnitWitness m 6)
    (hR1 : w.val ⟨0, by omega⟩ < 1)
    (hR2 : w.val ⟨5, by omega⟩ + w.val ⟨6, by omega⟩ < 1)
    (hS1 : IsS1 hm w) (hnotK2 : ¬ IsK2 hm w) :
    ∃ B : Fin 5 → Finset (Fin m),
      IsPartition 5 B ∧
      (∀ i : Fin 5, 1 ≤ bundleVal w.val (B i)) ∧
      (∀ i : Fin 5, B i ∩ H1 m = {⟨i.val, by omega⟩}) ∧
      (∀ i : Fin 5, HasAlmostPropR hm ⟨i.val, by omega⟩ (B i)) := by
  have hk5 : (0 : ℕ) < 5 := by decide
  let init := init5_case2 (by omega : 9 ≤ m)
  have hdisj := init5_case2_disj (by omega : 9 ≤ m)
  have hcov := init5_case2_cov (by omega : 9 ≤ m)
  have hvals := init5_case2_val (by omega : 9 ≤ m) w.val
  let Bm := lptRun hk5 w.val init 9 m le_rfl
  obtain ⟨hpart, hH1, hPropR⟩ := init5_case2_props hm w
  refine ⟨Bm, hpart, ?_, hH1, hPropR⟩
  by_contra hnot
  push_neg at hnot
  obtain ⟨u, hu⟩ := hnot
  have hanti : ∀ (a b : ℕ) (ha : a < m) (hb : b < m), a ≤ b → w.val ⟨b, hb⟩ ≤ w.val ⟨a, ha⟩ :=
    fun a b ha hb hab => w.antitone (Fin.mk_le_mk.mpr hab)
  have hnn : ∀ (a : ℕ) (ha : a < m), 0 ≤ w.val ⟨a, ha⟩ := fun a ha => w.nonneg ⟨a, ha⟩
  -- Every init bundle has value < 1 (by R1 and S1)
  have hinit_lt1 : ∀ r : Fin 5, bundleVal w.val (init r) < 1 := by
    intro r
    fin_cases r
    · rw [hvals.1]; exact hR1
    · rw [hvals.2.1]; exact hS1.1
    · rw [hvals.2.2.1]; exact hS1.2.1
    · rw [hvals.2.2.2.1]; exact hS1.2.2.1
    · rw [hvals.2.2.2.2]; exact hS1.2.2.2
  -- ¬IsK2 gives Mode A (v3 + v10 + v11 < 1) or Mode B (v4 + v8 + v9 < 1)
  have hmode : w.val ⟨3, by omega⟩ + w.val ⟨10, by omega⟩ + w.val ⟨11, by omega⟩ < 1 ∨
      w.val ⟨4, by omega⟩ + w.val ⟨8, by omega⟩ + w.val ⟨9, by omega⟩ < 1 := by
    unfold IsK2 at hnotK2; push_neg at hnotK2
    by_cases hA : w.val ⟨3, by omega⟩ + w.val ⟨10, by omega⟩ + w.val ⟨11, by omega⟩ < 1
    · exact Or.inl hA
    · push_neg at hA; exact Or.inr (hnotK2 hA)
  have h91011 : w.val ⟨9, by omega⟩ + w.val ⟨10, by omega⟩ + w.val ⟨11, by omega⟩ < 1 := by
    have h93 := hanti 3 9 (by omega) (by omega) (by omega)
    have h94 := hanti 4 9 (by omega) (by omega) (by omega)
    have h108 := hanti 8 10 (by omega) (by omega) (by omega)
    have h119 := hanti 9 11 (by omega) (by omega) (by omega)
    rcases hmode with hA | hB <;> linarith
  -- Let F = {r : Fin 5 | 1 ≤ bundleVal w.val (Bm r)}
  let F : Finset (Fin 5) := Finset.univ.filter (fun r => 1 ≤ bundleVal w.val (Bm r))
  have hu_not_F : u ∉ F := by simp [F, not_le.mpr hu]
  have hF_le4 : F.card ≤ 4 := by
    have hsub : F ⊆ Finset.univ.erase u := fun r hr =>
      Finset.mem_erase.mpr ⟨fun h => hu_not_F (h ▸ hr), Finset.mem_univ r⟩
    have := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_fin] at this
    exact this
  obtain ⟨trig, htrig_range, htrig_inj, htrig_lt, htrig_spec⟩ :=
    lptRun_triggers_bound hk5 w.val w.nonneg init 9 (by omega) u hu F
      (fun r _ => hinit_lt1 r)
      (fun r hr => (Finset.mem_filter.mp hr).2)
  have htot := lptRun_sum_eq_six hk5 w init 9 (by omega) hdisj hcov
  -- Define R = 1 - bundleVal w.val (Bm u) > 0
  let R : ℝ := 1 - bundleVal w.val (Bm u)
  have hR_pos : 0 < R := by linarith
  -- If F.card ≤ 3: ∑_{r ∈ F} (1 + v(trig r)) + (5 - |F|) * 1 > 6 => 1 < ∑_{r ∈ F} v(trig r) ≤ v9 + v10 + v11 < 1!
  by_cases hF4 : F.card = 4
  swap
  · -- F.card ≤ 3
    have hsum_F : ∑ r ∈ F, bundleVal w.val (Bm r) ≤
        (F.card : ℝ) + ∑ r ∈ F, if h : trig r < m then w.val ⟨trig r, h⟩ else 0 := by
      calc ∑ r ∈ F, bundleVal w.val (Bm r)
          ≤ ∑ r ∈ F, (1 + if h : trig r < m then w.val ⟨trig r, h⟩ else 0) :=
            Finset.sum_le_sum (fun r hr => by
              have hlt := (htrig_range r hr).2; rw [dif_pos hlt]; exact le_of_lt (htrig_lt r hr hlt))
        _ = (F.card : ℝ) + ∑ r ∈ F, if h : trig r < m then w.val ⟨trig r, h⟩ else 0 := by
            rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hsum_compl : ∑ r ∈ Finset.univ \ F, bundleVal w.val (Bm r) <
        ((Finset.univ \ F).card : ℝ) := by
      have hne : (Finset.univ \ F).Nonempty := ⟨u, Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, hu_not_F⟩⟩
      calc ∑ r ∈ Finset.univ \ F, bundleVal w.val (Bm r)
          < ∑ _r ∈ Finset.univ \ F, (1 : ℝ) :=
            Finset.sum_lt_sum_of_nonempty hne (fun r hr => by
              have hnotF := (Finset.mem_sdiff.mp hr).2
              simp only [F, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnotF
              exact hnotF)
        _ = ((Finset.univ \ F).card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    have hsplit : ∑ r : Fin 5, bundleVal w.val (Bm r) =
        (∑ r ∈ F, bundleVal w.val (Bm r)) + ∑ r ∈ Finset.univ \ F, bundleVal w.val (Bm r) := by
      rw [← Finset.sum_union Finset.disjoint_sdiff]
      congr 1; ext r; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and]; tauto
    have hcard_sum : (F.card : ℝ) + ((Finset.univ \ F).card : ℝ) = 5 := by
      have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ F)
      rw [Finset.card_fin] at h
      have h' : F.card + (Finset.univ \ F).card = 5 := by omega
      exact_mod_cast h'
    have h1lt : 1 < ∑ r ∈ F, if h : trig r < m then w.val ⟨trig r, h⟩ else 0 := by linarith
    -- Bound the trigger sum by v9 + v10 + v11 (since F.card ≤ 3 and distinct triggers ≥ 9)
    have hF0123 : F.card = 0 ∨ F.card = 1 ∨ F.card = 2 ∨ F.card = 3 := by omega
    rcases hF0123 with h0 | h1 | h2 | h3
    · rw [Finset.card_eq_zero.mp h0, Finset.sum_empty] at h1lt; linarith
    · obtain ⟨r1, hFeq⟩ := Finset.card_eq_one.mp h1
      have hr1 := htrig_range r1 (hFeq.symm ▸ Finset.mem_singleton_self r1)
      rw [hFeq] at h1lt
      simp only [Finset.sum_singleton, dif_pos hr1.2] at h1lt
      have := hanti 9 (trig r1) (by omega) hr1.2 hr1.1
      linarith [hnn 10 (by omega), hnn 11 (by omega)]
    · obtain ⟨r1, r2, hne, hFeq⟩ := Finset.card_eq_two.mp h2
      have hr1 := htrig_range r1 (hFeq.symm ▸ Finset.mem_insert_self _ _)
      have hr2 := htrig_range r2 (hFeq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      have htn : trig r1 ≠ trig r2 := fun h => hne (htrig_inj (hFeq.symm ▸ Finset.mem_insert_self _ _)
        (hFeq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) h)
      rw [hFeq, Finset.sum_pair hne, dif_pos hr1.2, dif_pos hr2.2] at h1lt
      rcases lt_or_gt_of_ne htn with hlt | hlt
      · have := hanti 9 (trig r1) (by omega) hr1.2 hr1.1
        have := hanti 10 (trig r2) (by omega) hr2.2 (by omega)
        linarith [hnn 11 (by omega)]
      · have := hanti 9 (trig r2) (by omega) hr2.2 hr2.1
        have := hanti 10 (trig r1) (by omega) hr1.2 (by omega)
        linarith [hnn 11 (by omega)]
    · let T := F.image trig
      have hTcard : T.card = 3 := by rw [Finset.card_image_of_injOn htrig_inj, h3]
      obtain ⟨t1, t2, t3, ht12, ht23, hTeq⟩ := finset_card_eq_three_lt hTcard
      have hT_sub : ∀ t ∈ T, 9 ≤ t ∧ t < m := by
        intro t ht; obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp ht; exact htrig_range r hr
      have ht1 := hT_sub t1 (by rw [hTeq]; simp)
      have ht2 := hT_sub t2 (by rw [hTeq]; simp)
      have ht3 := hT_sub t3 (by rw [hTeq]; simp)
      have hsum_eq : (∑ r ∈ F, if h : trig r < m then w.val ⟨trig r, h⟩ else 0) =
          w.val ⟨t1, ht1.2⟩ + w.val ⟨t2, ht2.2⟩ + w.val ⟨t3, ht3.2⟩ := by
        have h1 : (∑ r ∈ F, if h : trig r < m then w.val ⟨trig r, h⟩ else 0) =
            ∑ t ∈ T, if h : t < m then w.val ⟨t, h⟩ else 0 := by
          symm; exact Finset.sum_image (fun a ha b hb hab => htrig_inj ha hb hab)
        rw [h1, hTeq, Finset.sum_insert (by simp; omega), Finset.sum_pair (by omega),
          dif_pos ht1.2, dif_pos ht2.2, dif_pos ht3.2]; ring
      rw [hsum_eq] at h1lt
      have := hanti 9 t1 (by omega) ht1.2 ht1.1
      have := hanti 10 t2 (by omega) ht2.2 (by omega)
      have := hanti 11 t3 (by omega) ht3.2 (by omega)
      linarith
  -- Now F.card = 4: u is the UNIQUE unfinished bundle!
  have hFeq : F = Finset.univ.erase u := by
    apply Finset.eq_of_subset_of_card_le
    · intro r hr; exact Finset.mem_erase.mpr ⟨fun h => hu_not_F (h ▸ hr), Finset.mem_univ r⟩
    · rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_fin, hF4]
  let T := F.image trig
  have hTcard : T.card = 4 := by rw [Finset.card_image_of_injOn htrig_inj, hF4]
  obtain ⟨t1, t2, t3, t4, ht12, ht23, ht34, hTeq⟩ := finset_card_eq_four_lt hTcard
  have hT_sub : ∀ t ∈ T, 9 ≤ t ∧ t < m := by
    intro t ht; obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp ht; exact htrig_range r hr
  have ht1 := hT_sub t1 (by rw [hTeq]; simp)
  have ht2 := hT_sub t2 (by rw [hTeq]; simp)
  have ht3 := hT_sub t3 (by rw [hTeq]; simp)
  have ht4 := hT_sub t4 (by rw [hTeq]; simp)
  -- Recover the 4 bundles r1, r2, r3, r4 corresponding to t1, t2, t3, t4
  have hex_r : ∀ t ∈ T, ∃ r ∈ F, trig r = t := fun t ht => Finset.mem_image.mp ht
  obtain ⟨r1, hr1F, hr1t⟩ := hex_r t1 (by rw [hTeq]; simp)
  obtain ⟨r2, hr2F, hr2t⟩ := hex_r t2 (by rw [hTeq]; simp)
  obtain ⟨r3, hr3F, hr3t⟩ := hex_r t3 (by rw [hTeq]; simp)
  obtain ⟨r4, hr4F, hr4t⟩ := hex_r t4 (by rw [hTeq]; simp)
  -- For each r ∈ F, B_{trig r} r ≤ B_{trig r} u ≤ B_m u = 1 - R, so B_m r ≤ 1 - R + v(trig r)
  have hBm_le_R : ∀ r ∈ F, ∀ (hr : trig r < m),
      bundleVal w.val (Bm r) ≤ (1 - R) + w.val ⟨trig r, hr⟩ := by
    intro r hr htr
    obtain ⟨hch, _, _, hfin⟩ := htrig_spec r hr htr
    have hmin : bundleVal w.val (lptRun hk5 w.val init 9 (trig r) (Nat.le_of_lt htr) r) ≤
        bundleVal w.val (lptRun hk5 w.val init 9 (trig r) (Nat.le_of_lt htr) u) := by
      have hu_tr : bundleVal w.val (lptRun hk5 w.val init 9 (trig r) (Nat.le_of_lt htr) u) < 1 :=
        lt_of_le_of_lt (lptRun_val_mono hk5 w.val w.nonneg init 9 (trig r) m (Nat.le_of_lt htr) le_rfl u) hu
      have := (lptChoice_spec hk5 w.val w.nonneg init 9 (trig r) htr u hu).2 u hu_tr
      rwa [hch] at this
    have hu_mono : bundleVal w.val (lptRun hk5 w.val init 9 (trig r) (Nat.le_of_lt htr) u) ≤
        bundleVal w.val (Bm u) :=
      lptRun_val_mono hk5 w.val w.nonneg init 9 (trig r) m (Nat.le_of_lt htr) le_rfl u
    have hstep : bundleVal w.val (lptRun hk5 w.val init 9 (trig r + 1) htr r) =
        bundleVal w.val (lptRun hk5 w.val init 9 (trig r) (Nat.le_of_lt htr) r) + w.val ⟨trig r, htr⟩ := by
      rw [lptRun_succ_ge hk5 w.val init 9 (trig r) (htrig_range r hr).1 htr, hch, Function.update_self]
      unfold bundleVal
      have hnotmem : (⟨trig r, htr⟩ : Fin m) ∉ lptRun hk5 w.val init 9 (trig r) (Nat.le_of_lt htr) r := by
        intro hmem
        have := lptRun_mem_lt hk5 w.val init 9 (by omega) hdisj hcov (trig r) (htrig_range r hr).1
          (Nat.le_of_lt htr) r ⟨trig r, htr⟩ hmem
        dsimp at this; omega
      rw [Finset.sum_insert hnotmem]; ring
    change bundleVal w.val (Bm r) ≤ (1 - R) + w.val ⟨trig r, htr⟩
    have hfin' : Bm r = lptRun hk5 w.val init 9 (trig r + 1) htr r := hfin
    rw [hfin', hstep]
    dsimp only [R]; linarith
  -- Sum bound: 6 = B_m u + ∑_{r ∈ F} B_m r ≤ (1 - R) + 4*(1 - R) + (v(t1)+v(t2)+v(t3)+v(t4))
  -- => 1 + 5*R ≤ v(t1) + v(t2) + v(t3) + v(t4)
  have h5R : 1 + 5 * R ≤ w.val ⟨t1, ht1.2⟩ + w.val ⟨t2, ht2.2⟩ + w.val ⟨t3, ht3.2⟩ + w.val ⟨t4, ht4.2⟩ := by
    have hsplit : ∑ r : Fin 5, bundleVal w.val (Bm r) =
        bundleVal w.val (Bm u) + ∑ r ∈ F, bundleVal w.val (Bm r) := by
      rw [hFeq]; exact (Finset.add_sum_erase Finset.univ (fun r => bundleVal w.val (Bm r)) (Finset.mem_univ u)).symm
    have hsumF : ∑ r ∈ F, bundleVal w.val (Bm r) ≤
        4 * (1 - R) + (w.val ⟨t1, ht1.2⟩ + w.val ⟨t2, ht2.2⟩ + w.val ⟨t3, ht3.2⟩ + w.val ⟨t4, ht4.2⟩) := by
      have h1 : ∑ r ∈ F, bundleVal w.val (Bm r) ≤
          ∑ r ∈ F, ((1 - R) + if h : trig r < m then w.val ⟨trig r, h⟩ else 0) :=
        Finset.sum_le_sum (fun r hr => by
          have hlt := (htrig_range r hr).2; rw [dif_pos hlt]; exact hBm_le_R r hr hlt)
      have h2 : ∑ r ∈ F, ((1 - R) + if h : trig r < m then w.val ⟨trig r, h⟩ else 0) =
          (F.card : ℝ) * (1 - R) + ∑ t ∈ T, if h : t < m then w.val ⟨t, h⟩ else 0 := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
        congr 1; symm; exact Finset.sum_image (fun a ha b hb hab => htrig_inj ha hb hab)
      have h3 : ∑ t ∈ T, (if h : t < m then w.val ⟨t, h⟩ else 0) =
          w.val ⟨t1, ht1.2⟩ + w.val ⟨t2, ht2.2⟩ + w.val ⟨t3, ht3.2⟩ + w.val ⟨t4, ht4.2⟩ := by
        rw [hTeq, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
          Finset.sum_pair (by omega), dif_pos ht1.2, dif_pos ht2.2, dif_pos ht3.2, dif_pos ht4.2]; ring
      rw [hF4] at h2; push_cast at h2; linarith
    dsimp only [R] at *; linarith
  -- LPT-C1 at n = t4 + 1: every r ≠ u is in F, hence trig r ≤ t4, so frozen by t4 + 1!
  have hC1 : w.val ⟨0, by omega⟩ + w.val ⟨t4, ht4.2⟩ ≤ 1 := by
    have hfr : ∀ r : Fin 5, r ≠ u →
        lptRun hk5 w.val init 9 m le_rfl r = lptRun hk5 w.val init 9 (t4 + 1) ht4.2 r := by
      intro r hru
      have hrF : r ∈ F := by rw [hFeq]; exact Finset.mem_erase.mpr ⟨hru, Finset.mem_univ r⟩
      have htr := htrig_range r hrF
      have htr_le : trig r ≤ t4 := by
        have hmemT : trig r ∈ T := Finset.mem_image_of_mem trig hrF
        rw [hTeq] at hmemT
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmemT
        rcases hmemT with h | h | h | h <;> omega
      have hfin := (htrig_spec r hrF htr.2).2.2.2
      have hsub1 := lptRun_mono hk5 w.val init 9 (trig r + 1) (t4 + 1) (by omega) ht4.2 r
      have hsub2 := lptRun_mono hk5 w.val init 9 (t4 + 1) m ht4.2 le_rfl r
      exact Finset.Subset.antisymm (hfin ▸ hsub1) hsub2
    have h0tr : ⟨0, hk5⟩ ≠ u → ∃ (t0 : ℕ) (ht0 : t0 < m), 9 ≤ t0 ∧ t0 < t4 + 1 ∧
        lptChoice hk5 w.val init 9 t0 ht0 = ⟨0, hk5⟩ := by
      intro h0ne
      have h0F : ⟨0, hk5⟩ ∈ F := by rw [hFeq]; exact Finset.mem_erase.mpr ⟨h0ne, Finset.mem_univ _⟩
      have ht0 := htrig_range ⟨0, hk5⟩ h0F
      have ht0_le : trig ⟨0, hk5⟩ ≤ t4 := by
        have hmemT : trig ⟨0, hk5⟩ ∈ T := Finset.mem_image_of_mem trig h0F
        rw [hTeq] at hmemT; simp only [Finset.mem_insert, Finset.mem_singleton] at hmemT
        rcases hmemT with h | h | h | h <;> omega
      exact ⟨trig ⟨0, hk5⟩, ht0.2, ht0.1, by omega, (htrig_spec ⟨0, hk5⟩ h0F ht0.2).1⟩
    have h := lptRun_C1_bound hk5 w init 9 (by omega) hdisj hcov
      (fun _ => by simp [init, init5_case2]) u hu (t4 + 1) (by omega) (by omega) ht4.2 hfr h0tr
    simpa using h
  -- Extract Mode A or Mode B from ¬IsK2, and deduce v9 + v10 + v11 < 1
  have hnotK2_ab : w.val ⟨3, by omega⟩ + w.val ⟨10, by omega⟩ + w.val ⟨11, by omega⟩ < 1 ∨
      w.val ⟨4, by omega⟩ + w.val ⟨8, by omega⟩ + w.val ⟨9, by omega⟩ < 1 := by
    unfold IsK2 at hnotK2; push_neg at hnotK2
    by_cases h1 : w.val ⟨3, by omega⟩ + w.val ⟨10, by omega⟩ + w.val ⟨11, by omega⟩ < 1
    · exact Or.inl h1
    · exact Or.inr (hnotK2 (by linarith))
  have hv91011 : w.val ⟨9, by omega⟩ + w.val ⟨10, by omega⟩ + w.val ⟨11, by omega⟩ < 1 := by
    rcases hnotK2_ab with hA | hB
    · have := hanti 3 9 (by omega) (by omega) (by omega); linarith
    · have h1 := hanti 4 9 (by omega) (by omega) (by omega)
      have h2 := hanti 8 10 (by omega) (by omega) (by omega)
      have h3 := hanti 9 11 (by omega) (by omega) (by omega); linarith
  -- Step 1: Contiguous triggers (t2 = t1 + 1, t3 = t1 + 2, t4 = t1 + 3)
  have hcontig : t2 = t1 + 1 ∧ t3 = t1 + 2 ∧ t4 = t1 + 3 := by
    by_contra hnot_c
    have hex_gap : ∃ j : ℕ, t1 < j ∧ j < t4 ∧ j ≠ t2 ∧ j ≠ t3 := by
      by_cases h1 : t1 + 1 < t2
      · exact ⟨t1 + 1, by omega, by omega, by omega, by omega⟩
      · by_cases h2 : t2 + 1 < t3
        · exact ⟨t2 + 1, by omega, by omega, by omega, by omega⟩
        · exact ⟨t3 + 1, by omega, by omega, by omega, by omega⟩
    obtain ⟨j, hj1, hj4, hj2, hj3⟩ := hex_gap
    have hj_lt : j < m := by omega
    let a := lptChoice hk5 w.val init 9 j hj_lt
    have ha_lt1_j : bundleVal w.val (lptRun hk5 w.val init 9 j (Nat.le_of_lt hj_lt) a) < 1 :=
      (lptChoice_spec hk5 w.val w.nonneg init 9 j hj_lt u hu).1
    have ha_after_lt1 : bundleVal w.val (lptRun hk5 w.val init 9 (j + 1) hj_lt a) < 1 := by
      by_contra hge; push_neg at hge
      have haF : a ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ a,
        hge.trans (lptRun_val_mono hk5 w.val w.nonneg init 9 (j + 1) m hj_lt le_rfl a)⟩
      have hta_eq : trig a = j := by
        have hta := htrig_range a haF
        have hspec := htrig_spec a haF hta.2
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hge1 := hspec.2.2.1.trans
            (lptRun_val_mono hk5 w.val w.nonneg init 9 (trig a + 1) j hlt (Nat.le_of_lt hj_lt) a)
          linarith
        · have hle1 := hge.trans
            (lptRun_val_mono hk5 w.val w.nonneg init 9 (j + 1) (trig a) hgt (Nat.le_of_lt hta.2) a)
          linarith [hspec.2.1]
      have hmemT : trig a ∈ T := Finset.mem_image_of_mem trig haF
      rw [hTeq] at hmemT; simp only [Finset.mem_insert, Finset.mem_singleton] at hmemT
      rcases hmemT with h | h | h | h <;> omega
    have hj_not_in : (⟨j, hj_lt⟩ : Fin m) ∉ lptRun hk5 w.val init 9 j (Nat.le_of_lt hj_lt) a := by
      intro hmem
      have := lptRun_mem_lt hk5 w.val init 9 (by omega) hdisj hcov j (by omega) (Nat.le_of_lt hj_lt) a ⟨j, hj_lt⟩ hmem
      dsimp at this; omega
    have ha_step_lt1 : bundleVal w.val (lptRun hk5 w.val init 9 j (Nat.le_of_lt hj_lt) a) + w.val ⟨j, hj_lt⟩ < 1 := by
      rw [lptRun_succ_ge hk5 w.val init 9 j (by omega) hj_lt, Function.update_self] at ha_after_lt1
      unfold bundleVal at ha_after_lt1 ⊢; rw [Finset.sum_insert hj_not_in] at ha_after_lt1; linarith
    have ha_at_t1 : bundleVal w.val (lptRun hk5 w.val init 9 t1 (Nat.le_of_lt ht1.2) a) < 1 :=
      lt_of_le_of_lt (lptRun_val_mono hk5 w.val w.nonneg init 9 t1 j (Nat.le_of_lt hj1) (Nat.le_of_lt hj_lt) a) ha_lt1_j
    have hr1_le_a : bundleVal w.val (lptRun hk5 w.val init 9 t1 (Nat.le_of_lt ht1.2) r1) ≤
        bundleVal w.val (lptRun hk5 w.val init 9 j (Nat.le_of_lt hj_lt) a) := by
      have h1 := (lptChoice_spec hk5 w.val w.nonneg init 9 t1 ht1.2 u hu).2 a ha_at_t1
      have hch1 : lptChoice hk5 w.val init 9 t1 ht1.2 = r1 :=
        (lptChoice_congr hk5 w.val init 9 ht1.2 (hr1t ▸ ht1.2) hr1t.symm).trans (htrig_spec r1 hr1F (hr1t ▸ ht1.2)).1
      rw [hch1] at h1
      exact h1.trans (lptRun_val_mono hk5 w.val w.nonneg init 9 t1 j (Nat.le_of_lt hj1) (Nat.le_of_lt hj_lt) a)
    have hBm_r1 : bundleVal w.val (Bm r1) < 1 - w.val ⟨j, hj_lt⟩ + w.val ⟨t1, ht1.2⟩ := by
      have hfin := (htrig_spec r1 hr1F (hr1t ▸ ht1.2)).2.2.2
      have hch1 := (htrig_spec r1 hr1F (hr1t ▸ ht1.2)).1
      have hnotmem : (⟨t1, ht1.2⟩ : Fin m) ∉ lptRun hk5 w.val init 9 t1 (Nat.le_of_lt ht1.2) r1 := by
        intro hmem
        have := lptRun_mem_lt hk5 w.val init 9 (by omega) hdisj hcov t1 ht1.1 (Nat.le_of_lt ht1.2) r1 ⟨t1, ht1.2⟩ hmem
        dsimp at this; omega
      have hstep : bundleVal w.val (Bm r1) =
          bundleVal w.val (lptRun hk5 w.val init 9 t1 (Nat.le_of_lt ht1.2) r1) + w.val ⟨t1, ht1.2⟩ := by
        change bundleVal w.val (lptRun hk5 w.val init 9 m le_rfl r1) = _
        rw [hfin]
        have hstep' : lptRun hk5 w.val init 9 (trig r1 + 1) (hr1t ▸ ht1.2) r1 =
            insert ⟨t1, ht1.2⟩ (lptRun hk5 w.val init 9 t1 (Nat.le_of_lt ht1.2) r1) := by
          rw [lptRun_congr hk5 w.val init 9 (hr1t ▸ ht1.2) ht1.2 (by omega : trig r1 + 1 = t1 + 1)]
          rw [lptRun_succ_ge hk5 w.val init 9 t1 ht1.1 ht1.2]
          have hch1' : lptChoice hk5 w.val init 9 t1 ht1.2 = r1 :=
            (lptChoice_congr hk5 w.val init 9 ht1.2 (hr1t ▸ ht1.2) hr1t.symm).trans hch1
          rw [hch1', Function.update_self]
        rw [hstep']; unfold bundleVal; rw [Finset.sum_insert hnotmem]; ring
      linarith
    -- Distinct bundles r1, r2, r3, r4 in F
    have hF_quad : F = {r1, r2, r3, r4} := by
      apply Finset.eq_of_subset_of_card_le
      · intro r hr
        have hmemT : trig r ∈ T := Finset.mem_image_of_mem trig hr
        rw [hTeq] at hmemT; simp only [Finset.mem_insert, Finset.mem_singleton] at hmemT
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rcases hmemT with h | h | h | h
        · left; exact htrig_inj hr hr1F (h.trans hr1t.symm)
        · right; left; exact htrig_inj hr hr2F (h.trans hr2t.symm)
        · right; right; left; exact htrig_inj hr hr3F (h.trans hr3t.symm)
        · right; right; right; exact htrig_inj hr hr4F (h.trans hr4t.symm)
      · have hne12 : r1 ≠ r2 := fun h => by rw [h] at hr1t; omega
        have hne13 : r1 ≠ r3 := fun h => by rw [h] at hr1t; omega
        have hne14 : r1 ≠ r4 := fun h => by rw [h] at hr1t; omega
        have hne23 : r2 ≠ r3 := fun h => by rw [h] at hr2t; omega
        have hne24 : r2 ≠ r4 := fun h => by rw [h] at hr2t; omega
        have hne34 : r3 ≠ r4 := fun h => by rw [h] at hr3t; omega
        rw [Finset.card_insert_of_notMem (by simp [hne12, hne13, hne14]),
          Finset.card_insert_of_notMem (by simp [hne23, hne24]),
          Finset.card_pair hne34, hF4]
    have hne12 : r1 ≠ r2 := fun h => by rw [h] at hr1t; omega
    have hne13 : r1 ≠ r3 := fun h => by rw [h] at hr1t; omega
    have hne14 : r1 ≠ r4 := fun h => by rw [h] at hr1t; omega
    have hne23 : r2 ≠ r3 := fun h => by rw [h] at hr2t; omega
    have hne24 : r2 ≠ r4 := fun h => by rw [h] at hr2t; omega
    have hne34 : r3 ≠ r4 := fun h => by rw [h] at hr3t; omega
    have hBm_r2 : bundleVal w.val (Bm r2) ≤ 1 - R + w.val ⟨t2, ht2.2⟩ := by
      have h := hBm_le_R r2 hr2F (hr2t ▸ ht2.2)
      rwa [show (⟨trig r2, hr2t ▸ ht2.2⟩ : Fin m) = ⟨t2, ht2.2⟩ from Fin.ext hr2t] at h
    have hBm_r3 : bundleVal w.val (Bm r3) ≤ 1 - R + w.val ⟨t3, ht3.2⟩ := by
      have h := hBm_le_R r3 hr3F (hr3t ▸ ht3.2)
      rwa [show (⟨trig r3, hr3t ▸ ht3.2⟩ : Fin m) = ⟨t3, ht3.2⟩ from Fin.ext hr3t] at h
    have hBm_r4 : bundleVal w.val (Bm r4) ≤ 1 - R + w.val ⟨t4, ht4.2⟩ := by
      have h := hBm_le_R r4 hr4F (hr4t ▸ ht4.2)
      rwa [show (⟨trig r4, hr4t ▸ ht4.2⟩ : Fin m) = ⟨t4, ht4.2⟩ from Fin.ext hr4t] at h
    have hsplit : ∑ r : Fin 5, bundleVal w.val (Bm r) =
        bundleVal w.val (Bm u) + bundleVal w.val (Bm r1) + bundleVal w.val (Bm r2) +
        bundleVal w.val (Bm r3) + bundleVal w.val (Bm r4) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u), ← hFeq, hF_quad,
        Finset.sum_insert (by simp [hne12, hne13, hne14]),
        Finset.sum_insert (by simp [hne23, hne24]), Finset.sum_pair hne34]; ring
    have hvj : w.val ⟨t4, ht4.2⟩ ≤ w.val ⟨j, hj_lt⟩ := hanti j t4 hj_lt ht4.2 (by omega)
    have hvt1 : w.val ⟨t1, ht1.2⟩ ≤ w.val ⟨9, by omega⟩ := hanti 9 t1 (by omega) ht1.2 (by omega)
    have hvt2 : w.val ⟨t2, ht2.2⟩ ≤ w.val ⟨10, by omega⟩ := hanti 10 t2 (by omega) ht2.2 (by omega)
    have hvt3 : w.val ⟨t3, ht3.2⟩ ≤ w.val ⟨11, by omega⟩ := hanti 11 t3 (by omega) ht3.2 (by omega)
    dsimp only [R] at *; linarith
  rcases hcontig with ⟨ht2_eq, ht3_eq, ht4_eq⟩
  -- Step 2: Exact LPT relations at t1 with tail sum T_tail = ∑_{j ≥ t1 + 4} v_j
  let n : ℕ := t1 + 4
  have hn_le : n ≤ m := by omega
  let Tail : Finset (Fin m) := Finset.univ.filter (fun g : Fin m => n ≤ g.val)
  let T_tail : ℝ := bundleVal w.val Tail
  have hT_nonneg : 0 ≤ T_tail := Finset.sum_nonneg (fun g _ => w.nonneg g)
  let Bt1 := lptRun hk5 w.val init 9 t1 (by omega)
  -- No item in {t1, t1+1, t1+2, t1+3} goes to u (they go to r1, r2, r3, r4 ∈ F)
  have hch_t1 : lptChoice hk5 w.val init 9 t1 ht1.2 = r1 :=
    (lptChoice_congr hk5 w.val init 9 ht1.2 (hr1t ▸ ht1.2) hr1t.symm).trans (htrig_spec r1 hr1F (hr1t ▸ ht1.2)).1
  have hch_t2 : lptChoice hk5 w.val init 9 t2 ht2.2 = r2 :=
    (lptChoice_congr hk5 w.val init 9 ht2.2 (hr2t ▸ ht2.2) hr2t.symm).trans (htrig_spec r2 hr2F (hr2t ▸ ht2.2)).1
  have hch_t3 : lptChoice hk5 w.val init 9 t3 ht3.2 = r3 :=
    (lptChoice_congr hk5 w.val init 9 ht3.2 (hr3t ▸ ht3.2) hr3t.symm).trans (htrig_spec r3 hr3F (hr3t ▸ ht3.2)).1
  have hch_t4 : lptChoice hk5 w.val init 9 t4 ht4.2 = r4 :=
    (lptChoice_congr hk5 w.val init 9 ht4.2 (hr4t ▸ ht4.2) hr4t.symm).trans (htrig_spec r4 hr4F (hr4t ▸ ht4.2)).1
  have hr1_ne_u : r1 ≠ u := fun h => hu_not_F (h ▸ hr1F)
  have hr2_ne_u : r2 ≠ u := fun h => hu_not_F (h ▸ hr2F)
  have hr3_ne_u : r3 ≠ u := fun h => hu_not_F (h ▸ hr3F)
  have hr4_ne_u : r4 ≠ u := fun h => hu_not_F (h ▸ hr4F)
  have hne12 : r1 ≠ r2 := fun h => by rw [h] at hr1t; omega
  have hne13 : r1 ≠ r3 := fun h => by rw [h] at hr1t; omega
  have hne14 : r1 ≠ r4 := fun h => by rw [h] at hr1t; omega
  have hne23 : r2 ≠ r3 := fun h => by rw [h] at hr2t; omega
  have hne24 : r2 ≠ r4 := fun h => by rw [h] at hr2t; omega
  have hne34 : r3 ≠ r4 := fun h => by rw [h] at hr3t; omega
  -- Helper: B_{t1+k} r = Bt1 r if r didn't receive any item in [t1, t1+k)
  have hBn_u : lptRun hk5 w.val init 9 n hn_le u = Bt1 u := by
    have h1 : lptRun hk5 w.val init 9 (t1 + 1) (by omega) u = Bt1 u := by
      rw [lptRun_succ_ge hk5 w.val init 9 t1 ht1.1 ht1.2, hch_t1, Function.update_of_ne hr1_ne_u.symm]
    have h2 : lptRun hk5 w.val init 9 (t1 + 2) (by omega) u = lptRun hk5 w.val init 9 (t1 + 1) (by omega) u := by
      have : lptRun hk5 w.val init 9 (t2 + 1) ht2.2 u = lptRun hk5 w.val init 9 t2 (Nat.le_of_lt ht2.2) u := by
        rw [lptRun_succ_ge hk5 w.val init 9 t2 ht2.1 ht2.2, hch_t2, Function.update_of_ne hr2_ne_u.symm]
      convert this using 2 <;> omega
    have h3 : lptRun hk5 w.val init 9 (t1 + 3) (by omega) u = lptRun hk5 w.val init 9 (t1 + 2) (by omega) u := by
      have : lptRun hk5 w.val init 9 (t3 + 1) ht3.2 u = lptRun hk5 w.val init 9 t3 (Nat.le_of_lt ht3.2) u := by
        rw [lptRun_succ_ge hk5 w.val init 9 t3 ht3.1 ht3.2, hch_t3, Function.update_of_ne hr3_ne_u.symm]
      convert this using 2 <;> omega
    have h4 : lptRun hk5 w.val init 9 n hn_le u = lptRun hk5 w.val init 9 (t1 + 3) (by omega) u := by
      have : lptRun hk5 w.val init 9 (t4 + 1) ht4.2 u = lptRun hk5 w.val init 9 t4 (Nat.le_of_lt ht4.2) u := by
        rw [lptRun_succ_ge hk5 w.val init 9 t4 ht4.1 ht4.2, hch_t4, Function.update_of_ne hr4_ne_u.symm]
      convert this using 2 <;> omega
    rw [h4, h3, h2, h1]
  -- Every r ∈ F is frozen by step n = t4 + 1, so Bm r = B_n r and Bm r = Bt1 r ∪ {trig r}
  have hBm_r_eq : ∀ r ∈ F, ∀ (hr : trig r < m),
      bundleVal w.val (Bm r) = bundleVal w.val (Bt1 r) + w.val ⟨trig r, hr⟩ ∧
      bundleVal w.val (Bt1 r) ≤ bundleVal w.val (Bt1 u) := by
    intro r hr htr
    have hmemT : trig r ∈ T := Finset.mem_image_of_mem trig hr
    rw [hTeq] at hmemT; simp only [Finset.mem_insert, Finset.mem_singleton] at hmemT
    have hBt_eq : lptRun hk5 w.val init 9 (trig r) (Nat.le_of_lt htr) r = Bt1 r ∧
        lptRun hk5 w.val init 9 (trig r) (Nat.le_of_lt htr) u = Bt1 u := by
      rcases hmemT with h | h | h | h
      · have hreq : r = r1 := htrig_inj hr hr1F (h.trans hr1t.symm)
        have hteq : trig r = t1 := by rw [hreq, hr1t]
        rw [lptRun_congr hk5 w.val init 9 (Nat.le_of_lt htr) (by omega : t1 ≤ m) hteq]
        exact ⟨rfl, rfl⟩
      · have hreq : r = r2 := htrig_inj hr hr2F (h.trans hr2t.symm)
        have hteq : trig r = t1 + 1 := by rw [hreq, hr2t, ht2_eq]
        have hs1 : lptRun hk5 w.val init 9 (t1 + 1) (by omega) r2 = Bt1 r2 := by
          rw [lptRun_succ_ge hk5 w.val init 9 t1 ht1.1 ht1.2, hch_t1, Function.update_of_ne hne12.symm]
        have hs1u : lptRun hk5 w.val init 9 (t1 + 1) (by omega) u = Bt1 u := by
          rw [lptRun_succ_ge hk5 w.val init 9 t1 ht1.1 ht1.2, hch_t1, Function.update_of_ne hr1_ne_u.symm]
        rw [lptRun_congr hk5 w.val init 9 (Nat.le_of_lt htr) (by omega : t1 + 1 ≤ m) hteq]
        exact ⟨hreq ▸ hs1, hs1u⟩
      · have hreq : r = r3 := htrig_inj hr hr3F (h.trans hr3t.symm)
        have hteq : trig r = t1 + 2 := by rw [hreq, hr3t, ht3_eq]
        have hs1 : lptRun hk5 w.val init 9 (t1 + 1) (by omega) r3 = Bt1 r3 := by
          rw [lptRun_succ_ge hk5 w.val init 9 t1 ht1.1 ht1.2, hch_t1, Function.update_of_ne hne13.symm]
        have hs2 : lptRun hk5 w.val init 9 (t1 + 2) (by omega) r3 = Bt1 r3 := by
          rw [lptRun_congr hk5 w.val init 9 (by omega : t1 + 2 ≤ m) ht2.2 (by omega : t1 + 2 = t2 + 1),
            lptRun_succ_ge hk5 w.val init 9 t2 ht2.1 ht2.2, hch_t2, Function.update_of_ne hne23.symm,
            lptRun_congr hk5 w.val init 9 (Nat.le_of_lt ht2.2) (by omega : t1 + 1 ≤ m) ht2_eq]
          exact hs1
        have hs2u : lptRun hk5 w.val init 9 (t1 + 2) (by omega) u = Bt1 u := by
          have h1 : lptRun hk5 w.val init 9 (t1 + 1) (by omega) u = Bt1 u := by
            rw [lptRun_succ_ge hk5 w.val init 9 t1 ht1.1 ht1.2, hch_t1, Function.update_of_ne hr1_ne_u.symm]
          rw [lptRun_congr hk5 w.val init 9 (by omega : t1 + 2 ≤ m) ht2.2 (by omega : t1 + 2 = t2 + 1),
            lptRun_succ_ge hk5 w.val init 9 t2 ht2.1 ht2.2, hch_t2, Function.update_of_ne hr2_ne_u.symm,
            lptRun_congr hk5 w.val init 9 (Nat.le_of_lt ht2.2) (by omega : t1 + 1 ≤ m) ht2_eq]
          exact h1
        rw [lptRun_congr hk5 w.val init 9 (Nat.le_of_lt htr) (by omega : t1 + 2 ≤ m) hteq]
        exact ⟨hreq ▸ hs2, hs2u⟩
      · have hreq : r = r4 := htrig_inj hr hr4F (h.trans hr4t.symm)
        have hteq : trig r = t1 + 3 := by rw [hreq, hr4t, ht4_eq]
        have hs1 : lptRun hk5 w.val init 9 (t1 + 1) (by omega) r4 = Bt1 r4 := by
          rw [lptRun_succ_ge hk5 w.val init 9 t1 ht1.1 ht1.2, hch_t1, Function.update_of_ne hne14.symm]
        have hs2 : lptRun hk5 w.val init 9 (t1 + 2) (by omega) r4 = Bt1 r4 := by
          rw [lptRun_congr hk5 w.val init 9 (by omega : t1 + 2 ≤ m) ht2.2 (by omega : t1 + 2 = t2 + 1),
            lptRun_succ_ge hk5 w.val init 9 t2 ht2.1 ht2.2, hch_t2, Function.update_of_ne hne24.symm,
            lptRun_congr hk5 w.val init 9 (Nat.le_of_lt ht2.2) (by omega : t1 + 1 ≤ m) ht2_eq]
          exact hs1
        have hs3 : lptRun hk5 w.val init 9 (t1 + 3) (by omega) r4 = Bt1 r4 := by
          rw [lptRun_congr hk5 w.val init 9 (by omega : t1 + 3 ≤ m) ht3.2 (by omega : t1 + 3 = t3 + 1),
            lptRun_succ_ge hk5 w.val init 9 t3 ht3.1 ht3.2, hch_t3, Function.update_of_ne hne34.symm,
            lptRun_congr hk5 w.val init 9 (Nat.le_of_lt ht3.2) (by omega : t1 + 2 ≤ m) ht3_eq]
          exact hs2
        have hs3u : lptRun hk5 w.val init 9 (t1 + 3) (by omega) u = Bt1 u := by
          have h1 : lptRun hk5 w.val init 9 (t1 + 1) (by omega) u = Bt1 u := by
            rw [lptRun_succ_ge hk5 w.val init 9 t1 ht1.1 ht1.2, hch_t1, Function.update_of_ne hr1_ne_u.symm]
          have h2 : lptRun hk5 w.val init 9 (t1 + 2) (by omega) u = Bt1 u := by
            rw [lptRun_congr hk5 w.val init 9 (by omega : t1 + 2 ≤ m) ht2.2 (by omega : t1 + 2 = t2 + 1),
              lptRun_succ_ge hk5 w.val init 9 t2 ht2.1 ht2.2, hch_t2, Function.update_of_ne hr2_ne_u.symm,
              lptRun_congr hk5 w.val init 9 (Nat.le_of_lt ht2.2) (by omega : t1 + 1 ≤ m) ht2_eq]
            exact h1
          rw [lptRun_congr hk5 w.val init 9 (by omega : t1 + 3 ≤ m) ht3.2 (by omega : t1 + 3 = t3 + 1),
            lptRun_succ_ge hk5 w.val init 9 t3 ht3.1 ht3.2, hch_t3, Function.update_of_ne hr3_ne_u.symm,
            lptRun_congr hk5 w.val init 9 (Nat.le_of_lt ht3.2) (by omega : t1 + 2 ≤ m) ht3_eq]
          exact h2
        rw [lptRun_congr hk5 w.val init 9 (Nat.le_of_lt htr) (by omega : t1 + 3 ≤ m) hteq]
        exact ⟨hreq ▸ hs3, hs3u⟩
    obtain ⟨hch, _, _, hfin⟩ := htrig_spec r hr htr
    have hnotmem : (⟨trig r, htr⟩ : Fin m) ∉ lptRun hk5 w.val init 9 (trig r) (Nat.le_of_lt htr) r := by
      intro hmem
      have := lptRun_mem_lt hk5 w.val init 9 (by omega) hdisj hcov (trig r) (htrig_range r hr).1
        (Nat.le_of_lt htr) r ⟨trig r, htr⟩ hmem
      dsimp at this; omega
    constructor
    · change bundleVal w.val (lptRun hk5 w.val init 9 m le_rfl r) = _
      rw [hfin, lptRun_succ_ge hk5 w.val init 9 (trig r) (htrig_range r hr).1 htr, hch, Function.update_self]
      unfold bundleVal; rw [Finset.sum_insert hnotmem, hBt_eq.1]; ring
    · have hmin := (lptChoice_spec hk5 w.val w.nonneg init 9 (trig r) htr u hu).2 u
        (lt_of_le_of_lt (lptRun_val_mono hk5 w.val w.nonneg init 9 (trig r) m (Nat.le_of_lt htr) le_rfl u) hu)
      rw [hch, hBt_eq.1, hBt_eq.2] at hmin; exact hmin
  -- Every item in Tail goes to u, so Bm u = Bt1 u ∪ Tail (disjoint!) => Bt1 u = 1 - R - T_tail
  have hBt1_u_val : bundleVal w.val (Bt1 u) = 1 - R - T_tail := by
    have hBm_u_eq : Bm u = Bt1 u ∪ Tail := by
      ext g
      simp only [Finset.mem_union, Tail, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hg
        by_cases hgn : g.val < n
        · left
          have hsub_u : g ∈ lptRun hk5 w.val init 9 n hn_le u := by
            have hcov_n := (lptRun_partition_prefix hk5 w.val init 9 (by omega) hdisj hcov n hn_le (by omega)).2
            have hg_bi : g ∈ Finset.univ.biUnion (lptRun hk5 w.val init 9 n hn_le) := by
              rw [hcov_n]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgn⟩
            obtain ⟨r, _, hgr⟩ := Finset.mem_biUnion.mp hg_bi
            have hru : r = u := by
              by_contra hne
              have hgr_m := lptRun_mono hk5 w.val init 9 n m hn_le le_rfl r hgr
              exact hne (hpart.1 r u hne |> fun hd => False.elim (Finset.disjoint_left.mp hd hgr_m hg))
            rwa [hru] at hgr
          rwa [hBn_u] at hsub_u
        · right; omega
      · intro h
        rcases h with hg | hgn
        · rw [← hBn_u] at hg
          exact lptRun_mono hk5 w.val init 9 n m hn_le le_rfl u hg
        · -- g.val ≥ n: g ∈ Bm r for some r, and r ≠ u is impossible since Bm r = B_n r has only items < n
          have hg_bi : g ∈ Finset.univ.biUnion Bm := by rw [hpart.2]; exact Finset.mem_univ g
          obtain ⟨r, _, hgr⟩ := Finset.mem_biUnion.mp hg_bi
          by_cases hru : r = u
          · rwa [← hru]
          · exfalso
            have hrF : r ∈ F := by rw [hFeq]; exact Finset.mem_erase.mpr ⟨hru, Finset.mem_univ r⟩
            have htr := htrig_range r hrF
            have htr_le : trig r ≤ t4 := by
              have hmemT : trig r ∈ T := Finset.mem_image_of_mem trig hrF
              rw [hTeq] at hmemT; simp only [Finset.mem_insert, Finset.mem_singleton] at hmemT
              rcases hmemT with h | h | h | h <;> omega
            have hfin := (htrig_spec r hrF htr.2).2.2.2
            have hgr' : g ∈ lptRun hk5 w.val init 9 (trig r + 1) htr.2 r := hfin ▸ hgr
            have := lptRun_mem_lt hk5 w.val init 9 (by omega) hdisj hcov (trig r + 1) (by omega) htr.2 r g hgr'
            omega
    have hdisj_uT : Disjoint (Bt1 u) Tail := by
      rw [Finset.disjoint_left]
      intro g hg1 hg2
      have h1 := lptRun_mem_lt hk5 w.val init 9 (by omega) hdisj hcov t1 ht1.1 (by omega) u g hg1
      have h2 := (Finset.mem_filter.mp hg2).2
      have hn_def : n = t1 + 4 := rfl
      omega
    have hval_u : bundleVal w.val (Bm u) = bundleVal w.val (Bt1 u) + T_tail := by
      change ∑ g ∈ Bm u, w.val g = (∑ g ∈ Bt1 u, w.val g) + ∑ g ∈ Tail, w.val g
      rw [hBm_u_eq, Finset.sum_union hdisj_uT]
    dsimp only [R]; linarith
  have hBt1_le : ∀ r : Fin 5, bundleVal w.val (Bt1 r) ≤ 1 - R - T_tail := by
    intro r
    by_cases hru : r = u
    · subst hru; linarith
    · have hrF : r ∈ F := by rw [hFeq]; exact Finset.mem_erase.mpr ⟨hru, Finset.mem_univ r⟩
      have := (hBm_r_eq r hrF (htrig_range r hrF).2).2; linarith
  -- Sum of first n items + T_tail = 6
  have hsum_n : (∑ g ∈ Finset.univ.filter (fun g : Fin m => g.val < n), w.val g) + T_tail = 6 := by
    have hdisj_PT : Disjoint (Finset.univ.filter (fun g : Fin m => g.val < n)) Tail := by
      rw [Finset.disjoint_left]; intro g h1 h2
      have h1' := (Finset.mem_filter.mp h1).2; have h2' := (Finset.mem_filter.mp h2).2; omega
    have hunion_PT : Finset.univ.filter (fun g : Fin m => g.val < n) ∪ Tail = Finset.univ := by
      ext g; simp only [Finset.mem_union, Tail, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; omega
    dsimp only [T_tail, bundleVal]
    rw [← Finset.sum_union hdisj_PT, hunion_PT]
    exact w.total_val
  -- Stronger 5R + 4T_tail bound: 1 + 5*R + 4*T_tail ≤ v(t1) + v(t2) + v(t3) + v(t4)
  have h5R4T : 1 + 5 * R + 4 * T_tail ≤
      w.val ⟨t1, ht1.2⟩ + w.val ⟨t2, ht2.2⟩ + w.val ⟨t3, ht3.2⟩ + w.val ⟨t4, ht4.2⟩ := by
    have hsplit : ∑ r : Fin 5, bundleVal w.val (Bm r) =
        bundleVal w.val (Bm u) + bundleVal w.val (Bm r1) + bundleVal w.val (Bm r2) +
        bundleVal w.val (Bm r3) + bundleVal w.val (Bm r4) := by
      have hF_quad : F = {r1, r2, r3, r4} := by
        apply Finset.eq_of_subset_of_card_le
        · intro r hr
          have hmemT : trig r ∈ T := Finset.mem_image_of_mem trig hr
          rw [hTeq] at hmemT; simp only [Finset.mem_insert, Finset.mem_singleton] at hmemT
          simp only [Finset.mem_insert, Finset.mem_singleton]
          rcases hmemT with h | h | h | h
          · left; exact htrig_inj hr hr1F (h.trans hr1t.symm)
          · right; left; exact htrig_inj hr hr2F (h.trans hr2t.symm)
          · right; right; left; exact htrig_inj hr hr3F (h.trans hr3t.symm)
          · right; right; right; exact htrig_inj hr hr4F (h.trans hr4t.symm)
        · rw [Finset.card_insert_of_notMem (by simp [hne12, hne13, hne14]),
            Finset.card_insert_of_notMem (by simp [hne23, hne24]),
            Finset.card_pair hne34, hF4]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u), ← hFeq, hF_quad,
        Finset.sum_insert (by simp [hne12, hne13, hne14]),
        Finset.sum_insert (by simp [hne23, hne24]), Finset.sum_pair hne34]; ring
    have h1 := (hBm_r_eq r1 hr1F (hr1t ▸ ht1.2)).1
    have h2 := (hBm_r_eq r2 hr2F (hr2t ▸ ht2.2)).1
    have h3 := (hBm_r_eq r3 hr3F (hr3t ▸ ht3.2)).1
    have h4 := (hBm_r_eq r4 hr4F (hr4t ▸ ht4.2)).1
    have hle1 := hBt1_le r1; have hle2 := hBt1_le r2; have hle3 := hBt1_le r3; have hle4 := hBt1_le r4
    have hv1 : w.val ⟨trig r1, hr1t ▸ ht1.2⟩ = w.val ⟨t1, ht1.2⟩ := by congr 1; exact Fin.ext hr1t
    have hv2 : w.val ⟨trig r2, hr2t ▸ ht2.2⟩ = w.val ⟨t2, ht2.2⟩ := by congr 1; exact Fin.ext hr2t
    have hv3 : w.val ⟨trig r3, hr3t ▸ ht3.2⟩ = w.val ⟨t3, ht3.2⟩ := by congr 1; exact Fin.ext hr3t
    have hv4 : w.val ⟨trig r4, hr4t ▸ ht4.2⟩ = w.val ⟨t4, ht4.2⟩ := by congr 1; exact Fin.ext hr4t
    dsimp only [R] at *; linarith
  -- Step 3: Bt1 0 ≠ {0} (hence t1 ≥ 10 and ∃ g ∈ Bt1 0, 9 ≤ g.val < t1)
  have hBt1_0_ne : Bt1 ⟨0, hk5⟩ ≠ init ⟨0, hk5⟩ := by
    intro h0eq
    have h0val : bundleVal w.val (Bt1 ⟨0, hk5⟩) = w.val ⟨0, by omega⟩ := by
      rw [h0eq]; exact hvals.1
    have hvt1 : w.val ⟨t1, ht1.2⟩ ≤ w.val ⟨9, by omega⟩ := hanti 9 t1 (by omega) ht1.2 (by omega)
    have hvt2 : w.val ⟨t2, ht2.2⟩ ≤ w.val ⟨10, by omega⟩ := hanti 10 t2 (by omega) ht2.2 (by omega)
    have hvt3 : w.val ⟨t3, ht3.2⟩ ≤ w.val ⟨11, by omega⟩ := hanti 11 t3 (by omega) ht3.2 (by omega)
    by_cases h0u : (⟨0, hk5⟩ : Fin 5) = u
    · rw [h0u] at h0val; linarith
    · have h0F : (⟨0, hk5⟩ : Fin 5) ∈ F := by rw [hFeq]; exact Finset.mem_erase.mpr ⟨h0u, Finset.mem_univ _⟩
      have h0tr := htrig_range ⟨0, hk5⟩ h0F
      have hBm0 := (hBm_r_eq ⟨0, hk5⟩ h0F h0tr.2).1
      -- Sum over all 5 bundles: Bm 0 = v0 + v(trig 0), others ≤ 1 - R - T + v(trig r)
      have hsplit : ∑ r : Fin 5, bundleVal w.val (Bm r) =
          bundleVal w.val (Bm u) + bundleVal w.val (Bm ⟨0, hk5⟩) +
          ∑ r ∈ F.erase ⟨0, hk5⟩, bundleVal w.val (Bm r) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u), ← hFeq,
          ← Finset.add_sum_erase _ _ h0F]; ring
      have hsum_rest : ∑ r ∈ F.erase ⟨0, hk5⟩, bundleVal w.val (Bm r) ≤
          3 * (1 - R - T_tail) + (w.val ⟨t1, ht1.2⟩ + w.val ⟨t2, ht2.2⟩ + w.val ⟨t3, ht3.2⟩ +
          w.val ⟨t4, ht4.2⟩ - w.val ⟨trig ⟨0, hk5⟩, h0tr.2⟩) := by
        have hle_each : ∑ r ∈ F.erase ⟨0, hk5⟩, bundleVal w.val (Bm r) ≤
            ∑ r ∈ F.erase ⟨0, hk5⟩, ((1 - R - T_tail) + if h : trig r < m then w.val ⟨trig r, h⟩ else 0) :=
          Finset.sum_le_sum (fun r hr => by
            have hrF := Finset.mem_of_mem_erase hr
            have htr := (htrig_range r hrF).2
            rw [dif_pos htr]
            have := (hBm_r_eq r hrF htr).1; have := hBt1_le r; linarith)
        have hsum_all : ∑ r ∈ F, (if h : trig r < m then w.val ⟨trig r, h⟩ else 0) =
            w.val ⟨t1, ht1.2⟩ + w.val ⟨t2, ht2.2⟩ + w.val ⟨t3, ht3.2⟩ + w.val ⟨t4, ht4.2⟩ := by
          have h1 : ∑ r ∈ F, (if h : trig r < m then w.val ⟨trig r, h⟩ else 0) =
              ∑ t ∈ T, (if h : t < m then w.val ⟨t, h⟩ else 0) := by
            symm; exact Finset.sum_image (fun a ha b hb hab => htrig_inj ha hb hab)
          rw [h1, hTeq, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
            Finset.sum_pair (by omega), dif_pos ht1.2, dif_pos ht2.2, dif_pos ht3.2, dif_pos ht4.2]; ring
        have hsum_er : ∑ r ∈ F.erase ⟨0, hk5⟩, (if h : trig r < m then w.val ⟨trig r, h⟩ else 0) =
            w.val ⟨t1, ht1.2⟩ + w.val ⟨t2, ht2.2⟩ + w.val ⟨t3, ht3.2⟩ + w.val ⟨t4, ht4.2⟩ -
            w.val ⟨trig ⟨0, hk5⟩, h0tr.2⟩ := by
          have := Finset.add_sum_erase F (fun r => if h : trig r < m then w.val ⟨trig r, h⟩ else 0) h0F
          rw [dif_pos h0tr.2] at this; linarith
        have hcard_er : (F.erase ⟨0, hk5⟩).card = 3 := by
          rw [Finset.card_erase_of_mem h0F, hF4]
        rw [Finset.sum_add_distrib, Finset.sum_const, hcard_er, nsmul_eq_mul, hsum_er] at hle_each
        norm_num at hle_each; exact hle_each
      dsimp only [R] at *; linarith
  -- Hence t1 ≥ 10 (if t1 = 9, Bt1 0 = init 0)
  have ht1_ge10 : 10 ≤ t1 := by
    by_contra hlt
    have h9 : t1 = 9 := by omega
    apply hBt1_0_ne
    have : Bt1 ⟨0, hk5⟩ = lptRun hk5 w.val init 9 9 (by omega) ⟨0, hk5⟩ :=
      congrFun (lptRun_congr hk5 w.val init 9 (by omega) (by omega) h9) ⟨0, hk5⟩
    rw [this, lptRun_le_start hk5 w.val init 9 9 le_rfl (by omega)]
  -- Step 4: t1 ≤ 14 (if t1 ≥ 15, then n = t1 + 4 ≥ 19, so 6-cell pigeonhole gives v15+v16+v17+v18 ≤ 1)
  have ht1_le14 : t1 ≤ 14 := by
    by_contra hgt
    have hm19 : 19 ≤ m := by omega
    let P19 : Finset (Fin m) := Finset.univ.filter (fun g : Fin m => g.val < 19)
    have hP19_card : P19.card = 19 := by
      have hbij : P19 = (Finset.range 19).attach.image (fun x =>
          ⟨x.1, by have := Finset.mem_range.mp x.2; omega⟩) := by
        ext g
        simp only [P19, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_attach, Subtype.exists]
        exact ⟨fun hg => ⟨g.val, Finset.mem_range.mpr hg, rfl⟩,
          fun ⟨k, hk, heq⟩ => by rw [← heq]; exact Finset.mem_range.mp hk⟩
      rw [hbij, Finset.card_image_of_injective _ (fun x y h => Subtype.ext (congrArg Fin.val h)),
        Finset.card_attach, Finset.card_range]
    have hex4 : ∃ c : Fin 6, 4 ≤ (P19 ∩ w.cell c).card := by
      by_contra hall; push_neg at hall
      have hsum_le : ∑ c : Fin 6, (P19 ∩ w.cell c).card ≤ 18 := by
        calc ∑ c : Fin 6, (P19 ∩ w.cell c).card ≤ ∑ _c : Fin 6, 3 :=
              Finset.sum_le_sum (fun c _ => by have := hall c; omega)
          _ = 18 := by simp
      have hsum_eq : ∑ c : Fin 6, (P19 ∩ w.cell c).card = 19 := by
        rw [← Finset.card_biUnion (fun c1 _ c2 _ hne =>
          Finset.disjoint_left.mpr (fun g hg1 hg2 =>
            Finset.disjoint_left.mp (w.cell_part.1 c1 c2 hne) (Finset.mem_inter.mp hg1).2 (Finset.mem_inter.mp hg2).2))]
        have hbi : Finset.univ.biUnion (fun c : Fin 6 => P19 ∩ w.cell c) = P19 := by
          ext g; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_inter]
          exact ⟨fun ⟨_, hg, _⟩ => hg, fun hg => ⟨w.cellOf g, hg, w.mem_cellOf g⟩⟩
        rw [hbi, hP19_card]
      omega
    obtain ⟨c, hc4⟩ := hex4
    have hle := sum_ge_tail_of_card w (S := P19 ∩ w.cell c) (n := 19) (k := 4) (by omega) hm19
      (fun g hg => (Finset.mem_filter.mp (Finset.mem_inter.mp hg).1).2) hc4
    have hcell : bundleVal w.val (P19 ∩ w.cell c) ≤ 1 := by
      calc bundleVal w.val (P19 ∩ w.cell c) ≤ bundleVal w.val (w.cell c) :=
            Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right (fun g _ _ => w.nonneg g)
        _ = 1 := w.cell_val c
    have hsum4 : (∑ i ∈ Finset.range 4, w.val ⟨19 - 1 - i, by omega⟩) =
        w.val ⟨15, by omega⟩ + w.val ⟨16, by omega⟩ + w.val ⟨17, by omega⟩ + w.val ⟨18, by omega⟩ := by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero]
      have h0 : (⟨19 - 1 - 0, by omega⟩ : Fin m) = ⟨18, by omega⟩ := Fin.ext rfl
      have h1 : (⟨19 - 1 - 1, by omega⟩ : Fin m) = ⟨17, by omega⟩ := Fin.ext rfl
      have h2 : (⟨19 - 1 - 2, by omega⟩ : Fin m) = ⟨16, by omega⟩ := Fin.ext rfl
      have h3 : (⟨19 - 1 - 3, by omega⟩ : Fin m) = ⟨15, by omega⟩ := Fin.ext rfl
      rw [h0, h1, h2, h3]; ring
    have ha1 := hanti 15 t1 (by omega) ht1.2 (by omega)
    have ha2 := hanti 16 t2 (by omega) ht2.2 (by omega)
    have ha3 := hanti 17 t3 (by omega) ht3.2 (by omega)
    have ha4 := hanti 18 t4 (by omega) ht4.2 (by omega)
    linarith
  -- Step 5: t1 = 10 (n = 14)
  by_cases ht1_10 : t1 = 10
  · -- Item 9 MUST go to bundle 0 (since Bt1 0 ≠ init 0 and only item 9 is placed in [9, 10))
    have hch9 : lptChoice hk5 w.val init 9 9 (by omega) = ⟨0, hk5⟩ := by
      by_contra hne
      apply hBt1_0_ne
      have : Bt1 ⟨0, hk5⟩ = lptRun hk5 w.val init 9 (9 + 1) (by omega) ⟨0, hk5⟩ :=
        congrFun (lptRun_congr hk5 w.val init 9 (by omega) (by omega) ht1_10) ⟨0, hk5⟩
      rw [this, lptRun_succ_ge hk5 w.val init 9 9 le_rfl (by omega), Function.update_of_ne (Ne.symm hne),
        lptRun_le_start hk5 w.val init 9 9 le_rfl (by omega)]
    have h09 : w.val ⟨0, by omega⟩ + w.val ⟨9, by omega⟩ ≤ 1 - R - T_tail := by
      have hle := hBt1_le ⟨0, hk5⟩
      have hBt0 : Bt1 ⟨0, hk5⟩ = insert ⟨9, by omega⟩ (init ⟨0, hk5⟩) := by
        have : Bt1 ⟨0, hk5⟩ = lptRun hk5 w.val init 9 (9 + 1) (by omega) ⟨0, hk5⟩ :=
          congrFun (lptRun_congr hk5 w.val init 9 (by omega) (by omega) ht1_10) ⟨0, hk5⟩
        rw [this, lptRun_succ_ge hk5 w.val init 9 9 le_rfl (by omega), hch9, Function.update_self,
          lptRun_le_start hk5 w.val init 9 9 le_rfl (by omega)]
      have hnot9 : (⟨9, by omega⟩ : Fin m) ∉ init ⟨0, hk5⟩ := by simp [init, init5_case2]
      rw [hBt0] at hle; unfold bundleVal at hle; rw [Finset.sum_insert hnot9] at hle
      have hv0 : bundleVal w.val (init ⟨0, hk5⟩) = w.val ⟨0, by omega⟩ := hvals.1
      unfold bundleVal at hv0; linarith
    have hp_le : ∀ r : Fin 5, bundleVal w.val (init r) ≤ 1 - R - T_tail := fun r =>
      (Finset.sum_le_sum_of_subset_of_nonneg
        (by
          have hsub := lptRun_mono hk5 w.val init 9 9 t1 ht1.1 (by omega) r
          rwa [lptRun_le_start hk5 w.val init 9 9 le_rfl (by omega)] at hsub)
        (fun g _ _ => w.nonneg g)).trans (hBt1_le r)
    have hp1 : w.val ⟨1, by omega⟩ + w.val ⟨8, by omega⟩ ≤ 1 - R - T_tail := by
      have := hp_le ⟨1, by decide⟩; rw [hvals.2.1] at this; exact this
    have hp2 : w.val ⟨2, by omega⟩ + w.val ⟨7, by omega⟩ ≤ 1 - R - T_tail := by
      have := hp_le ⟨2, by decide⟩; rw [hvals.2.2.1] at this; exact this
    have hp3 : w.val ⟨3, by omega⟩ + w.val ⟨6, by omega⟩ ≤ 1 - R - T_tail := by
      have := hp_le ⟨3, by decide⟩; rw [hvals.2.2.2.1] at this; exact this
    have hp4 : w.val ⟨4, by omega⟩ + w.val ⟨5, by omega⟩ ≤ 1 - R - T_tail := by
      have := hp_le ⟨4, by decide⟩; rw [hvals.2.2.2.2] at this; exact this
    have hsum14 : w.val ⟨0, by omega⟩ + w.val ⟨1, by omega⟩ + w.val ⟨2, by omega⟩ +
        w.val ⟨3, by omega⟩ + w.val ⟨4, by omega⟩ + w.val ⟨5, by omega⟩ + w.val ⟨6, by omega⟩ +
        w.val ⟨7, by omega⟩ + w.val ⟨8, by omega⟩ + w.val ⟨9, by omega⟩ + w.val ⟨10, by omega⟩ +
        w.val ⟨11, by omega⟩ + w.val ⟨12, by omega⟩ + w.val ⟨13, by omega⟩ =
        ∑ g ∈ Finset.univ.filter (fun g : Fin m => g.val < n), w.val g := by
      let f : ℕ → ℝ := fun i => if h : i < m then w.val ⟨i, h⟩ else 0
      have hbij : ∑ i ∈ Finset.range 14, f i =
          ∑ g ∈ Finset.univ.filter (fun g : Fin m => g.val < n), w.val g := by
        refine Finset.sum_bij (fun i hi => (⟨i, by have := Finset.mem_range.mp hi; omega⟩ : Fin m))
          (fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by have := Finset.mem_range.mp hi; dsimp only [n]; omega⟩)
          (fun _ _ _ _ h => congrArg Fin.val h)
          (fun g hg => ⟨g.val, Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hg).2; dsimp only [n] at this; omega), Fin.ext rfl⟩)
          (fun i hi => by dsimp only [f]; rw [dif_pos (by have := Finset.mem_range.mp hi; omega)])
      rw [← hbij]
      repeat rw [Finset.sum_range_succ]
      rw [Finset.sum_range_zero, zero_add]
      dsimp only [f]
      rw [dif_pos (by omega : 0 < m), dif_pos (by omega : 1 < m), dif_pos (by omega : 2 < m),
        dif_pos (by omega : 3 < m), dif_pos (by omega : 4 < m), dif_pos (by omega : 5 < m),
        dif_pos (by omega : 6 < m), dif_pos (by omega : 7 < m), dif_pos (by omega : 8 < m),
        dif_pos (by omega : 9 < m), dif_pos (by omega : 10 < m), dif_pos (by omega : 11 < m),
        dif_pos (by omega : 12 < m), dif_pos (by omega : 13 < m)]
    have ht1_eq10 : w.val ⟨t1, ht1.2⟩ = w.val ⟨10, by omega⟩ := by congr 1; exact Fin.ext ht1_10
    have ht2_eq11 : w.val ⟨t2, ht2.2⟩ = w.val ⟨11, by omega⟩ := by congr 1; apply Fin.ext; dsimp only; omega
    have ht3_eq12 : w.val ⟨t3, ht3.2⟩ = w.val ⟨12, by omega⟩ := by congr 1; apply Fin.ext; dsimp only; omega
    have ht4_eq13 : w.val ⟨t4, ht4.2⟩ = w.val ⟨13, by omega⟩ := by congr 1; apply Fin.ext; dsimp only; omega
    rcases hnotK2_ab with hA | hB
    · have h61213 : w.val ⟨6, by omega⟩ + w.val ⟨12, by omega⟩ + w.val ⟨13, by omega⟩ < 1 := by
        have ha1 := hanti 3 6 (by omega) (by omega) (by omega)
        have ha2 := hanti 10 12 (by omega) (by omega) (by omega)
        have ha3 := hanti 11 13 (by omega) (by omega) (by omega)
        linarith only [hA, ha1, ha2, ha3]
      linarith only [hsum_n, hsum14, h5R4T, ht1_eq10, ht2_eq11, ht3_eq12, ht4_eq13, h09, hp1, hp2, hp3, hp4, hA, h61213, hR_pos, hT_nonneg]
    · have h41011 : w.val ⟨4, by omega⟩ + w.val ⟨10, by omega⟩ + w.val ⟨11, by omega⟩ < 1 := by
        have ha1 := hanti 8 10 (by omega) (by omega) (by omega)
        have ha2 := hanti 9 11 (by omega) (by omega) (by omega)
        linarith only [hB, ha1, ha2]
      have h51213 : w.val ⟨5, by omega⟩ + w.val ⟨12, by omega⟩ + w.val ⟨13, by omega⟩ < 1 := by
        have ha1 := hanti 4 5 (by omega) (by omega) (by omega)
        have ha2 := hanti 8 12 (by omega) (by omega) (by omega)
        have ha3 := hanti 9 13 (by omega) (by omega) (by omega)
        linarith only [hB, ha1, ha2, ha3]
      linarith only [hsum_n, hsum14, h5R4T, ht1_eq10, ht2_eq11, ht3_eq12, ht4_eq13, h09, hp1, hp2, hp3, hp4, h41011, h51213, hR_pos, hT_nonneg]
  -- Step 6: t1 ∈ {11, 12, 13, 14} (n ∈ {15, 16, 17, 18})
  have ht1_range : t1 = 11 ∨ t1 = 12 ∨ t1 = 13 ∨ t1 = 14 := by omega
  have h15_n : 15 ≤ n := by omega
  have hn_18 : n ≤ 18 := by omega
  -- Apply six_cell_size3_dichotomy: disjunct 1 immediately contradicts h5R4T!
  have hdich := six_cell_size3_dichotomy w n h15_n hn_18 hn_le
  have hdich23 : (2 ≤ 19 - n ∧ w.val ⟨19 - n - 2, by omega⟩ + w.val ⟨19 - n - 1, by omega⟩ ≤ 1) ∨
      w.val ⟨19 - n - 1, by omega⟩ + w.val ⟨n - 2, by omega⟩ + w.val ⟨n - 1, by omega⟩ ≤ 1 := by
    rcases hdich with h1 | h23
    · exfalso
      have ha1 : w.val ⟨t1, ht1.2⟩ = w.val ⟨n - 4, by omega⟩ := congrArg w.val (Fin.ext (by dsimp only [n]; omega))
      have ha2 : w.val ⟨t2, ht2.2⟩ = w.val ⟨n - 3, by omega⟩ := congrArg w.val (Fin.ext (by dsimp only [n]; omega))
      have ha3 : w.val ⟨t3, ht3.2⟩ = w.val ⟨n - 2, by omega⟩ := congrArg w.val (Fin.ext (by dsimp only [n]; omega))
      have ha4 : w.val ⟨t4, ht4.2⟩ = w.val ⟨n - 1, by omega⟩ := congrArg w.val (Fin.ext (by dsimp only [n]; omega))
      linarith
    · exact h23
  -- Common bounds for t1 ∈ {11, 12, 13, 14}:
  -- For every r: init r ⊆ Bt1 r, so init r ≤ 1 - R - T_tail.
  -- If Bt1 r = init r: 1 - v(t1) ≤ Bt1 r1 ≤ Bt1 r = init r.
  -- If Bt1 r ≠ init r: ∃ g ∈ Bt1 r \ init r (with g.val < t1), so init r + v(t1-1) ≤ Bt1 r ≤ 1 - R - T_tail.
  have hinit_sub_t1 : ∀ r : Fin 5, init r ⊆ Bt1 r := fun r => by
    have hsub := lptRun_mono hk5 w.val init 9 9 t1 ht1.1 (by omega) r
    rwa [lptRun_le_start hk5 w.val init 9 9 le_rfl (by omega)] at hsub
  have hBt1_ge_min : ∀ r : Fin 5, 1 - w.val ⟨t1, ht1.2⟩ ≤ bundleVal w.val (Bt1 r) := by
    intro r
    have hge1 : 1 ≤ bundleVal w.val (Bt1 r1) + w.val ⟨t1, ht1.2⟩ := by
      have h1 := (htrig_spec r1 hr1F (hr1t ▸ ht1.2)).2.2.1
      have hfin := (htrig_spec r1 hr1F (hr1t ▸ ht1.2)).2.2.2
      have hBm1 := (hBm_r_eq r1 hr1F (hr1t ▸ ht1.2)).1
      have hv1 : w.val ⟨trig r1, hr1t ▸ ht1.2⟩ = w.val ⟨t1, ht1.2⟩ := by congr 1; exact Fin.ext hr1t
      have hBm1_ge : 1 ≤ bundleVal w.val (Bm r1) := by
        change 1 ≤ bundleVal w.val (lptRun hk5 w.val init 9 m le_rfl r1); rw [hfin]; exact h1
      linarith
    have hr_lt1 : bundleVal w.val (Bt1 r) < 1 := by
      have := hBt1_le r; linarith
    have hr1_le := (lptChoice_spec hk5 w.val w.nonneg init 9 t1 ht1.2 u hu).2 r hr_lt1
    rw [hch_t1] at hr1_le; linarith
  have hne_imp_add : ∀ r : Fin 5, Bt1 r ≠ init r →
      bundleVal w.val (init r) + w.val ⟨t1 - 1, by omega⟩ ≤ 1 - R - T_tail := by
    intro r hne
    have hex : ∃ g ∈ Bt1 r, g ∉ init r := by
      by_contra hall; push_neg at hall
      exact hne (Finset.Subset.antisymm hall (hinit_sub_t1 r))
    obtain ⟨g, hgBt, hgNot⟩ := hex
    have hglt := lptRun_mem_lt hk5 w.val init 9 (by omega) hdisj hcov t1 ht1.1 (by omega) r g hgBt
    have hsub : insert g (init r) ⊆ Bt1 r := Finset.insert_subset_iff.mpr ⟨hgBt, hinit_sub_t1 r⟩
    have hval_le : bundleVal w.val (insert g (init r)) ≤ bundleVal w.val (Bt1 r) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ => w.nonneg x)
    unfold bundleVal at hval_le; rw [Finset.sum_insert hgNot] at hval_le
    have hgv : w.val ⟨t1 - 1, by omega⟩ ≤ w.val g := hanti g.val (t1 - 1) g.isLt (by omega) (by omega)
    have hle := hBt1_le r
    unfold bundleVal at hle ⊢; linarith
  have hp_le : ∀ r : Fin 5, bundleVal w.val (init r) ≤ 1 - R - T_tail := fun r =>
    (Finset.sum_le_sum_of_subset_of_nonneg (hinit_sub_t1 r) (fun g _ _ => w.nonneg g)).trans (hBt1_le r)
  have h0_add : w.val ⟨0, by omega⟩ + w.val ⟨t1 - 1, by omega⟩ ≤ 1 - R - T_tail := by
    have := hne_imp_add ⟨0, hk5⟩ hBt1_0_ne; rw [hvals.1] at this; exact this
  -- Boolean indicators b1..b4 for whether bundles 1..4 received any item in [9, t1)
  let b1 : Bool := decide (Bt1 ⟨1, by decide⟩ ≠ init ⟨1, by decide⟩)
  let b2 : Bool := decide (Bt1 ⟨2, by decide⟩ ≠ init ⟨2, by decide⟩)
  let b3 : Bool := decide (Bt1 ⟨3, by decide⟩ ≠ init ⟨3, by decide⟩)
  let b4 : Bool := decide (Bt1 ⟨4, by decide⟩ ≠ init ⟨4, by decide⟩)
  let S : Finset (Fin 5) := Finset.univ.filter (fun r : Fin 5 => Bt1 r ≠ init r)
  have h0S : (⟨0, hk5⟩ : Fin 5) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hBt1_0_ne⟩
  -- Every item in [9, t1) belongs to Bt1 r for some r ∈ S, and for r ∈ S, Bt1 r \ init r is nonempty!
  have hS_part : (Finset.univ.filter (fun g : Fin m => 9 ≤ g.val ∧ g.val < t1)) =
      S.biUnion (fun r => Bt1 r \ init r) := by
    have hpart_t1 := lptRun_partition_prefix hk5 w.val init 9 (by omega) hdisj hcov t1 (by omega) ht1.1
    ext g
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_sdiff, S]
    constructor
    · intro ⟨h9, hlt⟩
      have hg_bi : g ∈ Finset.univ.biUnion Bt1 := by
        rw [hpart_t1.2]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
      obtain ⟨r, _, hgr⟩ := Finset.mem_biUnion.mp hg_bi
      have hg_not_init : g ∉ init r := by
        intro hmem
        have : g ∈ Finset.univ.biUnion init := Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ _, hmem⟩
        rw [hcov] at this; have := (Finset.mem_filter.mp this).2; omega
      exact ⟨r, fun heq => hg_not_init (heq ▸ hgr), hgr, hg_not_init⟩
    · intro ⟨r, _, hgr, hg_not_init⟩
      have hlt := lptRun_mem_lt hk5 w.val init 9 (by omega) hdisj hcov t1 ht1.1 (by omega) r g hgr
      have h9 : 9 ≤ g.val := by
        by_contra hlt9
        have hg_bi : g ∈ Finset.univ.biUnion init := by
          rw [hcov]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
        obtain ⟨r', _, hgr'⟩ := Finset.mem_biUnion.mp hg_bi
        have hgr'_t1 := hinit_sub_t1 r' hgr'
        have hr_eq : r = r' := by
          by_contra hne
          exact Finset.disjoint_left.mp (hpart_t1.1 r r' hne) hgr hgr'_t1
        exact hg_not_init (hr_eq ▸ hgr')
      exact ⟨h9, hlt⟩
  have hS_disj : Set.PairwiseDisjoint (S : Set (Fin 5)) (fun r => Bt1 r \ init r) := by
    have hpart_t1 := lptRun_partition_prefix hk5 w.val init 9 (by omega) hdisj hcov t1 (by omega) ht1.1
    intro r1 _ r2 _ hne
    exact (hpart_t1.1 r1 r2 hne).mono Finset.sdiff_subset Finset.sdiff_subset
  have hS_card_le : S.card ≤ t1 - 9 := by
    have hcard_eq : (Finset.univ.filter (fun g : Fin m => 9 ≤ g.val ∧ g.val < t1)).card = t1 - 9 := by
      have hbij : Finset.univ.filter (fun g : Fin m => 9 ≤ g.val ∧ g.val < t1) =
          (Finset.Ico 9 t1).attach.image (fun x => ⟨x.1, by have := (Finset.mem_Ico.mp x.2).2; omega⟩) := by
        ext g
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_attach,
          Subtype.exists, Finset.mem_Ico]
        exact ⟨fun hg => ⟨g.val, hg, rfl⟩, fun ⟨k, hk, heq⟩ => by rw [← heq]; exact hk⟩
      rw [hbij, Finset.card_image_of_injective _ (fun x y h => Subtype.ext (congrArg Fin.val h)),
        Finset.card_attach, Nat.card_Ico]
    rw [← hcard_eq, hS_part, Finset.card_biUnion hS_disj]
    calc S.card = ∑ _r ∈ S, 1 := by simp
      _ ≤ ∑ r ∈ S, (Bt1 r \ init r).card := Finset.sum_le_sum (fun r hr => by
          have hne := (Finset.mem_filter.mp hr).2
          have hex : (Bt1 r \ init r).Nonempty := by
            by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hempty
            exact hne (Finset.Subset.antisymm hempty (hinit_sub_t1 r))
          exact Finset.one_le_card.mpr hex)
  -- Sum over S: ∑_{r ∈ S} init r + ∑_{9 ≤ j < t1} v_j = ∑_{r ∈ S} Bt1 r ≤ S.card * (1 - R - T_tail)
  have hS_sum_le : (∑ r ∈ S, bundleVal w.val (init r)) +
      (∑ g ∈ Finset.univ.filter (fun g : Fin m => 9 ≤ g.val ∧ g.val < t1), w.val g) ≤
      (S.card : ℝ) * (1 - R - T_tail) := by
    have heq : (∑ r ∈ S, bundleVal w.val (init r)) +
        (∑ g ∈ Finset.univ.filter (fun g : Fin m => 9 ≤ g.val ∧ g.val < t1), w.val g) =
        ∑ r ∈ S, bundleVal w.val (Bt1 r) := by
      rw [hS_part, Finset.sum_biUnion hS_disj, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun r _ => ?_)
      unfold bundleVal
      rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (hinit_sub_t1 r)]
    rw [heq]
    calc ∑ r ∈ S, bundleVal w.val (Bt1 r) ≤ ∑ _r ∈ S, (1 - R - T_tail) :=
          Finset.sum_le_sum (fun r _ => hBt1_le r)
      _ = (S.card : ℝ) * (1 - R - T_tail) := by rw [Finset.sum_const, nsmul_eq_mul]
  -- Express S.card and ∑_{r ∈ S} init r in terms of b1..b4
  have hS_card_b : S.card = 1 + (if b1 then 1 else 0) + (if b2 then 1 else 0) +
      (if b3 then 1 else 0) + (if b4 then 1 else 0) := by
    have : S.card = ∑ r : Fin 5, if r ∈ S then 1 else 0 := by
      simp [Finset.sum_boole]
    rw [this, Fin.sum_univ_five]
    have h0' : (0 : Fin 5) ∈ S := h0S
    have h1' : ((1 : Fin 5) ∈ S) ↔ (b1 = true) := by simp [S, b1]
    have h2' : ((2 : Fin 5) ∈ S) ↔ (b2 = true) := by simp [S, b2]
    have h3' : ((3 : Fin 5) ∈ S) ↔ (b3 = true) := by simp [S, b3]
    have h4' : ((4 : Fin 5) ∈ S) ↔ (b4 = true) := by simp [S, b4]
    simp only [h0', h1', h2', h3', h4', ↓reduceIte]
  have hS_init_b : ∑ r ∈ S, bundleVal w.val (init r) =
      w.val ⟨0, by omega⟩ +
      (if b1 then w.val ⟨1, by omega⟩ + w.val ⟨8, by omega⟩ else 0) +
      (if b2 then w.val ⟨2, by omega⟩ + w.val ⟨7, by omega⟩ else 0) +
      (if b3 then w.val ⟨3, by omega⟩ + w.val ⟨6, by omega⟩ else 0) +
      (if b4 then w.val ⟨4, by omega⟩ + w.val ⟨5, by omega⟩ else 0) := by
    have hsum_eq : ∑ r ∈ S, bundleVal w.val (init r) =
        ∑ r : Fin 5, if r ∈ S then bundleVal w.val (init r) else 0 := by
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    rw [hsum_eq, Fin.sum_univ_five]
    have h0' : (0 : Fin 5) ∈ S := h0S
    have h1' : ((1 : Fin 5) ∈ S) ↔ (b1 = true) := by simp [S, b1]
    have h2' : ((2 : Fin 5) ∈ S) ↔ (b2 = true) := by simp [S, b2]
    have h3' : ((3 : Fin 5) ∈ S) ↔ (b3 = true) := by simp [S, b3]
    have h4' : ((4 : Fin 5) ∈ S) ↔ (b4 = true) := by simp [S, b4]
    have hv0 : bundleVal w.val (init 0) = w.val ⟨0, by omega⟩ := hvals.1
    have hv1 : bundleVal w.val (init 1) = w.val ⟨1, by omega⟩ + w.val ⟨8, by omega⟩ := hvals.2.1
    have hv2 : bundleVal w.val (init 2) = w.val ⟨2, by omega⟩ + w.val ⟨7, by omega⟩ := hvals.2.2.1
    have hv3 : bundleVal w.val (init 3) = w.val ⟨3, by omega⟩ + w.val ⟨6, by omega⟩ := hvals.2.2.2.1
    have hv4 : bundleVal w.val (init 4) = w.val ⟨4, by omega⟩ + w.val ⟨5, by omega⟩ := hvals.2.2.2.2
    simp only [h0', h1', h2', h3', h4', hv0, hv1, hv2, hv3, hv4, ↓reduceIte]
  have hb1_prop : if b1 then w.val ⟨1, by omega⟩ + w.val ⟨8, by omega⟩ + w.val ⟨t1 - 1, by omega⟩ ≤ 1 - R - T_tail
      else 1 - w.val ⟨t1, ht1.2⟩ ≤ w.val ⟨1, by omega⟩ + w.val ⟨8, by omega⟩ := by
    by_cases h : Bt1 ⟨1, by decide⟩ ≠ init ⟨1, by decide⟩
    · simp only [b1, decide_eq_true h, ↓reduceIte]
      have := hne_imp_add ⟨1, by decide⟩ h; rw [hvals.2.1] at this; exact this
    · simp only [b1, decide_eq_false h, Bool.false_eq_true, ↓reduceIte]
      push_neg at h; have := hBt1_ge_min ⟨1, by decide⟩; rw [h, hvals.2.1] at this; exact this
  have hb2_prop : if b2 then w.val ⟨2, by omega⟩ + w.val ⟨7, by omega⟩ + w.val ⟨t1 - 1, by omega⟩ ≤ 1 - R - T_tail
      else 1 - w.val ⟨t1, ht1.2⟩ ≤ w.val ⟨2, by omega⟩ + w.val ⟨7, by omega⟩ := by
    by_cases h : Bt1 ⟨2, by decide⟩ ≠ init ⟨2, by decide⟩
    · simp only [b2, decide_eq_true h, ↓reduceIte]
      have := hne_imp_add ⟨2, by decide⟩ h; rw [hvals.2.2.1] at this; exact this
    · simp only [b2, decide_eq_false h, Bool.false_eq_true, ↓reduceIte]
      push_neg at h; have := hBt1_ge_min ⟨2, by decide⟩; rw [h, hvals.2.2.1] at this; exact this
  have hb3_prop : if b3 then w.val ⟨3, by omega⟩ + w.val ⟨6, by omega⟩ + w.val ⟨t1 - 1, by omega⟩ ≤ 1 - R - T_tail
      else 1 - w.val ⟨t1, ht1.2⟩ ≤ w.val ⟨3, by omega⟩ + w.val ⟨6, by omega⟩ := by
    by_cases h : Bt1 ⟨3, by decide⟩ ≠ init ⟨3, by decide⟩
    · simp only [b3, decide_eq_true h, ↓reduceIte]
      have := hne_imp_add ⟨3, by decide⟩ h; rw [hvals.2.2.2.1] at this; exact this
    · simp only [b3, decide_eq_false h, Bool.false_eq_true, ↓reduceIte]
      push_neg at h; have := hBt1_ge_min ⟨3, by decide⟩; rw [h, hvals.2.2.2.1] at this; exact this
  have hb4_prop : if b4 then w.val ⟨4, by omega⟩ + w.val ⟨5, by omega⟩ + w.val ⟨t1 - 1, by omega⟩ ≤ 1 - R - T_tail
      else 1 - w.val ⟨t1, ht1.2⟩ ≤ w.val ⟨4, by omega⟩ + w.val ⟨5, by omega⟩ := by
    by_cases h : Bt1 ⟨4, by decide⟩ ≠ init ⟨4, by decide⟩
    · simp only [b4, decide_eq_true h, ↓reduceIte]
      have := hne_imp_add ⟨4, by decide⟩ h; rw [hvals.2.2.2.2] at this; exact this
    · simp only [b4, decide_eq_false h, Bool.false_eq_true, ↓reduceIte]
      push_neg at h; have := hBt1_ge_min ⟨4, by decide⟩; rw [h, hvals.2.2.2.2] at this; exact this
  -- Helper to expand prefix sum and [9, t1) sum
  have hsum_prefix : ∀ (k : ℕ) (hk : k ≤ m),
      ∑ g ∈ Finset.univ.filter (fun g : Fin m => g.val < k), w.val g =
      ∑ i ∈ Finset.range k, (if h : i < m then w.val ⟨i, h⟩ else 0) := by
    intro k hk
    symm
    refine Finset.sum_bij (fun i hi => (⟨i, by have := Finset.mem_range.mp hi; omega⟩ : Fin m))
      (fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hi⟩)
      (fun _ _ _ _ h => congrArg Fin.val h)
      (fun g hg => ⟨g.val, Finset.mem_range.mpr (Finset.mem_filter.mp hg).2, Fin.ext rfl⟩)
      (fun i hi => dif_pos (by have := Finset.mem_range.mp hi; omega))
  have hsum_mid : ∀ (k : ℕ) (hk9 : 9 ≤ k) (hk : k ≤ m),
      ∑ g ∈ Finset.univ.filter (fun g : Fin m => 9 ≤ g.val ∧ g.val < k), w.val g =
      ∑ i ∈ Finset.Ico 9 k, (if h : i < m then w.val ⟨i, h⟩ else 0) := by
    intro k hk9 hk
    symm
    refine Finset.sum_bij (fun i hi => (⟨i, by have := (Finset.mem_Ico.mp hi).2; omega⟩ : Fin m))
      (fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_Ico.mp hi⟩)
      (fun _ _ _ _ h => congrArg Fin.val h)
      (fun g hg => ⟨g.val, Finset.mem_Ico.mpr (Finset.mem_filter.mp hg).2, Fin.ext rfl⟩)
      (fun i hi => dif_pos (by have := (Finset.mem_Ico.mp hi).2; omega))
  -- Dispatch the 4 values t1 ∈ {11, 12, 13, 14}
  rcases ht1_range with rfl | rfl | rfl | rfl
  · -- t1 = 11, n = 15
    let v : Fin 15 → ℝ := fun i => w.val ⟨i.val, by omega⟩
    have hsum15 := hsum_prefix 15 hn_le
    simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hsum15
    repeat rw [dif_pos (by omega)] at hsum15
    have hmid11 := hsum_mid 11 (by omega) (by omega)
    have hIco11 : Finset.Ico 9 11 = {9, 10} := by decide
    rw [hIco11, Finset.sum_pair (by decide)] at hmid11
    repeat rw [dif_pos (by omega)] at hmid11
    rw [hS_init_b, hmid11, hS_card_b] at hS_sum_le
    push_cast at hS_sum_le
    have ht2v : w.val ⟨t2, ht2.2⟩ = w.val ⟨12, by omega⟩ := by congr 1; apply Fin.ext; dsimp only; omega
    have ht3v : w.val ⟨t3, ht3.2⟩ = w.val ⟨13, by omega⟩ := by congr 1; apply Fin.ext; dsimp only; omega
    have ht4v : w.val ⟨t4, ht4.2⟩ = w.val ⟨14, by omega⟩ := by congr 1; apply Fin.ext; dsimp only; omega
    refine halfA_S1_t11_arith v R T_tail hR_pos hT_nonneg (fun i => w.nonneg _)
      (fun i j hij => w.antitone (Fin.mk_le_mk.mpr hij))
      (by dsimp [v]; linarith) (by dsimp [v]; linarith only [h5R4T, ht2v, ht3v, ht4v])
      (by dsimp [v]; linarith only [hC1, ht4v])
      (by dsimp [v]; exact h0_add)
      (by dsimp [v]; have := hp_le ⟨1, by decide⟩; rw [hvals.2.1] at this; exact this)
      (by dsimp [v]; have := hp_le ⟨2, by decide⟩; rw [hvals.2.2.1] at this; exact this)
      (by dsimp [v]; have := hp_le ⟨3, by decide⟩; rw [hvals.2.2.2.1] at this; exact this)
      (by dsimp [v]; have := hp_le ⟨4, by decide⟩; rw [hvals.2.2.2.2] at this; exact this)
      (by dsimp [v]; exact hnotK2_ab)
      (by rcases hdich23 with ⟨_, h⟩ | h
          · left; dsimp [v]; exact h
          · right; dsimp [v]; exact h)
      ?_
    have hcard1 : (if b1 then (1 : ℕ) else 0) + (if b2 then 1 else 0) + (if b3 then 1 else 0) + (if b4 then 1 else 0) ≤ 1 := by
      omega
    clear_value b1 b2 b3 b4
    cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;>
      try simp only [Bool.false_eq_true, ↓reduceIte] at hb1_prop hb2_prop hb3_prop hb4_prop hcard1 hS_sum_le
    all_goals first
      | omega
      | (left; exact ⟨⟨hb1_prop, hb2_prop, hb3_prop, hb4_prop⟩, by dsimp [v]; linarith⟩)
      | (right; left; exact ⟨⟨hb1_prop, hb2_prop, hb3_prop, hb4_prop⟩, by dsimp [v]; linarith⟩)
      | (right; right; left; exact ⟨⟨hb1_prop, hb2_prop, hb3_prop, hb4_prop⟩, by dsimp [v]; linarith⟩)
      | (right; right; right; left; exact ⟨⟨hb1_prop, hb2_prop, hb3_prop, hb4_prop⟩, by dsimp [v]; linarith⟩)
      | (right; right; right; right; exact ⟨⟨hb1_prop, hb2_prop, hb3_prop, hb4_prop⟩, by dsimp [v]; linarith⟩)
  · -- t1 = 12, n = 16
    let v : Fin 16 → ℝ := fun i => w.val ⟨i.val, by omega⟩
    have hsum16 := hsum_prefix 16 hn_le
    simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hsum16
    repeat rw [dif_pos (by omega)] at hsum16
    have hmid12 := hsum_mid 12 (by omega) (by omega)
    have hIco12 : Finset.Ico 9 12 = {9, 10, 11} := by decide
    rw [hIco12, Finset.sum_insert (by decide), Finset.sum_pair (by decide)] at hmid12
    repeat rw [dif_pos (by omega)] at hmid12
    rw [hS_init_b, hmid12, hS_card_b] at hS_sum_le
    push_cast at hS_sum_le
    have ht2v : w.val ⟨t2, ht2.2⟩ = w.val ⟨13, by omega⟩ := by congr 1; apply Fin.ext; dsimp only; omega
    have ht3v : w.val ⟨t3, ht3.2⟩ = w.val ⟨14, by omega⟩ := by congr 1; apply Fin.ext; dsimp only; omega
    have ht4v : w.val ⟨t4, ht4.2⟩ = w.val ⟨15, by omega⟩ := by congr 1; apply Fin.ext; dsimp only; omega
    refine halfA_S1_t12_arith v R T_tail hR_pos hT_nonneg (fun i => w.nonneg _)
      (fun i j hij => w.antitone (Fin.mk_le_mk.mpr hij))
      (by dsimp [v]; linarith) (by dsimp [v]; linarith only [h5R4T, ht2v, ht3v, ht4v])
      (by dsimp [v]; linarith only [hC1, ht4v])
      (by dsimp [v]; exact h0_add)
      (by dsimp [v]; have := hp_le ⟨1, by decide⟩; rw [hvals.2.1] at this; exact this)
      (by dsimp [v]; have := hp_le ⟨2, by decide⟩; rw [hvals.2.2.1] at this; exact this)
      (by dsimp [v]; have := hp_le ⟨3, by decide⟩; rw [hvals.2.2.2.1] at this; exact this)
      (by dsimp [v]; have := hp_le ⟨4, by decide⟩; rw [hvals.2.2.2.2] at this; exact this)
      (by dsimp [v]; exact hnotK2_ab)
      (by rcases hdich23 with ⟨_, h⟩ | h
          · left; dsimp [v]; exact h
          · right; dsimp [v]; exact h)
      b1 b2 b3 b4 hb1_prop hb2_prop hb3_prop hb4_prop (by omega) (by dsimp [v]; linarith)
  · -- t1 = 13, n = 17
    let v : Fin 17 → ℝ := fun i => w.val ⟨i.val, by omega⟩
    have hsum17 := hsum_prefix 17 hn_le
    simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hsum17
    repeat rw [dif_pos (by omega)] at hsum17
    have hmid13 := hsum_mid 13 (by omega) (by omega)
    have hIco13 : Finset.Ico 9 13 = {9, 10, 11, 12} := by decide
    rw [hIco13, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_pair (by decide)] at hmid13
    repeat rw [dif_pos (by omega)] at hmid13
    rw [hS_init_b, hmid13, hS_card_b] at hS_sum_le
    push_cast at hS_sum_le
    have ht2v : w.val ⟨t2, ht2.2⟩ = w.val ⟨14, by omega⟩ := by congr 1; apply Fin.ext; dsimp only; omega
    have ht3v : w.val ⟨t3, ht3.2⟩ = w.val ⟨15, by omega⟩ := by congr 1; apply Fin.ext; dsimp only; omega
    have ht4v : w.val ⟨t4, ht4.2⟩ = w.val ⟨16, by omega⟩ := by congr 1; apply Fin.ext; dsimp only; omega
    refine halfA_S1_t13_arith v R T_tail hR_pos hT_nonneg (fun i => w.nonneg _)
      (fun i j hij => w.antitone (Fin.mk_le_mk.mpr hij))
      (by dsimp [v]; linarith) (by dsimp [v]; linarith only [h5R4T, ht2v, ht3v, ht4v])
      (by dsimp [v]; linarith only [hC1, ht4v])
      (by dsimp [v]; exact h0_add)
      (by dsimp [v]; have := hp_le ⟨1, by decide⟩; rw [hvals.2.1] at this; exact this)
      (by dsimp [v]; have := hp_le ⟨2, by decide⟩; rw [hvals.2.2.1] at this; exact this)
      (by dsimp [v]; have := hp_le ⟨3, by decide⟩; rw [hvals.2.2.2.1] at this; exact this)
      (by dsimp [v]; have := hp_le ⟨4, by decide⟩; rw [hvals.2.2.2.2] at this; exact this)
      (by dsimp [v]; exact hnotK2_ab)
      (by rcases hdich23 with ⟨_, h⟩ | h
          · left; dsimp [v]; exact h
          · right; dsimp [v]; exact h)
      b1 b2 b3 b4 hb1_prop hb2_prop hb3_prop hb4_prop (by omega) (by dsimp [v]; linarith)
  · -- t1 = 14, n = 18
    let v : Fin 18 → ℝ := fun i => w.val ⟨i.val, by omega⟩
    have hsum18 := hsum_prefix 18 hn_le
    simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hsum18
    repeat rw [dif_pos (by omega)] at hsum18
    have hmid14 := hsum_mid 14 (by omega) (by omega)
    have hIco14 : Finset.Ico 9 14 = {9, 10, 11, 12, 13} := by decide
    rw [hIco14, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_pair (by decide)] at hmid14
    repeat rw [dif_pos (by omega)] at hmid14
    rw [hS_init_b, hmid14, hS_card_b] at hS_sum_le
    push_cast at hS_sum_le
    have ht2v : w.val ⟨t2, ht2.2⟩ = w.val ⟨15, by omega⟩ := by congr 1; apply Fin.ext; dsimp only; omega
    have ht3v : w.val ⟨t3, ht3.2⟩ = w.val ⟨16, by omega⟩ := by congr 1; apply Fin.ext; dsimp only; omega
    have ht4v : w.val ⟨t4, ht4.2⟩ = w.val ⟨17, by omega⟩ := by congr 1; apply Fin.ext; dsimp only; omega
    have hdich18 : v 0 + v 16 + v 17 ≤ 1 := by
      rcases hdich23 with ⟨h2, _⟩ | h3
      · dsimp only [n] at h2; omega
      · dsimp [v]; exact h3
    refine halfA_S1_t14_arith v R T_tail hR_pos hT_nonneg (fun i => w.nonneg _)
      (fun i j hij => w.antitone (Fin.mk_le_mk.mpr hij))
      (by dsimp [v]; linarith) (by dsimp [v]; linarith only [h5R4T, ht2v, ht3v, ht4v])
      (by dsimp [v]; linarith only [hC1, ht4v])
      (by dsimp [v]; exact h0_add)
      (by dsimp [v]; have := hp_le ⟨1, by decide⟩; rw [hvals.2.1] at this; exact this)
      (by dsimp [v]; have := hp_le ⟨2, by decide⟩; rw [hvals.2.2.1] at this; exact this)
      (by dsimp [v]; have := hp_le ⟨3, by decide⟩; rw [hvals.2.2.2.1] at this; exact this)
      (by dsimp [v]; have := hp_le ⟨4, by decide⟩; rw [hvals.2.2.2.2] at this; exact this)
      (by dsimp [v]; exact hnotK2_ab) hdich18
      b1 b2 b3 b4 hb1_prop hb2_prop hb3_prop hb4_prop (by dsimp [v]; linarith) ?_
    intro hb1t hb2t hb3t hb4t
    -- When all 5 bundles are in S, each received ≥ 1 of the 5 items {9..13}, so each received EXACTLY 1!
    have hS_univ : S = Finset.univ := by
      apply Finset.eq_of_subset_of_card_le (Finset.subset_univ S)
      rw [hS_card_b, hb1t, hb2t, hb3t, hb4t]; simp
    have hcard_each : ∀ r : Fin 5, (Bt1 r \ init r).card = 1 := by
      have hge1 : ∀ r : Fin 5, 1 ≤ (Bt1 r \ init r).card := by
        intro r
        have hrS : r ∈ S := hS_univ ▸ Finset.mem_univ r
        have hne : Bt1 r ≠ init r := (Finset.mem_filter.mp hrS).2
        have hex : (Bt1 r \ init r).Nonempty := by
          by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hempty
          exact hne (Finset.Subset.antisymm hempty (hinit_sub_t1 r))
        exact Finset.one_le_card.mpr hex
      have hsum5 : ∑ r : Fin 5, (Bt1 r \ init r).card = 5 := by
        have hcard_eq : (Finset.univ.filter (fun g : Fin m => 9 ≤ g.val ∧ g.val < 14)).card = 5 := by
          have hbij : Finset.univ.filter (fun g : Fin m => 9 ≤ g.val ∧ g.val < 14) =
              (Finset.Ico 9 14).attach.image (fun x => ⟨x.1, by have := (Finset.mem_Ico.mp x.2).2; omega⟩) := by
            ext g
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_attach,
              Subtype.exists, Finset.mem_Ico]
            exact ⟨fun hg => ⟨g.val, hg, rfl⟩, fun ⟨k, hk, heq⟩ => by rw [← heq]; exact hk⟩
          rw [hbij, Finset.card_image_of_injective _ (fun x y h => Subtype.ext (congrArg Fin.val h)),
            Finset.card_attach, Nat.card_Ico]
        calc ∑ r : Fin 5, (Bt1 r \ init r).card
            = (Finset.univ.biUnion (fun r : Fin 5 => Bt1 r \ init r)).card :=
              (Finset.card_biUnion (hS_univ ▸ hS_disj)).symm
          _ = (Finset.univ.filter (fun g : Fin m => 9 ≤ g.val ∧ g.val < 14)).card := by
              rw [← hS_univ, hS_part]
          _ = 5 := hcard_eq
      intro r
      by_contra hne1
      have hge2 : 2 ≤ (Bt1 r \ init r).card := by have := hge1 r; omega
      have hsum_ge6 : 6 ≤ ∑ r' : Fin 5, (Bt1 r' \ init r').card := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r)]
        have hrest : 4 ≤ ∑ r' ∈ Finset.univ.erase r, (Bt1 r' \ init r').card := by
          calc 4 = ∑ _r' ∈ Finset.univ.erase r, 1 := by simp [Finset.card_erase_of_mem]
            _ ≤ ∑ r' ∈ Finset.univ.erase r, (Bt1 r' \ init r').card :=
                Finset.sum_le_sum (fun r' _ => hge1 r')
        omega
      omega
    -- Items 9 and 10 both lie in ⋃ (Bt1 r \ init r); since Bt1 0 \ init 0 has card 1, at least one is in some k ∈ {1..4}!
    have h9_in : (⟨9, by omega⟩ : Fin m) ∈ Finset.univ.biUnion (fun r : Fin 5 => Bt1 r \ init r) := by
      rw [← hS_univ, ← hS_part]; simp
    have h10_in : (⟨10, by omega⟩ : Fin m) ∈ Finset.univ.biUnion (fun r : Fin 5 => Bt1 r \ init r) := by
      rw [← hS_univ, ← hS_part]; simp
    obtain ⟨r9, _, hr9⟩ := Finset.mem_biUnion.mp h9_in
    obtain ⟨r10, _, hr10⟩ := Finset.mem_biUnion.mp h10_in
    have hex_k : ∃ k : Fin 5, k ≠ ⟨0, hk5⟩ ∧ ∃ g ∈ Bt1 k \ init k, g.val ≤ 10 := by
      by_cases h90 : r9 = ⟨0, hk5⟩
      · have h10_ne0 : r10 ≠ ⟨0, hk5⟩ := by
          intro h100
          have hc1 := hcard_each ⟨0, hk5⟩
          rw [Finset.card_eq_one] at hc1
          obtain ⟨x, hx⟩ := hc1
          have h9x : (⟨9, by omega⟩ : Fin m) = x := Finset.mem_singleton.mp (hx ▸ h90 ▸ hr9)
          have h10x : (⟨10, by omega⟩ : Fin m) = x := Finset.mem_singleton.mp (hx ▸ h100 ▸ hr10)
          have : (9 : ℕ) = 10 := congrArg Fin.val (h9x.trans h10x.symm)
          omega
        exact ⟨r10, h10_ne0, ⟨10, by omega⟩, hr10, le_rfl⟩
      · exact ⟨r9, h90, ⟨9, by omega⟩, hr9, by dsimp; omega⟩
    obtain ⟨k, hk0, g, hg_sdiff, hg10⟩ := hex_k
    have hsub_k : insert g (init k) ⊆ Bt1 k :=
      Finset.insert_subset_iff.mpr ⟨(Finset.mem_sdiff.mp hg_sdiff).1, hinit_sub_t1 k⟩
    have hval_k : bundleVal w.val (init k) + w.val ⟨10, by omega⟩ ≤ 1 - R - T_tail := by
      have h1 : bundleVal w.val (insert g (init k)) ≤ bundleVal w.val (Bt1 k) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub_k (fun x _ _ => w.nonneg x)
      unfold bundleVal at h1; rw [Finset.sum_insert (Finset.mem_sdiff.mp hg_sdiff).2] at h1
      have hgv := hanti g.val 10 g.isLt (by omega) hg10
      have hle := hBt1_le k; unfold bundleVal at hle ⊢; linarith
    fin_cases k
    · dsimp only at hk0; exact absurd rfl hk0
    · left; dsimp only at hval_k; rw [hvals.2.1] at hval_k; exact hval_k
    · right; left; dsimp only at hval_k; rw [hvals.2.2.1] at hval_k; exact hval_k
    · right; right; left; dsimp only at hval_k; rw [hvals.2.2.2.1] at hval_k; exact hval_k
    · right; right; right; dsimp only at hval_k; rw [hvals.2.2.2.2] at hval_k; exact hval_k

/-! ### Three 6-cell exclusion helpers for `halfA_not_S1` -/

/-- If `1 < v_a + v_b` (`a < b < m`), then items `{0..a}` lie in `a + 1` distinct cells of the
    6-cell unit witness that contain no item from `{a+1..b}`; hence
    `∑_{a < j ≤ b} v_j ≤ 5 - a`. -/
private lemma prefix_exclusion_sum {m : ℕ} (w : UnitWitness m 6) (a b : ℕ)
    (hab : a < b) (hbm : b < m)
    (hgt : 1 < w.val ⟨a, by omega⟩ + w.val ⟨b, by omega⟩) :
    (∑ g ∈ Finset.univ.filter (fun x : Fin m => a < x.val ∧ x.val ≤ b), w.val g) ≤ (5 - a : ℝ) := by
  have hanti : ∀ i j (hi : i < m) (hj : j < m), i ≤ j → w.val ⟨j, hj⟩ ≤ w.val ⟨i, hi⟩ :=
    fun i j hi hj hij => w.antitone (Fin.mk_le_mk.mpr hij)
  let top : Finset (Fin m) := Finset.univ.filter (fun x : Fin m => x.val ≤ a)
  let mid : Finset (Fin m) := Finset.univ.filter (fun x : Fin m => a < x.val ∧ x.val ≤ b)
  let S_hi : Finset (Fin 6) := top.image w.cellOf
  have htop_inj : Set.InjOn w.cellOf (top : Set (Fin m)) := by
    intro x hx y hy hxy
    by_contra hne
    have hxv : x.val ≤ a := (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2
    have hyv : y.val ≤ a := (Finset.mem_filter.mp (Finset.mem_coe.mp hy)).2
    have hsum : w.val x + w.val y ≤ 1 := w.sum_pair_le_one_of_same_cell hne hxy
    have hvx : w.val ⟨a, by omega⟩ ≤ w.val x := hanti x.val a x.isLt (by omega) hxv
    have hvy : w.val ⟨b, by omega⟩ ≤ w.val y := hanti y.val b y.isLt (by omega) (by omega)
    linarith
  have htop_card : top.card = a + 1 := by
    have hbij : top = (Finset.range (a + 1)).attach.image
        (fun i => (⟨i.1, by have := Finset.mem_range.mp i.2; omega⟩ : Fin m)) := by
      ext x; simp only [top, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_attach, true_and, Subtype.exists]
      constructor
      · intro hx; exact ⟨x.val, Finset.mem_range.mpr (by omega), rfl⟩
      · rintro ⟨i, hi, rfl⟩; exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [hbij, Finset.card_image_of_injective]
    · rw [Finset.card_attach, Finset.card_range]
    · intro i j hij; exact Subtype.ext (congrArg Fin.val hij)
  have hShi_card : S_hi.card = a + 1 := by
    rw [Finset.card_image_of_injOn htop_inj, htop_card]
  have ha_le5 : a + 1 ≤ 6 := by
    have hle : S_hi.card ≤ (Finset.univ : Finset (Fin 6)).card := Finset.card_le_univ S_hi
    simp only [Finset.card_univ, Fintype.card_fin] at hle; omega
  have hmid_cell : ∀ g ∈ mid, w.cellOf g ∈ (Finset.univ : Finset (Fin 6)) \ S_hi := by
    intro g hg
    rw [Finset.mem_sdiff]
    refine ⟨Finset.mem_univ _, ?_⟩
    intro hmem
    obtain ⟨x, hx, hcx⟩ := Finset.mem_image.mp hmem
    have hxv : x.val ≤ a := (Finset.mem_filter.mp hx).2
    have hgv := (Finset.mem_filter.mp hg).2
    have hne : x ≠ g := fun h => by subst h; omega
    have hsum : w.val x + w.val g ≤ 1 := w.sum_pair_le_one_of_same_cell hne hcx
    have hvx : w.val ⟨a, by omega⟩ ≤ w.val x := hanti x.val a x.isLt (by omega) hxv
    have hvg : w.val ⟨b, by omega⟩ ≤ w.val g := hanti g.val b g.isLt (by omega) hgv.2
    linarith
  have hsub_biU : mid ⊆ ((Finset.univ : Finset (Fin 6)) \ S_hi).biUnion w.cell := by
    intro g hg
    exact Finset.mem_biUnion.mpr ⟨w.cellOf g, hmid_cell g hg, w.mem_cellOf g⟩
  calc ∑ g ∈ mid, w.val g
      ≤ ∑ g ∈ ((Finset.univ : Finset (Fin 6)) \ S_hi).biUnion w.cell, w.val g :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub_biU (fun g _ _ => w.nonneg g)
    _ = ∑ c ∈ (Finset.univ : Finset (Fin 6)) \ S_hi, ∑ g ∈ w.cell c, w.val g :=
        Finset.sum_biUnion (fun c1 _ c2 _ hne => w.cell_part.1 c1 c2 hne)
    _ = ∑ c ∈ (Finset.univ : Finset (Fin 6)) \ S_hi, (1 : ℝ) := by
        refine Finset.sum_congr rfl (fun c _ => w.cell_val c)
    _ = (((Finset.univ : Finset (Fin 6)) \ S_hi).card : ℝ) := by simp
    _ = (5 - a : ℝ) := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ S_hi)]
        simp only [Finset.card_univ, Fintype.card_fin, hShi_card]
        have hnat : 6 - (a + 1) = 5 - a := by omega
        rw [hnat, Nat.cast_sub (by omega : a ≤ 5)]
        norm_num

/-- Two-tier 6-cell exclusion: if `a < c ≤ 4`, `12 - a ≤ m`, `1 < v_a + v_{11-a}`, and
    `1 < v_c + v_{9-c}`, then `v_{9-c} + v_{10-a} + v_{11-a} ≤ 1`. -/
private lemma two_tier_exclusion {m : ℕ} (w : UnitWitness m 6) (a c : ℕ)
    (hac : a < c) (hc4 : c ≤ 4) (hm : 12 - a ≤ m)
    (h1 : 1 < w.val ⟨a, by omega⟩ + w.val ⟨11 - a, by omega⟩)
    (h2 : 1 < w.val ⟨c, by omega⟩ + w.val ⟨9 - c, by omega⟩) :
    w.val ⟨9 - c, by omega⟩ + w.val ⟨10 - a, by omega⟩ + w.val ⟨11 - a, by omega⟩ ≤ 1 := by
  have hanti : ∀ i j (hi : i < m) (hj : j < m), i ≤ j → w.val ⟨j, hj⟩ ≤ w.val ⟨i, hi⟩ :=
    fun i j hi hj hij => w.antitone (Fin.mk_le_mk.mpr hij)
  have hcell_pair_le : ∀ x y : Fin m, x ≠ y → w.cellOf x = w.cellOf y → w.val x + w.val y ≤ 1 :=
    fun _ _ hne hxy => w.sum_pair_le_one_of_same_cell hne hxy
  let top1 : Finset (Fin m) := Finset.univ.filter (fun x : Fin m => x.val ≤ a)
  let top2 : Finset (Fin m) := Finset.univ.filter (fun x : Fin m => a < x.val ∧ x.val ≤ c)
  let T : Finset (Fin m) := Finset.univ.filter (fun x : Fin m => a < x.val ∧ x.val ≤ 11 - a)
  let T' : Finset (Fin m) := Finset.univ.filter (fun x : Fin m => c < x.val ∧ x.val ≤ 9 - c)
  let S1 : Finset (Fin 6) := top1.image w.cellOf
  let S2 : Finset (Fin 6) := top2.image w.cellOf
  let U : Finset (Fin 6) := Finset.univ \ S1
  let U' : Finset (Fin 6) := U \ S2
  have hcard_range : ∀ lo hi : ℕ, hi < m →
      (Finset.univ.filter (fun x : Fin m => lo ≤ x.val ∧ x.val ≤ hi)).card = hi + 1 - lo := by
    intro lo hi hhi
    have hbij : Finset.univ.filter (fun x : Fin m => lo ≤ x.val ∧ x.val ≤ hi) =
        (Finset.Icc lo hi).attach.image
          (fun i => (⟨i.1, by have := (Finset.mem_Icc.mp i.2).2; omega⟩ : Fin m)) := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_attach, true_and, Subtype.exists, Finset.mem_Icc]
      constructor
      · intro hx; exact ⟨x.val, hx, rfl⟩
      · rintro ⟨i, hi', rfl⟩; exact hi'
    rw [hbij, Finset.card_image_of_injective]
    · rw [Finset.card_attach, Nat.card_Icc]
    · intro i j hij; exact Subtype.ext (congrArg Fin.val hij)
  have htop1_card : top1.card = a + 1 := by
    have heq : top1 = Finset.univ.filter (fun x : Fin m => 0 ≤ x.val ∧ x.val ≤ a) := by
      ext x; simp [top1]
    rw [heq, hcard_range 0 a (by omega)]; omega
  have htop2_card : top2.card = c - a := by
    have heq : top2 = Finset.univ.filter (fun x : Fin m => a + 1 ≤ x.val ∧ x.val ≤ c) := by
      ext x; simp only [top2, Finset.mem_filter, Finset.mem_univ, true_and]; omega
    rw [heq, hcard_range (a + 1) c (by omega)]; omega
  have hT_card : T.card = 11 - 2 * a := by
    have heq : T = Finset.univ.filter (fun x : Fin m => a + 1 ≤ x.val ∧ x.val ≤ 11 - a) := by
      ext x; simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]; omega
    rw [heq, hcard_range (a + 1) (11 - a) (by omega)]; omega
  have hT'_card : T'.card = 9 - 2 * c := by
    have heq : T' = Finset.univ.filter (fun x : Fin m => c + 1 ≤ x.val ∧ x.val ≤ 9 - c) := by
      ext x; simp only [T', Finset.mem_filter, Finset.mem_univ, true_and]; omega
    rw [heq, hcard_range (c + 1) (9 - c) (by omega)]; omega
  have htop1_inj : Set.InjOn w.cellOf (top1 : Set (Fin m)) := by
    intro x hx y hy hxy; by_contra hne
    have hxv := (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2
    have hyv := (Finset.mem_filter.mp (Finset.mem_coe.mp hy)).2
    linarith [hcell_pair_le x y hne hxy, hanti x.val a x.isLt (by omega) hxv,
      hanti y.val (11 - a) y.isLt (by omega) (by omega)]
  have htop2_inj : Set.InjOn w.cellOf (top2 : Set (Fin m)) := by
    intro x hx y hy hxy; by_contra hne
    have hxv := (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2
    have hyv := (Finset.mem_filter.mp (Finset.mem_coe.mp hy)).2
    linarith [hcell_pair_le x y hne hxy, hanti x.val c x.isLt (by omega) hxv.2,
      hanti y.val (9 - c) y.isLt (by omega) (by omega)]
  have hS1_card : S1.card = a + 1 := by rw [Finset.card_image_of_injOn htop1_inj, htop1_card]
  have hS2_card : S2.card = c - a := by rw [Finset.card_image_of_injOn htop2_inj, htop2_card]
  have hT_in_U : ∀ g ∈ T, w.cellOf g ∈ U := by
    intro g hg
    rw [Finset.mem_sdiff]; refine ⟨Finset.mem_univ _, ?_⟩
    intro hmem; obtain ⟨x, hx, hcx⟩ := Finset.mem_image.mp hmem
    have hxv := (Finset.mem_filter.mp hx).2
    have hgv := (Finset.mem_filter.mp hg).2
    have hne : x ≠ g := fun h => by subst h; omega
    linarith [hcell_pair_le x g hne hcx, hanti x.val a x.isLt (by omega) hxv,
      hanti g.val (11 - a) g.isLt (by omega) hgv.2]
  have hS2_sub_U : S2 ⊆ U := by
    intro q hq; obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hq
    exact hT_in_U g (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (Finset.mem_filter.mp hg).2.1, by have := (Finset.mem_filter.mp hg).2.2; omega⟩)
  have hT'_in_U' : ∀ g ∈ T', w.cellOf g ∈ U' := by
    intro g hg
    rw [Finset.mem_sdiff]
    refine ⟨hT_in_U g (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      by have := (Finset.mem_filter.mp hg).2.1; omega,
      by have := (Finset.mem_filter.mp hg).2.2; omega⟩), ?_⟩
    intro hmem; obtain ⟨x, hx, hcx⟩ := Finset.mem_image.mp hmem
    have hxv := (Finset.mem_filter.mp hx).2
    have hgv := (Finset.mem_filter.mp hg).2
    have hne : x ≠ g := fun h => by subst h; omega
    linarith [hcell_pair_le x g hne hcx, hanti x.val c x.isLt (by omega) hxv.2,
      hanti g.val (9 - c) g.isLt (by omega) hgv.2]
  have hU_card : U.card = 5 - a := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ S1)]
    simp only [Finset.card_univ, Fintype.card_fin, hS1_card]; omega
  have hU'_card : U'.card = 5 - c := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hS2_sub_U, hU_card, hS2_card]; omega
  -- Case 1: some cell q ∈ U' has ≥ 3 items of T'
  by_cases h3T' : ∃ q ∈ U', 3 ≤ (T'.filter (fun g => w.cellOf g = q)).card
  · obtain ⟨q, _, hq3⟩ := h3T'
    let S := T'.filter (fun g => w.cellOf g = q)
    have hS_sub : S ⊆ w.cell q := fun g hg =>
      (Finset.mem_filter.mp hg).2 ▸ w.mem_cellOf g
    have hS_le : ∑ g ∈ S, w.val g ≤ 1 := by
      calc ∑ g ∈ S, w.val g ≤ ∑ g ∈ w.cell q, w.val g :=
            Finset.sum_le_sum_of_subset_of_nonneg hS_sub (fun g _ _ => w.nonneg g)
        _ = 1 := w.cell_val q
    have hS_ge : 3 * w.val ⟨9 - c, by omega⟩ ≤ ∑ g ∈ S, w.val g := by
      have hge1 : ∀ g ∈ S, w.val ⟨9 - c, by omega⟩ ≤ w.val g := fun g hg =>
        hanti g.val (9 - c) g.isLt (by omega) (Finset.mem_filter.mp (Finset.mem_filter.mp hg).1).2.2
      calc 3 * w.val ⟨9 - c, by omega⟩
          ≤ (S.card : ℝ) * w.val ⟨9 - c, by omega⟩ := by
            nlinarith [show (3 : ℝ) ≤ (S.card : ℝ) by exact_mod_cast hq3,
              w.nonneg ⟨9 - c, by omega⟩]
        _ = ∑ _g ∈ S, w.val ⟨9 - c, by omega⟩ := by simp
        _ ≤ ∑ g ∈ S, w.val g := Finset.sum_le_sum hge1
    have h10 : w.val ⟨10 - a, by omega⟩ ≤ w.val ⟨9 - c, by omega⟩ :=
      hanti (9 - c) (10 - a) (by omega) (by omega) (by omega)
    have h11 : w.val ⟨11 - a, by omega⟩ ≤ w.val ⟨9 - c, by omega⟩ :=
      hanti (9 - c) (11 - a) (by omega) (by omega) (by omega)
    linarith
  · push_neg at h3T'
    -- Every cell q ∈ U' has ≤ 2 items of T', hence ≥ 1 item of T' (since |T'| = 9 - 2c > 2(4-c))
    have hT'_sum : ∑ q ∈ U', (T'.filter (fun g => w.cellOf g = q)).card = T'.card := by
      have hbiU : T' = U'.biUnion (fun q => T'.filter (fun g => w.cellOf g = q)) := by
        ext g; simp only [Finset.mem_biUnion, Finset.mem_filter]
        exact ⟨fun hg => ⟨w.cellOf g, hT'_in_U' g hg, hg, rfl⟩, fun ⟨_, _, hg, _⟩ => hg⟩
      conv_rhs => rw [hbiU]
      rw [Finset.card_biUnion]
      intro q1 _ q2 _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro g hg1 hg2
      exact hne ((Finset.mem_filter.mp hg1).2.symm.trans (Finset.mem_filter.mp hg2).2)
    have hU'_has_one : ∀ q ∈ U', ∃ x ∈ T, w.cellOf x = q ∧ x.val ≤ 9 - c := by
      intro q hq
      by_contra hnone
      have hq0 : (T'.filter (fun g => w.cellOf g = q)).card = 0 := by
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro g hg
        have hgT' := (Finset.mem_filter.mp hg).1
        have hgc := (Finset.mem_filter.mp hg).2
        have hgv := (Finset.mem_filter.mp hgT').2
        exact hnone ⟨g, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, by omega⟩, hgc, hgv.2⟩
      have hle : ∑ q' ∈ U', (T'.filter (fun g => w.cellOf g = q')).card ≤ 2 * (U'.card - 1) := by
        rw [← Finset.add_sum_erase _ _ hq, hq0, zero_add]
        calc ∑ q' ∈ U'.erase q, (T'.filter (fun g => w.cellOf g = q')).card
            ≤ ∑ _q' ∈ U'.erase q, 2 := Finset.sum_le_sum (fun q' hq' =>
              Nat.lt_succ_iff.mp (h3T' q' (Finset.mem_of_mem_erase hq')))
          _ = 2 * (U'.erase q).card := by simp [mul_comm]
          _ = 2 * (U'.card - 1) := by rw [Finset.card_erase_of_mem hq]
      omega
    -- Every cell q ∈ U has at least one item x ∈ T with x ≤ 9 - c
    have hU_has_one : ∀ q ∈ U, ∃ x ∈ T, w.cellOf x = q ∧ x.val ≤ 9 - c := by
      intro q hq
      by_cases hqS2 : q ∈ S2
      · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hqS2
        have hxv := (Finset.mem_filter.mp hx).2
        exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxv.1, by omega⟩, rfl, by omega⟩
      · exact hU'_has_one q (Finset.mem_sdiff.mpr ⟨hq, hqS2⟩)
    -- By pigeonhole on T (11 - 2a items) in U (5 - a cells), some q ∈ U has ≥ 3 items of T
    have hT_sum : ∑ q ∈ U, (T.filter (fun g => w.cellOf g = q)).card = T.card := by
      have hbiU : T = U.biUnion (fun q => T.filter (fun g => w.cellOf g = q)) := by
        ext g; simp only [Finset.mem_biUnion, Finset.mem_filter]
        exact ⟨fun hg => ⟨w.cellOf g, hT_in_U g hg, hg, rfl⟩, fun ⟨_, _, hg, _⟩ => hg⟩
      conv_rhs => rw [hbiU]
      rw [Finset.card_biUnion]
      intro q1 _ q2 _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro g hg1 hg2
      exact hne ((Finset.mem_filter.mp hg1).2.symm.trans (Finset.mem_filter.mp hg2).2)
    have hex_q3 : ∃ q ∈ U, 3 ≤ (T.filter (fun g => w.cellOf g = q)).card := by
      by_contra hall; push_neg at hall
      have hle : ∑ q ∈ U, (T.filter (fun g => w.cellOf g = q)).card ≤ 2 * U.card := by
        calc ∑ q ∈ U, (T.filter (fun g => w.cellOf g = q)).card
            ≤ ∑ _q ∈ U, 2 := Finset.sum_le_sum (fun q hq => Nat.lt_succ_iff.mp (hall q hq))
          _ = 2 * U.card := by simp [mul_comm]
      omega
    obtain ⟨q, hqU, hq3⟩ := hex_q3
    obtain ⟨x, hxT, hxq, hxv⟩ := hU_has_one q hqU
    let S := T.filter (fun g => w.cellOf g = q)
    have hxS : x ∈ S := Finset.mem_filter.mpr ⟨hxT, hxq⟩
    have hS_sub_cell : S ⊆ w.cell q := fun g hg =>
      (Finset.mem_filter.mp hg).2 ▸ w.mem_cellOf g
    have hS_le : ∑ g ∈ S, w.val g ≤ 1 := by
      calc ∑ g ∈ S, w.val g ≤ ∑ g ∈ w.cell q, w.val g :=
            Finset.sum_le_sum_of_subset_of_nonneg hS_sub_cell (fun g _ _ => w.nonneg g)
        _ = 1 := w.cell_val q
    have hS_erase_card : 2 ≤ (S.erase x).card := by
      rw [Finset.card_erase_of_mem hxS]; dsimp only [S] at hq3 ⊢; omega
    have hS_erase_bound : ∀ g ∈ S.erase x, g.val < 12 - a := fun g hg => by
      have := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_of_mem_erase hg)).1).2.2; omega
    have htail2 := sum_ge_tail_of_card w (S := S.erase x) (n := 12 - a) (k := 2)
      (by omega) (by omega) hS_erase_bound hS_erase_card
    have htail2_exp : (∑ j ∈ Finset.range 2, w.val ⟨12 - a - 1 - j, by omega⟩) =
        w.val ⟨11 - a, by omega⟩ + w.val ⟨10 - a, by omega⟩ := by
      rw [Finset.sum_range_succ, Finset.sum_range_one]
      have h10 : (⟨12 - a - 1 - 1, by omega⟩ : Fin m) = ⟨10 - a, by omega⟩ := Fin.ext (by dsimp; omega)
      have h11 : (⟨12 - a - 1 - 0, by omega⟩ : Fin m) = ⟨11 - a, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [h10, h11]
    rw [htail2_exp] at htail2
    have hvx : w.val ⟨9 - c, by omega⟩ ≤ w.val x := hanti x.val (9 - c) x.isLt (by omega) hxv
    have hsum_split : w.val x + ∑ g ∈ S.erase x, w.val g = ∑ g ∈ S, w.val g :=
      Finset.add_sum_erase S w.val hxS
    dsimp only [bundleVal] at htail2
    linarith

/-- Next-tier 6-cell exclusion: if `a ≤ 3`, `12 - a ≤ m`, and `1 < v_a + v_{11-a}`, then
    `v_{a+1} + v_{9-a} ≤ 1 ∨ v_{a+1} + v_{10-a} + v_{11-a} ≤ 1 ∨ v_{8-a} + v_{9-a} + v_{11-a} ≤ 1`. -/
private lemma next_tier_exclusion {m : ℕ} (w : UnitWitness m 6) (a : ℕ)
    (ha : a ≤ 3) (hm : 12 - a ≤ m)
    (h1 : 1 < w.val ⟨a, by omega⟩ + w.val ⟨11 - a, by omega⟩) :
    w.val ⟨a + 1, by omega⟩ + w.val ⟨9 - a, by omega⟩ ≤ 1 ∨
    w.val ⟨a + 1, by omega⟩ + w.val ⟨10 - a, by omega⟩ + w.val ⟨11 - a, by omega⟩ ≤ 1 ∨
    w.val ⟨8 - a, by omega⟩ + w.val ⟨9 - a, by omega⟩ + w.val ⟨11 - a, by omega⟩ ≤ 1 := by
  by_cases hle : w.val ⟨a + 1, by omega⟩ + w.val ⟨9 - a, by omega⟩ ≤ 1
  · exact Or.inl hle
  right
  push_neg at hle
  have hanti : ∀ i j (hi : i < m) (hj : j < m), i ≤ j → w.val ⟨j, hj⟩ ≤ w.val ⟨i, hi⟩ :=
    fun i j hi hj hij => w.antitone (Fin.mk_le_mk.mpr hij)
  have hcell_pair_le : ∀ x y : Fin m, x ≠ y → w.cellOf x = w.cellOf y → w.val x + w.val y ≤ 1 :=
    fun _ _ hne hxy => w.sum_pair_le_one_of_same_cell hne hxy
  let top1 : Finset (Fin m) := Finset.univ.filter (fun x : Fin m => x.val ≤ a)
  let T : Finset (Fin m) := Finset.univ.filter (fun x : Fin m => a < x.val ∧ x.val ≤ 11 - a)
  let T' : Finset (Fin m) := Finset.univ.filter (fun x : Fin m => a + 1 < x.val ∧ x.val ≤ 9 - a)
  let S1 : Finset (Fin 6) := top1.image w.cellOf
  let U : Finset (Fin 6) := Finset.univ \ S1
  let q0 : Fin 6 := w.cellOf ⟨a + 1, by omega⟩
  let U' : Finset (Fin 6) := U.erase q0
  have hcard_range : ∀ lo hi : ℕ, hi < m →
      (Finset.univ.filter (fun x : Fin m => lo ≤ x.val ∧ x.val ≤ hi)).card = hi + 1 - lo := by
    intro lo hi hhi
    have hbij : Finset.univ.filter (fun x : Fin m => lo ≤ x.val ∧ x.val ≤ hi) =
        (Finset.Icc lo hi).attach.image
          (fun i => (⟨i.1, by have := (Finset.mem_Icc.mp i.2).2; omega⟩ : Fin m)) := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_attach, true_and, Subtype.exists, Finset.mem_Icc]
      constructor
      · intro hx; exact ⟨x.val, hx, rfl⟩
      · rintro ⟨i, hi', rfl⟩; exact hi'
    rw [hbij, Finset.card_image_of_injective]
    · rw [Finset.card_attach, Nat.card_Icc]
    · intro i j hij; exact Subtype.ext (congrArg Fin.val hij)
  have htop1_card : top1.card = a + 1 := by
    have heq : top1 = Finset.univ.filter (fun x : Fin m => 0 ≤ x.val ∧ x.val ≤ a) := by
      ext x; simp [top1]
    rw [heq, hcard_range 0 a (by omega)]; omega
  have hT_card : T.card = 11 - 2 * a := by
    have heq : T = Finset.univ.filter (fun x : Fin m => a + 1 ≤ x.val ∧ x.val ≤ 11 - a) := by
      ext x; simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]; omega
    rw [heq, hcard_range (a + 1) (11 - a) (by omega)]; omega
  have hT'_card : T'.card = 8 - 2 * a := by
    have heq : T' = Finset.univ.filter (fun x : Fin m => a + 2 ≤ x.val ∧ x.val ≤ 9 - a) := by
      ext x; simp only [T', Finset.mem_filter, Finset.mem_univ, true_and]; omega
    rw [heq, hcard_range (a + 2) (9 - a) (by omega)]; omega
  have htop1_inj : Set.InjOn w.cellOf (top1 : Set (Fin m)) := by
    intro x hx y hy hxy; by_contra hne
    have hxv := (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2
    have hyv := (Finset.mem_filter.mp (Finset.mem_coe.mp hy)).2
    linarith [hcell_pair_le x y hne hxy, hanti x.val a x.isLt (by omega) hxv,
      hanti y.val (11 - a) y.isLt (by omega) (by omega)]
  have hS1_card : S1.card = a + 1 := by rw [Finset.card_image_of_injOn htop1_inj, htop1_card]
  have hU_card : U.card = 5 - a := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ S1)]
    simp only [Finset.card_univ, Fintype.card_fin, hS1_card]; omega
  have hT_in_U : ∀ g ∈ T, w.cellOf g ∈ U := by
    intro g hg
    rw [Finset.mem_sdiff]; refine ⟨Finset.mem_univ _, ?_⟩
    intro hmem; obtain ⟨x, hx, hcx⟩ := Finset.mem_image.mp hmem
    have hxv := (Finset.mem_filter.mp hx).2
    have hgv := (Finset.mem_filter.mp hg).2
    have hne : x ≠ g := fun h => by subst h; omega
    linarith [hcell_pair_le x g hne hcx, hanti x.val a x.isLt (by omega) hxv,
      hanti g.val (11 - a) g.isLt (by omega) hgv.2]
  have hq0_in_U : q0 ∈ U :=
    hT_in_U ⟨a + 1, by omega⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, by dsimp; omega⟩)
  have hU'_card : U'.card = 4 - a := by
    rw [Finset.card_erase_of_mem hq0_in_U, hU_card]; omega
  have hT'_in_U' : ∀ g ∈ T', w.cellOf g ∈ U' := by
    intro g hg
    rw [Finset.mem_erase]
    refine ⟨?_, hT_in_U g (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      by have := (Finset.mem_filter.mp hg).2.1; omega,
      by have := (Finset.mem_filter.mp hg).2.2; omega⟩)⟩
    intro hcq0
    have hgv := (Finset.mem_filter.mp hg).2
    have hne : (⟨a + 1, by omega⟩ : Fin m) ≠ g := fun h => by
      have : a + 1 = g.val := congrArg Fin.val h; omega
    linarith [hcell_pair_le ⟨a + 1, by omega⟩ g hne hcq0.symm,
      hanti g.val (9 - a) g.isLt (by omega) hgv.2]
  -- Case A: q0 has ≥ 3 items of T
  by_cases hq0_3 : 3 ≤ (T.filter (fun g => w.cellOf g = q0)).card
  · left
    let S := T.filter (fun g => w.cellOf g = q0)
    have hxS : (⟨a + 1, by omega⟩ : Fin m) ∈ S :=
      Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, by dsimp; omega⟩, rfl⟩
    have hS_sub : S ⊆ w.cell q0 := fun g hg =>
      (Finset.mem_filter.mp hg).2 ▸ w.mem_cellOf g
    have hS_le : ∑ g ∈ S, w.val g ≤ 1 := by
      calc ∑ g ∈ S, w.val g ≤ ∑ g ∈ w.cell q0, w.val g :=
            Finset.sum_le_sum_of_subset_of_nonneg hS_sub (fun g _ _ => w.nonneg g)
        _ = 1 := w.cell_val q0
    have hS_er_card : 2 ≤ (S.erase ⟨a + 1, by omega⟩).card := by
      rw [Finset.card_erase_of_mem hxS]; dsimp only [S] at hq0_3 ⊢; omega
    have hS_er_bound : ∀ g ∈ S.erase ⟨a + 1, by omega⟩, g.val < 12 - a := fun g hg => by
      have := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_of_mem_erase hg)).1).2.2; omega
    have htail2 := sum_ge_tail_of_card w (S := S.erase ⟨a + 1, by omega⟩) (n := 12 - a) (k := 2)
      (by omega) (by omega) hS_er_bound hS_er_card
    have htail2_exp : (∑ j ∈ Finset.range 2, w.val ⟨12 - a - 1 - j, by omega⟩) =
        w.val ⟨11 - a, by omega⟩ + w.val ⟨10 - a, by omega⟩ := by
      rw [Finset.sum_range_succ, Finset.sum_range_one]
      have h10 : (⟨12 - a - 1 - 1, by omega⟩ : Fin m) = ⟨10 - a, by omega⟩ := Fin.ext (by dsimp; omega)
      have h11 : (⟨12 - a - 1 - 0, by omega⟩ : Fin m) = ⟨11 - a, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [h10, h11]
    rw [htail2_exp] at htail2
    have hsum_split := Finset.add_sum_erase S w.val hxS
    dsimp only [bundleVal] at htail2
    linarith
  · right
    push_neg at hq0_3
    -- Case B1: some q ∈ U' has ≥ 3 items of T'
    by_cases h3T' : ∃ q ∈ U', 3 ≤ (T'.filter (fun g => w.cellOf g = q)).card
    · obtain ⟨q, _, hq3⟩ := h3T'
      let S := T'.filter (fun g => w.cellOf g = q)
      have hS_sub : S ⊆ w.cell q := fun g hg =>
        (Finset.mem_filter.mp hg).2 ▸ w.mem_cellOf g
      have hS_le : ∑ g ∈ S, w.val g ≤ 1 := by
        calc ∑ g ∈ S, w.val g ≤ ∑ g ∈ w.cell q, w.val g :=
              Finset.sum_le_sum_of_subset_of_nonneg hS_sub (fun g _ _ => w.nonneg g)
          _ = 1 := w.cell_val q
      have hS_bound : ∀ g ∈ S, g.val < 10 - a := fun g hg => by
        have := (Finset.mem_filter.mp (Finset.mem_filter.mp hg).1).2.2; omega
      have htail3 := sum_ge_tail_of_card w (S := S) (n := 10 - a) (k := 3)
        (by omega) (by omega) hS_bound hq3
      have htail3_exp : (∑ j ∈ Finset.range 3, w.val ⟨10 - a - 1 - j, by omega⟩) =
          w.val ⟨9 - a, by omega⟩ + w.val ⟨8 - a, by omega⟩ + w.val ⟨7 - a, by omega⟩ := by
        rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
        have h9 : (⟨10 - a - 1 - 0, by omega⟩ : Fin m) = ⟨9 - a, by omega⟩ := Fin.ext (by dsimp; omega)
        have h8 : (⟨10 - a - 1 - 1, by omega⟩ : Fin m) = ⟨8 - a, by omega⟩ := Fin.ext (by dsimp; omega)
        have h7 : (⟨10 - a - 1 - 2, by omega⟩ : Fin m) = ⟨7 - a, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [h9, h8, h7]
      rw [htail3_exp] at htail3
      have h7_11 : w.val ⟨11 - a, by omega⟩ ≤ w.val ⟨7 - a, by omega⟩ :=
        hanti (7 - a) (11 - a) (by omega) (by omega) (by omega)
      dsimp only [bundleVal] at htail3
      linarith
    · push_neg at h3T'
      -- Every q ∈ U' has ≤ 2 items of T', and ∑_{q ∈ U'} = 8 - 2a = 2 |U'|, so every q ∈ U' has = 2 items of T'!
      have hT'_sum : ∑ q ∈ U', (T'.filter (fun g => w.cellOf g = q)).card = T'.card := by
        have hbiU : T' = U'.biUnion (fun q => T'.filter (fun g => w.cellOf g = q)) := by
          ext g; simp only [Finset.mem_biUnion, Finset.mem_filter]
          exact ⟨fun hg => ⟨w.cellOf g, hT'_in_U' g hg, hg, rfl⟩, fun ⟨_, _, hg, _⟩ => hg⟩
        conv_rhs => rw [hbiU]
        rw [Finset.card_biUnion]
        intro q1 _ q2 _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro g hg1 hg2
        exact hne ((Finset.mem_filter.mp hg1).2.symm.trans (Finset.mem_filter.mp hg2).2)
      have hU'_eq2 : ∀ q ∈ U', (T'.filter (fun g => w.cellOf g = q)).card = 2 := by
        intro q hq
        have hle2 : ∀ q' ∈ U', (T'.filter (fun g => w.cellOf g = q')).card ≤ 2 :=
          fun q' hq' => Nat.lt_succ_iff.mp (h3T' q' hq')
        by_contra hne2
        have hlt2 : (T'.filter (fun g => w.cellOf g = q)).card ≤ 1 := by
          have := hle2 q hq; omega
        have hsum_lt : ∑ q' ∈ U', (T'.filter (fun g => w.cellOf g = q')).card ≤ 1 + 2 * (U'.card - 1) := by
          rw [← Finset.add_sum_erase _ _ hq]
          have hrest : ∑ q' ∈ U'.erase q, (T'.filter (fun g => w.cellOf g = q')).card ≤
              2 * (U'.card - 1) := by
            calc ∑ q' ∈ U'.erase q, (T'.filter (fun g => w.cellOf g = q')).card
                ≤ ∑ _q' ∈ U'.erase q, 2 := Finset.sum_le_sum (fun q' hq' =>
                  hle2 q' (Finset.mem_of_mem_erase hq'))
              _ = 2 * (U'.erase q).card := by simp [mul_comm]
              _ = 2 * (U'.card - 1) := by rw [Finset.card_erase_of_mem hq]
          omega
        omega
      -- Pigeonhole on T in U: since |q0 ∩ T| ≤ 2, some q ∈ U' has ≥ 3 items of T!
      have hT_sum : ∑ q ∈ U, (T.filter (fun g => w.cellOf g = q)).card = T.card := by
        have hbiU : T = U.biUnion (fun q => T.filter (fun g => w.cellOf g = q)) := by
          ext g; simp only [Finset.mem_biUnion, Finset.mem_filter]
          exact ⟨fun hg => ⟨w.cellOf g, hT_in_U g hg, hg, rfl⟩, fun ⟨_, _, hg, _⟩ => hg⟩
        conv_rhs => rw [hbiU]
        rw [Finset.card_biUnion]
        intro q1 _ q2 _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro g hg1 hg2
        exact hne ((Finset.mem_filter.mp hg1).2.symm.trans (Finset.mem_filter.mp hg2).2)
      have hex_q3 : ∃ q ∈ U', 3 ≤ (T.filter (fun g => w.cellOf g = q)).card := by
        by_contra hall; push_neg at hall
        have hsum_le : ∑ q ∈ U, (T.filter (fun g => w.cellOf g = q)).card ≤ 2 + 2 * U'.card := by
          rw [← Finset.add_sum_erase _ _ hq0_in_U]
          have hrest : ∑ q ∈ U', (T.filter (fun g => w.cellOf g = q)).card ≤ 2 * U'.card := by
            calc ∑ q ∈ U', (T.filter (fun g => w.cellOf g = q)).card
                ≤ ∑ _q ∈ U', 2 := Finset.sum_le_sum (fun q hq => Nat.lt_succ_iff.mp (hall q hq))
              _ = 2 * U'.card := by simp [mul_comm]
          dsimp only [U'] at hrest ⊢; omega
        omega
      obtain ⟨q, hqU', hq3⟩ := hex_q3
      let S := T.filter (fun g => w.cellOf g = q)
      let S' := T'.filter (fun g => w.cellOf g = q)
      have hS'_sub_S : S' ⊆ S := by
        intro g hg
        have hgT' := (Finset.mem_filter.mp hg).1
        have hgv := (Finset.mem_filter.mp hgT').2
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, by omega⟩,
          (Finset.mem_filter.mp hg).2⟩
      have hS'_card : S'.card = 2 := hU'_eq2 q hqU'
      have hdiff_ne : (S \ S').Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hempty
        have hc : (S \ S').card = 0 := by rw [hempty]; rfl
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hS'_sub_S] at hc
        dsimp only [S] at hc; omega
      obtain ⟨z, hz⟩ := hdiff_ne
      have hzS : z ∈ S := (Finset.mem_sdiff.mp hz).1
      have hz_not_S' : z ∉ S' := (Finset.mem_sdiff.mp hz).2
      have hsub_cell : insert z S' ⊆ w.cell q := by
        intro g hg
        rcases Finset.mem_insert.mp hg with rfl | hg'
        · exact (Finset.mem_filter.mp hzS).2 ▸ w.mem_cellOf g
        · exact (Finset.mem_filter.mp hg').2 ▸ w.mem_cellOf g
      have hle1 : w.val z + ∑ g ∈ S', w.val g ≤ 1 := by
        rw [← Finset.sum_insert hz_not_S']
        calc ∑ g ∈ insert z S', w.val g ≤ ∑ g ∈ w.cell q, w.val g :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub_cell (fun g _ _ => w.nonneg g)
          _ = 1 := w.cell_val q
      have hS'_bound : ∀ g ∈ S', g.val < 10 - a := fun g hg => by
        have := (Finset.mem_filter.mp (Finset.mem_filter.mp hg).1).2.2; omega
      have htail2 := sum_ge_tail_of_card w (S := S') (n := 10 - a) (k := 2)
        (by omega) (by omega) hS'_bound (by omega)
      have htail2_exp : (∑ j ∈ Finset.range 2, w.val ⟨10 - a - 1 - j, by omega⟩) =
          w.val ⟨9 - a, by omega⟩ + w.val ⟨8 - a, by omega⟩ := by
        rw [Finset.sum_range_succ, Finset.sum_range_one]
        have h9 : (⟨10 - a - 1 - 0, by omega⟩ : Fin m) = ⟨9 - a, by omega⟩ := Fin.ext (by dsimp; omega)
        have h8 : (⟨10 - a - 1 - 1, by omega⟩ : Fin m) = ⟨8 - a, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [h9, h8]
      rw [htail2_exp] at htail2
      have hvz : w.val ⟨11 - a, by omega⟩ ≤ w.val z :=
        hanti z.val (11 - a) z.isLt (by omega) (Finset.mem_filter.mp (Finset.mem_filter.mp hzS).1).2.2
      dsimp only [bundleVal] at htail2
      linarith

/-! ### Pure-`ℝ` arithmetic helpers for `halfA_not_S1` -/

set_option maxHeartbeats 800000 in
private lemma halfA_not_S1_f012_arith (v : Fin 12 → ℝ) (R vt1 vt2 : ℝ) (f : Fin 3)
    (b1 b2 b3 b4 : Bool)
    (hanti : ∀ i j : Fin 12, i ≤ j → v j ≤ v i)
    (hnn : 0 ≤ v 11) (hsum : ∑ i : Fin 12, v i ≤ 6)
    (hR2 : v 5 + v 6 < 1) (hRpos : 0 < R) (hv0 : v 0 ≤ 1 - R)
    (hvt1 : 0 ≤ vt1 ∧ vt1 ≤ v 9) (hvt2 : 0 ≤ vt2 ∧ vt2 ≤ v 10 ∧ vt2 ≤ vt1)
    (hmaster : 1 + ((if b1 then (1 : ℝ) else 0) + (if b2 then 1 else 0) +
        (if b3 then 1 else 0) + (if b4 then 1 else 0)) + R ≤
      (if b1 then v 1 + v 8 else 0) + (if b2 then v 2 + v 7 else 0) +
      (if b3 then v 3 + v 6 else 0) + (if b4 then v 4 + v 5 else 0) +
      (match f with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => vt1 | ⟨2, _⟩ => vt1 + vt2))
    (hnot1 : b1 = false → v 1 + v 8 ≤ 1)
    (hnot2 : b2 = false → v 2 + v 7 ≤ 1)
    (hnot3 : b3 = false → v 3 + v 6 ≤ 1)
    (hnot4 : b4 = false → v 4 + v 5 ≤ 1)
    (hpre1 : b1 = true → v 2 + v 3 + v 4 + v 5 + v 6 + v 7 + v 8 ≤ 4)
    (hpre2 : b2 = true → v 3 + v 4 + v 5 + v 6 + v 7 ≤ 3)
    (hpre3 : b3 = true → v 4 + v 5 + v 6 ≤ 2)
    (htop1 : b1 = true → v 1 + v 10 ≤ 1 ∨
      (v 8 + v 9 + v 10 ≤ 1 ∧ (b2 = true → v 7 + v 9 + v 10 ≤ 1) ∧
       (b3 = true → v 6 + v 9 + v 10 ≤ 1) ∧ (b4 = true → v 5 + v 9 + v 10 ≤ 1) ∧
       (v 2 + v 8 ≤ 1 ∨ v 2 + v 9 + v 10 ≤ 1 ∨ v 7 + v 8 + v 10 ≤ 1)))
    (htop2 : b2 = true → v 2 + v 9 ≤ 1 ∨
      (v 7 + v 8 + v 9 ≤ 1 ∧ (b3 = true → v 6 + v 8 + v 9 ≤ 1) ∧
       (b4 = true → v 5 + v 8 + v 9 ≤ 1) ∧
       (v 3 + v 7 ≤ 1 ∨ v 3 + v 8 + v 9 ≤ 1 ∨ v 6 + v 7 + v 9 ≤ 1)))
    (htop3 : b3 = true → v 3 + v 8 ≤ 1 ∨
      (v 6 + v 7 + v 8 ≤ 1 ∧ (b4 = true → v 5 + v 7 + v 8 ≤ 1) ∧
       (v 4 + v 6 ≤ 1 ∨ v 4 + v 7 + v 8 ≤ 1 ∨ v 5 + v 6 + v 8 ≤ 1)))
    (htop4 : b4 = true → v 4 + v 7 ≤ 1 ∨ v 5 + v 6 + v 7 ≤ 1)
    (hC1_1 : f = ⟨1, by decide⟩ → b1 = true → b2 = true → b3 = true → v 0 + vt1 ≤ 1)
    (hC1_2 : f = ⟨2, by decide⟩ → b1 = true → b2 = true → v 0 + vt2 ≤ 1)
    (hcard : (if b1 then (1 : ℕ) else 0) + (if b2 then 1 else 0) +
      (if b3 then 1 else 0) + (if b4 then 1 else 0) + f.val ≤ 4) :
    False := by
  have hsum' : v 0 + v 1 + v 2 + v 3 + v 4 + v 5 + v 6 + v 7 + v 8 + v 9 + v 10 + v 11 ≤ 6 := by
    simpa [Fin.sum_univ_succ, add_assoc] using hsum
  have h01 := hanti 0 1 (by decide); have h12 := hanti 1 2 (by decide)
  have h23 := hanti 2 3 (by decide); have h34 := hanti 3 4 (by decide)
  have h45 := hanti 4 5 (by decide); have h56 := hanti 5 6 (by decide)
  have h67 := hanti 6 7 (by decide); have h78 := hanti 7 8 (by decide)
  have h89 := hanti 8 9 (by decide); have h910 := hanti 9 10 (by decide)
  have h1011 := hanti 10 11 (by decide)
  clear hanti hsum
  fin_cases f <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;>
    simp only [Bool.false_eq_true, ↓reduceIte, forall_const, IsEmpty.forall_iff,
      Fin.mk.injEq, OfNat.zero_ne_ofNat, OfNat.one_ne_ofNat, Nat.reduceEqDiff] at *
  all_goals try (exfalso; omega)
  all_goals try linarith
  all_goals try (rcases htop1 with h1a | ⟨h1b, h1c, h1d, h1e, h1n1 | h1n2 | h1n3⟩)
  all_goals try linarith
  all_goals try (rcases htop2 with h2a | ⟨h2b, h2c, h2d, h2n1 | h2n2 | h2n3⟩)
  all_goals try linarith
  all_goals try (rcases htop3 with h3a | ⟨h3b, h3c, h3n1 | h3n2 | h3n3⟩)
  all_goals try linarith
  all_goals try (rcases htop4 with h4a | h4b)
  all_goals linarith

private lemma halfA_not_S1_f3_t11_arith (v : Fin 12 → ℝ) (R T : ℝ) (k0 : Fin 4)
    (hanti : ∀ i j : Fin 12, i ≤ j → v j ≤ v i)
    (hnn : 0 ≤ v 11) (hRpos : 0 < R) (hTnn : 0 ≤ T)
    (hsum : (∑ i : Fin 12, v i) + T = 6)
    (hR2 : v 5 + v 6 < 1)
    (hC1 : v 0 + v 11 ≤ 1)
    (hv0 : v 0 ≤ 1 - R - T)
    (hinit : (k0 ≠ 0 → v 1 + v 8 ≤ 1 - R - T) ∧ (k0 ≠ 1 → v 2 + v 7 ≤ 1 - R - T) ∧
      (k0 ≠ 2 → v 3 + v 6 ≤ 1 - R - T) ∧ (k0 ≠ 3 → v 4 + v 5 ≤ 1 - R - T))
    (hmaster : 2 + 4 * R + 3 * T ≤
      (match k0 with | 0 => v 1 + v 8 | 1 => v 2 + v 7 | 2 => v 3 + v 6 | 3 => v 4 + v 5) +
      v 9 + v 10 + v 11)
    (htop : match k0 with
      | 0 => v 1 + v 10 ≤ 1 ∨ v 8 + v 9 + v 10 ≤ 1
      | 1 => v 2 + v 9 ≤ 1 ∨ v 7 + v 8 + v 9 ≤ 1
      | 2 => v 3 + v 8 ≤ 1 ∨ v 6 + v 7 + v 8 ≤ 1
      | 3 => v 4 + v 7 ≤ 1 ∨ v 5 + v 6 + v 7 ≤ 1)
    (hpre : match k0 with
      | 0 => v 1 + v 8 ≤ 1 ∨ v 2 + v 3 + v 4 + v 5 + v 6 + v 7 + v 8 ≤ 4
      | 1 => v 2 + v 7 ≤ 1 ∨ v 3 + v 4 + v 5 + v 6 + v 7 ≤ 3
      | 2 => v 3 + v 6 ≤ 1 ∨ v 4 + v 5 + v 6 ≤ 2
      | 3 => True) :
    False := by
  have hsum' : v 0 + v 1 + v 2 + v 3 + v 4 + v 5 + v 6 + v 7 + v 8 + v 9 + v 10 + v 11 + T = 6 := by
    simpa [Fin.sum_univ_succ, add_assoc] using hsum
  have h01 := hanti 0 1 (by decide); have h12 := hanti 1 2 (by decide)
  have h23 := hanti 2 3 (by decide); have h34 := hanti 3 4 (by decide)
  have h45 := hanti 4 5 (by decide); have h56 := hanti 5 6 (by decide)
  have h67 := hanti 6 7 (by decide); have h78 := hanti 7 8 (by decide)
  have h89 := hanti 8 9 (by decide); have h910 := hanti 9 10 (by decide)
  have h1011 := hanti 10 11 (by decide)
  obtain ⟨hi1, hi2, hi3, hi4⟩ := hinit
  fin_cases k0
  · have := hi2 (by decide); have := hi3 (by decide); have := hi4 (by decide)
    rcases htop with h1 | h1 <;> rcases hpre with h2 | h2 <;> linarith
  · have := hi1 (by decide); have := hi3 (by decide); have := hi4 (by decide)
    rcases htop with h1 | h1 <;> rcases hpre with h2 | h2 <;> linarith
  · have := hi1 (by decide); have := hi2 (by decide); have := hi4 (by decide)
    rcases htop with h1 | h1 <;> rcases hpre with h2 | h2 <;> linarith
  · have := hi1 (by decide); have := hi2 (by decide); have := hi3 (by decide)
    rcases htop with h1 | h1 <;> linarith

set_option maxHeartbeats 1600000 in
private lemma halfA_not_S1_f3_tge12_arith (v : Fin 13 → ℝ) (R vt1 vt2 vt3 : ℝ) (k0 : Fin 4)
    (hanti : ∀ i j : Fin 13, i ≤ j → v j ≤ v i)
    (hnn : 0 ≤ v 12) (hRpos : 0 < R)
    (hsum : ∑ i : Fin 13, v i ≤ 6)
    (hR2 : v 5 + v 6 < 1)
    (h13 : v 10 + v 11 + v 12 ≤ 1)
    (hC1 : v 0 + vt3 ≤ 1)
    (hvt : 0 ≤ vt3 ∧ vt3 ≤ vt2 ∧ vt2 ≤ vt1 ∧ vt1 ≤ v 9 ∧ vt2 ≤ v 10 ∧ vt3 ≤ v 12)
    (hv0 : v 0 ≤ 1 - R)
    (hinit : (k0 ≠ 0 → v 1 + v 8 ≤ 1 - R) ∧ (k0 ≠ 1 → v 2 + v 7 ≤ 1 - R) ∧
      (k0 ≠ 2 → v 3 + v 6 ≤ 1 - R) ∧ (k0 ≠ 3 → v 4 + v 5 ≤ 1 - R))
    (hmaster : 2 + 4 * R ≤
      (match k0 with | 0 => v 1 + v 8 | 1 => v 2 + v 7 | 2 => v 3 + v 6 | 3 => v 4 + v 5) +
      vt1 + vt2 + vt3)
    (htop0 : v 0 + v 11 ≤ 1 ∨ v 9 + v 10 + v 11 ≤ 1)
    (htop : match k0 with
      | 0 => v 1 + v 10 ≤ 1 ∨ v 8 + v 9 + v 10 ≤ 1
      | 1 => v 2 + v 9 ≤ 1 ∨ v 7 + v 8 + v 9 ≤ 1
      | 2 => v 3 + v 8 ≤ 1 ∨ v 6 + v 7 + v 8 ≤ 1
      | 3 => v 4 + v 7 ≤ 1 ∨ v 5 + v 6 + v 7 ≤ 1)
    (hpre : match k0 with
      | 0 => v 1 + v 8 ≤ 1 ∨ (v 8 + v 11 + v 12 ≤ 1 ∧ v 2 + v 3 + v 4 + v 5 + v 6 + v 7 + v 8 ≤ 4)
      | 1 => v 2 + v 7 ≤ 1 ∨ (v 7 + v 11 + v 12 ≤ 1 ∧ v 3 + v 4 + v 5 + v 6 + v 7 ≤ 3)
      | 2 => v 3 + v 6 ≤ 1 ∨ (v 6 + v 11 + v 12 ≤ 1 ∧ v 4 + v 5 + v 6 ≤ 2)
      | 3 => v 4 + v 5 ≤ 1 ∨ v 5 + v 11 + v 12 ≤ 1)
    (hcase :
      -- Case A: t1 ≥ 10
      (vt1 ≤ v 10 ∧ vt2 ≤ v 11 ∧
        let I : Fin 5 → ℝ := ![v 0, v 1 + v 8, v 2 + v 7, v 3 + v 6, v 4 + v 5]
        ∃ b : Fin 5, b.val ≠ k0.val + 1 ∧ I b + v 9 ≤ 1 - R) ∨
      -- Case B: t1 = 9, t2 ≥ 11
      (vt2 ≤ v 11 ∧
        let I : Fin 5 → ℝ := ![v 0, v 1 + v 8, v 2 + v 7, v 3 + v 6, v 4 + v 5]
        ∃ r1 b : Fin 5, r1.val ≠ k0.val + 1 ∧ b.val ≠ k0.val + 1 ∧ r1 ≠ b ∧
          I b + v 10 ≤ 1 - R ∧ I r1 ≤ I b ∧ 1 ≤ I r1 + v 9) ∨
      -- Case C: t1 = 9, t2 = 10, t3 ≥ 12
      (let I : Fin 5 → ℝ := ![v 0, v 1 + v 8, v 2 + v 7, v 3 + v 6, v 4 + v 5]
        ∃ r1 r2 b : Fin 5, r1.val ≠ k0.val + 1 ∧ r2.val ≠ k0.val + 1 ∧ b.val ≠ k0.val + 1 ∧
          r1 ≠ r2 ∧ r1 ≠ b ∧ r2 ≠ b ∧
          I b + v 11 ≤ 1 - R ∧ I r1 ≤ I b ∧ I r2 ≤ I b ∧ 1 ≤ I r1 + v 9 ∧ 1 ≤ I r2 + v 10)) :
    False := by
  have hsum' : v 0 + v 1 + v 2 + v 3 + v 4 + v 5 + v 6 + v 7 + v 8 + v 9 + v 10 + v 11 + v 12 ≤ 6 := by
    simpa [Fin.sum_univ_succ, add_assoc] using hsum
  have h01 := hanti 0 1 (by decide); have h12 := hanti 1 2 (by decide)
  have h23 := hanti 2 3 (by decide); have h34 := hanti 3 4 (by decide)
  have h45 := hanti 4 5 (by decide); have h56 := hanti 5 6 (by decide)
  have h67 := hanti 6 7 (by decide); have h78 := hanti 7 8 (by decide)
  have h89 := hanti 8 9 (by decide); have h910 := hanti 9 10 (by decide)
  have h1011 := hanti 10 11 (by decide); have h1112 := hanti 11 12 (by decide)
  clear hanti hsum
  have hI0 : (![v 0, v 1 + v 8, v 2 + v 7, v 3 + v 6, v 4 + v 5] : Fin 5 → ℝ) ⟨0, by decide⟩ = v 0 := rfl
  have hI1 : (![v 0, v 1 + v 8, v 2 + v 7, v 3 + v 6, v 4 + v 5] : Fin 5 → ℝ) ⟨1, by decide⟩ = v 1 + v 8 := rfl
  have hI2 : (![v 0, v 1 + v 8, v 2 + v 7, v 3 + v 6, v 4 + v 5] : Fin 5 → ℝ) ⟨2, by decide⟩ = v 2 + v 7 := rfl
  have hI3 : (![v 0, v 1 + v 8, v 2 + v 7, v 3 + v 6, v 4 + v 5] : Fin 5 → ℝ) ⟨3, by decide⟩ = v 3 + v 6 := rfl
  have hI4 : (![v 0, v 1 + v 8, v 2 + v 7, v 3 + v 6, v 4 + v 5] : Fin 5 → ℝ) ⟨4, by decide⟩ = v 4 + v 5 := rfl
  obtain ⟨hi1, hi2, hi3, hi4⟩ := hinit
  rcases hcase with ⟨hvt1_10, hvt2_11, b, hbk, hIb⟩ |
      ⟨hvt2_11, r1, b, hr1k, hbk, hr1b, hIb, hr1le, hr1ge⟩ |
      ⟨r1, r2, b, hr1k, hr2k, hbk, hr12, hr1b, hr2b, hIb, hr1le, hr2le, hr1ge, hr2ge⟩
  · fin_cases k0
    all_goals (
      dsimp only at hi1 hi2 hi3 hi4 hmaster htop hpre hbk
      simp only [ne_eq, Fin.ext_iff] at hi1 hi2 hi3 hi4
      dsimp at hi1 hi2 hi3 hi4
      simp only [Nat.reduceEqDiff, OfNat.zero_ne_ofNat, OfNat.one_ne_ofNat,
        not_false_eq_true, not_true_eq_false, forall_const, IsEmpty.forall_iff] at hi1 hi2 hi3 hi4
      fin_cases b <;> (try (exfalso; dsimp at hbk; omega)) <;>
      (dsimp only at hIb;
       simp only [hI0, hI1, hI2, hI3, hI4] at hIb;
       first | linarith
             | (rcases htop with ht | ht <;> rcases hpre with hp | hp <;>
                 first | linarith | (rcases htop0 with h0 | h0 <;> linarith))))
  · fin_cases k0
    all_goals (
      dsimp only at hi1 hi2 hi3 hi4 hmaster htop hpre hr1k hbk
      simp only [ne_eq, Fin.ext_iff] at hi1 hi2 hi3 hi4
      dsimp at hi1 hi2 hi3 hi4
      simp only [Nat.reduceEqDiff, OfNat.zero_ne_ofNat, OfNat.one_ne_ofNat,
        not_false_eq_true, not_true_eq_false, forall_const, IsEmpty.forall_iff] at hi1 hi2 hi3 hi4
      fin_cases r1 <;> (try (exfalso; dsimp at hr1k; omega)) <;>
      fin_cases b <;> (try exact absurd rfl hr1b) <;> (try (exfalso; dsimp at hbk; omega)) <;>
      (dsimp only at hIb hr1le hr1ge;
       simp only [hI0, hI1, hI2, hI3, hI4] at hIb hr1le hr1ge;
       first | linarith
             | (rcases htop with ht | ht <;> rcases hpre with hp | hp <;>
                 first | linarith | (rcases htop0 with h0 | h0 <;> linarith))))
  · fin_cases k0
    all_goals (
      dsimp only at hi1 hi2 hi3 hi4 hmaster htop hpre hr1k hr2k hbk
      simp only [ne_eq, Fin.ext_iff] at hi1 hi2 hi3 hi4
      dsimp at hi1 hi2 hi3 hi4
      simp only [Nat.reduceEqDiff, OfNat.zero_ne_ofNat, OfNat.one_ne_ofNat,
        not_false_eq_true, not_true_eq_false, forall_const, IsEmpty.forall_iff] at hi1 hi2 hi3 hi4
      fin_cases r1 <;> (try (exfalso; dsimp at hr1k; omega)) <;>
      fin_cases r2 <;> (try exact absurd rfl hr12) <;> (try (exfalso; dsimp at hr2k; omega)) <;>
      fin_cases b <;> (try exact absurd rfl hr1b) <;> (try exact absurd rfl hr2b) <;> (try (exfalso; dsimp at hbk; omega)) <;>
      (dsimp only at hIb hr1le hr2le hr1ge hr2ge;
       simp only [hI0, hI1, hI2, hI3, hI4] at hIb hr1le hr2le hr1ge hr2ge;
       first | linarith
             | (rcases htop with ht | ht <;> rcases hpre with hp | hp <;>
                 first | linarith | (rcases htop0 with h0 | h0 <;> linarith))))

/-! ### Half A Case 2 (Part B): `¬IsS1` -/

set_option maxHeartbeats 1600000 in
theorem halfA_not_S1 {m : ℕ} (hm : 12 ≤ m) (w : UnitWitness m 6)
    (hR1 : w.val ⟨0, by omega⟩ < 1)
    (hR2 : w.val ⟨5, by omega⟩ + w.val ⟨6, by omega⟩ < 1)
    (hnotS1 : ¬IsS1 hm w) :
    ∃ B : Fin 5 → Finset (Fin m),
      IsPartition 5 B ∧
      (∀ i : Fin 5, 1 ≤ bundleVal w.val (B i)) ∧
      (∀ i : Fin 5, B i ∩ H1 m = {⟨i.val, by omega⟩}) ∧
      (∀ i : Fin 5, HasAlmostPropR hm ⟨i.val, by omega⟩ (B i)) := by
  have hk5 : (0 : ℕ) < 5 := by decide
  let init := init5_case2 (by omega : 9 ≤ m)
  have hdisj := init5_case2_disj (by omega : 9 ≤ m)
  have hcov := init5_case2_cov (by omega : 9 ≤ m)
  have hvals := init5_case2_val (by omega : 9 ≤ m) w.val
  let Bm := lptRun hk5 w.val init 9 m le_rfl
  obtain ⟨hpart, hH1, hAPR⟩ := init5_case2_props hm w
  refine ⟨Bm, hpart, ?_, hH1, hAPR⟩
  by_contra hnot
  push_neg at hnot
  have hanti : ∀ i j (hi : i < m) (hj : j < m), i ≤ j → w.val ⟨j, hj⟩ ≤ w.val ⟨i, hi⟩ :=
    fun i j hi hj hij => w.antitone (Fin.mk_le_mk.mpr hij)
  have hsum6 : ∑ r : Fin 5, bundleVal w.val (Bm r) = 6 :=
    lptRun_sum_eq_six hk5 w init 9 (by omega) hdisj hcov
  have hinit_sub : ∀ r : Fin 5, init r ⊆ Bm r := fun r => by
    have hsub := lptRun_mono hk5 w.val init 9 9 m (by omega) le_rfl r
    rw [lptRun_le_start hk5 w.val init 9 9 le_rfl (by omega)] at hsub; exact hsub
  -- Pick unfinished bundle u maximizing Bm u
  let U : Finset (Fin 5) := Finset.univ.filter (fun r => bundleVal w.val (Bm r) < 1)
  have hU_ne : U.Nonempty := by
    obtain ⟨u0, hu0⟩ := hnot
    exact ⟨u0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu0⟩⟩
  obtain ⟨u, huU, hu_max⟩ := U.exists_max_image (fun r => bundleVal w.val (Bm r)) hU_ne
  have hu : bundleVal w.val (Bm u) < 1 := (Finset.mem_filter.mp huU).2
  set R : ℝ := 1 - bundleVal w.val (Bm u) with hR_def
  have hRpos : 0 < R := by linarith
  have hU_le : ∀ r ∈ U, bundleVal w.val (Bm r) ≤ 1 - R := fun r hr => by
    have := hu_max r hr; linarith
  -- Partition Fin 5 into K0 (init ≥ 1), F (init < 1 ≤ Bm), U (Bm < 1)
  let K0 : Finset (Fin 5) := Finset.univ.filter (fun r => 1 ≤ bundleVal w.val (init r))
  let K0_gt : Finset (Fin 5) := Finset.univ.filter (fun r => 1 < bundleVal w.val (init r))
  let F : Finset (Fin 5) := Finset.univ.filter (fun r => bundleVal w.val (init r) < 1 ∧ 1 ≤ bundleVal w.val (Bm r))
  have h0_not_K0 : (⟨0, hk5⟩ : Fin 5) ∉ K0 := by
    simp only [K0, Finset.mem_filter, Finset.mem_univ, true_and, hvals.1]; linarith
  have hK0_ne : K0.Nonempty := by
    simp only [IsS1, not_and_or, not_lt] at hnotS1
    rcases hnotS1 with h1 | h2 | h3 | h4
    · exact ⟨⟨1, by decide⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hvals.2.1]; exact h1⟩⟩
    · exact ⟨⟨2, by decide⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hvals.2.2.1]; exact h2⟩⟩
    · exact ⟨⟨3, by decide⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hvals.2.2.2.1]; exact h3⟩⟩
    · exact ⟨⟨4, by decide⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hvals.2.2.2.2]; exact h4⟩⟩
  have hK0_frozen : ∀ r ∈ K0, Bm r = init r := fun r hr =>
    lptRun_frozen_of_init_ge_one hk5 w.val w.nonneg init 9 (by omega) u hu r
      (Finset.mem_filter.mp hr).2
  have hK0_gt_sub : K0_gt ⊆ K0 := fun r hr =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_of_lt (Finset.mem_filter.mp hr).2⟩
  have hKF_disj : Disjoint K0 F := by
    rw [Finset.disjoint_left]; intro r hr1 hr2
    linarith [(Finset.mem_filter.mp hr1).2, (Finset.mem_filter.mp hr2).2.1]
  have hKU_disj : Disjoint K0 U := by
    rw [Finset.disjoint_left]; intro r hr1 hr2
    have h1 := (Finset.mem_filter.mp hr1).2
    have h2 := (Finset.mem_filter.mp hr2).2
    rw [hK0_frozen r hr1] at h2; linarith
  have hFU_disj : Disjoint F U := by
    rw [Finset.disjoint_left]; intro r hr1 hr2
    linarith [(Finset.mem_filter.mp hr1).2.2, (Finset.mem_filter.mp hr2).2]
  have hpart5 : K0 ∪ F ∪ U = Finset.univ := by
    ext r; simp only [Finset.mem_union, Finset.mem_univ, iff_true, K0, F, U,
      Finset.mem_filter, true_and]
    by_cases h1 : 1 ≤ bundleVal w.val (init r)
    · exact Or.inl (Or.inl h1)
    · push_neg at h1
      by_cases h2 : 1 ≤ bundleVal w.val (Bm r)
      · exact Or.inl (Or.inr ⟨h1, h2⟩)
      · push_neg at h2; exact Or.inr h2
  have hcard5 : K0.card + F.card + U.card = 5 := by
    have h1 : (K0 ∪ F ∪ U).card = 5 := by rw [hpart5]; simp
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hKU_disj, hFU_disj⟩),
      Finset.card_union_of_disjoint hKF_disj] at h1
    exact h1
  -- Distinct triggers for F
  obtain ⟨trig, htrig_rng, htrig_inj, _, htrig_spec⟩ :=
    lptRun_triggers_bound hk5 w.val w.nonneg init 9 (by omega) u hu F
      (fun r hr => (Finset.mem_filter.mp hr).2.1)
      (fun r hr => (Finset.mem_filter.mp hr).2.2)
  -- Tighter upper bound: Bm r ≤ 1 - R + v(trig r) for r ∈ F
  have hF_le : ∀ r ∈ F, ∀ (hr : trig r < m),
      bundleVal w.val (Bm r) ≤ 1 - R + w.val ⟨trig r, hr⟩ := by
    intro r hr htr
    obtain ⟨hch, _, _, hfinal⟩ := htrig_spec r hr htr
    have hst : 9 ≤ trig r := (htrig_rng r hr).1
    have hmin : bundleVal w.val (lptRun hk5 w.val init 9 (trig r) (Nat.le_of_lt htr) r) ≤
        bundleVal w.val (lptRun hk5 w.val init 9 (trig r) (Nat.le_of_lt htr) u) := by
      have hu_tr : bundleVal w.val (lptRun hk5 w.val init 9 (trig r) (Nat.le_of_lt htr) u) < 1 :=
        lt_of_le_of_lt (lptRun_val_mono hk5 w.val w.nonneg init 9 (trig r) m (Nat.le_of_lt htr) le_rfl u) hu
      have hs := (lptChoice_spec hk5 w.val w.nonneg init 9 (trig r) htr u hu).2 u hu_tr
      rw [hch] at hs; exact hs
    have hu_mono : bundleVal w.val (lptRun hk5 w.val init 9 (trig r) (Nat.le_of_lt htr) u) ≤
        bundleVal w.val (Bm u) :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (lptRun_mono hk5 w.val init 9 (trig r) m (Nat.le_of_lt htr) le_rfl u) (fun g _ _ => w.nonneg g)
    have hBm_eq : Bm r = insert ⟨trig r, htr⟩ (lptRun hk5 w.val init 9 (trig r) (Nat.le_of_lt htr) r) := by
      change lptRun hk5 w.val init 9 m le_rfl r = _
      rw [hfinal, lptRun_succ_ge hk5 w.val init 9 (trig r) hst htr, hch, Function.update_self]
    have hle_ins : bundleVal w.val (Bm r) ≤
        w.val ⟨trig r, htr⟩ + bundleVal w.val (lptRun hk5 w.val init 9 (trig r) (Nat.le_of_lt htr) r) := by
      rw [hBm_eq]; unfold bundleVal
      by_cases hm' : ⟨trig r, htr⟩ ∈ lptRun hk5 w.val init 9 (trig r) (Nat.le_of_lt htr) r
      · rw [Finset.insert_eq_of_mem hm']; linarith [w.nonneg ⟨trig r, htr⟩]
      · rw [Finset.sum_insert hm']
    linarith
  -- Also init r ≤ 1 - R for every r ∉ K0 (since r ∈ U or r ∈ F!)
  have hnotK0_init_le : ∀ r : Fin 5, r ∉ K0 → bundleVal w.val (init r) ≤ 1 - R := by
    intro r hr
    have hmem : r ∈ K0 ∪ F ∪ U := by rw [hpart5]; exact Finset.mem_univ r
    simp only [Finset.mem_union] at hmem
    rcases hmem with (hK | hF) | hU
    · exact absurd hK hr
    · have htr := (htrig_rng r hF).2
      have hst := (htrig_rng r hF).1
      obtain ⟨hch, _, _, _⟩ := htrig_spec r hF htr
      have hinit_le : bundleVal w.val (init r) ≤
          bundleVal w.val (lptRun hk5 w.val init 9 (trig r) (Nat.le_of_lt htr) r) := by
        have hsub := lptRun_mono hk5 w.val init 9 9 (trig r) hst (Nat.le_of_lt htr) r
        rw [lptRun_le_start hk5 w.val init 9 9 le_rfl (by omega)] at hsub
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun g _ _ => w.nonneg g)
      have hmin : bundleVal w.val (lptRun hk5 w.val init 9 (trig r) (Nat.le_of_lt htr) r) ≤
          bundleVal w.val (lptRun hk5 w.val init 9 (trig r) (Nat.le_of_lt htr) u) := by
        have hu_tr : bundleVal w.val (lptRun hk5 w.val init 9 (trig r) (Nat.le_of_lt htr) u) < 1 :=
          lt_of_le_of_lt (lptRun_val_mono hk5 w.val w.nonneg init 9 (trig r) m (Nat.le_of_lt htr) le_rfl u) hu
        have hs := (lptChoice_spec hk5 w.val w.nonneg init 9 (trig r) htr u hu).2 u hu_tr
        rw [hch] at hs; exact hs
      have hu_mono : bundleVal w.val (lptRun hk5 w.val init 9 (trig r) (Nat.le_of_lt htr) u) ≤
          bundleVal w.val (Bm u) :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (lptRun_mono hk5 w.val init 9 (trig r) m (Nat.le_of_lt htr) le_rfl u) (fun g _ _ => w.nonneg g)
      linarith
    · have hsub : bundleVal w.val (init r) ≤ bundleVal w.val (Bm r) :=
        Finset.sum_le_sum_of_subset_of_nonneg (hinit_sub r) (fun g _ _ => w.nonneg g)
      linarith [hU_le r hU]
  have hv0_le : w.val ⟨0, by omega⟩ ≤ 1 - R := by
    have := hnotK0_init_le ⟨0, hk5⟩ h0_not_K0; rw [hvals.1] at this; exact this
  -- Master sum inequality: 6 = ∑_{K0} init + ∑_{F} Bm + ∑_{U} Bm
  have hsum_split : ∑ r ∈ K0, bundleVal w.val (init r) +
      ∑ r ∈ F, bundleVal w.val (Bm r) + ∑ r ∈ U, bundleVal w.val (Bm r) = 6 := by
    have hK0_eq : ∑ r ∈ K0, bundleVal w.val (Bm r) = ∑ r ∈ K0, bundleVal w.val (init r) :=
      Finset.sum_congr rfl (fun r hr => by rw [hK0_frozen r hr])
    rw [← hK0_eq, ← Finset.sum_union hKF_disj,
      ← Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hKU_disj, hFU_disj⟩), hpart5]
    exact hsum6
  -- Bound ∑_{K0} init ≤ (|K0| - |K0_gt|) + ∑_{K0_gt} init
  have hK0_sum_le : ∑ r ∈ K0, bundleVal w.val (init r) ≤
      ((K0.card - K0_gt.card : ℕ) : ℝ) + ∑ r ∈ K0_gt, bundleVal w.val (init r) := by
    rw [← Finset.sum_sdiff hK0_gt_sub]
    have hdiff_le : ∑ r ∈ K0 \ K0_gt, bundleVal w.val (init r) ≤ ((K0 \ K0_gt).card : ℝ) := by
      calc ∑ r ∈ K0 \ K0_gt, bundleVal w.val (init r)
          ≤ ∑ _r ∈ K0 \ K0_gt, (1 : ℝ) := Finset.sum_le_sum (fun r hr => by
            have hnotgt := (Finset.mem_sdiff.mp hr).2
            simp only [K0_gt, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnotgt
            exact hnotgt)
        _ = ((K0 \ K0_gt).card : ℝ) := by simp
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hK0_gt_sub] at hdiff_le
    linarith
  have hF_sum_le : ∑ r ∈ F, bundleVal w.val (Bm r) ≤
      (F.card : ℝ) * (1 - R) + ∑ r ∈ F, (if h : trig r < m then w.val ⟨trig r, h⟩ else 0) := by
    calc ∑ r ∈ F, bundleVal w.val (Bm r)
        ≤ ∑ r ∈ F, ((1 - R) + (if h : trig r < m then w.val ⟨trig r, h⟩ else 0)) := by
          refine Finset.sum_le_sum (fun r hr => ?_)
          have htr := (htrig_rng r hr).2
          rw [dif_pos htr]; exact hF_le r hr htr
      _ = (F.card : ℝ) * (1 - R) + ∑ r ∈ F, (if h : trig r < m then w.val ⟨trig r, h⟩ else 0) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  have hU_sum_le : ∑ r ∈ U, bundleVal w.val (Bm r) ≤ (U.card : ℝ) * (1 - R) := by
    calc ∑ r ∈ U, bundleVal w.val (Bm r) ≤ ∑ _r ∈ U, (1 - R) := Finset.sum_le_sum hU_le
      _ = (U.card : ℝ) * (1 - R) := by rw [Finset.sum_const, nsmul_eq_mul]
  -- Combined master inequality: 1 + |K0_gt| + (F.card + U.card)*R ≤ ∑_{K0_gt} init + ∑_{F} v(trig)
  have hmaster_gen : 1 + (K0_gt.card : ℝ) + ((F.card + U.card : ℕ) : ℝ) * R ≤
      (∑ r ∈ K0_gt, bundleVal w.val (init r)) +
      ∑ r ∈ F, (if h : trig r < m then w.val ⟨trig r, h⟩ else 0) := by
    have hK0_sub_card : K0_gt.card ≤ K0.card := Finset.card_le_card hK0_gt_sub
    have hcast : ((K0.card - K0_gt.card : ℕ) : ℝ) = (K0.card : ℝ) - (K0_gt.card : ℝ) :=
      Nat.cast_sub hK0_sub_card
    have h5 : (K0.card : ℝ) + (F.card : ℝ) + (U.card : ℝ) = 5 := by exact_mod_cast hcard5
    have hFU : ((F.card + U.card : ℕ) : ℝ) = (F.card : ℝ) + (U.card : ℝ) := by push_cast; ring
    rw [hcast] at hK0_sum_le
    nlinarith
  -- Helper: whenever U.card = 1 and F.Nonempty, lptRun_C1_bound at tmax + 1 gives v_0 + v(tmax) ≤ 1!
  have hC1_of_U1 : U.card = 1 → ∀ (tmax : ℕ) (htmax : tmax < m),
      9 ≤ tmax → (∀ r ∈ F, trig r ≤ tmax) →
      w.val ⟨0, by omega⟩ + w.val ⟨tmax, htmax⟩ ≤ 1 := by
    intro hU1 tmax htmax h9tmax hle_tmax
    have hU_eq : U = {u} := Finset.card_eq_one.mp hU1 |>.elim fun x hx => by
      have : u = x := Finset.mem_singleton.mp (hx ▸ huU); rw [hx, this]
    have hfrozen : ∀ r : Fin 5, r ≠ u →
        lptRun hk5 w.val init 9 m le_rfl r = lptRun hk5 w.val init 9 (tmax + 1) htmax r := by
      intro r hru
      have hr_notU : r ∉ U := by rw [hU_eq, Finset.mem_singleton]; exact hru
      have hmem : r ∈ K0 ∪ F ∪ U := by rw [hpart5]; exact Finset.mem_univ r
      simp only [Finset.mem_union] at hmem
      rcases hmem with (hK | hF) | hU'
      · have hfr := hK0_frozen r hK
        have hsub1 := lptRun_mono hk5 w.val init 9 9 (tmax + 1) (by omega) htmax r
        rw [lptRun_le_start hk5 w.val init 9 9 le_rfl (by omega)] at hsub1
        have hsub2 := lptRun_mono hk5 w.val init 9 (tmax + 1) m htmax le_rfl r
        exact Finset.Subset.antisymm (by change Bm r ⊆ _; rw [hfr]; exact hsub1) hsub2
      · have htr := (htrig_rng r hF).2
        have htr_le : trig r + 1 ≤ tmax + 1 := by have := hle_tmax r hF; omega
        obtain ⟨_, _, _, hfin⟩ := htrig_spec r hF htr
        have hsub1 := lptRun_mono hk5 w.val init 9 (trig r + 1) (tmax + 1) htr_le htmax r
        have hsub2 := lptRun_mono hk5 w.val init 9 (tmax + 1) m htmax le_rfl r
        exact Finset.Subset.antisymm (hfin ▸ hsub1) hsub2
      · exact absurd hU' hr_notU
    have h0_trig : ⟨0, hk5⟩ ≠ u → ∃ (t0 : ℕ) (ht0 : t0 < m), 9 ≤ t0 ∧ t0 < tmax + 1 ∧
        lptChoice hk5 w.val init 9 t0 ht0 = ⟨0, hk5⟩ := by
      intro h0u
      have h0F : (⟨0, hk5⟩ : Fin 5) ∈ F := by
        have hmem : (⟨0, hk5⟩ : Fin 5) ∈ K0 ∪ F ∪ U := by rw [hpart5]; exact Finset.mem_univ _
        simp only [Finset.mem_union] at hmem
        rcases hmem with (hK | hF) | hU'
        · exact absurd hK h0_not_K0
        · exact hF
        · rw [hU_eq, Finset.mem_singleton] at hU'; exact absurd hU' h0u
      have htr0 := (htrig_rng ⟨0, hk5⟩ h0F).2
      exact ⟨trig ⟨0, hk5⟩, htr0, (htrig_rng ⟨0, hk5⟩ h0F).1,
        by have := hle_tmax ⟨0, hk5⟩ h0F; omega, (htrig_spec ⟨0, hk5⟩ h0F htr0).1⟩
    have h0_in : ∀ (hm0 : 0 < m), (⟨0, hm0⟩ : Fin m) ∈ init ⟨0, hk5⟩ := fun _ => by
      simp [init, init5_case2]
    have hC1 := lptRun_C1_bound hk5 w init 9 (by omega) hdisj hcov h0_in u hu
      (tmax + 1) (by omega) (by omega) htmax hfrozen h0_trig
    have heq : (⟨tmax + 1 - 1, by omega⟩ : Fin m) = ⟨tmax, htmax⟩ := Fin.ext (Nat.add_sub_cancel tmax 1)
    rw [heq] at hC1; exact hC1
  -- Since K0.card ≥ 1 and U.card ≥ 1, F.card ∈ {0, 1, 2, 3}
  have hK0_pos : 1 ≤ K0.card := Finset.one_le_card.mpr hK0_ne
  have hU_pos : 1 ≤ U.card := Finset.one_le_card.mpr hU_ne
  have hF_le3 : F.card ≤ 3 := by omega
  -- Split into F.card ≤ 2 vs F.card = 3
  by_cases hF2 : F.card ≤ 2
  · -- Extract trigger values vt1, vt2 for F.card ∈ {0, 1, 2}
    let Tset : Finset ℕ := F.image trig
    have hTset_card : Tset.card = F.card := Finset.card_image_of_injOn htrig_inj
    have hTset_rng : ∀ t ∈ Tset, 9 ≤ t ∧ t < m := by
      intro t ht; obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp ht; exact htrig_rng r hr
    have hF_trigs : ∃ vt1 vt2 : ℝ, (0 ≤ vt1 ∧ vt1 ≤ w.val ⟨9, by omega⟩) ∧
        (0 ≤ vt2 ∧ vt2 ≤ w.val ⟨10, by omega⟩ ∧ vt2 ≤ vt1) ∧
        (∑ r ∈ F, (if h : trig r < m then w.val ⟨trig r, h⟩ else 0) =
          match (⟨F.card, by omega⟩ : Fin 3) with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => vt1 | ⟨2, _⟩ => vt1 + vt2) ∧
        (F.card = 1 → U.card = 1 → w.val ⟨0, by omega⟩ + vt1 ≤ 1) ∧
        (F.card = 2 → U.card = 1 → w.val ⟨0, by omega⟩ + vt2 ≤ 1) := by
      have hFc_cases : F.card = 0 ∨ F.card = 1 ∨ F.card = 2 := by omega
      rcases hFc_cases with hFc | hFc | hFc
      · refine ⟨0, 0, ⟨le_rfl, w.nonneg _⟩, ⟨le_rfl, w.nonneg _, le_rfl⟩, ?_,
          fun h => by omega, fun h => by omega⟩
        simp [Finset.card_eq_zero.mp hFc]
      · obtain ⟨r1, hr1_eq⟩ := Finset.card_eq_one.mp hFc
        have hr1F : r1 ∈ F := hr1_eq ▸ Finset.mem_singleton_self r1
        have ht1_rng := htrig_rng r1 hr1F
        refine ⟨w.val ⟨trig r1, ht1_rng.2⟩, 0,
          ⟨w.nonneg _, hanti 9 (trig r1) (by omega) ht1_rng.2 ht1_rng.1⟩,
          ⟨le_rfl, w.nonneg _, w.nonneg _⟩, ?_, ?_, fun h => by omega⟩
        · simp [hr1_eq, dif_pos ht1_rng.2]
        · intro _ hU1
          exact hC1_of_U1 hU1 (trig r1) ht1_rng.2 ht1_rng.1 (fun r hr => by
            rw [hr1_eq, Finset.mem_singleton] at hr; rw [hr])
      · have hT2 : Tset.card = 2 := by rw [hTset_card, hFc]
        obtain ⟨t1, t2, ht12, hT_eq⟩ := finset_card_eq_two_lt hT2
        have ht1_rng := hTset_rng t1 (hT_eq ▸ Finset.mem_insert_self t1 {t2})
        have ht2_rng := hTset_rng t2 (hT_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self t2))
        have hsumF : ∑ r ∈ F, (if h : trig r < m then w.val ⟨trig r, h⟩ else 0) =
            w.val ⟨t1, ht1_rng.2⟩ + w.val ⟨t2, ht2_rng.2⟩ := by
          have himg := Finset.sum_image (f := fun t => if h : t < m then w.val ⟨t, h⟩ else 0)
            (g := trig) (s := F) (fun x hx y hy hxy => htrig_inj hx hy hxy)
          rw [← himg, show F.image trig = Tset from rfl, hT_eq,
            Finset.sum_pair (by omega : t1 ≠ t2), dif_pos ht1_rng.2, dif_pos ht2_rng.2]
        refine ⟨w.val ⟨t1, ht1_rng.2⟩, w.val ⟨t2, ht2_rng.2⟩,
          ⟨w.nonneg _, hanti 9 t1 (by omega) ht1_rng.2 ht1_rng.1⟩,
          ⟨w.nonneg _, hanti 10 t2 (by omega) ht2_rng.2 (by omega),
            hanti t1 t2 ht1_rng.2 ht2_rng.2 (by omega)⟩,
          by simpa [hFc] using hsumF, fun h => by omega, ?_⟩
        intro _ hU1
        exact hC1_of_U1 hU1 t2 ht2_rng.2 (by omega) (fun r hr => by
          have hmem : trig r ∈ Tset := Finset.mem_image_of_mem trig hr
          rw [hT_eq, Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with h | h <;> omega)
    obtain ⟨vt1, vt2, hvt1, hvt2, hsumF_eq, hC1_1', hC1_2'⟩ := hF_trigs
    let v12 : Fin 12 → ℝ := fun i => w.val ⟨i.val, by omega⟩
    let b1 : Bool := decide ((⟨1, by decide⟩ : Fin 5) ∈ K0_gt)
    let b2 : Bool := decide ((⟨2, by decide⟩ : Fin 5) ∈ K0_gt)
    let b3 : Bool := decide ((⟨3, by decide⟩ : Fin 5) ∈ K0_gt)
    let b4 : Bool := decide ((⟨4, by decide⟩ : Fin 5) ∈ K0_gt)
    have h0_not_K0gt : (⟨0, hk5⟩ : Fin 5) ∉ K0_gt := fun h => h0_not_K0 (hK0_gt_sub h)
    have hK0gt_card_eq : (K0_gt.card : ℝ) =
        (if b1 then (1 : ℝ) else 0) + (if b2 then 1 else 0) +
        (if b3 then 1 else 0) + (if b4 then 1 else 0) := by
      have : (K0_gt.card : ℝ) = ∑ r : Fin 5, if r ∈ K0_gt then (1 : ℝ) else 0 := by simp
      rw [this, Fin.sum_univ_five]
      simp only [show (0 : Fin 5) = ⟨0, hk5⟩ from rfl, show (1 : Fin 5) = ⟨1, by decide⟩ from rfl,
        show (2 : Fin 5) = ⟨2, by decide⟩ from rfl, show (3 : Fin 5) = ⟨3, by decide⟩ from rfl,
        show (4 : Fin 5) = ⟨4, by decide⟩ from rfl,
        h0_not_K0gt, ↓reduceIte, zero_add, b1, b2, b3, b4, decide_eq_true_eq]
    have hK0gt_sum_eq : ∑ r ∈ K0_gt, bundleVal w.val (init r) =
        (if b1 then v12 1 + v12 8 else 0) + (if b2 then v12 2 + v12 7 else 0) +
        (if b3 then v12 3 + v12 6 else 0) + (if b4 then v12 4 + v12 5 else 0) := by
      calc ∑ r ∈ K0_gt, bundleVal w.val (init r)
          = ∑ r : Fin 5, if r ∈ K0_gt then bundleVal w.val (init r) else 0 := by
            rw [← Finset.sum_filter]; congr 1; ext r; simp
        _ = (if b1 then v12 1 + v12 8 else 0) + (if b2 then v12 2 + v12 7 else 0) +
            (if b3 then v12 3 + v12 6 else 0) + (if b4 then v12 4 + v12 5 else 0) := by
            rw [Fin.sum_univ_five]
            simp only [show (0 : Fin 5) = ⟨0, hk5⟩ from rfl, show (1 : Fin 5) = ⟨1, by decide⟩ from rfl,
              show (2 : Fin 5) = ⟨2, by decide⟩ from rfl, show (3 : Fin 5) = ⟨3, by decide⟩ from rfl,
              show (4 : Fin 5) = ⟨4, by decide⟩ from rfl,
              h0_not_K0gt, ↓reduceIte, zero_add, b1, b2, b3, b4, decide_eq_true_eq,
              init, hvals.2.1, hvals.2.2.1, hvals.2.2.2.1, hvals.2.2.2.2, v12]
            rfl
    have hsum12 : ∑ i : Fin 12, v12 i ≤ 6 :=
      unitWitness_sum_range_le_six w 12 hm
    have hpre_helper : ∀ (a : ℕ) (ha1 : 1 ≤ a) (ha3 : a ≤ 3),
        1 < w.val ⟨a, by omega⟩ + w.val ⟨9 - a, by omega⟩ →
        (∑ j ∈ Finset.Icc (a + 1) (9 - a), if h : j < m then w.val ⟨j, h⟩ else 0) ≤ (5 - a : ℝ) := by
      intro a ha1 ha3 hgt
      have hp := prefix_exclusion_sum w a (9 - a) (by omega) (by omega) hgt
      have heq : (∑ j ∈ Finset.Icc (a + 1) (9 - a), if h : j < m then w.val ⟨j, h⟩ else 0) =
          ∑ g ∈ Finset.univ.filter (fun x : Fin m => a < x.val ∧ x.val ≤ 9 - a), w.val g := by
        refine Finset.sum_bij (fun j hj => (⟨j, by have := (Finset.mem_Icc.mp hj).2; omega⟩ : Fin m))
          (fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            by dsimp; have := (Finset.mem_Icc.mp hj).1; omega, (Finset.mem_Icc.mp hj).2⟩)
          (fun _ _ _ _ h => congrArg Fin.val h)
          (fun g hg => ⟨g.val, Finset.mem_Icc.mpr ⟨by have := (Finset.mem_filter.mp hg).2.1; omega,
            (Finset.mem_filter.mp hg).2.2⟩, Fin.ext rfl⟩)
          (fun j hj => by rw [dif_pos (by have := (Finset.mem_Icc.mp hj).2; omega)])
      rw [heq]; exact hp
    exact halfA_not_S1_f012_arith v12 R vt1 vt2 ⟨F.card, by omega⟩ b1 b2 b3 b4
      (fun i j hij => hanti i.val j.val (by omega) (by omega) hij)
      (w.nonneg _) hsum12 hR2 hRpos hv0_le hvt1 hvt2
      (by
        have hFU1 : (1 : ℝ) ≤ ((F.card + U.card : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ F.card + U.card by omega)
        rw [hK0gt_card_eq, hK0gt_sum_eq, hsumF_eq] at hmaster_gen
        nlinarith)
      (fun hb => by
        have h : (⟨1, by decide⟩ : Fin 5) ∉ K0_gt := by simpa [b1] using hb
        simp only [K0_gt, Finset.mem_filter, Finset.mem_univ, true_and, init, hvals.2.1, not_lt] at h; exact h)
      (fun hb => by
        have h : (⟨2, by decide⟩ : Fin 5) ∉ K0_gt := by simpa [b2] using hb
        simp only [K0_gt, Finset.mem_filter, Finset.mem_univ, true_and, init, hvals.2.2.1, not_lt] at h; exact h)
      (fun hb => by
        have h : (⟨3, by decide⟩ : Fin 5) ∉ K0_gt := by simpa [b3] using hb
        simp only [K0_gt, Finset.mem_filter, Finset.mem_univ, true_and, init, hvals.2.2.2.1, not_lt] at h; exact h)
      (fun hb => by
        have h : (⟨4, by decide⟩ : Fin 5) ∉ K0_gt := by simpa [b4] using hb
        simp only [K0_gt, Finset.mem_filter, Finset.mem_univ, true_and, init, hvals.2.2.2.2, not_lt] at h; exact h)
      (fun hb => by
        have h : (⟨1, by decide⟩ : Fin 5) ∈ K0_gt := by simpa [b1] using hb
        have hgt : 1 < w.val ⟨1, by omega⟩ + w.val ⟨8, by omega⟩ := by
          simp only [K0_gt, Finset.mem_filter, Finset.mem_univ, true_and, init, hvals.2.1] at h; exact h
        have hp := hpre_helper 1 (by omega) (by omega) hgt
        have hIcc : Finset.Icc 2 8 = {2, 3, 4, 5, 6, 7, 8} := by decide
        rw [show 1 + 1 = 2 by rfl, show 9 - 1 = 8 by rfl, hIcc] at hp
        simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Nat.reduceEqDiff,
          or_self, not_false_eq_true, Finset.sum_singleton,
          dif_pos (by omega : 2 < m), dif_pos (by omega : 3 < m), dif_pos (by omega : 4 < m),
          dif_pos (by omega : 5 < m), dif_pos (by omega : 6 < m), dif_pos (by omega : 7 < m),
          dif_pos (by omega : 8 < m)] at hp
        norm_num at hp; dsimp [v12]; linarith)
      (fun hb => by
        have h : (⟨2, by decide⟩ : Fin 5) ∈ K0_gt := by simpa [b2] using hb
        have hgt : 1 < w.val ⟨2, by omega⟩ + w.val ⟨7, by omega⟩ := by
          simp only [K0_gt, Finset.mem_filter, Finset.mem_univ, true_and, init, hvals.2.2.1] at h; exact h
        have hp := hpre_helper 2 (by omega) (by omega) hgt
        have hIcc : Finset.Icc 3 7 = {3, 4, 5, 6, 7} := by decide
        rw [show 2 + 1 = 3 by rfl, show 9 - 2 = 7 by rfl, hIcc] at hp
        simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Nat.reduceEqDiff,
          or_self, not_false_eq_true, Finset.sum_singleton,
          dif_pos (by omega : 3 < m), dif_pos (by omega : 4 < m), dif_pos (by omega : 5 < m),
          dif_pos (by omega : 6 < m), dif_pos (by omega : 7 < m)] at hp
        norm_num at hp; dsimp [v12]; linarith)
      (fun hb => by
        have h : (⟨3, by decide⟩ : Fin 5) ∈ K0_gt := by simpa [b3] using hb
        have hgt : 1 < w.val ⟨3, by omega⟩ + w.val ⟨6, by omega⟩ := by
          simp only [K0_gt, Finset.mem_filter, Finset.mem_univ, true_and, init, hvals.2.2.2.1] at h; exact h
        have hp := hpre_helper 3 (by omega) (by omega) hgt
        have hIcc : Finset.Icc 4 6 = {4, 5, 6} := by decide
        rw [show 3 + 1 = 4 by rfl, show 9 - 3 = 6 by rfl, hIcc] at hp
        simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Nat.reduceEqDiff,
          or_self, not_false_eq_true, Finset.sum_singleton,
          dif_pos (by omega : 4 < m), dif_pos (by omega : 5 < m), dif_pos (by omega : 6 < m)] at hp
        norm_num at hp; dsimp [v12]; linarith)
      (fun _ => by
        by_cases h1 : v12 1 + v12 10 ≤ 1
        · exact Or.inl h1
        · right; push_neg at h1
          have hts := top_split_triple w 1 (by omega) (by omega)
          have h8910 : v12 8 + v12 9 + v12 10 ≤ 1 := by
            dsimp [v12] at h1 ⊢
            exact hts.resolve_left (not_le.mpr h1)
          refine ⟨h8910, ?_, ?_, ?_, next_tier_exclusion w 1 (by omega) (by omega) h1⟩
          · intro hb2; have h2 : 1 < w.val ⟨2, by omega⟩ + w.val ⟨7, by omega⟩ := by
              have h : (⟨2, by decide⟩ : Fin 5) ∈ K0_gt := by simpa [b2] using hb2
              simp only [K0_gt, Finset.mem_filter, Finset.mem_univ, true_and, init, hvals.2.2.1] at h; exact h
            exact two_tier_exclusion w 1 2 (by omega) (by omega) (by omega) h1 h2
          · intro hb3; have h3 : 1 < w.val ⟨3, by omega⟩ + w.val ⟨6, by omega⟩ := by
              have h : (⟨3, by decide⟩ : Fin 5) ∈ K0_gt := by simpa [b3] using hb3
              simp only [K0_gt, Finset.mem_filter, Finset.mem_univ, true_and, init, hvals.2.2.2.1] at h; exact h
            exact two_tier_exclusion w 1 3 (by omega) (by omega) (by omega) h1 h3
          · intro hb4; have h4 : 1 < w.val ⟨4, by omega⟩ + w.val ⟨5, by omega⟩ := by
              have h : (⟨4, by decide⟩ : Fin 5) ∈ K0_gt := by simpa [b4] using hb4
              simp only [K0_gt, Finset.mem_filter, Finset.mem_univ, true_and, init, hvals.2.2.2.2] at h; exact h
            exact two_tier_exclusion w 1 4 (by omega) (by omega) (by omega) h1 h4)
      (fun _ => by
        by_cases h2 : v12 2 + v12 9 ≤ 1
        · exact Or.inl h2
        · right; push_neg at h2
          have hts := top_split_triple w 2 (by omega) (by omega)
          have h789 : v12 7 + v12 8 + v12 9 ≤ 1 := by
            dsimp [v12] at h2 ⊢
            exact hts.resolve_left (not_le.mpr h2)
          refine ⟨h789, ?_, ?_, next_tier_exclusion w 2 (by omega) (by omega) h2⟩
          · intro hb3; have h3 : 1 < w.val ⟨3, by omega⟩ + w.val ⟨6, by omega⟩ := by
              have h : (⟨3, by decide⟩ : Fin 5) ∈ K0_gt := by simpa [b3] using hb3
              simp only [K0_gt, Finset.mem_filter, Finset.mem_univ, true_and, init, hvals.2.2.2.1] at h; exact h
            exact two_tier_exclusion w 2 3 (by omega) (by omega) (by omega) h2 h3
          · intro hb4; have h4 : 1 < w.val ⟨4, by omega⟩ + w.val ⟨5, by omega⟩ := by
              have h : (⟨4, by decide⟩ : Fin 5) ∈ K0_gt := by simpa [b4] using hb4
              simp only [K0_gt, Finset.mem_filter, Finset.mem_univ, true_and, init, hvals.2.2.2.2] at h; exact h
            exact two_tier_exclusion w 2 4 (by omega) (by omega) (by omega) h2 h4)
      (fun _ => by
        by_cases h3 : v12 3 + v12 8 ≤ 1
        · exact Or.inl h3
        · right; push_neg at h3
          have hts := top_split_triple w 3 (by omega) (by omega)
          have h678 : v12 6 + v12 7 + v12 8 ≤ 1 := by
            dsimp [v12] at h3 ⊢
            exact hts.resolve_left (not_le.mpr h3)
          refine ⟨h678, ?_, next_tier_exclusion w 3 (by omega) (by omega) h3⟩
          intro hb4; have h4 : 1 < w.val ⟨4, by omega⟩ + w.val ⟨5, by omega⟩ := by
            have h : (⟨4, by decide⟩ : Fin 5) ∈ K0_gt := by simpa [b4] using hb4
            simp only [K0_gt, Finset.mem_filter, Finset.mem_univ, true_and, init, hvals.2.2.2.2] at h; exact h
          exact two_tier_exclusion w 3 4 (by omega) (by omega) (by omega) h3 h4)
      (fun _ => top_split_triple w 4 (by omega) (by omega))
      (fun hf hb1 hb2 hb3 => by
        have hFc : F.card = 1 := congrArg Fin.val hf
        have h1m : (⟨1, by decide⟩ : Fin 5) ∈ K0 := hK0_gt_sub (by simpa [b1] using hb1)
        have h2m : (⟨2, by decide⟩ : Fin 5) ∈ K0 := hK0_gt_sub (by simpa [b2] using hb2)
        have h3m : (⟨3, by decide⟩ : Fin 5) ∈ K0 := hK0_gt_sub (by simpa [b3] using hb3)
        have hK3 : 3 ≤ K0.card := by
          have hsub : ({⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩} : Finset (Fin 5)) ⊆ K0 := by
            intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | rfl <;> assumption
          have hc := Finset.card_le_card hsub; simpa using hc
        exact hC1_1' hFc (by omega))
      (fun hf hb1 hb2 => by
        have hFc : F.card = 2 := congrArg Fin.val hf
        have h1m : (⟨1, by decide⟩ : Fin 5) ∈ K0 := hK0_gt_sub (by simpa [b1] using hb1)
        have h2m : (⟨2, by decide⟩ : Fin 5) ∈ K0 := hK0_gt_sub (by simpa [b2] using hb2)
        have hK2 : 2 ≤ K0.card := by
          have hsub : ({⟨1, by decide⟩, ⟨2, by decide⟩} : Finset (Fin 5)) ⊆ K0 := by
            intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> assumption
          have hc := Finset.card_le_card hsub; simpa using hc
        exact hC1_2' hFc (by omega))
      (by
        have hK0gt_nat : K0_gt.card =
            (if b1 then (1 : ℕ) else 0) + (if b2 then 1 else 0) +
            (if b3 then 1 else 0) + (if b4 then 1 else 0) := by
          have : K0_gt.card = ∑ r : Fin 5, if r ∈ K0_gt then 1 else 0 := by simp
          rw [this, Fin.sum_univ_five]
          simp only [show (0 : Fin 5) = ⟨0, hk5⟩ from rfl, show (1 : Fin 5) = ⟨1, by decide⟩ from rfl,
            show (2 : Fin 5) = ⟨2, by decide⟩ from rfl, show (3 : Fin 5) = ⟨3, by decide⟩ from rfl,
            show (4 : Fin 5) = ⟨4, by decide⟩ from rfl,
            h0_not_K0gt, ↓reduceIte, zero_add, b1, b2, b3, b4, decide_eq_true_eq]
        have hleK0 := Finset.card_le_card hK0_gt_sub
        have hU_pos : 1 ≤ U.card := Finset.card_pos.mpr ⟨u, huU⟩
        dsimp only; omega)
  · -- F.card = 3, K0.card = 1, U.card = 1!
    have hF3 : F.card = 3 := by omega
    have hK1 : K0.card = 1 := by omega
    have hU1 : U.card = 1 := by omega
    obtain ⟨k0_5, hk0_eq⟩ := Finset.card_eq_one.mp hK1
    have hk0_ne0 : k0_5 ≠ ⟨0, hk5⟩ := fun h => h0_not_K0 (hk0_eq ▸ h ▸ Finset.mem_singleton_self _)
    have hk0_pos : 1 ≤ k0_5.val := by have := Fin.val_ne_of_ne hk0_ne0; dsimp at this; omega
    let k0 : Fin 4 := ⟨k0_5.val - 1, by omega⟩
    have hk0_val : k0.val + 1 = k0_5.val := by simp [k0]; omega
    have hK0_init_val : bundleVal w.val (init k0_5) =
        match k0 with
        | 0 => w.val ⟨1, by omega⟩ + w.val ⟨8, by omega⟩
        | 1 => w.val ⟨2, by omega⟩ + w.val ⟨7, by omega⟩
        | 2 => w.val ⟨3, by omega⟩ + w.val ⟨6, by omega⟩
        | 3 => w.val ⟨4, by omega⟩ + w.val ⟨5, by omega⟩ := by
      fin_cases k0_5
      · exact absurd rfl hk0_ne0
      · simpa [k0] using hvals.2.1
      · simpa [k0] using hvals.2.2.1
      · simpa [k0] using hvals.2.2.2.1
      · simpa [k0] using hvals.2.2.2.2
    clear_value k0
    -- Three sorted triggers 9 ≤ t1 < t2 < t3 < m
    let Tset : Finset ℕ := F.image trig
    have hT3 : Tset.card = 3 := by rw [Finset.card_image_of_injOn htrig_inj, hF3]
    obtain ⟨t1, t2, t3, ht12, ht23, hT_eq⟩ := finset_card_eq_three_lt hT3
    have ht1_rng : 9 ≤ t1 ∧ t1 < m := by
      have hm1 : t1 ∈ Tset := hT_eq ▸ Finset.mem_insert_self t1 _
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hm1; exact htrig_rng r hr
    have ht2_rng : 9 ≤ t2 ∧ t2 < m := by
      have hm2 : t2 ∈ Tset := hT_eq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self t2 _)
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hm2; exact htrig_rng r hr
    have ht3_rng : 9 ≤ t3 ∧ t3 < m := by
      have hm3 : t3 ∈ Tset := hT_eq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self t3))
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hm3; exact htrig_rng r hr
    have hC1_t3 : w.val ⟨0, by omega⟩ + w.val ⟨t3, ht3_rng.2⟩ ≤ 1 :=
      hC1_of_U1 hU1 t3 ht3_rng.2 (by omega) (fun r hr => by
        have hmem : trig r ∈ Tset := Finset.mem_image_of_mem trig hr
        rw [hT_eq, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with h | h | h <;> omega)
    have hsumF_eq : ∑ r ∈ F, (if h : trig r < m then w.val ⟨trig r, h⟩ else 0) =
        w.val ⟨t1, ht1_rng.2⟩ + w.val ⟨t2, ht2_rng.2⟩ + w.val ⟨t3, ht3_rng.2⟩ := by
      have himg := Finset.sum_image (f := fun t => if h : t < m then w.val ⟨t, h⟩ else 0)
        (g := trig) (s := F) (fun x hx y hy hxy => htrig_inj hx hy hxy)
      rw [← himg, show F.image trig = Tset from rfl, hT_eq,
        Finset.sum_insert (by simp; omega), Finset.sum_pair (by omega : t2 ≠ t3),
        dif_pos ht1_rng.2, dif_pos ht2_rng.2, dif_pos ht3_rng.2]
      ring
    -- Helper: prefix_exclusion for k0
    have hpre_k0 : (k0 = 0 → w.val ⟨1, by omega⟩ + w.val ⟨8, by omega⟩ ≤ 1 ∨
          w.val ⟨2, by omega⟩ + w.val ⟨3, by omega⟩ + w.val ⟨4, by omega⟩ + w.val ⟨5, by omega⟩ +
          w.val ⟨6, by omega⟩ + w.val ⟨7, by omega⟩ + w.val ⟨8, by omega⟩ ≤ 4) ∧
        (k0 = 1 → w.val ⟨2, by omega⟩ + w.val ⟨7, by omega⟩ ≤ 1 ∨
          w.val ⟨3, by omega⟩ + w.val ⟨4, by omega⟩ + w.val ⟨5, by omega⟩ +
          w.val ⟨6, by omega⟩ + w.val ⟨7, by omega⟩ ≤ 3) ∧
        (k0 = 2 → w.val ⟨3, by omega⟩ + w.val ⟨6, by omega⟩ ≤ 1 ∨
          w.val ⟨4, by omega⟩ + w.val ⟨5, by omega⟩ + w.val ⟨6, by omega⟩ ≤ 2) := by
      have hpre_h : ∀ (a : ℕ) (ha1 : 1 ≤ a) (ha3 : a ≤ 3),
          1 < w.val ⟨a, by omega⟩ + w.val ⟨9 - a, by omega⟩ →
          (∑ j ∈ Finset.Icc (a + 1) (9 - a), if h : j < m then w.val ⟨j, h⟩ else 0) ≤ (5 - a : ℝ) := by
        intro a ha1 ha3 hgt
        have hp := prefix_exclusion_sum w a (9 - a) (by omega) (by omega) hgt
        have heq : (∑ j ∈ Finset.Icc (a + 1) (9 - a), if h : j < m then w.val ⟨j, h⟩ else 0) =
            ∑ g ∈ Finset.univ.filter (fun x : Fin m => a < x.val ∧ x.val ≤ 9 - a), w.val g := by
          refine Finset.sum_bij (fun j hj => (⟨j, by have := (Finset.mem_Icc.mp hj).2; omega⟩ : Fin m))
            (fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              by dsimp; have := (Finset.mem_Icc.mp hj).1; omega, (Finset.mem_Icc.mp hj).2⟩)
            (fun _ _ _ _ h => congrArg Fin.val h)
            (fun g hg => ⟨g.val, Finset.mem_Icc.mpr ⟨by have := (Finset.mem_filter.mp hg).2.1; omega,
              (Finset.mem_filter.mp hg).2.2⟩, Fin.ext rfl⟩)
            (fun j hj => by rw [dif_pos (by have := (Finset.mem_Icc.mp hj).2; omega)])
        rw [heq]; exact hp
      refine ⟨fun _ => ?_, fun _ => ?_, fun _ => ?_⟩
      · by_cases h : w.val ⟨1, by omega⟩ + w.val ⟨8, by omega⟩ ≤ 1
        · exact Or.inl h
        · right; push_neg at h
          have hp := hpre_h 1 (by omega) (by omega) h
          have hIcc : Finset.Icc 2 8 = {2, 3, 4, 5, 6, 7, 8} := by decide
          rw [show 1 + 1 = 2 by rfl, show 9 - 1 = 8 by rfl, hIcc] at hp
          simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Nat.reduceEqDiff,
            or_self, not_false_eq_true, Finset.sum_singleton,
            dif_pos (by omega : 2 < m), dif_pos (by omega : 3 < m), dif_pos (by omega : 4 < m),
            dif_pos (by omega : 5 < m), dif_pos (by omega : 6 < m), dif_pos (by omega : 7 < m),
            dif_pos (by omega : 8 < m)] at hp; norm_num at hp; linarith
      · by_cases h : w.val ⟨2, by omega⟩ + w.val ⟨7, by omega⟩ ≤ 1
        · exact Or.inl h
        · right; push_neg at h
          have hp := hpre_h 2 (by omega) (by omega) h
          have hIcc : Finset.Icc 3 7 = {3, 4, 5, 6, 7} := by decide
          rw [show 2 + 1 = 3 by rfl, show 9 - 2 = 7 by rfl, hIcc] at hp
          simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Nat.reduceEqDiff,
            or_self, not_false_eq_true, Finset.sum_singleton,
            dif_pos (by omega : 3 < m), dif_pos (by omega : 4 < m), dif_pos (by omega : 5 < m),
            dif_pos (by omega : 6 < m), dif_pos (by omega : 7 < m)] at hp; norm_num at hp; linarith
      · by_cases h : w.val ⟨3, by omega⟩ + w.val ⟨6, by omega⟩ ≤ 1
        · exact Or.inl h
        · right; push_neg at h
          have hp := hpre_h 3 (by omega) (by omega) h
          have hIcc : Finset.Icc 4 6 = {4, 5, 6} := by decide
          rw [show 3 + 1 = 4 by rfl, show 9 - 3 = 6 by rfl, hIcc] at hp
          simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Nat.reduceEqDiff,
            or_self, not_false_eq_true, Finset.sum_singleton,
            dif_pos (by omega : 4 < m), dif_pos (by omega : 5 < m), dif_pos (by omega : 6 < m)] at hp; norm_num at hp; linarith
    -- Split on t3 = 11 vs t3 ≥ 12
    by_cases ht3_11 : t3 = 11
    · -- Subcase 3a: t1 = 9, t2 = 10, t3 = 11!
      have ht1_eq : t1 = 9 := by omega
      have ht2_eq : t2 = 10 := by omega
      let tail : Finset (Fin m) := Finset.univ.filter (fun g : Fin m => 12 ≤ g.val)
      set T : ℝ := ∑ g ∈ tail, w.val g with hT_def
      have hTnn : 0 ≤ T := Finset.sum_nonneg (fun g _ => w.nonneg g)
      have hU_eq : U = {u} := Finset.card_eq_one.mp hU1 |>.elim fun x hx => by
        have : u = x := Finset.mem_singleton.mp (hx ▸ huU); rw [hx, this]
      -- All r ≠ u are frozen by step 12, so tail ⊆ Bm u!
      have hfrozen12 : ∀ r : Fin 5, r ≠ u →
          lptRun hk5 w.val init 9 m le_rfl r = lptRun hk5 w.val init 9 12 hm r := by
        intro r hru
        have hr_notU : r ∉ U := by rw [hU_eq, Finset.mem_singleton]; exact hru
        have hmem : r ∈ K0 ∪ F ∪ U := by rw [hpart5]; exact Finset.mem_univ r
        simp only [Finset.mem_union] at hmem
        rcases hmem with (hK | hF) | hU'
        · have hfr := hK0_frozen r hK
          have hsub1 := lptRun_mono hk5 w.val init 9 9 12 (by omega) hm r
          rw [lptRun_le_start hk5 w.val init 9 9 le_rfl (by omega)] at hsub1
          have hsub2 := lptRun_mono hk5 w.val init 9 12 m hm le_rfl r
          exact Finset.Subset.antisymm (by change Bm r ⊆ _; rw [hfr]; exact hsub1) hsub2
        · have htr := (htrig_rng r hF).2
          have htr_le : trig r + 1 ≤ 12 := by
            have hmem' : trig r ∈ Tset := Finset.mem_image_of_mem trig hF
            rw [hT_eq, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hmem'
            rcases hmem' with h | h | h <;> omega
          obtain ⟨_, _, _, hfin⟩ := htrig_spec r hF htr
          exact Finset.Subset.antisymm (hfin ▸ lptRun_mono hk5 w.val init 9 (trig r + 1) 12 htr_le hm r)
            (lptRun_mono hk5 w.val init 9 12 m hm le_rfl r)
        · exact absurd hU' hr_notU
      have htail_in_u := lptRun_tail_in_unique_unfinished hk5 w.val init 9 (by omega) hdisj hcov
        u 12 (by omega) hm hfrozen12
      -- Therefore B_12 u + T ≤ Bm u = 1 - R, so B_12 u ≤ 1 - R - T!
      have hB12_u_le : bundleVal w.val (lptRun hk5 w.val init 9 12 hm u) ≤ 1 - R - T := by
        have hdisj_ut : Disjoint (lptRun hk5 w.val init 9 12 hm u) tail := by
          rw [Finset.disjoint_left]; intro g hgu hgt
          have hlt := lptRun_mem_lt hk5 w.val init 9 (by omega) hdisj hcov 12 (by omega) hm u g hgu
          have hge := (Finset.mem_filter.mp hgt).2; omega
        have hunion_sub : lptRun hk5 w.val init 9 12 hm u ∪ tail ⊆ Bm u := by
          intro g hg; rcases Finset.mem_union.mp hg with h1 | h2
          · exact lptRun_mono hk5 w.val init 9 12 m hm le_rfl u h1
          · exact htail_in_u g (Finset.mem_filter.mp h2).2
        have hle := Finset.sum_le_sum_of_subset_of_nonneg hunion_sub (fun g _ _ => w.nonneg g)
        rw [Finset.sum_union hdisj_ut] at hle; unfold bundleVal at *; linarith
      -- Every r ∈ F has B_{trig r} r ≤ B_{trig r} u ≤ B_12 u ≤ 1 - R - T, so Bm r ≤ 1 - R - T + v(trig r)!
      have hF_le_T : ∀ r ∈ F, ∀ (hr : trig r < m),
          bundleVal w.val (Bm r) ≤ 1 - R - T + w.val ⟨trig r, hr⟩ := by
        intro r hr htr
        obtain ⟨hch, _, _, hfinal⟩ := htrig_spec r hr htr
        have hst : 9 ≤ trig r := (htrig_rng r hr).1
        have htr12 : trig r ≤ 12 := by
          have hmem' : trig r ∈ Tset := Finset.mem_image_of_mem trig hr
          rw [hT_eq, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hmem'
          rcases hmem' with h | h | h <;> omega
        have hu_tr : bundleVal w.val (lptRun hk5 w.val init 9 (trig r) (Nat.le_of_lt htr) u) < 1 :=
          lt_of_le_of_lt (lptRun_val_mono hk5 w.val w.nonneg init 9 (trig r) m (Nat.le_of_lt htr) le_rfl u) hu
        have hmin : bundleVal w.val (lptRun hk5 w.val init 9 (trig r) (Nat.le_of_lt htr) r) ≤
            bundleVal w.val (lptRun hk5 w.val init 9 (trig r) (Nat.le_of_lt htr) u) := by
          have hs := (lptChoice_spec hk5 w.val w.nonneg init 9 (trig r) htr u hu).2 u hu_tr
          rw [hch] at hs; exact hs
        have hu12 : bundleVal w.val (lptRun hk5 w.val init 9 (trig r) (Nat.le_of_lt htr) u) ≤
            bundleVal w.val (lptRun hk5 w.val init 9 12 hm u) :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (lptRun_mono hk5 w.val init 9 (trig r) 12 htr12 hm u) (fun g _ _ => w.nonneg g)
        have hBm_eq : Bm r = insert ⟨trig r, htr⟩ (lptRun hk5 w.val init 9 (trig r) (Nat.le_of_lt htr) r) := by
          change lptRun hk5 w.val init 9 m le_rfl r = _
          rw [hfinal, lptRun_succ_ge hk5 w.val init 9 (trig r) hst htr, hch, Function.update_self]
        have hle_ins : bundleVal w.val (Bm r) ≤
            w.val ⟨trig r, htr⟩ + bundleVal w.val (lptRun hk5 w.val init 9 (trig r) (Nat.le_of_lt htr) r) := by
          rw [hBm_eq]; unfold bundleVal
          by_cases hm' : ⟨trig r, htr⟩ ∈ lptRun hk5 w.val init 9 (trig r) (Nat.le_of_lt htr) r
          · rw [Finset.insert_eq_of_mem hm']; linarith only [w.nonneg ⟨trig r, htr⟩]
          · rw [Finset.sum_insert hm']
        linarith
      -- Also init r ≤ 1 - R - T for every r ≠ k0_5!
      have hinit_le_T : ∀ r : Fin 5, r ≠ k0_5 → bundleVal w.val (init r) ≤ 1 - R - T := by
        intro r hr
        have hr_notK0 : r ∉ K0 := by rw [hk0_eq, Finset.mem_singleton]; exact hr
        have hmem : r ∈ K0 ∪ F ∪ U := by rw [hpart5]; exact Finset.mem_univ r
        simp only [Finset.mem_union] at hmem
        rcases hmem with (hK | hF) | hU'
        · exact absurd hK hr_notK0
        · have htr := (htrig_rng r hF).2
          have hst := (htrig_rng r hF).1
          have htr12 : trig r ≤ 12 := by
            have hmem' : trig r ∈ Tset := Finset.mem_image_of_mem trig hF
            rw [hT_eq, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hmem'
            rcases hmem' with h | h | h <;> omega
          obtain ⟨hch, _, _, _⟩ := htrig_spec r hF htr
          have h1 : bundleVal w.val (init r) ≤
              bundleVal w.val (lptRun hk5 w.val init 9 (trig r) (Nat.le_of_lt htr) r) := by
            have hsub := lptRun_mono hk5 w.val init 9 9 (trig r) hst (Nat.le_of_lt htr) r
            rw [lptRun_le_start hk5 w.val init 9 9 le_rfl (by omega)] at hsub
            exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun g _ _ => w.nonneg g)
          have hu_tr : bundleVal w.val (lptRun hk5 w.val init 9 (trig r) (Nat.le_of_lt htr) u) < 1 :=
            lt_of_le_of_lt (lptRun_val_mono hk5 w.val w.nonneg init 9 (trig r) m (Nat.le_of_lt htr) le_rfl u) hu
          have h2 : bundleVal w.val (lptRun hk5 w.val init 9 (trig r) (Nat.le_of_lt htr) r) ≤
              bundleVal w.val (lptRun hk5 w.val init 9 (trig r) (Nat.le_of_lt htr) u) := by
            have hs := (lptChoice_spec hk5 w.val w.nonneg init 9 (trig r) htr u hu).2 u hu_tr
            rw [hch] at hs; exact hs
          have h3 : bundleVal w.val (lptRun hk5 w.val init 9 (trig r) (Nat.le_of_lt htr) u) ≤
              bundleVal w.val (lptRun hk5 w.val init 9 12 hm u) :=
            Finset.sum_le_sum_of_subset_of_nonneg
              (lptRun_mono hk5 w.val init 9 (trig r) 12 htr12 hm u) (fun g _ _ => w.nonneg g)
          linarith
        · rw [hU_eq, Finset.mem_singleton] at hU'; subst hU'
          have hsub := lptRun_mono hk5 w.val init 9 9 12 (by omega) hm r
          rw [lptRun_le_start hk5 w.val init 9 9 le_rfl (by omega)] at hsub
          have h1 : bundleVal w.val (init r) ≤ bundleVal w.val (lptRun hk5 w.val init 9 12 hm r) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun g _ _ => w.nonneg g)
          linarith
      -- Sum identity: (∑_{i < 12} v_i) + T = 6
      let v12 : Fin 12 → ℝ := fun i => w.val ⟨i.val, by omega⟩
      have hsum12_T : (∑ i : Fin 12, v12 i) + T = 6 := by
        have htot : ∑ g ∈ Finset.univ, w.val g = 6 := w.total_val
        let pref := Finset.univ.filter (fun g : Fin m => g.val < 12)
        have hdisj_pt : Disjoint pref tail := by
          rw [Finset.disjoint_left]; intro g hg1 hg2
          have := (Finset.mem_filter.mp hg1).2; have := (Finset.mem_filter.mp hg2).2; omega
        have hunion_pt : pref ∪ tail = Finset.univ := by
          ext g; simp only [pref, tail, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          omega
        have hpref_eq : ∑ i : Fin 12, v12 i = ∑ g ∈ pref, w.val g := by
          symm
          refine Finset.sum_bij (fun g hg => (⟨g.val, (Finset.mem_filter.mp hg).2⟩ : Fin 12))
            (fun _ _ => Finset.mem_univ _)
            (fun g1 _ g2 _ h => Fin.ext (congrArg (Fin.val : Fin 12 → ℕ) h))
            (fun i _ => ⟨⟨i.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩, Fin.ext rfl⟩)
            (fun _ _ => rfl)
        rw [hpref_eq, hT_def, ← Finset.sum_union hdisj_pt, hunion_pt]; exact htot
      -- Master inequality with 3T: 6 = init(k0) + ∑_F Bm + (1 - R) ≤ init(k0) + 3(1-R-T) + v9+v10+v11 + (1-R)
      have hmaster_T : 2 + 4 * R + 3 * T ≤
          (match k0 with | 0 => v12 1 + v12 8 | 1 => v12 2 + v12 7 | 2 => v12 3 + v12 6 | 3 => v12 4 + v12 5) +
          v12 9 + v12 10 + v12 11 := by
        have hF_sum_T : ∑ r ∈ F, bundleVal w.val (Bm r) ≤
            3 * (1 - R - T) + w.val ⟨9, by omega⟩ + w.val ⟨10, by omega⟩ + w.val ⟨11, by omega⟩ := by
          have h1 : ∑ r ∈ F, bundleVal w.val (Bm r) ≤
              (F.card : ℝ) * (1 - R - T) + ∑ r ∈ F, (if h : trig r < m then w.val ⟨trig r, h⟩ else 0) := by
            calc ∑ r ∈ F, bundleVal w.val (Bm r)
                ≤ ∑ r ∈ F, ((1 - R - T) + (if h : trig r < m then w.val ⟨trig r, h⟩ else 0)) := by
                  refine Finset.sum_le_sum (fun r hr => ?_)
                  have htr := (htrig_rng r hr).2; rw [dif_pos htr]; exact hF_le_T r hr htr
              _ = (F.card : ℝ) * (1 - R - T) + ∑ r ∈ F, (if h : trig r < m then w.val ⟨trig r, h⟩ else 0) := by
                  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
          rw [hF3, hsumF_eq] at h1
          have ht1v : w.val ⟨t1, ht1_rng.2⟩ = w.val ⟨9, by omega⟩ := congrArg w.val (Fin.ext ht1_eq)
          have ht2v : w.val ⟨t2, ht2_rng.2⟩ = w.val ⟨10, by omega⟩ := congrArg w.val (Fin.ext ht2_eq)
          have ht3v : w.val ⟨t3, ht3_rng.2⟩ = w.val ⟨11, by omega⟩ := congrArg w.val (Fin.ext ht3_11)
          rw [ht1v, ht2v, ht3v] at h1; push_cast at h1; linarith
        have hK0_sum_eq : ∑ r ∈ K0, bundleVal w.val (init r) = bundleVal w.val (init k0_5) := by
          rw [hk0_eq, Finset.sum_singleton]
        have hU_sum_eq : ∑ r ∈ U, bundleVal w.val (Bm r) = 1 - R := by
          rw [hU_eq, Finset.sum_singleton]; linarith
        rw [hK0_sum_eq, hK0_init_val, hU_sum_eq] at hsum_split
        fin_cases k0 <;> (dsimp [v12] at hsum_split ⊢; linarith)
      have hC1_11 : v12 0 + v12 11 ≤ 1 := by
        have ht3v : w.val ⟨t3, ht3_rng.2⟩ = w.val ⟨11, by omega⟩ := congrArg w.val (Fin.ext ht3_11)
        rw [ht3v] at hC1_t3; exact hC1_t3
      exact halfA_not_S1_f3_t11_arith v12 R T k0
        (fun i j hij => hanti i.val j.val (by omega) (by omega) hij)
        (w.nonneg _) hRpos hTnn hsum12_T hR2 hC1_11
        (by have := hinit_le_T ⟨0, hk5⟩ hk0_ne0.symm; dsimp only [init] at this; rw [hvals.1] at this; exact this)
        ⟨fun h => by
            have hne : (⟨1, by decide⟩ : Fin 5) ≠ k0_5 := fun heq => h (Fin.ext (by
              have : 1 = k0_5.val := congrArg Fin.val heq; omega))
            have := hinit_le_T ⟨1, by decide⟩ hne; dsimp only [init] at this; rw [hvals.2.1] at this; exact this,
          fun h => by
            have hne : (⟨2, by decide⟩ : Fin 5) ≠ k0_5 := fun heq => h (Fin.ext (by
              have : 2 = k0_5.val := congrArg Fin.val heq; omega))
            have := hinit_le_T ⟨2, by decide⟩ hne; dsimp only [init] at this; rw [hvals.2.2.1] at this; exact this,
          fun h => by
            have hne : (⟨3, by decide⟩ : Fin 5) ≠ k0_5 := fun heq => h (Fin.ext (by
              have : 3 = k0_5.val := congrArg Fin.val heq; omega))
            have := hinit_le_T ⟨3, by decide⟩ hne; dsimp only [init] at this; rw [hvals.2.2.2.1] at this; exact this,
          fun h => by
            have hne : (⟨4, by decide⟩ : Fin 5) ≠ k0_5 := fun heq => h (Fin.ext (by
              have : 4 = k0_5.val := congrArg Fin.val heq; omega))
            have := hinit_le_T ⟨4, by decide⟩ hne; dsimp only [init] at this; rw [hvals.2.2.2.2] at this; exact this⟩
        (by fin_cases k0 <;> exact hmaster_T)
        (by fin_cases k0
            · exact top_split_triple w 1 (by omega) (by omega)
            · exact top_split_triple w 2 (by omega) (by omega)
            · exact top_split_triple w 3 (by omega) (by omega)
            · exact top_split_triple w 4 (by omega) (by omega))
        (by fin_cases k0
            · exact hpre_k0.1 rfl
            · exact hpre_k0.2.1 rfl
            · exact hpre_k0.2.2 rfl
            · trivial)
    · -- Subcase 3b: t3 ≥ 12, so m ≥ 13!
      have ht3_ge12 : 12 ≤ t3 := by omega
      have hm13 : 13 ≤ m := by omega
      let v13 : Fin 13 → ℝ := fun i => w.val ⟨i.val, by omega⟩
      have hsum13 : ∑ i : Fin 13, v13 i ≤ 6 :=
        unitWitness_sum_range_le_six w 13 hm13
      -- 13 items in 6 cells => v_10 + v_11 + v_12 ≤ 1
      have h13_triple : v13 10 + v13 11 + v13 12 ≤ 1 := by
        let T13 : Finset (Fin m) := Finset.univ.filter (fun x : Fin m => x.val < 13)
        have hT13_card : T13.card = 13 := by
          have hbij : T13 = (Finset.range 13).attach.image
              (fun i => (⟨i.1, by have := Finset.mem_range.mp i.2; omega⟩ : Fin m)) := by
            ext x; simp only [T13, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
              Finset.mem_attach, true_and, Subtype.exists, Finset.mem_range]
            exact ⟨fun hx => ⟨x.val, hx, rfl⟩, fun ⟨i, hi, h⟩ => h ▸ hi⟩
          rw [hbij, Finset.card_image_of_injective]
          · rw [Finset.card_attach, Finset.card_range]
          · intro i j hij; exact Subtype.ext (congrArg Fin.val hij)
        have hsum_c : ∑ q : Fin 6, (T13.filter (fun g => w.cellOf g = q)).card = 13 := by
          have hbiU : T13 = Finset.univ.biUnion (fun q : Fin 6 => T13.filter (fun g => w.cellOf g = q)) := by
            ext g; simp
          rw [← hT13_card]; conv_rhs => rw [hbiU]
          rw [Finset.card_biUnion]
          intro q1 _ q2 _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro g hg1 hg2
          exact hne ((Finset.mem_filter.mp hg1).2.symm.trans (Finset.mem_filter.mp hg2).2)
        have hex3 : ∃ q : Fin 6, 3 ≤ (T13.filter (fun g => w.cellOf g = q)).card := by
          by_contra hall; push_neg at hall
          have hle : ∑ q : Fin 6, (T13.filter (fun g => w.cellOf g = q)).card ≤ 12 := by
            calc ∑ q : Fin 6, (T13.filter (fun g => w.cellOf g = q)).card
                ≤ ∑ _q : Fin 6, 2 := Finset.sum_le_sum (fun q _ => Nat.lt_succ_iff.mp (hall q))
              _ = 12 := by decide
          omega
        obtain ⟨q, hq3⟩ := hex3
        let S := T13.filter (fun g => w.cellOf g = q)
        have hS_sub : S ⊆ w.cell q := fun g hg =>
          (Finset.mem_filter.mp hg).2 ▸ w.mem_cellOf g
        have hS_le : ∑ g ∈ S, w.val g ≤ 1 := by
          calc ∑ g ∈ S, w.val g ≤ ∑ g ∈ w.cell q, w.val g :=
                Finset.sum_le_sum_of_subset_of_nonneg hS_sub (fun g _ _ => w.nonneg g)
            _ = 1 := w.cell_val q
        have hS_bound : ∀ g ∈ S, g.val < 13 := fun g hg =>
          (Finset.mem_filter.mp (Finset.mem_filter.mp hg).1).2
        have ht3 := sum_ge_tail_of_card w (S := S) (n := 13) (k := 3)
          (by omega) (by omega) hS_bound hq3
        rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at ht3
        dsimp [bundleVal, v13] at ht3 ⊢; linarith
      -- Helper: if item j ∈ {9, 10, 11} is NOT a trigger, its chosen bundle b ≠ k0_5 has init b + v_j ≤ 1 - R!
      have hnon_trig : ∀ (j : ℕ) (hj : j < m) (h9j : 9 ≤ j), j ∉ Tset →
          let b := lptChoice hk5 w.val init 9 j hj
          b ≠ k0_5 ∧ bundleVal w.val (init b) + w.val ⟨j, hj⟩ ≤ 1 - R := by
        intro j hj h9j hj_not
        let b := lptChoice hk5 w.val init 9 j hj
        have hBj_lt : bundleVal w.val (lptRun hk5 w.val init 9 j (Nat.le_of_lt hj) b) < 1 :=
          (lptChoice_spec hk5 w.val w.nonneg init 9 j hj u hu).1
        have hb_ne_k0 : b ≠ k0_5 := by
          intro hbk
          have h1 : 1 ≤ bundleVal w.val (init b) := by
            have hk0_mem : k0_5 ∈ K0 := hk0_eq ▸ Finset.mem_singleton_self k0_5
            rw [hbk]; exact (Finset.mem_filter.mp hk0_mem).2
          have h2 : bundleVal w.val (init b) ≤ bundleVal w.val (lptRun hk5 w.val init 9 j (Nat.le_of_lt hj) b) := by
            have hsub := lptRun_mono hk5 w.val init 9 9 j h9j (Nat.le_of_lt hj) b
            rw [lptRun_le_start hk5 w.val init 9 9 le_rfl (by omega)] at hsub
            exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun g _ _ => w.nonneg g)
          linarith
        have hBj1_lt : bundleVal w.val (lptRun hk5 w.val init 9 (j + 1) hj b) < 1 := by
          by_contra hge; push_neg at hge
          have hb_init_lt : bundleVal w.val (init b) < 1 := by
            have hsub := lptRun_mono hk5 w.val init 9 9 j h9j (Nat.le_of_lt hj) b
            rw [lptRun_le_start hk5 w.val init 9 9 le_rfl (by omega)] at hsub
            have h1 : bundleVal w.val (init b) ≤ bundleVal w.val (lptRun hk5 w.val init 9 j (Nat.le_of_lt hj) b) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub (fun g _ _ => w.nonneg g)
            linarith
          have hb_end_ge : 1 ≤ bundleVal w.val (Bm b) := by
            have h1 : bundleVal w.val (lptRun hk5 w.val init 9 (j + 1) hj b) ≤ bundleVal w.val (Bm b) :=
              lptRun_val_mono hk5 w.val w.nonneg init 9 (j + 1) m hj le_rfl b
            linarith
          have hbF : b ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb_init_lt, hb_end_ge⟩
          have htr := (htrig_rng b hbF).2
          obtain ⟨_, hlt_tr, hge_tr, _⟩ := htrig_spec b hbF htr
          have hjeq : trig b = j := by
            by_contra hne
            rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
            · have hle := lptRun_val_mono hk5 w.val w.nonneg init 9 (trig b + 1) j (by omega) (Nat.le_of_lt hj) b
              linarith
            · have hle := lptRun_val_mono hk5 w.val w.nonneg init 9 (j + 1) (trig b) (by omega) (Nat.le_of_lt htr) b
              linarith
          exact hj_not (hjeq ▸ Finset.mem_image_of_mem trig hbF)
        have hBj1_le_R : bundleVal w.val (lptRun hk5 w.val init 9 (j + 1) hj b) ≤ 1 - R := by
          have hmem : b ∈ K0 ∪ F ∪ U := by rw [hpart5]; exact Finset.mem_univ b
          simp only [Finset.mem_union] at hmem
          rcases hmem with (hK | hF) | hU'
          · rw [hk0_eq, Finset.mem_singleton] at hK; exact absurd hK hb_ne_k0
          · have htr := (htrig_rng b hF).2
            obtain ⟨hch_b, _, hge_tr, _⟩ := htrig_spec b hF htr
            have htr_gt : j + 1 ≤ trig b := by
              by_contra hlt; push_neg at hlt
              have hle := lptRun_val_mono hk5 w.val w.nonneg init 9 (trig b + 1) (j + 1) (by omega) hj b
              linarith
            have h1 := lptRun_val_mono hk5 w.val w.nonneg init 9 (j + 1) (trig b) htr_gt (Nat.le_of_lt htr) b
            have hu_tr : bundleVal w.val (lptRun hk5 w.val init 9 (trig b) (Nat.le_of_lt htr) u) < 1 :=
              lt_of_le_of_lt (lptRun_val_mono hk5 w.val w.nonneg init 9 (trig b) m (Nat.le_of_lt htr) le_rfl u) hu
            have h2 := (lptChoice_spec hk5 w.val w.nonneg init 9 (trig b) htr u hu).2 u hu_tr
            rw [hch_b] at h2
            have h3 := lptRun_val_mono hk5 w.val w.nonneg init 9 (trig b) m (Nat.le_of_lt htr) le_rfl u
            linarith
          · have h1 : bundleVal w.val (lptRun hk5 w.val init 9 (j + 1) hj b) ≤ bundleVal w.val (Bm b) :=
              lptRun_val_mono hk5 w.val w.nonneg init 9 (j + 1) m hj le_rfl b
            linarith [hU_le b hU']
        have hinit_vj_le : bundleVal w.val (init b) + w.val ⟨j, hj⟩ ≤ 1 - R := by
          have hsub_init := lptRun_mono hk5 w.val init 9 9 j h9j (Nat.le_of_lt hj) b
          rw [lptRun_le_start hk5 w.val init 9 9 le_rfl (by omega)] at hsub_init
          have hj_not_in : (⟨j, hj⟩ : Fin m) ∉ lptRun hk5 w.val init 9 j (Nat.le_of_lt hj) b := by
            intro hm'
            have hlt := lptRun_mem_lt hk5 w.val init 9 (by omega) hdisj hcov j h9j (Nat.le_of_lt hj) b ⟨j, hj⟩ hm'
            dsimp at hlt; omega
          have hstep : lptRun hk5 w.val init 9 (j + 1) hj b =
              insert ⟨j, hj⟩ (lptRun hk5 w.val init 9 j (Nat.le_of_lt hj) b) := by
            rw [lptRun_succ_ge hk5 w.val init 9 j h9j hj]; simp [b]
          have hval_step : bundleVal w.val (lptRun hk5 w.val init 9 (j + 1) hj b) =
              w.val ⟨j, hj⟩ + bundleVal w.val (lptRun hk5 w.val init 9 j (Nat.le_of_lt hj) b) := by
            rw [hstep]; unfold bundleVal; rw [Finset.sum_insert hj_not_in]
          have h1 : bundleVal w.val (init b) ≤ bundleVal w.val (lptRun hk5 w.val init 9 j (Nat.le_of_lt hj) b) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_init (fun g _ _ => w.nonneg g)
          linarith
        exact ⟨hb_ne_k0, hinit_vj_le⟩
      let I5 : Fin 5 → ℝ := ![v13 0, v13 1 + v13 8, v13 2 + v13 7, v13 3 + v13 6, v13 4 + v13 5]
      have hI5_eq : ∀ r : Fin 5, I5 r = bundleVal w.val (init r) := by
        intro r; fin_cases r
        · exact hvals.1.symm
        · exact hvals.2.1.symm
        · exact hvals.2.2.1.symm
        · exact hvals.2.2.2.1.symm
        · exact hvals.2.2.2.2.symm
      have hcase3 :
          (w.val ⟨t1, ht1_rng.2⟩ ≤ v13 10 ∧ w.val ⟨t2, ht2_rng.2⟩ ≤ v13 11 ∧
            ∃ b : Fin 5, b.val ≠ k0.val + 1 ∧ I5 b + v13 9 ≤ 1 - R) ∨
          (w.val ⟨t2, ht2_rng.2⟩ ≤ v13 11 ∧
            ∃ r1 b : Fin 5, r1.val ≠ k0.val + 1 ∧ b.val ≠ k0.val + 1 ∧ r1 ≠ b ∧
              I5 b + v13 10 ≤ 1 - R ∧ I5 r1 ≤ I5 b ∧ 1 ≤ I5 r1 + v13 9) ∨
          (∃ r1 r2 b : Fin 5, r1.val ≠ k0.val + 1 ∧ r2.val ≠ k0.val + 1 ∧ b.val ≠ k0.val + 1 ∧
            r1 ≠ r2 ∧ r1 ≠ b ∧ r2 ≠ b ∧
            I5 b + v13 11 ≤ 1 - R ∧ I5 r1 ≤ I5 b ∧ I5 r2 ≤ I5 b ∧
            1 ≤ I5 r1 + v13 9 ∧ 1 ≤ I5 r2 + v13 10) := by
        by_cases ht1_9 : t1 = 9
        · by_cases ht2_10 : t2 = 10
          · right; right
            have h11_not : 11 ∉ Tset := by rw [hT_eq]; simp; omega
            have hnt11 := hnon_trig 11 (by omega) (by omega) h11_not
            let r1 := lptChoice hk5 w.val init 9 9 (by omega)
            let r2 := lptChoice hk5 w.val init 9 10 (by omega)
            let b := lptChoice hk5 w.val init 9 11 (by omega)
            have hr1_inF : r1 ∈ F ∧ trig r1 = 9 := by
              have hm1 : 9 ∈ Tset := hT_eq ▸ ht1_9 ▸ Finset.mem_insert_self t1 _
              obtain ⟨x, hxF, hx9⟩ := Finset.mem_image.mp hm1
              have hch := (htrig_spec x hxF (by omega)).1
              have hreq : r1 = x := by
                change lptChoice hk5 w.val init 9 9 (by omega) = x
                have key : ∀ (t : ℕ) (ht : t < m), t = 9 →
                    lptChoice hk5 w.val init 9 t ht = lptChoice hk5 w.val init 9 9 (by omega) := by
                  rintro _ _ rfl; rfl
                rw [← key (trig x) (by omega) hx9, hch]
              exact ⟨hreq ▸ hxF, hreq ▸ hx9⟩
            have hr2_inF : r2 ∈ F ∧ trig r2 = 10 := by
              have hm2 : 10 ∈ Tset := hT_eq ▸ ht2_10 ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self t2 _)
              obtain ⟨x, hxF, hx10⟩ := Finset.mem_image.mp hm2
              have hch := (htrig_spec x hxF (by omega)).1
              have hreq : r2 = x := by
                change lptChoice hk5 w.val init 9 10 (by omega) = x
                have key : ∀ (t : ℕ) (ht : t < m), t = 10 →
                    lptChoice hk5 w.val init 9 t ht = lptChoice hk5 w.val init 9 10 (by omega) := by
                  rintro _ _ rfl; rfl
                rw [← key (trig x) (by omega) hx10, hch]
              exact ⟨hreq ▸ hxF, hreq ▸ hx10⟩
            have hr1_ne_k0 : r1 ≠ k0_5 := fun h => by
              have := hKF_disj; rw [Finset.disjoint_left] at this
              exact this (hk0_eq ▸ h ▸ Finset.mem_singleton_self _) hr1_inF.1
            have hr2_ne_k0 : r2 ≠ k0_5 := fun h => by
              have := hKF_disj; rw [Finset.disjoint_left] at this
              exact this (hk0_eq ▸ h ▸ Finset.mem_singleton_self _) hr2_inF.1
            have hr1_ne_r2 : r1 ≠ r2 := fun h => by
              have := hr1_inF.2; rw [h, hr2_inF.2] at this; omega
            have hr1_ge1 : 1 ≤ bundleVal w.val (init r1) + w.val ⟨9, by omega⟩ := by
              have h10 := (htrig_spec r1 hr1_inF.1 (by omega)).2.2.1
              have hst : lptRun hk5 w.val init 9 (trig r1 + 1) (by omega) r1 =
                  insert ⟨9, by omega⟩ (init r1) := by
                have htr9 : trig r1 = 9 := hr1_inF.2
                generalize_proofs hp1; revert hp1; rw [htr9]; intro hp1
                rw [lptRun_succ_ge hk5 w.val init 9 9 le_rfl hp1,
                  lptRun_le_start hk5 w.val init 9 9 le_rfl (by omega)]
                simp [r1]
              rw [hst] at h10
              have hle : bundleVal w.val (insert ⟨9, by omega⟩ (init r1)) ≤
                  w.val ⟨9, by omega⟩ + bundleVal w.val (init r1) := by
                unfold bundleVal
                by_cases hm' : ⟨9, by omega⟩ ∈ init r1
                · rw [Finset.insert_eq_of_mem hm']; linarith only [w.nonneg ⟨9, by omega⟩]
                · rw [Finset.sum_insert hm']
              linarith
            have hr2_ge1 : 1 ≤ bundleVal w.val (init r2) + w.val ⟨10, by omega⟩ := by
              have h11 := (htrig_spec r2 hr2_inF.1 (by omega)).2.2.1
              have hB10_r2 : lptRun hk5 w.val init 9 10 (by omega) r2 = init r2 := by
                rw [lptRun_succ_ge hk5 w.val init 9 9 le_rfl (by omega),
                  lptRun_le_start hk5 w.val init 9 9 le_rfl (by omega)]
                exact Function.update_of_ne hr1_ne_r2.symm _ _
              have hst : lptRun hk5 w.val init 9 (trig r2 + 1) (by omega) r2 =
                  insert ⟨10, by omega⟩ (init r2) := by
                have htr10 : trig r2 = 10 := hr2_inF.2
                generalize_proofs hp1; revert hp1; rw [htr10]; intro hp1
                rw [lptRun_succ_ge hk5 w.val init 9 10 (by omega) hp1, hB10_r2]
                simp [r2]
              rw [hst] at h11
              have hle : bundleVal w.val (insert ⟨10, by omega⟩ (init r2)) ≤
                  w.val ⟨10, by omega⟩ + bundleVal w.val (init r2) := by
                unfold bundleVal
                by_cases hm' : ⟨10, by omega⟩ ∈ init r2
                · rw [Finset.insert_eq_of_mem hm']; linarith only [w.nonneg ⟨10, by omega⟩]
                · rw [Finset.sum_insert hm']
              linarith
            have hb_ne_r1 : r1 ≠ b := by
              intro h
              have hB11_ge : 1 ≤ bundleVal w.val (lptRun hk5 w.val init 9 11 (by omega) r1) := by
                have h10 := (htrig_spec r1 hr1_inF.1 (by omega)).2.2.1
                have htr9 : trig r1 = 9 := hr1_inF.2
                have hle := lptRun_val_mono hk5 w.val w.nonneg init 9 (trig r1 + 1) 11 (by omega) (by omega) r1
                linarith
              have hs := (lptChoice_spec hk5 w.val w.nonneg init 9 11 (by omega) u hu).1
              rw [show lptChoice hk5 w.val init 9 11 (by omega) = b from rfl, ← h] at hs
              linarith
            have hb_ne_r2 : r2 ≠ b := by
              intro h
              have hB11_ge : 1 ≤ bundleVal w.val (lptRun hk5 w.val init 9 11 (by omega) r2) := by
                have h11 := (htrig_spec r2 hr2_inF.1 (by omega)).2.2.1
                have htr10 : trig r2 = 10 := hr2_inF.2
                have hle := lptRun_val_mono hk5 w.val w.nonneg init 9 (trig r2 + 1) 11 (by omega) (by omega) r2
                linarith
              have hs := (lptChoice_spec hk5 w.val w.nonneg init 9 11 (by omega) u hu).1
              rw [show lptChoice hk5 w.val init 9 11 (by omega) = b from rfl, ← h] at hs
              linarith
            have hb_init_lt : bundleVal w.val (init b) < 1 := by
              have := hnt11.2; have := w.nonneg ⟨11, by omega⟩; linarith
            have hr1_le_b : bundleVal w.val (init r1) ≤ bundleVal w.val (init b) := by
              have hb9 : bundleVal w.val (lptRun hk5 w.val init 9 9 (by omega) b) < 1 := by
                rw [lptRun_le_start hk5 w.val init 9 9 le_rfl (by omega)]; exact hb_init_lt
              have hs := (lptChoice_spec hk5 w.val w.nonneg init 9 9 (by omega) u hu).2 b hb9
              rw [lptRun_le_start hk5 w.val init 9 9 le_rfl (by omega)] at hs; exact hs
            have hr2_le_b : bundleVal w.val (init r2) ≤ bundleVal w.val (init b) := by
              have hB10_r2 : lptRun hk5 w.val init 9 10 (by omega) r2 = init r2 := by
                rw [lptRun_succ_ge hk5 w.val init 9 9 le_rfl (by omega),
                  lptRun_le_start hk5 w.val init 9 9 le_rfl (by omega)]
                exact Function.update_of_ne hr1_ne_r2.symm _ _
              have hB10_b : lptRun hk5 w.val init 9 10 (by omega) b = init b := by
                rw [lptRun_succ_ge hk5 w.val init 9 9 le_rfl (by omega),
                  lptRun_le_start hk5 w.val init 9 9 le_rfl (by omega)]
                exact Function.update_of_ne hb_ne_r1.symm _ _
              have hb10 : bundleVal w.val (lptRun hk5 w.val init 9 10 (by omega) b) < 1 := by
                rw [hB10_b]; exact hb_init_lt
              have hs := (lptChoice_spec hk5 w.val w.nonneg init 9 10 (by omega) u hu).2 b hb10
              rw [show lptChoice hk5 w.val init 9 10 (by omega) = r2 from rfl, hB10_r2, hB10_b] at hs
              exact hs
            refine ⟨r1, r2, b, by rw [hk0_val]; exact Fin.val_ne_of_ne hr1_ne_k0,
              by rw [hk0_val]; exact Fin.val_ne_of_ne hr2_ne_k0,
              by rw [hk0_val]; exact Fin.val_ne_of_ne hnt11.1,
              hr1_ne_r2, hb_ne_r1, hb_ne_r2, ?_, ?_, ?_, ?_, ?_⟩
            · rw [hI5_eq b]; exact hnt11.2
            · rw [hI5_eq r1, hI5_eq b]; exact hr1_le_b
            · rw [hI5_eq r2, hI5_eq b]; exact hr2_le_b
            · rw [hI5_eq r1]; exact hr1_ge1
            · rw [hI5_eq r2]; exact hr2_ge1
          · right; left
            have h10_not : 10 ∉ Tset := by rw [hT_eq]; simp; omega
            have hnt10 := hnon_trig 10 (by omega) (by omega) h10_not
            let r1 := lptChoice hk5 w.val init 9 9 (by omega)
            let b := lptChoice hk5 w.val init 9 10 (by omega)
            have hr1_inF : r1 ∈ F ∧ trig r1 = 9 := by
              have hm1 : 9 ∈ Tset := hT_eq ▸ ht1_9 ▸ Finset.mem_insert_self t1 _
              obtain ⟨x, hxF, hx9⟩ := Finset.mem_image.mp hm1
              have hch := (htrig_spec x hxF (by omega)).1
              have hreq : r1 = x := by
                change lptChoice hk5 w.val init 9 9 (by omega) = x
                have key : ∀ (t : ℕ) (ht : t < m), t = 9 →
                    lptChoice hk5 w.val init 9 t ht = lptChoice hk5 w.val init 9 9 (by omega) := by
                  rintro _ _ rfl; rfl
                rw [← key (trig x) (by omega) hx9, hch]
              exact ⟨hreq ▸ hxF, hreq ▸ hx9⟩
            have hr1_ne_k0 : r1 ≠ k0_5 := fun h => by
              have := hKF_disj; rw [Finset.disjoint_left] at this
              exact this (hk0_eq ▸ h ▸ Finset.mem_singleton_self _) hr1_inF.1
            have hr1_ge1 : 1 ≤ bundleVal w.val (init r1) + w.val ⟨9, by omega⟩ := by
              have h10 := (htrig_spec r1 hr1_inF.1 (by omega)).2.2.1
              have hst : lptRun hk5 w.val init 9 (trig r1 + 1) (by omega) r1 =
                  insert ⟨9, by omega⟩ (init r1) := by
                have htr9 : trig r1 = 9 := hr1_inF.2
                generalize_proofs hp1; revert hp1; rw [htr9]; intro hp1
                rw [lptRun_succ_ge hk5 w.val init 9 9 le_rfl hp1,
                  lptRun_le_start hk5 w.val init 9 9 le_rfl (by omega)]
                simp [r1]
              rw [hst] at h10
              have hle : bundleVal w.val (insert ⟨9, by omega⟩ (init r1)) ≤
                  w.val ⟨9, by omega⟩ + bundleVal w.val (init r1) := by
                unfold bundleVal
                by_cases hm' : ⟨9, by omega⟩ ∈ init r1
                · rw [Finset.insert_eq_of_mem hm']; linarith only [w.nonneg ⟨9, by omega⟩]
                · rw [Finset.sum_insert hm']
              linarith
            have hb_ne_r1 : r1 ≠ b := by
              intro h
              have hB10_ge : 1 ≤ bundleVal w.val (lptRun hk5 w.val init 9 10 (by omega) r1) := by
                have h10 := (htrig_spec r1 hr1_inF.1 (by omega)).2.2.1
                have htr9 : trig r1 = 9 := hr1_inF.2
                have hle := lptRun_val_mono hk5 w.val w.nonneg init 9 (trig r1 + 1) 10 (by omega) (by omega) r1
                linarith
              have hs := (lptChoice_spec hk5 w.val w.nonneg init 9 10 (by omega) u hu).1
              rw [show lptChoice hk5 w.val init 9 10 (by omega) = b from rfl, ← h] at hs
              linarith
            have hr1_le_b : bundleVal w.val (init r1) ≤ bundleVal w.val (init b) := by
              have hb_init_lt : bundleVal w.val (init b) < 1 := by
                have := hnt10.2; have := w.nonneg ⟨10, by omega⟩; linarith
              have hb9 : bundleVal w.val (lptRun hk5 w.val init 9 9 (by omega) b) < 1 := by
                rw [lptRun_le_start hk5 w.val init 9 9 le_rfl (by omega)]; exact hb_init_lt
              have hs := (lptChoice_spec hk5 w.val w.nonneg init 9 9 (by omega) u hu).2 b hb9
              rw [lptRun_le_start hk5 w.val init 9 9 le_rfl (by omega)] at hs; exact hs
            refine ⟨hanti 11 t2 (by omega) ht2_rng.2 (by omega),
              r1, b, by rw [hk0_val]; exact Fin.val_ne_of_ne hr1_ne_k0,
              by rw [hk0_val]; exact Fin.val_ne_of_ne hnt10.1, hb_ne_r1, ?_, ?_, ?_⟩
            · rw [hI5_eq b]; exact hnt10.2
            · rw [hI5_eq r1, hI5_eq b]; exact hr1_le_b
            · rw [hI5_eq r1]; exact hr1_ge1
        · left
          have h9_not : 9 ∉ Tset := by rw [hT_eq]; simp; omega
          have hnt9 := hnon_trig 9 (by omega) le_rfl h9_not
          refine ⟨hanti 10 t1 (by omega) ht1_rng.2 (by omega),
            hanti 11 t2 (by omega) ht2_rng.2 (by omega),
            lptChoice hk5 w.val init 9 9 (by omega),
            by rw [hk0_val]; exact Fin.val_ne_of_ne hnt9.1, ?_⟩
          rw [hI5_eq _]; exact hnt9.2
      have hmaster_ge12 : 2 + 4 * R ≤
          (match k0 with | 0 => v13 1 + v13 8 | 1 => v13 2 + v13 7 | 2 => v13 3 + v13 6 | 3 => v13 4 + v13 5) +
          w.val ⟨t1, ht1_rng.2⟩ + w.val ⟨t2, ht2_rng.2⟩ + w.val ⟨t3, ht3_rng.2⟩ := by
        have hK0_sum_eq : ∑ r ∈ K0, bundleVal w.val (init r) = bundleVal w.val (init k0_5) := by
          rw [hk0_eq, Finset.sum_singleton]
        rw [hK0_sum_eq, hK0_init_val] at hsum_split
        rw [hF3, hsumF_eq] at hF_sum_le
        rw [hU1] at hU_sum_le
        push_cast at hF_sum_le hU_sum_le
        fin_cases k0 <;> (dsimp [v13] at hsum_split ⊢; linarith)
      exact halfA_not_S1_f3_tge12_arith v13 R (w.val ⟨t1, ht1_rng.2⟩) (w.val ⟨t2, ht2_rng.2⟩)
        (w.val ⟨t3, ht3_rng.2⟩) k0
        (fun i j hij => hanti i.val j.val (by omega) (by omega) hij)
        (w.nonneg _) hRpos hsum13 hR2 h13_triple hC1_t3
        ⟨w.nonneg _, hanti t2 t3 ht2_rng.2 ht3_rng.2 (by omega),
          hanti t1 t2 ht1_rng.2 ht2_rng.2 (by omega),
          hanti 9 t1 (by omega) ht1_rng.2 ht1_rng.1,
          hanti 10 t2 (by omega) ht2_rng.2 (by omega),
          hanti 12 t3 (by omega) ht3_rng.2 ht3_ge12⟩
        hv0_le
        ⟨fun h => by
            have hne : (⟨1, by decide⟩ : Fin 5) ∉ K0 := by
              rw [hk0_eq, Finset.mem_singleton]; intro heq
              exact h (Fin.ext (by have : 1 = k0_5.val := congrArg Fin.val heq; omega))
            have := hnotK0_init_le ⟨1, by decide⟩ hne; dsimp only [init] at this; rw [hvals.2.1] at this; exact this,
          fun h => by
            have hne : (⟨2, by decide⟩ : Fin 5) ∉ K0 := by
              rw [hk0_eq, Finset.mem_singleton]; intro heq
              exact h (Fin.ext (by have : 2 = k0_5.val := congrArg Fin.val heq; omega))
            have := hnotK0_init_le ⟨2, by decide⟩ hne; dsimp only [init] at this; rw [hvals.2.2.1] at this; exact this,
          fun h => by
            have hne : (⟨3, by decide⟩ : Fin 5) ∉ K0 := by
              rw [hk0_eq, Finset.mem_singleton]; intro heq
              exact h (Fin.ext (by have : 3 = k0_5.val := congrArg Fin.val heq; omega))
            have := hnotK0_init_le ⟨3, by decide⟩ hne; dsimp only [init] at this; rw [hvals.2.2.2.1] at this; exact this,
          fun h => by
            have hne : (⟨4, by decide⟩ : Fin 5) ∉ K0 := by
              rw [hk0_eq, Finset.mem_singleton]; intro heq
              exact h (Fin.ext (by have : 4 = k0_5.val := congrArg Fin.val heq; omega))
            have := hnotK0_init_le ⟨4, by decide⟩ hne; dsimp only [init] at this; rw [hvals.2.2.2.2] at this; exact this⟩
        (by fin_cases k0 <;> exact hmaster_ge12)
        (top_split_triple w 0 (by omega) (by omega))
        (by fin_cases k0
            · exact top_split_triple w 1 (by omega) (by omega)
            · exact top_split_triple w 2 (by omega) (by omega)
            · exact top_split_triple w 3 (by omega) (by omega)
            · exact top_split_triple w 4 (by omega) (by omega))
        (by fin_cases k0
            · by_cases h : v13 1 + v13 8 ≤ 1
              · exact Or.inl h
              · right; push_neg at h
                exact ⟨not_S1_triple_bound hm13 w 1 (by omega) (by omega) h,
                  (hpre_k0.1 rfl).resolve_left (not_le.mpr h)⟩
            · by_cases h : v13 2 + v13 7 ≤ 1
              · exact Or.inl h
              · right; push_neg at h
                exact ⟨not_S1_triple_bound hm13 w 2 (by omega) (by omega) h,
                  (hpre_k0.2.1 rfl).resolve_left (not_le.mpr h)⟩
            · by_cases h : v13 3 + v13 6 ≤ 1
              · exact Or.inl h
              · right; push_neg at h
                exact ⟨not_S1_triple_bound hm13 w 3 (by omega) (by omega) h,
                  (hpre_k0.2.2 rfl).resolve_left (not_le.mpr h)⟩
            · by_cases h : v13 4 + v13 5 ≤ 1
              · exact Or.inl h
              · right; push_neg at h
                exact not_S1_triple_bound hm13 w 4 (by omega) (by omega) h)
        hcase3

/-- **Half A Case 2** (`v_5 + v_6 < 1` and `¬(IsS1 ∧ IsK2)`): combines `halfA_S1_not_K2` and
    `halfA_not_S1`. -/
theorem halfA_case2 {m : ℕ} (hm : 12 ≤ m) (w : UnitWitness m 6)
    (hR1 : w.val ⟨0, by omega⟩ < 1)
    (hR2 : w.val ⟨5, by omega⟩ + w.val ⟨6, by omega⟩ < 1)
    (hnotSK : ¬(IsS1 hm w ∧ IsK2 hm w)) :
    ∃ B : Fin 5 → Finset (Fin m),
      IsPartition 5 B ∧
      (∀ i : Fin 5, 1 ≤ bundleVal w.val (B i)) ∧
      (∀ i : Fin 5, B i ∩ H1 m = {⟨i.val, by omega⟩}) ∧
      (∀ i : Fin 5, HasAlmostPropR hm ⟨i.val, by omega⟩ (B i)) := by
  by_cases hS1 : IsS1 hm w
  · exact halfA_S1_not_K2 hm w hR1 hR2 hS1 (fun hK2 => hnotSK ⟨hS1, hK2⟩)
  · exact halfA_not_S1 hm w hR1 hR2 hS1

end OrdinalMMS5
