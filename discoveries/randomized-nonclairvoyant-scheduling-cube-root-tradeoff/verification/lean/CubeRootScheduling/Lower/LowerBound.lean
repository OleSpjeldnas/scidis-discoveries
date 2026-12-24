import CubeRootScheduling.Opt
import CubeRootScheduling.Lower.GeneralDefs

namespace CubeRootScheduling.Lower

open scoped BigOperators
open MeasureTheory

noncomputable section

/-!
# Harmonic-Staircase Lower Bound Machinery

This module formalizes the harmonic-staircase instance `(stairY m, stairP m)` and proves:
1. Harmonic number properties and exact/bounded OPT estimates (Lemma 1).
2. Pairwise excess identity for any `GeneralSchedule` with finite completion times (Lemma 2).
3. Rank-invariant probing cost `≥ 1 / m` on `stairY m` in `ENNReal` (Lemma 3).
4. Causality coincidence on non-probing seeds giving cost `≥ m + 1` on `stairP m` (Lemma 4).
5. Measure-theoretic Markov lower bound `expectedCost A (m + 1) (stairY m) (stairP m) ≥ (m + 1) / 2`
   for any `GeneralCausalRandomizedScheduler` (Lemma 5).
-/

/-! ### Section 1: Harmonic Numbers and the Harmonic-Staircase Instance -/

/-- The `k`-th harmonic number `H_k = ∑_{r=1}^k 1/r` (with `H_0 = 0`). -/
def harmonicReal (k : ℕ) : ℝ :=
  ∑ r ∈ Finset.range k, (1 : ℝ) / ((r + 1 : ℕ) : ℝ)

@[simp] lemma harmonicReal_zero : harmonicReal 0 = 0 := by
  simp [harmonicReal]

lemma harmonicReal_succ (k : ℕ) :
    harmonicReal (k + 1) = harmonicReal k + 1 / ((k + 1 : ℕ) : ℝ) := by
  simp [harmonicReal, Finset.sum_range_succ]

lemma harmonicReal_nonneg (k : ℕ) : 0 ≤ harmonicReal k := by
  unfold harmonicReal
  refine Finset.sum_nonneg fun r _ => ?_
  positivity

lemma harmonicReal_le_self (k : ℕ) : harmonicReal k ≤ (k : ℝ) := by
  unfold harmonicReal
  calc
    ∑ r ∈ Finset.range k, (1 : ℝ) / ((r + 1 : ℕ) : ℝ)
        ≤ ∑ _r ∈ Finset.range k, (1 : ℝ) := by
          refine Finset.sum_le_sum fun r _ => ?_
          rw [div_le_one (by positivity : (0 : ℝ) < ((r + 1 : ℕ) : ℝ))]
          exact_mod_cast Nat.succ_pos r
    _ = (k : ℝ) := by simp

lemma harmonicReal_mono : Monotone harmonicReal := by
  refine monotone_nat_of_le_succ fun k => ?_
  rw [harmonicReal_succ]
  have hpos : (0 : ℝ) ≤ 1 / ((k + 1 : ℕ) : ℝ) := by positivity
  linarith

lemma harmonicReal_sub_ge {i j : ℕ} (hij : i < j) :
    1 / (j : ℝ) ≤ harmonicReal j - harmonicReal i := by
  have hj1 : 1 ≤ j := by omega
  have hile : i ≤ j - 1 := by omega
  have hmono : harmonicReal i ≤ harmonicReal (j - 1) := harmonicReal_mono hile
  have hsucc : harmonicReal j = harmonicReal (j - 1) + 1 / (j : ℝ) := by
    have hEq : j - 1 + 1 = j := Nat.sub_add_cancel hj1
    conv_lhs => rw [← hEq]
    rw [harmonicReal_succ]
    simp [hEq]
  linarith

/-- Predicted processing times `y_j = 1 + H_j / m` for `j ∈ {0, ..., m}`. -/
def stairY (m : ℕ) (j : Fin (m + 1)) : ℝ :=
  1 + harmonicReal j.1 / (m : ℝ)

/-- Adversarial true processing times `p*_0 = 1`, `p*_j = 1 / (m * j)` for `j ∈ {1, ..., m}`. -/
def stairP (m : ℕ) (j : Fin (m + 1)) : ℝ :=
  if j.1 = 0 then 1 else 1 / ((m : ℝ) * (j.1 : ℝ))

lemma stairY_ge_one (m : ℕ) (j : Fin (m + 1)) : 1 ≤ stairY m j := by
  unfold stairY
  have h1 : 0 ≤ harmonicReal j.1 / (m : ℝ) :=
    div_nonneg (harmonicReal_nonneg j.1) (Nat.cast_nonneg m)
  linarith

lemma stairY_pos (m : ℕ) (j : Fin (m + 1)) : 0 < stairY m j := by
  linarith [stairY_ge_one m j]

lemma stairY_le_two {m : ℕ} (hm : 1 ≤ m) (j : Fin (m + 1)) : stairY m j ≤ 2 := by
  unfold stairY
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hj_le : (j.1 : ℝ) ≤ (m : ℝ) := by
    exact_mod_cast Nat.le_of_lt_succ j.2
  have hdiv : harmonicReal j.1 / (m : ℝ) ≤ 1 := by
    rw [div_le_one hm_pos]
    exact le_trans (harmonicReal_le_self j.1) hj_le
  linarith

lemma stairY_mono (m : ℕ) : Monotone (stairY m) := by
  intro i j hij
  unfold stairY
  have h1 : harmonicReal i.1 ≤ harmonicReal j.1 := harmonicReal_mono hij
  have h2 : harmonicReal i.1 / (m : ℝ) ≤ harmonicReal j.1 / (m : ℝ) :=
    div_le_div_of_nonneg_right h1 (Nat.cast_nonneg m)
  linarith

lemma stairP_pos {m : ℕ} (hm : 1 ≤ m) (j : Fin (m + 1)) : 0 < stairP m j := by
  unfold stairP
  split_ifs with hj
  · norm_num
  · have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    have hj_pos : (0 : ℝ) < (j.1 : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero hj
    positivity

lemma stairP_of_pos {m : ℕ} {j : Fin (m + 1)} (hj : 0 < j.1) :
    stairP m j = 1 / ((m : ℝ) * (j.1 : ℝ)) := by
  unfold stairP
  have hne : j.1 ≠ 0 := Nat.ne_of_gt hj
  simp [hne]

lemma stairP_of_zero {m : ℕ} {j : Fin (m + 1)} (hj : j.1 = 0) :
    stairP m j = 1 := by
  unfold stairP
  simp [hj]

lemma stairY_gap {m : ℕ} (hm : 1 ≤ m) {i j : Fin (m + 1)} (hij : i < j) :
    stairP m j ≤ stairY m j - stairY m i := by
  have hj_pos : 0 < j.1 := lt_of_le_of_lt (Nat.zero_le i.1) hij
  rw [stairP_of_pos hj_pos]
  unfold stairY
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hsub : 1 / (j.1 : ℝ) ≤ harmonicReal j.1 - harmonicReal i.1 :=
    harmonicReal_sub_ge hij
  have hdiv : (1 / (j.1 : ℝ)) / (m : ℝ) ≤ (harmonicReal j.1 - harmonicReal i.1) / (m : ℝ) :=
    div_le_div_of_nonneg_right hsub (le_of_lt hm_pos)
  have hrew : (1 / (j.1 : ℝ)) / (m : ℝ) = 1 / ((m : ℝ) * (j.1 : ℝ)) := by
    rw [div_div, mul_comm]
  have hrew2 :
      1 + harmonicReal j.1 / (m : ℝ) - (1 + harmonicReal i.1 / (m : ℝ)) =
        (harmonicReal j.1 - harmonicReal i.1) / (m : ℝ) := by
    ring
  linarith

/-! ### Section 2: OPT Bounds (Lemma 1(3) and 1(4)) -/

/-- `OPT(y) ≤ (m + 1)(m + 2)` for all `m ≥ 1`. -/
lemma optCost_stairY_le_quad {m : ℕ} (hm : 1 ≤ m) :
    optCost (m + 1) (stairY m) ≤ ((m : ℝ) + 1) * ((m : ℝ) + 2) := by
  have hle : optCost (m + 1) (stairY m) ≤ optCost (m + 1) (fun _ => (2 : ℝ)) :=
    optCost_mono (fun j => stairY_le_two hm j)
  have heval : optCost (m + 1) (fun _ => (2 : ℝ)) = ((m : ℝ) + 1) * ((m : ℝ) + 2) := by
    unfold optCost
    simp [Finset.sum_const, nsmul_eq_mul]
    ring
  linarith

/-- `OPT(y) ≤ 2 m²` for all `m ≥ 4`. -/
lemma optCost_stairY_le {m : ℕ} (hm : 4 ≤ m) :
    optCost (m + 1) (stairY m) ≤ 2 * (m : ℝ) ^ 2 := by
  have h1 := optCost_stairY_le_quad (by omega : 1 ≤ m)
  have hm4 : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  nlinarith

/-- `stairP m ∘ Fin.rev` is monotone (increasing). -/
lemma stairP_comp_rev_mono {m : ℕ} (hm : 1 ≤ m) :
    Monotone (stairP m ∘ Fin.rev) := by
  intro i j hij
  simp only [Function.comp_apply]
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hrev_le : (Fin.rev j).1 ≤ (Fin.rev i).1 := by
    simp only [Fin.val_rev]
    have hi : i.1 ≤ m := Nat.le_of_lt_succ i.2
    have hj : j.1 ≤ m := Nat.le_of_lt_succ j.2
    have hij' : i.1 ≤ j.1 := hij
    omega
  by_cases hri : (Fin.rev i).1 = 0
  · have hrj : (Fin.rev j).1 = 0 := by omega
    rw [stairP_of_zero hri, stairP_of_zero hrj]
  · have hri_pos : 0 < (Fin.rev i).1 := Nat.pos_of_ne_zero hri
    rw [stairP_of_pos hri_pos]
    by_cases hrj : (Fin.rev j).1 = 0
    · rw [stairP_of_zero hrj]
      have hge1 : (1 : ℝ) ≤ (m : ℝ) * ((Fin.rev i).1 : ℝ) := by
        have h1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        have h2 : (1 : ℝ) ≤ ((Fin.rev i).1 : ℝ) := by exact_mod_cast hri_pos
        nlinarith
      exact div_le_one_of_le₀ hge1 (by linarith)
    · have hrj_pos : 0 < (Fin.rev j).1 := Nat.pos_of_ne_zero hrj
      rw [stairP_of_pos hrj_pos]
      refine one_div_le_one_div_of_le (by positivity) ?_
      have hcast : ((Fin.rev j).1 : ℝ) ≤ ((Fin.rev i).1 : ℝ) := by exact_mod_cast hrev_le
      exact mul_le_mul_of_nonneg_left hcast (le_of_lt hm_pos)

/-- `OPT(p*) ≤ 3` for all `m ≥ 1`. -/
lemma optCost_stairP_le {m : ℕ} (hm : 1 ≤ m) :
    optCost (m + 1) (stairP m) ≤ 3 := by
  let revPerm : Equiv.Perm (Fin (m + 1)) :=
    Equiv.ofBijective Fin.rev ⟨Fin.rev_injective, Fin.rev_surjective⟩
  have hperm : optCost (m + 1) (stairP m) = optCost (m + 1) (stairP m ∘ revPerm) :=
    (optCost_perm (stairP m) revPerm).symm
  have hmono : Monotone (stairP m ∘ revPerm) := stairP_comp_rev_mono hm
  rw [hperm, optCost_eq_spt_of_monotone hmono]
  have hsum_eq :
      ∑ i : Fin (m + 1), (((m + 1) - i.1 : ℕ) : ℝ) * (stairP m ∘ revPerm) i =
        ∑ j : Fin (m + 1), ((j.1 + 1 : ℕ) : ℝ) * stairP m j := by
    rw [← Equiv.sum_comp revPerm (fun j : Fin (m + 1) => ((j.1 + 1 : ℕ) : ℝ) * stairP m j)]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hrev : revPerm i = Fin.rev i := rfl
    simp only [Function.comp_apply, hrev, Fin.val_rev]
    have hi : i.1 ≤ m := Nat.le_of_lt_succ i.2
    have hnat : m + 1 - i.1 = m + 1 - (i.1 + 1) + 1 := by omega
    rw [hnat]
  rw [hsum_eq]
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  let j0 : Fin (m + 1) := ⟨0, Nat.succ_pos m⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j0)]
  have h0 : ((j0.1 + 1 : ℕ) : ℝ) * stairP m j0 = 1 := by
    rw [stairP_of_zero rfl]
    simp [j0]
  have hrest :
      ∑ j ∈ Finset.univ.erase j0, ((j.1 + 1 : ℕ) : ℝ) * stairP m j ≤ 2 := by
    have hterm :
        ∀ j ∈ Finset.univ.erase j0,
          ((j.1 + 1 : ℕ) : ℝ) * stairP m j ≤ 2 / (m : ℝ) := by
      intro j hj
      have hj_ne : j ≠ j0 := (Finset.mem_erase.mp hj).1
      have hj_pos : 0 < j.1 := Nat.pos_of_ne_zero (fun h => hj_ne (Fin.ext h))
      rw [stairP_of_pos hj_pos]
      have hj_ge1 : (1 : ℝ) ≤ (j.1 : ℝ) := by exact_mod_cast hj_pos
      have hnum : ((j.1 + 1 : ℕ) : ℝ) ≤ 2 * (j.1 : ℝ) := by
        push_cast
        linarith
      have hden_pos : (0 : ℝ) < (m : ℝ) * (j.1 : ℝ) := by positivity
      calc
        ((j.1 + 1 : ℕ) : ℝ) * (1 / ((m : ℝ) * (j.1 : ℝ)))
            = ((j.1 + 1 : ℕ) : ℝ) / ((m : ℝ) * (j.1 : ℝ)) := by ring
        _ ≤ (2 * (j.1 : ℝ)) / ((m : ℝ) * (j.1 : ℝ)) :=
            div_le_div_of_nonneg_right hnum (le_of_lt hden_pos)
        _ = 2 / (m : ℝ) := by
            have hj0' : (j.1 : ℝ) ≠ 0 := by positivity
            field_simp
    calc
      ∑ j ∈ Finset.univ.erase j0, ((j.1 + 1 : ℕ) : ℝ) * stairP m j
          ≤ ∑ _j ∈ Finset.univ.erase j0, (2 / (m : ℝ)) :=
            Finset.sum_le_sum hterm
      _ = ((Finset.univ.erase j0).card : ℝ) * (2 / (m : ℝ)) := by
            simp [Finset.sum_const, nsmul_eq_mul]
      _ = (m : ℝ) * (2 / (m : ℝ)) := by
            have hcard : (Finset.univ.erase j0).card = m := by
              simp [Finset.card_erase_of_mem (Finset.mem_univ j0)]
            rw [hcard]
      _ = 2 := by
            have hm0 : (m : ℝ) ≠ 0 := ne_of_gt hm_pos
            field_simp
  linarith

/-! ### Section 3: Pairwise Excess Identity (Lemma 2) -/

/-- Pairwise excess `Δ_{i,j} = x_j(C_i) + x_i(C_j) - q_i` for a `GeneralSchedule`. -/
def pairExcess {n : ℕ} (S : GeneralSchedule n) (q : Fin n → ℝ) (i j : Fin n) : ℝ :=
  S.work j (completionTime S q i).toReal + S.work i (completionTime S q j).toReal - q i

lemma pairExcess_nonneg {n : ℕ} (S : GeneralSchedule n) {q : Fin n → ℝ}
    (hq_mono : Monotone q) (hfin : ∀ k, completionTime S q k ≠ ⊤)
    {i j : Fin n} (hij : i < j) :
    0 ≤ pairExcess S q i j := by
  unfold pairExcess
  set Ci : ℝ := (completionTime S q i).toReal
  set Cj : ℝ := (completionTime S q j).toReal
  have hCi0 : 0 ≤ Ci := ENNReal.toReal_nonneg
  have hCj0 : 0 ≤ Cj := ENNReal.toReal_nonneg
  have hqi : q i ≤ S.work i Ci := le_work_completionTime_toReal S q i (hfin i)
  have hqj : q j ≤ S.work j Cj := le_work_completionTime_toReal S q j (hfin j)
  rcases le_total Ci Cj with hle | hle
  · have hxi : S.work i Ci ≤ S.work i Cj := S.work_mono i hCi0 hCj0 hle
    have hxj : 0 ≤ S.work j Ci := S.work_nonneg j hCi0
    linarith
  · have hxj : S.work j Cj ≤ S.work j Ci := S.work_mono j hCj0 hCi0 hle
    have hxi : 0 ≤ S.work i Cj := S.work_nonneg i hCj0
    have hqij : q i ≤ q j := hq_mono (le_of_lt hij)
    linarith

lemma pairExcess_ge_min {n : ℕ} (S : GeneralSchedule n) {q : Fin n → ℝ}
    (hfin : ∀ k, completionTime S q k ≠ ⊤)
    {i j : Fin n} (hCi1 : 1 ≤ (completionTime S q i).toReal) :
    min (S.work j 1) (q j - q i) ≤ pairExcess S q i j := by
  unfold pairExcess
  set Ci : ℝ := (completionTime S q i).toReal
  set Cj : ℝ := (completionTime S q j).toReal
  have hCi0 : 0 ≤ Ci := ENNReal.toReal_nonneg
  have hCj0 : 0 ≤ Cj := ENNReal.toReal_nonneg
  have hqi : q i ≤ S.work i Ci := le_work_completionTime_toReal S q i (hfin i)
  have hqj : q j ≤ S.work j Cj := le_work_completionTime_toReal S q j (hfin j)
  rcases le_total Ci Cj with hle | hle
  · have hxi : S.work i Ci ≤ S.work i Cj := S.work_mono i hCi0 hCj0 hle
    have hxj : S.work j 1 ≤ S.work j Ci := S.work_mono j (by norm_num) hCi0 hCi1
    have hmin : min (S.work j 1) (q j - q i) ≤ S.work j 1 := min_le_left _ _
    linarith
  · have hxj : S.work j Cj ≤ S.work j Ci := S.work_mono j hCj0 hCi0 hle
    have hxi : 0 ≤ S.work i Cj := S.work_nonneg i hCj0
    have hmin : min (S.work j 1) (q j - q i) ≤ q j - q i := min_le_right _ _
    linarith

/-- Pairwise excess lower bound:
    `∑_{i < j} Δ_{i,j} ≤ ∑_i C_i - OPT(q)` for any monotone `q` and schedule with finite `C_k`. -/
lemma sum_pairExcess_le_sub_optCost {n : ℕ} (S : GeneralSchedule n) {q : Fin n → ℝ}
    (hq_mono : Monotone q) (hfin : ∀ k, completionTime S q k ≠ ⊤) :
    ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j), pairExcess S q i j ≤
      (∑ i : Fin n, (completionTime S q i).toReal) - optCost n q := by
  -- Step 1: ∑_i ∑_k work k (C_i) ≤ ∑_i C_i.
  have hcap : ∑ i : Fin n, ∑ k : Fin n, S.work k (completionTime S q i).toReal ≤
      ∑ i : Fin n, (completionTime S q i).toReal :=
    Finset.sum_le_sum fun i _ => S.sum_work_le ENNReal.toReal_nonneg
  -- Step 2: Decompose ∑_i ∑_k work k (C_i) into diagonal + (i < k) + (k < i).
  have hdecomp : ∑ i : Fin n, ∑ k : Fin n, S.work k (completionTime S q i).toReal =
      (∑ i : Fin n, S.work i (completionTime S q i).toReal) +
      ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
        (S.work j (completionTime S q i).toReal + S.work i (completionTime S q j).toReal) := by
    have hsplit : ∑ i : Fin n, ∑ k : Fin n, S.work k (completionTime S q i).toReal =
        (∑ i : Fin n, ∑ k ∈ Finset.univ.filter (fun k : Fin n => i ≤ k),
          S.work k (completionTime S q i).toReal) +
        (∑ i : Fin n, ∑ k ∈ Finset.univ.filter (fun k : Fin n => k < i),
          S.work k (completionTime S q i).toReal) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := fun k : Fin n => i ≤ k)]
      congr 1
      have hfilt : Finset.univ.filter (fun k : Fin n => ¬ i ≤ k) =
          Finset.univ.filter (fun k : Fin n => k < i) := by
        ext k; simp [not_le]
      rw [hfilt]
    have hge_split : ∑ i : Fin n, ∑ k ∈ Finset.univ.filter (fun k : Fin n => i ≤ k),
          S.work k (completionTime S q i).toReal =
        (∑ i : Fin n, S.work i (completionTime S q i).toReal) +
        (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
          S.work j (completionTime S q i).toReal) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hunion : Finset.univ.filter (fun k : Fin n => i ≤ k) =
          insert i (Finset.univ.filter (fun j : Fin n => i < j)) := by
        ext k; simp [le_iff_eq_or_lt, eq_comm]
      rw [hunion, Finset.sum_insert (by simp)]
    have hlt_swap : ∑ i : Fin n, ∑ k ∈ Finset.univ.filter (fun k : Fin n => k < i),
          S.work k (completionTime S q i).toReal =
        ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
          S.work i (completionTime S q j).toReal := by
      simp_rw [Finset.sum_filter]
      exact Finset.sum_comm
    rw [hsplit, hge_split, hlt_swap, add_assoc]
    congr 1
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
  -- Step 3: Diagonal ≥ ∑_i q_i.
  have hdiag : ∑ i : Fin n, q i ≤ ∑ i : Fin n, S.work i (completionTime S q i).toReal :=
    Finset.sum_le_sum fun i _ => le_work_completionTime_toReal S q i (hfin i)
  -- Step 4: OPT(q) = ∑_i q_i + ∑_{i < j} q_i.
  have hopt : optCost n q =
      (∑ i : Fin n, q i) +
      ∑ i : Fin n, ∑ _j ∈ Finset.univ.filter (fun j : Fin n => i < j), q i := by
    rw [optCost_eq_spt_of_monotone hq_mono, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hunion : Finset.univ.filter (fun j : Fin n => i ≤ j) =
        insert i (Finset.univ.filter (fun j : Fin n => i < j)) := by
      ext j; simp [le_iff_eq_or_lt, eq_comm]
    have hcard : (Finset.univ.filter (fun j : Fin n => i ≤ j)).card = n - i.1 := by
      have hbij : (Finset.univ.filter (fun j : Fin n => i ≤ j)).card =
          (Finset.Ico i.1 n).card := by
        refine Finset.card_bij (fun j _ => j.1) ?_ ?_ ?_
        · intro j hj
          rw [Finset.mem_filter] at hj
          exact Finset.mem_Ico.mpr ⟨hj.2, j.2⟩
        · intro j₁ _ j₂ _ h
          exact Fin.ext h
        · intro k hk
          rw [Finset.mem_Ico] at hk
          exact ⟨⟨k, hk.2⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.le_iff_val_le_val.mpr hk.1⟩, rfl⟩
      rw [hbij, Nat.card_Ico]
    calc
      ((n - i.1 : ℕ) : ℝ) * q i
          = ∑ _j ∈ Finset.univ.filter (fun j : Fin n => i ≤ j), q i := by
            rw [Finset.sum_const, nsmul_eq_mul, hcard]
      _ = q i + ∑ _j ∈ Finset.univ.filter (fun j : Fin n => i < j), q i := by
            rw [hunion, Finset.sum_insert (by simp)]
  -- Step 5: Combine.
  have hpair_eq :
      ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j), pairExcess S q i j =
        (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
          (S.work j (completionTime S q i).toReal + S.work i (completionTime S q j).toReal)) -
        (∑ i : Fin n, ∑ _j ∈ Finset.univ.filter (fun j : Fin n => i < j), q i) := by
    unfold pairExcess
    simp_rw [Finset.sum_sub_distrib]
  linarith

/-! ### Section 4: Rank-Invariant Probing Cost on `stairY m` (Lemma 3) -/

/-- Any schedule on `stairY m` has total completion time at least `OPT(stairY m)`. -/
lemma totalCompletionTime_stairY_ge_optCost {m : ℕ} (S : GeneralSchedule (m + 1)) :
    ENNReal.ofReal (optCost (m + 1) (stairY m)) ≤ totalCompletionTime S (stairY m) := by
  by_cases hfin : ∀ k : Fin (m + 1), completionTime S (stairY m) k ≠ ⊤
  · have hsum_enn : totalCompletionTime S (stairY m) =
        ENNReal.ofReal (∑ k : Fin (m + 1), (completionTime S (stairY m) k).toReal) := by
      unfold totalCompletionTime
      rw [ENNReal.ofReal_sum_of_nonneg (fun k _ => ENNReal.toReal_nonneg)]
      refine Finset.sum_congr rfl fun k _ => (ENNReal.ofReal_toReal (hfin k)).symm
    rw [hsum_enn]
    refine ENNReal.ofReal_le_ofReal ?_
    have hpair := sum_pairExcess_le_sub_optCost S (stairY_mono m) hfin
    have hnonneg : 0 ≤ ∑ i : Fin (m + 1),
        ∑ j ∈ Finset.univ.filter (fun j : Fin (m + 1) => i < j),
          pairExcess S (stairY m) i j := by
      refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j hj => ?_
      rw [Finset.mem_filter] at hj
      exact pairExcess_nonneg S (stairY_mono m) hfin hj.2
    linarith
  · push Not at hfin
    rcases hfin with ⟨k0, hk0⟩
    have htop : totalCompletionTime S (stairY m) = ⊤ := by
      unfold totalCompletionTime
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k0), hk0, top_add]
    rw [htop]
    exact le_top

/-- If a schedule allocates at least `p*_j` work to some job `j ≥ 1` by time `1`,
    its total completion time on `stairY m` exceeds `OPT(stairY m)` by at least `1 / m`. -/
lemma totalCompletionTime_stairY_ge_optCost_add_inv {m : ℕ} (hm : 1 ≤ m)
    (S : GeneralSchedule (m + 1))
    (hprobe : ∃ j : Fin (m + 1), 0 < j.1 ∧ stairP m j ≤ S.work j 1) :
    ENNReal.ofReal (optCost (m + 1) (stairY m)) + ENNReal.ofReal (1 / (m : ℝ)) ≤
      totalCompletionTime S (stairY m) := by
  by_cases hfin : ∀ k : Fin (m + 1), completionTime S (stairY m) k ≠ ⊤
  · have hopt_nonneg : 0 ≤ optCost (m + 1) (stairY m) :=
      optCost_nonneg (fun k => le_of_lt (stairY_pos m k))
    have hinv_nonneg : 0 ≤ (1 : ℝ) / (m : ℝ) := by positivity
    have hsum_enn : totalCompletionTime S (stairY m) =
        ENNReal.ofReal (∑ k : Fin (m + 1), (completionTime S (stairY m) k).toReal) := by
      unfold totalCompletionTime
      rw [ENNReal.ofReal_sum_of_nonneg (fun k _ => ENNReal.toReal_nonneg)]
      refine Finset.sum_congr rfl fun k _ => (ENNReal.ofReal_toReal (hfin k)).symm
    rw [← ENNReal.ofReal_add hopt_nonneg hinv_nonneg, hsum_enn]
    refine ENNReal.ofReal_le_ofReal ?_
    rcases hprobe with ⟨j, hj_pos, hj_work⟩
    have hpair := sum_pairExcess_le_sub_optCost S (stairY_mono m) hfin
    -- Each predecessor i < j satisfies Δ_{i,j} ≥ p*_j.
    have hpred : ∀ i ∈ Finset.univ.filter (fun i : Fin (m + 1) => i < j),
        stairP m j ≤ pairExcess S (stairY m) i j := by
      intro i hi
      rw [Finset.mem_filter] at hi
      have hij : i < j := hi.2
      have hne : i ≠ j := ne_of_lt hij
      have hcap1 : S.work i 1 + S.work j 1 ≤ 1 := by
        have hsub : ({i, j} : Finset (Fin (m + 1))) ⊆ Finset.univ := Finset.subset_univ _
        have h1 : ∑ k ∈ ({i, j} : Finset (Fin (m + 1))), S.work k 1 ≤
            ∑ k : Fin (m + 1), S.work k 1 :=
          Finset.sum_le_univ_sum_of_nonneg (fun k => S.work_nonneg k (by norm_num))
        rw [Finset.sum_pair hne] at h1
        exact le_trans h1 (S.sum_work_le (by norm_num))
      have hpj_pos : 0 < stairP m j := stairP_pos hm j
      have hwi_lt : S.work i 1 < stairY m i := by
        have hyi : 1 ≤ stairY m i := stairY_ge_one m i
        linarith
      have hCi1 : 1 ≤ (completionTime S (stairY m) i).toReal := by
        by_contra hlt
        push Not at hlt
        have hmono : S.work i (completionTime S (stairY m) i).toReal ≤ S.work i 1 :=
          S.work_mono i ENNReal.toReal_nonneg (by norm_num) (le_of_lt hlt)
        have hcomp : stairY m i ≤ S.work i (completionTime S (stairY m) i).toReal :=
          le_work_completionTime_toReal S (stairY m) i (hfin i)
        linarith
      have hmin := pairExcess_ge_min S hfin hCi1 (j := j)
      have hgap := stairY_gap hm hij
      exact le_trans (le_min hj_work hgap) hmin
    -- Drop all other nonnegative pairs.
    have hdrop : ∑ i ∈ Finset.univ.filter (fun i : Fin (m + 1) => i < j),
          pairExcess S (stairY m) i j ≤
        ∑ i : Fin (m + 1), ∑ j' ∈ Finset.univ.filter (fun j' : Fin (m + 1) => i < j'),
          pairExcess S (stairY m) i j' := by
      calc
        ∑ i ∈ Finset.univ.filter (fun i : Fin (m + 1) => i < j),
            pairExcess S (stairY m) i j
            ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin (m + 1) => i < j),
                ∑ j' ∈ Finset.univ.filter (fun j' : Fin (m + 1) => i < j'),
                  pairExcess S (stairY m) i j' := by
              refine Finset.sum_le_sum fun i hi => ?_
              rw [Finset.mem_filter] at hi
              refine Finset.single_le_sum ?_ (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hi.2⟩)
              intro j' hj'
              rw [Finset.mem_filter] at hj'
              exact pairExcess_nonneg S (stairY_mono m) hfin hj'.2
        _ ≤ ∑ i : Fin (m + 1), ∑ j' ∈ Finset.univ.filter (fun j' : Fin (m + 1) => i < j'),
              pairExcess S (stairY m) i j' := by
              refine Finset.sum_le_univ_sum_of_nonneg fun i => ?_
              refine Finset.sum_nonneg fun j' hj' => ?_
              rw [Finset.mem_filter] at hj'
              exact pairExcess_nonneg S (stairY_mono m) hfin hj'.2
    -- Card of {i | i < j} is j.1.
    have hcard : (Finset.univ.filter (fun i : Fin (m + 1) => i < j)).card = j.1 := by
      have hbij : (Finset.univ.filter (fun i : Fin (m + 1) => i < j)).card =
          (Finset.range j.1).card := by
        refine Finset.card_bij (fun i _ => i.1) ?_ ?_ ?_
        · intro i hi
          rw [Finset.mem_filter] at hi
          exact Finset.mem_range.mpr hi.2
        · intro i₁ _ i₂ _ h
          exact Fin.ext h
        · intro k hk
          rw [Finset.mem_range] at hk
          exact ⟨⟨k, lt_trans hk j.2⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.lt_def.mpr hk⟩, rfl⟩
      rw [hbij, Finset.card_range]
    have hsum_lb : 1 / (m : ℝ) ≤
        ∑ i ∈ Finset.univ.filter (fun i : Fin (m + 1) => i < j),
          pairExcess S (stairY m) i j := by
      have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
      have hj0 : (j.1 : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hj_pos)
      calc
        1 / (m : ℝ) = (j.1 : ℝ) * (1 / ((m : ℝ) * (j.1 : ℝ))) := by field_simp
        _ = (j.1 : ℝ) * stairP m j := by rw [stairP_of_pos hj_pos]
        _ = ∑ _i ∈ Finset.univ.filter (fun i : Fin (m + 1) => i < j), stairP m j := by
            rw [Finset.sum_const, nsmul_eq_mul, hcard]
        _ ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin (m + 1) => i < j),
              pairExcess S (stairY m) i j := Finset.sum_le_sum hpred
    linarith
  · push Not at hfin
    rcases hfin with ⟨k0, hk0⟩
    have htop : totalCompletionTime S (stairY m) = ⊤ := by
      unfold totalCompletionTime
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k0), hk0, top_add]
    rw [htop]
    exact le_top

/-! ### Section 5: Coincidence on Non-Probing Seeds (Lemma 4) -/

/-- If a causal scheduler does not probe any job `j ≥ 1` up to `p*_j` by time `1` on `(y, y)`,
    then on `(p*, y)` every job completes at time `≥ 1`, giving total cost `≥ m + 1`. -/
lemma totalCompletionTime_stairP_ge_of_no_probe
    {m : ℕ} (A : GeneralCausalRandomizedScheduler) (ω : A.Ω)
    (hno : ∀ j : Fin (m + 1), 0 < j.1 →
      (A.run (m + 1) (stairY m) (stairY m) ω).work j 1 < stairP m j) :
    ENNReal.ofReal ((m : ℝ) + 1) ≤
      totalCompletionTime (A.run (m + 1) (stairY m) (stairP m) ω) (stairP m) := by
  set Sy := A.run (m + 1) (stairY m) (stairY m) ω
  set Sp := A.run (m + 1) (stairY m) (stairP m) ω
  have hlt_min : ∀ k : Fin (m + 1), ∀ t : ℝ, 0 ≤ t → t < 1 →
      Sy.work k t < min (stairP m k) (stairY m k) := by
    intro k t ht0 ht1
    refine lt_min ?_ ?_
    · by_cases hk0 : k.1 = 0
      · rw [stairP_of_zero hk0]
        exact lt_of_le_of_lt (Sy.work_le_self k ht0) ht1
      · have hk_pos : 0 < k.1 := Nat.pos_of_ne_zero hk0
        exact lt_of_le_of_lt (Sy.work_mono k ht0 (by norm_num) (le_of_lt ht1)) (hno k hk_pos)
    · exact lt_of_le_of_lt (Sy.work_le_self k ht0) (lt_of_lt_of_le ht1 (stairY_ge_one m k))
  have hcoinc := A.causal (m + 1) (stairY m) (stairP m) (stairY m) ω 1 (by norm_num) hlt_min
  have hcomp_ge : ∀ k : Fin (m + 1), ENNReal.ofReal 1 ≤ completionTime Sp (stairP m) k := by
    intro k
    refine ofReal_le_completionTime_of_lt Sp (stairP m) k (by norm_num) ?_
    intro t ht0 ht1
    rw [hcoinc k t ht0 (le_of_lt ht1)]
    exact lt_of_lt_of_le (hlt_min k t ht0 ht1) (min_le_left _ _)
  calc
    ENNReal.ofReal ((m : ℝ) + 1)
        = ENNReal.ofReal (∑ _k : Fin (m + 1), (1 : ℝ)) := by
          simp [Finset.sum_const]
    _ = ∑ _k : Fin (m + 1), ENNReal.ofReal 1 :=
          ENNReal.ofReal_sum_of_nonneg (fun _ _ => by norm_num)
    _ ≤ ∑ k : Fin (m + 1), completionTime Sp (stairP m) k :=
          Finset.sum_le_sum fun k _ => hcomp_ge k
    _ = totalCompletionTime Sp (stairP m) := rfl

/-! ### Section 6: Measure-Theoretic Markov Lower Bound (Lemma 5) -/

/-- Any `GeneralCausalRandomizedScheduler` that is `(1 + ε)`-consistent on `stairY m`
    with `m ≥ 4` and `m^3 ≤ 1 / (4 ε)` incurs expected cost at least `(m + 1) / 2` on `stairP m`. -/
theorem expectedCost_stairP_ge
    {m : ℕ} (hm : 4 ≤ m) {ε : ℝ} (hε : 0 < ε) (hm3 : (m : ℝ) ^ 3 ≤ 1 / (4 * ε))
    (A : GeneralCausalRandomizedScheduler)
    (hcons : expectedCost A (m + 1) (stairY m) (stairY m) ≤
      ENNReal.ofReal ((1 + ε) * optCost (m + 1) (stairY m))) :
    ENNReal.ofReal (((m : ℝ) + 1) / 2) ≤
      expectedCost A (m + 1) (stairY m) (stairP m) := by
  have hm1 : 1 ≤ m := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
  -- Measurable probing event E.
  let posJobs : Finset (Fin (m + 1)) := Finset.univ.filter (fun j : Fin (m + 1) => 0 < j.1)
  let E : Set A.Ω := ⋃ j ∈ posJobs,
    { ω : A.Ω | stairP m j ≤ (A.run (m + 1) (stairY m) (stairY m) ω).work j 1 }
  have hE_meas : MeasurableSet E := by
    refine MeasurableSet.biUnion posJobs.countable_toSet fun j _ => ?_
    exact measurableSet_Ici.preimage (A.work_measurable (m + 1) (stairY m) (stairY m) j 1)
  -- Pointwise lower bound on (y, y).
  have hpt_y : ∀ ω : A.Ω,
      ENNReal.ofReal (optCost (m + 1) (stairY m)) +
        E.indicator (fun _ => ENNReal.ofReal (1 / (m : ℝ))) ω ≤
      totalCompletionTime (A.run (m + 1) (stairY m) (stairY m) ω) (stairY m) := by
    intro ω
    by_cases hω : ω ∈ E
    · rw [Set.indicator_of_mem hω]
      simp only [E, Set.mem_iUnion, Set.mem_ofPred_eq, posJobs, Finset.mem_filter,
        Finset.mem_univ, true_and] at hω
      rcases hω with ⟨j, hj_pos, hj_work⟩
      exact totalCompletionTime_stairY_ge_optCost_add_inv hm1 _ ⟨j, hj_pos, hj_work⟩
    · rw [Set.indicator_of_notMem hω, add_zero]
      exact totalCompletionTime_stairY_ge_optCost _
  -- Integrate over A.μ.
  have hint_y :
      ENNReal.ofReal (optCost (m + 1) (stairY m)) + ENNReal.ofReal (1 / (m : ℝ)) * A.μ E ≤
      expectedCost A (m + 1) (stairY m) (stairY m) := by
    calc
      ENNReal.ofReal (optCost (m + 1) (stairY m)) + ENNReal.ofReal (1 / (m : ℝ)) * A.μ E
          = (∫⁻ _ω, ENNReal.ofReal (optCost (m + 1) (stairY m)) ∂A.μ) +
            ∫⁻ ω, E.indicator (fun _ => ENNReal.ofReal (1 / (m : ℝ))) ω ∂A.μ := by
              rw [lintegral_const, measure_univ, mul_one, lintegral_indicator_const hE_meas]
      _ = ∫⁻ ω, (ENNReal.ofReal (optCost (m + 1) (stairY m)) +
            E.indicator (fun _ => ENNReal.ofReal (1 / (m : ℝ))) ω) ∂A.μ := by
              rw [lintegral_add_left measurable_const]
      _ ≤ ∫⁻ ω, totalCompletionTime (A.run (m + 1) (stairY m) (stairY m) ω) (stairY m) ∂A.μ :=
            lintegral_mono hpt_y
      _ = expectedCost A (m + 1) (stairY m) (stairY m) := rfl
  -- Combine with consistency and cancel ENNReal.ofReal (optCost).
  have hopt_nonneg : 0 ≤ optCost (m + 1) (stairY m) :=
    optCost_nonneg (fun k => le_of_lt (stairY_pos m k))
  have hmarkov1 : ENNReal.ofReal (1 / (m : ℝ)) * A.μ E ≤
      ENNReal.ofReal (ε * optCost (m + 1) (stairY m)) := by
    have h1 := le_trans hint_y hcons
    have hsplit : (1 + ε) * optCost (m + 1) (stairY m) =
        optCost (m + 1) (stairY m) + ε * optCost (m + 1) (stairY m) := by ring
    rw [hsplit, ENNReal.ofReal_add hopt_nonneg (mul_nonneg (le_of_lt hε) hopt_nonneg)] at h1
    exact (ENNReal.add_le_add_iff_left ENNReal.ofReal_ne_top).mp h1
  -- Deduce A.μ E ≤ 1/2.
  have hμE_le : A.μ E ≤ ENNReal.ofReal (1 / 2) := by
    have h2 : ENNReal.ofReal (ε * optCost (m + 1) (stairY m)) ≤
        ENNReal.ofReal (2 * ε * (m : ℝ) ^ 2) := by
      refine ENNReal.ofReal_le_ofReal ?_
      have hopt_le := optCost_stairY_le hm
      nlinarith
    have h3 := le_trans hmarkov1 h2
    have h4 := mul_le_mul_right h3 (ENNReal.ofReal (m : ℝ))
    have hlhs : ENNReal.ofReal (m : ℝ) * (ENNReal.ofReal (1 / (m : ℝ)) * A.μ E) = A.μ E := by
      rw [← mul_assoc, ← ENNReal.ofReal_mul (le_of_lt hm_pos)]
      have hm0 : (m : ℝ) ≠ 0 := ne_of_gt hm_pos
      have hmul1 : (m : ℝ) * (1 / (m : ℝ)) = 1 := by field_simp
      rw [hmul1, ENNReal.ofReal_one, one_mul]
    have hrhs : ENNReal.ofReal (m : ℝ) * ENNReal.ofReal (2 * ε * (m : ℝ) ^ 2) ≤
        ENNReal.ofReal (1 / 2) := by
      rw [← ENNReal.ofReal_mul (le_of_lt hm_pos)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h4ε : 4 * ε * (m : ℝ) ^ 3 ≤ 1 := by
        have hpos4ε : 0 < 4 * ε := by linarith
        have hmul := mul_le_mul_of_nonneg_left hm3 (le_of_lt hpos4ε)
        have hne4ε : 4 * ε ≠ 0 := ne_of_gt hpos4ε
        have hsimp : 4 * ε * (1 / (4 * ε)) = 1 := by field_simp
        linarith
      nlinarith
    rw [hlhs] at h4
    exact le_trans h4 hrhs
  -- Deduce 1/2 ≤ A.μ Eᶜ without ENNReal subtraction.
  have hμEc_ge : ENNReal.ofReal (1 / 2) ≤ A.μ Eᶜ := by
    have hsum1 : A.μ E + A.μ Eᶜ = 1 := by
      rw [measure_add_measure_compl hE_meas, measure_univ]
    have h1_split : (1 : ENNReal) = ENNReal.ofReal (1 / 2) + ENNReal.ofReal (1 / 2) := by
      rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      norm_num
    have hineq : ENNReal.ofReal (1 / 2) + ENNReal.ofReal (1 / 2) ≤
        ENNReal.ofReal (1 / 2) + A.μ Eᶜ := by
      rw [← h1_split, ← hsum1]
      exact add_le_add_left hμE_le (A.μ Eᶜ)
    exact (ENNReal.add_le_add_iff_left ENNReal.ofReal_ne_top).mp hineq
  -- Pointwise lower bound on (p*, y) over Eᶜ.
  have hpt_p : ∀ ω : A.Ω,
      Eᶜ.indicator (fun _ => ENNReal.ofReal ((m : ℝ) + 1)) ω ≤
      totalCompletionTime (A.run (m + 1) (stairY m) (stairP m) ω) (stairP m) := by
    intro ω
    by_cases hω : ω ∈ Eᶜ
    · rw [Set.indicator_of_mem hω]
      have hnotE : ω ∉ E := hω
      refine totalCompletionTime_stairP_ge_of_no_probe A ω fun j hj_pos => ?_
      by_contra hge
      push Not at hge
      apply hnotE
      simp only [E, Set.mem_iUnion, Set.mem_ofPred_eq, posJobs, Finset.mem_filter,
        Finset.mem_univ, true_and]
      exact ⟨j, hj_pos, hge⟩
    · rw [Set.indicator_of_notMem hω]
      exact zero_le
  -- Integrate over A.μ.
  calc
    ENNReal.ofReal (((m : ℝ) + 1) / 2)
        = ENNReal.ofReal ((m : ℝ) + 1) * ENNReal.ofReal (1 / 2) := by
          rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ (m : ℝ) + 1)]
          ring_nf
    _ ≤ ENNReal.ofReal ((m : ℝ) + 1) * A.μ Eᶜ :=
          mul_le_mul_right hμEc_ge (ENNReal.ofReal ((m : ℝ) + 1))
    _ = ∫⁻ ω, Eᶜ.indicator (fun _ => ENNReal.ofReal ((m : ℝ) + 1)) ω ∂A.μ := by
          rw [lintegral_indicator_const hE_meas.compl]
    _ ≤ ∫⁻ ω, totalCompletionTime (A.run (m + 1) (stairY m) (stairP m) ω) (stairP m) ∂A.μ :=
          lintegral_mono hpt_p
    _ = expectedCost A (m + 1) (stairY m) (stairP m) := rfl

end

end CubeRootScheduling.Lower
