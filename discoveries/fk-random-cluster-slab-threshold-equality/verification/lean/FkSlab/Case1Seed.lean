import FkSlab.LinksLemma

/-!
# Finite-Volume Test-Ball Density & §4 Case 1 Seed Event

This module provides:
1. `wired_box_testball_density`: finite-volume replacement for Birkhoff's ergodic theorem
   (used in Case 1, Case 2, and §6). Under `φ^1_{B_{N_ext}, p, q}`, for any `p ∈ (0, 1)`, `q ≥ 1`,
   `η > 0`, `δ > 0`, for all sufficiently large `n` and all `N_ext ≥ 2 * n`, every test ball `b`
   of `B_n` simultaneously contains at least `(theta d p q - η) * |b|` sites connected to `∂B_{N_ext}`,
   with failure probability `< δ`.
2. `case1_seed` (§4 Case 1): given the parameters `(p', a, b, b_err, h, c_link, T₀)` from
   `lemma_links`, whenever `10000 * T ≤ r(T) * T^b` and `T` is sufficiently large, setting
   `n = 1000 * T` gives `φ^1_{B_{N_ext}, p', q}(seedEvent n (9/10) (theta d p' q)) ≥ 1 - ε`
   uniformly in `N_ext ≥ 2 * n`.
-/

namespace FkSlab

open FinGraph

/-! ### 1. Finite-volume test-ball density bound -/

/-- A site `x ∈ B_{N_ext}` is connected to `∂B_{N_ext}` inside `B_{N_ext}`. -/
def armToBdy {d : ℕ} (N_ext : ℕ) (x : Site d)
    (ω : Config {e : LatticeEdge d // e ∈ inducedEdges (Box d N_ext)}) : Prop :=
  ∃ hx : x ∈ Box d N_ext, ∃ y : {z : Site d // z ∈ Box d N_ext},
    y.1 ∈ innerBoundary (Box d N_ext) ∧
    (regionGraph (Box d N_ext)).connRel freePartition ω ⟨x, hx⟩ y

lemma armToBdy_inc {d N_ext : ℕ} (x : Site d) :
    ∀ ω₁ ω₂ : Config {e : LatticeEdge d // e ∈ inducedEdges (Box d N_ext)},
      ω₁ ≤ ω₂ → armToBdy N_ext x ω₁ → armToBdy N_ext x ω₂ := by
  rintro ω₁ ω₂ hle ⟨hx, y, hyb, hcr⟩
  exact ⟨hx, y, hyb, connRel_mono_cfg _ freePartition hle hcr⟩

/-- If `x` has an arm to `∂B_{N_ext}` and `x + B_M ⊆ B_{N_ext}`, then `hasArmAt x x M` holds. -/
lemma armToBdy_to_hasArmAt {d N_ext M : ℕ} {x : Site d}
    (hsub : translateRegion x (Box d M) ⊆ Box d N_ext)
    (ω : Config {e : LatticeEdge d // e ∈ inducedEdges (Box d N_ext)})
    (h : armToBdy N_ext x ω) :
    hasArmAt x x M hsub ω := by
  obtain ⟨_, y, hyb, hcr⟩ := h
  have hxM : x ∈ translateRegion x (Box d M) :=
    mem_translateRegion_iff.mpr (by simpa using zero_mem_Box d M)
  have hbd : ∀ z : Site d, z ∈ translateRegion x (Box d M) →
      z ∈ innerBoundary (Box d N_ext) → z ∈ innerBoundary (translateRegion x (Box d M)) := by
    intro z hz hzb
    rw [mem_innerBoundary_Box_iff] at hzb
    rw [innerBoundary_translateRegion, mem_translateRegion_iff, mem_innerBoundary_Box_iff]
    refine ⟨mem_translateRegion_iff.mp hz, ?_⟩
    obtain ⟨_, j, hj | hj⟩ := hzb
    · have hw : Function.update x j (x j + (M : ℤ)) ∈ translateRegion x (Box d M) := by
        rw [mem_translateRegion_iff, mem_Box_iff]; intro i
        by_cases hi : i = j
        · subst hi; simp [Pi.sub_apply]
        · simp [hi, Pi.sub_apply]
      have h1 := (mem_Box_iff.mp (hsub hw) j).2
      rw [Function.update_self] at h1
      have h2 := (mem_Box_iff.mp (mem_translateRegion_iff.mp hz) j).2
      simp only [Pi.sub_apply] at h2 ⊢
      exact ⟨j, Or.inl (by omega)⟩
    · have hw : Function.update x j (x j - (M : ℤ)) ∈ translateRegion x (Box d M) := by
        rw [mem_translateRegion_iff, mem_Box_iff]; intro i
        by_cases hi : i = j
        · subst hi; simp [Pi.sub_apply]
        · simp [hi, Pi.sub_apply]
      have h1 := (mem_Box_iff.mp (hsub hw) j).1
      rw [Function.update_self] at h1
      have h2 := (mem_Box_iff.mp (mem_translateRegion_iff.mp hz) j).1
      simp only [Pi.sub_apply] at h2 ⊢
      exact ⟨j, Or.inr (by omega)⟩
  obtain ⟨w, hwb, hwr⟩ := arm_restrict_to_subbox hsub hxM hbd ω ⟨y, hyb, hcr⟩
  exact ⟨hxM, w, hwb, hwr⟩

/-- Elementary union bound over a `Finset` of bad events. -/
lemma fkEventProb_finset_union_le {V E α : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E]
    (G : FinGraph V E) (ξ : Setoid V) {p q : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 < q)
    (I : Finset α) (B : α → Config E → Prop) :
    G.fkEventProb ξ p q (fun ω => ∃ i ∈ I, B i ω) ≤
    ∑ i ∈ I, G.fkEventProb ξ p q (B i) := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty, Finset.sum_empty]
    unfold fkEventProb; simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have hsub : G.fkEventProb ξ p q (fun ω => ∃ i ∈ insert a s, B i ω) ≤
        G.fkEventProb ξ p q (B a) + G.fkEventProb ξ p q (fun ω => ∃ i ∈ s, B i ω) := by
      unfold fkEventProb; rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun ω _ => ?_
      have hnn := G.fkProb_nonneg ξ hp0 hp1 hq0 ω
      by_cases h1 : B a ω <;> by_cases h2 : ∃ i ∈ s, B i ω
      · rw [ite_eq_left ⟨a, Finset.mem_insert_self a s, h1⟩, ite_eq_left h1, ite_eq_left h2]; linarith
      · rw [ite_eq_left ⟨a, Finset.mem_insert_self a s, h1⟩, ite_eq_left h1, ite_eq_right h2, add_zero]
      · have h12 : ∃ i ∈ insert a s, B i ω := by
          obtain ⟨i, hi, hbi⟩ := h2; exact ⟨i, Finset.mem_insert_of_mem hi, hbi⟩
        rw [ite_eq_left h12, ite_eq_right h1, ite_eq_left h2, zero_add]
      · have h12 : ¬ ∃ i ∈ insert a s, B i ω := by
          rintro ⟨i, hi, hbi⟩; rcases Finset.mem_insert.mp hi with rfl | hs
          · exact h1 hbi
          · exact h2 ⟨i, hs, hbi⟩
        rw [ite_eq_right h12, ite_eq_right h1, ite_eq_right h2, add_zero]
    linarith [hsub, ih]

/-- Half-open integer cube of side `s` anchored at `s * k`. -/
private def gridCube {d : ℕ} (s : ℕ) (k : Site d) : Finset (Site d) :=
  (Finset.univ : Finset (Fin d)).pi (fun j => Finset.Ico (k j * (s : ℤ)) ((k j + 1) * (s : ℤ)))
    |>.image (fun f j => f j (Finset.mem_univ j))

private lemma mem_gridCube_iff {d s : ℕ} {k x : Site d} :
    x ∈ gridCube s k ↔ ∀ j : Fin d, k j * (s : ℤ) ≤ x j ∧ x j < (k j + 1) * (s : ℤ) := by
  constructor
  · intro hx
    rcases Finset.mem_image.mp hx with ⟨f, hf, rfl⟩
    intro j
    have := Finset.mem_pi.mp hf j (Finset.mem_univ j)
    exact Finset.mem_Ico.mp this
  · intro hx
    refine Finset.mem_image.mpr ⟨fun j _ => x j, ?_, rfl⟩
    exact Finset.mem_pi.mpr fun j _ => Finset.mem_Ico.mpr (hx j)

private lemma card_gridCube {d s : ℕ} (k : Site d) : (gridCube s k).card = s ^ d := by
  unfold gridCube
  have hinj : Set.InjOn (fun (f : ∀ j ∈ (Finset.univ : Finset (Fin d)), ℤ) (j : Fin d) => f j (Finset.mem_univ j))
      (↑((Finset.univ : Finset (Fin d)).pi (fun j => Finset.Ico (k j * (s : ℤ)) ((k j + 1) * (s : ℤ))))) := by
    intro f _ g _ hfg
    funext j hj; exact congrFun hfg j
  rw [Finset.card_image_of_injOn hinj, Finset.card_pi]
  have heq : ∀ j : Fin d, (Finset.Ico (k j * (s : ℤ)) ((k j + 1) * (s : ℤ))).card = s := fun j => by
    rw [Int.card_Ico]; simp only [add_mul, one_mul, add_sub_cancel_left, Int.toNat_natCast]
  simp [heq]

private lemma gridCube_disjoint {d s : ℕ} {k₁ k₂ : Site d} (hne : k₁ ≠ k₂) :
    Disjoint (gridCube s k₁) (gridCube s k₂) := by
  refine Finset.disjoint_left.mpr fun x h1 h2 => hne ?_
  funext j
  have a := (mem_gridCube_iff.mp h1) j
  have b := (mem_gridCube_iff.mp h2) j
  have hs : 0 < (s : ℤ) := by
    have : k₁ j * (s : ℤ) < (k₁ j + 1) * (s : ℤ) := lt_of_le_of_lt a.1 a.2
    linarith
  have h1' : k₁ j * (s : ℤ) < (k₂ j + 1) * (s : ℤ) := lt_of_le_of_lt a.1 b.2
  have h2' : k₂ j * (s : ℤ) < (k₁ j + 1) * (s : ℤ) := lt_of_le_of_lt b.1 a.2
  have hk1 : k₁ j < k₂ j + 1 := lt_of_mul_lt_mul_right h1' hs.le
  have hk2 : k₂ j < k₁ j + 1 := lt_of_mul_lt_mul_right h2' hs.le
  omega

private lemma exists_M_wiredArmProb_sq_close {d : ℕ} {p q ε : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq : 1 ≤ q) (hε : 0 < ε) :
    ∃ M : ℕ, wiredArmProb d M p q ^ 2 - theta d p q ^ 2 < ε := by
  have hθ_nn : 0 ≤ theta d p q := theta_nonneg d hp0 hp1 hq
  have hden_pos : (0 : ℝ) < 2 * theta d p q + 2 := by linarith
  let t : ℝ := min (ε / (2 * theta d p q + 2)) 1
  have ht_pos : 0 < t := lt_min (div_pos hε hden_pos) one_pos
  have ht1 : t ≤ 1 := min_le_right _ _
  have htε : t ≤ ε / (2 * theta d p q + 2) := min_le_left _ _
  have hinf : sInf {r : ℝ | ∃ n : ℕ, r = wiredArmProb d n p q} < theta d p q + t :=
    lt_add_of_pos_right (theta d p q) ht_pos
  obtain ⟨r, ⟨M, rfl⟩, hr_lt⟩ := exists_lt_of_csInf_lt
    (s := {r : ℝ | ∃ n : ℕ, r = wiredArmProb d n p q}) ⟨wiredArmProb d 0 p q, 0, rfl⟩ hinf
  have hθ_le : theta d p q ≤ wiredArmProb d M p q := theta_le_wiredArmProb d M hp0 hp1 hq
  have hsq : ∀ (a b : ℝ), 0 ≤ b → b ≤ a → a < b + t → t * (2 * b + 2) ≤ ε → a ^ 2 - b ^ 2 < ε := by
    intro a b hbn hba hlt htm
    have hdiff_nn : 0 ≤ a - b := sub_nonneg.mpr hba
    have hdiff_lt : a - b < t := by linarith
    have hsum_le : a + b ≤ 2 * b + 2 := by linarith
    have hbd_pos : (0 : ℝ) < 2 * b + 2 := by linarith
    have hmul : (a - b) * (a + b) < t * (2 * b + 2) :=
      (mul_le_mul_of_nonneg_left hsum_le hdiff_nn).trans_lt (mul_lt_mul_of_pos_right hdiff_lt hbd_pos)
    have hsq' : a ^ 2 - b ^ 2 = (a - b) * (a + b) := by ring
    linarith
  have htm : t * (2 * theta d p q + 2) ≤ ε := (le_div_iff₀ hden_pos).mp htε
  exact ⟨M, hsq (wiredArmProb d M p q) (theta d p q) hθ_nn hθ_le hr_lt htm⟩

private lemma card_translateRegion' {d : ℕ} (v : Site d) (Λ : Finset (Site d)) :
    (translateRegion v Λ).card = Λ.card := by
  unfold translateRegion
  exact Finset.card_image_of_injective _ (fun a b h => by
    funext j; have := congrFun h j; simp only [Pi.add_apply] at this; omega)

set_option maxHeartbeats 600000 in
open scoped Classical in
/-- **Finite-volume test-ball density bound** (elementary Chebyshev replacement for Birkhoff
ergodicity): for any `d ≥ 1`, `q ≥ 1`, `p ∈ (0, 1)`, `η > 0`, `δ > 0`, there exists `n₀ ≥ 40`
such that for all `n ≥ n₀` and all `N_ext ≥ 2 * n`, under `φ^1_{B_{N_ext}, p, q}`, the probability
that some test ball `c + B_r` of `B_n` has fewer than `(theta d p q - η) * |c + B_r|` sites
connected to `∂B_{N_ext}` is strictly less than `δ`. -/
theorem wired_box_testball_density {d : ℕ} (hd : 0 < d) {p q η δ : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hq : 1 ≤ q)
    (hη : 0 < η) (hδ : 0 < δ) :
    ∃ n₀ : ℕ, 40 ≤ n₀ ∧
      ∀ (n N_ext : ℕ), n₀ ≤ n → 2 * n ≤ N_ext →
        (regionGraph (Box d N_ext)).fkEventProb (wiredPartition (Box d N_ext)) p q
          (fun ω => ∃ (c : Site d) (r : ℕ), isTestBall n c r ∧
            ((translateRegion c (Box d r)).filter (fun x => armToBdy N_ext x ω)).card <
            (theta d p q - η) * ((translateRegion c (Box d r)).card : ℝ)) < δ := by
  classical
  have hq0 : 0 < q := lt_of_lt_of_le one_pos hq
  -- Choose grid fineness `K_side` so `(1 - 40 / K_side)^d ≥ 1 - η / 2`.
  let η' : ℝ := min η 1 / 2
  have hη'_pos : 0 < η' := by dsimp only [η']; positivity
  have hη'_le_half : η' ≤ η / 2 := by dsimp only [η']; linarith [min_le_left η 1]
  have hη'_le1 : η' ≤ 1 / 2 := by dsimp only [η']; linarith [min_le_right η 1]
  -- By Bernoulli's inequality: `(1 - t)^d ≥ 1 - d * t` for `0 ≤ t ≤ 1`.
  let K_side : ℕ := max 80 (Nat.ceil (40 * (d : ℝ) / η') + 1)
  have hK80 : 80 ≤ K_side := le_max_left _ _
  have hK_pos : (0 : ℝ) < (K_side : ℝ) := by exact_mod_cast (show 0 < K_side by omega)
  have hfrac_le : 40 * (d : ℝ) / (K_side : ℝ) ≤ η' := by
    rw [div_le_iff₀ hK_pos]
    have h1 : 40 * (d : ℝ) / η' ≤ (K_side : ℝ) := (Nat.le_ceil _).trans (by
      exact_mod_cast (show Nat.ceil (40 * (d : ℝ) / η') ≤ K_side by
        have := le_max_right 80 (Nat.ceil (40 * (d : ℝ) / η') + 1); omega))
    exact (div_le_iff₀ hη'_pos).mp h1 |>.trans_eq (mul_comm _ _)
  let N_cubes : ℕ := (4 * K_side + 5) ^ d
  have hNc_pos : (0 : ℝ) < (N_cubes : ℝ) := by positivity
  let δ' : ℝ := δ / (N_cubes : ℝ)
  have hδ'_pos : 0 < δ' := by positivity
  obtain ⟨M, hM_err⟩ := exists_M_wiredArmProb_sq_close (d := d) hp0.le hp1.le hq
    (show 0 < η' ^ 2 * δ' / 2 by positivity)
  let s₀ : ℕ := max (M + 1) (Nat.ceil (((4 * M + 1 : ℝ) ^ d / (η' ^ 2 * δ' / 2)) ^ (1 / (d : ℝ))) + 1)
  let n₀ : ℕ := max (max 40 M) (2 * K_side * s₀)
  refine ⟨n₀, (le_max_left 40 M).trans (le_max_left _ _), fun n N_ext hn hNext => ?_⟩
  let s : ℕ := n / K_side
  have hs_ge_s₀ : s₀ ≤ s := by
    have : 2 * K_side * s₀ ≤ n := (le_max_right _ _).trans hn
    exact Nat.le_div_iff_mul_le (show 0 < K_side by omega) |>.mpr (by nlinarith)
  have hs_pos : 1 ≤ s := by
    have : M + 1 ≤ s₀ := le_max_left _ _
    omega
  have hM_le_n : M ≤ n := (le_max_right 40 M).trans ((le_max_left _ _).trans hn)
  have hs_le_nK : (s : ℝ) ≤ (n : ℝ) / (K_side : ℝ) :=
    (le_div_iff₀ hK_pos).mpr (by exact_mod_cast Nat.div_mul_le_self n K_side)
  -- Cubes indexed by `k ∈ B_{2 * K_side + 2}` contained in `B_n`.
  let allK : Finset (Site d) := Box d (2 * K_side + 2)
  let goodK : Finset (Site d) := allK.filter (fun k => gridCube s k ⊆ Box d n)
  have hcard_goodK : (goodK.card : ℝ) ≤ (N_cubes : ℝ) := by
    have h1 : goodK.card ≤ allK.card := Finset.card_filter_le _ _
    have h2 : allK.card = (2 * (2 * K_side + 2) + 1) ^ d := card_Box d (2 * K_side + 2)
    have h3 : 2 * (2 * K_side + 2) + 1 = 4 * K_side + 5 := by omega
    exact_mod_cast (h1.trans (le_of_eq (h2.trans (by rw [h3]))))
  -- Cube volume satisfies `(4M + 1)^d / s^d < η'^2 * δ' / 2`.
  have hQ_err_s : ((4 * M + 1 : ℝ) ^ d) / ((s ^ d : ℕ) : ℝ) < η' ^ 2 * δ' / 2 := by
    have hs_gt : ((4 * M + 1 : ℝ) ^ d / (η' ^ 2 * δ' / 2)) ^ (1 / (d : ℝ)) < (s : ℝ) := by
      have hceil : Nat.ceil (((4 * M + 1 : ℝ) ^ d / (η' ^ 2 * δ' / 2)) ^ (1 / (d : ℝ))) + 1 ≤ s :=
        (le_max_right _ _).trans hs_ge_s₀
      have h1 := Nat.le_ceil (((4 * M + 1 : ℝ) ^ d / (η' ^ 2 * δ' / 2)) ^ (1 / (d : ℝ)))
      have h2 : (Nat.ceil (((4 * M + 1 : ℝ) ^ d / (η' ^ 2 * δ' / 2)) ^ (1 / (d : ℝ))) : ℝ) + 1 ≤ (s : ℝ) := by
        exact_mod_cast hceil
      linarith
    have hd_pos_r : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
    have hpow : (4 * M + 1 : ℝ) ^ d / (η' ^ 2 * δ' / 2) < (s : ℝ) ^ d := by
      calc (4 * M + 1 : ℝ) ^ d / (η' ^ 2 * δ' / 2)
          = (((4 * M + 1 : ℝ) ^ d / (η' ^ 2 * δ' / 2)) ^ (1 / (d : ℝ))) ^ (d : ℝ) := by
              rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hd_pos_r.ne', Real.rpow_one]
        _ < (s : ℝ) ^ (d : ℝ) := Real.rpow_lt_rpow (by positivity) hs_gt hd_pos_r
        _ = (s : ℝ) ^ d := Real.rpow_natCast (s : ℝ) d
    push_cast
    rw [div_lt_iff₀ (by positivity)]
    have := (div_lt_iff₀ (by positivity : (0 : ℝ) < η' ^ 2 * δ' / 2)).mp hpow
    linarith
  -- Apply `wired_box_density_chebyshev` to each `k ∈ goodK`.
  let badK (k : Site d) (ω : Config {e : LatticeEdge d // e ∈ inducedEdges (Box d N_ext)}) : Prop :=
    ((gridCube s k).filter (fun x => armToBdy N_ext x ω)).card <
    (theta d p q - η') * ((gridCube s k).card : ℝ)
  have hbad_k : ∀ k ∈ goodK,
      (regionGraph (Box d N_ext)).fkEventProb (wiredPartition (Box d N_ext)) p q (badK k) < δ' := by
    intro k hk
    have hsub_n : gridCube s k ⊆ Box d n := (Finset.mem_filter.mp hk).2
    have hne : (gridCube s k).Nonempty := Finset.card_pos.mp (by rw [card_gridCube]; exact pow_pos (by omega) d)
    have hin : ∀ x ∈ gridCube s k, translateRegion x (Box d M) ⊆ Box d N_ext := fun x hx z hz => by
      rw [mem_Box_iff]; intro j
      have h1 := mem_Box_iff.mp (hsub_n hx) j
      have h2 := mem_Box_iff.mp (mem_translateRegion_iff.mp hz) j
      simp only [Pi.sub_apply] at h2
      constructor <;> omega
    have hcheb := wired_box_density_chebyshev hd hp0 hp1 hq hη'_pos hδ'_pos (gridCube s k) hne hin hM_err
      (by rw [card_gridCube]; exact hQ_err_s)
    refine lt_of_le_of_lt (le_of_eq ?_) hcheb
    unfold fkEventProb; refine Finset.sum_congr rfl fun ω _ => ?_
    have hsum_eq : (∑ x ∈ gridCube s k, @ite ℝ (armToBdy N_ext x ω) (Classical.propDecidable _) 1 0) =
        (((gridCube s k).filter (fun x => armToBdy N_ext x ω)).card : ℝ) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hiff : badK k ω ↔
        (∑ x ∈ gridCube s k, @ite ℝ (armToBdy N_ext x ω) (Classical.propDecidable _) 1 0) <
        (theta d p q - η') * ((gridCube s k).card : ℝ) := by
      dsimp only [badK]; rw [hsum_eq]
    dsimp only; by_cases h1 : badK k ω
    · have h2 := hiff.mp h1
      rw [ite_eq_left h1]
      symm
      exact ite_eq_left (by
        have heq_sum : (∑ x ∈ gridCube s k,
          @ite ℝ (∃ (hx : x ∈ Box d N_ext), ∃ y, y.1 ∈ innerBoundary (Box d N_ext) ∧
            (regionGraph (Box d N_ext)).connRel freePartition ω ⟨x, hx⟩ y) (Classical.propDecidable _) 1 0) =
          (∑ x ∈ gridCube s k, @ite ℝ (armToBdy N_ext x ω) (Classical.propDecidable _) 1 0) :=
          Finset.sum_congr rfl fun _ _ => rfl
        rwa [heq_sum])
    · have h2 : ¬ ((∑ x ∈ gridCube s k, @ite ℝ (armToBdy N_ext x ω) (Classical.propDecidable _) 1 0) <
        (theta d p q - η') * ((gridCube s k).card : ℝ)) := mt hiff.mpr h1
      rw [ite_eq_right h1]
      symm
      exact ite_eq_right (by
        have heq_sum : (∑ x ∈ gridCube s k,
          @ite ℝ (∃ (hx : x ∈ Box d N_ext), ∃ y, y.1 ∈ innerBoundary (Box d N_ext) ∧
            (regionGraph (Box d N_ext)).connRel freePartition ω ⟨x, hx⟩ y) (Classical.propDecidable _) 1 0) =
          (∑ x ∈ gridCube s k, @ite ℝ (armToBdy N_ext x ω) (Classical.propDecidable _) 1 0) :=
          Finset.sum_congr rfl fun _ _ => rfl
        rwa [heq_sum])
  -- Show that if NO `k ∈ goodK` is bad, then EVERY test ball has density `≥ θ - η`.
  have hcov : ∀ ω, (∃ (c : Site d) (r : ℕ), isTestBall n c r ∧
        (((translateRegion c (Box d r)).filter (fun x => armToBdy N_ext x ω)).card : ℝ) <
        (theta d p q - η) * ((translateRegion c (Box d r)).card : ℝ)) →
      ∃ k ∈ goodK, badK k ω := by
    rintro ω ⟨c, r, htb, hfail⟩
    by_contra hnone; push Not at hnone
    have hr_lo : (n : ℝ) / 20 ≤ (r : ℝ) := htb.1
    have hs_le_r : s ≤ r := by
      have hdiv_le : (n : ℝ) / (K_side : ℝ) ≤ (n : ℝ) / 20 :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg n) (by norm_num) (by exact_mod_cast (show 20 ≤ K_side by omega))
      exact_mod_cast (show (s : ℝ) ≤ (r : ℝ) by linarith [hs_le_nK, hr_lo, hdiv_le])
    -- All grid cubes completely contained in `c + B_r`.
    let insideK : Finset (Site d) := goodK.filter (fun k => gridCube s k ⊆ translateRegion c (Box d r))
    -- Every point in `c + B_{r - s}` belongs to some `k ∈ insideK`.
    have hcover_inner : translateRegion c (Box d (r - s)) ⊆ insideK.biUnion (fun k => gridCube s k) := by
      intro x hx
      let k : Site d := fun j => x j / (s : ℤ)
      have hxk : x ∈ gridCube s k := by
        rw [mem_gridCube_iff]; intro j
        have hs0_z : (0 : ℤ) < (s : ℤ) := by exact_mod_cast (show 0 < s by omega)
        have hdm := Int.emod_add_mul_ediv (x j) (s : ℤ)
        have hnn := Int.emod_nonneg (x j) hs0_z.ne'
        have hlt := Int.emod_lt_of_pos (x j) hs0_z
        dsimp only [k]; constructor <;> nlinarith
      have hsub_ball : gridCube s k ⊆ translateRegion c (Box d r) := by
        intro y hy
        rw [mem_translateRegion_iff, mem_Box_iff] at hx ⊢
        intro j
        have h1 := hx j
        have h2 := mem_gridCube_iff.mp hxk j
        have h3 := mem_gridCube_iff.mp hy j
        have hdist : -(s : ℤ) ≤ y j - x j ∧ y j - x j ≤ (s : ℤ) := by
          constructor <;> linarith
        simp only [Pi.sub_apply] at h1 ⊢
        constructor <;> omega
      have hsub_n : gridCube s k ⊆ Box d n := fun y hy =>
        Box_subset_Box_lat (by omega : (9 * n) / 10 ≤ n) (htb.2.2 (hsub_ball hy))
      have hk_all : k ∈ allK := by
        rw [mem_Box_iff]; intro j
        have h1 := mem_Box_iff.mp (hsub_n hxk) j
        have h2 := mem_gridCube_iff.mp hxk j
        have hs_lb : (n : ℝ) / (2 * (K_side : ℝ)) ≤ (s : ℝ) := by
          have hdiv := Nat.div_add_mod n K_side
          have hmod := Nat.mod_lt n (show 0 < K_side by omega)
          have hnr_nat : n < (s + 1) * K_side := by
            dsimp only [s]; nlinarith
          have hnr : (n : ℝ) < ((s : ℝ) + 1) * (K_side : ℝ) := by exact_mod_cast hnr_nat
          have hs2 : (2 : ℝ) ≤ (s : ℝ) := by
            have hs0_ge1 : 1 ≤ s₀ := by
              have : M + 1 ≤ s₀ := le_max_left _ _; omega
            have hns : 2 * K_side ≤ n := by
              have h1 : 2 * K_side * s₀ ≤ n := (le_max_right _ _).trans hn
              calc 2 * K_side = 2 * K_side * 1 := (mul_one _).symm
                _ ≤ 2 * K_side * s₀ := Nat.mul_le_mul_left _ hs0_ge1
                _ ≤ n := h1
            have : 2 ≤ n / K_side := (Nat.le_div_iff_mul_le (by omega)).mpr hns
            exact_mod_cast this
          rw [div_le_iff₀ (by positivity)]
          nlinarith
        have hks : (k j : ℝ) * (s : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : k j * (s : ℤ) ≤ (n : ℤ))
        have hks' : -(n : ℝ) ≤ ((k j : ℝ) + 1) * (s : ℝ) := by exact_mod_cast (by omega : -(n : ℤ) ≤ (k j + 1) * (s : ℤ))
        have hk_ub : (k j : ℝ) ≤ 2 * (K_side : ℝ) := by
          have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
          have hfrac_pos : (0 : ℝ) < (n : ℝ) / (2 * (K_side : ℝ)) := by positivity
          have hmul_le : (k j : ℝ) * ((n : ℝ) / (2 * (K_side : ℝ))) ≤ (n : ℝ) := by
            by_cases hkn : (k j : ℝ) ≥ 0
            · exact (mul_le_mul_of_nonneg_left hs_lb hkn).trans hks
            · exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hkn) hfrac_pos.le).trans hn_pos.le
          have h := mul_le_mul_of_nonneg_right hmul_le (show 0 ≤ 2 * (K_side : ℝ) / (n : ℝ) by positivity)
          have hc1 : (k j : ℝ) * ((n : ℝ) / (2 * (K_side : ℝ))) * (2 * (K_side : ℝ) / (n : ℝ)) = (k j : ℝ) := by
            field_simp [hK_pos.ne', hn_pos.ne']
          have hc2 : (n : ℝ) * (2 * (K_side : ℝ) / (n : ℝ)) = 2 * (K_side : ℝ) := by
            field_simp [hn_pos.ne']
          linarith
        have hk_lb : -(2 * (K_side : ℝ)) - 1 ≤ (k j : ℝ) := by
          have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
          have hfrac_pos : (0 : ℝ) < (n : ℝ) / (2 * (K_side : ℝ)) := by positivity
          have hmul_ge : -(n : ℝ) ≤ ((k j : ℝ) + 1) * ((n : ℝ) / (2 * (K_side : ℝ))) := by
            by_cases hkn : (k j : ℝ) + 1 ≥ 0
            · linarith [mul_nonneg hkn hfrac_pos.le]
            · linarith [mul_le_mul_of_nonpos_left hs_lb (le_of_not_ge hkn)]
          have h := mul_le_mul_of_nonneg_right hmul_ge (show 0 ≤ 2 * (K_side : ℝ) / (n : ℝ) by positivity)
          have hc1 : ((k j : ℝ) + 1) * ((n : ℝ) / (2 * (K_side : ℝ))) * (2 * (K_side : ℝ) / (n : ℝ)) = (k j : ℝ) + 1 := by
            field_simp [hK_pos.ne', hn_pos.ne']
          have hc2 : -(n : ℝ) * (2 * (K_side : ℝ) / (n : ℝ)) = -(2 * (K_side : ℝ)) := by
            field_simp [hn_pos.ne']
          linarith
        have hk_u_z : k j ≤ ((2 * K_side + 2 : ℕ) : ℤ) := by
          exact_mod_cast (show (k j : ℝ) ≤ ((2 * K_side + 2 : ℕ) : ℝ) by push_cast; linarith)
        have hk_l_z : -((2 * K_side + 2 : ℕ) : ℤ) ≤ k j := by
          exact_mod_cast (show -((2 * K_side + 2 : ℕ) : ℝ) ≤ (k j : ℝ) by push_cast; linarith)
        exact ⟨hk_l_z, hk_u_z⟩
      exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hk_all, hsub_n⟩, hsub_ball⟩, hxk⟩
    -- Disjoint union count lower bound.
    have hdisj : Set.PairwiseDisjoint (↑insideK : Set (Site d)) (fun k => gridCube s k) :=
      fun _ _ _ _ hne => gridCube_disjoint hne
    have hvol_ratio : (1 - η') * ((translateRegion c (Box d r)).card : ℝ) ≤
        ((translateRegion c (Box d (r - s))).card : ℝ) := by
      have hcard_r : ((translateRegion c (Box d r)).card : ℝ) = (2 * (r : ℝ) + 1) ^ d := by
        rw [card_translateRegion', card_Box]; push_cast; ring
      have hcard_rs : ((translateRegion c (Box d (r - s))).card : ℝ) = (2 * ((r : ℝ) - (s : ℝ)) + 1) ^ d := by
        rw [card_translateRegion', card_Box]; push_cast; rw [Nat.cast_sub hs_le_r]
      rw [hcard_r, hcard_rs]
      have ht_nn : 0 ≤ 2 * (s : ℝ) / (2 * (r : ℝ) + 1) := by positivity
      have ht_le : 2 * (s : ℝ) / (2 * (r : ℝ) + 1) ≤ 40 / (K_side : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) hK_pos]
        have h1 : (s : ℝ) * (K_side : ℝ) ≤ (n : ℝ) := (le_div_iff₀ hK_pos).mp hs_le_nK
        nlinarith [hr_lo]
      have hbern : 1 - (d : ℝ) * (2 * (s : ℝ) / (2 * (r : ℝ) + 1)) ≤
          (1 - 2 * (s : ℝ) / (2 * (r : ℝ) + 1)) ^ d := by
        have hle1 : 2 * (s : ℝ) / (2 * (r : ℝ) + 1) ≤ 1 := by
          rw [div_le_one (by positivity)]; exact_mod_cast (by omega : 2 * s ≤ 2 * r + 1)
        have h := one_add_mul_le_pow (show (-2 : ℝ) ≤ -(2 * (s : ℝ) / (2 * (r : ℝ) + 1)) by linarith) d
        simpa [sub_eq_add_neg, mul_comm] using h
      have h1_sub : 1 - η' ≤ (1 - 2 * (s : ℝ) / (2 * (r : ℝ) + 1)) ^ d := by
        have : (d : ℝ) * (2 * (s : ℝ) / (2 * (r : ℝ) + 1)) ≤ η' := by
          calc (d : ℝ) * (2 * (s : ℝ) / (2 * (r : ℝ) + 1))
              ≤ (d : ℝ) * (40 / (K_side : ℝ)) := mul_le_mul_of_nonneg_left ht_le (Nat.cast_nonneg d)
            _ = 40 * (d : ℝ) / (K_side : ℝ) := by ring
            _ ≤ η' := hfrac_le
        linarith [hbern]
      calc (1 - η') * (2 * (r : ℝ) + 1) ^ d
          ≤ (1 - 2 * (s : ℝ) / (2 * (r : ℝ) + 1)) ^ d * (2 * (r : ℝ) + 1) ^ d :=
            mul_le_mul_of_nonneg_right h1_sub (by positivity)
        _ = ((1 - 2 * (s : ℝ) / (2 * (r : ℝ) + 1)) * (2 * (r : ℝ) + 1)) ^ d := (mul_pow _ _ d).symm
        _ = (2 * ((r : ℝ) - (s : ℝ)) + 1) ^ d := by
            congr 1; field_simp [show (2 * (r : ℝ) + 1) ≠ 0 by positivity]; ring
    by_cases hpos : 0 ≤ theta d p q - η'
    · have hcnt_lb : (theta d p q - η') * ((translateRegion c (Box d (r - s))).card : ℝ) ≤
          (((translateRegion c (Box d r)).filter (fun x => armToBdy N_ext x ω)).card : ℝ) := by
        have hsum_ge : ∑ k ∈ insideK, (theta d p q - η') * ((gridCube s k).card : ℝ) ≤
            ∑ k ∈ insideK, (((gridCube s k).filter (fun x => armToBdy N_ext x ω)).card : ℝ) :=
          Finset.sum_le_sum fun k hk => by
            have hg := hnone k (Finset.mem_filter.mp hk).1
            dsimp only [badK] at hg; linarith
        have hsum_vol : ((translateRegion c (Box d (r - s))).card : ℝ) ≤
            ∑ k ∈ insideK, ((gridCube s k).card : ℝ) := by
          have h1 : (translateRegion c (Box d (r - s))).card ≤ (insideK.biUnion fun k => gridCube s k).card :=
            Finset.card_le_card hcover_inner
          rw [Finset.card_biUnion hdisj] at h1
          exact_mod_cast h1
        have hsum_arm : ∑ k ∈ insideK, ((gridCube s k).filter (fun x => armToBdy N_ext x ω)).card ≤
            ((translateRegion c (Box d r)).filter (fun x => armToBdy N_ext x ω)).card := by
          have hdisj' : Set.PairwiseDisjoint (↑insideK : Set (Site d))
              (fun k => (gridCube s k).filter (fun x => armToBdy N_ext x ω)) :=
            fun _ h1 _ h2 hne => (hdisj h1 h2 hne).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
          rw [← Finset.card_biUnion hdisj']
          refine Finset.card_le_card fun x hx => ?_
          rcases Finset.mem_biUnion.mp hx with ⟨k, hk, hxk⟩
          rcases Finset.mem_filter.mp hxk with ⟨hxc, hxa⟩
          exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hk).2 hxc, hxa⟩
        calc (theta d p q - η') * ((translateRegion c (Box d (r - s))).card : ℝ)
            ≤ (theta d p q - η') * ∑ k ∈ insideK, ((gridCube s k).card : ℝ) :=
              mul_le_mul_of_nonneg_left hsum_vol hpos
          _ = ∑ k ∈ insideK, (theta d p q - η') * ((gridCube s k).card : ℝ) := Finset.mul_sum _ _ _
          _ ≤ ∑ k ∈ insideK, (((gridCube s k).filter (fun x => armToBdy N_ext x ω)).card : ℝ) := hsum_ge
          _ ≤ _ := by exact_mod_cast hsum_arm
      have hθ_le1 : theta d p q ≤ 1 :=
        (theta_le_wiredArmProb d 0 hp0.le hp1.le hq).trans (wiredArmProb_le_one d 0 hp0.le hp1.le hq)
      have h1 := mul_le_mul_of_nonneg_left hvol_ratio hpos
      have h2 : theta d p q - η ≤ (theta d p q - η') * (1 - η') := by
        have hθn := mul_le_mul_of_nonneg_right hθ_le1 hη'_pos.le
        have hsqn : 0 ≤ η' * η' := mul_self_nonneg η'
        have hexp : (theta d p q - η') * (1 - η') = theta d p q - η' - theta d p q * η' + η' * η' := by ring
        linarith [hη'_le_half, hθn, hsqn, hexp]
      have h3 := mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg (α := ℝ) ((translateRegion c (Box d r)).card))
      linarith
    · have hθ_neg : theta d p q - η < 0 := by linarith [hη'_le_half, hη]
      have hle0 : (theta d p q - η) * ((translateRegion c (Box d r)).card : ℝ) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hθ_neg.le (Nat.cast_nonneg _)
      linarith [hfail, Nat.cast_nonneg (α := ℝ) (((translateRegion c (Box d r)).filter (fun x => armToBdy N_ext x ω)).card)]
  -- Combine via union bound over `goodK`.
  have hunion := fkEventProb_finset_union_le (regionGraph (Box d N_ext)) (wiredPartition (Box d N_ext))
    hp0.le hp1.le hq0 goodK badK
  have hle_u : (regionGraph (Box d N_ext)).fkEventProb (wiredPartition (Box d N_ext)) p q
      (fun ω => ∃ (c : Site d) (r : ℕ), isTestBall n c r ∧
        (((translateRegion c (Box d r)).filter (fun x => armToBdy N_ext x ω)).card : ℝ) <
        (theta d p q - η) * ((translateRegion c (Box d r)).card : ℝ)) ≤
      (regionGraph (Box d N_ext)).fkEventProb (wiredPartition (Box d N_ext)) p q
        (fun ω => ∃ k ∈ goodK, badK k ω) := by
    unfold fkEventProb; refine Finset.sum_le_sum fun ω _ => ?_
    have hnn := (regionGraph (Box d N_ext)).fkProb_nonneg (wiredPartition (Box d N_ext)) hp0.le hp1.le hq0 ω
    by_cases h1 : ∃ (c : Site d) (r : ℕ), isTestBall n c r ∧
        (((translateRegion c (Box d r)).filter (fun x => armToBdy N_ext x ω)).card : ℝ) <
        (theta d p q - η) * ((translateRegion c (Box d r)).card : ℝ)
    · rw [ite_eq_left h1, ite_eq_left (hcov ω h1)]
    · rw [ite_eq_right h1]; split_ifs <;> linarith
  have hsum_lt : ∑ k ∈ goodK, (regionGraph (Box d N_ext)).fkEventProb (wiredPartition (Box d N_ext)) p q (badK k) < δ := by
    by_cases hemp : goodK = ∅
    · rw [hemp, Finset.sum_empty]; exact hδ
    · have hne : goodK.Nonempty := Finset.ne_empty_iff_nonempty.mp hemp
      calc ∑ k ∈ goodK, (regionGraph (Box d N_ext)).fkEventProb (wiredPartition (Box d N_ext)) p q (badK k)
          < ∑ _k ∈ goodK, δ' := Finset.sum_lt_sum_of_nonempty hne hbad_k
        _ = (goodK.card : ℝ) * δ' := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (N_cubes : ℝ) * δ' := mul_le_mul_of_nonneg_right hcard_goodK hδ'_pos.le
        _ = δ := by dsimp only [δ']; field_simp [hNc_pos.ne']
  exact lt_of_le_of_lt (hle_u.trans hunion) hsum_lt

/-! ### 2. §4 Case 1 Seed Event (`\eqref{seed}`) -/

/-- Combinatorial pigeonhole bound: if a finite set `I` is partitioned by an equivalence relation `R`
and the number of ordered `R`-inequivalent pairs in `I × I` is `≤ D`, then some `R`-class in `I`
has size `m_max` satisfying `|I| * (|I| - m_max) ≤ D`. -/
private lemma exists_large_class_of_few_disconn {α : Type*} [DecidableEq α]
    (I : Finset α) (hI : I.Nonempty) (R : α → α → Prop) [DecidableRel R]
    (_hrefl : ∀ a, R a a) (_hsym : ∀ a b, R a b → R b a) (_htrans : ∀ a b c, R a b → R b c → R a c)
    (D : ℕ) (hD : ((I.product I).filter (fun p => ¬ R p.1 p.2)).card ≤ D) :
    ∃ r ∈ I, I.card * (I.card - (I.filter (fun x => R r x)).card) ≤ D := by
  let cls (a : α) : Finset α := I.filter (fun x => R a x)
  obtain ⟨r, hr, hmax⟩ := Finset.exists_max_image I (fun a => (cls a).card) hI
  refine ⟨r, hr, ?_⟩
  have hrow : ∀ a ∈ I, I.card - (cls r).card ≤ (I.filter (fun y => ¬ R a y)).card := fun a ha => by
    have hsplit : (cls a).card + (I.filter (fun y => ¬ R a y)).card = I.card :=
      Finset.card_filter_add_card_filter_not (fun y => R a y)
    have hle := hmax a ha
    omega
  have hsum : ∑ a ∈ I, (I.filter (fun y => ¬ R a y)).card =
      ((I.product I).filter (fun p => ¬ R p.1 p.2)).card := by
    have h1 : ∀ a ∈ I, (I.filter (fun y => ¬ R a y)).card =
        ∑ y ∈ I, if ¬ R a y then 1 else 0 := fun a _ => by
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
    rw [Finset.sum_congr rfl h1]
    rw [← Finset.sum_product']
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
    rfl
  calc I.card * (I.card - (cls r).card)
      = ∑ _a ∈ I, (I.card - (cls r).card) := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ ∑ a ∈ I, (I.filter (fun y => ¬ R a y)).card := Finset.sum_le_sum hrow
    _ = ((I.product I).filter (fun p => ¬ R p.1 p.2)).card := hsum
    _ ≤ D := hD

/-- **§4 Case 1 Seed Event**: given parameters `(p', a, b, b_err, h, c_link, T₀)` from
`lemma_links` and any `ε > 0`, there exists `T₁ ≥ T₀` such that whenever `T ≥ T₁` and
`10000 * T ≤ rScale d a (θ(p_m)/4) p_0 q T * T^b`, setting `n = 1000 * T` gives
`φ^1_{B_{N_ext}, p', q}(seedEvent n (9/10) (θ(p'))) ≥ 1 - ε` uniformly in `N_ext ≥ 2 * n`. -/
theorem case1_seed {d : ℕ} (hd : 0 < d) {q p_m p_0 p' a b b_err h c_link ε : ℝ} {T₀ : ℕ}
    (hq : 1 ≤ q) (hθp'_pos : 0 < theta d p' q)
    (hp'_pos : 0 < p') (hp'_lt1 : p' < 1)
    (hberr_pos : 0 < b_err) (hε_pos : 0 < ε)
    (hlinks : ∀ (T : ℕ), T₀ ≤ T →
      let r : ℕ := rScale d a (theta d p_m q / 4) p_0 q T
      let M : ℕ := ⌊(T : ℝ) ^ h⌋₊
      M ≤ T ∧
      ∀ (x y : Site d),
        (∀ j : Fin d, ((y j - x j).natAbs : ℝ) ≤ (r : ℝ) * (T : ℝ) ^ b) →
        ∀ {Λ_in Λ : Finset (Site d)} (hin : Λ_in ⊆ Λ)
          (hbuf : ∀ z : Site d, inBBox x y z → translateRegion z (Box d (40 * T)) ⊆ Λ_in)
          (hM_le : M ≤ T),
          let hMx : translateRegion x (Box d M) ⊆ Λ :=
            (translateBox_sub_translateBox (fun _ => by simp; omega)).trans ((hbuf x (inBBox_self_left x y)).trans hin)
          let hMy : translateRegion y (Box d M) ⊆ Λ :=
            (translateBox_sub_translateBox (fun _ => by simp; omega)).trans ((hbuf y (inBBox_self_right x y)).trans hin)
          let connIn (ω : Config {e : LatticeEdge d // e ∈ inducedEdges Λ}) : Prop :=
            ∃ (hx : x ∈ Λ_in) (hy : y ∈ Λ_in),
              (regionGraph Λ_in).connRel freePartition (resRegionCfg hin ω) ⟨x, hx⟩ ⟨y, hy⟩
          (c_link ≤ (regionGraph Λ).fkEventProb freePartition p' q connIn ∨ True) ∧
          (∀ (ξ : Setoid {w : Site d // w ∈ Λ}),
            (∀ z : Site d, inBBox x y z →
              ∀ u v : {w : Site d // w ∈ Λ}, ξ.r u v →
                u = v ∨
                (u.1 ∉ translateRegion z (Box d (2 * T)) ∧ v.1 ∉ translateRegion z (Box d (2 * T)))) →
            (regionGraph Λ).fkEventProb ξ p' q
              (fun ω => hasArmAt x x M hMx ω ∧ hasArmAt y y M hMy ω ∧ ¬ connIn ω) ≤
            (T : ℝ) ^ (-b_err))) :
    ∃ T₁ : ℕ, T₀ ≤ T₁ ∧
      ∀ (T N_ext : ℕ), T₁ ≤ T →
        10000 * (T : ℝ) ≤ (rScale d a (theta d p_m q / 4) p_0 q T : ℝ) * (T : ℝ) ^ b →
        ∀ (hNext : 2 * (1000 * T) ≤ N_ext),
        1 - ε ≤ (regionGraph (Box d N_ext)).fkEventProb (wiredPartition (Box d N_ext)) p' q
          (seedEvent (1000 * T) (9 / 10) (theta d p' q) (Box_subset_Box_lat (by omega))) := by
  classical
  have hq0 : 0 < q := lt_of_lt_of_le one_pos hq
  let θ := theta d p' q
  have hθ_pos : 0 < θ := hθp'_pos
  obtain ⟨n_dens, hn_dens40, hdens⟩ :=
    wired_box_testball_density hd hp'_pos hp'_lt1 hq (show 0 < 0.05 * θ by positivity) (show 0 < ε / 2 by positivity)
  -- Choose `T₁` large enough for density and Markov disconnected-pair bound.
  let C_mk : ℝ := (2 / ε) * (25 : ℝ) ^ (2 * d) / (0.95 * θ)
  have hCmk_pos : 0 < C_mk := by positivity
  let T_mk : ℕ := Nat.ceil ((C_mk / (0.05 * θ)) ^ (1 / b_err)) + 1
  let T₁ : ℕ := max (max T₀ n_dens) (max T_mk 16)
  refine ⟨T₁, (le_max_left _ _).trans (le_max_left _ _), fun T N_ext hT hbig hNext => ?_⟩
  let n : ℕ := 1000 * T
  let B : Finset (Site d) := Box d ((9 * n) / 10)
  have hT_0 : T₀ ≤ T := ((le_max_left _ _).trans (le_max_left _ _)).trans hT
  have hT_d : n_dens ≤ n := by
    have : n_dens ≤ T := ((le_max_right _ _).trans (le_max_left _ _)).trans hT
    dsimp only [n]; omega
  have hT_mk : T_mk ≤ T := ((le_max_left _ _).trans (le_max_right _ _)).trans hT
  have hT16 : 16 ≤ T := ((le_max_right _ _).trans (le_max_right _ _)).trans hT
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (show 0 < T by omega)
  have hn_eq : (9 * n) / 10 = 900 * T := by dsimp only [n]; omega
  have hin : Box d n ⊆ Box d N_ext := Box_subset_Box_lat (by omega)
  obtain ⟨hM_le, hlk⟩ := hlinks T hT_0
  let M : ℕ := ⌊(T : ℝ) ^ h⌋₊
  let connIn (x y : Site d) (ω : Config {e : LatticeEdge d // e ∈ inducedEdges (Box d N_ext)}) : Prop :=
    ∃ (hx : x ∈ Box d n) (hy : y ∈ Box d n),
      (regionGraph (Box d n)).connRel freePartition (resRegionCfg hin ω) ⟨x, hx⟩ ⟨y, hy⟩
  let discPair (p : Site d × Site d) (ω : Config {e : LatticeEdge d // e ∈ inducedEdges (Box d N_ext)}) : Prop :=
    armToBdy N_ext p.1 ω ∧ armToBdy N_ext p.2 ω ∧ ¬ connIn p.1 p.2 ω
  -- Every pair `(x, y) ∈ B × B` has `P(discPair (x, y)) ≤ T^(-b_err)`.
  have hpair_bd : ∀ p ∈ B.product B,
      (regionGraph (Box d N_ext)).fkEventProb (wiredPartition (Box d N_ext)) p' q (discPair p) ≤
      (T : ℝ) ^ (-b_err) := by
    intro p hp
    rcases Finset.mem_product.mp hp with ⟨hx, hy⟩
    have hdist : ∀ j : Fin d, ((p.2 j - p.1 j).natAbs : ℝ) ≤ (rScale d a (theta d p_m q / 4) p_0 q T : ℝ) * (T : ℝ) ^ b := by
      intro j
      have h1 := mem_Box_iff.mp hx j; have h2 := mem_Box_iff.mp hy j
      have hnat : (p.2 j - p.1 j).natAbs ≤ 10000 * T := by omega
      exact (by exact_mod_cast hnat : _ ≤ 10000 * (T : ℝ)).trans hbig
    have hbuf : ∀ z : Site d, inBBox p.1 p.2 z → translateRegion z (Box d (40 * T)) ⊆ Box d n := by
      intro z hz w hw
      rw [mem_Box_iff]; intro j
      have hzb := mem_Box_iff.mp (inBBox_mem_Box hx hy hz) j
      have hwb := mem_Box_iff.mp (mem_translateRegion_iff.mp hw) j
      simp only [Pi.sub_apply] at hwb
      dsimp only [n]; rw [hn_eq] at hzb; constructor <;> omega
    have hξ_avoid : ∀ z : Site d, inBBox p.1 p.2 z →
        ∀ u v : {w : Site d // w ∈ Box d N_ext}, (wiredPartition (Box d N_ext)).r u v →
          u = v ∨
          (u.1 ∉ translateRegion z (Box d (2 * T)) ∧ v.1 ∉ translateRegion z (Box d (2 * T))) := by
      intro z hz u v hr
      rcases hr with rfl | ⟨hu, hv⟩
      · exact Or.inl rfl
      · right
        have hnot : ∀ w : Site d, w ∈ innerBoundary (Box d N_ext) → w ∉ translateRegion z (Box d (2 * T)) := by
          intro w hwb hwm
          have hzb := mem_Box_iff.mp (inBBox_mem_Box hx hy hz)
          have hwm' := mem_Box_iff.mp (mem_translateRegion_iff.mp hwm)
          rw [mem_innerBoundary_Box_iff] at hwb
          obtain ⟨_, j, hj | hj⟩ := hwb
          · have h1 := hzb j; have h2 := hwm' j; simp only [Pi.sub_apply] at h2; omega
          · have h1 := hzb j; have h2 := hwm' j; simp only [Pi.sub_apply] at h2; omega
        exact ⟨hnot u.1 hu, hnot v.1 hv⟩
    have h2 := (hlk p.1 p.2 hdist hin hbuf hM_le).2 (wiredPartition (Box d N_ext)) hξ_avoid
    refine le_trans ?_ h2
    unfold fkEventProb; refine Finset.sum_le_sum fun ω _ => ?_
    have hMx : translateRegion p.1 (Box d M) ⊆ Box d N_ext :=
      (translateBox_sub_translateBox (fun _ => by simp; omega)).trans ((hbuf p.1 (inBBox_self_left p.1 p.2)).trans hin)
    have hMy : translateRegion p.2 (Box d M) ⊆ Box d N_ext :=
      (translateBox_sub_translateBox (fun _ => by simp; omega)).trans ((hbuf p.2 (inBBox_self_right p.1 p.2)).trans hin)
    dsimp only; by_cases h1 : discPair p ω
    · have h2' : hasArmAt p.1 p.1 M hMx ω ∧ hasArmAt p.2 p.2 M hMy ω ∧ ¬ connIn p.1 p.2 ω :=
        ⟨armToBdy_to_hasArmAt hMx ω h1.1, armToBdy_to_hasArmAt hMy ω h1.2.1, h1.2.2⟩
      rw [ite_eq_left h1, ite_eq_left h2']
    · rw [ite_eq_right h1]; split_ifs
      · exact (regionGraph (Box d N_ext)).fkProb_nonneg _ hp'_pos.le hp'_lt1.le hq0 ω
      · exact le_rfl
  -- Markov's inequality on total number of disconnected inf-like pairs in `B × B`.
  let μ : Config {e : LatticeEdge d // e ∈ inducedEdges (Box d N_ext)} → ℝ :=
    (regionGraph (Box d N_ext)).fkProb (wiredPartition (Box d N_ext)) p' q
  have hμ_nn : ∀ ω, 0 ≤ μ ω := fun ω =>
    (regionGraph (Box d N_ext)).fkProb_nonneg _ hp'_pos.le hp'_lt1.le hq0 ω
  let badPairs (ω : Config {e : LatticeEdge d // e ∈ inducedEdges (Box d N_ext)}) : Prop :=
    (2 / ε) * ((B.card : ℝ) ^ 2 * (T : ℝ) ^ (-b_err)) <
    (((B.product B).filter (fun p => discPair p ω)).card : ℝ)
  have hbadPairs_prob : (regionGraph (Box d N_ext)).fkEventProb (wiredPartition (Box d N_ext)) p' q badPairs ≤ ε / 2 := by
    let thr : ℝ := (2 / ε) * ((B.card : ℝ) ^ 2 * (T : ℝ) ^ (-b_err))
    let D_exp : ℝ := ∑ ω, μ ω * (((B.product B).filter (fun p => discPair p ω)).card : ℝ)
    have hD_le : D_exp ≤ (B.card : ℝ) ^ 2 * (T : ℝ) ^ (-b_err) := by
      have heq : D_exp = ∑ p ∈ B.product B,
          (regionGraph (Box d N_ext)).fkEventProb (wiredPartition (Box d N_ext)) p' q (discPair p) := by
        calc D_exp
            = ∑ ω, ∑ p ∈ B.product B, if discPair p ω then μ ω else 0 := by
              refine Finset.sum_congr rfl fun ω _ => ?_
              have hcnt : (((B.product B).filter (fun p => discPair p ω)).card : ℝ) =
                  ∑ p ∈ B.product B, if discPair p ω then (1 : ℝ) else 0 := by
                rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
              rw [hcnt, Finset.mul_sum]
              refine Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring
          _ = ∑ p ∈ B.product B, ∑ ω, if discPair p ω then μ ω else 0 := Finset.sum_comm
          _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by congr
      rw [heq]
      calc ∑ p ∈ B.product B, (regionGraph (Box d N_ext)).fkEventProb (wiredPartition (Box d N_ext)) p' q (discPair p)
          ≤ ∑ _p ∈ B.product B, (T : ℝ) ^ (-b_err) := Finset.sum_le_sum hpair_bd
        _ = ((B.product B).card : ℝ) * (T : ℝ) ^ (-b_err) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ = (B.card : ℝ) ^ 2 * (T : ℝ) ^ (-b_err) := by rw [Finset.product_eq_sprod, Finset.card_product]; push_cast; ring
    have hmk : thr * (regionGraph (Box d N_ext)).fkEventProb (wiredPartition (Box d N_ext)) p' q badPairs ≤ D_exp := by
      change thr * (∑ ω, if badPairs ω then μ ω else 0) ≤ D_exp
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun ω _ => ?_
      by_cases h1 : badPairs ω
      · rw [ite_eq_left h1, mul_comm]; exact mul_le_mul_of_nonneg_left h1.le (hμ_nn ω)
      · rw [ite_eq_right h1, mul_zero]; exact mul_nonneg (hμ_nn ω) (Nat.cast_nonneg _)
    have hthr_pos : 0 < thr := by
      have hB_pos : 0 < B.card := Finset.card_pos.mpr ⟨0, zero_mem_Box d _⟩
      positivity
    have hprod_eq : thr * (ε / 2) = (B.card : ℝ) ^ 2 * (T : ℝ) ^ (-b_err) := by
      dsimp only [thr]; field_simp [hε_pos.ne']
    have h1 : thr * (regionGraph (Box d N_ext)).fkEventProb (wiredPartition (Box d N_ext)) p' q badPairs ≤ thr * (ε / 2) := by
      linarith [hmk, hD_le, hprod_eq]
    exact le_of_mul_le_mul_left h1 hthr_pos
  -- Density bad event.
  let badDens (ω : Config {e : LatticeEdge d // e ∈ inducedEdges (Box d N_ext)}) : Prop :=
    ∃ (c : Site d) (r : ℕ), isTestBall n c r ∧
      (((translateRegion c (Box d r)).filter (fun x => armToBdy N_ext x ω)).card : ℝ) <
      (θ - 0.05 * θ) * ((translateRegion c (Box d r)).card : ℝ)
  have hbadDens_prob : (regionGraph (Box d N_ext)).fkEventProb (wiredPartition (Box d N_ext)) p' q badDens < ε / 2 :=
    hdens n N_ext hT_d hNext
  -- Good realizations imply `seedEvent n (9/10) θ`.
  have hgood_imp : ∀ ω, ¬ badDens ω → ¬ badPairs ω → seedEvent n (9 / 10) θ hin ω := by
    intro ω hnd hnp
    dsimp only [badDens, badPairs] at hnd hnp; push Not at hnd hnp
    let I : Finset (Site d) := B.filter (fun x => armToBdy N_ext x ω)
    have hb0_tb : isTestBall n (0 : Site d) (n / 10) := by
      refine ⟨?_, ?_, ?_⟩
      · have : n / 10 = 100 * T := by dsimp only [n]; omega
        rw [this]; dsimp only [n]; push_cast; linarith
      · have : n / 10 = 100 * T := by dsimp only [n]; omega
        rw [this]; dsimp only [n]; push_cast; linarith
      · intro w hw; rw [mem_translateRegion_iff] at hw
        exact Box_subset_Box_lat (show n / 10 ≤ (9 * n) / 10 by dsimp only [n]; omega) (by simpa using hw)
    have hball_lb : ∀ (c : Site d) (r : ℕ), isTestBall n c r →
        (B.card : ℝ) ≤ (25 : ℝ) ^ d * ((translateRegion c (Box d r)).card : ℝ) := by
      intro c r htb
      have hr_ge : (n : ℝ) / 20 ≤ (r : ℝ) := htb.1
      have hcard_B : (B.card : ℝ) = (2 * (((9 * n) / 10 : ℕ) : ℝ) + 1) ^ d := by
        rw [card_Box]; push_cast; ring
      have hcard_b : ((translateRegion c (Box d r)).card : ℝ) = (2 * (r : ℝ) + 1) ^ d := by
        rw [card_translateRegion', card_Box]; push_cast; ring
      rw [hcard_B, hcard_b, ← mul_pow]
      refine pow_le_pow_left₀ (by positivity) ?_ d
      have h1 : (((9 * n) / 10 : ℕ) : ℝ) = 900 * (T : ℝ) := by rw [hn_eq]; push_cast; ring
      have h2 : 50 * (T : ℝ) ≤ (r : ℝ) := by dsimp only [n] at hr_ge; push_cast at hr_ge; linarith
      linarith
    have hI_ge_ball0 : 0.95 * θ * ((translateRegion (0 : Site d) (Box d (n / 10))).card : ℝ) ≤ (I.card : ℝ) := by
      have h0 := hnd 0 (n / 10) hb0_tb
      have hsub : (translateRegion (0 : Site d) (Box d (n / 10))).filter (fun x => armToBdy N_ext x ω) ⊆ I :=
        fun x hx => Finset.mem_filter.mpr ⟨hb0_tb.2.2 (Finset.mem_filter.mp hx).1, (Finset.mem_filter.mp hx).2⟩
      have hc : (((translateRegion (0 : Site d) (Box d (n / 10))).filter (fun x => armToBdy N_ext x ω)).card : ℝ) ≤
          (I.card : ℝ) := Nat.cast_le.mpr (Finset.card_le_card hsub)
      linarith
    have hI_lb : 0.95 * θ * (B.card : ℝ) / (25 : ℝ) ^ d ≤ (I.card : ℝ) := by
      have hb0 := hball_lb 0 (n / 10) hb0_tb
      rw [div_le_iff₀ (by positivity)]
      have h1 := mul_le_mul_of_nonneg_left hb0 (show 0 ≤ 0.95 * θ by positivity)
      have h2 := mul_le_mul_of_nonneg_right hI_ge_ball0 (show 0 ≤ (25 : ℝ) ^ d by positivity)
      linarith
    have hI_ne : I.Nonempty := Finset.card_pos.mp (Nat.cast_pos (α := ℝ).mp (by
      have hB_pos : (0 : ℝ) < (B.card : ℝ) := by exact_mod_cast (Finset.card_pos.mpr ⟨0, zero_mem_Box d _⟩)
      exact lt_of_lt_of_le (by positivity) hI_lb))
    let R (x y : Site d) : Prop := x = y ∨ connIn x y ω
    have hD_le : ((I.product I).filter (fun p => ¬ R p.1 p.2)).card ≤
        ((B.product B).filter (fun p => discPair p ω)).card := by
      refine Finset.card_le_card fun p hp => ?_
      rcases Finset.mem_filter.mp hp with ⟨hpI, hnr⟩
      rcases Finset.mem_product.mp hpI with ⟨h1, h2⟩
      rcases Finset.mem_filter.mp h1 with ⟨h1B, h1a⟩
      rcases Finset.mem_filter.mp h2 with ⟨h2B, h2a⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h1B, h2B⟩, h1a, h2a, fun hc => hnr (Or.inr hc)⟩
    obtain ⟨root, hroot_I, hloss⟩ := exists_large_class_of_few_disconn I hI_ne R
      (fun _ => Or.inl rfl)
      (fun _ _ h => h.elim (fun e => Or.inl e.symm) (fun ⟨h1, h2, hr⟩ => Or.inr ⟨h2, h1, Relation.EqvGen.symm _ _ hr⟩))
      (fun a b c h1 h2 => by
        rcases h1 with rfl | ⟨ha, hb, hr1⟩
        · exact h2
        · rcases h2 with rfl | ⟨_, hc, hr2⟩
          · exact Or.inr ⟨ha, hb, hr1⟩
          · exact Or.inr ⟨ha, hc, Relation.EqvGen.trans _ _ _ hr1 hr2⟩)
      _ hD_le
    have hroot_n : root ∈ Box d n := Box_subset_Box_lat (by dsimp only [n]; omega) (Finset.mem_filter.mp hroot_I).1
    refine ⟨⟨root, hroot_n⟩, fun c r htb => ?_⟩
    have hloss_r : (I.card : ℝ) * ((I.card - (I.filter (fun x => R root x)).card : ℕ) : ℝ) ≤
        (2 / ε) * ((B.card : ℝ) ^ 2 * (T : ℝ) ^ (-b_err)) := by
      exact (by exact_mod_cast hloss : _ ≤ (((B.product B).filter (fun p => discPair p ω)).card : ℝ)).trans hnp
    have hdiff_le : ((I.card - (I.filter (fun x => R root x)).card : ℕ) : ℝ) ≤
        0.05 * θ * ((translateRegion c (Box d r)).card : ℝ) := by
      have hT_berr : (T : ℝ) ^ (-b_err) ≤ (0.05 * θ) / C_mk := by
        have h1 : (C_mk / (0.05 * θ)) ^ (1 / b_err) ≤ (T : ℝ) :=
          (Nat.le_ceil _).trans (by exact_mod_cast (show Nat.ceil _ ≤ T by dsimp only [T_mk] at hT_mk; omega))
        have h2 := Real.rpow_le_rpow (by positivity) h1 hberr_pos.le
        rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hberr_pos.ne', Real.rpow_one] at h2
        rw [Real.rpow_neg hT_pos.le, ← one_div, div_le_div_iff₀ (Real.rpow_pos_of_pos hT_pos _) hCmk_pos]
        have := (div_le_iff₀ (by positivity : (0 : ℝ) < 0.05 * θ)).mp h2
        linarith
      have hI_pos : (0 : ℝ) < (I.card : ℝ) := by exact_mod_cast hI_ne.card_pos
      have h1 : ((I.card - (I.filter (fun x => R root x)).card : ℕ) : ℝ) ≤
          (2 / ε) * ((B.card : ℝ) ^ 2 * (T : ℝ) ^ (-b_err)) / (I.card : ℝ) :=
        (le_div_iff₀ hI_pos).mpr (by linarith [hloss_r])
      have h2 : (2 / ε) * ((B.card : ℝ) ^ 2 * (T : ℝ) ^ (-b_err)) / (I.card : ℝ) ≤
          (2 / ε) * (25 : ℝ) ^ d / (0.95 * θ) * (B.card : ℝ) * (T : ℝ) ^ (-b_err) := by
        rw [div_le_iff₀ hI_pos]
        have h3 := mul_le_mul_of_nonneg_left hI_lb
          (show 0 ≤ (2 / ε) * (25 : ℝ) ^ d / (0.95 * θ) * (B.card : ℝ) * (T : ℝ) ^ (-b_err) by positivity)
        have hc : (2 / ε) * (25 : ℝ) ^ d / (0.95 * θ) * (B.card : ℝ) * (T : ℝ) ^ (-b_err) *
            (0.95 * θ * (B.card : ℝ) / (25 : ℝ) ^ d) =
            (2 / ε) * ((B.card : ℝ) ^ 2 * (T : ℝ) ^ (-b_err)) := by
          field_simp [hθ_pos.ne', hε_pos.ne']
        linarith [h3, hc]
      have h3 : (2 / ε) * (25 : ℝ) ^ d / (0.95 * θ) * (B.card : ℝ) * (T : ℝ) ^ (-b_err) ≤
          C_mk * ((translateRegion c (Box d r)).card : ℝ) * (T : ℝ) ^ (-b_err) := by
        have hbl := hball_lb c r htb
        have hpow : (25 : ℝ) ^ d * (25 : ℝ) ^ d = (25 : ℝ) ^ (2 * d) := by rw [← pow_add]; ring_nf
        have hcoeff : (2 / ε) * (25 : ℝ) ^ d / (0.95 * θ) * (25 : ℝ) ^ d = C_mk := by
          dsimp only [C_mk]; rw [← hpow]; ring
        have := mul_le_mul_of_nonneg_left hbl (show 0 ≤ (2 / ε) * (25 : ℝ) ^ d / (0.95 * θ) * (T : ℝ) ^ (-b_err) by positivity)
        calc (2 / ε) * (25 : ℝ) ^ d / (0.95 * θ) * (B.card : ℝ) * (T : ℝ) ^ (-b_err)
            = ((2 / ε) * (25 : ℝ) ^ d / (0.95 * θ) * (T : ℝ) ^ (-b_err)) * (B.card : ℝ) := by ring
          _ ≤ ((2 / ε) * (25 : ℝ) ^ d / (0.95 * θ) * (T : ℝ) ^ (-b_err)) *
                ((25 : ℝ) ^ d * ((translateRegion c (Box d r)).card : ℝ)) := this
          _ = ((2 / ε) * (25 : ℝ) ^ d / (0.95 * θ) * (25 : ℝ) ^ d) *
                ((translateRegion c (Box d r)).card : ℝ) * (T : ℝ) ^ (-b_err) := by ring
          _ = C_mk * ((translateRegion c (Box d r)).card : ℝ) * (T : ℝ) ^ (-b_err) := by rw [hcoeff]
      have h4 : C_mk * ((translateRegion c (Box d r)).card : ℝ) * (T : ℝ) ^ (-b_err) ≤
          0.05 * θ * ((translateRegion c (Box d r)).card : ℝ) := by
        have := mul_le_mul_of_nonneg_left hT_berr (show 0 ≤ C_mk * ((translateRegion c (Box d r)).card : ℝ) by positivity)
        have hc : C_mk * ((translateRegion c (Box d r)).card : ℝ) * (0.05 * θ / C_mk) =
            0.05 * θ * ((translateRegion c (Box d r)).card : ℝ) := by field_simp [hCmk_pos.ne']
        linarith [this, hc]
      linarith
    -- Every element of `I ∩ b` either belongs to `cls root` or to `I \ cls root`.
    let Ib := (translateRegion c (Box d r)).filter (fun x => armToBdy N_ext x ω)
    let Good := (translateRegion c (Box d r)).filter (fun x =>
      ∃ hx : x ∈ Box d n, (regionGraph (Box d n)).connRel freePartition (resRegionCfg hin ω) ⟨root, hroot_n⟩ ⟨x, hx⟩)
    have hsplit : Ib.card ≤ Good.card + (I.card - (I.filter (fun x => R root x)).card) := by
      have hsub1 : Ib ⊆ Good ∪ (I \ I.filter (fun x => R root x)) := fun x hx => by
        rcases Finset.mem_filter.mp hx with ⟨hxb, hxa⟩
        by_cases hrr : R root x
        · refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hxb, ?_⟩)
          rcases hrr with rfl | ⟨_, hxn, hcr⟩
          · exact ⟨hroot_n, Relation.EqvGen.refl _⟩
          · exact ⟨hxn, hcr⟩
        · refine Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨htb.2.2 hxb, hxa⟩, ?_⟩)
          intro hm; exact hrr (Finset.mem_filter.mp hm).2
      have hc := (Finset.card_le_card hsub1).trans (Finset.card_union_le _ _)
      have hsdiff : (I \ I.filter (fun x => R root x)).card = I.card - (I.filter (fun x => R root x)).card := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.filter_subset _ _)]
      omega
    have hsplit_r : (Ib.card : ℝ) ≤ (Good.card : ℝ) + ((I.card - (I.filter (fun x => R root x)).card : ℕ) : ℝ) := by
      exact_mod_cast hsplit
    have hdens_b : (θ - 0.05 * θ) * ((translateRegion c (Box d r)).card : ℝ) ≤ (Ib.card : ℝ) := hnd c r htb
    have hge : (9 / 10 : ℝ) * θ * ((translateRegion c (Box d r)).card : ℝ) ≤ (Good.card : ℝ) := by
      linarith [hsplit_r, hdens_b, hdiff_le]
    exact hge.trans (le_of_eq (by congr 1))
  -- Final complement + union bound.
  have hbad_le : (regionGraph (Box d N_ext)).fkEventProb (wiredPartition (Box d N_ext)) p' q
      (fun ω => ¬ seedEvent n (9 / 10) θ hin ω) ≤ ε := by
    have h1 : (regionGraph (Box d N_ext)).fkEventProb (wiredPartition (Box d N_ext)) p' q
        (fun ω => ¬ seedEvent n (9 / 10) θ hin ω) ≤
        (regionGraph (Box d N_ext)).fkEventProb (wiredPartition (Box d N_ext)) p' q badDens +
        (regionGraph (Box d N_ext)).fkEventProb (wiredPartition (Box d N_ext)) p' q badPairs := by
      unfold fkEventProb; rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun ω _ => ?_
      have hnn := (regionGraph (Box d N_ext)).fkProb_nonneg (wiredPartition (Box d N_ext)) hp'_pos.le hp'_lt1.le hq0 ω
      by_cases hns : ¬ seedEvent n (9 / 10) θ hin ω
      · rw [ite_eq_left hns]
        by_cases hd' : badDens ω
        · rw [ite_eq_left hd']; split_ifs <;> linarith
        · have hp' : badPairs ω := by by_contra hnp; exact hns (hgood_imp ω hd' hnp)
          rw [ite_eq_right hd', ite_eq_left hp', zero_add]
      · rw [ite_eq_right hns]; split_ifs <;> linarith
    linarith [h1, hbadDens_prob, hbadPairs_prob]
  have hcompl : (regionGraph (Box d N_ext)).fkEventProb (wiredPartition (Box d N_ext)) p' q
      (seedEvent n (9 / 10) θ hin) +
      (regionGraph (Box d N_ext)).fkEventProb (wiredPartition (Box d N_ext)) p' q
        (fun ω => ¬ seedEvent n (9 / 10) θ hin ω) = 1 := by
    unfold fkEventProb; rw [← Finset.sum_add_distrib,
      ← (regionGraph (Box d N_ext)).sum_fkProb_eq_one (wiredPartition (Box d N_ext)) hp'_pos.le hp'_lt1.le hq0]
    refine Finset.sum_congr rfl fun ω _ => ?_
    by_cases h1 : seedEvent n (9 / 10) θ hin ω <;> simp [h1]
  linarith [hbad_le, hcompl]

end FkSlab
