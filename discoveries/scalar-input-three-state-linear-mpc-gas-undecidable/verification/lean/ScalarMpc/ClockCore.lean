import ScalarMpc.Lift

/-!
# Clock compiler core: separated centers, local formulas, and elementary steps

This module formalizes the first three sections of `clock.md`:
1. Separated centers `c_0, ..., c_N` for even `N ≥ 10`, slopes `D_0, ..., D_N` with
   `∏ D_i = 1`, and the strict support inequality (1) (including `±u/10` slope
   perturbations on ordinary phases).
2. Local phase formulas `F_i, J_i, H_i` for the three elementary step types
   (linear, `±|q|/4`, convex shear `q + g(r)` with optional `J_i` competitors),
   exact coordinate-change identities, and the global slope bounds
   `a < 1, b < 0, d < 1, -1 < e < 0`.
3. Exact instruction gadgets: `L(s)`, padding of any length `≥ 10`, `M(a)`,
   absolute value, register swap, convex/concave shear, interval membership test,
   and cancellation of the three trailing phases `(N-2, N-1, N)`.
-/

namespace ScalarMpc.Clock

/-- Step parameter `u = 1 / (10 * N)`. -/
def uParam (N : ℕ) : ℚ := 1 / (10 * (N : ℚ))

/-- Alternating sign `σ_i = (-1)^i`. -/
def sigma (i : ℕ) : ℚ := (-1 : ℚ) ^ i

lemma sigma_sq (i : ℕ) : sigma i * sigma i = 1 := by
  unfold sigma
  rw [← mul_pow]
  norm_num

lemma abs_sigma (i : ℕ) : |sigma i| = 1 := by
  unfold sigma
  rw [abs_pow]
  norm_num

lemma sigma_even {i : ℕ} (hi : Even i) : sigma i = 1 := by
  unfold sigma; exact hi.neg_one_pow

lemma sigma_odd {i : ℕ} (hi : Odd i) : sigma i = -1 := by
  unfold sigma; exact hi.neg_one_pow

lemma sigma_succ (i : ℕ) : sigma (i + 1) = -sigma i := by
  unfold sigma; rw [pow_succ]; ring

/-- Factor `K_i = 3 - σ_i * i * u`. -/
def Kval (N i : ℕ) : ℚ := 3 - sigma i * (i : ℚ) * uParam N

lemma Kval_bounds {N i : ℕ} (hN : 10 ≤ N) (hi : i < N) :
    (29 / 10 : ℚ) < Kval N i ∧ Kval N i < (31 / 10 : ℚ) := by
  have hNpos : (0 : ℚ) < (N : ℚ) := by positivity
  have hiu : (i : ℚ) * uParam N < 1 / 10 := by
    unfold uParam
    have hiN : (i : ℚ) < (N : ℚ) := by exact_mod_cast hi
    rw [mul_one_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hiu_nn : 0 ≤ (i : ℚ) * uParam N := by unfold uParam; positivity
  unfold Kval
  rcases Nat.even_or_odd i with he | ho
  · rw [sigma_even he]; constructor <;> linarith
  · rw [sigma_odd ho]; constructor <;> linarith

/-- Centers `c_0 = 1`, `c_{i+1} = -K_i * c_i` for `i < N`, and `c_{N+1} = 1`. -/
def cval (N : ℕ) : ℕ → ℚ
  | 0 => 1
  | i + 1 => if i < N then -Kval N i * cval N i else 1

lemma cval_zero (N : ℕ) : cval N 0 = 1 := rfl

lemma cval_succ_lt {N i : ℕ} (hi : i < N) :
    cval N (i + 1) = -Kval N i * cval N i := by
  simp [cval, hi]

lemma cval_N_plus_one (N : ℕ) : cval N (N + 1) = 1 := by
  simp [cval]

lemma cval_sign_abs {N i : ℕ} (hN : 10 ≤ N) (hi : i ≤ N) :
    cval N i = sigma i * |cval N i| ∧ 0 < |cval N i| := by
  induction i with
  | zero => simp [cval, sigma]
  | succ i ih =>
    have hlt : i < N := by omega
    obtain ⟨hsi, habs⟩ := ih (by omega)
    have hKpos : 0 < Kval N i := by linarith [(Kval_bounds hN hlt).1]
    have hstep := cval_succ_lt hlt
    have habs_succ : |cval N (i + 1)| = Kval N i * |cval N i| := by
      rw [hstep, abs_mul, abs_neg, abs_of_pos hKpos]
    refine ⟨?_, by rw [habs_succ]; positivity⟩
    rw [habs_succ, hstep, sigma_succ]
    conv_lhs => rw [hsi]
    ring

lemma abs_cval_ratio_ge {N j i : ℕ} (hN : 10 ≤ N) (hji : j ≤ i) (hi : i ≤ N) :
    (29 / 10 : ℚ) ^ (i - j) * |cval N j| ≤ |cval N i| := by
  induction i with
  | zero =>
    have hj : j = 0 := by omega
    subst hj; simp
  | succ i ih =>
    by_cases h : j = i + 1
    · subst h; simp
    · have hle : j ≤ i := by omega
      have hK := (Kval_bounds hN (by omega : i < N)).1
      have hstep : |cval N (i + 1)| = Kval N i * |cval N i| := by
        rw [cval_succ_lt (by omega : i < N), abs_mul, abs_neg, abs_of_pos (by linarith)]
      have hih := ih hle (by omega)
      have hpow : (i + 1) - j = (i - j) + 1 := by omega
      rw [hpow, pow_succ', mul_assoc, hstep]
      have hpos : 0 ≤ (29 / 10 : ℚ) ^ (i - j) * |cval N j| := by positivity
      calc (29 / 10 : ℚ) * ((29 / 10 : ℚ) ^ (i - j) * |cval N j|)
          ≤ Kval N i * ((29 / 10 : ℚ) ^ (i - j) * |cval N j|) :=
            mul_le_mul_of_nonneg_right hK.le hpos
        _ ≤ Kval N i * |cval N i| := mul_le_mul_of_nonneg_left hih (by linarith)

lemma abs_cval_ge_pow {N i : ℕ} (hN : 10 ≤ N) (hi : i ≤ N) :
    (29 / 10 : ℚ) ^ i ≤ |cval N i| := by
  have := abs_cval_ratio_ge hN (Nat.zero_le i) hi
  simpa [cval_zero] using this

lemma abs_cval_mono {N j i : ℕ} (hN : 10 ≤ N) (hji : j ≤ i) (hi : i ≤ N) :
    |cval N j| ≤ |cval N i| := by
  have h1 := abs_cval_ratio_ge hN hji hi
  have hpow : (1 : ℚ) ≤ (29 / 10 : ℚ) ^ (i - j) := one_le_pow₀ (by norm_num)
  nlinarith [abs_nonneg (cval N j)]

/-- Ordinary slope `D_i = -K_i + σ_i * u / 2`. -/
def Dord (N i : ℕ) : ℚ := -Kval N i + sigma i * uParam N / 2

lemma Dord_bounds {N i : ℕ} (hN : 10 ≤ N) (hi : i < N) :
    (-32 / 10 : ℚ) < Dord N i ∧ Dord N i < (-28 / 10 : ℚ) := by
  obtain ⟨hK1, hK2⟩ := Kval_bounds hN hi
  have hu : uParam N ≤ 1 / 100 := by
    unfold uParam
    have : (10 : ℚ) ≤ (N : ℚ) := by exact_mod_cast hN
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hupos : 0 < uParam N := by unfold uParam; positivity
  unfold Dord
  rcases Nat.even_or_odd i with he | ho
  · rw [sigma_even he]; constructor <;> linarith
  · rw [sigma_odd ho]; constructor <;> linarith

/-- Product of all slopes except `i = N - 2` (with `D_N = 1/2`). -/
def otherSlopeProd (N : ℕ) : ℚ :=
  (1 / 2 : ℚ) * ((List.range N).foldr (fun i acc =>
    if i = N - 2 then acc else Dord N i * acc) 1)

/-- Full slope assignment `D_0, ..., D_N` with `∏ D_i = 1`. -/
def Dval (N i : ℕ) : ℚ :=
  if i = N then 1 / 2
  else if i = N - 2 then 1 / otherSlopeProd N
  else Dord N i

private lemma foldr_Dord_sign_mag {N : ℕ} (hN : 10 ≤ N) :
    ∀ L : List ℕ, (∀ i ∈ L, i < N) →
      let p := L.foldr (fun i acc => if i = N - 2 then acc else Dord N i * acc) 1
      let cnt := (L.filter (fun i => decide (i ≠ N - 2))).length
      p = (-1 : ℚ) ^ cnt * |p| ∧ (14 / 5 : ℚ) ^ cnt ≤ |p| := by
  intro L hL
  induction L with
  | nil => simp
  | cons a rest ih =>
    obtain ⟨hs, hm⟩ := ih (fun i hi => hL i (List.mem_cons_of_mem a hi))
    by_cases ha : a = N - 2
    · simp only [List.foldr_cons, ha, ↓reduceIte, List.filter_cons, ne_eq, not_true_eq_false,
        decide_false, Bool.false_eq_true]
      exact ⟨hs, hm⟩
    · have ⟨_, hDlt⟩ := Dord_bounds hN (hL a (by simp))
      have hDneg : Dord N a < 0 := by linarith
      have hDmag : (14 / 5 : ℚ) ≤ |Dord N a| := by
        rw [abs_of_neg hDneg]; linarith
      simp only [List.foldr_cons, ha, ↓reduceIte, List.filter_cons, ne_eq, not_false_eq_true,
        decide_true, List.length_cons]
      constructor
      · rw [pow_succ', abs_mul, abs_of_neg hDneg]
        conv_lhs => rw [hs]
        ring
      · rw [pow_succ', abs_mul]
        exact mul_le_mul hDmag hm (by positivity) (by positivity)

lemma otherSlopeProd_lt_neg_one {N : ℕ} (hN : 10 ≤ N) (heven : Even N) :
    otherSlopeProd N < -1 := by
  obtain ⟨hs, hm⟩ := foldr_Dord_sign_mag hN (List.range N) (fun _ hi => List.mem_range.1 hi)
  set cnt := ((List.range N).filter (fun i => decide (i ≠ N - 2))).length
  have hcnt : cnt = N - 1 := by
    have hmem : N - 2 ∈ List.range N := List.mem_range.2 (by omega)
    have hnodup : (List.range N).Nodup := List.nodup_range
    have hcard : ((List.range N).filter (fun i => decide (i ≠ N - 2))).length +
        ((List.range N).filter (fun i => !decide (i ≠ N - 2))).length = (List.range N).length := by
      have hgen : ∀ (L : List ℕ) (p : ℕ → Bool),
          (L.filter p).length + (L.filter (fun x => !p x)).length = L.length := by
        intro L p; induction L with
        | nil => simp
        | cons a rest ih =>
          cases hp : p a
          · simp only [List.filter_cons, hp, Bool.false_eq_true, ↓reduceIte, Bool.not_false,
              List.length_cons]
            have := ih; omega
          · simp only [List.filter_cons, hp, ↓reduceIte, Bool.not_true, Bool.false_eq_true,
              List.length_cons]
            have := ih; omega
      exact hgen (List.range N) (fun i => decide (i ≠ N - 2))
    have hcomp : ((List.range N).filter (fun i => !decide (i ≠ N - 2))).length = 1 := by
      have : (List.range N).filter (fun i => !decide (i ≠ N - 2)) =
             (List.range N).filter (fun i => decide (i = N - 2)) := by
        congr 1; ext i; simp
      rw [this]
      have hfilt : (List.range N).filter (fun i => decide (i = N - 2)) = [N - 2] := by
        have hnd : ((List.range N).filter (fun i => decide (i = N - 2))).Nodup :=
          List.nodup_range.filter _
        have hsub : ∀ x ∈ (List.range N).filter (fun i => decide (i = N - 2)), x = N - 2 := by
          intro x hx; exact of_decide_eq_true (List.mem_filter.1 hx).2
        have hmem' : N - 2 ∈ (List.range N).filter (fun i => decide (i = N - 2)) :=
          List.mem_filter.2 ⟨hmem, decide_eq_true rfl⟩
        cases hL : (List.range N).filter (fun i => decide (i = N - 2)) with
        | nil => simp [hL] at hmem'
        | cons a rest =>
          have ha : a = N - 2 := hsub a (by simp [hL])
          subst ha
          cases rest with
          | nil => rfl
          | cons b bs =>
            have hb : b = N - 2 := hsub b (by simp [hL])
            subst hb
            rw [hL] at hnd
            exact absurd (List.mem_cons_self) (List.nodup_cons.1 hnd).1
      rw [hfilt]; rfl
    have hlen : (List.range N).length = N := List.length_range
    omega
  have hodd : Odd cnt := by
    obtain ⟨k, hk⟩ := heven
    refine ⟨k - 1, ?_⟩
    omega
  have hsign : (-1 : ℚ) ^ cnt = -1 := hodd.neg_one_pow
  have hpow : (2 : ℚ) < (14 / 5 : ℚ) ^ cnt := by
    calc (2 : ℚ) < (14 / 5 : ℚ) ^ 1 := by norm_num
      _ ≤ (14 / 5 : ℚ) ^ cnt := pow_le_pow_right₀ (by norm_num) (by omega)
  unfold otherSlopeProd
  rw [hs, hsign]
  linarith

lemma Dval_N_sub_two_bounds {N : ℕ} (hN : 10 ≤ N) (heven : Even N) :
    -1 < Dval N (N - 2) ∧ Dval N (N - 2) < 0 := by
  have hp : otherSlopeProd N < -1 := otherSlopeProd_lt_neg_one hN heven
  have hne : N - 2 ≠ N := by omega
  simp only [Dval, hne, ↓reduceIte]
  constructor
  · rw [lt_div_iff_of_neg (by linarith)]; linarith
  · exact div_neg_of_pos_of_neg (by norm_num) (by linarith)

lemma prod_Dval_eq_one {N : ℕ} (hN : 10 ≤ N) (heven : Even N) :
    ((List.range (N + 1)).map (Dval N)).prod = 1 := by
  have hp_neg : otherSlopeProd N ≠ 0 := by linarith [otherSlopeProd_lt_neg_one hN heven]
  have hrange : ((List.range N).map (Dval N)).prod =
      (1 / otherSlopeProd N) * (List.range N).foldr
        (fun i acc => if i = N - 2 then acc else Dord N i * acc) 1 := by
    have hgen : ∀ L : List ℕ, L.Nodup → (∀ i ∈ L, i < N) → (N - 2 ∈ L →
        (L.map (Dval N)).prod =
        (1 / otherSlopeProd N) * L.foldr (fun i acc => if i = N - 2 then acc else Dord N i * acc) 1) := by
      intro L hnd hlt hmem
      induction L with
      | nil => nomatch hmem
      | cons a rest ih =>
        obtain ⟨hnot, hnd'⟩ := List.nodup_cons.1 hnd
        have hlt' : ∀ i ∈ rest, i < N := fun i hi => hlt i (List.mem_cons_of_mem a hi)
        have haN : a ≠ N := by have := hlt a (by simp); omega
        by_cases ha : a = N - 2
        · subst ha
          have hrest : (rest.map (Dval N)).prod =
              rest.foldr (fun i acc => if i = N - 2 then acc else Dord N i * acc) 1 := by
            clear hmem hnot ih
            induction rest with
            | nil => simp
            | cons b bs ihb =>
              have hbN : b ≠ N := by have := hlt' b (by simp); omega
              have hb2 : b ≠ N - 2 := fun h =>
                (List.nodup_cons.1 hnd).1 (by rw [← h]; exact List.mem_cons_self)
              simp only [List.map_cons, List.prod_cons, List.foldr_cons, Dval, hbN, hb2, ↓reduceIte]
              have hrest' := ihb
                (List.nodup_cons.1 hnd').2
                (fun i hi => hlt' i (List.mem_cons_of_mem b hi))
                (List.nodup_cons.2 ⟨fun h => (List.nodup_cons.1 hnd).1 (List.mem_cons_of_mem b h),
                                      (List.nodup_cons.1 hnd').2⟩)
                (fun i hi => by
                  rcases List.mem_cons.1 hi with rfl | h'
                  · exact hlt (N - 2) List.mem_cons_self
                  · exact hlt' i (List.mem_cons_of_mem b h'))
              rw [hrest']
          simp only [List.map_cons, List.prod_cons, List.foldr_cons, Dval, haN, ↓reduceIte, hrest]
        · have hmem' : N - 2 ∈ rest := by
            rcases List.mem_cons.1 hmem with rfl | h'
            · exact absurd rfl ha
            · exact h'
          simp only [List.map_cons, List.prod_cons, List.foldr_cons, Dval, haN, ha, ↓reduceIte]
          rw [ih hnd' hlt' hmem']
          ring
    exact hgen (List.range N) List.nodup_range (fun _ h => List.mem_range.1 h)
      (List.mem_range.2 (by omega))
  rw [List.range_succ, List.map_append, List.prod_append, List.map_singleton, List.prod_singleton, hrange]
  have hDN : Dval N N = 1 / 2 := by simp [Dval]
  rw [hDN]
  set P := (List.range N).foldr (fun i acc => if i = N - 2 then acc else Dord N i * acc) 1
  have hP_ne : P ≠ 0 := by
    intro h0; exact hp_neg (by simp [otherSlopeProd, P, h0])
  unfold otherSlopeProd
  change 1 / (1 / 2 * P) * P * (1 / 2) = 1
  field_simp [hP_ne]

private lemma aux_exp_gt_linear : ∀ m : ℕ, 2 ≤ m →
    (m : ℚ) < (2 / 5 : ℚ) * ((29 / 10 : ℚ) ^ m - 1) := by
  intro m hm
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases h1 : m = 1
    · subst h1; norm_num
    · have hm2 : 2 ≤ m := by omega
      have hih := ih hm2
      have hpow : (29 / 10 : ℚ) ^ 2 ≤ (29 / 10 : ℚ) ^ m := pow_le_pow_right₀ (by norm_num) hm2
      rw [pow_succ']
      push_cast
      nlinarith

/-- Strict support inequality (1) from `clock.md`, valid for any perturbed slope
    `D' ∈ [D_i - u/10, D_i + u/10]` at ordinary phases, and exact `D_i` at `i = N - 2, N`. -/
theorem strict_support {N i j : ℕ} (hN : 10 ≤ N) (heven : Even N)
    (hi : i ≤ N) (hj : j ≤ N) (hne : j ≠ i)
    {D' : ℚ}
    (hD' : (i < N ∧ i ≠ N - 2 → |D' - Dord N i| ≤ uParam N / 10) ∧
           (i = N - 2 → D' = Dval N (N - 2)) ∧
           (i = N → D' = 1 / 2)) :
    cval N (i + 1) + D' * (cval N j - cval N i) < cval N (j + 1) := by
  have hu_pos : 0 < uParam N := by unfold uParam; positivity
  by_cases hiN : i = N
  · -- Case i = N: D' = 1/2, c_{N+1} = 1, c_N > 0
    rw [hiN, hD'.2.2 hiN, cval_N_plus_one]
    have hjlt : j < N := by omega
    obtain ⟨hsN, habsN⟩ := cval_sign_abs hN (le_refl N)
    have hsigN : sigma N = 1 := sigma_even heven
    have hcN_eq : cval N N = |cval N N| := by conv_lhs => rw [hsN, hsigN, one_mul]
    have hsigN2 : sigma (N - 2) = 1 := by
      obtain ⟨k, hk⟩ := heven; exact sigma_even ⟨k - 1, by omega⟩
    have hcN2_eq : cval N (N - 2) = |cval N (N - 2)| := by
      conv_lhs => rw [(cval_sign_abs hN (by omega : N - 2 ≤ N)).1, hsigN2, one_mul]
    have hsigN1 : sigma (N - 1) = -1 := by
      obtain ⟨k, hk⟩ := heven; exact sigma_odd ⟨k - 1, by omega⟩
    have hcN1_eq : cval N (N - 1) = -|cval N (N - 1)| := by
      conv_lhs => rw [(cval_sign_abs hN (by omega : N - 1 ≤ N)).1, hsigN1, neg_one_mul]
    -- Show c_j ≤ c_{N-2}
    have hcj_le : cval N j ≤ cval N (N - 2) := by
      obtain ⟨hsj, habsj⟩ := cval_sign_abs hN hj
      rcases Nat.even_or_odd j with hej | hoj
      · rw [hsj, sigma_even hej, one_mul, hcN2_eq]
        have hj_le : j ≤ N - 2 := by
          obtain ⟨k1, hk1⟩ := heven; obtain ⟨k2, hk2⟩ := hej; omega
        exact abs_cval_mono hN hj_le (by omega)
      · rw [hsj, sigma_odd hoj, neg_one_mul, hcN2_eq]
        linarith [(cval_sign_abs hN (by omega : N - 2 ≤ N)).2]
    -- Show c_{N-1} ≤ c_{j+1}
    have hcj1_ge : cval N (N - 1) ≤ cval N (j + 1) := by
      obtain ⟨hsj1, habsj1⟩ := cval_sign_abs hN (by omega : j + 1 ≤ N)
      rcases Nat.even_or_odd (j + 1) with hej1 | hoj1
      · rw [hsj1, sigma_even hej1, one_mul, hcN1_eq]
        linarith [(cval_sign_abs hN (by omega : N - 1 ≤ N)).2]
      · rw [hsj1, sigma_odd hoj1, neg_one_mul, hcN1_eq]
        have hle : j + 1 ≤ N - 1 := by
          obtain ⟨k1, hk1⟩ := heven; obtain ⟨k2, hk2⟩ := hoj1; omega
        linarith [abs_cval_mono hN hle (by omega)]
    -- Ratio bounds: |c_{N-1}| ≤ 3.1 * |c_{N-2}|, |c_N| ≥ 2.9^2 * |c_{N-2}|, |c_{N-2}| ≥ 2.9^8
    have hN1_ub : |cval N (N - 1)| ≤ (31 / 10 : ℚ) * |cval N (N - 2)| := by
      have hK := Kval_bounds hN (by omega : N - 2 < N)
      have hstep : cval N (N - 1) = -Kval N (N - 2) * cval N (N - 2) := by
        have := cval_succ_lt (N := N) (i := N - 2) (by omega)
        rwa [show N - 2 + 1 = N - 1 by omega] at this
      rw [hstep, abs_mul, abs_neg, abs_of_pos (by linarith)]
      nlinarith [(cval_sign_abs hN (by omega : N - 2 ≤ N)).2]
    have hN_lb : (29 / 10 : ℚ) ^ 2 * |cval N (N - 2)| ≤ |cval N N| := by
      have := abs_cval_ratio_ge hN (by omega : N - 2 ≤ N) (le_refl N)
      rwa [show N - (N - 2) = 2 by omega] at this
    have hN2_lb : (29 / 10 : ℚ) ^ 8 ≤ |cval N (N - 2)| :=
      le_trans (pow_le_pow_right₀ (by norm_num) (by omega : 8 ≤ N - 2))
        (abs_cval_ge_pow hN (by omega : N - 2 ≤ N))
    linarith
  · -- i < N
    have hilt : i < N := by omega
    -- Helper for ordinary slope bound (used for both ordinary i and i = N - 2!)
    have hord_ineq : ∀ (slope : ℚ), |slope - Dord N i| ≤ uParam N / 10 →
        cval N (i + 1) + slope * (cval N j - cval N i) < cval N (j + 1) := by
      intro slope hslope
      set b : ℚ := (slope + Kval N i) / (sigma i * uParam N)
      have hb_eq : slope = -Kval N i + sigma i * b * uParam N := by
        simp only [b]
        have hsne : sigma i ≠ 0 := by
          rcases Nat.even_or_odd i with he | ho
          · rw [sigma_even he]; norm_num
          · rw [sigma_odd ho]; norm_num
        field_simp [hsne, hu_pos.ne']
        ring
      have hb_bounds : (2 / 5 : ℚ) ≤ b ∧ b ≤ (3 / 5 : ℚ) := by
        have hd : |slope - (-Kval N i + sigma i * uParam N / 2)| ≤ uParam N / 10 := hslope
        have hdiff : slope - (-Kval N i + sigma i * uParam N / 2) =
            sigma i * (b - 1 / 2) * uParam N := by rw [hb_eq]; ring
        rw [hdiff, abs_mul, abs_mul, abs_sigma, one_mul, abs_of_pos hu_pos] at hd
        have : |b - 1 / 2| ≤ 1 / 10 := by nlinarith
        rw [abs_le] at this
        constructor <;> linarith
      obtain ⟨hsi, habsi⟩ := cval_sign_abs hN hi
      have hline : ∀ t : ℚ, cval N (i + 1) + slope * (t - cval N i) =
          slope * t - b * uParam N * |cval N i| := by
        intro t
        rw [cval_succ_lt hilt, hb_eq]
        have hci : cval N i = sigma i * |cval N i| := hsi
        linear_combination (-Kval N i - (-Kval N i + sigma i * b * uParam N)) * hci -
          (b * uParam N * |cval N i|) * (sigma_sq i)
      rw [hline]
      by_cases hjN : j = N
      · rw [hjN, cval_N_plus_one]
        have hsigN : sigma N = 1 := sigma_even heven
        have hcN_pos : 0 < cval N N := by
          have hsN' := (cval_sign_abs hN (le_refl N)).1
          have haN' := (cval_sign_abs hN (le_refl N)).2
          rw [hsigN, one_mul] at hsN'
          linarith
        have hslope_neg : slope < 0 := by
          have := (Dord_bounds hN hilt).2
          have hu_le : uParam N / 10 ≤ 1 / 1000 := by
            unfold uParam
            have : (10 : ℚ) ≤ (N : ℚ) := by exact_mod_cast hN
            rw [div_div, div_le_div_iff₀ (by positivity) (by norm_num)]
            linarith
          have := (abs_le.1 hslope).2
          linarith
        have h1 : slope * cval N N < 0 := mul_neg_of_neg_of_pos hslope_neg hcN_pos
        have h2 : 0 < b * uParam N * |cval N i| :=
          mul_pos (mul_pos (by linarith [hb_bounds.1]) hu_pos) habsi
        linarith
      · have hjlt : j < N := by omega
        obtain ⟨hsj, habsj⟩ := cval_sign_abs hN hj
        have hcj1 : cval N (j + 1) = -Kval N j * sigma j * |cval N j| := by
          rw [cval_succ_lt hjlt]
          conv_lhs => rw [hsj]
          ring
        rw [hcj1]
        conv_lhs => rw [hsj]
        rw [hb_eq]
        rcases Nat.even_or_odd (i + j) with hsame | hopp
        · -- Same parity: sigma j = sigma i
          have hsig_eq : sigma j = sigma i := by
            rcases Nat.even_or_odd i with hei | hoi
            · have hej : Even j := by
                obtain ⟨a, ha⟩ := hei; obtain ⟨c, hc⟩ := hsame; exact ⟨c - a, by omega⟩
              rw [sigma_even hej, sigma_even hei]
            · have hoj : Odd j := by
                obtain ⟨a, ha⟩ := hoi; obtain ⟨c, hc⟩ := hsame; exact ⟨c - a - 1, by omega⟩
              rw [sigma_odd hoj, sigma_odd hoi]
          have hsq := sigma_sq i
          have hdiff_id :
              (-Kval N j * sigma j * |cval N j|) -
              ((-Kval N i + sigma i * b * uParam N) * (sigma j * |cval N j|) -
                b * uParam N * |cval N i|) =
              uParam N * (((j : ℚ) - (i : ℚ) - b) * |cval N j| + b * |cval N i|) := by
            simp only [Kval, hsig_eq]
            linear_combination
              (((j : ℚ) - (i : ℚ) - b) * uParam N * |cval N j|) * hsq
          have hpos_expr : 0 < ((j : ℚ) - (i : ℚ) - b) * |cval N j| + b * |cval N i| := by
            rcases lt_or_gt_of_ne hne with hji | hij
            · -- j < i, m = i - j ≥ 2
              let m := i - j
              have hm2 : 2 ≤ m := by
                obtain ⟨c, hc⟩ := hsame; omega
              have hratio : (29 / 10 : ℚ) ^ m * |cval N j| ≤ |cval N i| :=
                abs_cval_ratio_ge hN hji.le hi
              have hm_gt : (m : ℚ) < (2 / 5 : ℚ) * ((29 / 10 : ℚ) ^ m - 1) :=
                aux_exp_gt_linear m hm2
              have hm_cast : (j : ℚ) - (i : ℚ) = -(m : ℚ) := by
                have : (j : ℚ) + (m : ℚ) = (i : ℚ) := by exact_mod_cast (Nat.add_sub_cancel' hji.le)
                linarith
              rw [hm_cast]
              have hpow_ge : 1 ≤ (29 / 10 : ℚ) ^ m := one_le_pow₀ (by norm_num)
              have h1 : b * ((29 / 10 : ℚ) ^ m - 1) * |cval N j| ≤ b * (|cval N i| - |cval N j|) := by
                have hdiff : ((29 / 10 : ℚ) ^ m - 1) * |cval N j| ≤ |cval N i| - |cval N j| := by linarith
                have hmul := mul_le_mul_of_nonneg_left hdiff (by linarith [hb_bounds.1] : 0 ≤ b)
                linarith
              have h2 : (m : ℚ) < b * ((29 / 10 : ℚ) ^ m - 1) := by nlinarith [hb_bounds.1]
              have h3 : (m : ℚ) * |cval N j| < b * ((29 / 10 : ℚ) ^ m - 1) * |cval N j| :=
                mul_lt_mul_of_pos_right h2 habsj
              linarith
            · -- j > i, j - i ≥ 2
              have hge2 : 2 ≤ j - i := by
                obtain ⟨c, hc⟩ := hsame; omega
              have hge2q : (2 : ℚ) ≤ (j : ℚ) - (i : ℚ) := by
                have : (i : ℚ) + 2 ≤ (j : ℚ) := by exact_mod_cast (by omega : i + 2 ≤ j)
                linarith
              have h1 : 0 < ((j : ℚ) - (i : ℚ) - b) * |cval N j| :=
                mul_pos (by linarith [hb_bounds.2]) habsj
              have h2 : 0 < b * |cval N i| :=
                mul_pos (by linarith [hb_bounds.1]) habsi
              linarith
          linarith [mul_pos hu_pos hpos_expr, hdiff_id]
        · -- Opposite parity: sigma j = -sigma i
          have hsig_neg : sigma j = -sigma i := by
            rcases Nat.even_or_odd i with hei | hoi
            · have hoj : Odd j := by
                obtain ⟨a, ha⟩ := hei; obtain ⟨c, hc⟩ := hopp; exact ⟨c - a, by omega⟩
              rw [sigma_odd hoj, sigma_even hei]
            · have hej : Even j := by
                obtain ⟨a, ha⟩ := hoi; obtain ⟨c, hc⟩ := hopp; exact ⟨c - a, by omega⟩
              rw [sigma_even hej, sigma_odd hoi]; norm_num
          have hsq := sigma_sq i
          have hdiff_id :
              (-Kval N j * sigma j * |cval N j|) -
              ((-Kval N i + sigma i * b * uParam N) * (sigma j * |cval N j|) -
                b * uParam N * |cval N i|) =
              uParam N * (((i : ℚ) + (j : ℚ)) * |cval N j| + b * (|cval N j| + |cval N i|)) := by
            simp only [Kval, hsig_neg]
            linear_combination
              (((i : ℚ) + (j : ℚ) + b) * uParam N * |cval N j|) * hsq
          have hij_nn : (0 : ℚ) ≤ (i : ℚ) + (j : ℚ) := by positivity
          have hpos_expr : 0 < ((i : ℚ) + (j : ℚ)) * |cval N j| + b * (|cval N j| + |cval N i|) := by
            have h1 : 0 ≤ ((i : ℚ) + (j : ℚ)) * |cval N j| := mul_nonneg hij_nn habsj.le
            have h2 : 0 < b * (|cval N j| + |cval N i|) :=
              mul_pos (by linarith [hb_bounds.1]) (by linarith)
            linarith
          linarith [mul_pos hu_pos hpos_expr, hdiff_id]
    by_cases hi2 : i = N - 2
    · -- Case i = N - 2: D' = Dval N (N - 2) ∈ (-1, 0), strictly above Dord N (N - 2)
      rw [hD'.2.1 hi2, hi2]
      have ⟨hD1, hD2⟩ := Dval_N_sub_two_bounds hN heven
      have hDord : Dord N (N - 2) < -28 / 10 := (Dord_bounds hN (by omega : N - 2 < N)).2
      by_cases hjN : j = N
      · rw [hjN, cval_N_plus_one]
        have hsigN : sigma N = 1 := sigma_even heven
        have hsigN2 : sigma (N - 2) = 1 := by
          obtain ⟨k, hk⟩ := heven; exact sigma_even ⟨k - 1, by omega⟩
        have hsigN1 : sigma (N - 1) = -1 := by
          obtain ⟨k, hk⟩ := heven; exact sigma_odd ⟨k - 1, by omega⟩
        have hcN1_neg : cval N (N - 2 + 1) < 0 := by
          rw [show N - 2 + 1 = N - 1 by omega, (cval_sign_abs hN (by omega : N - 1 ≤ N)).1,
            hsigN1, neg_one_mul]
          linarith [(cval_sign_abs hN (by omega : N - 1 ≤ N)).2]
        have hcN_gt : cval N (N - 2) < cval N N := by
          rw [(cval_sign_abs hN (le_refl N)).1, hsigN, one_mul,
              (cval_sign_abs hN (by omega : N - 2 ≤ N)).1, hsigN2, one_mul]
          have := abs_cval_ratio_ge hN (by omega : N - 2 ≤ N) (le_refl N)
          rw [show N - (N - 2) = 2 by omega] at this
          nlinarith [(cval_sign_abs hN (by omega : N - 2 ≤ N)).2]
        nlinarith
      · -- j < N and j ≠ N - 2 implies c_j < c_{N-2}
        have hcj_lt : cval N j < cval N (N - 2) := by
          obtain ⟨hsj, habsj⟩ := cval_sign_abs hN hj
          have hsigN2 : sigma (N - 2) = 1 := by
            obtain ⟨k, hk⟩ := heven; exact sigma_even ⟨k - 1, by omega⟩
          have hcN2_eq : cval N (N - 2) = |cval N (N - 2)| := by
            conv_lhs => rw [(cval_sign_abs hN (by omega : N - 2 ≤ N)).1, hsigN2, one_mul]
          rcases Nat.even_or_odd j with hej | hoj
          · rw [hsj, sigma_even hej, one_mul, hcN2_eq]
            have hlt : j + 1 ≤ N - 2 := by
              obtain ⟨k1, hk1⟩ := heven; obtain ⟨k2, hk2⟩ := hej; omega
            have := abs_cval_ratio_ge hN (by omega : j ≤ N - 2) (by omega : N - 2 ≤ N)
            have hpow : (29 / 10 : ℚ) ≤ (29 / 10 : ℚ) ^ (N - 2 - j) :=
              calc (29 / 10 : ℚ) = (29 / 10 : ℚ) ^ 1 := by ring
                _ ≤ (29 / 10 : ℚ) ^ (N - 2 - j) := pow_le_pow_right₀ (by norm_num) (by omega)
            nlinarith
          · rw [hsj, sigma_odd hoj, neg_one_mul, hcN2_eq]
            linarith [(cval_sign_abs hN (by omega : N - 2 ≤ N)).2]
        have hbase := hord_ineq (Dord N (N - 2)) (by rw [← hi2, sub_self, abs_zero]; linarith)
        rw [hi2] at hbase
        nlinarith
    · -- Ordinary case i < N, i ≠ N - 2
      exact hord_ineq D' (hD'.1 ⟨hilt, hi2⟩)

/-! ### Local phase coordinates and elementary step slope bounds -/

/-- Phase scale sequence `B_0 = τ`, `B_{i+1} = D_i * B_i`. -/
def Bval (N : ℕ) (tau : ℚ) : ℕ → ℚ
  | 0 => tau
  | i + 1 => Dval N i * Bval N tau i

lemma Bval_N_plus_one {N : ℕ} (hN : 10 ≤ N) (heven : Even N) (tau : ℚ) :
    Bval N tau (N + 1) = tau := by
  have hgen : ∀ k : ℕ, Bval N tau k = ((List.range k).map (Dval N)).prod * tau := by
    intro k
    induction k with
    | zero => simp [Bval]
    | succ k ih =>
      rw [Bval, ih, List.range_succ, List.map_append, List.prod_append, List.map_singleton,
        List.prod_singleton]
      ring
  rw [hgen (N + 1), prod_Dval_eq_one hN heven, one_mul]

/-- Local affine piece of `Q(q, r) = l*q + k*r + h`. -/
structure QPiece where
  l : ℚ
  k : ℚ
  h : ℚ
deriving DecidableEq, Repr

/-- Local `F_i` affine piece corresponding to a `QPiece` at phase `i` with `β`. -/
def localFPiece (N : ℕ) (tau : ℚ) (i : ℕ) (β : ℚ) (p : QPiece) : Aff2 :=
  let a := Dval N i * (1 - β) * p.l
  let b := Dval N i * (1 + (1 - β) * (p.k - p.l))
  let c := cval N (i + 1) + Bval N tau (i + 1) * (1 - β) * p.h - (a + b) * cval N i
  ⟨a, b, c⟩

/-- Local `H_i` affine piece at phase `i` with `β`. -/
def localHPiece (N : ℕ) (tau : ℚ) (i : ℕ) (β : ℚ) : Aff2 :=
  let d := Dval N i / (1 - β)
  let e := -β / (1 - β)
  let c := cval N (i + 1) - d * cval N i - e * cval N (i + 1)
  ⟨d, e, c⟩

/-- Exact phase-transition coordinate identity (`clock.md` "Local formulas"). -/
theorem local_step_identity (N : ℕ) (tau : ℚ) (i : ℕ) (β : ℚ) (hβ : 1 - β ≠ 0)
    (p : QPiece) (hB : Bval N tau i ≠ 0) (hD : Dval N i ≠ 0) (y z : ℝ) :
    let q := (y - z) / (Bval N tau i : ℝ)
    let r := (z - (cval N i : ℝ)) / (Bval N tau i : ℝ)
    let t := (localFPiece N tau i β p).eval (y, z)
    let z' := (localHPiece N tau i β).eval (z, t)
    let q' := (t - z') / (Bval N tau (i + 1) : ℝ)
    let r' := (z' - (cval N (i + 1) : ℝ)) / (Bval N tau (i + 1) : ℝ)
    let Qval := (p.l : ℝ) * q + (p.k : ℝ) * r + (p.h : ℝ)
    q' = Qval ∧ r' = r - (β : ℝ) * Qval := by
  have hβr : (1 - (β : ℝ)) ≠ 0 := by exact_mod_cast hβ
  have hBr : (Bval N tau i : ℝ) ≠ 0 := by exact_mod_cast hB
  have hDr : (Dval N i : ℝ) ≠ 0 := by exact_mod_cast hD
  have hB1 : (Bval N tau (i + 1) : ℝ) = (Dval N i : ℝ) * (Bval N tau i : ℝ) := by
    simp [Bval]
  have ht_eq : (localFPiece N tau i β p).eval (y, z) =
      (cval N (i + 1) : ℝ) + (Bval N tau (i + 1) : ℝ) *
        ((z - (cval N i : ℝ)) / (Bval N tau i : ℝ) +
          (1 - (β : ℝ)) * ((p.l : ℝ) * ((y - z) / (Bval N tau i : ℝ)) +
            (p.k : ℝ) * ((z - (cval N i : ℝ)) / (Bval N tau i : ℝ)) + (p.h : ℝ))) := by
    simp only [localFPiece, Aff2.eval]
    push_cast
    rw [hB1]
    field_simp [hBr]
    ring
  have hz'_eq : (localHPiece N tau i β).eval (z, (localFPiece N tau i β p).eval (y, z)) =
      (cval N (i + 1) : ℝ) +
        ((Dval N i : ℝ) * (z - (cval N i : ℝ)) -
          (β : ℝ) * ((localFPiece N tau i β p).eval (y, z) - (cval N (i + 1) : ℝ))) /
        (1 - (β : ℝ)) := by
    simp only [localHPiece, Aff2.eval]
    push_cast
    field_simp [hβr]
    ring
  dsimp only
  rw [hz'_eq, ht_eq, hB1]
  constructor
  · field_simp [hβr, hBr, hDr]; ring
  · field_simp [hβr, hBr, hDr]; ring

/-- Slope bounds for `localFPiece` on an ordinary phase (`2.8 < |D_i| < 3.2`, `β = 2/5`). -/
lemma localFPiece_slopes_ordinary {N i : ℕ} (hN : 10 ≤ N) (hi : i < N) (hi2 : i ≠ N - 2)
    (p : QPiece)
    (hp : ((-1 / 3 : ℚ) ≤ p.l ∧ p.l ≤ 3 / 2 ∧ p.k = 0) ∨
          (p.l = 1 ∧ |p.k| ≤ 1 / (1000 * (N : ℚ)))) :
    let f := localFPiece N 1 i (2 / 5) p
    f.a < 1 ∧ f.b < 0 ∧ |f.a + f.b - Dord N i| ≤ uParam N / 10 := by
  have ⟨hD1, hD2⟩ := Dord_bounds hN hi
  have hDval : Dval N i = Dord N i := by simp [Dval, show i ≠ N by omega, hi2]
  have hβ : (1 : ℚ) - 2 / 5 = 3 / 5 := by norm_num
  have hsum : (localFPiece N 1 i (2 / 5) p).a + (localFPiece N 1 i (2 / 5) p).b =
      Dord N i * (1 + (3 / 5 : ℚ) * p.k) := by
    simp only [localFPiece, hDval, hβ]; ring
  rcases hp with ⟨hl1, hl2, hk⟩ | ⟨hl, hk⟩
  · refine ⟨?_, ?_, ?_⟩
    · simp only [localFPiece, hDval, hβ, hk]
      nlinarith
    · simp only [localFPiece, hDval, hβ, hk]
      nlinarith
    · rw [hsum, hk]; simp [show 0 ≤ uParam N / 10 by unfold uParam; positivity]
  · have hk_bound : |p.k| ≤ uParam N / 100 := by
      unfold uParam
      have : 1 / (1000 * (N : ℚ)) = (1 / (10 * (N : ℚ))) / 100 := by ring
      linarith
    refine ⟨?_, ?_, ?_⟩
    · simp only [localFPiece, hDval, hβ, hl]; linarith
    · simp only [localFPiece, hDval, hβ, hl]
      have hk_ge : -1 / 1000 ≤ p.k := by
        have h1 : (10 : ℚ) ≤ (N : ℚ) := by exact_mod_cast hN
        have := (abs_le.1 hk).1
        have h2 : 1 / (1000 * (N : ℚ)) ≤ 1 / 1000 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
        linarith
      nlinarith
    · rw [hsum]
      have : |Dord N i * (1 + 3 / 5 * p.k) - Dord N i| = |Dord N i| * (3 / 5) * |p.k| := by
        have heq : Dord N i * (1 + 3 / 5 * p.k) - Dord N i = Dord N i * (3 / 5 * p.k) := by ring
        rw [heq, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℚ) < 3 / 5)]
        ring
      rw [this]
      have hDabs : |Dord N i| < 32 / 10 := by rw [abs_of_neg (by linarith)]; linarith
      have hu_pos : 0 < uParam N := by unfold uParam; positivity
      nlinarith [abs_nonneg p.k]

/-- Slope bounds for `localFPiece` with `l = 1, k = 0` and ANY `0 < β < 1/2`. -/
lemma localFPiece_slopes_hold {N i : ℕ} (hN : 10 ≤ N) (hi : i < N) (hi2 : i ≠ N - 2)
    {β : ℚ} (hβ1 : 0 < β) (hβ2 : β < 1 / 2) :
    let f := localFPiece N 1 i β ⟨1, 0, 0⟩
    f.a < 1 ∧ f.b < 0 ∧ |f.a + f.b - Dord N i| ≤ uParam N / 10 := by
  have ⟨hD1, hD2⟩ := Dord_bounds hN hi
  have hDval : Dval N i = Dord N i := by simp [Dval, show i ≠ N by omega, hi2]
  refine ⟨?_, ?_, ?_⟩
  · simp only [localFPiece, hDval]; nlinarith
  · simp only [localFPiece, hDval]; nlinarith
  · have : (localFPiece N 1 i β ⟨1, 0, 0⟩).a + (localFPiece N 1 i β ⟨1, 0, 0⟩).b = Dord N i := by
      simp only [localFPiece, hDval]; ring
    rw [this, sub_self, abs_zero]
    unfold uParam; positivity

/-- Slope bounds for `localHPiece` for all `i ≤ N` and `0 < β < 1/2`. -/
lemma localHPiece_slopes {N i : ℕ} (hN : 10 ≤ N) (heven : Even N) (hi : i ≤ N)
    {β : ℚ} (hβ1 : 0 < β) (hβ2 : β < 1 / 2) (hβN : i = N → β = 1 / 4) :
    let h := localHPiece N 1 i β
    h.a < 1 ∧ -1 < h.b ∧ h.b < 0 := by
  have h1β : 0 < 1 - β := by linarith
  refine ⟨?_, ?_, ?_⟩
  · simp only [localHPiece]
    rw [div_lt_one h1β]
    by_cases hiN : i = N
    · rw [hiN, hβN hiN, show Dval N N = 1 / 2 by simp [Dval]]; norm_num
    · by_cases hi2 : i = N - 2
      · rw [hi2]
        have := (Dval_N_sub_two_bounds hN heven).2
        linarith
      · have hDval : Dval N i = Dord N i := by simp [Dval, hiN, hi2]
        rw [hDval]; linarith [(Dord_bounds hN (by omega : i < N)).2]
  · simp only [localHPiece]
    rw [lt_div_iff₀ h1β]; linarith
  · simp only [localHPiece]
    exact div_neg_of_neg_of_pos (by linarith) h1β

/-- Slope bounds for the three trailing phases `N - 2`, `N - 1`, `N`. -/
lemma localFPiece_slopes_tail {N : ℕ} (hN : 10 ≤ N) (heven : Even N) :
    let f1 := localFPiece N 1 (N - 2) (2 / 5) ⟨1, 0, 0⟩
    let f2 := localFPiece N 1 (N - 1) (2 / 5) ⟨1, 0, 0⟩
    let f3 := localFPiece N 1 N (1 / 4) ⟨2, 0, 0⟩
    (f1.a < 1 ∧ f1.b < 0 ∧ f1.a + f1.b = Dval N (N - 2)) ∧
    (f2.a < 1 ∧ f2.b < 0 ∧ f2.a + f2.b = Dval N (N - 1)) ∧
    (f3.a < 1 ∧ f3.b < 0 ∧ f3.a + f3.b = Dval N N) := by
  have ⟨hD2_1, hD2_2⟩ := Dval_N_sub_two_bounds hN heven
  have hD1_eq : Dval N (N - 1) = Dord N (N - 1) := by
    simp [Dval, show N - 1 ≠ N by omega, show N - 1 ≠ N - 2 by omega]
  have ⟨_, hD1_2⟩ := Dord_bounds hN (by omega : N - 1 < N)
  have hD0_eq : Dval N N = 1 / 2 := by simp [Dval]
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · simp only [localFPiece]; nlinarith
  · simp only [localFPiece]; nlinarith
  · simp only [localFPiece]; ring
  · simp only [localFPiece, hD1_eq]; nlinarith
  · simp only [localFPiece, hD1_eq]; nlinarith
  · simp only [localFPiece]; ring
  · simp only [localFPiece, hD0_eq]; norm_num
  · simp only [localFPiece, hD0_eq]; norm_num
  · simp only [localFPiece]; ring

end ScalarMpc.Clock
