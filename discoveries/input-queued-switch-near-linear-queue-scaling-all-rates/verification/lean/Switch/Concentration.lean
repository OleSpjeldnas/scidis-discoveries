import Switch.Statements
import Mathlib.Probability.Moments.Basic
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Measure.Real

/-! # Cut concentration (Section 1.3) -/

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace Switch

namespace Conc

/-- Arrival indicator as a real number. -/
def ind {n : ℕ} (e : ℕ × Fin n × Fin n) (ω : Om n) : ℝ := ((ω e).toNat : ℝ)

lemma exp_quad (s : ℝ) (hs : |s| ≤ 1 / 10) : Real.exp s - 1 - s ≤ 0.52 * s ^ 2 := by
  have h := Real.exp_bound (x := s) (by linarith) (n := 4) (by norm_num)
  have h1 := (abs_le.mp h).2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h1
  norm_num at h1
  have h3 : s ^ 3 ≤ s ^ 2 / 10 := by
    have := (abs_le.mp hs).2
    nlinarith [sq_nonneg s]
  have h4 : |s| ^ 4 ≤ s ^ 2 / 100 := by
    have h0 := abs_nonneg s
    have : |s| ^ 2 ≤ 1 / 100 := by nlinarith
    calc |s| ^ 4 = |s| ^ 2 * |s| ^ 2 := by ring
      _ ≤ |s| ^ 2 * (1 / 100) := by gcongr
      _ = s ^ 2 / 100 := by rw [sq_abs]; ring
  have h4' : s ^ 4 ≤ s ^ 2 / 100 := by
    have : |s| ^ 4 = s ^ 4 := by rw [← abs_pow, abs_of_nonneg (by positivity)]
    linarith
  norm_num
  nlinarith [sq_nonneg s]

lemma exp_ind {n : ℕ} (e : ℕ × Fin n × Fin n) (ω : Om n) (s : ℝ) :
    Real.exp (s * ind e ω) = 1 + ind e ω * (Real.exp s - 1) := by
  unfold ind
  cases ω e <;> simp

section
variable {n : ℕ} {lam : Fin n → Fin n → ℝ}

lemma integrable_ind (hP : ProbToolsStatement) (e : ℕ × Fin n × Fin n) :
    Integrable (ind e) (mu lam) := by
  refine (hP n lam).2.1 e.1 (e.1 + 1) _ fun ω ω' h => ?_
  have := h e.1 le_rfl (Nat.lt_succ_self _) e.2.1 e.2.2
  simp only [ind]
  exact congrArg (fun b : Bool => (b.toNat : ℝ)) this

lemma mgf_ind_le (hP : ProbToolsStatement) (hA : Adm lam) (e : ℕ × Fin n × Fin n) (s : ℝ) :
    mgf (ind e) (mu lam) s ≤ Real.exp (lam e.2.1 e.2.2 * (Real.exp s - 1)) := by
  have hm : ∫ ω, ind e ω ∂(mu lam) = lam e.2.1 e.2.2 := (hP n lam).2.2.2.1 hA e.1 e.2.1 e.2.2
  unfold mgf
  simp only [exp_ind]
  rw [integral_add (integrable_const _) ((integrable_ind hP e).mul_const _), integral_mul_const, hm]
  simp only [integral_const, probReal_univ, smul_eq_mul, mul_one]
  linarith [Real.add_one_le_exp (lam e.2.1 e.2.2 * (Real.exp s - 1))]

lemma mgf_sum_le (hP : ProbToolsStatement) (hA : Adm lam) (E : Finset (ℕ × Fin n × Fin n)) (s : ℝ) :
    mgf (∑ e ∈ E, ind e) (mu lam) s ≤
      Real.exp ((∑ e ∈ E, lam e.2.1 e.2.2) * (Real.exp s - 1)) := by
  have hI : iIndepFun (fun (e : ℕ × Fin n × Fin n) => ind e) (mu lam) :=
    (hP n lam).2.2.2.2.comp (fun _ b => ((b.toNat : ℕ) : ℝ)) (fun _ => measurable_of_countable _)
  have hmeas : ∀ e : ℕ × Fin n × Fin n, Measurable (ind e) := fun e =>
    (measurable_of_countable (fun b : Bool => ((b.toNat : ℕ) : ℝ))).comp (measurable_pi_apply e)
  rw [hI.mgf_sum hmeas, Finset.sum_mul, Real.exp_sum]
  gcongr with e _
  · exact fun _ _ => mgf_nonneg
  · exact mgf_ind_le hP hA e s

lemma integrable_exp_sum (hP : ProbToolsStatement) (E : Finset (ℕ × Fin n × Fin n)) (s : ℝ) :
    Integrable (fun ω => Real.exp (s * (∑ e ∈ E, ind e) ω)) (mu lam) := by
  refine (hP n lam).2.1 0 (E.sup (fun e => e.1) + 1) _ fun ω ω' h => ?_
  have : (∑ e ∈ E, ind e) ω = (∑ e ∈ E, ind e) ω' := by
    simp only [Finset.sum_apply]
    refine Finset.sum_congr rfl fun e he => ?_
    have := h e.1 (Nat.zero_le _) (Nat.lt_succ_of_le (Finset.le_sup (f := fun e => e.1) he)) e.2.1 e.2.2
    simp only [ind]
    exact congrArg (fun b : Bool => (b.toNat : ℝ)) this
  simp only [this]

/-- Two-sided Bernstein tail with a free slope `s ∈ [0, 1/10]`; deviation `s V`. -/
lemma tail (hP : ProbToolsStatement) (hA : Adm lam) (E : Finset (ℕ × Fin n × Fin n)) (s V : ℝ)
    (hs0 : 0 ≤ s) (hs : s ≤ 1 / 10) (hV : ∑ e ∈ E, lam e.2.1 e.2.2 ≤ V) :
    (mu lam).real {ω | s * V < |(∑ e ∈ E, ind e) ω - ∑ e ∈ E, lam e.2.1 e.2.2|} ≤
      2 * Real.exp (-(0.48 * s ^ 2 * V)) := by
  set m := ∑ e ∈ E, lam e.2.1 e.2.2 with hm
  have hm0 : 0 ≤ m := Finset.sum_nonneg fun e _ => hA.nonneg _ _
  have key : ∀ u : ℝ, |u| ≤ 1 / 10 → m * (Real.exp u - 1 - u) ≤ V * (0.52 * u ^ 2) := fun u hu =>
    mul_le_mul hV (exp_quad u hu) (by linarith [Real.add_one_le_exp u]) (hm0.trans hV)
  have h1 : (mu lam).real {ω | m + s * V ≤ (∑ e ∈ E, ind e) ω} ≤
      Real.exp (-(0.48 * s ^ 2 * V)) := by
    refine (measure_ge_le_exp_mul_mgf _ hs0 (integrable_exp_sum hP E s)).trans ?_
    refine (mul_le_mul_of_nonneg_left (mgf_sum_le hP hA E s) (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add, Real.exp_le_exp]
    have := key s (by rwa [abs_of_nonneg hs0])
    rw [← hm]; nlinarith
  have h2 : (mu lam).real {ω | (∑ e ∈ E, ind e) ω ≤ m - s * V} ≤
      Real.exp (-(0.48 * s ^ 2 * V)) := by
    refine (measure_le_le_exp_mul_mgf _ (neg_nonpos.mpr hs0) (integrable_exp_sum hP E (-s))).trans ?_
    refine (mul_le_mul_of_nonneg_left (mgf_sum_le hP hA E (-s)) (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add, Real.exp_le_exp]
    have := key (-s) (by rwa [abs_neg, abs_of_nonneg hs0])
    rw [← hm]; nlinarith
  have hsub : {ω | s * V < |(∑ e ∈ E, ind e) ω - m|} ⊆
      {ω | m + s * V ≤ (∑ e ∈ E, ind e) ω} ∪ {ω | (∑ e ∈ E, ind e) ω ≤ m - s * V} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
    rcases lt_abs.mp hω with h | h
    · left; linarith
    · right; linarith
  calc _ ≤ _ := measureReal_mono hsub
    _ ≤ _ := measureReal_union_le _ _
    _ ≤ _ := by linarith

/-! ### Rectangles -/

/-- The (slot, pair) triples counted by a rectangle. -/
def box (mask : Fin n → Fin n → Bool) (T : Finset ℕ) (C S : Finset (Port n)) :
    Finset (ℕ × Fin n × Fin n) :=
  T ×ˢ (Finset.univ.filter fun p : Fin n × Fin n =>
    (Sum.inl p.1 ∈ S ∧ Sum.inr p.2 ∈ C \ S) ∧ mask p.1 p.2 = true)

lemma sum_box (mask : Fin n → Fin n → Bool) (T : Finset ℕ) (C S : Finset (Port n))
    (g : ℕ × Fin n × Fin n → ℝ) :
    ∑ e ∈ box mask T C S, g e =
      rect (fun i j => if mask i j then ∑ r ∈ T, g (r, i, j) else 0) C S := by
  unfold box rect
  rw [Finset.sum_product_right, Finset.sum_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases h : Sum.inl i ∈ S ∧ Sum.inr j ∈ C \ S <;> by_cases h' : mask i j = true <;> simp [h, h']

lemma rect_countOn (mask : Fin n → Fin n → Bool) (T : Finset ℕ) (C S : Finset (Port n)) (ω : Om n) :
    rect (fun i j => (countOn mask T ω i j : ℝ)) C S = (∑ e ∈ box mask T C S, ind e) ω := by
  rw [Finset.sum_apply, sum_box mask T C S (fun e => ind e ω)]
  congr 1
  funext i j
  by_cases h : mask i j = true <;> simp [countOn, maskN, ind, h]

lemma rect_mean (mask : Fin n → Fin n → Bool) (T : Finset ℕ) (C S : Finset (Port n)) :
    ∑ e ∈ box mask T C S, lam e.2.1 e.2.2 = (T.card : ℝ) * rect (masked lam mask) C S := by
  rw [sum_box mask T C S (fun e => lam e.2.1 e.2.2)]
  unfold rect
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : mask i j = true <;> simp [masked, h]

lemma rect_nonneg {Q : Fin n → Fin n → ℝ} (hQ : ∀ i j, 0 ≤ Q i j) (C S : Finset (Port n)) :
    0 ≤ rect Q C S :=
  Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by split_ifs <;> simp [hQ]

lemma rect_empty (Q : Fin n → Fin n → ℝ) (C : Finset (Port n)) : rect Q C ∅ = 0 := by simp [rect]

lemma rect_self (Q : Fin n → Fin n → ℝ) (C : Finset (Port n)) : rect Q C C = 0 := by simp [rect]

lemma masked_nonneg (hA : Adm lam) (mask : Fin n → Fin n → Bool) (i j) : 0 ≤ masked lam mask i j := by
  unfold masked; split_ifs <;> simp [hA.nonneg]

/-- Tail for one rectangle. -/
lemma tail_rect (hP : ProbToolsStatement) (hA : Adm lam) (D : ClassData lam) (T : Finset ℕ) (t : ℕ)
    (H D' : ℝ) (hT : T.card ≤ t) (ht : 0 < t) (hD0 : 0 ≤ D') (hD : D' ≤ t)
    (hH : 5000 * t * H / D.kap ≤ D' ^ 2) (C S : Finset (Port n)) :
    (mu lam).real {ω | D' / 10 * cutw D.Q C S <
        |rect (fun i j => (countOn D.mask T ω i j : ℝ)) C S - T.card * rect D.Q C S|} ≤
      2 * Real.exp (-(24 * H * (cutw D.Q C S / D.kap))) := by
  have ht' : (0:ℝ) < t := by exact_mod_cast ht
  have hr := rect_nonneg (masked_nonneg hA D.mask) C S
  have hr' := rect_nonneg (masked_nonneg hA D.mask) C (C \ S)
  have hb : rect D.Q C S ≤ cutw D.Q C S := by unfold cutw; linarith
  have hb0 : 0 ≤ cutw D.Q C S := hr.trans hb
  have h := tail hP hA (box D.mask T C S) (D' / (10 * t)) (t * cutw D.Q C S) (by positivity)
    (by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith)
    (by
      rw [rect_mean]
      exact mul_le_mul (by exact_mod_cast hT) hb hr ht'.le)
  rw [rect_mean] at h
  have e1 : D' / (10 * t) * (t * cutw D.Q C S) = D' / 10 * cutw D.Q C S := by field_simp
  rw [e1] at h
  simp only [rect_countOn]
  refine h.trans ?_
  have hk := D.kap_pos
  have e2 : 0.48 * (D' / (10 * t)) ^ 2 * (t * cutw D.Q C S) =
      D' ^ 2 * (0.0048 * cutw D.Q C S / t) := by field_simp; ring
  have e3 : 24 * H * (cutw D.Q C S / D.kap) =
      5000 * t * H / D.kap * (0.0048 * cutw D.Q C S / t) := by field_simp; ring
  have : 24 * H * (cutw D.Q C S / D.kap) ≤ 0.48 * (D' / (10 * t)) ^ 2 * (t * cutw D.Q C S) := by
    rw [e2, e3]
    exact mul_le_mul_of_nonneg_right hH (by positivity)
  have := Real.exp_le_exp.mpr (neg_le_neg this)
  linarith

end

/-! ### Union bound -/

lemma one_le_Lam {n : ℕ} (hn : 1 ≤ n) : 1 ≤ Lam n := by
  have : (1:ℝ) ≤ n := by exact_mod_cast hn
  have := Real.log_nonneg (by linarith : (1:ℝ) ≤ 2 * n)
  unfold Lam; linarith

lemma exp_neg_20 (H : ℝ) (hH : 1 ≤ H) : Real.exp (-(20 * H)) ≤ 1 / 2 := by
  have : Real.exp (-(20 * H)) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
  have h2 : Real.exp (-1) ≤ 1 / 2 := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    linarith [Real.add_one_le_exp (1:ℝ)]
  linarith

/-- Weighted sum over the proper cuts of one cell. -/
lemma sum_cuts (hC : CutCountStatement) {n : ℕ} (hn : 1 ≤ n) (Q : Fin n → Fin n → ℝ)
    (hQ : ∀ i j, 0 ≤ Q i j) (C : Finset (Port n)) (kap H : ℝ) (hk : 0 < kap) (hH : Lam n ≤ H)
    (hconn : ∀ S ⊆ C, S.Nonempty → S ≠ C → kap ≤ cutw Q C S) :
    ∑ S ∈ C.powerset.filter (fun S => S.Nonempty ∧ S ≠ C),
      2 * Real.exp (-(24 * H * (cutw Q C S / kap))) ≤ 4 * Real.exp (-(20 * H)) := by
  classical
  have hH1 : 1 ≤ H := (one_le_Lam hn).trans hH
  set P := C.powerset.filter (fun S => S.Nonempty ∧ S ≠ C) with hPdef
  set f : Finset (Port n) → ℕ := fun S => ⌊cutw Q C S / kap⌋₊ with hf
  set M := P.sup f + 1 with hM
  have hq : ∀ S ∈ P, 1 ≤ cutw Q C S / kap := by
    intro S hS
    simp only [hPdef, Finset.mem_filter, Finset.mem_powerset] at hS
    rw [le_div_iff₀ hk, one_mul]
    exact hconn S hS.1 hS.2.1 hS.2.2
  have hmaps : ∀ S ∈ P, f S ∈ Finset.Ico 1 M := by
    intro S hS
    rw [Finset.mem_Ico]
    exact ⟨Nat.le_floor (by simpa using hq S hS), Nat.lt_succ_of_le (Finset.le_sup hS)⟩
  have hx0 := Real.exp_pos (-(20 * H))
  have hx := exp_neg_20 H hH1
  set x := Real.exp (-(20 * H)) with hxdef
  have hband : ∀ k ∈ Finset.Ico 1 M, ∑ S ∈ P.filter (fun S => f S = k),
      2 * Real.exp (-(24 * H * (cutw Q C S / kap))) ≤ 2 * x ^ k := by
    intro k hk1
    have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk1).1
    have hk1' : (1:ℝ) ≤ k := by exact_mod_cast hk1
    have hterm : ∀ S ∈ P.filter (fun S => f S = k),
        2 * Real.exp (-(24 * H * (cutw Q C S / kap))) ≤ 2 * Real.exp (-(24 * H * k)) := by
      intro S hS
      obtain ⟨hS, hfk⟩ := Finset.mem_filter.mp hS
      have : (k:ℝ) ≤ cutw Q C S / kap := by
        rw [← hfk]; exact Nat.floor_le (by linarith [hq S hS])
      have : 24 * H * k ≤ 24 * H * (cutw Q C S / kap) := by gcongr
      have := Real.exp_le_exp.mpr (neg_le_neg this)
      linarith
    have hcard : (((P.filter (fun S => f S = k)).card : ℕ) : ℝ) ≤ Real.exp (4 * k * H) := by
      have hc := hC n hn Q C kap hQ hk hconn (2 * k + 2) (by omega)
      have hsub : P.filter (fun S => f S = k) ⊆
          C.powerset.filter (fun S => cutw Q C S ≤ ((2 * k + 2 : ℕ) : ℝ) * kap / 2) := by
        intro S hS
        obtain ⟨hS, hfk⟩ := Finset.mem_filter.mp hS
        refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hS).1, ?_⟩
        have h := Nat.lt_floor_add_one (cutw Q C S / kap)
        change cutw Q C S / kap < (f S : ℝ) + 1 at h
        rw [hfk, div_lt_iff₀ hk] at h
        push_cast
        linarith
      have h1 : (((P.filter (fun S => f S = k)).card : ℕ) : ℝ) ≤ _ :=
        Nat.cast_le.mpr (Finset.card_le_card hsub)
      refine h1.trans (hc.trans (Real.exp_le_exp.mpr ?_))
      push_cast
      calc (2 * (k:ℝ) + 2) * Lam n ≤ (2 * (k:ℝ) + 2) * H := by gcongr
        _ ≤ 4 * k * H := by nlinarith
    calc _ ≤ ∑ S ∈ P.filter (fun S => f S = k), 2 * Real.exp (-(24 * H * k)) :=
          Finset.sum_le_sum hterm
      _ = ((P.filter (fun S => f S = k)).card : ℝ) * (2 * Real.exp (-(24 * H * k))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ Real.exp (4 * k * H) * (2 * Real.exp (-(24 * H * k))) := by gcongr
      _ = 2 * x ^ k := by
          rw [hxdef, ← Real.exp_nat_mul, mul_left_comm, ← Real.exp_add]
          congr 2; ring
  have hgeom : ∀ N : ℕ, ∑ k ∈ Finset.range N, x ^ k ≤ 2 := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ', pow_zero]
      simp only [pow_succ]
      rw [← Finset.sum_mul]
      have : 0 ≤ ∑ k ∈ Finset.range N, x ^ k := Finset.sum_nonneg fun _ _ => by positivity
      nlinarith
  calc _ = ∑ k ∈ Finset.Ico 1 M, ∑ S ∈ P.filter (fun S => f S = k),
        2 * Real.exp (-(24 * H * (cutw Q C S / kap))) := (Finset.sum_fiberwise_of_maps_to hmaps _).symm
    _ ≤ ∑ k ∈ Finset.Ico 1 M, 2 * x ^ k := Finset.sum_le_sum hband
    _ = 2 * x * ∑ k ∈ Finset.range (M - 1), x ^ k := by
        rw [Finset.sum_Ico_eq_sum_range, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [pow_add]; ring
    _ ≤ 2 * x * 2 := by gcongr; exact hgeom _
    _ = 4 * x := by ring

end Conc

open Conc in
theorem concentration (hC : CutCountStatement) (hP : ProbToolsStatement) : ConcentrationStatement := by
  classical
  intro n hn lam hA D T t H D' hT hH hD0 hD hbig
  have hH1 : 1 ≤ H := (one_le_Lam hn).trans hH
  set bad : ℕ → Finset (Port n) → Set (Om n) := fun c S =>
    {ω | D' / 10 * cutw D.Q (cell D.part c) S <
      |rect (fun i j => (countOn D.mask T ω i j : ℝ)) (cell D.part c) S -
        T.card * rect D.Q (cell D.part c) S|} with hbad
  set P : ℕ → Finset (Finset (Port n)) := fun c =>
    (cell D.part c).powerset.filter (fun S => S.Nonempty ∧ S ≠ cell D.part c) with hPd
  set L : Finset ℕ := Finset.univ.image D.part with hL
  have hsub : {ω | ¬ Good D (T.card : ℝ) D' (countOn D.mask T ω)} ⊆
      ⋃ c ∈ L, ⋃ S ∈ P c, bad c S := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Good, not_forall, not_le] at hω
    obtain ⟨c, S, hS, h⟩ := hω
    have hne : S.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      rintro rfl
      simp [cutw, rect_empty, rect_self] at h
    have hneC : S ≠ cell D.part c := by
      rintro rfl
      simp [cutw, rect_empty, rect_self] at h
    simp only [Set.mem_iUnion]
    refine ⟨c, ?_, S, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hS, hne, hneC⟩, h⟩
    obtain ⟨v, hv⟩ := hne
    exact Finset.mem_image.mpr ⟨v, Finset.mem_univ _, (Finset.mem_filter.mp (hS hv)).2⟩
  rcases Nat.eq_zero_or_pos t with ht | ht
  · subst ht
    have hT0 : T = ∅ := Finset.card_eq_zero.mp (by omega)
    have hD' : D' = 0 := le_antisymm (by simpa using hD) hD0
    have : {ω | ¬ Good D (T.card : ℝ) D' (countOn D.mask T ω)} = ∅ := by
      ext ω
      simp [Good, hT0, hD', countOn, maskN, rect]
    rw [this]
    simpa using (Real.exp_pos _).le
  have hcell : ∀ c, (mu lam).real (⋃ S ∈ P c, bad c S) ≤ 4 * Real.exp (-(20 * H)) := fun c =>
    (measureReal_biUnion_finset_le _ _).trans <|
      (Finset.sum_le_sum fun S _ => tail_rect hP hA D T t H D' hT ht hD0 hD hbig _ S).trans <|
        sum_cuts hC hn D.Q (masked_nonneg hA D.mask) _ D.kap H D.kap_pos hH (D.conn c)
  have hcard : (L.card : ℝ) ≤ Real.exp H := by
    have h1 : L.card ≤ 2 * n := by
      refine Finset.card_image_le.trans ?_
      simp [Fintype.card_sum]; omega
    have h2 : (L.card : ℝ) ≤ 2 * n := by exact_mod_cast h1
    have hn' : (0:ℝ) < 2 * n := by
      have : (1:ℝ) ≤ n := by exact_mod_cast hn
      linarith
    refine h2.trans ?_
    rw [← Real.exp_log hn']
    refine Real.exp_le_exp.mpr ?_
    unfold Lam at hH; linarith
  have h4 : (4:ℝ) ≤ Real.exp (7 * H) := by linarith [Real.add_one_le_exp (7 * H)]
  calc _ ≤ _ := measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ ∑ c ∈ L, (mu lam).real (⋃ S ∈ P c, bad c S) := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ c ∈ L, 4 * Real.exp (-(20 * H)) := Finset.sum_le_sum fun c _ => hcell c
    _ = L.card * (4 * Real.exp (-(20 * H))) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ Real.exp H * (Real.exp (7 * H) * Real.exp (-(20 * H))) := by gcongr
    _ = Real.exp (-(12 * H)) := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring

end Switch
