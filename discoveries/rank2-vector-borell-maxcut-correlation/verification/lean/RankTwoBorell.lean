import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

namespace RankTwoBorell
def b : ℚ := 309/500
def a : ℚ := 617/1000
-- Rational intervals. Round every positive term down once, before summing.
def scale : ℕ := 10^95
def den : ℕ := 10^70
def lo : ℕ := 6171263244078255047513881640529479696466579979242455324595935802715254
def ql : ℚ := (lo : ℚ)/den
def qu : ℚ := ((lo+1 : ℕ) : ℚ)/den
def al : ℚ := 9349422282617332363211799290375930992822751738249768502787919783443566 / (den : ℚ)
def au : ℚ := 9349422282617332363211799290375930992822751738249768502787919783443568 / (den : ℚ)

def atanPart (d k : ℕ) : ℕ :=
  (List.range 40).foldl (fun s j => s + scale / ((4*j+k)*d^(4*j+k))) 0
def atanLo (d : ℕ) : ℚ := ((atanPart d 1 : ℚ) - atanPart d 3 - 40) / scale
def atanHi (d : ℕ) : ℚ := ((atanPart d 1 : ℚ) - atanPart d 3 + 41) / scale
def piLo : ℚ := 16*atanLo 5 - 4*atanHi 239
def piHi : ℚ := 16*atanHi 5 - 4*atanLo 239

def central (j : ℕ) : ℕ := (2*j).factorial / j.factorial^2
def roundedSum (p : ℕ) (deriv : Bool) : ℚ :=
  let s := (List.range 210).foldl (fun z j =>
    z + (scale * central j ^ 2 * p^(2*j) *
      (if deriv then den + 2*j*(den+p) else den)) /
      (16^j*(j+1)*den^(2*j+1))) 0
  (s : ℚ) / scale
def err : ℚ := 210/(scale : ℚ) + 1/10^78
def ratioLo : ℚ := (1+piLo*ql*roundedSum lo false/4)/(1+qu)
def ratioHi : ℚ := (1+piHi*qu*(roundedSum (lo+1) false+err)/4)/(1+ql)

set_option maxRecDepth 16000
set_option maxHeartbeats 12000000

theorem errorBounds : 3 < piLo ∧ piLo < piHi ∧ piHi < 22/7 ∧
    scale < 161*5^161 ∧ a < ql ∧ ql < qu ∧ qu < b ∧ b^2 < 2/5 ∧
    (2/5 : ℚ)^210 / (1-2/5) * (1+4*(210+(2/5)/(1-2/5))) < 1/10^78 := by
  decide +kernel

theorem rootSigns : piHi*(roundedSum lo true + err) < 4 ∧
    4 < piLo*roundedSum (lo+1) true := by
  decide +kernel

theorem ratioBounds : al < ratioLo ∧ ratioHi < au ∧ au < 1 := by
  decide +kernel

-- Weighted projection onto the orthogonal complement of the constant.
theorem centering (p c m : ℝ) (hm : m = 0) : p - c*m = p := by
  rw [hm, mul_zero, sub_zero]

theorem schur (g u v c : ℝ) (hg : 0 < g) :
    v - 2*c*u + c^2*g = v - u^2/g + g*(c-u/g)^2 ∧
    v - u^2/g ≤ v - 2*c*u + c^2*g := by
  have e : v - 2*c*u + c^2*g = v - u^2/g + g*(c-u/g)^2 := by
    field_simp
    ring
  exact ⟨e, by rw [e]; exact le_add_of_nonneg_right (mul_nonneg hg.le (sq_nonneg _))⟩

theorem projectedEntry (g u v w : ℝ) (hg : 0 < g) :
    w - u/g*v - v/g*u + u/g*(v/g)*g = w-u*v/g := by
  field_simp
  ring

-- Coefficient step for the projection series, with r=d_j and s=d_(j-1).
theorem projectionSeries (j r s : ℝ) (hj : 0 < j) (hr : 2*j*r = (2*j-1)*s) :
    (2*j+1)^2*r^2/(j+1) - (2*j-1)^2*s^2/j = r^2/(j+1) := by
  have h := congrArg (fun z : ℝ => z^2) hr
  field_simp
  nlinarith [congrArg (fun z : ℝ => z*(j+1)) h]


-- R_j = A_(j-1) (j²+5j+2) / (4(j+1)).
theorem betaStep (j u v : ℝ) (hj : 1 ≤ j) (hu : 0 ≤ u)
    (hv : (2*j+2)*v = (2*j+1)*u) :
    v + j/4*u = u*(j^2+5*j+2)/(4*(j+1)) ∧
    v + j/4*u ≤ v*((j+1)^2+5*(j+1)+2)/(4*(j+2)) := by
  have h : 0 < j := by linarith
  constructor
  · field_simp
    linarith
  · field_simp
    nlinarith [mul_nonneg hu (mul_nonneg h.le (sub_nonneg.mpr hj)),
      congrArg (fun y : ℝ => (j+2)*y) hv]

theorem weightBounds (q w : ℝ) (hq : 0 < q) (hb : q ≤ 3/4)
    (hw : 0 < w) (hs : w^2 = 1-q^2) :
    2*q*w ≤ 1 ∧ q^3 ≤ 2*(8/25)*w := by
  have h3 : q^3 ≤ (3/4:ℝ)^3 := by gcongr
  have h2 : q^2 ≤ (3/4:ℝ)^2 := by gcongr
  constructor
  · nlinarith [sq_nonneg (q-w)]
  · apply h3.trans
    by_contra! e
    have : (2*(8/25)*w)^2 < ((3/4:ℝ)^3)^2 := by gcongr
    nlinarith

theorem majorant (q w t r : ℝ) (_hq : 0 < q) (hw : 0 < w)
    (ht : 0 ≤ t) (hr : 0 < r)
    (h : 2*q*w ≤ 1 ∧ q^3 ≤ 2*(8/25)*w) :
    q^2*(1+(q/w)^2*t/4)/(r*q/(2*w)) ≤ (1+8/25*t)/r := by
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right h.2 ht, mul_le_mul_of_nonneg_right h.1 hw.le]

-- Integers after clearing powers of four in the two Laguerre generating functions.
def d (j : ℕ) : ℤ := central j
def e : ℕ → ℤ
  | 0 => 1
  | n+1 => d (n+1)-4*d n
def M (i j : ℕ) : ℤ :=
  ((List.range (min i j + 1)).foldl (fun s k =>
    s + 4^k * (25*d k*d (i-k)*d (j-k) + 4*(2*(k:ℤ)+1)*d k*e (i-k)*e (j-k))) 0)
def entry (i j : ℕ) : ℤ :=
  3^(i+j) * 4^(40-2*(i+j)) * (29*M (i+1) (j+1)-M (i+1) 0*M 0 (j+1))
def weights : List ℤ := [100000,38222,22752,14167,9232,6195,4242,2946,2067,1463,1042]
def row (i : ℕ) : ℤ :=
  (List.range 11).foldl (fun s j => s + (entry i j).natAbs * weights[j]!) 0
theorem rowCertificate : M 0 0 = 29 ∧ weights.length = 11 ∧
    (List.range 11).all (fun i => decide (0 < weights[i]! ∧
      1000 * row i < 983 * (25*29*4^42) * weights[i]!)) = true := by
  decide +kernel

theorem entryScale (u v m p r t : ℝ) (hu : 0 < u) (hv : 0 < v) :
    t/(u*v) * (m/(25*16*u*v) - (p/(25*4*u))*(r/(25*4*v))/(29/25)) =
      t*(29*m-p*r)/(25*29*16*(u*v)^2) := by
  field_simp
  ring

theorem pairBound (u v y z m : ℝ) (hu : 0 < u) (hv : 0 < v) :
    2*(m*(y*z)) ≤ |m| *v*(y^2/u)+|m| *u*(z^2/v) := by
  have h : 2* |y*z| ≤ v*(y^2/u)+u*(z^2/v) := by
    rw [abs_mul]
    field_simp
    nlinarith [sq_nonneg (v* |y|-u* |z|), sq_abs y, sq_abs z,
      congrArg (fun x : ℝ => v^2*x) (sq_abs y),
      congrArg (fun x : ℝ => u^2*x) (sq_abs z)]
  have g := le_abs_self (m*(y*z))
  rw [abs_mul] at g
  linarith [mul_le_mul_of_nonneg_left h (abs_nonneg m)]

theorem weightedBlock {ι : Type} (s : Finset ι) (B : ι → ι → ℝ) (v z : ι → ℝ)
    (R : ℝ) (sym : ∀ i j, B i j = B j i) (pos : ∀ i ∈ s, 0 < v i)
    (rows : ∀ i ∈ s, ∑ j ∈ s, |B i j| * v j ≤ R*v i) :
    ∑ i ∈ s, ∑ j ∈ s, B i j*(z i*z j) ≤ R * ∑ i ∈ s, z i^2 := by
  let T := fun i j => |B i j| * v j * (z i^2/v i)
  have h : ∑ i ∈ s, ∑ j ∈ s, T i j ≤ R * ∑ i ∈ s, z i^2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    dsimp [T]
    rw [← Finset.sum_mul]
    have hp := pos i hi
    apply le_trans (mul_le_mul_of_nonneg_right (rows i hi)
      (show 0 ≤ z i ^ 2 / v i by positivity))
    field_simp
    exact le_rfl
  have h' : ∑ i ∈ s, ∑ j ∈ s, T j i ≤ R * ∑ i ∈ s, z i^2 := by
    rw [Finset.sum_comm]
    exact h
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 2 by norm_num)
  refine le_trans ?_ (show _ ≤ 2*(R*∑ i ∈ s, z i^2) from
    (add_le_add h h').trans_eq (two_mul _).symm)
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => ?_
  dsimp [T]
  rw [sym j i]
  exact pairBound _ _ _ _ _ (pos i hi) (pos j hj)

theorem dualBlock (S E Q R : ℝ) (he : 0 ≤ E) (hr : 0 ≤ R)
    (hc : S^2 ≤ E*Q) (hq : Q ≤ R*S) : S ≤ E*R := by
  by_contra! h'
  nlinarith [mul_le_mul_of_nonneg_left hq he,
    mul_lt_mul_of_pos_right h' (lt_of_le_of_lt (mul_nonneg he hr) h')]

def x : ℚ := 9/16
def D : ℚ := 8/25
def tail : ℚ := x^11 / (1-x) * (1 + 3*D/5 * (13+x/(1-x)))
theorem tailBounds : tail < 16/1000 ∧ (983/1000:ℚ) + 16/1000 = 999/1000 ∧
    (5/3:ℚ)^2 < 3 := by decide +kernel

def remTrace (n : ℕ) : ℚ := x^n / (1-x) * (1 + 3*D/5 * (n+2+x/(1-x)))

theorem traceStep (n : ℕ) :
    remTrace n = x^n * (1 + 3*D/5 * (n+2)) + remTrace (n+1) := by
  have h : 1-x ≠ 0 := by decide +kernel
  unfold remTrace
  push_cast
  rw [pow_succ]
  field_simp
  ring

theorem finiteTail (N : ℕ) :
    (∑ j ∈ Finset.range N, x^(11+j) * (1 + 3*D/5 * ((↑(11+j) : ℚ)+2))) ≤ tail := by
  have eq : (∑ j ∈ Finset.range N, x^(11+j) * (1 + 3*D/5 * ((↑(11+j) : ℚ)+2))) +
      remTrace (11+N) = tail := by
    induction N with
    | zero => rw [Finset.sum_range_zero, zero_add]; decide +kernel
    | succ n ih =>
      rw [Finset.sum_range_succ, add_assoc, ← Nat.add_assoc 11 n 1, ← traceStep (11+n)]
      exact ih
  have h : 0 < 1-x := by decide +kernel
  have hx : 0 < x := by decide +kernel
  have hd : 0 < D := by decide +kernel
  have hp : 0 ≤ remTrace (11+N) := by unfold remTrace; positivity
  linarith

-- y = integrated shell deficit, s = radial stability, m = planar maximum.
theorem parityReduction (neg even odd m F s y : ℝ) (split : neg = even - odd)
    (pos : 0 ≤ even) (dim : odd ≤ m) (shell : m - F ≤ s - y)
    (radial : s ≤ 999/1000 * y) (hy : 0 ≤ y) : -F ≤ neg := by
  linarith

-- Laguerre generating parameter under the radial Gaussian Laplace transform.
theorem laguerreTransform (z r : ℝ) (hz : 1-z ≠ 0) :
    (1-z)*(1+(1-r)*(z/(1-z))) = 1-r*z ∧
    r*(z/(1-z))/(1+(1-r)*(z/(1-z))) = (r*z)/(1-r*z) := by
  have first : (1-z)*(1+(1-r)*(z/(1-z))) = 1-r*z := by field_simp; ring
  refine ⟨first, ?_⟩
  rw [← mul_div_assoc, div_div, first]

-- The analytic inputs are monotonicity, a critical point and series bounds.
theorem enclose (H : ℝ → ℝ) (q α : ℝ) (hH : StrictMono H) (root : H q = 0)
    (left : H ql ≤ ((piHi*(roundedSum lo true + err) - 4 : ℚ) : ℝ)/4)
    (right : ((piLo*roundedSum (lo+1) true - 4 : ℚ) : ℝ)/4 ≤ H qu)
    (ratio : (ql : ℝ) < q → q < (qu : ℝ) → (ratioLo : ℝ) ≤ α ∧ α ≤ (ratioHi : ℝ)) :
    -(qu : ℝ) < -q ∧ -q < -(ql : ℝ) ∧ (al : ℝ) < α ∧ α < (au : ℝ) := by
  have hl : ((piHi*(roundedSum lo true + err) - 4 : ℚ) : ℝ) < 0 :=
    by exact_mod_cast sub_neg.mpr rootSigns.1
  have hu : 0 < ((piLo*roundedSum (lo+1) true - 4 : ℚ) : ℝ) :=
    Rat.cast_pos.mpr (sub_pos.mpr rootSigns.2)
  have l : (ql : ℝ) < q := hH.lt_iff_lt.mp (by linarith)
  have u : q < (qu : ℝ) := hH.lt_iff_lt.mp (by linarith)
  exact ⟨neg_lt_neg u, neg_lt_neg l,
    lt_of_lt_of_le (Rat.cast_lt.mpr ratioBounds.1) (ratio l u).1,
    lt_of_le_of_lt (ratio l u).2 (Rat.cast_lt.mpr ratioBounds.2.1)⟩


-- If w = 1-q² is tiny then L₁ obstructs the radial contraction.
theorem dyadic (w t y : ℝ) (hw : 0 < w) (ht : w ≤ t) (hu : t ≤ 1/4)
    (hy : y^2*(2*t+ w) ≤ 2*t) :
    w/6 ≤ (1-y)*t ∧ (3/4:ℝ)^3 ≤ (1-t)^2*(1-t) := by
  have hp : 0 < 2*t+w := by linarith
  have h : w ≤ 2*(1-y)*(2*t+w) := by
    nlinarith [mul_nonneg (sq_nonneg (1-y)) hp.le]
  have hz : 0 ≤ 1-y := by
    by_contra! hn
    linarith [mul_neg_of_neg_of_pos hn hp]
  constructor
  · nlinarith [mul_nonneg hz (sub_nonneg.mpr ht)]
  · rw [← pow_succ]; gcongr; linarith

theorem obstruction : (2:ℚ)^32 * (1/2^34) = 1/4 ∧ 1 < 32*(3/4:ℚ)^3/12 := by
  decide +kernel

-- A dimension-free noise perturbation, k is the Fourier degree and r the squared smoothing.
theorem smoothing (q r : ℝ) (hq : 0 ≤ q) (hu : q < 1)
    (hr : 0 ≤ r) (hv : r ≤ 1) (k : ℕ) :
    q^k * (1-r^k) ≤ (1-r)/(1-q) := by
  have hp : 0 ≤ 1-r := by linarith
  have ht : 0 < 1-q := by linarith
  induction k with
  | zero => simp only [pow_zero, sub_self, mul_zero]; positivity
  | succ k ih =>
    have le : q^(k+1) ≤ 1 := pow_le_one₀ hq hu.le
    have le' : r*(q^k * (1-r^k)) ≤ (1-r)/(1-q) :=
      le_trans (mul_le_of_le_one_left (mul_nonneg (pow_nonneg hq k)
        (sub_nonneg.mpr (pow_le_one₀ hr hv))) hv) ih
    calc
      _ = q^(k+1)*(1-r) + q*(r*(q^k*(1-r^k))) := by rw [pow_succ, pow_succ]; ring
      _ ≤ 1*(1-r) + q*((1-r)/(1-q)) :=
        add_le_add (mul_le_mul_of_nonneg_right le hp) (mul_le_mul_of_nonneg_left le' hq)
      _ = _ := by field_simp; ring

theorem influenceBudget {ι : Type} [DecidableEq ι] (s : Finset ι)
    (T : Finset (Finset ι)) (a : Finset ι → ℝ) (m : ℕ)
    (ha : ∀ t ∈ T, 0 ≤ a t) (bound : ∑ t ∈ T, a t ≤ 1)
    (sub : ∀ t ∈ T, t ⊆ s) (deg : ∀ t ∈ T, t.card ≤ m) :
    ∑ i ∈ s, ∑ t ∈ T, (if i ∈ t then a t else 0) ≤ (m:ℝ) := by
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ t ∈ T, (m:ℝ) * a t := by
      refine Finset.sum_le_sum fun t ht => ?_
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr (sub t ht),
        Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast deg t ht) (ha t ht)
    _ ≤ _ := by rw [← Finset.mul_sum]; exact mul_le_of_le_one_right (by positivity) bound

theorem meanSquare {ι : Type} (s : Finset ι) (p z : ι → ℝ)
    (hp : ∀ i ∈ s, 0 ≤ p i) (total : ∑ i ∈ s, p i = 1) :
    (∑ i ∈ s, p i * z i)^2 ≤ ∑ i ∈ s, p i * z i^2 := by
  let μ := ∑ i ∈ s, p i*z i
  have h : 0 ≤ ∑ i ∈ s, (p i*z i^2 - 2*μ*(p i*z i) + μ^2*p i) := by
    refine Finset.sum_nonneg fun i hi => ?_
    nlinarith [mul_nonneg (hp i hi) (sq_nonneg (z i-μ))]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, total] at h
  change 0 ≤ _ - 2*μ*μ + μ^2*1 at h
  change μ^2 ≤ _
  linarith

theorem independentMeans {ι : Type} (s : Finset ι) (p f g : ι → ℝ) :
    ∑ i ∈ s, ∑ j ∈ s, p i * p j * (f i * g j) =
      (∑ i ∈ s, p i * f i)*(∑ j ∈ s, p j * g j) := by
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem decode (score F η τ m I p : ℝ) (hm : 0 < m) (ht : 0 < τ)
    (hp : 0 ≤ p) (hs : score ≤ 1) (hf : F ≤ 1) (he : 0 < η)
    (low : I ≤ τ → F - η ≤ 1 - 2*score) (pay : I ≤ m*p) :
    score ≤ (1-F)/2 + η/2 + (m/τ)*p := by
  by_cases h : I ≤ τ
  · linarith [low h, mul_nonneg (div_pos hm ht).le hp]
  · have hg : 1 ≤ m/τ*p := by rw [div_mul_eq_mul_div, le_div_iff₀ ht]; linarith
    linarith

theorem soundness {ι : Type} (s : Finset ι) (w p score : ι → ℝ)
    (S η K : ℝ) (hw : ∀ i ∈ s, 0 ≤ w i) (one : ∑ i ∈ s, w i = 1)
    (cost : K * ∑ i ∈ s, w i * p i ≤ η/2)
    (point : ∀ i ∈ s, score i ≤ S + η/2 + K*p i) :
    ∑ i ∈ s, w i*score i ≤ S+η := by
  calc
    _ ≤ ∑ i ∈ s, ((S+η/2)*w i + K*(w i*p i)) := by
      refine Finset.sum_le_sum fun i hi => ?_
      linarith [mul_le_mul_of_nonneg_left (point i hi) (hw i hi)]
    _ ≤ _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, one]; linarith

theorem completeness (c g η A score : ℝ) (hc : 0 ≤ c) (hu : c ≤ 1)
    (hg : 0 ≤ g) (he : g ≤ η) (both : 1-2*g ≤ A) (good : A*c ≤ score) :
    c-2*η ≤ score := by nlinarith [mul_le_mul_of_nonneg_right both hc]

theorem ratioGap (c S α ε η yes no : ℝ) (hc : 1/2 ≤ c) (ha : 0 ≤ α)
    (he : 0 < η) (h : 12*η < ε) (hr : α+ε ≤ 1) (opt : S = α*c)
    (hy : c-2*η-η ≤ yes) (hn : no ≤ S+η+η) :
    0 < yes ∧ no < (α+ε)*yes := by
  constructor
  · linarith
  · nlinarith [mul_le_mul_of_nonneg_left hy (show 0 ≤ α+ε by linarith)]


theorem betaCoefficients (A : ℕ → ℝ) (base : A 0 = 1) (pos : ∀ n, 0 ≤ A n)
    (recA : ∀ n : ℕ, (2*(n:ℝ)+4)*A (n+1) = (2*(n:ℝ)+3)*A n) (n : ℕ) :
    1 ≤ A (n+1) + ((n:ℝ)+1)/4*A n := by
  induction n with
  | zero =>
    have h := recA 0
    norm_num [base] at h ⊢
    linarith
  | succ n ih =>
    have r : ∀ k : ℕ, (2*((k:ℝ)+1)+2)*A (k+1) = (2*((k:ℝ)+1)+1)*A k := by
      intro k
      linarith [recA k]
    have h := betaStep ((n:ℝ)+1) _ _ (by simp) (pos n) (r n)
    have h' := betaStep (((n+1:ℕ):ℝ)+1) _ _ (by simp; positivity) (pos (n+1)) (r (n+1))
    rw [h'.1, Nat.cast_succ, show (n:ℝ)+1+1+1 = (n:ℝ)+1+2 by ring]
    exact ih.trans h.2

theorem momentTerm (a b c p r k : ℝ) :
    a*b*c + 8/25 * (p*r*((2*k+1)*c)/2) =
    (25*c*a*b+4*(2*k+1)*c*p*r)/25 := by ring

theorem diagonal (j A B : ℝ) (ha : A ≤ 1) (hb : B ≤ (2*j+2)*3/10) :
    A + 8/25*B ≤ 1 + 3*(8/25)/5*(j+1) := by linarith

theorem radialSum (head tail E : ℝ) (_he : 0 ≤ E)
    (hh : head ≤ E*(983/1000)) (ht : tail ≤ E*(16/1000)) :
    head+tail ≤ 999/1000 * E := by linarith

theorem shell (a b l : ℝ) (hl : 0 ≤ l) :
    l*(a*b) ≤ l*((a^2+b^2)/2) :=
  mul_le_mul_of_nonneg_left (show a*b ≤ (a^2+b^2)/2 by nlinarith [sq_nonneg (a-b)]) hl

theorem relabel {ι : Type} [DecidableEq ι] (π : ι ≃ ι) (i : ι) (T : Finset ι) :
    (π i ∈ T.map π.toEmbedding ↔ i ∈ T) ∧ (T.map π.toEmbedding).card = T.card := by
  simp

theorem decoderMass {ι : Type} (s : Finset ι) (a : ι → ℝ) (m : ℝ)
    (hm : 0 < m) (budget : ∑ i ∈ s, a i ≤ m) :
    ∑ i ∈ s, a i/m ≤ 1 := by
  simp only [div_eq_mul_inv, ← Finset.sum_mul]
  rw [← div_eq_mul_inv, div_le_iff₀ hm, one_mul]
  exact budget

theorem transfer {ι κ : Type} (s : Finset ι) (T : Finset κ)
    (w : ι → ℝ) (a : κ → ι → ℝ) (p : ι → ℝ) (m : ℝ)
    (pos : ∀ i ∈ s, 0 ≤ w i) (one : ∑ i ∈ s, w i = 1)
    (mass : ∀ i ∈ s, ∑ t ∈ T, (a t i)^2 ≤ m*p i) :
    ∑ t ∈ T, (∑ i ∈ s, w i*a t i)^2 ≤ m * ∑ i ∈ s, w i*p i := by
  refine le_trans (Finset.sum_le_sum (fun t _ => meanSquare s w (a t) pos one)) ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [← Finset.mul_sum, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (mass i hi) (pos i hi)

theorem lowInfluence (F G S T score η : ℝ) (smoothingError : T ≤ S + η/2)
    (invariance : G ≤ T + η/2) (gaussian : F ≤ G) (test : score = (1-S)/2) :
    F - η ≤ 1 - 2*score := by linarith

theorem dictator (ρ : ℝ) :
    (1+ρ)/4 * 0*2 + (1-ρ)/4 * 1*2 = (1-ρ)/2 := by ring

theorem gameGap (η τ m g : ℝ) (ht : 0 < τ) (hm : 0 < m)
    (hg : g ≤ η*τ/(2*m)) : m/τ*g ≤ η/2 := by
  rw [le_div_iff₀ (by positivity)] at hg
  field_simp
  linarith

theorem perturbation (M δ η loss : ℝ) (hp : 0 < M) (h : δ ≤ 2*η/M)
    (coupled : loss ≤ M*(δ/2)) : loss ≤ η := by
  rw [le_div_iff₀ hp] at h
  linarith



theorem smoothSum {ι : Type} (s : Finset ι) (a : ι → ℝ) (k : ι → ℕ)
    (rho r : ℝ) (hu : |rho| < 1) (hr : 0 ≤ r) (hv : r ≤ 1)
    (ha : ∀ i ∈ s, 0 ≤ a i) (one : ∑ i ∈ s, a i ≤ 1) :
    (∑ i ∈ s, rho^(k i)*r^(k i)*a i) ≤
    (∑ i ∈ s, rho^(k i)*a i) + (1-r)/(1-|rho|) := by
  have hh : 0 ≤ (1-r)/(1-|rho|) := div_nonneg (by linarith) (by linarith)
  rw [← sub_le_iff_le_add', ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ i ∈ s, (1-r)/(1-|rho|)*a i := by
      refine Finset.sum_le_sum fun i hi => ?_
      have h := smoothing |rho| r (abs_nonneg _) hu hr hv (k i)
      have e : -(rho^(k i)) ≤ |rho|^(k i) := by rw [← abs_pow]; exact neg_le_abs _
      have g := (mul_le_mul_of_nonneg_right e (sub_nonneg.mpr (pow_le_one₀ hr hv))).trans h
      linarith [mul_le_mul_of_nonneg_right g (ha i hi)]
    _ ≤ _ := by rw [← Finset.mul_sum]; exact mul_le_of_le_one_right hh one

theorem spectralTail {ι : Type} (s : Finset ι) (a : ι → ℝ) (k : ι → ℕ)
    (m : ℕ) (r : ℝ) (hr : 0 < r) (hv : r ≤ 1) (hk : ∀ i ∈ s, m ≤ k i)
    (ha : ∀ i ∈ s, 0 ≤ a i) (one : ∑ i ∈ s, a i ≤ 1) :
    ∑ i ∈ s, r^(k i)*a i ≤ r^m := by
  calc
    _ ≤ ∑ i ∈ s, r^m*a i := by
      refine Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_right ?_ (ha i hi)
      obtain ⟨n, en⟩ := Nat.exists_eq_add_of_le (hk i hi)
      rw [en, pow_add]
      exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ hr.le hv)
    _ ≤ _ := by rw [← Finset.mul_sum]; exact mul_le_of_le_one_right (by positivity) one

-- Select rational promise thresholds on the *outer* sides of the two error bounds.
theorem rationalGap (L U R : ℝ) (h : U < R*L) (hr : 0 < R) :
    ∃ a b : ℚ, (a : ℝ) < L ∧ U < (b : ℝ) ∧ (b : ℝ) < R*(a : ℝ) := by
  obtain ⟨a, low, high⟩ := exists_rat_btwn ((div_lt_iff₀ hr).mpr (by simpa [mul_comm] using h : U < L*R))
  have sep : U < R*(a : ℝ) := by rw [mul_comm]; exact (div_lt_iff₀ hr).mp low
  obtain ⟨b, hu, hb⟩ := exists_rat_btwn sep
  exact ⟨a, b, high, hu, hb⟩

theorem rationalNoise (ρ η M : ℝ) (hl : -1 < ρ) (hu : ρ < 0)
    (he : 0 < η) (hm : 0 < M) :
    ∃ r : ℚ, -1 < (r : ℝ) ∧ (r : ℝ) < 0 ∧ |(r : ℝ)-ρ| ≤ 2*η/M := by
  have h : 0 < 2*η/M := by positivity
  obtain ⟨r, lo, hi⟩ := exists_rat_btwn (lt_min hu (show ρ < ρ+2*η/M by linarith))
  obtain ⟨r0, rd⟩ := lt_min_iff.mp hi
  refine ⟨r, hl.trans lo, r0, ?_⟩
  rw [abs_of_pos (sub_pos.mpr lo)]
  linarith

-- In a finite coupling the two edge scores can differ only on a union of bad events.
theorem coupling {ι κ : Type} (s : Finset ι) (T : Finset κ)
    (w f g : ι → ℝ) (bad : κ → ι → ℝ) (d : ℝ)
    (pos : ∀ i ∈ s, 0 ≤ w i)
    (diff : ∀ i ∈ s, |f i-g i| ≤ ∑ t ∈ T, bad t i)
    (cost : ∀ t ∈ T, ∑ i ∈ s, w i*bad t i ≤ d) :
    |(∑ i ∈ s, w i*f i) - ∑ i ∈ s, w i*g i| ≤ T.card*d := by
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ i ∈ s, ∑ t ∈ T, w i*bad t i := by
      refine Finset.sum_le_sum fun i hi => ?_
      rw [← mul_sub, abs_mul, abs_of_nonneg (pos i hi), ← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (diff i hi) (pos i hi)
    _ ≤ _ := by
      rw [Finset.sum_comm]
      simpa using (Finset.sum_le_sum cost)

-- For a distribution on whole labelings, interchange the vertex and labeling averages.
theorem mixedLabels {ι κ : Type} (s : Finset ι) (T : Finset κ)
    (w p : ι → ℝ) (μ : κ → ℝ) (sat : ι → κ → ℝ) (g : ℝ)
    (mass : ∑ t ∈ T, μ t = 1) (pos : ∀ t ∈ T, 0 ≤ μ t)
    (pay : ∀ i ∈ s, p i = ∑ t ∈ T, μ t*sat i t)
    (no : ∀ t ∈ T, ∑ i ∈ s, w i*sat i t ≤ g) :
    ∑ i ∈ s, w i*p i ≤ g := by
  calc
    _ = ∑ i ∈ s, ∑ t ∈ T, μ t*(w i*sat i t) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [pay i hi, Finset.mul_sum]
      exact Finset.sum_congr rfl fun t _ => mul_left_comm _ _ _
    _ ≤ _ := by
      rw [Finset.sum_comm]
      calc
        _ ≤ ∑ t ∈ T, μ t*g := by
          refine Finset.sum_le_sum fun t ht => ?_
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left (no t ht) (pos t ht)
        _ = g := by rw [← Finset.sum_mul, mass, one_mul]

-- Assemble soundness from the uniform low-influence bound and the decoded labeling.
theorem gameSound {ι : Type} (s : Finset ι) (w p I score : ι → ℝ)
    (F η τ m g : ℝ) (hm : 0 < m) (ht : 0 < τ) (he : 0 < η) (hf : F ≤ 1)
    (hw : ∀ i ∈ s, 0 ≤ w i) (one : ∑ i ∈ s, w i = 1)
    (hp : ∀ i ∈ s, 0 ≤ p i) (hs : ∀ i ∈ s, score i ≤ 1)
    (low : ∀ i ∈ s, I i ≤ τ → F - η ≤ 1 - 2*score i)
    (pay : ∀ i ∈ s, I i ≤ m*p i)
    (no : ∑ i ∈ s, w i*p i ≤ g) (hg : g ≤ η*τ/(2*m)) :
    ∑ i ∈ s, w i*score i ≤ (1-F)/2+η := by
  apply soundness s w p score _ η (m/τ) hw one
  · exact gameGap η τ m _ ht hm (no.trans hg)
  · exact fun i hi => decode _ _ _ _ _ _ _ hm ht (hp i hi) (hs i hi) hf he (low i hi) (pay i hi)

-- Fixed rational promises for the unnormalized graph, uniform in its size.
theorem promiseThresholds (c S α ε η : ℝ) (hc : 1/2 ≤ c) (ha : 0 ≤ α)
    (he : 0 < η) (h : 12*η < ε) (hr : α+ε ≤ 1) (opt : S = α*c) :
    ∃ a b : ℚ, (a : ℝ) < c-3*η ∧ S+2*η < (b : ℝ) ∧
      (b : ℝ) < (α+ε)*(a : ℝ) := by
  have gap := ratioGap c S α ε η (c-3*η) (S+2*η) hc ha he h hr opt
    (by linarith) (by linarith)
  exact rationalGap _ _ _ gap.2 (by linarith)

end RankTwoBorell
