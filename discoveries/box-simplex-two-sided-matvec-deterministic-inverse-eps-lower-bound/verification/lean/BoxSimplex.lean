import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.Archimedean.Real.Basic

namespace BoxSimplex

/-- A query is a pair `(p, w)` with arbitrary real entries. -/
abbrev Query (n d : ℕ) := (Fin n → ℝ) × (Fin d → ℝ)
/-- An answer is the pair `(A w, Aᵀ p)`. -/
abbrev Answer (n d : ℕ) := (Fin n → ℝ) × (Fin d → ℝ)

/-- The two-sided matvec oracle `O₂ᴬ(p, w) = (A w, Aᵀ p)`. -/
def oracle {n d : ℕ} (A : Matrix (Fin n) (Fin d) ℝ) (q : Query n d) : Answer n d :=
  (A.mulVec q.2, A.transpose.mulVec q.1)

/-- A deterministic adaptive algorithm: the `k`-th query and the output after `k` queries are
arbitrary functions of the answers received so far. -/
structure Alg (n d : ℕ) where
  query : (k : ℕ) → (Fin k → Answer n d) → Query n d
  output : (k : ℕ) → (Fin k → Answer n d) → (Fin d → ℝ)

/-- The transcript of answers after `k` rounds when `alg` interacts with the true oracle of `A`. -/
def hist {n d : ℕ} (A : Matrix (Fin n) (Fin d) ℝ) (alg : Alg n d) : (k : ℕ) → (Fin k → Answer n d)
  | 0 => Fin.elim0
  | k + 1 => Fin.snoc (α := fun _ => Answer n d) (hist A alg k) (oracle A (alg.query k (hist A alg k)))

/-- The output of `alg` after exactly `T` oracle calls on `A`. -/
def run {n d : ℕ} (A : Matrix (Fin n) (Fin d) ℝ) (alg : Alg n d) (T : ℕ) : Fin d → ℝ :=
  alg.output T (hist A alg T)

/-- `‖A‖_{∞→∞} = max_i ‖A_i‖₁ ≤ 1`. -/
def NormOK {n d : ℕ} (A : Matrix (Fin n) (Fin d) ℝ) : Prop := ∀ i, ∑ j, |A i j| ≤ 1

/-- `w ∈ [-1, 1]^d`. -/
def InBox {d : ℕ} (w : Fin d → ℝ) : Prop := ∀ j, |w j| ≤ 1

/-- `ŵ` is ε-suboptimal: `ŵ ∈ [-1,1]^d` and `min_k (A ŵ)_k ≥ min_i (A ω)_i − ε` for every box point `ω`,
i.e. `min_p pᵀ A ŵ ≥ max_{w ∈ box} min_p pᵀ A w − ε`. -/
def EpsSubopt {n d : ℕ} (A : Matrix (Fin n) (Fin d) ℝ) (w : Fin d → ℝ) (ε : ℝ) : Prop :=
  InBox w ∧ ∀ ω, InBox ω → ∀ k, ∃ i, A.mulVec ω i - ε ≤ A.mulVec w k

/-! ## Helper lemmas -/

/-- More unknowns than constraints: a nonzero solution exists. -/
lemma exists_ne_zero_orth {ι : Type*} [Fintype ι] {k : ℕ} (hk : k < Fintype.card ι)
    (f : Fin k → ι → ℝ) : ∃ x : ι → ℝ, x ≠ 0 ∧ ∀ i, ∑ a, f i a * x a = 0 := by
  classical
  let L : (ι → ℝ) →ₗ[ℝ] (Fin k → ℝ) := Matrix.mulVecLin (Matrix.of f)
  have hL : LinearMap.ker L ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by simpa using hk)
  obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).1 hL
  refine ⟨x, hx0, fun i => ?_⟩
  have := congrFun (LinearMap.mem_ker.1 hx) i
  simpa [L, Matrix.mulVec, dotProduct] using this

/-- ℓ1-normalised version. -/
lemma exists_orth_l1 {ι : Type*} [Fintype ι] {k : ℕ} (hk : k < Fintype.card ι)
    (f : Fin k → ι → ℝ) : ∃ x : ι → ℝ, (∀ i, ∑ a, f i a * x a = 0) ∧ ∑ a, |x a| = 1 := by
  obtain ⟨x, hx0, hx⟩ := exists_ne_zero_orth hk f
  have hpos : 0 < ∑ a, |x a| := by
    obtain ⟨a, ha⟩ := Function.ne_iff.1 hx0
    exact lt_of_lt_of_le (abs_pos.2 ha) (Finset.single_le_sum (f := fun a => |x a|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ a))
  refine ⟨fun a => x a / ∑ b, |x b|, fun i => ?_, ?_⟩
  · have : ∑ a, f i a * (x a / ∑ b, |x b|) = (∑ a, f i a * x a) / ∑ b, |x b| := by
      rw [Finset.sum_div]; congr 1; ext a; ring
    rw [this, hx i, zero_div]
  · simp_rw [abs_div, abs_of_pos hpos]
    rw [← Finset.sum_div, div_self hpos.ne']

/-- ℓ∞-normalised version (sup-norm exactly `1/3`). -/
lemma exists_orth_linf {ι : Type*} [Fintype ι] [Nonempty ι] {k : ℕ} (hk : k < Fintype.card ι)
    (f : Fin k → ι → ℝ) : ∃ x : ι → ℝ, (∀ i, ∑ a, f i a * x a = 0) ∧ (∀ a, |x a| ≤ 1 / 3) ∧
      ∃ a, |x a| = 1 / 3 := by
  obtain ⟨x, hx0, hx⟩ := exists_ne_zero_orth hk f
  obtain ⟨a0, ha0⟩ := Finite.exists_max (fun a => |x a|)
  have hpos : 0 < |x a0| := by
    obtain ⟨a, ha⟩ := Function.ne_iff.1 hx0
    exact lt_of_lt_of_le (abs_pos.2 ha) (ha0 a)
  refine ⟨fun a => (1 / 3) / |x a0| * x a, fun i => ?_, fun a => ?_, a0, ?_⟩
  · have : ∑ a, f i a * ((1 / 3) / |x a0| * x a) = ((1 / 3) / |x a0|) * ∑ a, f i a * x a := by
      rw [Finset.mul_sum]; congr 1; ext a; ring
    rw [this, hx i, mul_zero]
  · rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < (1 / 3) / |x a0|)]
    rw [div_mul_eq_mul_div, div_le_iff₀ hpos]
    nlinarith [ha0 a]
  · rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < (1 / 3) / |x a0|)]
    field_simp

/-- Telescoping: if `c (last) = 0` some increment is at least `c 0 / T`. -/
lemma exists_big_step (T : ℕ) (hT : 1 ≤ T) (c : Fin (T + 1) → ℝ) (hc : c (Fin.last T) = 0) :
    ∃ g : Fin T, c 0 ≤ T * |c g.succ - c g.castSucc| := by
  by_contra h
  push Not at h
  let cN : ℕ → ℝ := fun n => if hn : n < T + 1 then c ⟨n, hn⟩ else 0
  have htel : ∑ g : Fin T, (c g.castSucc - c g.succ) = c 0 := by
    have h1 : ∑ g : Fin T, (c g.castSucc - c g.succ) = ∑ g : Fin T, (cN g - cN (g + 1)) := by
      refine Finset.sum_congr rfl fun g _ => ?_
      simp [cN, g.isLt, Fin.castSucc, Fin.succ]
      rfl
    rw [h1, Fin.sum_univ_eq_sum_range (fun n => cN n - cN (n + 1)), Finset.sum_range_sub']
    have h0 : cN 0 = c 0 := by simp [cN]
    have hT' : cN T = 0 := by
      simp only [cN, show T < T + 1 by omega, dite_true]
      exact hc
    rw [h0, hT', sub_zero]
  have hTpos : (0 : ℝ) < T := by exact_mod_cast hT
  have hlt : ∑ g : Fin T, (c g.castSucc - c g.succ) < ∑ _g : Fin T, c 0 / T := by
    apply Finset.sum_lt_sum_of_nonempty
    · exact ⟨⟨0, hT⟩, Finset.mem_univ _⟩
    · intro g _
      have := h g
      rw [lt_div_iff₀ hTpos]
      have h2 : c g.castSucc - c g.succ ≤ |c g.succ - c g.castSucc| := by
        rw [abs_sub_comm]; exact le_abs_self _
      nlinarith
  rw [htel, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_div_cancel₀ _ hTpos.ne'] at hlt
  exact lt_irrefl _ hlt

/-! ## The construction -/

noncomputable section Construction

variable (T : ℕ)

/-- rows `↔ (group g, sign b, pair index a)` -/
noncomputable def eR : Fin (2 * T * (T + 1)) ≃ Fin T × Bool × Fin (T + 1) :=
  Fintype.equivOfCardEq (by simp [Fintype.card_prod]; ring)

/-- columns `↔ (block j, position)` -/
def eC : Fin ((T + 1) * (T + 2)) ≃ Fin (T + 1) × Fin (T + 2) := finProdFinEquiv.symm

/-- inner product -/
def ip {d : ℕ} (u w : Fin d → ℝ) : ℝ := ∑ c, u c * w c

lemma exists_U (j : Fin (T + 1)) (F : Fin (T + 1) → Fin ((T + 1) * (T + 2)) → ℝ) :
    ∃ u : Fin ((T + 1) * (T + 2)) → ℝ, (∀ c, (eC T c).1 ≠ j → u c = 0) ∧
      (∀ i, ∑ c, F i c * u c = 0) ∧ ∑ c, |u c| = 1 := by
  classical
  obtain ⟨x, hx, h1⟩ := exists_orth_l1 (ι := Fin (T + 2)) (k := T + 1) (by simp)
    (fun i a => F i ((eC T).symm (j, a)))
  refine ⟨fun c => if (eC T c).1 = j then x (eC T c).2 else 0, ?_, ?_, ?_⟩
  · intro c hc; simp [hc]
  · intro i
    rw [← (eC T).symm.sum_comp]
    simp only [Equiv.apply_symm_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single j]
    · simpa using hx i
    · intro b _ hb; simp [hb]
    · simp
  · rw [← (eC T).symm.sum_comp]
    simp only [Equiv.apply_symm_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single j]
    · simpa using h1
    · intro b _ hb; simp [hb]
    · simp

lemma exists_X (G : Fin T → Fin (T + 1) → ℝ) :
    ∃ x : Fin (T + 1) → ℝ, (∀ i, ∑ a, G i a * x a = 0) ∧ (∀ a, |x a| ≤ 1 / 3) ∧
      ∃ a, |x a| = 1 / 3 :=
  exists_orth_linf (by simp) G

noncomputable def chooseU (j : Fin (T + 1)) (F : Fin (T + 1) → Fin ((T + 1) * (T + 2)) → ℝ) :
    Fin ((T + 1) * (T + 2)) → ℝ :=
  Classical.choose (exists_U T j F)

noncomputable def chooseX (G : Fin T → Fin (T + 1) → ℝ) : Fin (T + 1) → ℝ :=
  Classical.choose (exists_X T G)

/-- right-constraint list: the `w`-parts of the queries, then the output. -/
def wlist (Q : ℕ → Query (2 * T * (T + 1)) ((T + 1) * (T + 2))) (wh : Fin ((T + 1) * (T + 2)) → ℝ)
    (i : ℕ) : Fin ((T + 1) * (T + 2)) → ℝ :=
  if i < T then (Q i).2 else wh

def UF (Q : ℕ → Query (2 * T * (T + 1)) ((T + 1) * (T + 2))) (wh : Fin ((T + 1) * (T + 2)) → ℝ)
    (j : Fin (T + 1)) : Fin (T + 1) → Fin ((T + 1) * (T + 2)) → ℝ :=
  fun i => if i.val ≤ j.val then wlist T Q wh i else 0

noncomputable def U (Q : ℕ → Query (2 * T * (T + 1)) ((T + 1) * (T + 2)))
    (wh : Fin ((T + 1) * (T + 2)) → ℝ) (j : Fin (T + 1)) : Fin ((T + 1) * (T + 2)) → ℝ :=
  chooseU T j (UF T Q wh j)

def XG (Q : ℕ → Query (2 * T * (T + 1)) ((T + 1) * (T + 2))) (g : Fin T) :
    Fin T → Fin (T + 1) → ℝ :=
  fun i a => if i.val ≤ g.val then
    (Q i).1 ((eR T).symm (g, true, a)) - (Q i).1 ((eR T).symm (g, false, a)) else 0

noncomputable def X (Q : ℕ → Query (2 * T * (T + 1)) ((T + 1) * (T + 2))) (g : Fin T) :
    Fin (T + 1) → ℝ :=
  chooseX T (XG T Q g)

noncomputable def xr (Q : ℕ → Query (2 * T * (T + 1)) ((T + 1) * (T + 2)))
    (r : Fin (2 * T * (T + 1))) : ℝ :=
  if (eR T r).2.1 then X T Q (eR T r).1 (eR T r).2.2 else - X T Q (eR T r).1 (eR T r).2.2

/-- The hard matrix: row `r` in group `g` is `α u_0 + x_r (u_{g+1} - u_g)`, `α = 1/(3T)`. -/
noncomputable def M (Q : ℕ → Query (2 * T * (T + 1)) ((T + 1) * (T + 2)))
    (wh : Fin ((T + 1) * (T + 2)) → ℝ) : Matrix (Fin (2 * T * (T + 1))) (Fin ((T + 1) * (T + 2))) ℝ :=
  Matrix.of fun r c => 1 / (3 * (T : ℝ)) * U T Q wh 0 c +
    xr T Q r * (U T Q wh (eR T r).1.succ c - U T Q wh (eR T r).1.castSucc c)

variable {T}
variable (Q : ℕ → Query (2 * T * (T + 1)) ((T + 1) * (T + 2))) (wh : Fin ((T + 1) * (T + 2)) → ℝ)

lemma U_supp (j : Fin (T + 1)) (c) (h : (eC T c).1 ≠ j) : U T Q wh j c = 0 :=
  (Classical.choose_spec (exists_U T j (UF T Q wh j))).1 c h

lemma U_l1 (j : Fin (T + 1)) : ∑ c, |U T Q wh j c| = 1 :=
  (Classical.choose_spec (exists_U T j (UF T Q wh j))).2.2

lemma U_orth (j : Fin (T + 1)) (i : Fin (T + 1)) (hi : i.val ≤ j.val) :
    ∑ c, wlist T Q wh i c * U T Q wh j c = 0 := by
  have := (Classical.choose_spec (exists_U T j (UF T Q wh j))).2.1 i
  simp only [UF, hi, ite_true] at this
  exact this

lemma ip_U_query (j : Fin (T + 1)) (k : ℕ) (hk : k < T) (hkj : k ≤ j.val) :
    ip (U T Q wh j) (Q k).2 = 0 := by
  have := U_orth Q wh j ⟨k, by omega⟩ hkj
  simp only [wlist, hk, ite_true] at this
  rw [ip, ← this]; exact Finset.sum_congr rfl fun c _ => mul_comm _ _

lemma ip_U_out : ip (U T Q wh (Fin.last T)) wh = 0 := by
  have := U_orth Q wh (Fin.last T) (Fin.last T) le_rfl
  simp only [wlist, Fin.val_last, lt_irrefl, ite_false] at this
  rw [ip, ← this]; exact Finset.sum_congr rfl fun c _ => mul_comm _ _

lemma X_orth (g : Fin T) (k : ℕ) (hk : k < T) (hkg : k ≤ g.val) :
    ∑ a, ((Q k).1 ((eR T).symm (g, true, a)) - (Q k).1 ((eR T).symm (g, false, a))) *
      X T Q g a = 0 := by
  have := (Classical.choose_spec (exists_X T (XG T Q g))).1 ⟨k, hk⟩
  simp only [XG, hkg, ite_true] at this
  exact this

lemma X_bound (g : Fin T) (a) : |X T Q g a| ≤ 1 / 3 :=
  (Classical.choose_spec (exists_X T (XG T Q g))).2.1 a

lemma X_attain (g : Fin T) : ∃ a, |X T Q g a| = 1 / 3 :=
  (Classical.choose_spec (exists_X T (XG T Q g))).2.2

lemma xr_bound (r) : |xr T Q r| ≤ 1 / 3 := by
  unfold xr; split_ifs
  · exact X_bound Q _ _
  · rw [abs_neg]; exact X_bound Q _ _

lemma xr_symm (g : Fin T) (b : Bool) (a : Fin (T + 1)) :
    xr T Q ((eR T).symm (g, b, a)) = if b then X T Q g a else - X T Q g a := by
  simp [xr]

lemma M_mulVec (w : Fin ((T + 1) * (T + 2)) → ℝ) (r) :
    (M T Q wh).mulVec w r = 1 / (3 * (T : ℝ)) * ip (U T Q wh 0) w +
      xr T Q r * (ip (U T Q wh (eR T r).1.succ) w - ip (U T Q wh (eR T r).1.castSucc) w) := by
  simp only [M, Matrix.mulVec, dotProduct, Matrix.of_apply, ip, add_mul, Finset.sum_add_distrib,
    mul_sub, Finset.mul_sum, sub_mul, Finset.sum_sub_distrib, mul_assoc]

/-- grouped left sums -/
def Sg (g : Fin T) (p : Fin (2 * T * (T + 1)) → ℝ) : ℝ :=
  ∑ a, (p ((eR T).symm (g, true, a)) - p ((eR T).symm (g, false, a))) * X T Q g a

lemma M_tmulVec (p : Fin (2 * T * (T + 1)) → ℝ) (c) :
    (M T Q wh).transpose.mulVec p c = 1 / (3 * (T : ℝ)) * U T Q wh 0 c * ∑ r, p r +
      ∑ g : Fin T, (U T Q wh g.succ c - U T Q wh g.castSucc c) * Sg Q g p := by
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, M, Matrix.of_apply, add_mul,
    Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  rw [← (eR T).symm.sum_comp]
  simp only [Equiv.apply_symm_apply, Fintype.sum_prod_type, Fintype.sum_bool, xr_symm, Sg,
    ite_true, Bool.false_eq_true, ite_false, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun a _ => ?_
  ring

/-! ### prefix-determinedness -/

variable {Q wh}

lemma U_congr {Q' : ℕ → Query (2 * T * (T + 1)) ((T + 1) * (T + 2))}
    {wh' : Fin ((T + 1) * (T + 2)) → ℝ} {k : ℕ} (hk : k < T) (hQ : ∀ i ≤ k, Q i = Q' i)
    (j : Fin (T + 1)) (hj : j.val ≤ k) : U T Q wh j = U T Q' wh' j := by
  unfold U
  congr 1
  funext i c
  by_cases hi : i.val ≤ j.val
  · simp [UF, wlist, hi, show (i : ℕ) < T by omega, hQ i (by omega)]
  · simp [UF, hi]

lemma X_congr {Q' : ℕ → Query (2 * T * (T + 1)) ((T + 1) * (T + 2))} {k : ℕ}
    (hQ : ∀ i ≤ k, Q i = Q' i) (g : Fin T) (hg : g.val ≤ k) : X T Q g = X T Q' g := by
  unfold X
  congr 1
  funext i a
  by_cases hi : i.val ≤ g.val
  · simp [XG, hi, hQ i (by omega)]
  · simp [XG, hi]

lemma xr_congr {Q' : ℕ → Query (2 * T * (T + 1)) ((T + 1) * (T + 2))} {k : ℕ}
    (hQ : ∀ i ≤ k, Q i = Q' i) (r) (hg : (eR T r).1.val ≤ k) : xr T Q r = xr T Q' r := by
  unfold xr; rw [X_congr hQ _ hg]

lemma PD {Q' : ℕ → Query (2 * T * (T + 1)) ((T + 1) * (T + 2))}
    {wh' : Fin ((T + 1) * (T + 2)) → ℝ} {k : ℕ} (hk : k < T) (hQ : ∀ i ≤ k, Q i = Q' i) :
    oracle (M T Q wh) (Q k) = oracle (M T Q' wh') (Q k) := by
  have hU0 : U T Q wh 0 = U T Q' wh' 0 := U_congr hk hQ 0 (by simp)
  have hk' : Q k = Q' k := hQ k le_rfl
  refine Prod.ext ?_ ?_
  · funext r
    simp only [oracle]
    rw [M_mulVec, M_mulVec, hU0]
    congr 1
    by_cases hg : (eR T r).1.val < k
    · rw [xr_congr hQ r hg.le, U_congr hk hQ _ (by simp; omega),
        U_congr (wh' := wh') hk hQ (eR T r).1.castSucc (by simp; omega)]
    · push Not at hg
      rw [ip_U_query Q wh _ k hk (by simp; omega), ip_U_query Q wh _ k hk (by simp; omega)]
      rw [hk', ip_U_query Q' wh' _ k hk (by simp; omega), ip_U_query Q' wh' _ k hk (by simp; omega)]
      simp
  · funext c
    simp only [oracle]
    rw [M_tmulVec, M_tmulVec, hU0]
    congr 1
    refine Finset.sum_congr rfl fun g _ => ?_
    by_cases hg : g.val < k
    · rw [U_congr (wh' := wh') hk hQ g.succ (by simp; omega),
        U_congr (wh' := wh') hk hQ g.castSucc (by simp; omega)]
      unfold Sg; rw [X_congr hQ g hg.le]
    · push Not at hg
      have h1 : Sg Q g (Q k).1 = 0 := X_orth Q g k hk hg
      have h2 : Sg Q' g (Q k).1 = 0 := by rw [hk']; exact X_orth Q' g k hk hg
      rw [h1, h2]; simp

/-! ### properties of `M` -/

variable (Q wh)

lemma M_normOK (hT : 1 ≤ T) : NormOK (M T Q wh) := by
  intro r
  have hTpos : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have hα : 0 < 1 / (3 * (T : ℝ)) := by positivity
  have hαle : 1 / (3 * (T : ℝ)) ≤ 1 / 3 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  calc ∑ c, |M T Q wh r c|
      ≤ ∑ c, (1 / (3 * (T : ℝ)) * |U T Q wh 0 c| + |xr T Q r| *
          (|U T Q wh (eR T r).1.succ c| + |U T Q wh (eR T r).1.castSucc c|)) := by
        refine Finset.sum_le_sum fun c _ => ?_
        simp only [M, Matrix.of_apply]
        calc _ ≤ |1 / (3 * (T : ℝ)) * U T Q wh 0 c| +
              |xr T Q r * (U T Q wh (eR T r).1.succ c - U T Q wh (eR T r).1.castSucc c)| :=
              abs_add_le _ _
          _ ≤ _ := by
              rw [abs_mul, abs_mul, abs_of_pos hα]
              gcongr
              exact abs_sub _ _
    _ = 1 / (3 * (T : ℝ)) + |xr T Q r| * 2 := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib,
          U_l1, U_l1, U_l1]; ring
    _ ≤ 1 := by have := xr_bound Q r; linarith

/-- witness: the sign pattern of each `u_j` on its own block. -/
noncomputable def wit : Fin ((T + 1) * (T + 2)) → ℝ :=
  fun c => if 0 ≤ U T Q wh (eC T c).1 c then 1 else -1

lemma wit_box : InBox (wit Q wh) := by
  intro c; unfold wit; split_ifs <;> simp

lemma ip_U_omega (j : Fin (T + 1)) : ip (U T Q wh j) (wit Q wh) = 1 := by
  rw [← U_l1 Q wh j, ip]
  refine Finset.sum_congr rfl fun c _ => ?_
  by_cases hc : (eC T c).1 = j
  · unfold wit; rw [hc]
    split_ifs with h
    · rw [mul_one, abs_of_nonneg h]
    · rw [abs_of_neg (lt_of_not_ge h)]; ring
  · rw [U_supp Q wh j c hc]; simp

lemma M_wit (r) : (M T Q wh).mulVec (wit Q wh) r = 1 / (3 * (T : ℝ)) := by
  rw [M_mulVec, ip_U_omega, ip_U_omega, ip_U_omega]; ring

lemma M_key (hT : 1 ≤ T) : ∃ r, (M T Q wh).mulVec wh r ≤ 0 := by
  let c : Fin (T + 1) → ℝ := fun j => ip (U T Q wh j) wh
  obtain ⟨g, hg⟩ := exists_big_step T hT c (ip_U_out Q wh)
  obtain ⟨a, ha⟩ := X_attain Q g
  set Δ := c g.succ - c g.castSucc with hΔ
  have hTpos : (0 : ℝ) < T := by exact_mod_cast hT
  -- choose the sign so that x_r * Δ = -(1/3)|Δ|
  have hsel : ∃ b : Bool, (if b then X T Q g a else - X T Q g a) * Δ = -(1 / 3 * |Δ|) := by
    by_cases h : X T Q g a * Δ ≤ 0
    · refine ⟨true, ?_⟩
      simp only [ite_true]
      rw [← ha, ← abs_mul, abs_of_nonpos h]; ring
    · refine ⟨false, ?_⟩
      simp only [Bool.false_eq_true, ite_false]
      push Not at h
      rw [← ha, ← abs_mul, abs_of_pos h]; ring
  obtain ⟨b, hb⟩ := hsel
  refine ⟨(eR T).symm (g, b, a), ?_⟩
  rw [M_mulVec, xr_symm]
  simp only [Equiv.apply_symm_apply]
  have : (if b then X T Q g a else - X T Q g a) *
      (ip (U T Q wh g.succ) wh - ip (U T Q wh g.castSucc) wh) = -(1 / 3 * |Δ|) := hb
  rw [this]
  have h0 : ip (U T Q wh 0) wh = c 0 := rfl
  rw [h0]
  have : 1 / (3 * (T : ℝ)) * c 0 ≤ 1 / 3 * |Δ| := by
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
    nlinarith [hg]
  linarith

end Construction

/-! ## The adaptive adversary via iteration -/

section Iteration

variable {T : ℕ} (alg : Alg (2 * T * (T + 1)) ((T + 1) * (T + 2)))

/-- queries made by `alg` against `B` -/
def qs (B : Matrix (Fin (2 * T * (T + 1))) (Fin ((T + 1) * (T + 2))) ℝ) :
    ℕ → Query (2 * T * (T + 1)) ((T + 1) * (T + 2)) :=
  fun k => alg.query k (hist B alg k)

noncomputable def Bseq : ℕ → Matrix (Fin (2 * T * (T + 1))) (Fin ((T + 1) * (T + 2))) ℝ
  | 0 => 0
  | m + 1 => M T (qs alg (Bseq m)) (run (Bseq m) alg T)

lemma hist_zero' {n d : ℕ} (A : Matrix (Fin n) (Fin d) ℝ) (a : Alg n d) :
    hist A a 0 = Fin.elim0 := rfl

lemma hist_succ' {n d : ℕ} (A : Matrix (Fin n) (Fin d) ℝ) (a : Alg n d) (k : ℕ) :
    hist A a (k + 1) = Fin.snoc (α := fun _ => Answer n d) (hist A a k)
      (oracle A (a.query k (hist A a k))) := rfl

lemma Bseq_succ (m : ℕ) : Bseq alg (m + 1) = M T (qs alg (Bseq alg m)) (run (Bseq alg m) alg T) :=
  rfl

lemma Bseq_hist (m : ℕ) : ∀ k, k ≤ m → k ≤ T →
    hist (Bseq alg (m + 1)) alg k = hist (Bseq alg m) alg k := by
  induction m with
  | zero =>
    intro k hk _
    obtain rfl : k = 0 := by omega
    rw [hist_zero', hist_zero']
  | succ m ih =>
    intro k
    induction k with
    | zero => intros; rw [hist_zero', hist_zero']
    | succ k ihk =>
      intro hk1 hk2
      have h1 := ihk (by omega) (by omega)
      rw [hist_succ', hist_succ', h1]
      have h2 : oracle (Bseq alg (m + 1 + 1)) (alg.query k (hist (Bseq alg (m + 1)) alg k)) =
          oracle (Bseq alg (m + 1)) (alg.query k (hist (Bseq alg (m + 1)) alg k)) := by
        rw [Bseq_succ alg (m + 1), Bseq_succ alg m]
        have := PD (wh := run (Bseq alg (m + 1)) alg T) (wh' := run (Bseq alg m) alg T)
          (Q := qs alg (Bseq alg (m + 1))) (Q' := qs alg (Bseq alg m)) (k := k) (by omega)
          (fun i hi => by simp only [qs]; rw [ih i (by omega) (by omega)])
        exact this
      rw [h2]

end Iteration

/-- Finite-`T` adversary theorem: against every deterministic `T`-query algorithm there is an
admissible `A` whose value is at least `1/(3T)` while the algorithm's output has value `≤ 0`. -/
theorem adversary (T : ℕ) (hT : 1 ≤ T) (alg : Alg (2 * T * (T + 1)) ((T + 1) * (T + 2))) :
    ∃ A : Matrix (Fin (2 * T * (T + 1))) (Fin ((T + 1) * (T + 2))) ℝ,
      NormOK A ∧ (∃ ω, InBox ω ∧ ∀ i, 1 / (3 * (T : ℝ)) ≤ A.mulVec ω i) ∧
      ∃ i, A.mulVec (run A alg T) i ≤ 0 := by
  refine ⟨Bseq alg (T + 1), ?_, ?_, ?_⟩
  · rw [Bseq_succ]; exact M_normOK _ _ hT
  · rw [Bseq_succ]
    exact ⟨wit _ _, wit_box _ _, fun i => (M_wit _ _ i).ge⟩
  · have hrun : run (Bseq alg (T + 1)) alg T = run (Bseq alg T) alg T := by
      unfold run; rw [Bseq_hist alg T T le_rfl le_rfl]
    rw [hrun, Bseq_succ]
    exact M_key _ _ hT

/-- Main theorem (α = 1): for every `ε ∈ (0, 1/3)` there are dimensions `n, d ≤ ε⁻²` and a
query count `T ≥ 1/(3ε) − 1` such that every deterministic algorithm making `T` two-sided matvec calls
(hence every one making at most `T` calls) fails to return an ε-suboptimal point on some admissible `A`. -/
theorem main (ε : ℝ) (hε0 : 0 < ε) (hε : ε < 1 / 3) :
    ∃ n d T : ℕ, 1 / (3 * ε) - 1 ≤ (T : ℝ) ∧ (n : ℝ) ≤ 1 / ε ^ 2 ∧ (d : ℝ) ≤ 1 / ε ^ 2 ∧
      ∀ alg : Alg n d, ∃ A : Matrix (Fin n) (Fin d) ℝ, NormOK A ∧ ¬ EpsSubopt A (run A alg T) ε := by
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = 1 / (3 * ε) := ⟨_, rfl⟩
  have hx1 : 1 < x := by rw [hx, lt_div_iff₀ (by positivity)]; linarith
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = ⌈x⌉₊ := ⟨_, rfl⟩
  have hNx : x ≤ N := hN ▸ Nat.le_ceil x
  have hNx' : (N : ℝ) < x + 1 := hN ▸ Nat.ceil_lt_add_one (by linarith)
  have hN1 : 1 < N := by
    have : (1 : ℝ) < N := lt_of_lt_of_le hx1 hNx
    exact_mod_cast this
  obtain ⟨T, hT⟩ : ∃ T : ℕ, T = N - 1 := ⟨_, rfl⟩
  have hT1 : 1 ≤ T := by omega
  have hTcast : (T : ℝ) = N - 1 := by
    rw [hT, Nat.cast_sub (by omega)]; simp
  have hTlt : (T : ℝ) < x := by linarith
  have hT0 : (0 : ℝ) ≤ T := by positivity
  have hε2 : 1 / ε ^ 2 = 9 * x ^ 2 := by rw [hx]; field_simp; ring
  refine ⟨2 * T * (T + 1), (T + 1) * (T + 2), T, ?_, ?_, ?_, ?_⟩
  · rw [← hx]; linarith
  · push_cast
    rw [hε2]
    have h1 : (T : ℝ) * (T + 1) ≤ x * (x + 1) :=
      mul_le_mul hTlt.le (by linarith) (by positivity) (by linarith)
    nlinarith
  · push_cast
    rw [hε2]
    have h2 : ((T : ℝ) + 1) * (T + 2) ≤ (x + 1) * (x + 2) :=
      mul_le_mul (by linarith) (by linarith) (by positivity) (by linarith)
    nlinarith
  · intro alg
    obtain ⟨A, hA, ⟨ω, hω, hωv⟩, i, hi⟩ := adversary T hT1 alg
    refine ⟨A, hA, fun hs => ?_⟩
    obtain ⟨j, hj⟩ := hs.2 ω hω i
    have hTpos : (0 : ℝ) < T := by exact_mod_cast hT1
    have hlt : ε < 1 / (3 * (T : ℝ)) := by
      rw [lt_div_iff₀ (by positivity)]
      have h3 := mul_lt_mul_of_pos_right hTlt (by positivity : (0 : ℝ) < 3 * ε)
      rw [hx, div_mul_cancel₀ _ (by positivity)] at h3
      linarith
    linarith [hωv j]

end BoxSimplex
