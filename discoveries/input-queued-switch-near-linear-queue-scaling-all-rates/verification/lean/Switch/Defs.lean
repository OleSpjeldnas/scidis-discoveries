import Mathlib.Probability.ProductMeasure
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Moments.Variance
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-! # Input-queued switch: model and shared definitions -/

open MeasureTheory
open scoped BigOperators ENNReal

namespace Switch

/-- One slot of arrivals: `a i j = true` iff a packet arrives for the pair (input `i`, output `j`). -/
abbrev Arr (n : ℕ) := Fin n → Fin n → Bool
/-- Queue matrices. -/
abbrev QMat (n : ℕ) := Fin n → Fin n → ℕ
/-- Ports: inputs `inl i`, outputs `inr j`. -/
abbrev Port (n : ℕ) := Fin n ⊕ Fin n

/-- At most one `true` in each row and each column. -/
def IsSched {n : ℕ} (s : Fin n → Fin n → Bool) : Prop :=
  (∀ i j j', s i j = true → s i j' = true → j = j') ∧
  (∀ i i' j, s i j = true → s i' j = true → i = i')

/-- The set `S` of schedules: 0-1 matrices with at most one 1 in each row and column. -/
abbrev Sched (n : ℕ) := {s : Fin n → Fin n → Bool // IsSched s}

/-- One slot of the dynamics: `Q_ij - σ_ij 1{Q_ij > 0} + a_ij` (natural subtraction). -/
def next {n : ℕ} (q : QMat n) (s : Sched n) (a : Arr n) : QMat n :=
  fun i j => q i j - (s.1 i j).toNat + (a i j).toNat

/-- Total backlog. -/
def total {n : ℕ} (q : QMat n) : ℕ := ∑ i, ∑ j, q i j

/-- `ρ(λ)`: the largest row sum or column sum. -/
noncomputable def load {n : ℕ} (lam : Fin n → Fin n → ℝ) : ℝ :=
  max (⨆ i, ∑ j, lam i j) (⨆ j, ∑ i, lam i j)

/-! ## Stationary policies, positive recurrence and cost -/

/-- Probability of the arrival matrix `a` in one slot (independent Bernoulli entries). -/
noncomputable def arrProb {n : ℕ} (lam : Fin n → Fin n → ℝ) (a : Arr n) : ℝ :=
  ∏ i, ∏ j, if a i j then lam i j else 1 - lam i j

/-- Transition probability of the Markov chain of the stationary policy `π`. -/
noncomputable def trans {n : ℕ} (lam : Fin n → Fin n → ℝ) (π : QMat n → Sched n) (x y : QMat n) :
    ℝ≥0∞ :=
  ∑ a : Arr n, if next x (π x) a = y then ENNReal.ofReal (arrProb lam a) else 0

/-- `taboo k x = P_0(Q(k) = x and Q(1), …, Q(k) ≠ 0)` for the chain started from the zero matrix. -/
noncomputable def taboo {n : ℕ} (lam : Fin n → Fin n → ℝ) (π : QMat n → Sched n) :
    ℕ → QMat n → ℝ≥0∞
  | 0, x => if x = 0 then 1 else 0
  | k + 1, y => if y = 0 then 0 else ∑' x, taboo lam π k x * trans lam π x y

/-- `E_0 τ = ∑_k P_0(τ > k)`, `τ` the first return time to the zero matrix. -/
noncomputable def meanReturn {n : ℕ} (lam : Fin n → Fin n → ℝ) (π : QMat n → Sched n) : ℝ≥0∞ :=
  ∑' k, ∑' x, taboo lam π k x

/-- The chain started from the zero matrix is positive recurrent. -/
def PosRec {n : ℕ} (lam : Fin n → Fin n → ℝ) (π : QMat n → Sched n) : Prop :=
  meanReturn lam π ≠ ⊤

/-- The stationary law of the chain on the class of the zero matrix (cycle formula). -/
noncomputable def statLaw {n : ℕ} (lam : Fin n → Fin n → ℝ) (π : QMat n → Sched n) (x : QMat n) :
    ℝ≥0∞ :=
  (∑' k, taboo lam π k x) / meanReturn lam π

open Classical in
/-- Cost of a stationary policy: stationary mean of the total backlog if positive recurrent, else `∞`. -/
noncomputable def cost {n : ℕ} (lam : Fin n → Fin n → ℝ) (π : QMat n → Sched n) : ℝ≥0∞ :=
  if PosRec lam π then ∑' x, statLaw lam π x * (total x : ℝ≥0∞) else ⊤

/-- `Q*(n, λ)`: infimum of the cost over all stationary policies. -/
noncomputable def Qstar {n : ℕ} (lam : Fin n → Fin n → ℝ) : ℝ≥0∞ := ⨅ π : QMat n → Sched n, cost lam π

/-! ## Probability space of all arrivals and causal policies (proof devices) -/

/-- Sample space: `ω (t, i, j)` says whether a packet for `(i,j)` arrives in slot `t`. -/
abbrev Om (n : ℕ) := ℕ × Fin n × Fin n → Bool

/-- Bernoulli law on `Bool`, with the parameter clamped to `[0,1]`. -/
noncomputable def bern (p : ℝ) : Measure Bool :=
  ENNReal.ofReal (max 0 (min p 1)) • Measure.dirac true +
    ENNReal.ofReal (1 - max 0 (min p 1)) • Measure.dirac false

instance (p : ℝ) : IsProbabilityMeasure (bern p) := by
  constructor
  have h0 : (0:ℝ) ≤ max 0 (min p 1) := le_max_left _ _
  have h1 : max 0 (min p 1) ≤ (1:ℝ) := max_le zero_le_one (min_le_right _ _)
  simp only [bern, Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add h0 (by linarith)]
  simp

/-- Law of all arrivals: independent Bernoulli entries. -/
noncomputable def mu {n : ℕ} (lam : Fin n → Fin n → ℝ) : Measure (Om n) :=
  Measure.infinitePi (fun e : ℕ × Fin n × Fin n => bern (lam e.2.1 e.2.2))

instance {n : ℕ} (lam : Fin n → Fin n → ℝ) : IsProbabilityMeasure (mu lam) := by
  unfold mu; infer_instance

/-- `ω` and `ω'` have the same arrivals in the slots of `[s, t)`. -/
def AgreeOn {n : ℕ} (s t : ℕ) (ω ω' : Om n) : Prop :=
  ∀ r, s ≤ r → r < t → ∀ i j, ω (r, i, j) = ω' (r, i, j)

/-- A causal policy: the schedule of slot `t` depends on the arrivals of slots `< t`. -/
structure CausalPolicy (n : ℕ) where
  act : ℕ → Om n → Sched n
  causal : ∀ t ω ω', AgreeOn 0 t ω ω' → act t ω = act t ω'

/-- Queue process of a causal policy from the empty switch. -/
def qproc {n : ℕ} (ψ : CausalPolicy n) : ℕ → Om n → QMat n
  | 0, _ => 0
  | t + 1, ω => next (qproc ψ t ω) (ψ.act t ω) (fun i j => ω (t, i, j))

/-- Arrivals of the pair `(i,j)` in the slots `[s, t)`. -/
def arrivals {n : ℕ} (ω : Om n) (s t : ℕ) : QMat n :=
  fun i j => ∑ r ∈ Finset.Ico s t, (ω (r, i, j)).toNat

/-! ## Port degrees, cuts and traffic classes -/

/-- Degree of an integer matrix at a port. -/
def deg {n : ℕ} (q : QMat n) : Port n → ℕ
  | .inl i => ∑ j, q i j
  | .inr j => ∑ i, q i j

/-- Degree of a real matrix at a port. -/
def degR {n : ℕ} (Q : Fin n → Fin n → ℝ) : Port n → ℝ
  | .inl i => ∑ j, Q i j
  | .inr j => ∑ i, Q i j

/-- Total weight. -/
def wt {n : ℕ} (Q : Fin n → Fin n → ℝ) : ℝ := ∑ i, ∑ j, Q i j

/-- Weight of `Q` from the inputs in `S` to the outputs in `C \ S`. -/
def rect {n : ℕ} (Q : Fin n → Fin n → ℝ) (C S : Finset (Port n)) : ℝ :=
  ∑ i, ∑ j, if Sum.inl i ∈ S ∧ Sum.inr j ∈ C \ S then Q i j else 0

/-- Internal cut of `S ⊆ C`. -/
def cutw {n : ℕ} (Q : Fin n → Fin n → ℝ) (C S : Finset (Port n)) : ℝ :=
  rect Q C S + rect Q C (C \ S)

/-- The part with label `c` of a labelled partition of the ports. -/
def cell {n : ℕ} (part : Port n → ℕ) (c : ℕ) : Finset (Port n) :=
  Finset.univ.filter (fun v => part v = c)

/-- `Λ = 1 + ln(2n)`. -/
noncomputable def Lam (n : ℕ) : ℝ := 1 + Real.log (2 * n)

/-- Restriction of the rates to the pairs of a mask. -/
def masked {n : ℕ} (lam : Fin n → Fin n → ℝ) (mask : Fin n → Fin n → Bool) : Fin n → Fin n → ℝ :=
  fun i j => if mask i j then lam i j else 0

/-- Restriction of an integer matrix to a mask. -/
def maskN {n : ℕ} (mask : Fin n → Fin n → Bool) (q : QMat n) : QMat n :=
  fun i j => if mask i j then q i j else 0

/-- One traffic class: a set of pairs, joined inside the parts of a partition, every part having
minimum cut at least `κ`, with total weight at most `4 κ n`. -/
structure ClassData {n : ℕ} (lam : Fin n → Fin n → ℝ) where
  mask : Fin n → Fin n → Bool
  part : Port n → ℕ
  kap : ℝ
  kap_pos : 0 < kap
  kap_le : kap ≤ 1
  inside : ∀ i j, mask i j = true → part (.inl i) = part (.inr j)
  conn : ∀ c, ∀ S ⊆ cell part c, S.Nonempty → S ≠ cell part c →
    kap ≤ cutw (masked lam mask) (cell part c) S
  weight : wt (masked lam mask) ≤ 4 * kap * n

/-- Rates of the class. -/
abbrev ClassData.Q {n : ℕ} {lam : Fin n → Fin n → ℝ} (D : ClassData lam) : Fin n → Fin n → ℝ :=
  masked lam D.mask

/-- Admissible rates used in the construction. -/
structure Adm {n : ℕ} (lam : Fin n → Fin n → ℝ) : Prop where
  nonneg : ∀ i j, 0 ≤ lam i j
  le_one : ∀ i j, lam i j ≤ 1
  row : ∀ i, ∑ j, lam i j ≤ 1
  col : ∀ j, ∑ i, lam i j ≤ 1

end Switch
