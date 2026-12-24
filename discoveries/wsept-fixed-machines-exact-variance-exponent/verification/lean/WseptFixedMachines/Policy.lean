import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Probability.Independence.Basic

/-!
# Stochastic parallel-machine scheduling model `P_m || E[Σ w_j C_j]`

This file defines a faithful continuous-time, censored-observation, event-driven model of
adaptive, randomized, idling, non-anticipatory nonpreemptive scheduling policies on `m ≥ 1`
identical parallel machines with `n` independent nonnegative jobs.

Key modeling design:
- Processing times live on the canonical product space `Fin n → ℝ≥0` under `Measure.pi I.law`
  (we also provide `Instance.ofIndep` and `Instance.ofIndep_map_eq_P` to bridge any probability
  space `(Ω, ℙ)` with `ProbabilityTheory.iIndepFun`).
- A policy `Policy m n` carries an arbitrary probability space `(Ξ, ν)` (in `Type 0`) for its
  independent randomization, and a measurable decision function
  `decide : Ξ → Obs m n → Bool × ℝ≥0 × Fin (n + 1) × Fin m`.
  - `Obs m n = ℝ≥0∞ × (Fin n → Fin (n + 1) × Bool × Fin m × ℝ≥0∞ × ℝ≥0∞)` exposes:
    1. the current decision clock `t`;
    2. for each job `j`: its decision-order rank (`0` = unstarted, `r + 1` = started at step `r`),
       whether it has completed by time `t`, its assigned machine, its start time, and
       its completion time **only if completed** (`0` while running or unstarted — strictly
       censoring the remaining duration of every currently-running job).
  - `decide ξ obs = (false, _, _, _)` means **wait** until the next completion event (or halt
    if no job is running, leaving unstarted jobs at start time `⊤`).
  - `decide ξ obs = (true, τ, jcode, i)` means: if `jcode.val < n`, **start** unstarted job
    `j = ⟨jcode.val, _⟩` on free machine `i` at time `max t τ` provided no currently-running job
    finishes at or before `max t τ`; otherwise advance to the earliest completion event
    `c_min ≤ max t τ` (revealing all jobs completing at `c_min`) and re-consult the policy.
    (Invalid requests — `jcode.val ≥ n`, already-started job, or busy machine — act as `wait`.
    Using `Fin (n + 1)` ensures `Policy m 0` is inhabited so `OPT m 0 = 0`.)
- Because `wpotential = 2 * (n - startedCount) + running.card` starts at `2 * n` and strictly
  decreases on every non-halting step, `2 * n + 1` steps always terminate with `t = ⊤`.
- `OPT` is the infimum of expected weighted completion time in `ℝ≥0∞` over all `Policy m n`.
- Nonvacuity witnesses are constructed explicitly:
  - `listPolicy` (deterministic static list scheduler, matching `WseptGapGeneral.minMachine`),
  - `randListPolicy` (fair-coin randomized choice between two static list orders),
  - `idlingListPolicy` (policy that idles on all empty machines until time `d > 0`).
-/

namespace WseptFixedMachines

open MeasureTheory Set
open scoped ENNReal NNReal

/-! ## Instances and moments -/

/-- A finite stochastic scheduling instance with `n` independent nonnegative jobs.
Weights are nonnegative reals (`ℝ≥0`) and processing-time means satisfy `0 < μ_j < ∞`. -/
structure Instance (n : ℕ) where
  law : Fin n → Measure ℝ≥0
  prob : ∀ j, IsProbabilityMeasure (law j)
  w : Fin n → ℝ≥0
  mean_pos : ∀ j, 0 < ∫⁻ p, (p : ℝ≥0∞) ∂(law j)
  mean_lt_top : ∀ j, ∫⁻ p, (p : ℝ≥0∞) ∂(law j) < ⊤

attribute [instance] Instance.prob

namespace Instance

variable {n : ℕ} (I : Instance n)

/-- Product probability measure over job processing times `Fin n → ℝ≥0`. -/
noncomputable def P : Measure (Fin n → ℝ≥0) := Measure.pi I.law

instance : IsProbabilityMeasure I.P := by unfold P; infer_instance

/-- Mean processing time `μ_j = E[P_j]` in `ℝ≥0∞`. -/
noncomputable def meanE (j : Fin n) : ℝ≥0∞ := ∫⁻ p, (p : ℝ≥0∞) ∂(I.law j)

/-- Mean processing time `μ_j` as a real number. -/
noncomputable def mean (j : Fin n) : ℝ := (I.meanE j).toReal

/-- Second moment `E[P_j^2]` in `ℝ≥0∞`. -/
noncomputable def secondE (j : Fin n) : ℝ≥0∞ := ∫⁻ p, (p : ℝ≥0∞) ^ 2 ∂(I.law j)

/-- Second moment `E[P_j^2]` as a real number. -/
noncomputable def second (j : Fin n) : ℝ := (I.secondE j).toReal

/-- Variance `Var(P_j) = E[P_j^2] - μ_j^2`. -/
noncomputable def var (j : Fin n) : ℝ := I.second j - I.mean j ^ 2

/-- SCV bound: finite second moments with `E[P_j^2] ≤ (Δ + 1) * μ_j^2`. -/
def SCVLe (Δ : ℝ) : Prop :=
  ∀ j, I.secondE j ≤ ENNReal.ofReal ((Δ + 1) * I.mean j ^ 2)

lemma mean_pos' (j : Fin n) : 0 < I.mean j :=
  ENNReal.toReal_pos (I.mean_pos j).ne' (I.mean_lt_top j).ne

lemma mean_nonneg (j : Fin n) : 0 ≤ I.mean j := (I.mean_pos' j).le

lemma ofReal_mean (j : Fin n) : ENNReal.ofReal (I.mean j) = I.meanE j :=
  ENNReal.ofReal_toReal (I.mean_lt_top j).ne

lemma secondE_lt_top_of_SCVLe {Δ : ℝ} (hSCV : I.SCVLe Δ) (j : Fin n) : I.secondE j < ⊤ :=
  lt_of_le_of_lt (hSCV j) ENNReal.ofReal_lt_top

lemma second_le_of_SCVLe {Δ : ℝ} (hΔ : 0 ≤ Δ) (hSCV : I.SCVLe Δ) (j : Fin n) :
    I.second j ≤ (Δ + 1) * I.mean j ^ 2 := by
  have hnn : 0 ≤ (Δ + 1) * I.mean j ^ 2 := by positivity
  calc I.second j = (I.secondE j).toReal := rfl
    _ ≤ (ENNReal.ofReal ((Δ + 1) * I.mean j ^ 2)).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top (hSCV j)
    _ = (Δ + 1) * I.mean j ^ 2 := ENNReal.toReal_ofReal hnn

lemma var_le_of_SCVLe {Δ : ℝ} (hΔ : 0 ≤ Δ) (hSCV : I.SCVLe Δ) (j : Fin n) :
    I.var j ≤ Δ * I.mean j ^ 2 := by
  unfold var; linarith [I.second_le_of_SCVLe hΔ hSCV j]

/-- Equal-ratio version of `I` with weights `w_j = μ_j`. -/
noncomputable def eqRatio : Instance n where
  law := I.law
  prob := I.prob
  w := fun j => (I.meanE j).toNNReal
  mean_pos := I.mean_pos
  mean_lt_top := I.mean_lt_top

lemma eqRatio_w_coe (j : Fin n) : ((I.eqRatio.w j : ℝ≥0) : ℝ≥0∞) = I.meanE j := by
  change ((I.meanE j).toNNReal : ℝ≥0∞) = I.meanE j
  exact ENNReal.coe_toNNReal (I.mean_lt_top j).ne

lemma eqRatio_w_real (j : Fin n) : (I.eqRatio.w j : ℝ) = I.mean j := rfl

lemma eqRatio_SCVLe {Δ : ℝ} (hSCV : I.SCVLe Δ) : I.eqRatio.SCVLe Δ := hSCV

/-- Bridge from an arbitrary probability space `(Ω, μ)` with mutually independent nonnegative
processing times `X : Fin n → Ω → ℝ≥0`. -/
noncomputable def ofIndep {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (X : Fin n → Ω → ℝ≥0) (hmeas : ∀ j, Measurable (X j))
    (w : Fin n → ℝ≥0)
    (hmean_pos : ∀ j, 0 < ∫⁻ ω, (X j ω : ℝ≥0∞) ∂μ)
    (hmean_lt_top : ∀ j, ∫⁻ ω, (X j ω : ℝ≥0∞) ∂μ < ⊤) : Instance n where
  law := fun j => μ.map (X j)
  prob := fun j => ⟨by
    rw [Measure.map_apply (hmeas j) MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  w := w
  mean_pos := fun j => by
    rw [lintegral_map ENNReal.continuous_coe.measurable (hmeas j)]; exact hmean_pos j
  mean_lt_top := fun j => by
    rw [lintegral_map ENNReal.continuous_coe.measurable (hmeas j)]; exact hmean_lt_top j

/-- The joint law of mutually independent random variables equals `Instance.P`. -/
lemma ofIndep_map_eq_P {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (X : Fin n → Ω → ℝ≥0) (hmeas : ∀ j, Measurable (X j))
    (hind : ProbabilityTheory.iIndepFun X μ) (w : Fin n → ℝ≥0)
    (hmean_pos : ∀ j, 0 < ∫⁻ ω, (X j ω : ℝ≥0∞) ∂μ)
    (hmean_lt_top : ∀ j, ∫⁻ ω, (X j ω : ℝ≥0∞) ∂μ < ⊤) :
    μ.map (fun ω j => X j ω) = (ofIndep μ X hmeas w hmean_pos hmean_lt_top).P :=
  (ProbabilityTheory.iIndepFun_iff_map_fun_eq_pi_map (fun j => (hmeas j).aemeasurable)).mp hind

/-- Own cost `∑ w_j μ_j` in `ℝ≥0∞`. -/
noncomputable def ownE : ℝ≥0∞ := ∑ j, (I.w j : ℝ≥0∞) * I.meanE j

/-- Own cost `∑ w_j μ_j` as a real number. -/
noncomputable def own : ℝ := ∑ j, (I.w j : ℝ) * I.mean j

lemma ownE_lt_top : I.ownE < ⊤ :=
  ENNReal.sum_lt_top.mpr fun j _ => ENNReal.mul_lt_top ENNReal.coe_lt_top (I.mean_lt_top j)

lemma ownE_toReal : I.ownE.toReal = I.own := by
  unfold ownE own
  rw [ENNReal.toReal_sum (fun j _ =>
    (ENNReal.mul_lt_top ENNReal.coe_lt_top (show I.meanE j < ⊤ from I.mean_lt_top j)).ne)]
  exact Finset.sum_congr rfl fun j _ => by rw [ENNReal.toReal_mul, ENNReal.coe_toReal]; rfl

/-- Strict tail probability `q_j(u) = P(P_j > u)`. -/
noncomputable def tailProb (j : Fin n) (u : ℝ) : ℝ :=
  (I.law j {p : ℝ≥0 | u < (p : ℝ)}).toReal

/-- Total hazard function `Q_I(u) = ∑_j P(P_j > u)`. -/
noncomputable def Q (u : ℝ) : ℝ := ∑ j, I.tailProb j u

/-- Critical threshold `t*_I = inf { u ≥ 0 | Q_I(u) ≤ 1 }`. -/
noncomputable def tstar : ℝ := sInf {u : ℝ | 0 ≤ u ∧ I.Q u ≤ 1}

lemma tailProb_nonneg (j : Fin n) (u : ℝ) : 0 ≤ I.tailProb j u := ENNReal.toReal_nonneg

lemma tailProb_le_one (j : Fin n) (u : ℝ) : I.tailProb j u ≤ 1 := by
  unfold tailProb
  calc (I.law j {p : ℝ≥0 | u < (p : ℝ)}).toReal
      ≤ (I.law j Set.univ).toReal :=
        ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Set.subset_univ _))
    _ = 1 := by simp

lemma Q_nonneg (u : ℝ) : 0 ≤ I.Q u := Finset.sum_nonneg fun j _ => I.tailProb_nonneg j u

lemma tailProb_antitone (j : Fin n) : Antitone (I.tailProb j) := fun _ _ hab =>
  ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun _ hp => lt_of_le_of_lt hab hp)

lemma Q_antitone : Antitone I.Q := fun _ _ hab =>
  Finset.sum_le_sum fun j _ => I.tailProb_antitone j hab

lemma Q_antitoneOn : AntitoneOn I.Q (Set.Ioi 0) := I.Q_antitone.antitoneOn _

lemma Q_le_card (u : ℝ) : I.Q u ≤ n := by
  calc I.Q u = ∑ j : Fin n, I.tailProb j u := rfl
    _ ≤ ∑ _j : Fin n, (1 : ℝ) := Finset.sum_le_sum fun j _ => I.tailProb_le_one j u
    _ = n := by simp

end Instance

/-! ## Censored event-driven adaptive randomized idling policies -/

/-- Censored observation of one job: `(order, completed, mach, start, finish)` where
`finish = 0` while unstarted or running (strictly censoring remaining duration). -/
abbrev JobObs (m n : ℕ) := Fin (n + 1) × Bool × Fin m × ℝ≥0∞ × ℝ≥0∞

/-- Full censored observation visible to a policy at decision clock `t`. -/
abbrev Obs (m n : ℕ) := ℝ≥0∞ × (Fin n → JobObs m n)

/-- Raw decision encoding `(go, τ, jcode, i)`: `go = false` waits; `go = true` starts
`j = ⟨jcode, _⟩` (if `jcode < n`) on machine `i` at `max t τ` (otherwise waits). -/
abbrev Dec (m n : ℕ) := Bool × ℝ≥0 × Fin (n + 1) × Fin m

/-- Execution state of the simulator on `m` identical machines and `n` jobs. -/
structure State (m n : ℕ) where
  t : ℝ≥0∞
  startedCount : ℕ
  rank : Fin n → Fin (n + 1)
  done : Fin n → Bool
  mach : Fin n → Fin m
  start : Fin n → ℝ≥0∞
  finish : Fin n → ℝ≥0∞

namespace State

variable {m n : ℕ}

def init (hm : 0 < m) : State m n where
  t := 0
  startedCount := 0
  rank := fun _ => 0
  done := fun _ => false
  mach := fun _ => ⟨0, hm⟩
  start := fun _ => ⊤
  finish := fun _ => ⊤

def isStarted (s : State m n) (j : Fin n) : Bool := decide (s.rank j ≠ 0)

def isRunning (s : State m n) (j : Fin n) : Bool := s.isStarted j && !s.done j

def isFree (s : State m n) (i : Fin m) : Bool :=
  (List.finRange n).all fun j => !(s.isRunning j && decide (s.mach j = i))

noncomputable def nextComp (s : State m n) : ℝ≥0∞ :=
  (Finset.univ.filter fun j => s.isRunning j).inf s.finish

def toObs (s : State m n) : Obs m n :=
  (s.t, fun j => (s.rank j, s.done j, s.mach j, s.start j, if s.done j then s.finish j else 0))

def startedSet (s : State m n) : Finset (Fin n) :=
  Finset.univ.filter fun j => s.rank j ≠ 0

noncomputable def advanceTo (s : State m n) (t' : ℝ≥0∞) : State m n where
  t := t'
  startedCount := s.startedCount
  rank := s.rank
  done := fun j => s.done j || (s.isStarted j && decide (s.finish j ≤ t'))
  mach := s.mach
  start := s.start
  finish := s.finish

noncomputable def waitStep (s : State m n) : State m n :=
  let c := s.nextComp
  if c = ⊤ then { s with t := ⊤ } else s.advanceTo c

noncomputable def startJob (s : State m n) (p : Fin n → ℝ≥0) (τ' : ℝ≥0∞) (j : Fin n) (i : Fin m) :
    State m n :=
  let c := τ' + (p j : ℝ≥0∞)
  let r : Fin (n + 1) := ⟨min (s.startedCount + 1) n, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩
  { t := τ'
    startedCount := s.startedCount + 1
    rank := Function.update s.rank j r
    done := Function.update s.done j (decide (c ≤ τ'))
    mach := Function.update s.mach j i
    start := Function.update s.start j τ'
    finish := Function.update s.finish j c }

noncomputable def step (decideFn : Obs m n → Dec m n) (p : Fin n → ℝ≥0) (s : State m n) : State m n :=
  if s.t = ⊤ then s
  else
    let d := decideFn s.toObs
    if d.1 then
      if hjn : d.2.2.1.1 < n then
        let τ' := max s.t (d.2.1 : ℝ≥0∞)
        let j : Fin n := ⟨d.2.2.1.1, hjn⟩
        let i := d.2.2.2
        if !s.isStarted j && s.isFree i && s.startedCount < n then
          if τ' < s.nextComp then s.startJob p τ' j i else s.waitStep
        else s.waitStep
      else s.waitStep
    else s.waitStep

noncomputable def run (decideFn : Obs m n → Dec m n) (p : Fin n → ℝ≥0) : ℕ → State m n → State m n
  | 0, s => s
  | k + 1, s => run decideFn p k (step decideFn p s)

noncomputable def exec (hm : 0 < m) (decideFn : Obs m n → Dec m n) (p : Fin n → ℝ≥0) : State m n :=
  run decideFn p (2 * n + 1) (init hm)

end State

/-- An adaptive, possibly randomized, idling, non-anticipatory, censored-observation scheduling
policy on `m` identical machines and `n` jobs. -/
structure Policy (m n : ℕ) where
  Ξ : Type
  [instM : MeasurableSpace Ξ]
  ν : Measure Ξ
  [instP : IsProbabilityMeasure ν]
  decide : Ξ → Obs m n → Dec m n
  measurable_decide : Measurable (Function.uncurry decide)

attribute [instance] Policy.instM Policy.instP

noncomputable def Policy.exec {m n : ℕ} (hm : 0 < m) (π : Policy m n)
    (x : π.Ξ × (Fin n → ℝ≥0)) : State m n :=
  State.exec hm (π.decide x.1) x.2

noncomputable def Policy.meas {m n : ℕ} (I : Instance n) (π : Policy m n) :
    Measure (π.Ξ × (Fin n → ℝ≥0)) := π.ν.prod I.P

instance {m n : ℕ} (I : Instance n) (π : Policy m n) : IsProbabilityMeasure (π.meas I) := by
  unfold Policy.meas; infer_instance

noncomputable def Policy.startTime {m n : ℕ} (hm : 0 < m) (π : Policy m n)
    (x : π.Ξ × (Fin n → ℝ≥0)) (j : Fin n) : ℝ≥0∞ := (π.exec hm x).start j

noncomputable def Policy.completionTime {m n : ℕ} (hm : 0 < m) (π : Policy m n)
    (x : π.Ξ × (Fin n → ℝ≥0)) (j : Fin n) : ℝ≥0∞ := (π.exec hm x).finish j

noncomputable def Policy.cost {m n : ℕ} (hm : 0 < m) (I : Instance n) (π : Policy m n) : ℝ≥0∞ :=
  ∫⁻ x, (∑ j : Fin n, (I.w j : ℝ≥0∞) * π.completionTime hm x j) ∂(π.meas I)

noncomputable def OPT (m n : ℕ) (hm : 0 < m) (I : Instance n) : ℝ≥0∞ :=
  ⨅ π : Policy m n, π.cost hm I

/-! ## Structural invariants -/

section StateInvariants

variable {m n : ℕ}

structure Valid (p : Fin n → ℝ≥0) (s : State m n) : Prop where
  startedCount_eq : s.startedCount = s.startedSet.card
  startedCount_le : s.startedCount ≤ n
  rank_le : ∀ j, (s.rank j : ℕ) ≤ s.startedCount
  rank_inj : ∀ j₁ j₂, s.rank j₁ ≠ 0 → s.rank j₁ = s.rank j₂ → j₁ = j₂
  rank_surj : ∀ r : ℕ, 0 < r → r ≤ s.startedCount → ∃ j, (s.rank j : ℕ) = r
  start_eq_top_iff : ∀ j, s.start j = ⊤ ↔ s.rank j = 0
  start_le_t : ∀ j, s.rank j ≠ 0 → s.start j ≤ s.t
  start_mono : ∀ j₁ j₂, s.rank j₁ ≠ 0 → (s.rank j₁ : ℕ) ≤ (s.rank j₂ : ℕ) →
    s.start j₁ ≤ s.start j₂
  finish_eq : ∀ j, s.finish j = s.start j + (p j : ℝ≥0∞)
  done_iff : ∀ j, s.done j = true ↔ s.rank j ≠ 0 ∧ s.finish j ≤ s.t
  mach_disj : ∀ j₁ j₂, j₁ ≠ j₂ → s.rank j₁ ≠ 0 → s.rank j₂ ≠ 0 → s.mach j₁ = s.mach j₂ →
    (s.rank j₁ : ℕ) < (s.rank j₂ : ℕ) → s.finish j₁ ≤ s.start j₂

lemma State.mem_startedSet_iff (s : State m n) (j : Fin n) :
    j ∈ s.startedSet ↔ s.rank j ≠ 0 := by simp [State.startedSet]

lemma State.isStarted_iff (s : State m n) (j : Fin n) : s.isStarted j = true ↔ s.rank j ≠ 0 := by
  simp [State.isStarted]

lemma State.isRunning_iff (s : State m n) (j : Fin n) :
    s.isRunning j = true ↔ s.rank j ≠ 0 ∧ s.done j = false := by
  simp [State.isRunning, State.isStarted]

lemma State.isFree_iff (s : State m n) (i : Fin m) :
    s.isFree i = true ↔ ∀ j, s.isRunning j = true → s.mach j ≠ i := by
  simp only [State.isFree, List.all_eq_true, List.mem_finRange, true_implies, Bool.not_eq_true',
    Bool.and_eq_false_iff, decide_eq_false_iff_not]
  exact ⟨fun h j hj => (h j).resolve_left (by simp [hj]), fun h j => by
    by_cases hj : s.isRunning j = true
    · exact Or.inr (h j hj)
    · exact Or.inl (Bool.eq_false_iff.mpr hj)⟩

lemma State.waitStep_startedSet (s : State m n) :
    s.waitStep.startedSet = s.startedSet := by
  unfold State.waitStep; dsimp only; split_ifs <;> rfl

lemma State.waitStep_fields (s : State m n) :
    s.waitStep.startedCount = s.startedCount ∧ s.waitStep.rank = s.rank ∧
    s.waitStep.mach = s.mach ∧ s.waitStep.start = s.start ∧ s.waitStep.finish = s.finish := by
  unfold State.waitStep; dsimp only; split_ifs <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩

lemma State.startJob_startedSet (s : State m n) (p : Fin n → ℝ≥0) (τ' : ℝ≥0∞) (j : Fin n)
    (i : Fin m) (hcnt : s.startedCount < n) :
    (s.startJob p τ' j i).startedSet = insert j s.startedSet := by
  ext k
  simp only [State.mem_startedSet_iff, Finset.mem_insert, State.startJob]
  by_cases hkj : k = j
  · subst hkj
    simp only [Function.update_self, ne_eq, true_or, iff_true]
    intro h; have := congrArg Fin.val h; simp [Nat.min_eq_left hcnt] at this
  · simp [hkj]

lemma State.valid_init (hm : 0 < m) (p : Fin n → ℝ≥0) : Valid p (State.init hm) where
  startedCount_eq := by simp [State.init, State.startedSet]
  startedCount_le := by simp [State.init]
  rank_le := by simp [State.init]
  rank_inj := by simp [State.init]
  rank_surj := by intro r h1 h2; simp [State.init] at h2; omega
  start_eq_top_iff := by simp [State.init]
  start_le_t := by simp [State.init]
  start_mono := by simp [State.init]
  finish_eq := by simp [State.init]
  done_iff := by simp [State.init]
  mach_disj := by simp [State.init]

lemma Valid.t_lt_finish_of_running {p : Fin n → ℝ≥0} {s : State m n} (hv : Valid p s)
    {j : Fin n} (hr : s.isRunning j = true) : s.t < s.finish j := by
  rw [State.isRunning_iff] at hr
  by_contra h; rw [not_lt] at h
  have := (hv.done_iff j).mpr ⟨hr.1, h⟩; simp [hr.2] at this

lemma Valid.t_lt_nextComp {p : Fin n → ℝ≥0} {s : State m n} (hv : Valid p s)
    (ht : s.t ≠ ⊤) : s.t < s.nextComp := by
  unfold State.nextComp
  rw [Finset.lt_inf_iff (lt_top_iff_ne_top.mpr ht)]
  intro j hj; exact hv.t_lt_finish_of_running (Finset.mem_filter.mp hj).2

lemma Valid.advanceTo {p : Fin n → ℝ≥0} {s : State m n} (hv : Valid p s)
    {t' : ℝ≥0∞} (hle : s.t ≤ t') : Valid p (s.advanceTo t') where
  startedCount_eq := hv.startedCount_eq
  startedCount_le := hv.startedCount_le
  rank_le := hv.rank_le
  rank_inj := hv.rank_inj
  rank_surj := hv.rank_surj
  start_eq_top_iff := hv.start_eq_top_iff
  start_le_t := fun j hj => le_trans (hv.start_le_t j hj) hle
  start_mono := hv.start_mono
  finish_eq := hv.finish_eq
  done_iff := fun j => by
    simp only [State.advanceTo, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
      State.isStarted_iff, hv.done_iff]
    exact ⟨fun h => h.elim (fun ⟨a, b⟩ => ⟨a, le_trans b hle⟩) id, Or.inr⟩
  mach_disj := hv.mach_disj

lemma Valid.waitStep {p : Fin n → ℝ≥0} {s : State m n} (hv : Valid p s) : Valid p s.waitStep := by
  unfold State.waitStep; dsimp only
  split_ifs with hc
  · refine ⟨hv.startedCount_eq, hv.startedCount_le, hv.rank_le, hv.rank_inj, hv.rank_surj,
      hv.start_eq_top_iff, fun _ _ => le_top, hv.start_mono, hv.finish_eq, ?_, hv.mach_disj⟩
    intro j; rw [hv.done_iff]
    refine ⟨fun ⟨a, _⟩ => ⟨a, le_top⟩, fun ⟨a, _⟩ => ⟨a, ?_⟩⟩
    by_contra hlt; rw [not_le] at hlt
    have hrun : s.isRunning j = true := (State.isRunning_iff s j).mpr ⟨a, by
      cases hd : s.done j
      · rfl
      · exact absurd ((hv.done_iff j).mp hd).2 (not_le.mpr hlt)⟩
    have hle : s.nextComp ≤ s.finish j :=
      Finset.inf_le (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hrun⟩)
    rw [hc] at hle
    have hft : s.finish j ≠ ⊤ := by
      rw [hv.finish_eq]
      exact ENNReal.add_ne_top.mpr ⟨(hv.start_eq_top_iff j).not.mpr a, ENNReal.coe_ne_top⟩
    exact hft (top_le_iff.mp hle)
  · apply hv.advanceTo
    by_cases ht : s.t = ⊤
    · have hemp : (Finset.univ.filter fun j => s.isRunning j) = ∅ := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false]
        intro hr; have := hv.t_lt_finish_of_running hr; rw [ht] at this; exact not_top_lt this
      simp [State.nextComp, hemp] at hc
    · exact (hv.t_lt_nextComp ht).le

lemma Valid.startJob {p : Fin n → ℝ≥0} {s : State m n} (hv : Valid p s)
    {τ' : ℝ≥0∞} {j : Fin n} {i : Fin m}
    (htle : s.t ≤ τ') (hτne : τ' ≠ ⊤) (hτlt : τ' < s.nextComp) (hnot : s.isStarted j = false)
    (hfree : s.isFree i = true) (hcnt : s.startedCount < n) :
    Valid p (s.startJob p τ' j i) := by
  have hj0 : s.rank j = 0 := by
    rw [State.isStarted, decide_eq_false_iff_not, not_not] at hnot; exact hnot
  let rnew : Fin (n + 1) := ⟨min (s.startedCount + 1) n, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩
  have hrnew_val : (rnew : ℕ) = s.startedCount + 1 := Nat.min_eq_left hcnt
  have hrnew_ne : rnew ≠ 0 := fun h => by have := congrArg Fin.val h; simp [hrnew_val] at this
  have hdone_of_le : ∀ k, s.rank k ≠ 0 → s.finish k ≤ τ' → s.done k = true := by
    intro k hk1 hk2
    cases hd : s.done k
    · have hrun : s.isRunning k = true := (State.isRunning_iff s k).mpr ⟨hk1, hd⟩
      have hle : s.nextComp ≤ s.finish k :=
        Finset.inf_le (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hrun⟩)
      exact absurd (lt_of_le_of_lt (le_trans hle hk2) hτlt) (lt_irrefl _)
    · rfl
  refine
    { startedCount_eq := by
        rw [State.startJob_startedSet _ _ _ _ _ hcnt,
          Finset.card_insert_of_notMem (by simp [State.mem_startedSet_iff, hj0]),
          ← hv.startedCount_eq]; rfl
      startedCount_le := hcnt
      rank_le := fun k => by
        change (Function.update s.rank j rnew k : ℕ) ≤ s.startedCount + 1
        by_cases hk : k = j
        · subst hk; simp [hrnew_val]
        · rw [Function.update_of_ne hk]; exact Nat.le_succ_of_le (hv.rank_le k)
      rank_inj := fun k₁ k₂ h1 h2 => by
        change Function.update s.rank j rnew k₁ ≠ 0 at h1
        change Function.update s.rank j rnew k₁ = Function.update s.rank j rnew k₂ at h2
        by_cases hk1 : k₁ = j <;> by_cases hk2 : k₂ = j
        · exact hk1.trans hk2.symm
        · rw [hk1, Function.update_self, Function.update_of_ne hk2] at h2
          have := hv.rank_le k₂; rw [← h2, hrnew_val] at this; omega
        · rw [Function.update_of_ne hk1, hk2, Function.update_self] at h2
          have := hv.rank_le k₁; rw [h2, hrnew_val] at this; omega
        · rw [Function.update_of_ne hk1] at h1 h2; rw [Function.update_of_ne hk2] at h2
          exact hv.rank_inj k₁ k₂ h1 h2
      rank_surj := fun r h1 h2 => by
        change r ≤ s.startedCount + 1 at h2
        by_cases hr : r = s.startedCount + 1
        · exact ⟨j, by change (Function.update s.rank j rnew j : ℕ) = r; simp [hrnew_val, hr]⟩
        · obtain ⟨k, hk⟩ := hv.rank_surj r h1 (by omega)
          have hkj : k ≠ j := fun h => by rw [h, hj0] at hk; simp at hk; omega
          exact ⟨k, by change (Function.update s.rank j rnew k : ℕ) = r; rwa [Function.update_of_ne hkj]⟩
      start_eq_top_iff := fun k => by
        change Function.update s.start j τ' k = ⊤ ↔ Function.update s.rank j rnew k = 0
        by_cases hk : k = j
        · subst hk; simp [hτne, hrnew_ne]
        · simp [Function.update_of_ne hk, hv.start_eq_top_iff]
      start_le_t := fun k hk => by
        change Function.update s.start j τ' k ≤ τ'
        by_cases hkj : k = j
        · subst hkj; simp
        · rw [Function.update_of_ne hkj]
          rw [show (s.startJob p τ' j i).rank k = s.rank k from Function.update_of_ne hkj _ _] at hk
          exact le_trans (hv.start_le_t k hk) htle
      start_mono := fun k₁ k₂ h1 h2 => by
        change Function.update s.start j τ' k₁ ≤ Function.update s.start j τ' k₂
        change Function.update s.rank j rnew k₁ ≠ 0 at h1
        change (Function.update s.rank j rnew k₁ : ℕ) ≤ (Function.update s.rank j rnew k₂ : ℕ) at h2
        by_cases hk1 : k₁ = j <;> by_cases hk2 : k₂ = j
        · rw [hk1, hk2]
        · rw [hk1, Function.update_self, Function.update_of_ne hk2] at h2
          have := hv.rank_le k₂; rw [hrnew_val] at h2; omega
        · rw [Function.update_of_ne hk1] at h1
          rw [Function.update_of_ne hk1, hk2, Function.update_self]
          exact le_trans (hv.start_le_t k₁ h1) htle
        · rw [Function.update_of_ne hk1] at h1 h2 ⊢
          rw [Function.update_of_ne hk2] at h2 ⊢
          exact hv.start_mono k₁ k₂ h1 h2
      finish_eq := fun k => by
        change Function.update s.finish j (τ' + (p j : ℝ≥0∞)) k =
          Function.update s.start j τ' k + (p k : ℝ≥0∞)
        by_cases hk : k = j
        · subst hk; simp
        · rw [Function.update_of_ne hk, Function.update_of_ne hk]; exact hv.finish_eq k
      done_iff := fun k => by
        change Function.update s.done j (decide (τ' + (p j : ℝ≥0∞) ≤ τ')) k = true ↔
          Function.update s.rank j rnew k ≠ 0 ∧
          Function.update s.finish j (τ' + (p j : ℝ≥0∞)) k ≤ τ'
        by_cases hk : k = j
        · subst hk; simp [hrnew_ne]
        · rw [Function.update_of_ne hk, Function.update_of_ne hk, Function.update_of_ne hk]
          exact ⟨fun hd => let ⟨a, b⟩ := (hv.done_iff k).mp hd; ⟨a, le_trans b htle⟩,
                 fun ⟨a, b⟩ => hdone_of_le k a b⟩
      mach_disj := fun k₁ k₂ hne h1 h2 hm hlt => by
        change Function.update s.finish j (τ' + (p j : ℝ≥0∞)) k₁ ≤
          Function.update s.start j τ' k₂
        change Function.update s.rank j rnew k₁ ≠ 0 at h1
        change Function.update s.rank j rnew k₂ ≠ 0 at h2
        change Function.update s.mach j i k₁ = Function.update s.mach j i k₂ at hm
        change (Function.update s.rank j rnew k₁ : ℕ) < (Function.update s.rank j rnew k₂ : ℕ) at hlt
        by_cases hk1 : k₁ = j <;> by_cases hk2 : k₂ = j
        · exact absurd (hk1.trans hk2.symm) hne
        · rw [hk1, Function.update_self, Function.update_of_ne hk2] at hlt
          have := hv.rank_le k₂; rw [hrnew_val] at hlt; omega
        · rw [Function.update_of_ne hk1] at h1
          rw [Function.update_of_ne hk1, hk2, Function.update_self] at hm ⊢
          cases hd : s.done k₁
          · exact absurd hm ((State.isFree_iff s i).mp hfree k₁
              ((State.isRunning_iff s k₁).mpr ⟨h1, hd⟩))
          · exact le_trans ((hv.done_iff k₁).mp hd).2 htle
        · rw [Function.update_of_ne hk1] at h1 hm hlt ⊢
          rw [Function.update_of_ne hk2] at h2 hm hlt ⊢
          exact hv.mach_disj k₁ k₂ hne h1 h2 hm hlt }

lemma Valid.step {decideFn : Obs m n → Dec m n} {p : Fin n → ℝ≥0}
    {s : State m n} (hv : Valid p s) : Valid p (State.step decideFn p s) := by
  unfold State.step; dsimp only
  split_ifs with ht hd hjn hok hlt
  · exact hv
  · simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hok
    have hτne : max s.t ((decideFn s.toObs).2.1 : ℝ≥0∞) ≠ ⊤ := fun h => by
      rw [h] at hlt; exact not_top_lt hlt
    exact hv.startJob (le_max_left _ _) hτne hlt hok.1.1 hok.1.2 hok.2
  · exact hv.waitStep
  · exact hv.waitStep
  · exact hv.waitStep
  · exact hv.waitStep

lemma Valid.run {decideFn : Obs m n → Dec m n} {p : Fin n → ℝ≥0} :
    ∀ (k : ℕ) {s : State m n}, Valid p s → Valid p (State.run decideFn p k s)
  | 0, _, hv => hv
  | k + 1, _, hv => Valid.run k hv.step

lemma Valid.exec (hm : 0 < m) (decideFn : Obs m n → Dec m n) (p : Fin n → ℝ≥0) :
    Valid p (State.exec hm decideFn p) :=
  Valid.run (2 * n + 1) (State.valid_init hm p)

/-- Weighted potential `2 * (n - startedCount) + running.card`: starts at `2 * n` and strictly
decreases on every non-halting step, so `2 * n + 1` steps always reach `t = ⊤`. -/
def State.wpotential (s : State m n) : ℕ :=
  2 * (n - s.startedCount) + (Finset.univ.filter fun j => s.isRunning j).card

lemma State.wpotential_init (hm : 0 < m) : (State.init hm : State m n).wpotential = 2 * n := by
  simp [State.wpotential, State.init, State.isRunning, State.isStarted]

lemma State.wpotential_waitStep_lt {p : Fin n → ℝ≥0} {s : State m n}
    (hwt : s.waitStep.t ≠ ⊤) : s.waitStep.wpotential < s.wpotential := by
  unfold State.waitStep at hwt ⊢; dsimp only at hwt ⊢
  by_cases hc : s.nextComp = ⊤
  · simp [hc] at hwt
  · simp only [hc, ↓reduceIte] at hwt ⊢
    have hne : (Finset.univ.filter fun j => s.isRunning j).Nonempty := by
      by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
      simp [State.nextComp, hemp] at hc
    obtain ⟨j₀, hj₀, hmin⟩ := Finset.exists_mem_eq_inf _ hne s.finish
    have hsub : (Finset.univ.filter fun j => (s.advanceTo s.nextComp).isRunning j) ⊆
        (Finset.univ.filter fun j => s.isRunning j) := by
      intro j hj; rw [Finset.mem_filter] at hj ⊢
      refine ⟨Finset.mem_univ j, (State.isRunning_iff s j).mpr ?_⟩
      have h := (State.isRunning_iff _ j).mp hj.2
      exact ⟨h.1, (Bool.or_eq_false_iff.mp h.2).1⟩
    have hnotmem : j₀ ∉ (Finset.univ.filter fun j => (s.advanceTo s.nextComp).isRunning j) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, State.isRunning_iff, State.advanceTo,
        Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not]
      rintro ⟨h1, _, h2⟩
      have hst : s.isStarted j₀ = true := (State.isStarted_iff s j₀).mpr h1
      rcases h2 with h2 | h2
      · simp [hst] at h2
      · exact h2 (le_of_eq hmin.symm)
    have hcard := Finset.card_lt_card
      (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun h => hnotmem (h ▸ hj₀)⟩)
    unfold State.wpotential
    change 2 * (n - s.startedCount) + _ < 2 * (n - s.startedCount) + _; omega

lemma State.wpotential_startJob_lt {p : Fin n → ℝ≥0} {s : State m n}
    {τ' : ℝ≥0∞} {j : Fin n} {i : Fin m}
    (hnot : s.isStarted j = false) (hcnt : s.startedCount < n) :
    (s.startJob p τ' j i).wpotential < s.wpotential := by
  have hj0 : s.rank j = 0 := by
    rw [State.isStarted, decide_eq_false_iff_not, not_not] at hnot; exact hnot
  have hsub : (Finset.univ.filter fun k => (s.startJob p τ' j i).isRunning k) ⊆
      insert j (Finset.univ.filter fun k => s.isRunning k) := by
    intro k hk; rw [Finset.mem_filter] at hk
    by_cases hkj : k = j
    · subst hkj; exact Finset.mem_insert_self _ _
    · apply Finset.mem_insert_of_mem; rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ k, ?_⟩
      simpa [State.isRunning_iff, State.startJob, Function.update_of_ne hkj] using hk.2
  have hcard : (Finset.univ.filter fun k => (s.startJob p τ' j i).isRunning k).card ≤
      (Finset.univ.filter fun k => s.isRunning k).card + 1 :=
    (Finset.card_le_card hsub).trans_eq (Finset.card_insert_of_notMem (by simp [State.isRunning_iff, hj0]))
  unfold State.wpotential
  change 2 * (n - (s.startedCount + 1)) + _ < 2 * (n - s.startedCount) + _; omega

lemma State.run_of_t_eq_top {decideFn : Obs m n → Dec m n} {p : Fin n → ℝ≥0} :
    ∀ (k : ℕ) {s : State m n}, s.t = ⊤ → State.run decideFn p k s = s
  | 0, _, _ => rfl
  | k + 1, s, ht => by
    unfold State.run
    rw [show State.step decideFn p s = s by simp [State.step, ht]]
    exact State.run_of_t_eq_top k ht

lemma State.run_halt_of_wpotential {decideFn : Obs m n → Dec m n} {p : Fin n → ℝ≥0} :
    ∀ (k : ℕ) {s : State m n}, Valid p s → s.wpotential < k → (State.run decideFn p k s).t = ⊤
  | 0, _, _, hlt => by omega
  | k + 1, s, hv, hlt => by
    by_cases ht : s.t = ⊤
    · rw [State.run_of_t_eq_top (k + 1) ht]; exact ht
    · unfold State.run
      by_cases ht' : (State.step decideFn p s).t = ⊤
      · rw [State.run_of_t_eq_top k ht']; exact ht'
      · apply State.run_halt_of_wpotential k hv.step
        have hdec : (State.step decideFn p s).wpotential < s.wpotential := by
          unfold State.step at ht' ⊢
          simp only [ht, ↓reduceIte] at ht' ⊢
          split_ifs at ht' ⊢ with hd hjn hok hltc
          · simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hok
            exact State.wpotential_startJob_lt hok.1.1 hok.2
          · exact State.wpotential_waitStep_lt (p := p) ht'
          · exact State.wpotential_waitStep_lt (p := p) ht'
          · exact State.wpotential_waitStep_lt (p := p) ht'
          · exact State.wpotential_waitStep_lt (p := p) ht'
        omega

lemma State.exec_halt (hm : 0 < m) (decideFn : Obs m n → Dec m n) (p : Fin n → ℝ≥0) :
    (State.exec hm decideFn p).t = ⊤ :=
  State.run_halt_of_wpotential (2 * n + 1) (State.valid_init hm p)
    (by rw [State.wpotential_init hm]; omega)

lemma State.exec_started_done (hm : 0 < m) (decideFn : Obs m n → Dec m n) (p : Fin n → ℝ≥0)
    {j : Fin n} (hj : (State.exec hm decideFn p).rank j ≠ 0) :
    (State.exec hm decideFn p).done j = true :=
  ((Valid.exec hm decideFn p).done_iff j).mpr ⟨hj, by rw [State.exec_halt]; exact le_top⟩

lemma Policy.completionTime_eq (hm : 0 < m) (π : Policy m n) (x : π.Ξ × (Fin n → ℝ≥0))
    (j : Fin n) : π.completionTime hm x j = π.startTime hm x j + (x.2 j : ℝ≥0∞) :=
  (Valid.exec hm (π.decide x.1) x.2).finish_eq j

/-! ## Measurability of `State.run` and `Policy.exec` -/

abbrev StateTuple (m n : ℕ) :=
  ℝ≥0∞ × ℕ × (Fin n → Fin (n + 1)) × (Fin n → Bool) × (Fin n → Fin m) ×
    (Fin n → ℝ≥0∞) × (Fin n → ℝ≥0∞)

def State.toTuple (s : State m n) : StateTuple m n :=
  (s.t, s.startedCount, s.rank, s.done, s.mach, s.start, s.finish)

instance : MeasurableSpace (State m n) := MeasurableSpace.comap State.toTuple inferInstance

lemma State.measurable_iff {α : Type*} [MeasurableSpace α] {f : α → State m n} :
    Measurable f ↔ Measurable (fun a => (f a).toTuple) :=
  ⟨fun h => (comap_measurable State.toTuple).comp h,
   fun h => by
     intro s hs
     rcases hs with ⟨t, ht, rfl⟩
     exact h ht⟩

lemma State.measurable_toTuple : Measurable (State.toTuple (m := m) (n := n)) :=
  comap_measurable State.toTuple

lemma State.measurable_t : Measurable (State.t (m := m) (n := n)) :=
  measurable_fst.comp State.measurable_toTuple
lemma State.measurable_startedCount : Measurable (State.startedCount (m := m) (n := n)) :=
  (measurable_fst.comp measurable_snd).comp State.measurable_toTuple
lemma State.measurable_rank : Measurable (State.rank (m := m) (n := n)) :=
  (measurable_fst.comp (measurable_snd.comp measurable_snd)).comp State.measurable_toTuple
lemma State.measurable_done : Measurable (State.done (m := m) (n := n)) :=
  (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))).comp State.measurable_toTuple
lemma State.measurable_mach : Measurable (State.mach (m := m) (n := n)) :=
  (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))).comp State.measurable_toTuple
lemma State.measurable_start : Measurable (State.start (m := m) (n := n)) :=
  (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))))).comp State.measurable_toTuple
lemma State.measurable_finish : Measurable (State.finish (m := m) (n := n)) :=
  (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))))).comp State.measurable_toTuple

lemma State.measurable_rank_apply (j : Fin n) : Measurable (fun s : State m n => s.rank j) :=
  (measurable_pi_apply j).comp State.measurable_rank
lemma State.measurable_done_apply (j : Fin n) : Measurable (fun s : State m n => s.done j) :=
  (measurable_pi_apply j).comp State.measurable_done
lemma State.measurable_mach_apply (j : Fin n) : Measurable (fun s : State m n => s.mach j) :=
  (measurable_pi_apply j).comp State.measurable_mach
lemma State.measurable_start_apply (j : Fin n) : Measurable (fun s : State m n => s.start j) :=
  (measurable_pi_apply j).comp State.measurable_start
lemma State.measurable_finish_apply (j : Fin n) : Measurable (fun s : State m n => s.finish j) :=
  (measurable_pi_apply j).comp State.measurable_finish

lemma State.measurable_isStarted (j : Fin n) : Measurable (fun s : State m n => s.isStarted j) :=
  (measurable_of_countable (fun r : Fin (n + 1) => decide (r ≠ 0))).comp (State.measurable_rank_apply j)

lemma State.measurable_isRunning (j : Fin n) : Measurable (fun s : State m n => s.isRunning j) :=
  (measurable_of_countable (fun q : Bool × Bool => q.1 && !q.2)).comp
    ((State.measurable_isStarted j).prodMk (State.measurable_done_apply j))

lemma State.measurable_isFree (i : Fin m) : Measurable (fun s : State m n => s.isFree i) := by
  have : ∀ js : List (Fin n), Measurable (fun s : State m n =>
      js.all fun j => !(s.isRunning j && decide (s.mach j = i))) := by
    intro js; induction js with
    | nil => simp [measurable_const]
    | cons j js ih =>
      have hj : Measurable (fun s : State m n => !(s.isRunning j && decide (s.mach j = i))) :=
        (measurable_of_countable (fun q : Bool × Fin m => !(q.1 && decide (q.2 = i)))).comp
          ((State.measurable_isRunning j).prodMk (State.measurable_mach_apply j))
      have := (measurable_of_countable (fun q : Bool × Bool => q.1 && q.2)).comp (hj.prodMk ih)
      simpa only [List.all_cons, Function.comp_def] using this
  exact this (List.finRange n)

lemma State.measurable_nextComp : Measurable (State.nextComp (m := m) (n := n)) := by
  have eq : (State.nextComp (m := m) (n := n)) =
      fun s => (Finset.univ : Finset (Fin n)).inf (fun j => if s.isRunning j then s.finish j else ⊤) := by
    funext s; unfold State.nextComp
    refine le_antisymm ?_ ?_
    · refine Finset.le_inf fun j _ => ?_
      split_ifs with hj
      · exact Finset.inf_le (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)
      · exact le_top
    · refine Finset.le_inf fun j hj => ?_
      have hj' := (Finset.mem_filter.mp hj).2
      have h := Finset.inf_le (f := fun j => if s.isRunning j then s.finish j else ⊤) (Finset.mem_univ j)
      simpa [hj'] using h
  rw [eq]
  have hfin : ∀ t : Finset (Fin n), Measurable (fun s : State m n =>
      t.inf (fun j => if s.isRunning j then s.finish j else ⊤)) := by
    intro t; classical
    induction t using Finset.induction_on with
    | empty => simp [measurable_const]
    | insert j t hjt ih =>
      have hj : Measurable (fun s : State m n => if s.isRunning j then s.finish j else ⊤) :=
        Measurable.ite (measurableSet_eq_fun (State.measurable_isRunning j) measurable_const)
          (State.measurable_finish_apply j) measurable_const
      simpa only [Finset.inf_insert] using hj.min ih
  exact hfin Finset.univ

lemma State.measurable_toObs : Measurable (State.toObs (m := m) (n := n)) :=
  State.measurable_t.prodMk (Measurable.of_eval fun j =>
    (State.measurable_rank_apply j).prodMk <|
    (State.measurable_done_apply j).prodMk <|
    (State.measurable_mach_apply j).prodMk <|
    (State.measurable_start_apply j).prodMk <|
    Measurable.ite (measurableSet_eq_fun (State.measurable_done_apply j) measurable_const)
      (State.measurable_finish_apply j) measurable_const)

lemma measurable_update_fin {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {f : α → Fin n → β} {g : α → Fin n} {h : α → β}
    (hf : Measurable f) (hg : Measurable g) (hh : Measurable h) :
    Measurable (fun a => Function.update (f a) (g a) (h a)) :=
  Measurable.of_eval fun k => by
    have eq : (fun a => Function.update (f a) (g a) (h a) k) =
        fun a => if g a = k then h a else f a k := by
      funext a; by_cases hk : g a = k
      · subst hk; simp
      · simp [hk, Ne.symm hk]
    rw [eq]; exact Measurable.ite (measurableSet_eq_fun hg measurable_const) hh
      ((measurable_pi_apply k).comp hf)

lemma State.measurable_advanceTo {α : Type*} [MeasurableSpace α]
    {s : α → State m n} {t' : α → ℝ≥0∞} (hs : Measurable s) (ht' : Measurable t') :
    Measurable (fun a => (s a).advanceTo (t' a)) := by
  rw [State.measurable_iff]
  have heq : (fun a => ((s a).advanceTo (t' a)).toTuple) =
      fun a => (t' a, (s a).startedCount, (s a).rank,
        (fun j => (s a).done j || ((s a).isStarted j && decide ((s a).finish j ≤ t' a))),
        (s a).mach, (s a).start, (s a).finish) := rfl
  rw [heq]
  refine ht'.prodMk <| (State.measurable_startedCount.comp hs).prodMk <|
    (State.measurable_rank.comp hs).prodMk <| (Measurable.of_eval fun j => ?_).prodMk <|
    (State.measurable_mach.comp hs).prodMk <| (State.measurable_start.comp hs).prodMk
    (State.measurable_finish.comp hs)
  have hle : Measurable (fun a => decide ((s a).finish j ≤ t' a)) := by
    have eq : (fun a => decide ((s a).finish j ≤ t' a)) =
        fun a => if (s a).finish j ≤ t' a then true else false := by
      funext a; by_cases h : (s a).finish j ≤ t' a <;> simp [h]
    rw [eq]
    exact Measurable.ite
      (measurableSet_le ((State.measurable_finish_apply j).comp hs) ht')
      measurable_const measurable_const
  exact (measurable_of_countable (fun q : Bool × Bool × Bool => q.1 || (q.2.1 && q.2.2))).comp
    (((State.measurable_done_apply j).comp hs).prodMk
      (((State.measurable_isStarted j).comp hs).prodMk hle))

lemma State.measurable_waitStep {α : Type*} [MeasurableSpace α]
    {s : α → State m n} (hs : Measurable s) : Measurable (fun a => (s a).waitStep) := by
  have hc := State.measurable_nextComp.comp hs
  refine Measurable.ite (measurableSet_eq_fun hc measurable_const) ?_
    (State.measurable_advanceTo hs hc)
  rw [State.measurable_iff]
  have heq : (fun a => ({ s a with t := ⊤ } : State m n).toTuple) =
      fun a => ((⊤ : ℝ≥0∞), (s a).startedCount, (s a).rank, (s a).done,
        (s a).mach, (s a).start, (s a).finish) := rfl
  rw [heq]
  exact measurable_const.prodMk <| (State.measurable_startedCount.comp hs).prodMk <|
    (State.measurable_rank.comp hs).prodMk <| (State.measurable_done.comp hs).prodMk <|
    (State.measurable_mach.comp hs).prodMk <| (State.measurable_start.comp hs).prodMk
    (State.measurable_finish.comp hs)

lemma State.measurable_startJob {α : Type*} [MeasurableSpace α]
    {s : α → State m n} {p : α → Fin n → ℝ≥0} {τ' : α → ℝ≥0∞} {j : α → Fin n} {i : α → Fin m}
    (hs : Measurable s) (hp : Measurable p) (hτ' : Measurable τ') (hj : Measurable j)
    (hi : Measurable i) :
    Measurable (fun a => (s a).startJob (p a) (τ' a) (j a) (i a)) := by
  have hpj : Measurable (fun a => ((p a (j a) : ℝ≥0) : ℝ≥0∞)) := by
    have hcomp : Measurable (fun a => p a (j a)) := by
      have eq : (fun a => p a (j a)) = fun a =>
          Finset.univ.sum fun k : Fin n => if j a = k then p a k else 0 := by funext a; simp
      rw [eq]
      exact Finset.measurable_sum _ fun k _ =>
        Measurable.ite (measurableSet_eq_fun hj measurable_const)
          ((measurable_pi_apply k).comp hp) measurable_const
    exact ENNReal.continuous_coe.measurable.comp hcomp
  have hc := hτ'.add hpj
  have hcnt := State.measurable_startedCount.comp hs
  have hrnew : Measurable (fun a =>
      (⟨min ((s a).startedCount + 1) n, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩ : Fin (n + 1))) :=
    (measurable_of_countable (fun c : ℕ =>
      (⟨min (c + 1) n, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩ : Fin (n + 1)))).comp hcnt
  have hdone_new : Measurable (fun a => decide (τ' a + ((p a (j a) : ℝ≥0) : ℝ≥0∞) ≤ τ' a)) := by
    have eq : (fun a => decide (τ' a + ((p a (j a) : ℝ≥0) : ℝ≥0∞) ≤ τ' a)) =
        fun a => if τ' a + ((p a (j a) : ℝ≥0) : ℝ≥0∞) ≤ τ' a then true else false := by
      funext a; by_cases h : τ' a + ((p a (j a) : ℝ≥0) : ℝ≥0∞) ≤ τ' a <;> simp [h]
    rw [eq]; exact Measurable.ite (measurableSet_le hc hτ') measurable_const measurable_const
  rw [State.measurable_iff]
  exact hτ'.prodMk <| ((measurable_of_countable (· + 1)).comp hcnt).prodMk <|
    (measurable_update_fin (State.measurable_rank.comp hs) hj hrnew).prodMk <|
    (measurable_update_fin (State.measurable_done.comp hs) hj hdone_new).prodMk <|
    (measurable_update_fin (State.measurable_mach.comp hs) hj hi).prodMk <|
    (measurable_update_fin (State.measurable_start.comp hs) hj hτ').prodMk
      (measurable_update_fin (State.measurable_finish.comp hs) hj hc)

/-- Shared measurability helper for the guard predicate in `State.step` / `State.findNextStart`. -/
lemma Policy.measurable_guard {α : Type*} [MeasurableSpace α] (π : Policy m n)
    {ξ : α → π.Ξ} {s : α → State m n} (hξ : Measurable ξ) (hs : Measurable s) :
    let d := fun a => π.decide (ξ a) (s a).toObs
    Measurable (fun a => (d a).1) ∧
    Measurable (fun a => max (s a).t ((d a).2.1 : ℝ≥0∞)) ∧
    Measurable (fun a => (d a).2.2.1) ∧
    Measurable (fun a => (d a).2.2.2) ∧
    MeasurableSet {a | (s a).t = ⊤} ∧
    MeasurableSet {a | (d a).1 = true ∧ ∃ hjn : (d a).2.2.1.1 < n,
      !(s a).isStarted ⟨(d a).2.2.1.1, hjn⟩ = true ∧
      (s a).isFree (d a).2.2.2 = true ∧ (s a).startedCount < n ∧
      max (s a).t ((d a).2.1 : ℝ≥0∞) < (s a).nextComp} := by
  have hd : Measurable (fun a => π.decide (ξ a) (s a).toObs) :=
    π.measurable_decide.comp (hξ.prodMk (State.measurable_toObs.comp hs))
  have hd1 := measurable_fst.comp hd
  have hτ := ENNReal.continuous_coe.measurable.comp (measurable_fst.comp (measurable_snd.comp hd))
  have hjc := measurable_fst.comp (measurable_snd.comp (measurable_snd.comp hd))
  have hi := measurable_snd.comp (measurable_snd.comp (measurable_snd.comp hd))
  have hτ' := (State.measurable_t.comp hs).max hτ
  have ht : MeasurableSet {a | (s a).t = ⊤} :=
    measurableSet_eq_fun (State.measurable_t.comp hs) measurable_const
  refine ⟨hd1, hτ', hjc, hi, ht, ?_⟩
  have eq : {a | (π.decide (ξ a) (s a).toObs).1 = true ∧
      ∃ hjn : (π.decide (ξ a) (s a).toObs).2.2.1.1 < n,
        !(s a).isStarted ⟨(π.decide (ξ a) (s a).toObs).2.2.1.1, hjn⟩ = true ∧
        (s a).isFree (π.decide (ξ a) (s a).toObs).2.2.2 = true ∧ (s a).startedCount < n ∧
        max (s a).t ((π.decide (ξ a) (s a).toObs).2.1 : ℝ≥0∞) < (s a).nextComp} =
    {a | (π.decide (ξ a) (s a).toObs).1 = true} ∩
    (⋃ j : Fin n, {a | (π.decide (ξ a) (s a).toObs).2.2.1 = j.castSucc} ∩
      {a | (s a).rank j = 0}) ∩
    (⋃ i : Fin m, {a | (π.decide (ξ a) (s a).toObs).2.2.2 = i} ∩
      {a | (s a).isFree i = true}) ∩
    {a | (s a).startedCount < n} ∩
    {a | max (s a).t ((π.decide (ξ a) (s a).toObs).2.1 : ℝ≥0∞) < (s a).nextComp} := by
    ext a
    simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iUnion]
    constructor
    · rintro ⟨h1, hjn, hnot, hfree, hcnt, hlt⟩
      refine ⟨⟨⟨⟨h1, ⟨⟨(π.decide (ξ a) (s a).toObs).2.2.1.1, hjn⟩,
        Fin.ext rfl, by simpa [State.isStarted] using hnot⟩⟩,
        ⟨_, rfl, hfree⟩⟩, hcnt⟩, hlt⟩
    · rintro ⟨⟨⟨⟨h1, ⟨j, hj, hrk⟩⟩, ⟨i, hi, hfree⟩⟩, hcnt⟩, hlt⟩
      have hjn : (π.decide (ξ a) (s a).toObs).2.2.1.1 < n := by rw [hj]; exact j.2
      have hjeq : (⟨(π.decide (ξ a) (s a).toObs).2.2.1.1, hjn⟩ : Fin n) = j :=
        Fin.ext (by simp [hj])
      refine ⟨h1, hjn, by rw [hjeq]; simpa [State.isStarted] using hrk,
        by rwa [hi], hcnt, hlt⟩
  rw [eq]
  exact ((((measurableSet_eq_fun hd1 measurable_const).inter
    (MeasurableSet.iUnion fun j => (measurableSet_eq_fun hjc measurable_const).inter
      (measurableSet_eq_fun ((State.measurable_rank_apply j).comp hs) measurable_const))).inter
    (MeasurableSet.iUnion fun i => (measurableSet_eq_fun hi measurable_const).inter
      (measurableSet_eq_fun ((State.measurable_isFree i).comp hs) measurable_const))).inter
    (measurableSet_lt (State.measurable_startedCount.comp hs) measurable_const)).inter
    (measurableSet_lt hτ' (State.measurable_nextComp.comp hs))

lemma Policy.measurable_step {α : Type*} [MeasurableSpace α] (π : Policy m n)
    {ξ : α → π.Ξ} {p : α → Fin n → ℝ≥0} {s : α → State m n}
    (hξ : Measurable ξ) (hp : Measurable p) (hs : Measurable s) :
    Measurable (fun a => State.step (π.decide (ξ a)) (p a) (s a)) := by
  obtain ⟨_, hτ', hjc, hi, ht, hG⟩ := π.measurable_guard hξ hs
  have hwait := State.measurable_waitStep hs
  by_cases hn : n = 0
  · have eq : (fun a => State.step (π.decide (ξ a)) (p a) (s a)) =
        fun a => if (s a).t = ⊤ then s a else (s a).waitStep := by
      funext a; unfold State.step; dsimp only; split_ifs with h1 h2 h3 <;> try omega
      · rfl
      · rfl
      · rfl
    rw [eq]; exact Measurable.ite ht hs hwait
  · have hpos : 0 < n := Nat.pos_of_ne_zero hn
    let jFn : α → Fin n := fun a =>
      if h : (π.decide (ξ a) (s a).toObs).2.2.1.1 < n then ⟨_, h⟩ else ⟨0, hpos⟩
    have hjFn : Measurable jFn :=
      (measurable_of_countable (fun r : Fin (n + 1) =>
        if h : r.1 < n then (⟨r.1, h⟩ : Fin n) else ⟨0, hpos⟩)).comp hjc
    have hstart := State.measurable_startJob hs hp hτ' hjFn hi
    have eq : (fun a => State.step (π.decide (ξ a)) (p a) (s a)) =
        fun a => if (s a).t = ⊤ then s a
          else if (π.decide (ξ a) (s a).toObs).1 = true ∧
            ∃ hjn : (π.decide (ξ a) (s a).toObs).2.2.1.1 < n,
              !(s a).isStarted ⟨(π.decide (ξ a) (s a).toObs).2.2.1.1, hjn⟩ = true ∧
              (s a).isFree (π.decide (ξ a) (s a).toObs).2.2.2 = true ∧ (s a).startedCount < n ∧
              max (s a).t ((π.decide (ξ a) (s a).toObs).2.1 : ℝ≥0∞) < (s a).nextComp
          then (s a).startJob (p a) (max (s a).t ((π.decide (ξ a) (s a).toObs).2.1 : ℝ≥0∞))
            (jFn a) (π.decide (ξ a) (s a).toObs).2.2.2
          else (s a).waitStep := by
      funext a; unfold State.step
      by_cases h1 : (s a).t = ⊤
      · simp [h1]
      · simp only [h1, ↓reduceIte]
        by_cases h2 : (π.decide (ξ a) (s a).toObs).1 = true
        · simp only [h2, ↓reduceIte, true_and]
          by_cases hjn : (π.decide (ξ a) (s a).toObs).2.2.1.1 < n
          · simp only [hjn, ↓reduceDIte, exists_true_left]
            by_cases h3 : !(s a).isStarted ⟨_, hjn⟩ = true ∧
                (s a).isFree (π.decide (ξ a) (s a).toObs).2.2.2 = true ∧
                (s a).startedCount < n ∧
                max (s a).t ((π.decide (ξ a) (s a).toObs).2.1 : ℝ≥0∞) < (s a).nextComp
            · simp [h3, jFn, hjn]
            · simp only [h3, ↓reduceIte, Bool.and_eq_true]
              split_ifs with ha hb
              · exact absurd ⟨ha.1.1, ha.1.2, of_decide_eq_true ha.2, hb⟩ h3
              · rfl
              · rfl
          · simp [hjn]
        · simp [h2]
    rw [eq]; exact Measurable.ite ht hs (Measurable.ite hG hstart hwait)

lemma Policy.measurable_run (π : Policy m n) :
    ∀ k : ℕ, Measurable (fun a : (π.Ξ × (Fin n → ℝ≥0)) × State m n =>
      State.run (π.decide a.1.1) a.1.2 k a.2)
  | 0 => measurable_snd
  | k + 1 => (π.measurable_run k).comp (measurable_fst.prodMk
      (π.measurable_step (measurable_fst.comp measurable_fst)
        (measurable_snd.comp measurable_fst) measurable_snd))

lemma Policy.measurable_exec (hm : 0 < m) (π : Policy m n) : Measurable (π.exec hm) :=
  (π.measurable_run (2 * n + 1)).comp (measurable_id.prodMk measurable_const)

lemma Policy.measurable_startTime (hm : 0 < m) (π : Policy m n) (j : Fin n) :
    Measurable (fun x => π.startTime hm x j) :=
  (State.measurable_start_apply j).comp (π.measurable_exec hm)

lemma Policy.measurable_completionTime (hm : 0 < m) (π : Policy m n) (j : Fin n) :
    Measurable (fun x => π.completionTime hm x j) :=
  (State.measurable_finish_apply j).comp (π.measurable_exec hm)

/-! ## Non-anticipativity and decision-order decomposition (`startState`) -/

noncomputable def State.findNextStart (decideFn : Obs m n → Dec m n) :
    ℕ → State m n → Option (State m n × ℝ≥0∞ × Fin n × Fin m)
  | 0, _ => none
  | k + 1, s =>
    if s.t = ⊤ then none
    else
      let d := decideFn s.toObs
      if d.1 then
        if hjn : d.2.2.1.1 < n then
          let τ' := max s.t (d.2.1 : ℝ≥0∞)
          let j : Fin n := ⟨d.2.2.1.1, hjn⟩
          let i := d.2.2.2
          if !s.isStarted j && s.isFree i && s.startedCount < n then
            if τ' < s.nextComp then some (s, τ', j, i)
            else State.findNextStart decideFn k s.waitStep
          else State.findNextStart decideFn k s.waitStep
        else State.findNextStart decideFn k s.waitStep
      else State.findNextStart decideFn k s.waitStep

noncomputable def State.startState (hm : 0 < m) (decideFn : Obs m n → Dec m n) (p : Fin n → ℝ≥0) :
    ℕ → Option (State m n)
  | 0 => some (State.init hm)
  | r + 1 =>
    match State.startState hm decideFn p r with
    | none => none
    | some s =>
      match State.findNextStart decideFn (n + 1) s with
      | none => none
      | some (s', τ', j, i) => some (s'.startJob p τ' j i)

lemma State.findNextStart_spec {decideFn : Obs m n → Dec m n} {p : Fin n → ℝ≥0} :
    ∀ {k : ℕ} {s s' : State m n} {τ' : ℝ≥0∞} {j : Fin n} {i : Fin m},
      Valid p s → State.findNextStart decideFn k s = some (s', τ', j, i) →
      Valid p s' ∧ s'.startedSet = s.startedSet ∧ s'.startedCount = s.startedCount ∧
      s'.rank = s.rank ∧ s'.mach = s.mach ∧ s'.start = s.start ∧ s'.finish = s.finish ∧
      s'.t ≠ ⊤ ∧ s'.t ≤ τ' ∧ τ' ≠ ⊤ ∧ τ' < s'.nextComp ∧
      s'.isStarted j = false ∧ s'.isFree i = true ∧ s'.startedCount < n
  | 0, _, _, _, _, _, _, h => by simp [State.findNextStart] at h
  | k + 1, s, s', τ', j, i, hv, h => by
    unfold State.findNextStart at h; dsimp only at h
    by_cases ht : s.t = ⊤
    · simp [ht] at h
    · simp only [ht, ↓reduceIte] at h
      by_cases hd : (decideFn s.toObs).1 = true
      · simp only [hd, ↓reduceIte] at h
        by_cases hjn : (decideFn s.toObs).2.2.1.1 < n
        · simp only [hjn, ↓reduceDIte] at h
          by_cases hok : (!s.isStarted ⟨(decideFn s.toObs).2.2.1.1, hjn⟩ &&
              s.isFree (decideFn s.toObs).2.2.2 && decide (s.startedCount < n)) = true
          · simp only [hok, ↓reduceIte] at h
            by_cases hlt : max s.t ((decideFn s.toObs).2.1 : ℝ≥0∞) < s.nextComp
            · simp only [hlt, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl, rfl, rfl⟩ := h
              simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hok
              have hτne : max s.t ((decideFn s.toObs).2.1 : ℝ≥0∞) ≠ ⊤ := fun htop => by
                rw [htop] at hlt; exact not_top_lt hlt
              exact ⟨hv, rfl, rfl, rfl, rfl, rfl, rfl, ht, le_max_left _ _, hτne, hlt,
                hok.1.1, hok.1.2, hok.2⟩
            · simp only [hlt, ↓reduceIte] at h
              have ih := State.findNextStart_spec hv.waitStep h
              have hf := State.waitStep_fields s
              exact ⟨ih.1, ih.2.1.trans (State.waitStep_startedSet s), ih.2.2.1.trans hf.1,
                ih.2.2.2.1.trans hf.2.1, ih.2.2.2.2.1.trans hf.2.2.1,
                ih.2.2.2.2.2.1.trans hf.2.2.2.1, ih.2.2.2.2.2.2.1.trans hf.2.2.2.2, ih.2.2.2.2.2.2.2⟩
          · simp only [hok, ↓reduceIte] at h
            have ih := State.findNextStart_spec hv.waitStep h
            have hf := State.waitStep_fields s
            exact ⟨ih.1, ih.2.1.trans (State.waitStep_startedSet s), ih.2.2.1.trans hf.1,
              ih.2.2.2.1.trans hf.2.1, ih.2.2.2.2.1.trans hf.2.2.1,
              ih.2.2.2.2.2.1.trans hf.2.2.2.1, ih.2.2.2.2.2.2.1.trans hf.2.2.2.2, ih.2.2.2.2.2.2.2⟩
        · simp only [hjn, ↓reduceDIte] at h
          have ih := State.findNextStart_spec hv.waitStep h
          have hf := State.waitStep_fields s
          exact ⟨ih.1, ih.2.1.trans (State.waitStep_startedSet s), ih.2.2.1.trans hf.1,
            ih.2.2.2.1.trans hf.2.1, ih.2.2.2.2.1.trans hf.2.2.1,
            ih.2.2.2.2.2.1.trans hf.2.2.2.1, ih.2.2.2.2.2.2.1.trans hf.2.2.2.2, ih.2.2.2.2.2.2.2⟩
      · simp only [hd, ↓reduceIte] at h
        have ih := State.findNextStart_spec hv.waitStep h
        have hf := State.waitStep_fields s
        exact ⟨ih.1, ih.2.1.trans (State.waitStep_startedSet s), ih.2.2.1.trans hf.1,
          ih.2.2.2.1.trans hf.2.1, ih.2.2.2.2.1.trans hf.2.2.1,
          ih.2.2.2.2.2.1.trans hf.2.2.2.1, ih.2.2.2.2.2.2.1.trans hf.2.2.2.2, ih.2.2.2.2.2.2.2⟩

lemma State.findNextStart_run_eq {decideFn : Obs m n → Dec m n} {p : Fin n → ℝ≥0} :
    ∀ {k f : ℕ} {s : State m n}, Valid p s →
      (Finset.univ.filter fun j => s.isRunning j).card < k → s.wpotential < f →
      match State.findNextStart decideFn k s with
      | some (s', τ', j, i) =>
          ∃ f', (s'.startJob p τ' j i).wpotential < f' ∧
            State.run decideFn p f s = State.run decideFn p f' (s'.startJob p τ' j i)
      | none =>
          (State.run decideFn p f s).rank = s.rank ∧
          (State.run decideFn p f s).mach = s.mach ∧
          (State.run decideFn p f s).start = s.start ∧
          (State.run decideFn p f s).finish = s.finish ∧
          (State.run decideFn p f s).t = ⊤
  | 0, _, _, _, hk, _ => by omega
  | _, 0, _, _, _, hf => by omega
  | k + 1, f + 1, s, hv, hk, hf => by
    unfold State.findNextStart
    rw [show ∀ s₀, State.run decideFn p (f + 1) s₀ = State.run decideFn p f (State.step decideFn p s₀) from fun _ => rfl]
    by_cases ht : s.t = ⊤
    · simp only [ht, ↓reduceIte]
      rw [show State.step decideFn p s = s by simp [State.step, ht],
        State.run_of_t_eq_top f ht]
      exact ⟨rfl, rfl, rfl, rfl, ht⟩
    · simp only [ht, ↓reduceIte]
      have hwait_case : State.step decideFn p s = s.waitStep →
          match State.findNextStart decideFn k s.waitStep with
          | some (s', τ', j, i) =>
              ∃ f', (s'.startJob p τ' j i).wpotential < f' ∧
                State.run decideFn p f (State.step decideFn p s) =
                  State.run decideFn p f' (s'.startJob p τ' j i)
          | none =>
              (State.run decideFn p f (State.step decideFn p s)).rank = s.rank ∧
              (State.run decideFn p f (State.step decideFn p s)).mach = s.mach ∧
              (State.run decideFn p f (State.step decideFn p s)).start = s.start ∧
              (State.run decideFn p f (State.step decideFn p s)).finish = s.finish ∧
              (State.run decideFn p f (State.step decideFn p s)).t = ⊤ := by
        intro hst
        cases hfn : State.findNextStart decideFn k s.waitStep with
        | some q =>
          rcases q with ⟨s', τ', j, i⟩
          dsimp only
          by_cases hwt : s.waitStep.t = ⊤
          · cases k with | zero => simp [State.findNextStart] at hfn | succ k' => simp [State.findNextStart, hwt] at hfn
          · have hdec := State.wpotential_waitStep_lt (p := p) hwt
            have hfl := State.waitStep_fields s
            have hrc : (Finset.univ.filter fun j => s.waitStep.isRunning j).card < k := by
              unfold State.wpotential at hdec; rw [hfl.1] at hdec; omega
            have ih := State.findNextStart_run_eq (decideFn := decideFn) (f := f) hv.waitStep hrc (by omega)
            rw [hfn] at ih
            rw [hst]; exact ih
        | none =>
          dsimp only; rw [hst]
          by_cases hwt : s.waitStep.t = ⊤
          · rw [State.run_of_t_eq_top f hwt]
            have hfl := State.waitStep_fields s
            exact ⟨hfl.2.1, hfl.2.2.1, hfl.2.2.2.1, hfl.2.2.2.2, hwt⟩
          · have hdec := State.wpotential_waitStep_lt (p := p) hwt
            have hfl := State.waitStep_fields s
            have hrc : (Finset.univ.filter fun j => s.waitStep.isRunning j).card < k := by
              unfold State.wpotential at hdec; rw [hfl.1] at hdec; omega
            have ih := State.findNextStart_run_eq (decideFn := decideFn) (f := f) hv.waitStep hrc (by omega)
            rw [hfn] at ih
            exact ⟨ih.1.trans hfl.2.1, ih.2.1.trans hfl.2.2.1,
              ih.2.2.1.trans hfl.2.2.2.1, ih.2.2.2.1.trans hfl.2.2.2.2, ih.2.2.2.2⟩
      by_cases hd : (decideFn s.toObs).1 = true
      · rw [if_pos hd]
        by_cases hjn : (decideFn s.toObs).2.2.1.1 < n
        · rw [dif_pos hjn]
          by_cases hok : (!s.isStarted ⟨(decideFn s.toObs).2.2.1.1, hjn⟩ &&
              s.isFree (decideFn s.toObs).2.2.2 && decide (s.startedCount < n)) = true
          · rw [if_pos hok]
            by_cases hlt : max s.t ((decideFn s.toObs).2.1 : ℝ≥0∞) < s.nextComp
            · rw [if_pos hlt]
              have hok' := hok
              simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hok'
              refine ⟨f, ?_, ?_⟩
              · have hltp := State.wpotential_startJob_lt (p := p)
                  (τ' := max s.t ((decideFn s.toObs).2.1 : ℝ≥0∞))
                  (i := (decideFn s.toObs).2.2.2) hok'.1.1 hok'.2
                omega
              · congr 1; unfold State.step; dsimp only
                rw [if_neg ht, if_pos hd, dif_pos hjn, if_pos hok, if_pos hlt]
            · rw [if_neg hlt]
              exact hwait_case (by unfold State.step; dsimp only; rw [if_neg ht, if_pos hd, dif_pos hjn, if_pos hok, if_neg hlt])
          · rw [if_neg hok]
            exact hwait_case (by unfold State.step; dsimp only; rw [if_neg ht, if_pos hd, dif_pos hjn, if_neg hok])
        · rw [dif_neg hjn]
          exact hwait_case (by unfold State.step; dsimp only; rw [if_neg ht, if_pos hd, dif_neg hjn])
      · rw [if_neg hd]
        exact hwait_case (by unfold State.step; dsimp only; rw [if_neg ht, if_neg hd])

lemma State.card_running_lt (s : State m n) :
    (Finset.univ.filter fun j => s.isRunning j).card < n + 1 := by
  calc _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_filter_le _ _
    _ = n := by simp
    _ < n + 1 := Nat.lt_succ_self n

lemma State.startState_spec (hm : 0 < m) (decideFn : Obs m n → Dec m n) (p : Fin n → ℝ≥0) :
    ∀ {r : ℕ} {s : State m n}, State.startState hm decideFn p r = some s →
      Valid p s ∧ s.startedCount = r ∧ s.startedSet.card = r ∧ r ≤ n ∧
      ∃ f', s.wpotential < f' ∧ State.exec hm decideFn p = State.run decideFn p f' s
  | 0, s, h => by
    simp only [State.startState, Option.some.injEq] at h; subst h
    exact ⟨State.valid_init hm p, rfl, by simp [State.startedSet, State.init], Nat.zero_le n,
      2 * n + 1, by rw [State.wpotential_init hm]; omega, rfl⟩
  | r + 1, s, h => by
    unfold State.startState at h
    cases hr : State.startState hm decideFn p r with
    | none => simp [hr] at h
    | some s₀ =>
      simp only [hr] at h
      cases hfn : State.findNextStart decideFn (n + 1) s₀ with
      | none => simp [hfn] at h
      | some q =>
        rcases q with ⟨s', τ', j, i⟩
        simp only [hfn, Option.some.injEq] at h; subst h
        obtain ⟨hv₀, hcnt₀, _, _, f₀, hf₀, heq₀⟩ := State.startState_spec hm decideFn p hr
        obtain ⟨hv', _, hcnt', _, _, _, _, _, htle, hτne, hτlt, hnot, hfree, hlt⟩ :=
          State.findNextStart_spec hv₀ hfn
        have hrun := State.findNextStart_run_eq (decideFn := decideFn) hv₀ (State.card_running_lt s₀) hf₀
        rw [hfn] at hrun; obtain ⟨f', hf', heq'⟩ := hrun
        have hvnew := hv'.startJob htle hτne hτlt hnot hfree hlt
        refine ⟨hvnew, by change s'.startedCount + 1 = r + 1; omega, ?_, by omega,
          f', hf', heq₀.trans heq'⟩
        rw [← hvnew.startedCount_eq]; change s'.startedCount + 1 = r + 1; omega

lemma State.exec_eq_of_findNextStart_none (hm : 0 < m)
    (decideFn : Obs m n → Dec m n) (p : Fin n → ℝ≥0) {r : ℕ} {s : State m n}
    (hs : State.startState hm decideFn p r = some s)
    (hfn : State.findNextStart decideFn (n + 1) s = none) :
    (State.exec hm decideFn p).rank = s.rank ∧
    (State.exec hm decideFn p).mach = s.mach ∧
    (State.exec hm decideFn p).start = s.start ∧
    (State.exec hm decideFn p).finish = s.finish := by
  obtain ⟨hv, _, _, _, f', hf', heq⟩ := State.startState_spec hm decideFn p hs
  have hrun := State.findNextStart_run_eq (decideFn := decideFn) hv (State.card_running_lt s) hf'
  rw [hfn] at hrun; rw [heq]
  exact ⟨hrun.1, hrun.2.1, hrun.2.2.1, hrun.2.2.2.1⟩

lemma State.run_preserves_started {decideFn : Obs m n → Dec m n} {p : Fin n → ℝ≥0} :
    ∀ {f : ℕ} {s : State m n}, Valid p s → ∀ k, s.rank k ≠ 0 →
      (State.run decideFn p f s).rank k = s.rank k ∧
      (State.run decideFn p f s).start k = s.start k ∧
      (State.run decideFn p f s).mach k = s.mach k
  | 0, _, _, _, _ => ⟨rfl, rfl, rfl⟩
  | f + 1, s, hv, k, hk => by
    unfold State.run
    have hstep : (State.step decideFn p s).rank k = s.rank k ∧
        (State.step decideFn p s).start k = s.start k ∧
        (State.step decideFn p s).mach k = s.mach k := by
      unfold State.step; dsimp only
      split_ifs with ht hd hjn hok hltc
      · exact ⟨rfl, rfl, rfl⟩
      · simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hok
        have hne : k ≠ ⟨(decideFn s.toObs).2.2.1.1, hjn⟩ := by
          intro h; subst h; rw [State.isStarted, decide_eq_false_iff_not, not_not] at hok
          exact hk hok.1.1
        exact ⟨Function.update_of_ne hne _ _, Function.update_of_ne hne _ _,
          Function.update_of_ne hne _ _⟩
      · have hf := State.waitStep_fields s
        exact ⟨congrFun hf.2.1 k, congrFun hf.2.2.2.1 k, congrFun hf.2.2.1 k⟩
      · have hf := State.waitStep_fields s
        exact ⟨congrFun hf.2.1 k, congrFun hf.2.2.2.1 k, congrFun hf.2.2.1 k⟩
      · have hf := State.waitStep_fields s
        exact ⟨congrFun hf.2.1 k, congrFun hf.2.2.2.1 k, congrFun hf.2.2.1 k⟩
      · have hf := State.waitStep_fields s
        exact ⟨congrFun hf.2.1 k, congrFun hf.2.2.2.1 k, congrFun hf.2.2.1 k⟩
    have hr := State.run_preserves_started (decideFn := decideFn) (f := f) hv.step k
      (by rw [hstep.1]; exact hk)
    exact ⟨hr.1.trans hstep.1, hr.2.1.trans hstep.2.1, hr.2.2.trans hstep.2.2⟩

/-- Every job started in `exec` matches its exact `startState r` step (where `r = rank j - 1`). -/
lemma State.startState_of_rank (hm : 0 < m) (decideFn : Obs m n → Dec m n) (p : Fin n → ℝ≥0)
    {j : Fin n} (hstart : (State.exec hm decideFn p).start j < ⊤) :
    let r := ((State.exec hm decideFn p).rank j : ℕ) - 1
    ∃ s s' τ' i,
      State.startState hm decideFn p r = some s ∧
      State.findNextStart decideFn (n + 1) s = some (s', τ', j, i) ∧
      j ∉ s.startedSet ∧
      τ' = (State.exec hm decideFn p).start j ∧
      i = (State.exec hm decideFn p).mach j ∧
      r < n := by
  have hvexec := Valid.exec hm decideFn p
  have hrk_ne := (hvexec.start_eq_top_iff j).not.mp hstart.ne
  have hrk_pos : 0 < ((State.exec hm decideFn p).rank j : ℕ) :=
    Nat.pos_of_ne_zero fun h => hrk_ne (Fin.ext h)
  have hrk_le : ((State.exec hm decideFn p).rank j : ℕ) ≤ (State.exec hm decideFn p).startedCount :=
    hvexec.rank_le j
  set r := ((State.exec hm decideFn p).rank j : ℕ) - 1
  have hr_lt : r < n := by have := hvexec.startedCount_le; omega
  have hsome : ∀ r' ≤ (State.exec hm decideFn p).startedCount,
      ∃ s, State.startState hm decideFn p r' = some s := by
    intro r'; induction r' with
    | zero => intro _; exact ⟨State.init hm, rfl⟩
    | succ r' ih =>
      intro hr'
      obtain ⟨s, hs⟩ := ih (by omega)
      obtain ⟨hvs, _, _, _, _⟩ := State.startState_spec hm decideFn p hs
      cases hfn : State.findNextStart decideFn (n + 1) s with
      | none =>
        have ⟨hrk, _, _, _⟩ := State.exec_eq_of_findNextStart_none hm decideFn p hs hfn
        have heqc : (State.exec hm decideFn p).startedCount = s.startedCount := by
          rw [hvexec.startedCount_eq, hvs.startedCount_eq, State.startedSet, State.startedSet, hrk]
        have := (State.startState_spec hm decideFn p hs).2.1; omega
      | some q =>
        rcases q with ⟨s', τ', j', i'⟩
        exact ⟨s'.startJob p τ' j' i', by simp [State.startState, hs, hfn]⟩
  obtain ⟨s, hs⟩ := hsome r (by omega)
  obtain ⟨s₁, hs₁⟩ := hsome (r + 1) (by omega)
  simp only [State.startState, hs] at hs₁
  cases hfn : State.findNextStart decideFn (n + 1) s with
  | none => simp [hfn] at hs₁
  | some q =>
    rcases q with ⟨s', τ', j', i'⟩
    simp only [hfn, Option.some.injEq] at hs₁; subst hs₁
    obtain ⟨hvs, hcnts, _, _, _⟩ := State.startState_spec hm decideFn p hs
    obtain ⟨hv', hset', hcnt', hrk', _, _, _, _, htle, hτne, hτlt, hnot', hfree', hlt'⟩ :=
      State.findNextStart_spec hvs hfn
    obtain ⟨hv1, _, _, _, f1, _, heq1⟩ :=
      State.startState_spec hm decideFn p (r := r + 1) (s := s'.startJob p τ' j' i')
        (by simp [State.startState, hs, hfn])
    have hnew_rk : (s'.startJob p τ' j' i').rank j' = ⟨r + 1, by omega⟩ := by
      have hmin : min (s'.startedCount + 1) n = r + 1 := by
        rw [hcnt', hcnts]; exact Nat.min_eq_left (by omega)
      change Function.update s'.rank j' _ j' = _
      rw [Function.update_self]; apply Fin.ext; simp [hmin]
    have hnew_ne : (s'.startJob p τ' j' i').rank j' ≠ 0 := by
      rw [hnew_rk]; intro h; have := congrArg Fin.val h; simp at this
    have hpres := State.run_preserves_started (decideFn := decideFn) hv1 (f := f1) j' hnew_ne
    rw [← heq1] at hpres
    have hjeq : j' = j := hvexec.rank_inj j' j (by rw [hpres.1]; exact hnew_ne)
      (by rw [hpres.1, hnew_rk]; apply Fin.ext; simp [r]; omega)
    subst hjeq
    refine ⟨s, s', τ', i', hs, hfn, ?_, ?_, ?_, hr_lt⟩
    · rw [State.mem_startedSet_iff, not_not]
      rw [State.isStarted, decide_eq_false_iff_not, not_not] at hnot'; rwa [hrk'] at hnot'
    · rw [hpres.2.1]; change τ' = Function.update s'.start j' τ' j'; simp
    · rw [hpres.2.2]; change i' = Function.update s'.mach j' i' j'; simp

lemma State.startState_isSome_of_all_started (hm : 0 < m)
    (decideFn : Obs m n → Dec m n) (p : Fin n → ℝ≥0)
    (hall : ∀ j : Fin n, (State.exec hm decideFn p).start j < ⊤) :
    ∀ r ≤ n, ∃ s, State.startState hm decideFn p r = some s
  | 0, _ => ⟨State.init hm, rfl⟩
  | r + 1, hr => by
    obtain ⟨s, hs⟩ := State.startState_isSome_of_all_started hm decideFn p hall r (by omega)
    obtain ⟨hv, _, hcard, _, _⟩ := State.startState_spec hm decideFn p hs
    cases hfn : State.findNextStart decideFn (n + 1) s with
    | none =>
      have ⟨_, _, hst, _⟩ := State.exec_eq_of_findNextStart_none hm decideFn p hs hfn
      have hlt : s.startedSet.card < (Finset.univ : Finset (Fin n)).card := by
        rw [hcard, Finset.card_univ, Fintype.card_fin]; omega
      obtain ⟨j, _, hj⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
      rw [State.mem_startedSet_iff, not_not] at hj
      exact absurd (hall j) (by rw [hst, (hv.start_eq_top_iff j).mpr hj]; exact lt_irrefl ⊤)
    | some q =>
      rcases q with ⟨s', τ', j, i⟩
      exact ⟨s'.startJob p τ' j i, by simp [State.startState, hs, hfn]⟩

/-- When `startState r = some s`, `exec` preserves `rank`, `start`, `mach` for all `k ∈ s.startedSet`. -/
lemma State.startState_exec_preserves (hm : 0 < m) (decideFn : Obs m n → Dec m n)
    (p : Fin n → ℝ≥0) {r : ℕ} {s : State m n} (hs : State.startState hm decideFn p r = some s)
    {k : Fin n} (hk : k ∈ s.startedSet) :
    (State.exec hm decideFn p).rank k = s.rank k ∧
    (State.exec hm decideFn p).start k = s.start k ∧
    (State.exec hm decideFn p).mach k = s.mach k := by
  obtain ⟨hv, _, _, _, f', _, heq⟩ := State.startState_spec hm decideFn p hs
  rw [heq]; exact State.run_preserves_started hv k ((State.mem_startedSet_iff s k).mp hk)

/-- Coordinate-agreement predicate. -/
def AgreeOn (S : Finset (Fin n)) (p₁ p₂ : Fin n → ℝ≥0) : Prop :=
  ∀ k ∈ S, p₁ k = p₂ k

/-- Core non-anticipativity theorem for `startState`: if `startState r p₁ = some s₁` and
`p₁, p₂` agree on `s₁.startedSet`, then `startState r p₂ = some s₁`. -/
lemma State.startState_nonanticipatory (hm : 0 < m) (decideFn : Obs m n → Dec m n) :
    ∀ {r : ℕ} {p₁ p₂ : Fin n → ℝ≥0} {s₁ : State m n},
      State.startState hm decideFn p₁ r = some s₁ →
      AgreeOn s₁.startedSet p₁ p₂ →
      State.startState hm decideFn p₂ r = some s₁
  | 0, _, _, s₁, h, _ => by simp only [State.startState, Option.some.injEq] at h ⊢; exact h
  | r + 1, p₁, p₂, s₁, h, hagree => by
    unfold State.startState at h ⊢
    cases hr : State.startState hm decideFn p₁ r with
    | none => simp [hr] at h
    | some s₀ =>
      simp only [hr] at h
      cases hfn : State.findNextStart decideFn (n + 1) s₀ with
      | none => simp [hfn] at h
      | some q =>
        rcases q with ⟨s', τ', j, i⟩
        simp only [hfn, Option.some.injEq] at h; subst h
        obtain ⟨hv₀, _, _, _, _⟩ := State.startState_spec hm decideFn p₁ hr
        obtain ⟨_, hset', _, _, _, _, _, _, _, _, _, _, _, hlt⟩ := State.findNextStart_spec hv₀ hfn
        have hsub0 : s₀.startedSet ⊆ (s'.startJob p₁ τ' j i).startedSet := by
          rw [State.startJob_startedSet _ _ _ _ _ hlt, hset']; exact Finset.subset_insert _ _
        have hjmem : j ∈ (s'.startJob p₁ τ' j i).startedSet := by
          rw [State.startJob_startedSet _ _ _ _ _ hlt]; exact Finset.mem_insert_self _ _
        have hrec := State.startState_nonanticipatory hm decideFn hr (fun k hk => hagree k (hsub0 hk))
        simp only [hrec, hfn]
        congr 1; simp [State.startJob, hagree j hjmem]

/-- Measurability of `State.findNextStart` components. -/
lemma Policy.measurable_findNextStart_comps {α : Type*} [MeasurableSpace α] (hm : 0 < m)
    (π : Policy m n) {ξ : α → π.Ξ} {s : α → State m n} (hξ : Measurable ξ) (hs : Measurable s)
    (k : ℕ) :
    MeasurableSet {a | (State.findNextStart (π.decide (ξ a)) k (s a)).isSome = true} ∧
    Measurable (fun a => match State.findNextStart (π.decide (ξ a)) k (s a) with
      | none => State.init hm | some (s', _, _, _) => s') ∧
    Measurable (fun a => match State.findNextStart (π.decide (ξ a)) k (s a) with
      | none => (0 : ℝ≥0∞) | some (_, τ', _, _) => τ') ∧
    Measurable (fun a => match State.findNextStart (π.decide (ξ a)) k (s a) with
      | none => (⟨0, Nat.succ_pos n⟩ : Fin (n + 1)) | some (_, _, j, _) => j.succ) ∧
    Measurable (fun a => match State.findNextStart (π.decide (ξ a)) k (s a) with
      | none => (⟨0, hm⟩ : Fin m) | some (_, _, _, i) => i) := by
  induction k generalizing s with
  | zero => simp [State.findNextStart, measurable_const]
  | succ k ih =>
    obtain ⟨ihS, ih1, ih2, ih3, ih4⟩ := ih (State.measurable_waitStep hs)
    obtain ⟨_, hτ', hjc, hi, ht, hG⟩ := π.measurable_guard hξ hs
    let G : Set α := {a | (s a).t = ⊤}ᶜ ∩
      {a | (π.decide (ξ a) (s a).toObs).1 = true ∧ ∃ hjn : (π.decide (ξ a) (s a).toObs).2.2.1.1 < n,
        !(s a).isStarted ⟨(π.decide (ξ a) (s a).toObs).2.2.1.1, hjn⟩ = true ∧
        (s a).isFree (π.decide (ξ a) (s a).toObs).2.2.2 = true ∧ (s a).startedCount < n ∧
        max (s a).t ((π.decide (ξ a) (s a).toObs).2.1 : ℝ≥0∞) < (s a).nextComp}
    have hGm : MeasurableSet G := ht.compl.inter hG
    have hbranch : ∀ a, a ∈ G →
        ∃ hjn : (π.decide (ξ a) (s a).toObs).2.2.1.1 < n,
          State.findNextStart (π.decide (ξ a)) (k + 1) (s a) =
            some (s a, max (s a).t ((π.decide (ξ a) (s a).toObs).2.1 : ℝ≥0∞),
              ⟨(π.decide (ξ a) (s a).toObs).2.2.1.1, hjn⟩,
              (π.decide (ξ a) (s a).toObs).2.2.2) := by
      intro a ha
      simp only [G, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_setOf_eq] at ha
      obtain ⟨h1, h2, hjn, h3, h4, h5, h6⟩ := ha
      exact ⟨hjn, by
        unfold State.findNextStart; dsimp only
        rw [if_neg h1, if_pos h2, dif_pos hjn]
        have hok : (!(s a).isStarted ⟨(π.decide (ξ a) (s a).toObs).2.2.1.1, hjn⟩ &&
            (s a).isFree (π.decide (ξ a) (s a).toObs).2.2.2 && Decidable.decide ((s a).startedCount < n)) = true :=
          Bool.and_eq_true _ _ |>.mpr ⟨Bool.and_eq_true _ _ |>.mpr ⟨h3, h4⟩, decide_eq_true h5⟩
        rw [if_pos hok, if_pos h6]⟩
    have hnotG : ∀ a, a ∉ G →
        State.findNextStart (π.decide (ξ a)) (k + 1) (s a) =
          if (s a).t = ⊤ then none
          else State.findNextStart (π.decide (ξ a)) k (s a).waitStep := by
      intro a ha; rw [State.findNextStart.eq_2]; dsimp only
      by_cases h1 : (s a).t = ⊤
      · rw [if_pos h1, if_pos h1]
      · rw [if_neg h1, if_neg h1]
        by_cases h2 : (π.decide (ξ a) (s a).toObs).1 = true
        · rw [if_pos h2]
          by_cases hjn : (π.decide (ξ a) (s a).toObs).2.2.1.1 < n
          · rw [dif_pos hjn]
            by_cases h3 : !(s a).isStarted ⟨_, hjn⟩ = true ∧
                (s a).isFree (π.decide (ξ a) (s a).toObs).2.2.2 = true ∧
                (s a).startedCount < n ∧
                max (s a).t ((π.decide (ξ a) (s a).toObs).2.1 : ℝ≥0∞) < (s a).nextComp
            · exact absurd ⟨h1, h2, hjn, h3.1, h3.2.1, h3.2.2.1, h3.2.2.2⟩ ha
            · by_cases ha' : (!(s a).isStarted ⟨_, hjn⟩ &&
                  (s a).isFree (π.decide (ξ a) (s a).toObs).2.2.2 &&
                  Decidable.decide ((s a).startedCount < n)) = true
              · rw [if_pos ha']
                by_cases hb' : max (s a).t ((π.decide (ξ a) (s a).toObs).2.1 : ℝ≥0∞) < (s a).nextComp
                · simp only [Bool.and_eq_true, decide_eq_true_eq] at ha'
                  exact absurd ⟨ha'.1.1, ha'.1.2, ha'.2, hb'⟩ h3
                · rw [if_neg hb']
              · rw [if_neg ha']
          · rw [dif_neg hjn]
        · rw [if_neg h2]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · have eq : {a | (State.findNextStart (π.decide (ξ a)) (k + 1) (s a)).isSome = true} =
          G ∪ (Gᶜ ∩ {a | (s a).t = ⊤}ᶜ ∩ {a | (State.findNextStart (π.decide (ξ a)) k (s a).waitStep).isSome = true}) := by
        ext a; by_cases ha : a ∈ G
        · obtain ⟨_, hb⟩ := hbranch a ha; simp [ha, hb]
        · simp only [Set.mem_setOf_eq, Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff, ha,
            false_or, not_false_eq_true, true_and, hnotG a ha]
          by_cases h1 : (s a).t = ⊤ <;> simp [h1]
      rw [eq]; exact hGm.union ((hGm.compl.inter ht.compl).inter ihS)
    · have eq : (fun a => match State.findNextStart (π.decide (ξ a)) (k + 1) (s a) with
          | none => State.init hm | some (s', _, _, _) => s') =
        fun a => if a ∈ G then s a else if (s a).t = ⊤ then State.init hm else
          match State.findNextStart (π.decide (ξ a)) k (s a).waitStep with
          | none => State.init hm | some (s', _, _, _) => s' := by
        funext a; by_cases ha : a ∈ G
        · obtain ⟨_, hb⟩ := hbranch a ha; simp [ha, hb]
        · by_cases h1 : (s a).t = ⊤ <;> simp [ha, hnotG a ha, h1]
      rw [eq]; exact Measurable.ite hGm hs (Measurable.ite ht measurable_const ih1)
    · have eq : (fun a => match State.findNextStart (π.decide (ξ a)) (k + 1) (s a) with
          | none => (0 : ℝ≥0∞) | some (_, τ', _, _) => τ') =
        fun a => if a ∈ G then max (s a).t ((π.decide (ξ a) (s a).toObs).2.1 : ℝ≥0∞)
          else if (s a).t = ⊤ then 0 else
          match State.findNextStart (π.decide (ξ a)) k (s a).waitStep with
          | none => 0 | some (_, τ', _, _) => τ' := by
        funext a; by_cases ha : a ∈ G
        · obtain ⟨_, hb⟩ := hbranch a ha; simp [ha, hb]
        · by_cases h1 : (s a).t = ⊤ <;> simp [ha, hnotG a ha, h1]
      rw [eq]; exact Measurable.ite hGm hτ' (Measurable.ite ht measurable_const ih2)
    · have hmap : Measurable (fun r : Fin (n + 1) =>
          if h : r.1 < n then (⟨r.1 + 1, Nat.succ_lt_succ h⟩ : Fin (n + 1)) else 0) :=
        measurable_of_countable _
      have eq : (fun a => match State.findNextStart (π.decide (ξ a)) (k + 1) (s a) with
          | none => (⟨0, Nat.succ_pos n⟩ : Fin (n + 1)) | some (_, _, j, _) => j.succ) =
        fun a => if a ∈ G then
            (if h : (π.decide (ξ a) (s a).toObs).2.2.1.1 < n
              then (⟨(π.decide (ξ a) (s a).toObs).2.2.1.1 + 1, Nat.succ_lt_succ h⟩ : Fin (n + 1))
              else 0)
          else if (s a).t = ⊤ then 0 else
          match State.findNextStart (π.decide (ξ a)) k (s a).waitStep with
          | none => 0 | some (_, _, j, _) => j.succ := by
        funext a; by_cases ha : a ∈ G
        · obtain ⟨hjn, hb⟩ := hbranch a ha
          simp only [ha, ↓reduceIte, hb, hjn, ↓reduceDIte]
          exact Fin.ext rfl
        · by_cases h1 : (s a).t = ⊤ <;> simp [ha, hnotG a ha, h1]
      rw [eq]; exact Measurable.ite hGm (hmap.comp hjc) (Measurable.ite ht measurable_const ih3)
    · have eq : (fun a => match State.findNextStart (π.decide (ξ a)) (k + 1) (s a) with
          | none => (⟨0, hm⟩ : Fin m) | some (_, _, _, i) => i) =
        fun a => if a ∈ G then (π.decide (ξ a) (s a).toObs).2.2.2
          else if (s a).t = ⊤ then ⟨0, hm⟩ else
          match State.findNextStart (π.decide (ξ a)) k (s a).waitStep with
          | none => ⟨0, hm⟩ | some (_, _, _, i) => i := by
        funext a; by_cases ha : a ∈ G
        · obtain ⟨_, hb⟩ := hbranch a ha; simp [ha, hb]
        · by_cases h1 : (s a).t = ⊤ <;> simp [ha, hnotG a ha, h1]
      rw [eq]; exact Measurable.ite hGm hi (Measurable.ite ht measurable_const ih4)

lemma Policy.measurable_startState (hm : 0 < m) (π : Policy m n) (r : ℕ) :
    MeasurableSet {x : π.Ξ × (Fin n → ℝ≥0) | (State.startState hm (π.decide x.1) x.2 r).isSome = true} ∧
    Measurable (fun x : π.Ξ × (Fin n → ℝ≥0) =>
      (State.startState hm (π.decide x.1) x.2 r).getD (State.init hm)) := by
  induction r with
  | zero => simp [State.startState, measurable_const]
  | succ r ih =>
    obtain ⟨ihS, ihVal⟩ := ih
    obtain ⟨hS, h1, h2, h3, h4⟩ := π.measurable_findNextStart_comps hm measurable_fst ihVal (n + 1)
    refine ⟨?_, ?_⟩
    · have eq : {x : π.Ξ × (Fin n → ℝ≥0) |
          (State.startState hm (π.decide x.1) x.2 (r + 1)).isSome = true} =
        {x | (State.startState hm (π.decide x.1) x.2 r).isSome = true} ∩
        {x | (State.findNextStart (π.decide x.1) (n + 1)
          ((State.startState hm (π.decide x.1) x.2 r).getD (State.init hm))).isSome = true} := by
        ext x; simp only [Set.mem_setOf_eq, Set.mem_inter_iff]
        change (match State.startState hm (π.decide x.1) x.2 r with
          | none => none
          | some s => match State.findNextStart (π.decide x.1) (n + 1) s with
            | none => none
            | some (s', τ', j, i) => some (s'.startJob x.2 τ' j i)).isSome = true ↔ _
        cases h : State.startState hm (π.decide x.1) x.2 r with
        | none => simp
        | some s =>
          simp only [Option.isSome_some, Option.getD_some, true_and]
          cases hfn : State.findNextStart (π.decide x.1) (n + 1) s <;> simp
      rw [eq]; exact ihS.inter hS
    · by_cases hn : n = 0
      · have eq : ∀ x : π.Ξ × (Fin n → ℝ≥0),
            (State.startState hm (π.decide x.1) x.2 (r + 1)).getD (State.init hm) = State.init hm := by
          intro x; unfold State.startState
          cases hr : State.startState hm (π.decide x.1) x.2 r with
          | none => simp
          | some s =>
            simp only []
            cases hfn : State.findNextStart (π.decide x.1) (n + 1) s with
            | none => simp
            | some q =>
              rcases q with ⟨s', τ', j, i⟩
              have := (State.findNextStart_spec
                (State.startState_spec hm (π.decide x.1) x.2 hr).1 hfn).2.2.2.2.2.2.2.2.2.2.2.2.2
              omega
        simp_rw [eq]; exact measurable_const
      · have hpos : 0 < n := Nat.pos_of_ne_zero hn
        let jFn : π.Ξ × (Fin n → ℝ≥0) → Fin n := fun x =>
          match State.findNextStart (π.decide x.1) (n + 1)
            ((State.startState hm (π.decide x.1) x.2 r).getD (State.init hm)) with
          | none => ⟨0, hpos⟩ | some (_, _, j, _) => j
        have hjFn : Measurable jFn := by
          have eq : jFn = (fun r : Fin (n + 1) =>
              if h : 0 < r.1 then (⟨r.1 - 1, by omega⟩ : Fin n) else ⟨0, hpos⟩) ∘
            (fun x => match State.findNextStart (π.decide x.1) (n + 1)
              ((State.startState hm (π.decide x.1) x.2 r).getD (State.init hm)) with
              | none => (⟨0, Nat.succ_pos n⟩ : Fin (n + 1)) | some (_, _, j, _) => j.succ) := by
            funext x; dsimp [jFn]
            cases State.findNextStart (π.decide x.1) (n + 1)
              ((State.startState hm (π.decide x.1) x.2 r).getD (State.init hm)) with
            | none => simp
            | some q => rcases q with ⟨s', τ', j, i⟩; simp
          rw [eq]; exact (measurable_of_countable _).comp h3
        have hstart := State.measurable_startJob h1 measurable_snd h2 hjFn h4
        have eq : (fun x : π.Ξ × (Fin n → ℝ≥0) =>
            (State.startState hm (π.decide x.1) x.2 (r + 1)).getD (State.init hm)) =
          fun x => if (State.startState hm (π.decide x.1) x.2 r).isSome = true ∧
            (State.findNextStart (π.decide x.1) (n + 1)
              ((State.startState hm (π.decide x.1) x.2 r).getD (State.init hm))).isSome = true
          then (match State.findNextStart (π.decide x.1) (n + 1)
              ((State.startState hm (π.decide x.1) x.2 r).getD (State.init hm)) with
            | none => State.init hm | some (s', _, _, _) => s').startJob x.2
              (match State.findNextStart (π.decide x.1) (n + 1)
                ((State.startState hm (π.decide x.1) x.2 r).getD (State.init hm)) with
              | none => 0 | some (_, τ', _, _) => τ') (jFn x)
              (match State.findNextStart (π.decide x.1) (n + 1)
                ((State.startState hm (π.decide x.1) x.2 r).getD (State.init hm)) with
              | none => ⟨0, hm⟩ | some (_, _, _, i) => i)
          else State.init hm := by
          funext x; rw [State.startState]
          cases hr : State.startState hm (π.decide x.1) x.2 r with
          | none => simp
          | some s =>
            dsimp only; simp only [Option.isSome_some, Option.getD_some, true_and]
            cases hfn : State.findNextStart (π.decide x.1) (n + 1) s with
            | none => simp
            | some q => rcases q with ⟨s', τ', j, i⟩; simp [jFn, hr, hfn]
        rw [eq]; exact Measurable.ite (ihS.inter hS) hstart measurable_const

lemma Policy.measurable_startState_startedSet (hm : 0 < m) (π : Policy m n) (r : ℕ)
    (S : Finset (Fin n)) :
    MeasurableSet {x : π.Ξ × (Fin n → ℝ≥0) |
      ∃ s, State.startState hm (π.decide x.1) x.2 r = some s ∧ s.startedSet = S} := by
  obtain ⟨hS, hval⟩ := π.measurable_startState hm r
  have eq : {x : π.Ξ × (Fin n → ℝ≥0) |
      ∃ s, State.startState hm (π.decide x.1) x.2 r = some s ∧ s.startedSet = S} =
    {x | (State.startState hm (π.decide x.1) x.2 r).isSome = true} ∩
    {x | ((State.startState hm (π.decide x.1) x.2 r).getD (State.init hm)).startedSet = S} := by
    ext x; simp only [Set.mem_setOf_eq, Set.mem_inter_iff]
    cases h : State.startState hm (π.decide x.1) x.2 r with
    | none => simp
    | some s => simp
  rw [eq]
  have hst : Measurable (fun s : State m n => s.startedSet) :=
    (measurable_of_countable (fun rk : Fin n → Fin (n + 1) =>
      Finset.univ.filter fun j => rk j ≠ 0)).comp State.measurable_rank
  exact hS.inter (measurableSet_eq_fun (hst.comp hval) measurable_const)

lemma Policy.measurable_nextStartJob (hm : 0 < m) (π : Policy m n) (r : ℕ) (j : Fin n) :
    MeasurableSet {x : π.Ξ × (Fin n → ℝ≥0) |
      ∃ s s' τ' i, State.startState hm (π.decide x.1) x.2 r = some s ∧
        State.findNextStart (π.decide x.1) (n + 1) s = some (s', τ', j, i)} := by
  obtain ⟨hS, hval⟩ := π.measurable_startState hm r
  obtain ⟨_, _, _, h3, _⟩ := π.measurable_findNextStart_comps hm measurable_fst hval (n + 1)
  have eq : {x : π.Ξ × (Fin n → ℝ≥0) |
      ∃ s s' τ' i, State.startState hm (π.decide x.1) x.2 r = some s ∧
        State.findNextStart (π.decide x.1) (n + 1) s = some (s', τ', j, i)} =
    {x | (State.startState hm (π.decide x.1) x.2 r).isSome = true} ∩
    {x | (match State.findNextStart (π.decide x.1) (n + 1)
      ((State.startState hm (π.decide x.1) x.2 r).getD (State.init hm)) with
      | none => (⟨0, Nat.succ_pos n⟩ : Fin (n + 1)) | some (_, _, j', _) => j'.succ) =
      j.succ} := by
    ext x; simp only [Set.mem_setOf_eq, Set.mem_inter_iff]
    cases h : State.startState hm (π.decide x.1) x.2 r with
    | none => simp
    | some s =>
      simp only [Option.isSome_some, Option.getD_some, Option.some.injEq, true_and]
      cases hfn : State.findNextStart (π.decide x.1) (n + 1) s with
      | none =>
        constructor
        · rintro ⟨s₀, s₁, τ₁, i₁, h1, h2⟩; cases h1; rw [hfn] at h2; cases h2
        · intro heq; exact absurd (congrArg Fin.val heq).symm (Nat.succ_ne_zero _)
      | some q =>
        rcases q with ⟨s', τ', j', i'⟩
        constructor
        · rintro ⟨s₀, s₁, τ₁, i₁, h1, h2⟩; cases h1; rw [hfn] at h2; cases h2; rfl
        · intro heq
          refine ⟨s, s', τ', i', rfl, ?_⟩
          have hj : j' = j := Fin.ext (by have := congrArg Fin.val heq; simpa using this)
          rw [hj] at hfn; exact hfn
  rw [eq]; exact hS.inter (measurableSet_eq_fun h3 measurable_const)

lemma Policy.measurable_nextStartTime_le (hm : 0 < m) (π : Policy m n) (r : ℕ) (t : ℝ≥0∞) :
    MeasurableSet {x : π.Ξ × (Fin n → ℝ≥0) |
      ∃ s s' τ' j i, State.startState hm (π.decide x.1) x.2 r = some s ∧
        State.findNextStart (π.decide x.1) (n + 1) s = some (s', τ', j, i) ∧ τ' ≤ t} := by
  obtain ⟨hS, hval⟩ := π.measurable_startState hm r
  obtain ⟨hS2, _, h2, _, _⟩ := π.measurable_findNextStart_comps hm measurable_fst hval (n + 1)
  have eq : {x : π.Ξ × (Fin n → ℝ≥0) |
      ∃ s s' τ' j i, State.startState hm (π.decide x.1) x.2 r = some s ∧
        State.findNextStart (π.decide x.1) (n + 1) s = some (s', τ', j, i) ∧ τ' ≤ t} =
    {x | (State.startState hm (π.decide x.1) x.2 r).isSome = true} ∩
    {x | (State.findNextStart (π.decide x.1) (n + 1)
      ((State.startState hm (π.decide x.1) x.2 r).getD (State.init hm))).isSome = true} ∩
    {x | (match State.findNextStart (π.decide x.1) (n + 1)
      ((State.startState hm (π.decide x.1) x.2 r).getD (State.init hm)) with
      | none => (0 : ℝ≥0∞) | some (_, τ', _, _) => τ') ≤ t} := by
    ext x; simp only [Set.mem_setOf_eq, Set.mem_inter_iff]
    cases h : State.startState hm (π.decide x.1) x.2 r with
    | none => simp
    | some s =>
      simp only [Option.isSome_some, Option.getD_some, Option.some.injEq, true_and]
      cases hfn : State.findNextStart (π.decide x.1) (n + 1) s with
      | none =>
        simp only [Option.isSome_none, Bool.false_eq_true, false_and, iff_false]
        rintro ⟨s₀, s₁, τ₁, j₁, i₁, h1, h2, _⟩; cases h1; rw [hfn] at h2; cases h2
      | some q =>
        rcases q with ⟨s', τ', j', i'⟩
        simp only [Option.isSome_some, true_and]
        constructor
        · rintro ⟨s₀, s₁, τ₁, j₁, i₁, h1, h2, hle⟩; cases h1; rw [hfn] at h2; cases h2; exact hle
        · intro hle; exact ⟨s, s', τ', j', i', rfl, hfn, hle⟩
  rw [eq]; exact (hS.inter hS2).inter (measurableSet_le h2 measurable_const)

/-! ## Nonvacuity witnesses: static list, randomized, and idling policies -/

/-- Whether machine `i` is visibly free in observation `obs`. -/
def obsIsFree (obs : Obs m n) (i : Fin m) : Bool :=
  (List.finRange n).all fun j =>
    let jo := obs.2 j
    !(decide (jo.1 ≠ 0) && !jo.2.1 && decide (jo.2.2.1 = i))

/-- First index in `is` satisfying `free`, defaulting to `best`. -/
def firstFreeAux (free : Fin m → Bool) : Fin m → List (Fin m) → Fin m
  | best, [] => best
  | best, i :: is => if free i then i else firstFreeAux free best is

/-- Smallest visibly free machine index (matching `WseptGapGeneral.minMachine`). -/
def firstFree (hm : 0 < m) (obs : Obs m n) : Fin m :=
  firstFreeAux (obsIsFree obs) ⟨0, hm⟩ (List.finRange m)

/-- First unstarted job in fixed order `ord : Fin n ≃ Fin n`. -/
def firstUnstarted (ord : Fin n ≃ Fin n) (obs : Obs m n) : Option (Fin n) :=
  ((List.finRange n).map ord).find? fun j => decide ((obs.2 j).1 = 0)

/-- Decision rule of a static list scheduler in order `ord` with optional initial idling until
time `delay` (`delay = 0` gives standard non-idling list scheduling). -/
def listDecide (hm : 0 < m) (delay : ℝ≥0) (ord : Fin n ≃ Fin n) (obs : Obs m n) : Dec m n :=
  match firstUnstarted ord obs with
  | none => (false, 0, 0, ⟨0, hm⟩)
  | some j =>
    if (List.finRange m).any (obsIsFree obs) then
      (true, delay, j.castSucc, firstFree hm obs)
    else
      (false, 0, 0, ⟨0, hm⟩)

lemma measurable_listDecide (hm : 0 < m) (delay : ℝ≥0) (ord : Fin n ≃ Fin n) :
    Measurable (listDecide hm delay ord) := by
  let proj : Obs m n → (Fin n → Fin (n + 1) × Bool × Fin m) :=
    fun obs j => ((obs.2 j).1, (obs.2 j).2.1, (obs.2 j).2.2.1)
  have hproj : Measurable proj := Measurable.of_eval fun j =>
    let hj := (measurable_pi_apply j).comp measurable_snd
    (measurable_fst.comp hj).prodMk
      ((measurable_fst.comp (measurable_snd.comp hj)).prodMk
        (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp hj))))
  let f : (Fin n → Fin (n + 1) × Bool × Fin m) → Dec m n := fun g =>
    let obs' : Obs m n := (0, fun j => ((g j).1, (g j).2.1, (g j).2.2, 0, 0))
    listDecide hm delay ord obs'
  have eq : listDecide hm delay ord = f ∘ proj := by
    funext obs; rfl
  rw [eq]; exact (measurable_of_countable f).comp hproj

/-- Deterministic static list scheduling policy in order `ord` (with optional idling `delay`). -/
noncomputable def listPolicy (hm : 0 < m) (delay : ℝ≥0) (ord : Fin n ≃ Fin n) : Policy m n where
  Ξ := Unit
  ν := Measure.dirac ()
  decide := fun _ => listDecide hm delay ord
  measurable_decide := (measurable_listDecide hm delay ord).comp measurable_snd

/-- Nonvacuity witness 1: standard non-idling deterministic static list scheduler. -/
noncomputable def staticListPolicy (hm : 0 < m) (ord : Fin n ≃ Fin n) : Policy m n :=
  listPolicy hm 0 ord

/-- Nonvacuity witness 2: randomized policy flipping a fair coin to pick between `ord₁` and `ord₂`. -/
noncomputable def randListPolicy (hm : 0 < m) (ord₁ ord₂ : Fin n ≃ Fin n) : Policy m n where
  Ξ := Bool
  ν := (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false
  instP := ⟨by
    simp only [Measure.add_apply, Measure.smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_univ, Pi.one_apply, smul_eq_mul, mul_one]
    exact ENNReal.add_halves 1⟩
  decide := fun b obs => if b then listDecide hm 0 ord₁ obs else listDecide hm 0 ord₂ obs
  measurable_decide :=
    Measurable.ite (measurableSet_eq_fun measurable_fst measurable_const)
      ((measurable_listDecide hm 0 ord₁).comp measurable_snd)
      ((measurable_listDecide hm 0 ord₂).comp measurable_snd)

/-- Nonvacuity witness 3: idling policy that holds all machines empty until time `d > 0`. -/
noncomputable def idlingListPolicy (hm : 0 < m) (d : ℝ≥0) (ord : Fin n ≃ Fin n) : Policy m n :=
  listPolicy hm d ord

lemma listPolicy_all_started (hm : 0 < m) (delay : ℝ≥0) (ord : Fin n ≃ Fin n)
    (p : Fin n → ℝ≥0) :
    ∀ j : Fin n, (State.exec hm (listDecide hm delay ord) p).start j < ⊤ := by
  have hfree_eq : ∀ s : State m n, obsIsFree s.toObs = s.isFree := by
    intro s; funext i; unfold obsIsFree State.isFree State.toObs State.isRunning State.isStarted; rfl
  have hfirst_spec : ∀ s : State m n, firstUnstarted ord s.toObs = none →
      ∀ j : Fin n, s.rank j ≠ 0 := by
    intro s h j; unfold firstUnstarted at h; rw [List.find?_eq_none] at h
    have hmem : j ∈ (List.finRange n).map ord :=
      List.mem_map.mpr ⟨ord.symm j, List.mem_finRange _, ord.apply_symm_apply j⟩
    have := h j hmem
    simp only [State.toObs, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not] at this
    exact fun h0 => this (decide_eq_true h0)
  have hwait_pres : ∀ s : State m n, Valid p s → s.t ≠ ⊤ → (∃ j, s.rank j = 0) →
      (List.finRange m).any s.isFree = false → s.waitStep.t ≠ ⊤ := by
    intro s hvs _ _ hno
    have hrun_ex : ∃ kr, s.isRunning kr = true := by
      have hnfree : s.isFree ⟨0, hm⟩ = false := by
        by_contra h
        have : (List.finRange m).any s.isFree = true :=
          List.any_eq_true.mpr ⟨⟨0, hm⟩, List.mem_finRange _, by simpa using h⟩
        simp [hno] at this
      by_contra hnone; push_neg at hnone
      have : s.isFree ⟨0, hm⟩ = true := (State.isFree_iff s _).mpr fun k hk =>
        absurd hk (by simp [hnone k])
      simp [this] at hnfree
    obtain ⟨kr, hkr⟩ := hrun_ex
    have hnc_ne : s.nextComp ≠ ⊤ := fun htop => by
      have hle : s.nextComp ≤ s.finish kr :=
        Finset.inf_le (Finset.mem_filter.mpr ⟨Finset.mem_univ kr, hkr⟩)
      rw [htop] at hle
      have hkr1 := ((State.isRunning_iff s kr).mp hkr).1
      exact (ENNReal.add_ne_top.mpr ⟨(hvs.start_eq_top_iff kr).not.mpr hkr1, ENNReal.coe_ne_top⟩)
        (by rw [← hvs.finish_eq]; exact top_le_iff.mp hle)
    unfold State.waitStep; simp [hnc_ne, State.advanceTo]
  have hinv : ∀ (k : ℕ) (s : State m n), Valid p s →
      (s.t ≠ ⊤ ∨ ∀ j : Fin n, s.rank j ≠ 0) →
      ((State.run (listDecide hm delay ord) p k s).t ≠ ⊤ ∨
        ∀ j : Fin n, (State.run (listDecide hm delay ord) p k s).rank j ≠ 0) := by
    intro k; induction k with
    | zero => intro s _ h; exact h
    | succ k ih =>
      intro s hvs h
      apply ih (State.step (listDecide hm delay ord) p s) hvs.step
      rcases h with ht | hall
      · unfold State.step; simp only [ht, ↓reduceIte]
        cases hfu : firstUnstarted ord s.toObs with
        | none =>
          right; have hrk := hfirst_spec s hfu
          have hst : listDecide hm delay ord s.toObs = (false, 0, 0, ⟨0, hm⟩) := by
            simp [listDecide, hfu]
          rw [hst]; simp only [Bool.false_eq_true, ↓reduceIte]
          rw [(State.waitStep_fields s).2.1]; exact hrk
        | some j₀ =>
          have hj₀0 : s.rank j₀ = 0 := by
            have := List.find?_some hfu
            exact of_decide_eq_true this
          have hcnt : s.startedCount < n := by
            rw [hvs.startedCount_eq]
            have hss : s.startedSet ⊂ Finset.univ :=
              Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, fun heq =>
                (State.mem_startedSet_iff s j₀).mp (heq ▸ Finset.mem_univ j₀) hj₀0⟩
            exact (Finset.card_lt_card hss).trans_eq (by simp)
          unfold listDecide; rw [hfu, hfree_eq]
          by_cases hany : (List.finRange m).any s.isFree = true
          · simp only [hany, ↓reduceIte, Bool.true_eq_false]
            have hff : s.isFree (firstFree hm s.toObs) = true := by
              have haux : ∀ (is : List (Fin m)) (best : Fin m),
                  is.any s.isFree = true → s.isFree (firstFreeAux s.isFree best is) = true := by
                intro is; induction is with
                | nil => intro _ h; simp at h
                | cons i is ih2 =>
                  intro best h; unfold firstFreeAux
                  split_ifs with hi
                  · exact hi
                  · exact ih2 best (by simpa [hi] using h)
              unfold firstFree; rw [hfree_eq]; exact haux (List.finRange m) ⟨0, hm⟩ hany
            have hnot_j : !s.isStarted j₀ = true := by simp [State.isStarted, hj₀0]
            simp only [show (j₀.castSucc : Fin (n + 1)).1 < n from j₀.2, ↓reduceDIte,
              show (⟨j₀.castSucc.1, j₀.2⟩ : Fin n) = j₀ from Fin.ext rfl,
              hnot_j, hff, hcnt, decide_true, Bool.and_self]
            by_cases hτ : max s.t (delay : ℝ≥0∞) < s.nextComp
            · left; simp only [hτ, ↓reduceIte]
              have hnot_top : max s.t (delay : ℝ≥0∞) ≠ ⊤ := fun htop => by
                rw [htop] at hτ; exact not_top_lt hτ
              intro htop; exact hnot_top (by
                have hst : (if (!s.isStarted j₀ && true && true) = true then
                  s.startJob p (max s.t (delay : ℝ≥0∞)) j₀ (firstFree hm s.toObs) else s.waitStep).t =
                  max s.t (delay : ℝ≥0∞) := by
                  have hcond : (!s.isStarted j₀ && true && true) = true := by
                    rw [Bool.and_true, Bool.and_true]; exact hnot_j
                  rw [if_pos hcond]; rfl
                exact hst.symm.trans htop)
            · left; simp only [hτ, ↓reduceIte]
              have hnc_ne : s.nextComp ≠ ⊤ := fun htop =>
                hτ (by rw [htop]; exact lt_top_iff_ne_top.mpr (max_ne_top ht ENNReal.coe_ne_top))
              unfold State.waitStep; dsimp only; simp [hnc_ne, State.advanceTo]
          · left; simp only [Bool.not_eq_true] at hany
            simp only [hany, Bool.false_eq_true, ↓reduceIte]
            exact hwait_pres s hvs ht ⟨j₀, hj₀0⟩ hany
      · right
        intro j
        have hst_rk : (State.step (listDecide hm delay ord) p s).rank j = s.rank j := by
          unfold State.step; dsimp only
          split_ifs with ht hd hjn hok hlt
          · rfl
          · simp only [Bool.and_eq_true, Bool.not_eq_true'] at hok
            have hne : j ≠ ⟨(listDecide hm delay ord s.toObs).2.2.1.1, hjn⟩ := by
              intro h; subst h; rw [State.isStarted, decide_eq_false_iff_not, not_not] at hok
              exact hall _ hok.1.1
            exact Function.update_of_ne hne _ _
          · exact congrFun (State.waitStep_fields s).2.1 j
          · exact congrFun (State.waitStep_fields s).2.1 j
          · exact congrFun (State.waitStep_fields s).2.1 j
          · exact congrFun (State.waitStep_fields s).2.1 j
        rw [hst_rk]; exact hall j
  have hres := hinv (2 * n + 1) (State.init hm) (State.valid_init hm p)
    (Or.inl (by simp [State.init]))
  have hhalt := State.exec_halt hm (listDecide hm delay ord) p
  have hall : ∀ j : Fin n, (State.exec hm (listDecide hm delay ord) p).rank j ≠ 0 :=
    hres.resolve_left (not_not.mpr hhalt)
  intro j
  exact lt_top_iff_ne_top.mpr (((Valid.exec hm (listDecide hm delay ord) p).start_eq_top_iff j).not.mpr (hall j))

lemma idlingListPolicy_start_ge (hm : 0 < m) (d : ℝ≥0) (ord : Fin n ≃ Fin n)
    (x : (idlingListPolicy hm d ord).Ξ × (Fin n → ℝ≥0)) (j : Fin n) :
    (d : ℝ≥0∞) ≤ (idlingListPolicy hm d ord).startTime hm x j := by
  have hinv : ∀ (k : ℕ) (s : State m n), Valid x.2 s →
      (∀ r, s.rank r ≠ 0 → (d : ℝ≥0∞) ≤ s.start r) →
      ∀ r, (State.run (listDecide hm d ord) x.2 k s).rank r ≠ 0 →
        (d : ℝ≥0∞) ≤ (State.run (listDecide hm d ord) x.2 k s).start r := by
    intro k; induction k with
    | zero => intro s _ h r hr; exact h r hr
    | succ k ih =>
      intro s hv h
      apply ih (State.step (listDecide hm d ord) x.2 s) hv.step
      intro r hr
      unfold State.step at hr ⊢; dsimp only at hr ⊢
      split_ifs at hr ⊢ with ht hd hjn hok hlt
      · exact h r hr
      · by_cases hrj : r = ⟨(listDecide hm d ord s.toObs).2.2.1.1, hjn⟩
        · subst hrj
          change (d : ℝ≥0∞) ≤ Function.update s.start _ (max s.t ((listDecide hm d ord s.toObs).2.1 : ℝ≥0∞)) _
          rw [Function.update_self]
          have hdec : (listDecide hm d ord s.toObs).2.1 = d := by
            have h1 := hd
            unfold listDecide at h1 ⊢
            cases hfu : firstUnstarted ord s.toObs with
            | none => simp [hfu] at h1
            | some j₀ =>
              simp only [hfu] at h1 ⊢
              by_cases ha : (List.finRange m).any (obsIsFree s.toObs) = true <;> simp [ha] at h1 ⊢
          rw [hdec]; exact le_max_right _ _
        · rw [show (s.startJob _ _ _ _).rank r = s.rank r from Function.update_of_ne hrj _ _] at hr
          change (d : ℝ≥0∞) ≤ Function.update s.start _ _ r
          rw [Function.update_of_ne hrj]; exact h r hr
      · have hf := State.waitStep_fields s; rw [hf.2.1] at hr; rw [hf.2.2.2.1]; exact h r hr
      · have hf := State.waitStep_fields s; rw [hf.2.1] at hr; rw [hf.2.2.2.1]; exact h r hr
      · have hf := State.waitStep_fields s; rw [hf.2.1] at hr; rw [hf.2.2.2.1]; exact h r hr
      · have hf := State.waitStep_fields s; rw [hf.2.1] at hr; rw [hf.2.2.2.1]; exact h r hr
  change (d : ℝ≥0∞) ≤ (State.exec hm (listDecide hm d ord) x.2).start j
  by_cases hrk : (State.exec hm (listDecide hm d ord) x.2).rank j = 0
  · rw [((Valid.exec hm (listDecide hm d ord) x.2).start_eq_top_iff j).mpr hrk]; exact le_top
  · exact hinv (2 * n + 1) (State.init hm) (State.valid_init hm x.2) (by simp [State.init]) j hrk

end StateInvariants
end WseptFixedMachines
