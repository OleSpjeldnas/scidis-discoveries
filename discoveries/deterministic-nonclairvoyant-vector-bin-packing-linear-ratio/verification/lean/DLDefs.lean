import Std

/-!
# Formal Model (copied verbatim from `datacenter-dvbp-beyond-any-fit-barrier/DVBPDefs.lean`, randomized
and Any-Fit sections removed, scale-free `ValidInstanceMM` appended): Strictly Non-Clairvoyant MinUsageTime Dynamic Vector Bin Packing

Exact rational continuous-time formulation of d-dimensional MinUsageTime Dynamic Vector
Bin Packing (DVBP) without job migration, matching Murhekar et al. (SPAA 2023),
Li et al. (ICDCN 2025), and Lee and Tang (IPDPS 2026):
* Each job `r` arrives at rational time `r.arrival`, departs at `r.departure` with
  unknown duration `r.departure - r.arrival ∈ [1, mu]`, and has demand vector
  `r.size : Fin d → Rat` in `[0, 1]^d`.
* Jobs arrive in non-decreasing chronological order `r_0.arrival ≤ r_1.arrival ≤ ...`.
* Strictly non-clairvoyant causal observation `observeStep R k` exposes ONLY `(arrival, size)`
  of job `k` and, for earlier jobs `i < k`, `(arrival, size)` together with whether `i` has
  already departed by `R[k].arrival` (and its departure time ONLY if already departed;
  active jobs expose `none` for departure time, and `mu` plus all future jobs `i > k` are hidden).
* Irrevocable (no-migration) capacity feasibility `ValidAssignment R assign` requires that at
  EVERY rational time `t : Rat`, every bin `b : Nat`, and every coordinate `j : Fin d`, the
  active load in `(b, j)` at `t` is at most `1`.
* Continuous-time server usage cost `totalUsageTime R assign` (and migratory benchmark
  `migratoryUsageTime R mig`) integrates the active server count exactly over the canonical
  sorted event grid `canonicalGrid R`, proven invariant under arbitrary grid refinement.
-/

namespace DVBP

/-- Sum a rational-valued function over `List`. -/
def listSum {α : Type} (xs : List α) (f : α → Rat) : Rat :=
  xs.foldr (fun x acc => f x + acc) 0

/-- Sum a rational-valued function over all coordinates `Fin d`. -/
def finSum (d : Nat) (f : Fin d → Rat) : Rat :=
  listSum (List.finRange d) f

/-- Product of a rational-valued function over `List`. -/
def listProd {α : Type} (xs : List α) (f : α → Rat) : Rat :=
  xs.foldr (fun x acc => f x * acc) 1

/-- A d-dimensional job with rational arrival/departure times and demand vector. -/
structure Job (d : Nat) where
  arrival : Rat
  departure : Rat
  size : Fin d → Rat

/-- Duration of job `r`. -/
def Job.duration {d : Nat} (r : Job d) : Rat :=
  r.departure - r.arrival

/-- L1 norm `∑_{j=0}^{d-1} r.size j` of job `r`'s demand vector. -/
def Job.l1Norm {d : Nat} (r : Job d) : Rat :=
  finSum d r.size

/-- Half-open active interval predicate `t ∈ [r.arrival, r.departure)`. -/
def Job.activeAt {d : Nat} (r : Job d) (t : Rat) : Prop :=
  r.arrival ≤ t ∧ t < r.departure

instance {d : Nat} (r : Job d) (t : Rat) : Decidable (r.activeAt t) :=
  inferInstanceAs (Decidable (r.arrival ≤ t ∧ t < r.departure))

/-- Boolean indicator of `r.activeAt t`. -/
def Job.isActive {d : Nat} (r : Job d) (t : Rat) : Bool :=
  decide (r.activeAt t)

/-- Validity of a single job for duration bound `mu`: duration in `[1, mu]` and sizes in `[0, 1]^d`. -/
def ValidJob (d : Nat) (mu : Rat) (r : Job d) : Prop :=
  1 ≤ r.duration ∧ r.duration ≤ mu ∧ ∀ j : Fin d, 0 ≤ r.size j ∧ r.size j ≤ 1

/-- Chronological arrival ordering of an online job stream. -/
def ArrivalOrdered {d : Nat} : List (Job d) → Prop
  | [] => True
  | [_] => True
  | r1 :: r2 :: rest => r1.arrival ≤ r2.arrival ∧ ArrivalOrdered (r2 :: rest)

/-- Valid d-dimensional MinUsageTime DVBP instance with duration bound `mu ≥ 1`. -/
def ValidInstance (d : Nat) (mu : Rat) (R : List (Job d)) : Prop :=
  1 ≤ d ∧ 1 ≤ mu ∧ ArrivalOrdered R ∧ ∀ r ∈ R, ValidJob d mu r

/-! ## Strict Non-Clairvoyance and Causal Observation -/

/-- Causal record of an earlier job `i < k` observed at arrival time `now = R[k].arrival`:
if `r_i` is still active (`now < r_i.departure`), its departure time is completely hidden (`none`). -/
structure PastJobObs (d : Nat) where
  arrival : Rat
  size : Fin d → Rat
  departedByNow : Bool
  departureIfGone : Option Rat

/-- Complete causal view available to an online algorithm when job `k` arrives.
Notice `mu`, `R[k].departure`, active jobs' remaining lifetimes, and future jobs `> k` are absent. -/
structure CausalView (d : Nat) where
  stepIndex : Nat
  now : Rat
  currentSize : Fin d → Rat
  history : List (PastJobObs d)

/-- Construct the causal observation of earlier job `r` at current arrival time `now`. -/
def observePastJob {d : Nat} (now : Rat) (r : Job d) : PastJobObs d :=
  if r.departure ≤ now then
    { arrival := r.arrival, size := r.size, departedByNow := true, departureIfGone := some r.departure }
  else
    { arrival := r.arrival, size := r.size, departedByNow := false, departureIfGone := none }

/-- Extract the exact causal view at step `k : Fin R.length` of job stream `R`. -/
def observeStep {d : Nat} (R : List (Job d)) (k : Fin R.length) : CausalView d :=
  let cur := R[k]
  let prefixJobs := R.take k.val
  { stepIndex := k.val
    now := cur.arrival
    currentSize := cur.size
    history := prefixJobs.map (observePastJob cur.arrival) }

/-- A deterministic strictly non-clairvoyant, `mu`-oblivious online algorithm. -/
def CausalDetPolicy (d : Nat) : Type :=
  CausalView d → Nat

/-- Execute a deterministic causal policy irrevocably on stream `R`. -/
def runDetPolicy {d : Nat} (pol : CausalDetPolicy d) (R : List (Job d)) : Fin R.length → Nat :=
  fun k => pol (observeStep R k)

/-! ## Feasibility, Canonical Event Grid, and Continuous-Time Usage Cost -/

/-- Active load in bin `b` and coordinate `j` at rational instant `t` under assignment `assign`. -/
def activeBinLoad {d : Nat} (R : List (Job d)) (assign : Fin R.length → Nat)
    (b : Nat) (t : Rat) (j : Fin d) : Rat :=
  listSum (List.finRange R.length) fun k =>
    if assign k == b && (R[k]).isActive t then (R[k]).size j else 0

/-- Irrevocable (no-migration) capacity feasibility across all bins, all instants `t : Rat`, and all coordinates. -/
def ValidAssignment {d : Nat} (R : List (Job d)) (assign : Fin R.length → Nat) : Prop :=
  ∀ (b : Nat) (t : Rat) (j : Fin d), activeBinLoad R assign b t j ≤ 1

/-- Migratory offline schedule: at each instant `t : Rat`, active jobs in each bin respect unit capacity
(with zero cross-time feasibility coupling across distinct instants `t ≠ t'`). -/
def ValidMigratorySchedule {d : Nat} (R : List (Job d)) (mig : Rat → Fin R.length → Nat) : Prop :=
  ∀ (t : Rat) (b : Nat) (j : Fin d), activeBinLoad R (mig t) b t j ≤ 1

/-- Insert a rational number into a strictly sorted list without duplicates. -/
def insertSorted (x : Rat) : List Rat → List Rat
  | [] => [x]
  | y :: ys =>
    if x < y then x :: y :: ys
    else if x == y then y :: ys
    else y :: insertSorted x ys

/-- Deduplicated strictly sorted list of all arrival and departure endpoints of `R`. -/
def canonicalGrid {d : Nat} : List (Job d) → List Rat
  | [] => []
  | r :: rs => insertSorted r.arrival (insertSorted r.departure (canonicalGrid rs))

/-- Exact Riemann/Lebesgue integral of a right-continuous step function `f` over sorted breakpoints. -/
def stepIntegralOn : List Rat → (Rat → Rat) → Rat
  | [], _ => 0
  | [_], _ => 0
  | a :: b :: rest, f => f a * (b - a) + stepIntegralOn (b :: rest) f

/-- Deduplicate a list of `Nat` bin IDs preserving first-seen order. -/
def dedupNat : List Nat → List Nat
  | [] => []
  | x :: xs =>
    let rest := dedupNat xs
    if rest.contains x then rest else x :: rest

/-- Distinct active bin IDs at instant `t` under `assign`. -/
def activeBinsAt {d : Nat} (R : List (Job d)) (assign : Fin R.length → Nat) (t : Rat) : List Nat :=
  dedupNat <| (List.finRange R.length).filterMap fun k =>
    if (R[k]).isActive t then some (assign k) else none

/-- Number of active (non-empty) bins at instant `t` under `assign`. -/
def activeBinCount {d : Nat} (R : List (Job d)) (assign : Fin R.length → Nat) (t : Rat) : Nat :=
  (activeBinsAt R assign t).length

/-- Exact continuous-time server usage cost `∫_{ℝ} activeBinCount(t) dt` of irrevocable schedule `assign`. -/
def totalUsageTime {d : Nat} (R : List (Job d)) (assign : Fin R.length → Nat) : Rat :=
  stepIntegralOn (canonicalGrid R) (fun t => (activeBinCount R assign t : Rat))

/-- Exact continuous-time server usage cost `∫_{ℝ} activeBinCount_mig(t) dt` of migratory schedule `mig`
evaluated on a grid `pts` refining `canonicalGrid R` (defaulting to `canonicalGrid R` for piecewise-constant `mig`). -/
def migratoryUsageTimeOn {d : Nat} (pts : List Rat) (R : List (Job d))
    (mig : Rat → Fin R.length → Nat) : Rat :=
  stepIntegralOn pts (fun t => (activeBinCount R (mig t) t : Rat))

/-- Canonical migratory usage cost evaluated on `canonicalGrid R` (note every static-per-cell
offline migratory optimum is constant on elementary cells of `canonicalGrid R`!). -/
def migratoryUsageTime {d : Nat} (R : List (Job d)) (mig : Rat → Fin R.length → Nat) : Rat :=
  migratoryUsageTimeOn (canonicalGrid R) R mig

/-! ## Basic Structural Lemmas -/

theorem causal_indistinguishability_det {d : Nat} (pol : CausalDetPolicy d)
    (R1 R2 : List (Job d)) (k1 : Fin R1.length) (k2 : Fin R2.length)
    (hview : observeStep R1 k1 = observeStep R2 k2) :
    runDetPolicy pol R1 k1 = runDetPolicy pol R2 k2 := by
  simp [runDetPolicy, hview]

theorem nonMigratory_induces_migratory {d : Nat} (R : List (Job d))
    (assign : Fin R.length → Nat) (hvalid : ValidAssignment R assign) :
    ValidMigratorySchedule R (fun _ => assign) ∧
    migratoryUsageTime R (fun _ => assign) = totalUsageTime R assign := by
  refine ⟨fun t b j => hvalid b t j, rfl⟩

/-! ## Scale-Free Instances (lifetimes in `[m, M]`, `0 < m`) -/

/-- Validity of a single job for lifetime window `[m, M]`: duration in `[m, M]`, sizes in `[0, 1]^d`. -/
def ValidJobMM (d : Nat) (m M : Rat) (r : Job d) : Prop :=
  m ≤ r.duration ∧ r.duration ≤ M ∧ ∀ j : Fin d, 0 ≤ r.size j ∧ r.size j ≤ 1

/-- Valid scale-free instance: `d ≥ 1`, `0 < m ≤ M`, chronological arrivals, every job valid for `[m, M]`.
Neither `m`, `M`, nor `mu = M / m` is visible to a `CausalDetPolicy`. -/
def ValidInstanceMM (d : Nat) (m M : Rat) (R : List (Job d)) : Prop :=
  1 ≤ d ∧ 0 < m ∧ m ≤ M ∧ ArrivalOrdered R ∧ ∀ r ∈ R, ValidJobMM d m M r

end DVBP
