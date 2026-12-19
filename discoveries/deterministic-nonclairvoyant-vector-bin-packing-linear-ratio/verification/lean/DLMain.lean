import DLDefs
import DLRat
import DLList
import DLGrid
import DLPool
import DLAlg
import DLInv
import DLCost

/-! # Deterministic Scale-Free Non-Clairvoyant `O(μ + d)` MinUsageTime DVBP

`blockPolicy d` is an explicit deterministic `CausalDetPolicy d`: it sees only `observeStep R k`
(arrival, size, and departures already revealed; never `m`, `M`, `μ = M / m`, the current job's
departure, or future jobs), never migrates, and on every valid instance with lifetimes in `[m, M]`
uses at most `(80 d + 256 M / m) · OPT_mig` server time, where `OPT_mig` is the usage of an
arbitrary per-instant-feasible migratory schedule.
-/

namespace DVBP

/-- **Headline.** Feasibility and the explicit `(80 d + 256 μ)` bound, `μ = M / m`, for every
`d`, every `0 < m ≤ M`, every valid instance and every migratory schedule. -/
theorem blockPolicy_competitive (d : Nat) (m M : Rat) (R : List (Job d)) (mig : Rat → Fin R.length → Nat)
    (hinst : ValidInstanceMM d m M R) (hmig : ValidMigratorySchedule R mig) :
    ValidAssignment R (runDetPolicy (blockPolicy d) R) ∧
      totalUsageTime R (runDetPolicy (blockPolicy d) R) ≤ (80 * (d : Rat) + 256 * (M / m)) * migratoryUsageTime R mig :=
  ⟨blockPolicy_feasible R hinst, blockPolicy_cost R hinst mig hmig⟩

/-- Existence form: one deterministic causal policy, oblivious to `m`, `M` and `μ`, is
`(80 d + 256 μ)`-competitive against the migratory optimum simultaneously for all scales. -/
theorem exists_deterministic_linear_policy (d : Nat) :
    ∃ pol : CausalDetPolicy d, ∀ (m M : Rat) (R : List (Job d)) (mig : Rat → Fin R.length → Nat),
      ValidInstanceMM d m M R → ValidMigratorySchedule R mig →
        ValidAssignment R (runDetPolicy pol R) ∧
          totalUsageTime R (runDetPolicy pol R) ≤ (80 * (d : Rat) + 256 * (M / m)) * migratoryUsageTime R mig :=
  ⟨blockPolicy d, fun m M R mig hinst hmig => blockPolicy_competitive d m M R mig hinst hmig⟩

theorem migratoryUsageTime_nonneg {d : Nat} (R : List (Job d)) (mig : Rat → Fin R.length → Nat) :
    0 ≤ migratoryUsageTime R mig :=
  stepIntegralOn_nonneg _ (canonicalGrid_strictlySorted R) _ (fun _ => natCast_nonneg' _)

/-- Corollary in the repository's `ValidInstance d μ` model (durations in `[1, μ]`):
`ALG ≤ (80 d + 256 μ) OPT_mig ≤ 256 (μ + d) OPT_mig`. -/
theorem blockPolicy_competitive_mu (d : Nat) (mu : Rat) (R : List (Job d)) (mig : Rat → Fin R.length → Nat)
    (hinst : ValidInstance d mu R) (hmig : ValidMigratorySchedule R mig) :
    ValidAssignment R (runDetPolicy (blockPolicy d) R) ∧
      totalUsageTime R (runDetPolicy (blockPolicy d) R) ≤ (80 * (d : Rat) + 256 * mu) * migratoryUsageTime R mig ∧
      totalUsageTime R (runDetPolicy (blockPolicy d) R) ≤ 256 * (mu + (d : Rat)) * migratoryUsageTime R mig := by
  obtain ⟨hd, hmu, hord, hjobs⟩ := hinst
  have hMM : ValidInstanceMM d 1 mu R :=
    ⟨hd, by decide, hmu, hord, fun r hr => ⟨(hjobs r hr).1, (hjobs r hr).2.1, (hjobs r hr).2.2⟩⟩
  obtain ⟨hv, hc⟩ := blockPolicy_competitive d 1 mu R mig hMM hmig
  have e : mu / 1 = mu := by grind
  rw [e] at hc
  refine ⟨hv, hc, Rat.le_trans hc ?_⟩
  have h0 := migratoryUsageTime_nonneg R mig
  have hd0 : (0 : Rat) ≤ (d : Rat) := natCast_nonneg' d
  exact Rat.mul_le_mul_of_nonneg_right (by grind) h0

/-! ## Non-vacuity -/

/-- Concrete instance: a heavy job `[0, 1)` of size `1/2` and a zero-vector job `[0, 2)`. -/
def nvR : List (Job 1) := [⟨0, 1, fun _ => 1 / 2⟩, ⟨0, 2, fun _ => 0⟩]

def nvMig : Rat → Fin nvR.length → Nat := fun _ k => k.val

theorem nvMig_valid : ValidMigratorySchedule nvR nvMig := by
  intro t b j
  unfold activeBinLoad listSum
  simp [nvR, nvMig, List.finRange, List.ofFn, Fin.foldr, Fin.foldr.loop]
  split <;> grind

theorem nv_pos : 0 < migratoryUsageTime nvR nvMig := by decide +kernel

/-- **Non-vacuity witness.** A concrete valid scale-free instance (`d = 1`, lifetimes in `[1, 2]`, one
heavy and one zero-vector job) with a valid migratory schedule of positive cost, on which the
headline conclusion holds for `blockPolicy 1`. -/
theorem nonvacuous : ∃ (R : List (Job 1)) (mig : Rat → Fin R.length → Nat),
    ValidInstanceMM 1 1 2 R ∧ ValidMigratorySchedule R mig ∧ 0 < migratoryUsageTime R mig ∧
      ValidAssignment R (runDetPolicy (blockPolicy 1) R) ∧
      totalUsageTime R (runDetPolicy (blockPolicy 1) R) ≤
        (80 * ((1 : Nat) : Rat) + 256 * (2 / 1)) * migratoryUsageTime R mig := by
  have hinst : ValidInstanceMM 1 1 2 nvR := by
    refine ⟨by decide, by decide +kernel, by decide +kernel, ⟨by decide +kernel, trivial⟩, ?_⟩
    intro r hr
    simp only [nvR, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> refine ⟨?_, ?_, fun _ => ⟨?_, ?_⟩⟩ <;> simp only [Job.duration] <;> grind
  obtain ⟨hv, hc⟩ := blockPolicy_competitive 1 1 2 nvR nvMig hinst nvMig_valid
  exact ⟨nvR, nvMig, hinst, nvMig_valid, nv_pos, hv, hc⟩

end DVBP
