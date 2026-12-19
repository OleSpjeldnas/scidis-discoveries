# An additive competitive ratio for nonclairvoyant dynamic vector bin packing

## Abstract

A deterministic policy can pack arriving vector jobs without knowing their departure times. For rational inputs its formal competitive bound grows additively with dimension and the maximum-to-minimum lifetime ratio. The declaration has rational times and demands, and uses the sampled comparator. A comparator moving within a cell can have a different usage integral from its sampled value. The constants are large. The source policy replays history, so incremental running-time claims are outside this package.

## 1. Problem, Prior Work, and Contribution

The policy does not need the scale bounds as input. By applying the formal inequality to a comparator that stays constant inside each event cell, one can compare total time against the true integral: choose a minimum feasible bin count separately for each cell, where the active set is unchanged. This cellwise construction is a paper argument outside the kernel.

## 2. Setup, Definitions, and Assumptions

A job occupies resources in every coordinate during its lifetime. Bins have unit capacity in each coordinate. The online policy assigns each arrival irrevocably, sees its demand and observes which earlier jobs have departed. The objective is the integral of the number of nonempty bins. In the formal comparator, usage is a weighted sum of active-bin counts sampled at canonical event times.

## 3. Main Results

<a id="t1"></a>

**T1.** For every dimension d, there exists a deterministic causal policy that, on every valid rational instance with lifetimes in [m,M] and each valid migratory schedule, yields a feasible irrevocable assignment and total usage at most (80d+256M/m) times the schedule’s active-bin usage sampled at the left endpoint of each canonical event cell.

## 4. Method, Construction, and Evidence

Heavy jobs receive private bins. Light jobs enter blocks of pools with doubling budgets. Within a pool, a product potential governs placement by soft counts of active slots. The first overflow records a witness job, and a block closes when a light arrival observes that witness has departed. The feasibility invariant bounds each active coordinate load. The cost proof charges pre-overflow phases to volume and later phases to windows with lifetimes bounded by M and m.

The full formal argument is in the [Lean target](verification/lean/DLMain.lean) and its imports. Inspect ValidInstanceMM, the causal view, the pool invariants, the block closure rule and the sampled usage definition before reading exists_deterministic_linear_policy.

## 5. Limitations and Open Questions

The declaration has rational times and demands, and uses the sampled comparator. A comparator moving within a cell can have a different usage integral from its sampled value. The constants are large. The source policy replays history, so incremental running-time claims are outside this package.

## 6. Provenance, Verification Summary, and References

The result received documented internal review. Lean checks the declaration `DVBP.exists_deterministic_linear_policy`; the publication verifier independently rebuilds the target and audits the axiom dependencies.

### References

- Murhekar, Arbour, Mai and Rao, [Dynamic Vector Bin Packing for Online Resource Allocation in the Cloud](https://arxiv.org/abs/2304.08648).

- [Formal definitions and proof](verification/lean/DLMain.lean).
