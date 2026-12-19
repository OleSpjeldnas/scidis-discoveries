# An additive competitive ratio for nonclairvoyant dynamic vector bin packing

A deterministic policy can pack arriving vector jobs without knowing their departure times. For rational inputs its formal competitive bound grows additively with dimension and the maximum-to-minimum lifetime ratio. The declaration has rational times and demands, and uses the sampled comparator.

## What was discovered

For every dimension d, there exists a deterministic causal policy that, on every valid rational instance with lifetimes in [m,M] and each valid migratory schedule, yields a feasible irrevocable assignment and total usage at most (80d+256M/m) times the schedule’s active-bin usage sampled at the left endpoint of each canonical event cell.

A job occupies resources in every coordinate during its lifetime. Bins have unit capacity in each coordinate. The online policy assigns each arrival irrevocably, sees its demand and observes which earlier jobs have departed. The objective is the integral of the number of nonempty bins. In the formal comparator, usage is a weighted sum of active-bin counts sampled at canonical event times.

## Why it matters

The policy does not need the scale bounds as input. By applying the formal inequality to a comparator that stays constant inside each event cell, one can compare total time against the true integral: choose a minimum feasible bin count separately for each cell, where the active set is unchanged. This cellwise construction is a paper argument outside the kernel.

Heavy jobs receive private bins. Light jobs enter blocks of pools with doubling budgets. Within a pool, a product potential governs placement by soft counts of active slots. The first overflow records a witness job, and a block closes when a light arrival observes that witness has departed. The feasibility invariant bounds each active coordinate load. The cost proof charges pre-overflow phases to volume and later phases to windows with lifetimes bounded by M and m.

## Evidence

| Claim | Statement | Evidence |
| --- | --- | --- |
| T1 | [Precise statement and verification scope](paper.md#t1) | Lean 4 compilation and axiom audit |

The mathematical development received documented internal review. The shipped declaration is the scope of the machine-checked claim. The verifier builds that target and checks the axiom dependencies of the named declaration.

## Scope and Limitations

The declaration has rational times and demands, and uses the sampled comparator. A comparator moving within a cell can have a different usage integral from its sampled value. The constants are large. The source policy replays history, so incremental running-time claims are outside this package.

## Verify

From the repository root:

```sh
python3 tools/verify.py deterministic-nonclairvoyant-vector-bin-packing-linear-ratio
```

## Citation

```bibtex
@misc{scidis-deterministic-nonclairvoyant-vector-bin-packing-linear-ratio-2026,
  author = {{scidis}},
  title = {An additive competitive ratio for nonclairvoyant dynamic vector bin packing},
  year = {2026},
  url = {https://scidis.org/d/deterministic-nonclairvoyant-vector-bin-packing-linear-ratio/}
}
```
