# A Square-Root Lower Bound for Eliminating Migration under Restricted Assignment

How many copies of each machine does a scheduler need if jobs can pause but must always resume on the same physical machine? Even when every job has just two eligible machines, the answer can grow as the square root of the machine count.

For any integer $k\ge 2$, take $m=k^2+1$ unit-speed machines. In the constructed instance every job can meet its deadline by running in two pieces, one on each eligible machine. One copy of each original handles the entire workload. Forbid migration and the minimum uniform copy count becomes exactly $k$. At that multiplicity each job can even run continuously from release.

This answers the logarithmic sufficiency question of Megow and Zondervan in the negative. A bound depending only logarithmically on the number of machines fails even for an offline scheduler that knows every release, deadline and processing requirement in advance.

## Why preemption cannot help enough

A job's slack is the time it can afford to leave unused inside its window. If two windows overlap for longer than the sum of their slacks, the jobs cannot share a copy. Splitting the work into smaller pieces preserves this conflict.

The construction nests groups of jobs. Each group shares one machine and offers each job a different alternative. With too few copies, at least one job must take its alternative. Following that job into its own nested group forces another choice. The window lengths ensure that all jobs selected along this path need distinct physical copies from the same limited pool.

## Claims and evidence

| Claim | Result | Evidence |
|---|---|---|
| [T1](paper.md#t1) | Exact optimum on $k^2+1$ machines | Lean proof of both schedules and the lower bound |
| [T2](paper.md#t2) | No universal logarithmic guarantee | Lean proof by growth comparison |
| [C1](paper.md#c1) | Square-root lower bound for every $m\ge5$ | Analytical padding argument |

## Scope and Limitations

**The copy budget is uniform and the job count grows very rapidly.** The construction leaves a gap to the linear upper bound and gives no improved lower bound in terms of job count. It does not determine total cost with unequal copy budgets, the effect of faster machines or a throughput ratio. The exact optimum concerns this family alone.

## Verification

Run the following from the repository root. The [verification guide](verification/README.md) explains which statements to inspect and how to check the padding step by hand.

```sh
python3 tools/verify.py migration-elimination-restricted-assignment-sqrt-m-copies
```

## Citation

```bibtex
@misc{scidisMigrationCopies2026,
  author = {{Scidis}},
  title = {A Square-Root Lower Bound for Eliminating Migration under Restricted Assignment},
  year = {2026},
  date = {2026-12-26},
  note = {Discovery package, version 1.0.0}
}
```
