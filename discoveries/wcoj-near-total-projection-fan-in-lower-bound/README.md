# Near-Total Projection Fan-In for Full Joins Under Local Degree Caps

Suppose a database engine can join several tables and discard columns in one operation. It pays only for distinct rows that survive the projection. How many tables must it be able to combine at once to keep total work proportional to input size plus the largest possible legal answer?

For every $m\ge12$, we construct a connected query on $m$ four-column tables where a limit of $m-10$ operands is too low. Any two tables share at most two columns. The only constraints bound how many ways a partial row can be extended within a single table.

For arbitrarily large integers $d$, one input of $md^3$ rows forces every plan in the model to pay at least $d^4/16$. Even the largest answer across **all** legal inputs has at most $d^{43/11}$ rows. For each fixed query, the ratio of required work to the target budget therefore grows at least as a constant times $d^{1/11}$.

## Why the path matters

Eight tables form a core. The remaining tables transmit a dependency along a path. With the whole path present, that dependency gives keys that make an entropy bound possible. Remove any link and a much larger collection of partial assignments becomes available.

A projection can use derived tables repeatedly. The proof tracks the original column types that each table retains. Even after accounting for a constraint on the returned columns, a projection leaves at least one link available to cut. The same input works whichever link is chosen. A separate counting argument covers searches that choose their next column independently at each prefix.

## Claims and evidence

| Claim | Evidence |
| --- | --- |
| [T1](paper.md#t1) Work lower bound and output upper bound | Analytical proof for the entire family |
| [C1](paper.md#c1) Core ranks, eight cuts, key closures and entropy identity | Exact Python computation |

## Scope and Limitations

**The result applies only to the specified explicit operators and cost model.** Planning and indexes are free. The model allows exhaustive prefix joins of unlimited fan-in and excludes lookahead, value partitions, constants, subtraction and implicit representations. The unrestricted question of Deeds and Merkl remains open. The exact threshold also remains open between $m-9$ and $m$ under the ideal projection charge.

## Verification

From the repository root run

```sh
python3 tools/verify.py wcoj-near-total-projection-fan-in-lower-bound
```

The [verification guide](verification/README.md) explains how to inspect the finite checks alongside the internally reviewed proof.

## Citation

```bibtex
@misc{wcojProjection2026,
  title = {Near-Total Projection Fan-In for Full Joins Under Local Degree Caps},
  year = {2026},
  date = {2026-12-26},
  note = {Discovery package version 1.0.0}
}
```
