# How the norm budget determines sum-of-squares degree for weak rank

A matrix with only half as many columns as rows cannot have a right inverse. How hard is it to prove this using sums of squares? The answer depends on how much room the proof must allow for the entries of the two factors.

Take two distinct matrices $X,Y$ of size $n\times\lfloor n/2\rfloor$. Ask for $XY^T=I_n$ and impose a joint squared Frobenius norm budget $B$ by adding a scalar slack square $t^2$ to the sum of their squared norms. Write $D=B-2n$ for the excess budget.

For sufficiently large $n$, the minimum real refutation degree follows four regimes, up to absolute constant factors.

| Excess budget | Degree scale |
|---|---|
| $0<D\le\sqrt n$ | Constant |
| $\sqrt n\le D\le n$ | $D/\sqrt n$ |
| $n\le D\le n^2$ | $\sqrt D$ |
| $D\ge n^2$ | $n$ |

This locates the transition to linear degree. A quadratic excess suffices, and any excess growing strictly slower than quadratically gives sublinear degree. Even close to the lower endpoint, the choice of budget matters. An excess of $n^{3/4}$ forces degree of order $n^{1/4}$.

## Claims and evidence

| Claim | Evidence |
|---|---|
| [T1](paper.md#t1) gives the uniform tradeoff above. | Written lower bound and matching trace and determinant certificates, with finite arithmetic checks. |
| [T2](paper.md#t2) excludes degrees through $2\lfloor n/100\rfloor$ for $B=n^{28}$ and $n\ge200$. | Separate written proof using spare columns and derivative estimates. |

The uniform lower bound starts by averaging a proposed refutation over column rotations. This lets the proof work with formal orthogonal directions even though the matrices have too few columns to realize them. The shortage produces signed counts in squared tensor norms. Two evaluations per available row compensate for those counts. Tracking polynomial degree row by row then controls the cost of imposing the norm budget.

## Scope and limitations

**The result covers only the identity target at half rank.** It leaves the exact degree and the endpoint $B=2n$ open. The uniform lower constant is $10^{-16}$ and the threshold in dimension is unspecified. Both proofs require manual review. The finite tests cover selected identities and examples only.

## Verification

From the repository root run

```sh
python3 tools/verify.py normwrank-polynomial-radius-linear-sos-degree
```

See the [verification guide](verification/README.md) for details of the negative controls and instructions for inspecting the argument.

## Citation

```bibtex
@misc{normwrank2026,
  author = {{Scidis}},
  title = {How the norm budget determines sum-of-squares degree for weak rank},
  year = {2026},
  date = {2026-12-26}
}
```
