# Sharp asymptotic capacity of projected third moments for heterogeneous cryo-EM

Mathematical Imaging · Inverse Problems · Invariant Theory · Research Result · 2026-12-25 · v1.0.0

> In the projected spherical-shell model of cryo-EM with $R$ labelled shells, the population second and third moments generically identify a mixture of $K$ structures when $K\le\rho_LR^2-20R^{5/3}$ or $R\ge20\lceil\sqrt K\rceil+3$, and cannot when $K>\rho_LR^2+8R$. Here $1/12\le\rho_L<1/4$ depends only on the bandlimit $L$, so the capacity is $\rho_LR^2(1+o(1))$, as conjectured by Bandeira et al. Analytical proofs, exact finite cross-checks.

## Why this matters

Cryo-EM samples often mix several conformations. How many structures can the third-order image moments separate? Bandeira et al. conjectured from small computations (their Conjecture B.1) that a dimension count answers this, roughly $K\le S^2/4$ when the numbers of shells $S$ and frequencies are both large. Later provable results treat a single volume, or unprojected data with shells linear in $K$. This result proves the conjectured count to leading order, uniformly in the bandlimit, and the conjecture's exact linear dimension formulas.

## Main results

| Claim | Statement | Evidence |
| :--- | :--- | :--- |
| `T1` | Generic identification up to permutation and $\mathrm{O}(3)$ per structure; $R\ge43\sqrt K$ suffices | `analytical-proof` |
| `N1` | For $K>\rho_LR^2+8R$, finite-list recovery fails, even with known weights | `analytical-proof` |
| `T2` | The threshold is $\rho_LR^2(1+o(1))$ uniformly in $L$, and $\rho_L\to1/4$ | `analytical-proof` |
| `T3` | Exact linear dimensions, including $R^3+R^2$ linear relations | `analytical-proof` |
| `T4` | Uniqueness against complex competitors (de-mixing) | `analytical-proof` |
| `T5` | The same bounds for unprojected moments, up to $\mathrm{SO}(3)$ | `analytical-proof` |
| `N2` | Four shells at $L=2$: the third moment alone is locally ambiguous | `analytical-proof` |
| `C1` | Exact census of the combinatorial inequalities | `exact-computation` |
| `C2` | Exact low-band Jacobian ranks modulo a prime | `exact-computation` |

## How it works

Scaling each angular degree by a power of a parameter degenerates the third moment into separate couplings between degrees, for which the linearized map of $K$ structures is shown to have full rank. A sparse bipartite placement gives the square-root bound; for the sharp bound, a secant-variety stationarity argument reduces rank to a combinatorial inequality on subsets of degrees. Three extra shells turn local rank into global uniqueness: any competitor is a linear image of the truth, and the moment identities force a permutation with orthogonal transformations. Proofs are in [paper.md](paper.md).

## Scope and limitations

- **Asymptotic only.** The sharp bound is nonvacuous only for $R>512{,}000$ shells ($R>1.38\times10^7$ at $L=2$ without the scalar band). At practical sizes only $R\ge20\lceil\sqrt K\rceil+3$ applies: at $R=50$ it allows $K\le4$, while dimension counting allows $222$. The exact finite threshold is open.
- **Identifiability only.** Noiseless population moments, generic tuples, non-constructive; no stability, sample complexity or algorithm.
- **Not machine-checked.** The theorems rest on the written proof; the computations are finite cross-checks.
- **Priority.** The internal priority screen covered the square-root form only.

## Verify this result

```bash
python3 tools/verify.py cryoem-heterogeneous-projected-cubic-capacity-sharp-threshold
```

See [verification/README.md](verification/README.md).

## Read further

- [paper.md](paper.md) · [discovery.yaml](discovery.yaml) · [verification/README.md](verification/README.md)

## Citation, provenance, and history

AI-assisted research (`review_status: internally-reviewed`): blinded internal proof review by AI models from two model families, and exact computations rerun for publication. No human or external peer review or reproduction. Manuscript: [CC-BY-4.0](https://creativecommons.org/licenses/by/4.0/); verification code: MIT.

```bibtex
@misc{scidis_cryoem_heterogeneous_cubic_capacity_2026,
  title  = {Sharp asymptotic capacity of projected third moments for heterogeneous cryo-EM},
  author = {scidis},
  year   = {2026},
  month  = {12},
  note   = {scidis Discoveries, version 1.0.0, published 2026-12-25}
}
```

See [HISTORY.md](../../HISTORY.md) and `status` in [discovery.yaml](discovery.yaml).
