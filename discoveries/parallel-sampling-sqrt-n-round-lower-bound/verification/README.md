# Verification Guide

This directory contains `identities.py`, a standalone Python 3 standard-library script performing exact rational and combinatorial checks of finite algebraic identities used in the analytical proofs in [../paper.md](../paper.md).

## Dependencies

- Python 3.8 or later (standard library only: `collections`, `fractions`, `itertools`, `math`, `random`).

## Command

Run from the discovery root directory:

```bash
python3 verification/identities.py
```

Expected stdout (single line):

```text
PASS: projection=394 sweep=92 graph=2800 inverse=81 constants=1 schur=1
```

## What is checked

1. `check_projection` (`394` projection classes): verifies the majority-split interpolating polynomial $p_z$, inclusion-exclusion recovery of $F(L)$, and double-sum cancellation isolating each projected monomial class on 80 randomized 9-bit Boolean systems with both near and far rows.
2. `check_sweep` (`92` final states): verifies marginal preservation of the common-refresh coupled Gibbs sweep on a 3-bit non-product $\rho$-smooth law, the exact kill probability $1 - (1-\rho)^2$ for a 2-pin row, and the face difference identity on surviving short rows.
3. `check_graph` (`2800` unique fragment splits): verifies uniqueness and length of the threshold split $F = A_0 \cup B$, the exact cancellation identity between completion expectations $N_j$ and clique weights $r_h/M$, and the missed-top-weight inequality $W(A_0) W_a 2^{t j^2} \le W_{a-j} W_{a+j}$.
4. `check_inverse` (`81` inverse-channel cases): verifies semigroup composition $\nu = K_b \tau$ with $\tau = K_{1/4}\xi$, exact inversion of $K_b$, and the pointwise inverse-image density bound $|(K_b^{-1} \nu_u)(x)| \le \theta^{-|T|} \tau(x)$ for $z \in \{1/2, 1/3, 1/100\}$.
5. `check_entropy_and_constants` (`1` check): verifies exact rational inequalities including $16^{16} < 2^8 \cdot 15^{15}$ (proving $H_2(1/16) < 1/2$), the union-bound and retained-mass factor bounds, and the Hamming separation margins.
6. `check_schur_complement` (`1` check): verifies exact factorization of a $2\times 2$ Gaussian quadratic form into marginal and conditional Schur-complement terms.

## Scope and limitations

These finite checks test algebraic and combinatorial identities only. They do **not** prove the asymptotic tail bounds, concentration inequalities, Gaussian transcript couplings, or infinite-family theorems `T1`–`T4`. There is no Lean 4 formalization. Full validity rests on human review of the analytical proofs in [../paper.md](../paper.md).
