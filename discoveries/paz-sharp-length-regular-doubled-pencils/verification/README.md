# Verification Scripts

This directory contains an exact-arithmetic Python regression script (`verify.py`, Python 3 stdlib only, zero external dependencies) that checks auxiliary arithmetic identities and illustrative generating regular doubled-spectrum pencil examples used in `paper.md`:

- **Integer frontier checks:** verifies $2(2n - 1)^2 - 9(n - 3)^2 > 0$ for $n \in \{34, 36, 38, 40, 42, 44\}$ (establishing that $D = n/2$ is the sole remaining degree in those even orders under `arXiv:2612.41381` Proposition 8.1 with $k = 2$).
- **Budget identities:** checks the induction cost budgets from Sections 4.6–4.8 of `paper.md` across valid parameter tuples.
- **Plücker width checks:** verifies $c + b = ma$ on concrete constant-rank homogeneous matrix pencils.
- **Illustrative regular doubled-spectrum pencils:** constructs the explicit symplectically self-adjoint generating pairs $(A, B)$ over $\mathbb{F}_{1000003}$ for $d \in \{17, \dots, 22\}$ ($n = 2d \in \{34, \dots, 44\}$) and verifies exact generation ranks and hub-difference invertibility.

Note: `verify.py` provides finite exact regression checks only; the universal claim `T1` is established by the analytical proof in `paper.md`.

## Usage

```bash
python3 verification/verify.py
```

Expected exit code: `0`.
