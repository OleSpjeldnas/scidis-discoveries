# Verification

Verification instructions and check inventory for `relu-2layer-multioutput-surjectivity-pi2p-complete`.

## Run

Run the uniform verifier from the repository root:

```bash
python3 tools/verify.py relu-2layer-multioutput-surjectivity-pi2p-complete --publish
```

To run the standalone scripts directly from `discoveries/relu-2layer-multioutput-surjectivity-pi2p-complete/`:

```bash
python3 verification/verify_lemma_g.py
python3 verification/verify_p2_counterexample.py
python3 verification/verify_e2e.py
```

## Requirements

- Python 3.10+ (standard library only: `fractions`, `functools`, `itertools`, `random`)
- `PyYAML` (for the repository wrapper `tools/verify.py`)

No external solvers, floating-point approximations, or proof-assistant toolchains are required to run these scripts.

## What is checked

| Claim ID | Method | Target / Command | Expected Outcome |
| :--- | :--- | :--- | :--- |
| `T1` | `analytical-proof` | `../paper.md` §§3–4 | Written proof (relies on `C1` and cited theorems) |
| `T2` | `analytical-proof` | `../paper.md` §4.4 | Written proof |
| `C1` | `exact-computation` | `python3 verification/verify_lemma_g.py` | `PASS` (`w0=53/10`, `at_c=17/5`, `unbounded=False`, `grows=False`, `LEMMA_G_HOLDS`) |
| `C2` | `exact-computation` | `python3 verification/verify_p2_counterexample.py` | `PASS` (`n6` and `n5` both `f0_surjective=True`, 4 missed points, `P2_COUNTEREXAMPLE_VERIFIED`) |
| `C3` | `exact-computation` | `python3 verification/verify_e2e.py` | `PASS` (`Min=51`, `Max=124`, `Lambda=73`, `kappa=1455/106`, `true_exact_preimages=60`, `E2E_CHECKS_PASSED`) |

## How to inspect the evidence

- **Lemma G (`verify_lemma_g.py`)**: Uses exact `fractions.Fraction` arithmetic over all $2^5 = 32$ activation patterns of the fixed 5-neuron gadget $N$. Inspect `critical_vertex_heights=9`, `refined_breakpoints=12`, and the exact open-gap check at `c = 17/5` (`(-52/5, -51/10)`) confirming both endpoints are covered.
- **Bias-removal counterexample (`verify_p2_counterexample.py`)**: Uses exact Fourier–Motzkin elimination over all $2^n$ activation patterns to verify both surjectivity of $f_0$ (all fan-ray directions plus one interior direction per open angular arc) and absence of $(-3, 1)$, $(-2, 0)$, $(-6, 5/2)$, and $(-1/2, 0)$ from the image of $f$.
- **End-to-end checks (`verify_e2e.py`)**: Verifies the exact pinned-spread parameters on the $k = l = 1$ formulas, an exact uncovered horizontal segment in the false fiber via Fourier–Motzkin over $(\xi_1, \xi_2, t)$, and exact rational preimages for 60 sampled $(s, y)$ targets in the true instance.

## Scope and limitations

- The automated checks verify `C1` (Lemma G), `C2` (the `m = 2` counterexample), and `C3` (small `k = l = 1` sanity checks).
- They do not machine-check the general analytical proofs of `T1` or `T2` in `../paper.md` (including Schrijver's LP complexity bound, Lemma S for general formulas, or the polynomial-time reduction).
- `C1` establishes finite horizontal width of $\Omega = \mathbb{R}^2 \setminus N(\mathbb{R}^2)$, not boundedness of $\Omega$ in all directions.
