# Bit-Vector Reachability for Floating-Point Neural Networks Is NEXPTIME-Complete for Effective Arithmetic

Computational Complexity · Neural Network Verification · Formal Verification · Research Result · 2026-12-25 · v1.0.0

> Deciding whether a ReLU network evaluated in floating point, with binary-encoded widths, maps an input meeting one bit-vector specification to an output meeting another is NEXPTIME-hard. With a cited upper bound it is NEXPTIME-complete when the arithmetic, exponent encoding and summation orders are effective. The reductions are machine-checked in Lean 4.

## Why this matters

Alsmann, Lange and Sälzer (arXiv:2605.29537) placed this problem, $\mathrm{REACH}(\mathcal F,\mathrm{BV})$, in NEXPTIME; the best lower bound was PSPACE-hardness from Henzinger, Lechner and Žikelić. They traced the gap to mantissa alignment in floating-point addition and asked whether alignment yields a matching lower bound. It does. So unless PSPACE = NEXPTIME, general floating point is not in PSPACE, unlike fixed point and constant exponent width, which are PSPACE-complete.

## Main results

| Claim ID | Statement | Evidence | Verification |
| :--- | :--- | :--- | :--- |
| `T1` | Tiling reduction: LSB-first literals, biased exponent codecs | `lean-formalized` | Lean 4 (axiom-audited) |
| `T2` | LSB-first literals, every unsigned-extended codec | `lean-formalized` | Lean 4 (axiom-audited) |
| `T3` | MSB-first literals, biased codecs | `lean-formalized` | Lean 4 (axiom-audited) |
| `T4` | MSB-first literals, every unsigned-extended codec | `lean-formalized` | Lean 4 (axiom-audited) |
| `T5` | Polynomial size and literal bounds | `lean-formalized` | Lean 4 (axiom-audited) |
| `T6` | NEXPTIME-hardness for every covered language | `analytical-proof` | `MANUAL REVIEW` |
| `T7` | NEXPTIME-completeness for effective languages | `analytical-proof` | `MANUAL REVIEW` |
| `N1` | A non-effective codec family makes the problem undecidable | `analytical-proof` | `MANUAL REVIEW` |

`T1`–`T4` hold for every arithmetic exact on representable results and every summation order.

## How it works

Adding $2^{d+1}$ to $2(1+k/2^p)$ is exact exactly when the last $d$ mantissa bits vanish, and then it shifts the mantissa by $d$ places. The output formula forces these zeros, so rounding never matters. A $2^n\times2^n$ grid of tiles is laid out along the mantissa, and bitwise constraints between an input and its shift by $1$ or $2^n$ check the tiling rules. For MSB-first literals, which cannot address exponent bits, exact neurons build all masks, including forced powers $2^{2^k}$.

## Scope and limitations

- **Completeness holds only for effective arithmetic and codecs**, with summation orders computable from the instance. Hardness holds for all admissible choices; `N1` shows the codec restriction is necessary.
- **Outside the kernel:** polynomial running time, hardness of the tiling source (cited for a related variant; ours is only sketched) and NEXPTIME membership (the source paper's Proposition 14, cited).
- **Model binding** (literal bit order, zero, exponent range, word length) is a written argument.
- IEEE-754 special values are excluded; exponent width grows with the input.
- No Lean nonvacuity witness (the interfaces are inhabited).
- One internal reviewer saw a truncated packet (paper, Section 5).

## Verify this result

```bash
python3 tools/verify.py quantized-fnn-floating-point-bv-reach-nexptime-complete --publish
```

See [verification/README.md](verification/README.md).

## Read further

- [paper.md](paper.md) · [discovery.yaml](discovery.yaml) · [verification/README.md](verification/README.md)

## Citation, provenance, and history

Developed via AI-assisted research and formalization (`review_status: internally-reviewed`: automated Lean checks and blinded internal review by AI models from two model families; no external reproduction or peer review). Manuscript: [CC-BY-4.0](https://creativecommons.org/licenses/by/4.0/); verification code: MIT.

```bibtex
@misc{scidis_quantized_fnn_float_bv_reach_nexptime_2026,
  title  = {Bit-Vector Reachability for Floating-Point Neural Networks Is NEXPTIME-Complete for Effective Arithmetic},
  author = {scidis},
  year   = {2026},
  month  = {12},
  note   = {scidis Discoveries, version 1.0.0, published 2026-12-25}
}
```

See [HISTORY.md](../../HISTORY.md) and `status` in [discovery.yaml](discovery.yaml).
