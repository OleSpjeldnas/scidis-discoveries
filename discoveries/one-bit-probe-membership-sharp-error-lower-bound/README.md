# Sharp Error Dependence for One-Bit-Probe Set Membership

Data Structures · Computational Complexity · Formal Verification · Research Result · 2026-12-24 · v1.0.1

> Any static structure that stores each set of at most $r$ items from an $n$-item universe in $m$ bits, and answers membership with one randomized bit probe and two-sided error $\varepsilon$, needs $m \ge 2^{-40}\min\{n,\ r\min\{r,\ln(n/r)\}/\varepsilon^2\}$ (machine-checked in Lean 4 for $r \ge 16$, $n \ge 64r$, $0<\varepsilon\le 1/4$).

## Why this matters

Buhrman, Miltersen, Radhakrishnan and Venkatesh (2002) showed that one random bit probe suffices for approximate membership in $O(r\log n/\varepsilon^2)$ bits. They asked whether this is best possible, and proved a lower bound of $\Omega(r\log n/(\varepsilon\log(1/\varepsilon)))$. The gap in the error dependence was about $\log(1/\varepsilon)/\varepsilon$. The new bound has the same $\varepsilon^{-2}$ growth as their construction, so for a wide range of set sizes that construction is optimal up to constants.

## Main results

| Claim ID | Statement | Evidence | Verification |
| :--- | :--- | :--- | :--- |
| `T1` | $m \ge 2^{-40}\min\{n, r\min\{r,\ln(n/r)\}/\varepsilon^2\}$ for $r\ge16$, $n\ge64r$, $0<\varepsilon\le1/4$ | `lean-formalized` | Lean 4 (axiom-audited) |
| `T2` | Optimal space is $\Theta_b(\min\{n, r\log n/\varepsilon^2\})$ when $\ln n\le r\le n^{1-b}$ and $n$ is large | `analytical-proof` | `MANUAL REVIEW` |

## How it works

Each item becomes a row of probabilities over the possible probes and answers. Averaging over random stored sets shows that, on any small group of rows, the weight outside the heaviest entry in each column is at most $4\varepsilon$ per row.

Next, fix one item and grow a set of competing items one at a time. Every new competitor that outranks the item in a column adds to its "damage". An exponentially weighted flow over these insertions shows that, if $m$ is too small, random competing sets heavily damage many items at once. The small-group bound forbids that. The full argument is in [paper.md](paper.md).

## Scope and limitations

- **Where it is tight:** the bounds match only for $\ln n \le r \le n^{1-b}$ with fixed $b>0$. When $r$ is much smaller than $\ln(n/r)$, `T1` gives $r^2/\varepsilon^2$, and optimality is open. Sets with $r<16$ are not covered.
- **Constant:** $2^{-40}$ is very loose, so the bound can be below one bit at moderate sizes.
- **Model:** the stored string is a deterministic function of the set, and each query reads at most one bit. Randomized storage and multiple probes are not treated.
- **Imported upper bound:** `T2` relies on the published 2002 construction, which is not formalized here.

## Verify this result

```bash
python3 tools/verify.py one-bit-probe-membership-sharp-error-lower-bound --publish
```

See [verification/README.md](verification/README.md).

## Read further

- [paper.md](paper.md) · [discovery.yaml](discovery.yaml) · [verification/README.md](verification/README.md)

## Citation, provenance, and history

Developed via AI-assisted research and formalization (`review_status: internally-reviewed`: automated Lean checks and blinded internal refereeing; no external reproduction or peer review performed). Manuscript: [CC-BY-4.0](https://creativecommons.org/licenses/by/4.0/); verification code: MIT.

```bibtex
@misc{scidis_one_bit_probe_membership_sharp_error_2026,
  title  = {Sharp Error Dependence for One-Bit-Probe Set Membership},
  author = {scidis},
  year   = {2026},
  month  = {12},
  note   = {scidis Discoveries, version 1.0.1, published 2026-12-24}
}
```

See [HISTORY.md](../../HISTORY.md) and `status` in [discovery.yaml](discovery.yaml).
