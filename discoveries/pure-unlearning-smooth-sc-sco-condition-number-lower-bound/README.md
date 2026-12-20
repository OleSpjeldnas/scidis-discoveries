# A polynomial condition-number lower bound for pure ε-unlearning in smooth strongly convex SCO

Machine Learning · Optimization · Machine Unlearning · Research Result · 2026-12-20 · v1.0.0

> Under Assumption 1 and Definitions 1–2 of Regehr, Kamath, and Lowy (arXiv:2606.01527), an explicit Huber-curved smooth strongly convex loss family with exact condition number κ forces every pure ε-unlearner to suffer expected excess unlearning risk at least c₀ κ^{d/(d+2)} (L²/μ) B(n, m, d, ε) with absolute constant c₀ = 11/1,342,177,280,000 uniform in d (yielding κ^{1/3} at d = 1).

## Why this matters

Regehr, Kamath, and Lowy (arXiv:2606.01527) prove an O(κ(L²/μ)B) upper bound for pure ε-unlearning in smooth strongly convex stochastic convex optimization (SCO), where B(n, m, d, ε) = 1/n + (m/n)² e^{−2ε/(d+2)}, against a κ-free Ω((L²/μ)B) lower bound derived from mean estimation (κ = 1). They leave open whether the condition-number factor κ can be removed. This result shows it cannot: unlearning smooth strongly convex SCO is polynomially harder in κ than mean estimation.

## Main results

| Claim ID | Statement | Evidence | Verification |
| :--- | :--- | :--- | :--- |
| `T1` | In every dimension d ≥ 1, for κ ≥ 21, K' = (κ−1)/10, ε = (d+1)ln K', even n ≥ 4K'², and m = n/2, every pure ε-unlearner has excess risk α ≥ c₂η²L²/(μK') ≥ c₀κ^{d/(d+2)}(L²/μ)B with exact κ = β/μ. | `analytical-proof` | `MANUAL REVIEW` |
| `T2` | Setting d = 1 yields exponent γ = 1/3 for every κ₀ ≥ 1 via κ = max(κ₀, 21), ε = 2 ln K', least even n ≥ 4K'², and m = n/2. | `analytical-proof` | `MANUAL REVIEW` |
| `C1` | Exact-rational checker runs 361,800 finite and arithmetic assertions (including an exhaustive request-rule census for even n ≤ 12) and rejects all 14 negative controls. | `exact-computation` | `PASS` |

## Scope and limitations

- **Definition 2 dependency:** The proof critically uses the N = n − m empty-request clause in Definition 2's worst case over N ∈ [n−m, n]. If Definition 2 is restricted to N = n only, the transfer incurs e^{2ε} and the polynomial κ gain disappears.
- **Existential regime:** The hard instances fix m = n/2 and ε = (d+1)ln((κ−1)/10), tying ε to κ. The theorem does not establish lower bounds for arbitrary (m/n, ε) regimes or decide whether the full factor κ is necessary.
- **Verification scope:** In this package, `T1` and `T2` rest on a written analytical proof; `verification/verify.py` checks only finite and arithmetic content (361,800 exact-rational assertions in d = 1, 2 and parameter grids).
- **Constant and source fidelity:** The absolute constant c₀ ≈ 8.2 × 10⁻¹² is unoptimized. Source fidelity to arXiv:2606.01527 relies on transcribed definitions of Assumption 1 and Definitions 1–2. Proof techniques (volumetric packing, single-step group-privacy-style transfer, Huber penalties) are standard.

## Verify this result

```bash
python3 tools/verify.py pure-unlearning-smooth-sc-sco-condition-number-lower-bound
```

## Read further

- Full proof and discussion: [paper.md](paper.md)
- Claim metadata: [discovery.yaml](discovery.yaml)
- Verification details: [verification/README.md](verification/README.md)

## Citation, provenance, and history

This discovery was developed with AI-assisted research, checked by two blind internal reviews without blocking defects, and verified computationally as declared in [discovery.yaml](discovery.yaml). No external peer review has been performed. Text is released under [CC-BY-4.0](https://creativecommons.org/licenses/by/4.0/) and verification code under the repository MIT license.

```bibtex
@misc{scidis_pure_unlearning_smooth_sc_sco_condition_number_lower_bound_2026,
  title  = {A polynomial condition-number lower bound for pure ε-unlearning in smooth strongly convex SCO},
  author = {scidis},
  year   = {2026},
  month  = {12},
  note   = {scidis Discoveries, version 1.0.0, published 2026-12-20}
}
```

For version history, see [HISTORY.md](../../HISTORY.md) and `status` in [discovery.yaml](discovery.yaml).
