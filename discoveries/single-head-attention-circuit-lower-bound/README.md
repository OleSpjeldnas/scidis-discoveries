# Exact Single-Head Rectangular Softmax Attention Matches the Matrix-Multiplication Circuit Exponent

Theoretical Computer Science · Circuit Complexity · Formal Verification · Research Result · 2026-12-17 · v1.0.0

> For fixed $a \in (0, 1)$ and $\varepsilon > 0$, any everywhere-defined real straight-line circuit over $\{+, -, \times, /, \exp, \ln\}$ with arbitrary real constants computing exact single-head attention $X + \operatorname{softmax}_{\mathrm{row}}((XQ)(XK)^\top)(XV)$ at width $m = \lceil N^a \rceil$ requires at least $N^{\omega_{\mathbb{R}}(1, a, 1) - \varepsilon}$ gates for large $N$. This closes the single-head gap of Saha, Xu, Ye, and Yu (STOC 2026) and is machine-checked in Lean 4.

## Why this matters

Evaluating single-head attention at width $m = \lceil N^a \rceil$ ($a \in (0, 1)$) via fast rectangular matrix multiplication takes $N^{\omega_{\mathbb{R}}(1, a, 1) + o(1)}$ gates. Saha, Xu, Ye, and Yu (STOC 2026, arXiv:2603.11332, §6) proved only $N^{\omega_{\mathbb{R}}(1, a, a) - o(1)}$ and noted no single-head reduction from $N \times m \times N$ matrix multiplication was known. Our analysis shows Baur–Strassen Jacobian extraction stalls when total input/output entries are $O(N^{1+a}) \ll N^2$. We resolve this gap for all $a \in (0, 1)$.

## Main results

| Claim ID | Statement | Evidence | Verification |
| :--- | :--- | :--- | :--- |
| `T1` | Size bound $s \ge N^{\omega_{\mathbb{R}}(1, a, 1) - \varepsilon}$ for $N \ge N_0(a, \varepsilon)$ | `lean-formalized` | Lean 4 (axiom-audited) |
| `T2` | Half-block rank $R_{\mathbb{R}}(\langle \lfloor N/2 \rfloor, \lfloor (m-1)/2 \rfloor, \lfloor N/2 \rfloor \rangle) \le 2s$ | `lean-formalized` | Lean 4 (axiom-audited) |
| `T3` | Log-derivative structure theorem over $\exp$/$\ln$ towers | `lean-formalized` | Lean 4 (axiom-audited) |

## How it works

1. **Probe embedding:** Embed $A, B \in \mathbb{R}^{N' \times m'}$ ($N' = \lfloor N/2 \rfloor$, $m' = \lfloor (m-1)/2 \rfloor$) and probes $(c, v)$ into $(X, Q, K, V)$ so output $(i, 2m')$ equals $v \sum_j p_{ij}(A, B) c_j$. Applying $\partial_{c_j}\partial_v$ at $(c,v)=(0,0)$ with reference mass $N - N' \ge 2$ recovers $\exp((AB^\top)_{i,j})$ in the specialized gate field (`T2`).
2. **Differential-algebraic extraction:** A formalized No-Poles Lemma and trace–norm descent across an algebraically closed $\exp$/$\ln$ tower (`T3`) force each $(AB^\top)_{i,j}$ into $\mathbb{R} + \operatorname{span}_{\mathbb{R}}$ of specialized gate inputs and $\ln$-outputs.
3. **Taylor rank and tensor powering:** $(1,1)$-Taylor parts bound half-block rank by $2s$; $3 \times 3 \times 3$ block splitting and tensor powering give $N^{\omega_{\mathbb{R}}(1, a, 1)} \le R_{\mathbb{R}}(\langle N, m, N \rangle) \le 54s$ for $N \ge \max(4, \lceil 5^{1/a} \rceil)$, proving `T1` ([paper.md](paper.md)).

## Scope and limitations

- **Reduction only:** Relates attention size to $\omega_{\mathbb{R}}(1, a, 1)$; proves no explicit exponent above $2$.
- **Model scope:** $(Q, K, V)$ are circuit inputs, computation must be exact and everywhere defined (`DefinedEverywhere`) over $\{+, -, \times, /, \exp, \ln\}$, and multi-head scaling stays open. Approximate or non-analytic gates ($\max$, ReLU) are excluded.
- **Non-vacuity and novelty:** Non-vacuity via the $O(N^2 m)$ softmax circuit is argued by hand, not formalized in Lean; Taylor/tensor steps are classical while the $\exp$/$\ln$ differential-algebraic step is new.

## Verify this result

```bash
python3 tools/verify.py single-head-attention-circuit-lower-bound --publish
```

See [verification/README.md](verification/README.md) for direct `lake` commands.

## Read further

- [paper.md](paper.md) · [discovery.yaml](discovery.yaml) · [verification/README.md](verification/README.md)

## Citation, provenance, and history

Developed via AI-assisted research and formalization (`review_status: internally-reviewed`: automated Lean checks and blinded internal refereeing; no external reproduction or peer review performed). Text: [CC-BY-4.0](https://creativecommons.org/licenses/by/4.0/); verification code: MIT.

```bibtex
@misc{exoweight_single_head_attention_circuit_lower_bound_2026,
  title  = {Exact Single-Head Rectangular Softmax Attention Matches the Matrix-Multiplication Circuit Exponent},
  author = {Exoweight},
  year   = {2026},
  month  = {12},
  note   = {Exoweight Discoveries, version 1.0.0, published 2026-12-17}
}
```

See [HISTORY.md](../../HISTORY.md) and `status` in [discovery.yaml](discovery.yaml).
