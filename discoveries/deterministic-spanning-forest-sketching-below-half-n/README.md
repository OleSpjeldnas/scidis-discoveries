# Deterministic Spanning-Forest Sketching Below $n/2$ Bits per Vertex

No: deterministic spanning-forest sketches do **not** require $n/2 - o(n)$ bits per vertex. An explicit 4-vertex sketch with alphabet product $7 \cdot 2 \cdot 2 \cdot 2 = 56 < 64 = 2^{\binom{4}{2}}$, composed edge-disjointly over an explicit transversal design $\mathrm{TD}(4, q)$ ($\gcd(q, 6) = 1$), gives

$$C_{\mathrm{sf}}(n) \le 0.489\,n < \left(\frac{1}{2} - \frac{1}{100}\right) n \qquad \text{for every } n \ge 12700.$$

This refutes the leading-order optimality of the naive $\lfloor n/2 \rfloor$-bit protocol asked about by Holm, King, Thorup, Zamir, and Zwick (FOCS 2019, [arXiv:1909.11147](https://arxiv.org/abs/1909.11147) §1.4) and restated as open by Holm and Lolck (2026, [arXiv:2611.32155](https://arxiv.org/abs/2611.32155) §1).

## Core Construction

On $K_4$ with vertices $\{0, 1, 2, 3\}$:
- Vertex $0$ sends $N(0)$, except $\{2, 3\}$ and $\{1, 2, 3\}$ share one symbol ($7$ symbols).
- Vertex $1$ sends $|N(1)| \bmod 2$ ($2$ symbols).
- Vertex $2$ sends $[1 \in N(2)] \oplus ([0 \notin N(2)] \wedge [3 \in N(2)])$ ($2$ symbols).
- Vertex $3$ sends $[1 \in N(3)]$ if $0 \in N(3)$, and $[2 \in N(3)]$ otherwise ($2$ symbols).

The referee recovers all 6 edges exactly unless vertex $0$ sends the shared symbol, in which case edges $02$ and $03$ are known to be present and only the redundant edge $23$ is ambiguous. Partitioning the cross-group edges of $K_{4q}$ into $\mathrm{TD}(4, q)$ blocks (rotating the $7$-symbol role across groups) and covering each group $K_q$ with a naive circulant orientation yields a deterministic spanning-forest sketch with worst-case message length $\le 0.489\,n$ bits for all $n \ge 12700$.

*(Remark: replacing $\mathrm{TD}(4, q)$ with Steiner systems $S(2, 4, v)$ gives $((3 + \log_2 7)/12)n + O(1) \approx 0.48395\,n + O(1)$; this is noted as a remark in [paper.md](paper.md) and not part of the headline claims.)*

## Claims and Evidence

| Claim | Kind | Result | Verification |
|---|---|---|---|
| `T1` | Negative | $C_{\mathrm{sf}}(n) \le 0.489\,n$ for all $n \ge 12700$, refuting $n/2 - o(n)$ optimality | Analytical proof in [paper.md](paper.md#t1) + auxiliary checks |
| `C1` | Construction | Exhaustive 64-graph $K_4$ fiber check (product 56), $\mathrm{TD}(4,q)$ check, 120-graph simulation, exact rational tail & lengths on $[12700, 60000]$, negative control | Exact Python checker [verification/verify.py](verification/verify.py) |

## Verification

Run from this directory (Python 3.8+, standard library only):

```sh
python3 verification/verify.py
```

## Priority, Authorship, and Limits

- **Discovery date:** 2026-12-24 (merged 2026-12-24T23:42:36Z).
- **Authorship:** Produced during a SciDis autonomous research run; prepared for public release on 2027-01-01.
- **Originality status:** To our knowledge (external literature search checked 2027-01-01 covering arXiv:1909.11147, arXiv:2611.32155, and Robinson–Tan arXiv:2609.05795), no deterministic spanning-forest sketching protocol below $n/2 - o(n)$ bits per vertex was previously published. This is a dated provisional priority statement, not a claim of being first.
- **Limits:** Does not determine the true constant (still between the $\Omega(n^{1/3})$ lower bound of arXiv:2609.05795 and $\approx 0.4840\,n$), does not establish any linear lower bound, and does not resolve whether spanning-forest recovery is strictly harder than the $n/3 + 3\lg n$ component-recovery protocol of arXiv:2611.32155. There is no Lean formalization.
