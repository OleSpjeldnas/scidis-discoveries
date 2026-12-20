# Polylogarithmic-Degree Asymptotically GME Isotropic Quantum Networks via Chains of Cliques

An explicit chain of cliques $K_m$ joined by complete bipartite $K_{m,m}$ links yields a connected graph sequence $G_n = G(n+2, m(n+2))$ whose isotropic two-qudit network state $\sigma_d(G_n, p)$ is genuinely multipartite entangled (GME) in every local dimension $d \ge 2$ and for every visibility $p \ge 3/\sqrt{10}$. The self-contained construction achieves maximum degree $\delta_{\max}(G_n) = O((\log |G_n|)^{\log_2 5})$ and is formalized in Lean 4. Replacing the concatenated five-qubit distillation code with the published hashing bound of Lledó, Palazuelos, and de Vicente gives $\delta_{\max}(G_n) = O(\log |G_n|)$, matching their $o(\log N) \Rightarrow \mathrm{ABS}$ theorem up to constants.

## Why It Matters

In noisy quantum networks where every edge carries an isotropic state $\rho(p, d)$, Lledó, Palazuelos, and de Vicente (*Quantum* **9**, 2025; arXiv:2411.12548) showed that maximum degree $o(\log N)$ forces asymptotic biseparability (ABS), while constructing asymptotically GME (AGME) families only at fractional-power degree $O(N^\alpha)$. This result resolves the polylogarithmic regime in between by exhibiting a family below every fractional power and establishing $\Theta(\log N)$ as the degree threshold via the published hashing bound.

## Evidence

| Claim | Statement | Method |
| --- | --- | --- |
| **T1** | Explicit chain of cliques $G_n = G(n+2, m(n+2))$ is connected, $|G_n| \to \infty$, satisfies $\delta_{\max}(G_n) \le 15 \max(128, 4\log_{4/3}|G_n|)^{\log_2 5} + 5$, and $\sigma_d(G_n, p)$ is GME for all $d \ge 2$, $p \ge 3/\sqrt{10}$, $n \ge 1$. | `lean-formalized` (`NoisyGmeThm1.theorem_1`) |
| **T2** | $\delta_{\max}(G_n) = 3m(n+2) - 1$ for all $n \ge 1$ and $\delta_{\max}(G_n) = O((\log |G_n|)^{\log_2 5})$. | `lean-formalized` (`NoisyGmeThm1.degree_bigO`) |
| **T3** | With the published trace-preserving LOCC distillation bound of arXiv:2411.12548 Eqs. (36)–(37), the same family achieves $\delta_{\max} = O(\log N)$, making $\Theta(\log N)$ the AGME degree threshold. | `analytical-proof` |
| **C1** | Exact $\mathbb{Q}(i)$ and $\mathbb{F}_2$ checks of witness counting, channel identities, all 1,024 five-qubit Paulis, relay edge-disjointness on small graphs, and parameter rules. | `exact-computation` (`verification/check_finite.py`) |

## Scope and Limitations

- **Single family and large constants:** This gives one explicit family; it does not characterize which polylogarithmic-degree sequences are AGME or determine the threshold visibility. Constants are large: the smallest graphs already have $m(3) = 3127$.
- **Theorem T3 relies on a cited external bound:** Only the self-contained $O((\log N)^{\log_2 5})$ theorems (**T1**, **T2**) are Lean-formalized. The $O(\log N)$ theorem (**T3**) uses the published distillation bound of arXiv:2411.12548 Eqs. (36)–(37), cited and not re-derived or machine-checked here.
- **Standard ingredients:** The witness, teleportation/swapping, concatenated `[[5,1,3]]` code, and hashing bound are standard; the contribution is the clique-chain topology paired with hop-wise distill-then-swap certification, avoiding the cut-union bound of earlier unbounded-diameter constructions.
- **Review provenance:** Verification consists of automated Lean 4 compilation and axiom checks (only `propext`, `Classical.choice`, and `Quot.sound`), exact-arithmetic Python checks, and documented internal cross-family model reviews. No external peer review or human mathematical review has been performed.

## Verify

```bash
python3 tools/verify.py noisy-network-gme-clique-chain-polylog-degree-agme --publish
```

## Citation

```bibtex
@misc{scidis2026_noisy_network_gme_clique_chain,
  title  = {Polylogarithmic-Degree Asymptotically GME Isotropic Quantum Networks via Chains of Cliques},
  author = {{scidis}},
  year   = {2026},
  month  = dec,
  note   = {Published 2026-12-20, scidis-discoveries v1.0.0}
}
```
