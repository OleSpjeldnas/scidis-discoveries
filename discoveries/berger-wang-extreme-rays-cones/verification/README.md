# Verification

All three headline claims (`C1`, `C2`, `C3`) are universal mathematical theorems proved analytically in [../paper.md](../paper.md) (Sections 4.1–4.3). No Lean/formal kernel proof is included in this package.

## Supplementary Finite Checks

Run:

```bash
python3 -I verification/verify_berger_wang.py
```

Expected output:

```text
ALL FINITE CHECKS PASSED
```

What this script checks (Python standard library only, deterministic):

1. Branch interval containment, $|E'(t)| < 2$ on $[0, 3/4]$, branch gap $> 1/4$, and $4h^2 \le h$ for C1.
2. Exhaustive symbolic periodic exclusion: every binary string of period $\le 12$ has a rotation in $\mathcal{Z}$.
3. Chunk string $s = C_1 C_2 \cdots$ ($C_k = 0^{\nu_2(k)} 1$): exact witness occurrence within $N_r = (r+1)(2^{r+1}+1)$ for starting positions $1 \le j \le 2000$, prefix bound $\sum_{j=2}^{n+1} r_j \le 2(n+1)$ for $1 \le n \le 20000$, and exact inequalities $N_r \le 2^{2r+2}$, $a \ge 1/(64 N_r)$, and $6 + \log_2 N_r \le 8 + 2r$ for $0 \le r \le 100$.
4. Order-preservation algebra for C1 across 5,000 deterministic pseudo-random comparable pairs in $L_3$ (evaluating $u$ on a 3-point reference subset of $F$ rather than all of $F$), plus the $hV(p)$-deletion check on $(1,0) \le_K (2, e_1/2)$ (normalized $p' = e_1/4$): distinct output extreme rays $P_i(0) \ne P_i(e_1/4)$ at $h = 2^{-40}$, and the explicit cone-order violation $|2a'P_i(e_1/4) - aP_i(0)| > 2a' - a$ for $\tilde{f}_i(T(1,p)) = Ta(p)(1,P_i(p))$ at $h = 1/16$ (using the 3-point surrogate $u_{\mathrm{ref}}$ to avoid float64 cancellation; analytically $u(p) \ge V(p)/4 > 0$ for $|p| < 1$).
5. Monotonic decrease and explicit domination ($2^{-r}\log(1 + \frac{\log 2}{4}(6 + 2(2^{2r+2}-1))) \le (2\log 2)(1+r)2^{-r}$) of the series bound on $-\log J$ for $h = 2^{-k}, c = k^{-2}$ at $k = 4, 10, 40, 200$ ($0 \le r < 200$).
6. (C2, supplementary only) Selector identities $1 - \psi(1-v) = \psi(v)$, $0 \le \psi(v) \le 3v$, and inequality (1) $S_n(x)|p_n(y) - p_n(x)| \le 9(H_n(y) - H_n(x))$ across a dense grid of $0 \le u_1 \le u_2, 0 \le v_1 \le v_2$.
7. (C2, supplementary only) Distinctness and unit-circle extremality of a 51-point sample from the countably infinite extreme-ray cone $\operatorname{cone}(\{(1,1,0)\} \cup \{(1,\cos(1/n),\sin(1/n)) : n \ge 1\}) \subseteq \mathbb{R}^3$.

Items 6–7 do not test Lemmas 1–2 or the Part B maps. These finite checks are supplementary and do not replace independent verification of the analytical proofs in `paper.md`.
