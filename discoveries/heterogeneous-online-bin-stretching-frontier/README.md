# Heterogeneous Online Bin Stretching Frontier

Pure-Std Lean 4.37.1 formalization and exact rational verification establishing three results for deterministic, irrevocable online bin stretching with arbitrary known positive capacities $(s_0,\dots,s_{m-1})$:

- **T1 (Uniform Upper Bound, $R^* \le 77/40 = 1.925$):** An explicit deterministic one-bit priority policy achieves $40 L_i \le 77 s_i$ for every original bin label $i$ at every prefix of every feasible positive stream (and under weaker fractional and finite price-test promises). This improves the published fixed-target factor **$2$** of Aspnes, Azar, Fiat, Plotkin, and Waarts (STOC 1993 / JACM 1997, Lemma 3.2) by $3/40$.
- **T2 (Uniform Lower Bound, $R_m \ge \rho \approx 1.41591846$ for all $m \ge 3$):** Letting $\rho$ be the unique root of $6x^3 + 8x^2 - 17x - 9 = 0$ on $[1,2]$, every deterministic policy faces a feasible stream of at most 6 positive jobs forcing ratio at least $\rho > \sqrt{2}$ on a fixed capacity vector $C_n = (3\rho^2+\rho-7, 1, \rho, 0.1, \dots, 0.1)$ ($m = 3 + n$). The same lower bound persists on the fixed $C_n$ even when exact job count $m+6$, exact total work $\sum C_n$, and $\mathrm{OPT}=1$ are announced up front. A compact three-machine integer instance $(89, 206, 292)$ forces at least $413/292 > \sqrt{2}$.
- **T3 (Equal-Pair Upper Bound, $(a,1,1) \le \sqrt{2}$ for all $a > 0$):** Every triple of capacities $(a, 1, 1)$ with $a > 0$ (including $a = 2/3$ and $a > 1$ via relabeling from $(1,1,a)$) admits a deterministic irrevocable online policy achieving per-bin stretch at most $\sqrt{2}$ at every prefix of every feasible positive list.
- **N1 (Policy Tightness and Proof-Technique Barrier):** The T1 rule attains $77/40$ on $(40,41)$ with jobs $(37,40)$, and the generalized local payment inequality has exact real threshold $R_\star = 3(1+\sqrt{17})/8 \approx 1.9211646096$ (extending the fixed-window obstruction below $1/2+\sqrt{2} \approx 1.9142136$). Neither implies a global lower bound on online scheduling.

## Status, Priority, and Scope

To our knowledge (literature search cutoff **2026-12-29**), no prior published result establishes a deterministic uniform stretch strictly below $2$ for unrestricted machine count and arbitrary positive capacities, a deterministic lower bound strictly above $\sqrt{2}$ for $m \ge 3$ in this model, or the $\sqrt{2}$ upper bound across the full $(a,1,1)$ family. This is provisional priority subject to the search limitations detailed in [`paper.md`](paper.md).

Policy tightness ($77/40$ for the T1 rule) and the local payment barrier ($R_\star \approx 1.9211646$) are distinct from global optimality. The true uniform optimum $R_m$ remains open inside $[\rho, 77/40]$ for every $m \ge 3$. The nine generic polymorphic online functions in T1 have empty axiom dependencies; closed `Rat` wrappers depend on the standard axioms through `Rat`'s field instance. No empirical runtime, production workload, or economic savings are claimed.

## Package Layout

- `discovery.yaml` — machine-readable claims (`T1`, `T2`, `T3`, `N1`) and verification bindings.
- `card.json` — explainer card (`scidis-card-v1`).
- `paper.md` — full technical writeup, literature comparison, proofs, and limitations.
- `verification/README.md` — verification instructions and expected outputs.
- `verification/lean/` — 50 pure-Std Lean 4.37.1 modules (`lean-toolchain`, `lakefile.toml`, no external dependencies).
- `verification/scripts/` — exact Python standard-library differential verifier (`check.py`) and minimax tree verifier (`certificate.py`, `witness.json`).

## Quick Verification

```sh
cd verification/lean
lake build
cd ../..
python3 verification/scripts/check.py
python3 verification/scripts/certificate.py
```

Requires Lean 4.37.1 (`leanprover/lean4:v4.37.1`) and Python 3.10+ (standard library only).
