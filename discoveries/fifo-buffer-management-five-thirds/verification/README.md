# Verification Notes

This directory contains a self-contained exact-arithmetic Python 3 script (`verification/check.py`) with no third-party dependencies.

## What `check.py` verifies

1. **Exact rational constant identities and sampled barrier checks (`check_identities`).** Verifies:
   - the Section 2.3 constant identities for $b = 2/3$, $r = 5/3$, $c = 4/9$, $\theta = 1/3$, $\eta = 1/15$, the inequality $25 < 27$, and the lower-bound corner $(3 - 2x)/(2 - 2x + y) = 5/3$ at $(1/3, 1/15)$;
   - for the Section 4.2 barrier witness at five sampled values $b \in \{3/5, 5/8, 63/100, 65/100, 666/1000\}$: parameter inequalities, the $t = 1$ cut values $G_i(1)$ for $0 \le i \le 11$, the two action deltas ($a_1(y) - 1 = -rd$ and $-ry + a_1(y) + 1 + a_1(z) - 2 = -rd$), the threshold checks $u > b/r$, $1 > b/r$, and $r(y + z) = b + 2rd$, and the $b = 2/3$ endpoint $z = 1/15 > 0$.
   *(It does **not** verify the functional identities used in the proofs, such as $(s - t)_+ + (\min(s, t) - ct)_+ = (s - ct)_+$ or $a_t(y) - ry - ct = -r(y - \theta t)_+$, nor $G_i(t) \le 0$ for all $t \ge 0$, nor all feasible actions at the barrier state.)*
2. **Lower-bound witness replays (`check_witnesses`).** Using exact `fractions.Fraction` arithmetic, replays all three lower-bound constructions (preemption tree, waiting phase, rising phase with fillers) for the threshold lists $(1/3, 1/15)$, $(7/20, 1/25, 1/100)$, and $(1/4)$ across capacities $B \in \{2, 6, 20\}$, plus the explicit depth-2 batch $[25, 5, 75, 5, 1, 15, 225]$ at $B = 7$ (online sends $225$, shadow queue sends $351$). Total: 22 witness replays. *(Note: `replay_totals` compares the online reward against the maximum-first shadow queue value $O$—an upper bound on $\mathrm{OPT}$ by Lemma 1—rather than constructing an explicit FIFO offline schedule.)*
3. **Exact $\mathbb{Q}(\sqrt{2})$ checks for Claim C4 (`check_pg`).** Using exact `Fraction`-pair arithmetic in $\mathbb{Q}(\sqrt{2})$, verifies the constant identities for $b = 1/\sqrt{2}$, $r = 1 + 1/\sqrt{2}$, $c = 1/2$, $\theta = 1 - 1/\sqrt{2} = 1/(2 + \sqrt{2})$, the gap inequalities $\sqrt{3} - (1 + 1/\sqrt{2}) > 0.02494$ and $(1 + 1/\sqrt{2}) - 5/3 > 0.04044$, the lower-bound formula equalities $2 - \theta = (3 - 2\theta)/(2 - 2\theta) = 1 + 1/(2(1 - \theta)) = r$, and 7 exact $\mathbb{Q}(\sqrt{2})$ witness replays for $\mathrm{PG}(2 + \sqrt{2})$ (depth-6 preemption tree at $B = 7$, plus waiting phase and rising phase with fillers for $B \in \{2, 6, 20\}$).
4. **Exhaustive finite potential regression (`check_potential`).** Evaluates $9V(Q, S)$ in exact integer arithmetic (since $9r = 15$, $9b = 6$, $9c = 4$) across every ordered queue word $Q$ of length $\le B$ and every shadow multiset $S$ of size $\le B$ over the alphabet $\{1, 3, 5, 15, 16\}$ (including unreachable $(Q, S)$ pairs), testing all five arrivals and one service at every state. Between consecutive breakpoints in $\{0\} \cup S \cup R_i \cup \{3q : q \in P_i\}$, every term in $H_i$ is affine, so $-H_i$ (and hence $V_i$) is concave on each bounded interval and bounded below on the final ray; evaluating at these breakpoints therefore computes the exact infimum without relying on the last-cut lemma or local event inequalities.

Expected counts:

| Capacity $B$ | States $(Q, S)$ | Events (5 arrivals + 1 service) |
| ---: | ---: | ---: |
| 1 | 36 | 216 |
| 2 | 651 | 3,906 |
| 3 | 8,736 | 52,416 |
| 4 | 98,406 | 590,436 |
| **Total** | **107,829** | **646,974** |

## Commands

```bash
python3 verification/check.py
python3 verification/check.py --json
```

## Scope and limitations

The finite regression is an exact consistency check on $B \le 4$ and alphabet $\{1, 3, 5, 15, 16\}$ for the $(1/3, 1/15)$ rule; the algebraic and barrier checks cover the specific constant identities, $t = 1$ cuts, and two action deltas listed above. Checks use an explicit `require(...)` helper (not `assert`), so running under `python3 -O` still executes every check and fails closed. None of these checks proves the theorems for all $B \ge 1$ and arbitrary positive real values, nor the functional identities used in the proofs. Witness replays evaluate the shadow queue upper bound (Lemma 1) rather than an explicit FIFO offline schedule. Claims C1, C2, and C4 rest on the analytical proofs in [paper.md](../paper.md). No machine-checked formal proof (e.g., Lean 4) is included in this package.
