# Exact Size Threshold (n=8) and Forced Recurrence (n=11) for Discrete Reduce-Max Bamboo Garden Trimming

*Published 29 December 2026.*

## Overview

In discrete **Reduce-Max** bamboo garden trimming, start with zero heights on $n$ bamboos with fixed positive real growth rates $h_1, \dots, h_n$ summing to $S = \sum_{i=1}^n h_i$. On each day $d = 1, 2, \dots$, add $h_i$ to every height, observe the pre-cut maximum, and cut one maximizer back to zero. Dividing rates and heights by $S$ gives the unit-growth normalization.

This discovery establishes:

1. **Universal strict safety for $n \le 7$ (`C1`).** Every pre-cut height stays strictly below $2S$ on every day, for every positive real rate vector and every legal tie rule (with worst-case supremum $2$ for $2 \le n \le 7$ and $1$ for $n = 1$).
2. **Exact minimum size $n = 8$ for a violation (`C2`).** At $n = 8$, the integer rates `(11685, 3187, 2656, 2274, 1925, 797, 423, 422)` ($S = 23{,}369$) have unique maxima on every day and exceed $2S = 46{,}738$ uniquely on day 59 at `46740/23369` (transient; extending to all $n \ge 8$ by padding $n-8$ positive rates summing to $1/2$).
3. **Forced recurrence at $n = 11$ (`C3`).** The fixed garden `(10567, 2882, 2402, 2202, 1001, 725, 333, 318, 262, 232, 209)` ($S = 21{,}133$) has unique maxima on every day, repeats post-cut state $p(935) = p(1902)$ (period 967), and exceeds $2S = 42{,}266$ on precisely days $1602 + 967k$ ($k \ge 0$) at `42268/21133` (asymptotic frequency $1/967$), persisting under unnormalized coordinatewise perturbations strictly smaller than $1/4000$. Eleven is a **sufficient** size for forced recurrence under all tie rules; the **exact minimum forced-recurrence size remains open in $[8, 11]$**.
4. **Recurrence at $n = 8$ under a chosen stationary tie rule (`C4`).** The distinct garden `(1820, 780, 520, 208, 144, 88, 61, 18)` ($S = 3{,}639$), paired with a deterministic stationary rule using 21 exceptional age vectors deviating from lowest-index tie breaking, enters a cycle of period 283 after a 189-cut prefix and attains `7280/3639` on precisely days $190 + 283k$ ($k \ge 0$). This garden does not force violations under all tie rules and does not narrow the $[8, 11]$ forced-recurrence interval.

## Important Caveats and Scope

- **Lean formalization axioms:** The universal $n \le 7$ Lean theorem `Small.at_most_seven` in [verification/lean/Small.lean](verification/lean/Small.lean) relies on **7 `native_decide` axioms** (one per $n \in \{1, \dots, 7\}$). The soundness theorem `Small.safe` uses only standard axioms (`propext`, `Classical.choice`, `Quot.sound`), and the three witness files (`Eight.lean`, `Forced.lean`, `Orbit.lean`) use only standard axioms (or none) with `decide +kernel`. Independently, [verification/verify.py](verification/verify.py) checks every single preorder node of both certificate families in exact arbitrary-precision Python integer arithmetic: **26,621** nodes for the minimal certificates (`minimal-1.gz`..`minimal-7.gz`, matching `tree-1.txt`..`tree-7.txt`) and **20,541** nodes for the extended volume-and-age certificates (`proof-2.gz`..`proof-7.gz`).
- **Priority (dated provisional statement):** As of 29 December 2026, to our knowledge, no prior source proves the exact minimum violation size $n = 8$, exhibits a fixed garden forcing infinitely many violations under all tie rules, or exhibits a recurring violating orbit at $n = 8$ under a stationary tie rule. We cite Jung (27 December 2026, v1.2.1) for the LP dual certificate, padding, bounded search, and $n \le 3$ backward proof framework, and Jasińska and Kuszmaul (December 2026, `arXiv:2612.39661`) for the 2,702-bamboo 2.076 construction and the open fixed-instance recurrence question.
- **No improvement to worst-case ratio:** None of these examples improves the largest known worst-case normalized backlog (Jung v1.2.1 reports `67437/30931` $\approx 2.18024$ at $n = 5{,}903$).

## Quick Verification

From this directory:

```sh
(cd verification && python3 verify.py)
(cd verification && python3 forced.py)
(cd verification && python3 cycle.py)
```

See [verification/README.md](verification/README.md) for Lean 4.37.1 replay commands, certificate regeneration scripts, and file layout. Full derivations, proofs, prior work, and limitations are in [paper.md](paper.md).
