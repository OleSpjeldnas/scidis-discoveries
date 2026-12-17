# Asymptotic Necessity of De Bruijn-Graph LMIs for Robust Feedback Stabilization

Control theory · Research result · 2026-12-17 · v1.0.0

> Mode-independent robust feedback stabilizability (RFS) of any discrete-time switched linear system under arbitrary switching implies strict feasibility of the source-indexed De Bruijn LMIs (13) at every order $l \ge T$, settling Conjecture 1 of Della Rossa, Alves Lima, Jungers, and Jungers (*Automatica* 2024).

**Main caveats:** (1) `T1` and `T2` are hand-written proofs (**not machine-checked** in Lean 4), and computational checks cover finite instances only. (2) Block-input embedding also implies feasibility of the mode-dependent Corollary 2 LMIs (18), conflicting with Remark 5 of `arXiv:2306.11548v1` (citing paywalled Lee and Khargonekar 2009, DOI `10.1109/TAC.2009.2012966`, uninspected); that conflict and full-text priority remain **unresolved**.

## Why this matters

For autonomous switched linear systems ($B_h = 0$), Ahmadi et al. (2014) proved asymptotic exactness of De Bruijn quadratic Lyapunov hierarchies. With inputs ($B_h \neq 0$), a stabilizing mode-independent feedback $\Phi : \mathbb{R}^n \to \mathbb{R}^m$ may be nonlinear or discontinuous. Della Rossa et al. (2024) showed order-$l$ De Bruijn LMIs (13) are sufficient for RFS and conjectured necessity (Conjecture 1 / Conjecture 14). Alves Lima et al. (2026) gave an exact characterization via Feedback-Tree Graph LMIs $\mathrm{FTG}(T)$ with $(T+1)$-periodic controllers, leaving time-independent De Bruijn necessity open across arbitrary dimensions and $B_h$.

## Main results

| Claim | Statement | Evidence | Verification |
| :--- | :--- | :--- | :--- |
| `T1` | RFS implies strict feasibility of LMIs (13) for all $l \ge T$, for any $M,n,m \ge 1$ and arbitrary $B_h$ | `analytical-proof` | `MANUAL REVIEW` (`paper.md` §§4.1–4.4) |
| `T2` | MDFS implies strict feasibility of Corollary 2 LMIs (18) for all $l \ge T$ (Remark 5 unresolved) | `analytical-proof` | `MANUAL REVIEW` (`paper.md` §4.5) |
| `C1` | Exact rational check of 3 instances (399 FTG, 263 De Bruijn LMIs), 60 trials, and $l=0$ counterexample | `exact-computation` | `PASS` (`python3 tools/verify.py switched-debruijn-lmi-necessity`) |

## How it works

First, uniform $\mathcal{KL}$-UGAS from the standard basis $e_1, \dots, e_n$ yields matrices $X_w, U_w$ satisfying $X_{(h,w)} = A_h X_w + B_h U_w$ (mode independence enters only via $U_w$ independent of $h$) and $\|X_w\|_F^2 \le \frac{1}{2}$ for $|w| = T+1$. Second, $P_w = X_w X_w^\top + \varepsilon c^{|w|} I_n$ and $K_w = U_w X_w^\top$ satisfy every $\mathrm{FTG}(T)$ LMI via a rank-$\le n$ Gram-plus-Schur split. Third, summing over the $T+1$ prefixes of each $\hat\imath \in \langle M \rangle^l$ ($l \ge T$) aligns source and successor phases bijectively, yielding strict De Bruijn($l$) certificates whose gain $\mathcal{K}_{\hat\imath} \mathcal{P}_{\hat\imath}^{-1}$ is a phase-pooled ridge least-squares fit of $\Phi$.

## Scope and limitations

- `T1`–`T2` are hand-written proofs, not formalized in a proof assistant; `C1` verifies finite instances only.
- The conflict between `T2` and Remark 5 of `arXiv:2306.11548v1` (citing paywalled Lee and Khargonekar 2009) is unresolved.
- $T$ depends implicitly on the $\mathcal{KL}$ bound $\beta$, giving no effective bound from $(A_h, B_h)$ alone, and $l=T$ need not be minimal (fixed-order necessity fails at $l=0$).

## Verify this result

```bash
python3 tools/verify.py switched-debruijn-lmi-necessity
```

See [paper.md](paper.md), [discovery.yaml](discovery.yaml), and [verification/README.md](verification/README.md).

## Citation and provenance

Produced via AI-assisted research and internal automated review (`internally-reviewed`, including two blind automated referee checks and exact rational replay; not externally peer-reviewed or human-refereed). Released under CC-BY-4.0 (text) and MIT (code).

```bibtex
@misc{exoweight_switched_debruijn_lmi_necessity_2026,
  title  = {Asymptotic Necessity of De Bruijn-Graph LMIs for Robust Feedback Stabilization of Switched Linear Systems},
  author = {Exoweight},
  year   = {2026},
  month  = {12},
  note   = {Exoweight Discoveries, version 1.0.0, published 2026-12-17}
}
```
