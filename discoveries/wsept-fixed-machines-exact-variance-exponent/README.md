# The Exact Variance Exponent of WSEPT on a Fixed Number of Machines

Scheduling · Probability · Formal Verification · Research Result · 2026-12-24 · v1.0.2

> For stochastic scheduling on $m\ge2$ identical machines with weighted completion times, the worst-case ratio of WSEPT to the optimal adaptive policy over instances whose processing times have squared coefficient of variation at most $\Delta$ is $\Theta_m(\Delta^{(m-1)/(2m)})$. Both bounds, and the model of adaptive, randomized, idling policies, are machine-checked in Lean 4.

## Why this matters

WSEPT schedules jobs by weight over expected length. Its best general guarantee is $O(\sqrt\Delta)$, and known polynomial lower bounds need the number of machines to grow with $\Delta$. Jäger and Skutella asked whether a $\Delta$-independent guarantee holds on a fixed number of machines. Hwang's $\Omega(\log\Delta)$ bound ruled out a constant on two machines; the rate stayed open. This result determines the exponent for every fixed $m$: $1/4$ on two machines, rising towards $1/2$.

## Main results

| Claim ID | Statement | Evidence | Verification |
| :--- | :--- | :--- | :--- |
| `T1` | For $\Delta\ge2^{2m}$: WSEPT $\le C_m\Delta^{(m-1)/(2m)}$ OPT always, and $\ge c_m\Delta^{(m-1)/(2m)}$ OPT on some instance with OPT $>0$ | `lean-formalized` | Lean 4 (axiom-audited) |
| `T2` | WSEPT $\le C^{\mathrm{up}}_m(\Delta+1)^{(m-1)/(2m)}$ OPT for every $\Delta\ge0$ | `lean-formalized` | Lean 4 (axiom-audited) |
| `T3` | Explicit instances with $\Delta=k^{2m}-1$ and ratio $\ge(k^{m-1}+2m)/(m(m+1)+3)$ | `lean-formalized` | Lean 4 (axiom-audited) |
| `T4` | Every adaptive policy pays $\ge c_H t^2\min\{Q(t),1\}^{m+1}$, where $Q(t)=\sum_j\Pr[P_j>t]$ | `lean-formalized` | Lean 4 (axiom-audited) |
| `T5` | List-scheduling start times satisfy $\mathbb E S_j\le C_B\sqrt{\mathrm{OPT}}$, independent of $\Delta$ | `lean-formalized` | Lean 4 (axiom-audited) |
| `T6` | Non-idling list scheduling has finite expected cost | `lean-formalized` | Lean 4 (axiom-audited) |

## How it works

The lower bound puts $m$ short deterministic jobs ahead of many rare long jobs in the WSEPT order. Running the rare jobs first costs $O_m(1)$; WSEPT pays about $k^{m-1}$.

The upper bound first reduces to weights equal to expected lengths. The key new step, `T4`: if long jobs carry total tail probability $Q$, any adaptive policy risks all $m$ machines being blocked at once, costing $\Omega_m(t^2Q^{m+1})$. With the start-time bound `T5` and a cut-off estimate of the total work, this gives the matching upper bound. Full proofs are in [paper.md](paper.md).

## Scope and limitations

- **Constants:** exponential in $m$ and far from tight.
- **Lower-bound family:** weighted, uses zero processing times, and its number of jobs grows with $\Delta$. The unweighted rate is not addressed.
- **Range:** `T1` is stated for $\Delta\ge2^{2m}$.
- **Policy model:** the formal class contains the usual non-anticipatory policies; its relation to other formal models is argued, not proved.
- **Review:** the full Lean proof of the upper bound was added after the internal refereeing of the written proof and has not had a separate internal review.
- **Priority at $m=2$:** two sources with an $\Omega(\Delta^{1/4})$ bound could not be read, so novelty for that single case is provisional.

## Verify this result

```bash
python3 tools/verify.py wsept-fixed-machines-exact-variance-exponent --publish
```

See [verification/README.md](verification/README.md).

## Read further

- [paper.md](paper.md) · [discovery.yaml](discovery.yaml) · [verification/README.md](verification/README.md)

## Citation, provenance, and history

Developed via AI-assisted research and formalization (`review_status: internally-reviewed`: automated Lean checks and blinded internal refereeing; no external reproduction or peer review performed). Manuscript: [CC-BY-4.0](https://creativecommons.org/licenses/by/4.0/); verification code: MIT.

```bibtex
@misc{scidis_wsept_fixed_machines_exact_variance_exponent_2026,
  title  = {The Exact Variance Exponent of WSEPT on a Fixed Number of Machines},
  author = {scidis},
  year   = {2026},
  month  = {12},
  note   = {scidis Discoveries, version 1.0.2, published 2026-12-24}
}
```

See [HISTORY.md](../../HISTORY.md) and `status` in [discovery.yaml](discovery.yaml).
