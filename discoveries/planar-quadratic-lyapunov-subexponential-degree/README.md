# Subexponential degree bounds for regional planar quadratic Lyapunov certificates

For every fixed overshoot $K > 1$ and radius $R > 0$, consider the regional, condition-budget class $\mathcal{F}_{2,2,R,K}(\chi)$ of real planar quadratic polynomial vector fields $f:\mathbb{R}^2 \to \mathbb{R}^2$ ($f(0)=0$) satisfying $\|\phi_t(z)\| \le K e^{-\lambda t}\|z\|$ for all $z \in B_R$ and $t \ge 0$, with $L/\lambda \le \chi$ and $L = \max_{B_R}\|Df\|$. Neither global exponential stability nor forward invariance of $B_R$ is assumed.

We prove that the worst-case minimum total degree $D^*_{2,2,R,K}(\chi)$ of a strict polynomial Lyapunov function on $B_R$ satisfies
$$
\log D^*_{2,2,R,K}(\chi) = o(\chi) \qquad (\chi \to \infty).
$$
Equivalently, for every $c > 0$ and all sufficiently large $\chi$ depending only on $K, R, c$, every $f \in \mathcal{F}_{2,2,R,K}(\chi)$ admits a real polynomial $V$ of total degree less than $e^{c\chi}$ with $V(0)=0$, $V(z)>0$, and $\nabla V(z)\cdot f(z) < 0$ on $B_R \setminus \{0\}$. Moreover, $V$ can be taken globally positive definite and radially unbounded on $\mathbb{R}^2$ while preserving strict decay on $B_R \setminus \{0\}$.

This separates the planar quadratic class $(n=2, d=2)$ from the higher-dimensional classes $(n \ge 8, d \ge 103)$ and $(n \ge 102, d \ge 9)$ where Zhao, Zhao, and Gan (2026) established sharp $\exp(\Theta(\chi))$ regional degree complexity. To our knowledge as of 2027-01-01, no subexponential upper bound for $\mathcal{F}_{2,2,R,K}(\chi)$ has previously appeared in the literature.

- [Paper and complete proofs](paper.md)
- [Prior work and dated search log](literature.md)
- [Verification notes and auxiliary witness checker](verification/README.md)

## Limits and verification status

- **Non-effective threshold and no polynomial rate.** The proof proceeds by compactness and contradiction on a putative counterexample sequence $\chi_j \to \infty$. It produces neither an explicit threshold $\chi_0(K,R,c)$ nor a polynomial bound $\mathrm{poly}(\chi)$.
- **No Lean 4 formalization.** The evidence is a written analytic proof accompanied by a Python script checking algebraic identities and concrete witnesses (`verification/check_witnesses.py`). Independent human referee review and formalization remain open.
- **No Positivstellensatz multiplier bound.** The theorem bounds $\deg V$ itself, not the degree of Putinar multipliers certifying $-\nabla V \cdot f > 0$ on $B_R \setminus \{0\}$.
- **Regional decrease in C2.** In Claim C2, global positivity and radial unboundedness hold on all of $\mathbb{R}^2$, whereas strict decrease $\nabla V \cdot f < 0$ is asserted only on $B_R \setminus \{0\}$ (and cannot hold globally for all fields in the class by Theorem 1 of Zhao, Zhao, and Gan 2026).

## Authorship and assistance

Drafted and revised with AI research assistance (OpenAI reasoning model for the source mathematical proof; Google Gemini model for independent audit, exposition hardening, and auxiliary witness verification). No human referee has checked the proof.
