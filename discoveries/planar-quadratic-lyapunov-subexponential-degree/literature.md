# Prior work and dated search scope

Search date: **2027-01-01** (America/New_York). Priority is provisional pending independent refereeing and indexing lag.

## Closest model-matched prior work

1. **Yuxiang Zhao, Tianqi Zhao, and Ting Gan (2026)**, *Limits of Polynomial Converse Lyapunov Theory: Global Nonexistence and Exponential Degree Complexity*, [arXiv:2612.03890v1](https://arxiv.org/abs/2612.03890) (published 2026-12-02, `eess.SY`, `math.OC`).
   - Exact definition of the regional condition-budget class $\mathcal{F}_{n,d,R,K}(\chi)$ (Section 2, eq. (1)–(3)): real polynomial vector fields $f:\mathbb{R}^n \to \mathbb{R}^n$ of total degree $\le d$ with $f(0)=0$, forward trajectories from the closed Euclidean ball $B_R = \{z : \|z\| \le R\}$ existing for all $t \ge 0$ with $\|\phi_t(z)\| \le K e^{-\lambda t}\|z\|$ for some $\lambda > 0$, $L := \max_{B_R}\|Df\|$, $L/\lambda \le \chi$, and no forward-invariance assumption on $B_R$.
   - Theorem 1: global nonexistence counterexample $f(z) = y(aI+J)z - \varepsilon z$ ($a = \log K / \pi$) for every $K > 1$ in $(n=2, d=2)$ — globally exponentially stable with no global positive definite polynomial having nonpositive Lie derivative.
   - Theorem 2: general single-exponential upper bound $D^{*,\mathrm{SOS}}_{n,d,R,K}(\chi) \le \exp(C_{n,d,K}(1+\chi))$ for all $(n,d,R,K)$ and $\chi \ge 1$ (with $V(z) \ge \frac{1}{16}\|z\|^2$ globally and $\mathcal{L}_f V(z) \le -\frac{L}{2}\|z\|^2$ on $B_R$), and matching lower bound $\exp(c_K \chi) \le D^{\mathrm{inv}}_{n,d,R,K}(\chi)$ for $(n \ge 8, d \ge 103)$ and $(n \ge 102, d \ge 9)$. Explicitly notes that Theorem 2 "does not settle every low-dimensional, low-degree class."
   - Note: Our Theorem C1 proves $\log D^*_{2,2,R,K}(\chi) = o(\chi)$, and C2 recovers global positive definiteness and radial unboundedness (retaining strict decrease on $B_R \setminus \{0\}$). We do not contradict Theorem 1 (which forbids global nonpositive Lie derivative) or Theorem 2.

## Other related work checked

2. **Matthew M. Peet (2009)**, *Exponentially stable nonlinear systems have polynomial Lyapunov functions on bounded regions*, IEEE Trans. Automat. Control 54(5):979–987, doi:10.1109/TAC.2009.2017116. Establishes regional polynomial converse Lyapunov existence on bounded sets.
3. **Matthew M. Peet and Antonis Papachristodoulou (2012)**, *A converse sum of squares Lyapunov result with a degree bound*, IEEE Trans. Automat. Control 57(9):2281–2293, doi:10.1109/TAC.2012.2190163. Constructive SOS Lyapunov functions with single-exponential degree bound in a Lipschitz-to-decay ratio on an enlarged ball.
4. **Amir Ali Ahmadi, Miroslav Krstić, and Pablo A. Parrilo (2011)**, *A globally asymptotically stable polynomial vector field with no polynomial Lyapunov function*, 50th IEEE CDC-ECC, 7579–7580. Planar quadratic counterexample under global asymptotic (not exponential) stability.
5. **Amir Ali Ahmadi and Pablo A. Parrilo (2013)**, *Stability of polynomial differential equations: Complexity and converse Lyapunov questions*, [arXiv:1308.6833](https://arxiv.org/abs/1308.6833). Qualitative unboundedness of Lyapunov degree for asymptotically stable homogeneous systems.
6. **Jun Liu and Maxwell Fitzsimmons (2026)**, *A Globally Asymptotically Stable Planar Homogeneous Polynomial Vector Field With No Polynomial Lyapunov Function*, [arXiv:2607.16171v1](https://arxiv.org/abs/2607.16171) (published 2026-07-17, `math.DS`, `eess.SY`, `math.OC`). Planar homogeneous cubic counterexample without exponential stability.
7. **Magomedyusuf V. Gasanov (2026)**, *Converse Lyapunov Theorems for Planar Singularities and Two Oscillatory Modes*, [arXiv:2612.28914v1](https://arxiv.org/abs/2612.28914) (published 2026-12-17, `math.DS`). Studies prescribed differentiability and o-minimal/semialgebraic definability at analytic planar sinks and 5D oscillatory sinks; does not treat condition-budget degree complexity of exponentially stable planar quadratic systems.

## Search coverage and remaining uncertainty

On 2027-01-01 we searched arXiv (full-text fetch of `2612.03890v1`, plus queries covering 2024–2026 for `"polynomial Lyapunov" AND (planar OR "degree complexity" OR "converse Lyapunov")`, `("Lyapunov function" OR "Lyapunov certificate") AND (degree OR subexponential OR exponential) AND (polynomial OR quadratic)`, `"converse Lyapunov" AND (planar OR "two-dimensional" OR "2D" OR "dimension two")`, `au:Peet AND Lyapunov AND degree`, and `(au:Zhao OR au:Gan) AND Lyapunov`) and web search queries for `"2612.03890"`, `"D*_{2,2"`, `"planar quadratic" "polynomial Lyapunov" "subexponential"`, and `"Peet" "Papachristodoulou" "2012"`.

No match for a subexponential degree upper bound on $\mathcal{F}_{2,2,R,K}(\chi)$ was found. Because `arXiv:2612.03890v1` appeared on 2026-12-02 (one month before this search), concurrent or unindexed preprints, workshop notes, or subsequent revisions could exist and affect priority. Accordingly, priority is stated provisionally ("to our knowledge as of 2027-01-01").
