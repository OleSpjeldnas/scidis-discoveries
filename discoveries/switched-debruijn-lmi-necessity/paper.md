# Asymptotic Necessity of De Bruijn-Graph LMIs for Robust Feedback Stabilization of Switched Linear Systems

**Slug:** `switched-debruijn-lmi-necessity` · **Category:** `Research Result` · **Published:** `2026-12-17` · **Version:** `1.0.0`

## Abstract

We prove that mode-independent robust feedback stabilizability (RFS) of any discrete-time switched linear system $x(k+1) = A_{\sigma(k)} x(k) + B_{\sigma(k)} u(k)$ under arbitrary switching implies strict feasibility of the source-indexed De Bruijn linear matrix inequalities (LMIs) (13) of Della Rossa, Alves Lima, Jungers, and Jungers (*Automatica* 160, 2024, Corollary 1) at every order $l \ge T$, where $T$ is a uniform finite-horizon basis-contraction time. This resolves Conjecture 1 of `arXiv:2306.11548v1` (Conjecture 14 of the published article) in full generality: for every mode count $M \ge 1$, every state and input dimension $n, m \ge 1$, any mix of zero and nonzero input matrices $B_h$, and any stabilizing mode-independent policy $\Phi : \mathbb{R}^n \to \mathbb{R}^m$ (possibly nonlinear or discontinuous). The proof is elementary and self-contained: standard-basis closed-loop trajectories yield explicit trajectory-covariance solutions to the Feedback-Tree Graph LMIs $\mathrm{FTG}(T)$ via a rank-$\le n$ Gram-plus-Schur decomposition, and cyclic phase averaging over all $T+1$ prefixes of each length-$l$ mode history converts $\mathrm{FTG}(T)$ solutions into strict De Bruijn($l$) certificates for all $l \ge T$. Applying the same construction via block-input embedding yields feasibility of the mode-dependent Corollary 2 LMIs (18) under mode-dependent stabilizability (MDFS), leaving an unresolved bibliographic conflict with Remark 5 of `arXiv:2306.11548v1` (which attributes a counterexample for Corollary 2 to Lee and Khargonekar 2009, whose paywalled full text was not inspected). The proof is written by hand and is not machine-checked in a proof assistant; an exact rational Python verifier confirms the construction on finite worked instances and seeded stress trials.

---

## 1. Problem, Prior Work, and Contribution

### 1.1 Problem statement

Consider a discrete-time switched linear control system
$$x(k+1) = A_{\sigma(k)} x(k) + B_{\sigma(k)} u(k), \qquad k \in \mathbb{N},$$
with arbitrary switching signal $\sigma : \mathbb{N} \to \langle M \rangle := \{1, \dots, M\}$ and finite matrix family $\mathcal{F} = \{(A_h, B_h)\}_{h \in \langle M \rangle} \subset \mathbb{R}^{n \times n} \times \mathbb{R}^{n \times m}$. A system is *robust feedback stabilizable* (RFS) if there exists a single mode-independent state-feedback law $\Phi : \mathbb{R}^n \to \mathbb{R}^m$ (possibly nonlinear or discontinuous) rendering the closed-loop system uniformly globally asymptotically stable (UGAS) over all switching signals $\sigma$.

The central algorithmic question is whether this nonlinear, nonconvex existential property is exactly captured by a finite-order convex linear matrix inequality (LMI) hierarchy indexed by past modes. Specifically, Della Rossa, Alves Lima, Jungers, and Jungers (`arXiv:2306.11548v1` / *Automatica* 2024) introduced source-indexed covariance LMIs (13) on the order-$l$ De Bruijn graph $H^l(M)$ and proved that feasibility at any order $l$ implies RFS via a time-independent $l$-memory linear controller. Whether the converse holds—whether RFS always implies feasibility of LMIs (13) at some finite order $l \in \mathbb{N}$—was posed as Conjecture 1 (journal Conjecture 14).

### 1.2 Closest prior work

- **Autonomous stability ($B_h = 0$):** Ahmadi, Jungers, Parrilo, and Roozbehani (*SIAM J. Control Optim.* 2014, `arXiv:1111.3427`) proved that for autonomous switched linear systems, $\operatorname{JSR}(\{A_1, \dots, A_M\}) < 1$ holds if and only if path-complete (including De Bruijn) quadratic Lyapunov LMIs are feasible at sufficiently high order $l$. With control inputs ($B_h \neq 0$), a nonlinear stabilizer $\Phi$ need not correspond to a single linear gain at any fixed order.
- **De Bruijn sufficiency and Conjecture 1:** Della Rossa, Alves Lima, Jungers, and Jungers (*Automatica* 160, 2024, 111427, `arXiv:2306.11548v1`) proved sufficiency of the De Bruijn LMIs (13) (Corollary 1) and conjectured necessity (Conjecture 1 / Conjecture 14). In Section 4.1 (Remark 5), they also formulated mode-dependent De Bruijn LMIs (18) (Corollary 2) and attributed a counterexample for Corollary 2 to Lee and Khargonekar (*IEEE Trans. Autom. Control* 2009, Thm. 27 / Ex. 28).
- **Feedback-Tree Graph (FTG) characterization:** Alves Lima, Della Rossa, and Girard (*Automatica* 193, 2026, 113218, `arXiv:2506.03759v2`) proved that RFS is equivalent to feasibility of Feedback-Tree Graph LMIs $\mathrm{FTG}(T)$ (Theorem 2), yielding a $(T+1)$-periodic $T$-memory linear controller, while noting in Section 4.5 that necessity of the time-independent De Bruijn LMIs (13) remained unproven. (Related results in `arXiv:2605.19709v2` address state-plus-mode memory for nonlinear feedback, leaving time-independent linear De Bruijn certificates open.)

### 1.3 Summary of contributions

1. **`T1` (Main necessity theorem):** We prove Conjecture 1 in full generality for all $M \ge 1$, $n, m \ge 1$, and arbitrary $B_h$. Our proof is self-contained (re-proving the needed direction $\mathrm{RFS} \implies \mathrm{FTG}(T)$ from first principles without invoking `arXiv:2506.03759v2` Theorem 2) and establishes feasibility of LMIs (13) for **every** $l \ge T$. We also clarify that controller memory and certificate order are quantified separately and exhibit a fixed-order counterexample at $l=0$.
2. **`T2` (Mode-dependent algebraic corollary):** Using the same construction with mode-dependent gains $K_{(w,h)}$ (equivalently via block-input embedding), we show that MDFS implies feasibility of the covariance-form De Bruijn LMIs (18) for all $l \ge T$, and document the unresolved conflict with Remark 5 of `arXiv:2306.11548v1`.
3. **`C1` (Exact rational certificate verification):** A standalone `fractions.Fraction` verifier checks the full construction on three worked instances (399 FTG LMIs and 263 De Bruijn LMIs), 60 seeded random interior-LMI trials (261 non-leaf LMIs), and the $l=0$ counterexample.

---

## 2. Setup, Definitions, and Assumptions

Let $\langle M \rangle = \{1, \dots, M\}$ for $M \in \mathbb{Z}_+$, and let $\mathcal{F} = \{(A_h, B_h)\}_{h \in \langle M \rangle}$ with $A_h \in \mathbb{R}^{n \times n}$ and $B_h \in \mathbb{R}^{n \times m}$ ($n, m \ge 1$), where $B_h$ may be zero or nonzero in any combination. Let $\mathbb{S}^n$ denote real symmetric $n \times n$ matrices, $|\cdot|$ denote the Euclidean norm on $\mathbb{R}^n$, and $\|\cdot\|_F$, $\|\cdot\|_2$ denote the Frobenius and induced Euclidean operator norms.

**Words and prefixes.** Mode words are written **most recent mode first**: for $w = (w_1, \dots, w_r) \in \langle M \rangle^r$ and $h \in \langle M \rangle$, $(h, w) = (h, w_1, \dots, w_r)$. For $0 \le s \le r$, $w[1..s] = (w_1, \dots, w_s)$ is the length-$s$ prefix (the $s$ most recent modes), with $w[1..0] = \varnothing$. For $\hat\imath \in \langle M \rangle^l$ ($l \ge 1$), define $\hat\imath^- = \hat\imath[1..l-1]$.

**LMI operator.** For $P', P \in \mathbb{S}^n$, $K \in \mathbb{R}^{m \times n}$, and $h \in \langle M \rangle$, define
$$\mathcal{L}_h(P', P, K) = \begin{bmatrix} P' & A_h P + B_h K \\ (A_h P + B_h K)^\top & P \end{bmatrix}.$$
Notice that $\mathcal{L}_h$ is **linear** in $(P', P, K)$.

**De Bruijn LMIs (13) of order $l \in \mathbb{N}$** (Della Rossa et al. 2024, Def. 7 & Cor. 1): Find $\{\mathcal{P}_{\hat\imath} \in \mathbb{S}^n, \mathcal{K}_{\hat\imath} \in \mathbb{R}^{m \times n}\}_{\hat\imath \in \langle M \rangle^l}$ such that
$$\mathcal{L}_h\big(\mathcal{P}_{(h, \hat\imath^-)}, \mathcal{P}_{\hat\imath}, \mathcal{K}_{\hat\imath}\big) \succ 0 \qquad \forall \hat\imath \in \langle M \rangle^l,\ \forall h \in \langle M \rangle. \tag{13}$$
(For $l = 0$, $\langle M \rangle^0 = \{\varnothing\}$ has a single pair $(\mathcal{P}, \mathcal{K})$ and $\mathcal{L}_h(\mathcal{P}, \mathcal{P}, \mathcal{K}) \succ 0$ for all $h \in \langle M \rangle$. Note that $\mathcal{L}_h \succ 0$ automatically implies $\mathcal{P}_{\hat\imath} \succ 0$.)

**FTG($T$) LMIs (11a)–(11b)** (Alves Lima et al. 2026, Thm. 2): Find $\{P_w \in \mathbb{S}^n, K_w \in \mathbb{R}^{m \times n}\}_{|w| \le T}$ such that for all $h \in \langle M \rangle$:
$$\mathcal{L}_h(P_{(h, w)}, P_w, K_w) \succ 0 \quad (|w| < T), \qquad \mathcal{L}_h(P_\varnothing, P_w, K_w) \succ 0 \quad (|w| = T). \tag{11}$$

**Uniform Global Asymptotic Stability (UGAS) and RFS / MDFS** (Della Rossa et al. 2024, Defs. 1–2): A switched system is UGAS if there exists a class-$\mathcal{KL}$ function $\beta$ (continuous, strictly increasing to $\infty$ in the first argument with $\beta(0, k) = 0$, and decreasing to $0$ as $k \to \infty$ in the second) such that $|x(k)| \le \beta(|x(0)|, k)$ for all $x(0) \in \mathbb{R}^n$, all switching signals $\sigma : \mathbb{N} \to \langle M \rangle$, and all $k \in \mathbb{N}$. The family $\mathcal{F}$ is **RFS** if there exists a mode-independent map $\Phi : \mathbb{R}^n \to \mathbb{R}^m$ (possibly nonlinear or discontinuous) such that $x(k+1) = A_{\sigma(k)} x(k) + B_{\sigma(k)} \Phi(x(k))$ is UGAS. It is **MDFS** if there exist maps $\Phi_1, \dots, \Phi_M : \mathbb{R}^n \to \mathbb{R}^m$ such that $x(k+1) = A_{\sigma(k)} x(k) + B_{\sigma(k)} \Phi_{\sigma(k)}(x(k))$ is UGAS.

**Basis trajectories.** Fix any map $\Phi : \mathbb{R}^n \to \mathbb{R}^m$. For $i \in \{1, \dots, n\}$ and a word $w = (w_1, \dots, w_r) \in \langle M \rangle^r$, let $x_w^{(i)}$ be the closed-loop state at time $r$ starting from $x(0) = e_i$ (the $i$-th standard basis vector) under the switching prefix $\sigma(0) = w_r, \dots, \sigma(r-1) = w_1$, and put $u_w^{(i)} = \Phi(x_w^{(i)})$. Collect these columns into
$$X_w = [x_w^{(1)}\ \cdots\ x_w^{(n)}] \in \mathbb{R}^{n \times n}, \qquad U_w = [u_w^{(1)}\ \cdots\ u_w^{(n)}] \in \mathbb{R}^{m \times n}.$$
Then $X_\varnothing = I_n$, and because matrix multiplication acts column-wise without linearity of $\Phi$, for every word $w$ and every $h \in \langle M \rangle$,
$$X_{(h, w)} = A_h X_w + B_h U_w. \tag{R}$$
Mode independence of $\Phi$ enters **only** here: $U_w$ depends solely on $w$, not on the next mode $h$.

---

## 3. Main Results

<a id="t1"></a>
### Theorem 1 (`T1`): Asymptotic Necessity of De Bruijn LMIs for RFS

For every $M \in \mathbb{Z}_+$, every $n, m \ge 1$, and every finite family $\mathcal{F} = \{(A_h, B_h)\}_{h \in \langle M \rangle}$ with arbitrary input matrices $B_h$ (including mixed zero and nonzero $B_h$), if $\mathcal{F}$ is RFS in the sense of Definition 2 via a mode-independent map $\Phi : \mathbb{R}^n \to \mathbb{R}^m$ with uniform $\mathcal{KL}$-UGAS bound $\beta$, then the strict source-indexed De Bruijn LMIs (13) of Corollary 1 of Della Rossa et al. (2024) are feasible at order $l = T$, and indeed at every order $l \ge T$, where $T \in \mathbb{N}$ is any nonnegative integer satisfying $n\,\beta(1, T+1)^2 \le \frac{1}{2}$. Explicitly, choosing any integer $c > \max_{h \in \langle M \rangle} \|A_h\|_2^2$ (for example $c = 2 + \max_h \lfloor \|A_h\|_F^2 \rfloor$) and $\varepsilon = \frac{1}{4} c^{-(T+1)}$, a strictly feasible point for every $l \ge T$ is given for each $\hat\imath \in \langle M \rangle^l$ by
$$\mathcal{P}_{\hat\imath} = \sum_{r=0}^{T} \left( X_{\hat\imath[1..r]} X_{\hat\imath[1..r]}^\top + \varepsilon c^r I_n \right), \qquad \mathcal{K}_{\hat\imath} = \sum_{r=0}^{T} U_{\hat\imath[1..r]} X_{\hat\imath[1..r]}^\top.$$
Consequently, Conjecture 1 of `arXiv:2306.11548v1` (Conjecture 14 of *Automatica* 160, 2024) holds in full generality.

<a id="t2"></a>
### Theorem 2 (`T2`): Mode-Dependent Implication via Block-Input Embedding

Under Definitions 1 and 2 of Della Rossa et al. (2024), if $\mathcal{F} = \{(A_h, B_h)\}_{h \in \langle M \rangle}$ is MDFS via maps $\Phi_1, \dots, \Phi_M : \mathbb{R}^n \to \mathbb{R}^m$ with uniform $\mathcal{KL}$-UGAS bound $\beta$, then for every $l \ge T$ (with $n\,\beta(1, T+1)^2 \le \frac{1}{2}$), the mode-dependent covariance-form De Bruijn LMIs (18) of Corollary 2—obtained from (13) by replacing $\mathcal{K}_{\hat\imath}$ with mode-indexed variables $\mathcal{K}_{(\hat\imath, h)}$ on each edge $(\hat\imath, (h, \hat\imath^-), h)$—are strictly feasible. Equivalently, MDFS for $\{(A_h, B_h)\}$ coincides with RFS for the block-input embedded family $\{(A_h, \tilde{B}_h)\}$ where $\tilde{B}_h = [0, \dots, B_h, \dots, 0] \in \mathbb{R}^{n \times Mm}$ has $B_h$ in block $h$, and Theorem 1 applies verbatim. *(Scope caveat: Remark 5 of `arXiv:2306.11548v1` attributes a counterexample for Corollary 2 to Lee and Khargonekar 2009; because that paper is paywalled and uninspected, the reconciliation of that citation with `T2` remains unresolved; see Section 5.)*

<a id="c1"></a>
### Construction 1 (`C1`): Exact Rational Certificate Verification on Concrete Instances

A deterministic, standard-library-only exact rational (`fractions.Fraction`) script (`verification/verify_certificates.py`) verifies:
1. Full-pipeline feasibility of `(H_T) -> FTG(T) -> De Bruijn(T)` on three concrete instances: `I1_mixed_B1_zero` ($M=2, n=2, m=1, B_1=0, T=3$: 30 FTG and 16 De Bruijn LMIs), `I2_mode_dependent_embedding` ($M=2, n=2, m=2, T=1$: 6 FTG and 4 De Bruijn LMIs), and `I3_M3_mixed` ($M=3, n=2, m=1, B_2=0, T=4$: 363 FTG and 243 De Bruijn LMIs), with every LMI strictly positive definite by exact unpivoted symmetric Gaussian elimination;
2. Positivity of all 261 non-leaf FTG LMIs across 60 seeded random systems ($M \le 3, n \le 3, m \le 2$) with random zero patterns in $B_h$ and discontinuous piecewise-linear feedback (confirming Lemma 1(a) without stability assumptions); and
3. Exact properties of the fixed-order $l=0$ converse counterexample $A_1 = \frac{3}{4}\begin{pmatrix}1&0\\1&0\end{pmatrix}$, $A_2 = \frac{3}{4}\begin{pmatrix}0&-1\\0&1\end{pmatrix}$, $B_1 = B_2 = 0$: $\|A_1\|_\infty = \|A_2\|_\infty = 3/4 < 1$, $90^\circ$ rotation conjugation $R A_1 R^\top = A_2$, $R A_2 R^\top = A_1$, and $I_2 - A_1 A_1^\top \not\succ 0$ ($\|A_1\|_2^2 = 9/8 > 1$).

This provides exact finite sanity and certificate evidence for the formulas; it does not establish `T1` or `T2`, whose generality rests on Section 4.

---

## 4. Method, Construction, and Evidence

### 4.1 Lemma 0: Uniform finite-horizon basis contraction

**Lemma 0.** *If $\mathcal{F}$ is RFS via $\Phi$ with $\mathcal{KL}$-UGAS bound $\beta$, then there exists $T \in \mathbb{N}$ such that*
$$\|X_w\|_F^2 = \sum_{i=1}^n |x_w^{(i)}|^2 \le \frac{1}{2} \qquad \forall w \in \langle M \rangle^{T+1}. \tag{H_T}$$

*Proof.* By Definition 2, $|x_w^{(i)}| \le \beta(|e_i|, |w|) = \beta(1, |w|)$ for every $i \in \{1, \dots, n\}$ and every mode word $w$. Summing over $i = 1, \dots, n$ yields $\|X_w\|_F^2 \le n\,\beta(1, |w|)^2$. Since $\beta(1, k) \to 0$ as $k \to \infty$, choose any $T \in \mathbb{N}$ satisfying $n\,\beta(1, T+1)^2 \le \frac{1}{2}$. $\square$

### 4.2 Lemma 1: Trajectory-covariance FTG($T$) certificate

**Lemma 1.** *Let $\Phi : \mathbb{R}^n \to \mathbb{R}^m$ be any map (no continuity, linearity, or stability assumed), let $c \in \mathbb{N}$ satisfy $c > \max_{h \in \langle M \rangle} \|A_h\|_2^2$ (e.g., $c = 2 + \max_h \lfloor \|A_h\|_F^2 \rfloor \ge 2$), and let $\varepsilon > 0$. For $|w| \le T$, define*
$$P_w = X_w X_w^\top + \varepsilon c^{|w|} I_n, \qquad K_w = U_w X_w^\top.$$
*(a) **Interior edges (for any $\Phi$):** For all $|w| = r < T$ and all $h \in \langle M \rangle$, $\mathcal{L}_h(P_{(h,w)}, P_w, K_w) \succ 0$.*
*(b) **Leaf edges:** If $(\mathrm{H}_T)$ holds and $\varepsilon c^{T+1} \le \frac{1}{4}$, then $\mathcal{L}_h(P_\varnothing, P_w, K_w) \succ 0$ for all $|w| = T$ and all $h \in \langle M \rangle$.*

*Proof.* Using the column-wise trajectory recursion (R), for any $|w| = r \le T$ and any $h \in \langle M \rangle$,
$$A_h P_w + B_h K_w = (A_h X_w + B_h U_w) X_w^\top + \varepsilon c^r A_h = X_{(h,w)} X_w^\top + \varepsilon c^r A_h.$$
Note that this identity holds identically even when $B_h = 0$, when $X_w$ is rank-deficient, or when $X_w = 0$. Therefore, for any symmetric matrix $P' \in \mathbb{S}^n$,
$$\mathcal{L}_h(P', P_w, K_w) = \begin{bmatrix} X_{(h,w)} \\ X_w \end{bmatrix} \begin{bmatrix} X_{(h,w)}^\top & X_w^\top \end{bmatrix} + \begin{bmatrix} P' - X_{(h,w)} X_{(h,w)}^\top & \varepsilon c^r A_h \\ \varepsilon c^r A_h^\top & \varepsilon c^r I_n \end{bmatrix}.$$
The first term is a rank-$\le n$ Gram matrix $G G^\top \succeq 0$. In the second term, the bottom-right block $\varepsilon c^r I_n$ is strictly positive definite, so by the Schur complement theorem the second term is strictly positive definite if and only if
$$D := P' - X_{(h,w)} X_{(h,w)}^\top - (\varepsilon c^r A_h)(\varepsilon c^r I_n)^{-1}(\varepsilon c^r A_h^\top) = P' - X_{(h,w)} X_{(h,w)}^\top - \varepsilon c^r A_h A_h^\top \succ 0.$$

- **Case (a):** Setting $P' = P_{(h,w)} = X_{(h,w)} X_{(h,w)}^\top + \varepsilon c^{r+1} I_n$ gives $D = \varepsilon c^r (c I_n - A_h A_h^\top) \succ 0$ because $c > \|A_h\|_2^2 = \lambda_{\max}(A_h A_h^\top)$ and $\varepsilon c^r > 0$.
- **Case (b):** Setting $r = T$ and $P' = P_\varnothing = (1 + \varepsilon) I_n$ (using $X_\varnothing = I_n$), hypothesis $(\mathrm{H}_T)$ for $(h, w) \in \langle M \rangle^{T+1}$ gives
  $$X_{(h,w)} X_{(h,w)}^\top \preceq \|X_{(h,w)}\|_2^2 I_n \preceq \|X_{(h,w)}\|_F^2 I_n \preceq \frac{1}{2} I_n.$$
  Moreover, $A_h A_h^\top \prec c I_n$ implies $\varepsilon c^T A_h A_h^\top \prec \varepsilon c^{T+1} I_n \preceq \frac{1}{4} I_n$. Hence
  $$D \succ \left(1 + \varepsilon - \frac{1}{2} - \frac{1}{4}\right) I_n = \left(\frac{1}{4} + \varepsilon\right) I_n \succ 0.$$

In both cases, $\mathcal{L}_h(P', P_w, K_w)$ is the sum of a positive semidefinite matrix and a positive definite matrix, hence $\succ 0$. Finally, $P_w \succeq \varepsilon c^{|w|} I_n \succ 0$. $\square$

**Corollary 1.1.** $(\mathrm{H}_T) \implies \mathrm{FTG}(T)$ LMIs (11) are feasible; in particular, $\mathrm{RFS} \implies \mathrm{FTG}(T)$ is feasible for any $T$ from Lemma 0. This gives a self-contained proof of the direction of Theorem 2 of Alves Lima, Della Rossa, and Girard (2026) needed below.

### 4.3 Lemma 2: Cyclic phase averaging and proof of `T1`

**Lemma 2 (Phase averaging: $\mathrm{FTG}(T) \implies \mathrm{De\ Bruijn}(l)$ for all $l \ge T$).** *Let $\{P_w, K_w\}_{|w| \le T}$ be feasible for $\mathrm{FTG}(T)$ and fix any integer $l \ge T$. For each $\hat\imath \in \langle M \rangle^l$, define*
$$\mathcal{P}_{\hat\imath} = \sum_{r=0}^{T} P_{\hat\imath[1..r]}, \qquad \mathcal{K}_{\hat\imath} = \sum_{r=0}^{T} K_{\hat\imath[1..r]}.$$
*Then $\mathcal{L}_h(\mathcal{P}_{(h, \hat\imath^-)}, \mathcal{P}_{\hat\imath}, \mathcal{K}_{\hat\imath}) \succ 0$ for all $\hat\imath \in \langle M \rangle^l$ and all $h \in \langle M \rangle$.*

*Proof.* Fix $\hat\imath \in \langle M \rangle^l$ and $h \in \langle M \rangle$, and write $\hat\jmath = (h, \hat\imath^-)$. Since $r \le T \le l$, every prefix $\hat\imath[1..r]$ ($0 \le r \le T$) is well-defined. For each $0 \le r \le T-1$, the interior $\mathrm{FTG}(T)$ inequality at $w = \hat\imath[1..r]$ reads $\mathcal{L}_h(P_{(h, \hat\imath[1..r])}, P_{\hat\imath[1..r]}, K_{\hat\imath[1..r]}) \succ 0$. For $r = T$, the leaf $\mathrm{FTG}(T)$ inequality at $w = \hat\imath[1..T]$ reads $\mathcal{L}_h(P_\varnothing, P_{\hat\imath[1..T]}, K_{\hat\imath[1..T]}) \succ 0$. Summing these $T+1$ strict LMIs for the fixed mode $h$, linearity of $\mathcal{L}_h$ and closure of the open positive definite cone under finite nonempty sums give
$$\mathcal{L}_h\!\left(P_\varnothing + \sum_{r=0}^{T-1} P_{(h, \hat\imath[1..r])},\ \mathcal{P}_{\hat\imath},\ \mathcal{K}_{\hat\imath}\right) \succ 0.$$
Now observe that $\hat\jmath[1..0] = \varnothing$, and for $1 \le s \le T \le l$, the prefix $\hat\jmath[1..s] = (h, \hat\imath[1..s-1])$ depends only on the first $s-1 \le l-1$ coordinates of $\hat\imath^-$. Setting $s = r+1$ therefore matches the first argument identically to $\sum_{s=0}^{T} P_{\hat\jmath[1..s]} = \mathcal{P}_{\hat\jmath}$. (For $T = 0$, the interior sum is empty and the identity reduces to the single leaf inequality $\mathcal{L}_h(P_\varnothing, P_\varnothing, K_\varnothing) \succ 0$.) $\square$

*Combinatorial mechanism.* Each fixed length-$l$ history $\hat\imath$ selects one $\mathrm{FTG}(T)$ prefix $\hat\imath[1..r]$ at each depth $r \in \{0, \dots, T\}$. Stepping forward by mode $h$ to $\hat\jmath = (h, \hat\imath^-)$ corresponds to the cyclic phase shift $r \mapsto r + 1 \pmod{T+1}$, mapping the $T+1$ visible prefixes of $\hat\imath$ bijectively onto the $T+1$ prefixes of $\hat\jmath$. Because the LMIs (11) and (13) are in dual (covariance) form with the gain variable $\mathcal{K}_{\hat\imath}$ at the source node, summing over all $T+1$ clock phases eliminates time-periodicity while preserving strict LMI feasibility.

**Proof of Theorem 1 (`T1`).** Combining Lemma 0, Lemma 1 (with $\varepsilon = \frac{1}{4} c^{-(T+1)}$), and Lemma 2 directly yields the explicit feasible matrices $(\mathcal{P}_{\hat\imath}, \mathcal{K}_{\hat\imath})$ in `T1` for every $l \ge T$. $\square$

### 4.4 Equivalence, controller memory vs. certificate order, and $l=0$ counterexample

Combined with Corollary 1 of Della Rossa et al. (2024), Theorem 1 yields the full equivalence:
$$\mathcal{F}\ \text{is RFS} \iff \exists l \in \mathbb{N} : \text{LMIs (13) feasible} \iff \exists l' \in \mathbb{N} : \mathcal{F}\ \text{is exponentially stabilizable by an } l'\text{-memory linear controller}.$$
Here the controller extracted from order-$l$ feasibility has the time-independent linear form
$$u(k) = \mathcal{K}_{\hat\imath(k)} \mathcal{P}_{\hat\imath(k)}^{-1} x(k) = \left(\sum_{r=0}^T U_{\hat\imath[1..r]} X_{\hat\imath[1..r]}^\top\right) \left(\sum_{r=0}^T \left(X_{\hat\imath[1..r]} X_{\hat\imath[1..r]}^\top + \varepsilon c^r I_n\right)\right)^{-1} x(k),$$
which is a ridge-regularized least-squares linear fit of the nonlinear basis inputs $u_w^{(i)}$ against states $x_w^{(i)}$, pooled across all $T+1$ clock phases consistent with the last $l$ modes $\hat\imath(k) = (\sigma(k-1), \dots, \sigma(k-l))$.

Crucially, **controller memory $l'$ and certificate order $l$ are quantified separately**. Feasibility at order $l$ gives a stabilizing linear controller of memory $l' = l$. Conversely, a stabilizing linear controller of memory $l'$ is a causal mode-independent policy, so `T1` yields LMI feasibility at order $l = T$ (its own basis-contraction horizon), which can strictly exceed $l'$. At a fixed order $l$, necessity fails even for $l' = l = 0$: let $M = 2, n = 2, m = 1$, $B_1 = B_2 = 0$, and
$$A_1 = \frac{3}{4} \begin{pmatrix} 1 & 0 \\ 1 & 0 \end{pmatrix}, \qquad A_2 = \frac{3}{4} \begin{pmatrix} 0 & -1 \\ 0 & 1 \end{pmatrix}.$$
Both matrices satisfy $\|A_1\|_\infty = \|A_2\|_\infty = \frac{3}{4} < 1$, so the zero controller $u = 0$ ($l' = 0$) stabilizes every switching signal. Yet with the $90^\circ$ rotation matrix $R = \begin{pmatrix} 0 & -1 \\ 1 & 0 \end{pmatrix}$, we have $R A_1 R^\top = A_2$ and $R A_2 R^\top = A_1$. If a common quadratic Lyapunov matrix $P \succ 0$ existed (order $l = 0$ LMI), then $P + R P R^\top = \operatorname{tr}(P) I_2 \succ 0$ would also be feasible, forcing $\|A_1\|_2 < 1$, contradicting $\|A_1\|_2^2 = \frac{9}{8} > 1$.

### 4.5 Proof of Theorem 2 (`T2`): Mode-dependent extension

Mode independence enters Section 4 solely through $U_w$ being independent of $h$ in (R). Given an MDFS policy $\Phi_1, \dots, \Phi_M$ with $\mathcal{KL}$-UGAS bound $\beta$, define $U_{w, h} = [\Phi_h(x_w^{(1)})\ \cdots\ \Phi_h(x_w^{(n)})] \in \mathbb{R}^{m \times n}$ and $K_{(w, h)} = U_{w, h} X_w^\top$. Then $X_{(h, w)} = A_h X_w + B_h U_{w, h}$, and Lemmas 0, 1, and 2 repeat verbatim with $K_w$ replaced by $K_{(w, h)}$ and $\mathcal{K}_{\hat\imath}$ replaced by $\mathcal{K}_{(\hat\imath, h)} = \sum_{r=0}^T K_{(\hat\imath[1..r], h)}$. Equivalently, embed $(A_h, B_h)$ into the mode-independent system $(A_h, \tilde{B}_h)$ with $\tilde{B}_h = [0, \dots, B_h, \dots, 0] \in \mathbb{R}^{n \times Mm}$ (placing $B_h$ in block $h$) and $\Phi(x) = (\Phi_1(x), \dots, \Phi_M(x)) \in \mathbb{R}^{Mm}$; then Theorem 1 for $(A_h, \tilde{B}_h)$ produces exactly the mode-dependent covariance LMIs (18) of Corollary 2 of Della Rossa et al. (2024). $\square$

### 4.6 Computational verification and domain-coverage argument (`C1`)

The script `verification/verify_certificates.py` executes the exact rational construction over $\mathbb{Q}$ (`fractions.Fraction`) and tests positive definiteness via unpivoted symmetric Gaussian elimination (Sylvester's criterion: a symmetric matrix is strictly positive definite if and only if all $n$ leading pivots are strictly positive).

| Check | Dimensions / Horizon | LMIs Checked | Result |
| :--- | :--- | :--- | :--- |
| `I1_mixed_B1_zero` | $M=2, n=2, m=1, B_1=0, T=3$ | 30 FTG + 16 De Bruijn | All strictly PD (`PASS`) |
| `I2_mode_dependent_embedding` | $M=2, n=2, m=2$ (block $\tilde{B}_h$), $T=1$ | 6 FTG + 4 De Bruijn | All strictly PD (`PASS`) |
| `I3_M3_mixed` | $M=3, n=2, m=1, B_2=0, T=4$ | 363 FTG + 243 De Bruijn | All strictly PD (`PASS`) |
| `lemma_L1_random_stress` | 60 seeded trials ($M \le 3, n \le 3, m \le 2$), discontinuous $\Phi$ | 261 non-leaf FTG LMIs | All strictly PD (`PASS`) |
| `l0_counterexample` | $M=2, n=2, B_1=B_2=0$ | Exact norm, rotation, $I_2 - A_1 A_1^\top$ | Confirmed (`PASS`) |

**Domain-coverage argument for `C1`.** For each concrete instance `I1`–`I3`, `verify_certificates.py` exhaustively enumerates every mode word $w$ of length $\le T+1$, evaluates the exact rational leaf bound $\max_{|w|=T+1} \|X_w\|_F^2 \le 1/2$, constructs every FTG($T$) variable $(P_w, K_w)$, checks all $M \sum_{r=0}^T M^r$ FTG LMIs, sums prefixes to form all $M^T$ De Bruijn($T$) nodes, and checks all $M^{T+1}$ De Bruijn LMIs with zero floating-point rounding. Thus `C1` completely covers the finite set of declared instances, the 60 seeded interior-LMI trials, and the $l=0$ counterexample matrices. It does **not** prove `T1` or `T2` across all $(M, n, m, \mathcal{F})$, which are established analytically in Sections 4.1–4.5.

---

## 5. Limitations and Open Questions

1. **Unresolved conflict with Remark 5 and unread paywalled reference:** Theorem 2 (`T2`) establishes that MDFS implies feasibility of the covariance-form De Bruijn LMIs (18) of Corollary 2 under Definitions 1–2. However, Remark 5 of `arXiv:2306.11548v1` attributes a counterexample for Corollary 2 to Lee and Khargonekar (*IEEE Trans. Autom. Control* 2009, Thm. 27 / Ex. 28, DOI `10.1109/TAC.2009.2012966`). Because that 2009 paper is paywalled and was not inspected from full text, the conflict is **unresolved**: the attributed counterexample may concern a different stabilizability notion, memoryless/fixed-order restriction, or LMI structure, or—if it genuinely contradicts `MDFS => (18)` under Definitions 1–2—the block-input embedding would convert it into a contradiction of `T1`. Priority against Lee and Khargonekar (2009) is likewise unverified from full text.
2. **Hand-written proof (not machine-checked):** Theorems `T1` and `T2` rely on human/manual verification of the elementary proof in Section 4; neither theorem is formalized in Lean 4 or another interactive theorem prover.
3. **Finite computational verification only:** `C1` checks finite worked instances and seeded random trials; it serves as concrete sanity and certificate evidence rather than a proof of the universal theorems.
4. **Non-effective order bound $T$ and non-minimality:** The horizon $T$ comes implicitly from $n\,\beta(1, T+1)^2 \le \frac{1}{2}$ using the unknown $\mathcal{KL}$ decay function $\beta$ of the stabilizing controller $\Phi$. The proof does not yield an effective upper bound on $T$ from $(A_h, B_h)$ alone, nor is $l = T$ minimal in general.
5. **Open questions:** (i) Inspect Lee and Khargonekar (2009) in full text to resolve the Remark 5 / Corollary 2 scope discrepancy; (ii) formalize Lemmas 0–2 and Theorem 1 in Lean 4; (iii) characterize when minimal certificate order $l^*$ strictly exceeds minimal controller memory $l'$.

---

## 6. Provenance, Verification Summary, and References

### 6.1 Provenance and review

This discovery was produced through AI-assisted mathematical research and internal automated review (`review_status: internally-reviewed`), including two independent blind cross-family automated referee checks of the proof and Python verifier, plus deterministic exact-rational replay (`C1`). No external peer review or independent human mathematical refereeing has been performed. The definitions of UGAS, RFS, MDFS, FTG($T$), and LMIs (13)/(18) were verified against the open-access literature sources listed below; Lee and Khargonekar (2009) was not read from full text.

### 6.2 Verification summary

| Claim ID | Kind | Evidence method | Paper anchor |
| :--- | :--- | :--- | :--- |
| `T1` | `theorem` | `analytical-proof` | `#t1` |
| `T2` | `theorem` | `analytical-proof` | `#t2` |
| `C1` | `construction` | `exact-computation` | `#c1` |

### 6.3 References

1. M. Della Rossa, G. Alves Lima, R. M. Jungers, and M. Jungers, *Graph-Based Conditions for Feedback Stabilization of Switched and LPV Systems*, *Automatica* 160 (2024), 111427, DOI: `10.1016/j.automatica.2023.111427` (`arXiv:2306.11548v1`).
2. G. Alves Lima, M. Della Rossa, and A. Girard, *Feedback stabilization of switched systems under arbitrary switching: A convex characterization*, *Automatica* 193 (2026), 113218, DOI: `10.1016/j.automatica.2026.113218` (`arXiv:2506.03759v2`).
3. A. A. Ahmadi, R. M. Jungers, P. A. Parrilo, and M. Roozbehani, *Joint Spectral Radius and Path-Complete Graph Lyapunov Functions*, *SIAM J. Control Optim.* 52(1) (2014), DOI: `10.1137/110855272` (`arXiv:1111.3427`).
4. J.-W. Lee and P. P. Khargonekar, *Detectability and Stabilizability of Discrete-Time Switched Linear Systems*, *IEEE Trans. Automatic Control* 54(3) (2009), DOI: `10.1109/TAC.2009.2012966` *(paywalled secondary citation via Ref. 1 Remark 5; full text uninspected)*.
