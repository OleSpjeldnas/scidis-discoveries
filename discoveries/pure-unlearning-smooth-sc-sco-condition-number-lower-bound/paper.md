# A Polynomial Condition-Number Lower Bound for Pure ε-Unlearning in Smooth Strongly Convex SCO

## Abstract

We prove that the condition-number factor $\kappa = \beta/\mu$ cannot be removed from the $O(\kappa (L^2/\mu) B(n, m, d, \varepsilon))$ expected excess unlearning risk upper bound of Regehr, Kamath, and Lowy (arXiv:2606.01527) for pure $\varepsilon$-unlearning in smooth strongly convex stochastic convex optimization (SCO), where $B(n, m, d, \varepsilon) = 1/n + (m/n)^2 e^{-2\varepsilon/(d+2)}$. In every integer dimension $d \ge 1$, for every $\kappa \ge 21$, $L, \mu > 0$, $K' = (\kappa - 1)/10$, $\varepsilon = (d + 1)\ln K'$, any even $n \ge 4K'^2$, and $m = n/2$, an explicit radial Huber loss family on the closed Euclidean ball $W = \bar{B}(0, L/(2\mu))$ satisfies Assumption 1 for every Borel probability measure with exact condition number $\kappa$ and best Lipschitz constant $3L/4 \le L$. Every pure $\varepsilon$-unlearner on this family suffers expected excess unlearning risk at least
$$\alpha \ge \frac{c_2 \eta^2 L^2}{\mu K'} \ge c_0 \kappa^{d/(d+2)} \frac{L^2}{\mu} B(n, m, d, \varepsilon),$$
with $\eta = 1/10$, $c_2 = 11/1{,}342{,}177{,}280$, and absolute constant $c_0 = c_2/1000 = 11/1{,}342{,}177{,}280{,}000$ independent of $d$. Setting $d = 1$ gives exponent $\gamma = 1/3$ for every $\kappa_0 \ge 1$. The proof combines a single-step $e^\varepsilon$ transfer from a dry-run reference on $n - m$ baseline points with volumetric packing of two-regime Huber sublevel sets. A self-contained exact-rational Python script checks 361,800 finite and arithmetic assertions and rejects 14 negative controls. The main scope limitations are the existential choice of $(m, \varepsilon)$ ($m = n/2$ and $\varepsilon = (d+1)\ln K'$) and essential reliance on the $N = n - m$ empty-request clause of Definition 2.

---

## 1. Problem, Prior Work, and Contribution

Regehr, Kamath, and Lowy [1] study certified machine unlearning for smooth strongly convex stochastic convex optimization (SCO) under worst-case deletion requests and retained sample sizes. For pure $\varepsilon$-unlearning ($\delta = 0$), their Theorem 1 achieves expected excess unlearning risk
$$O\!\left(\kappa \frac{L^2}{\mu} B(n, m, d, \varepsilon)\right), \qquad B(n, m, d, \varepsilon) := \frac{1}{n} + \left(\frac{m}{n}\right)^2 e^{-2\varepsilon/(d+2)}.$$
Their matching lower bound (Corollary 1, via mean estimation, Theorem 2) gives $\Omega((L^2/\mu) B(n, m, d, \varepsilon))$, which omits the condition number $\kappa = \beta/\mu$ and matches the upper bound only in the quadratic case $\kappa = 1$. Section 4 of [1] leaves open whether the $\kappa$ factor is necessary. Earlier upper-bound and deletion-capacity analyses include Sekhari et al. [2] and Allouah et al. [3].

**Contribution.** Under Assumption 1 and Definitions 1–2 of [1] (as transcribed in our problem specification), we refute the possibility of a $\kappa$-free pure $\varepsilon$-unlearning minimax rate: an explicit Huber-curved loss family with exact condition number $\kappa$ forces a polynomial factor $\kappa^{d/(d+2)}$ in every dimension $d \ge 1$, with an absolute constant $c_0$ independent of $d$ ($\kappa^{1/3}$ at $d = 1$). The mechanism requires genuinely non-quadratic curvature at scale $a = L/(4(\beta - \mu))$, which is why quadratic mean-estimation constructions ($\kappa = 1$) cannot detect it.

---

## 2. Setup, Definitions, and Assumptions

Throughout, $|\cdot|$ denotes the Euclidean norm on $\mathbb{R}^d$, $B(x, r)$ the open ball, and $\bar{B}(x, r)$ the closed ball.

**Assumption 1** (transcribed from [1]):
1. $W \subset \mathbb{R}^d$ is closed and convex, with finite diameter $D$.
2. For every $z \in \mathcal{Z}$, $f(\cdot, z)$ is differentiable, $L$-Lipschitz, $\mu$-strongly convex, and $\beta$-smooth on $W$, with $\kappa := \beta/\mu$.
3. For every Borel probability measure $P \in \Delta(\mathcal{Z})$, letting $F_P(w) := \mathbb{E}_{z \sim P}[f(w, z)]$, the population minimizer $w_P^* = \operatorname*{argmin}_{w \in W} F_P(w)$ satisfies $\nabla F_P(w_P^*) = 0$.

Write $F_P^* := \min_{w \in W} F_P(w)$.

**Datasets, requests, and unlearners.** A dataset of size $N$ is an ordered tuple $Z = (z_1, \dots, z_N) \in \mathcal{Z}^N$. A deletion request is an index subset $U \subseteq [N]$ with cardinality $|U|$; $Z \setminus U \in \mathcal{Z}^{N - |U|}$ is the tuple of retained entries in their original order. Because every request rule used in the transfer event below leaves a constant retained tuple of baseline entries, the argument is invariant to treating datasets as multisets or ignoring order.

An unlearner $\tilde{A}$ is a Markov kernel: for each $(U, Z)$, $\tilde{A}(U, Z)$ is a Borel probability measure on $W$, and $(U, Z) \mapsto \tilde{A}(U, Z)(E)$ is measurable for every Borel set $E \subseteq W$. This formulation subsumes learner–unlearner pairs $(A, \bar{A})$ with stored statistics $T(Z)$ via the composed kernel $\tilde{A}(U, Z) := \mathrm{law}(\bar{A}(U, A(Z), T(Z)))$, since Definitions 1 and 2 depend only on the output laws $\tilde{A}(U, Z)$ and $\tilde{A}(\emptyset, Z \setminus U)$.

**Definition 1 (pure $\varepsilon$-unlearning, $\delta = 0$, transcribed from [1]).** $\tilde{A}$ is $\varepsilon$-unlearning for up to $m$ deletions if, for every $Z \in \mathcal{Z}^n$, every $U \subseteq [n]$ with $|U| \le m$, and every Borel set $E \subseteq W$,
$$e^{-\varepsilon}\Pr[\tilde{A}(\emptyset, Z \setminus U) \in E] \le \Pr[\tilde{A}(U, Z) \in E] \le e^{\varepsilon}\Pr[\tilde{A}(\emptyset, Z \setminus U) \in E].$$

**Definition 2 (expected excess unlearning risk, transcribed from [1]).** $\tilde{A}$ has expected excess unlearning risk $\alpha$ if, for every $P \in \Delta(\mathcal{Z})$, every integer $N$ with $n - m \le N \le n$, and every measurable request rule $Z \mapsto U(Z) \subseteq [N]$ with $|Z \setminus U(Z)| \ge n - m$,
$$\mathbb{E}_{\tilde{A},\, Z \sim P^N}\!\left[F_P(\tilde{A}(U(Z), Z)) - F_P^*\right] \le \alpha.$$

**Rate function.** Define $B(n, m, d, \varepsilon) := \frac{1}{n} + \left(\frac{m}{n}\right)^2 e^{-2\varepsilon/(d+2)}$.

**Constants and notation.** Fix
$$\eta := \frac{1}{10}, \qquad c_1 := \frac{11/20}{2048} = \frac{11}{40{,}960}, \qquad c_2 := \frac{c_1}{32{,}768} = \frac{11}{1{,}342{,}177{,}280}, \qquad c_0 := \frac{c_2}{1000} = \frac{11}{1{,}342{,}177{,}280{,}000}.$$
For given $L, \mu > 0$ and $\kappa \ge 21$, set $\beta := \kappa\mu$, $K' := \eta(\kappa - 1) = (\kappa - 1)/10 \ge 2$, and
$$A_0 := \frac{\eta^2 L^2}{\mu} = \frac{L^2}{100\mu}, \quad a := \frac{L}{4(\beta - \mu)}, \quad \eta' := \eta(\beta - \mu), \quad R := \frac{L}{2\mu}, \quad r_s := \frac{\eta L}{32\mu}, \quad x_0 := 3r_s e_1.$$
These satisfy the exact identities
$$\eta' a = \frac{\eta L}{4}, \qquad \mu + \frac{L}{4a} = \beta, \qquad \frac{\eta'}{\mu} = K', \qquad \frac{L^2}{\mu} = 100 A_0, \qquad \frac{\mu r_s^2}{2} = \frac{A_0}{2048}.$$

---

## 3. Main Results

<a id="t1"></a>
**Theorem 1 (General-dimension condition-number lower bound).** Let $d \ge 1$ be an integer, $L, \mu > 0$, and $\kappa \ge 21$. Put $\beta := \kappa\mu$, $K' := (\kappa - 1)/10$, $\varepsilon := (d + 1)\ln K' > 0$, let $n$ be any even integer with $n \ge 4K'^2$, and let $m := n/2$ (so $1 \le m \le n/2$). For the radial Huber loss family $(W, \mathcal{Z}, f)$ constructed in Section 4.1:
1. Assumption 1 holds with parameters $(L, \mu, \beta, D = L/\mu)$ for every $P \in \Delta(\mathcal{Z})$. Moreover, $\mu$ and $\beta$ are attained, so $\kappa = \beta/\mu$ is the family's exact condition number, and the exact best Lipschitz constant on $W$ is $3L/4 \le L$.
2. Every $\tilde{A}$ that is pure $\varepsilon$-unlearning for up to $m$ deletions and has expected excess unlearning risk $\alpha$ satisfies
   $$\alpha \ge \frac{c_2 \eta^2 L^2}{\mu K'} \ge c_0 \kappa^{d/(d+2)} \frac{L^2}{\mu} B(n, m, d, \varepsilon),$$
   with $c_0 = 11/1{,}342{,}177{,}280{,}000$ independent of $d$.

<a id="t2"></a>
**Theorem 2 (One-dimensional corollary, $\gamma = 1/3$).** Set $c = c_0$ and $\gamma = 1/3$. For every $\kappa_0 \ge 1$ and any $L, \mu > 0$, choose $\kappa = \max(\kappa_0, 21)$, $d = 1$, $K' = (\kappa - 1)/10$, $\varepsilon = 2\ln K'$, $n$ the least even integer $\ge 4K'^2$, and $m = n/2$. Then $\kappa \ge \kappa_0$, $1 \le m \le n/2$, $\varepsilon > 0$, the loss family satisfies Assumption 1 with exact condition number $\kappa$, and every pure $\varepsilon$-unlearner has expected excess unlearning risk
$$\alpha \ge c_0 \kappa^{1/3} \frac{L^2}{\mu} B(n, m, 1, \varepsilon).$$
More generally, in every fixed dimension $d \ge 1$ the same conclusion holds with exponent $\gamma_d = d/(d+2)$ and the same constant $c_0$ (e.g., $\gamma_2 = 1/2$, $\gamma_6 = 3/4$).

<a id="c1"></a>
**Computation 1 (Exact-rational verification certificate).** The self-contained standard-library script `verification/verify.py` verifies 361,800 exact `Fraction`/integer assertions covering constant identities, exponent bookkeeping for $d = 1, \dots, 40$, a dense rational $\alpha$-grid across all three proof cases (108 parameter sets, 5,379 admissible $\alpha$, and 1,224 excluded points below target), 1-D and 2-D Huber loss properties, exact binomial tails, an exhaustive binary request-rule census for even $n \le 12$ (5,460 configurations), integer-power comparisons with $B$, and a constructive 1-D packing, while rejecting all 14 negative controls.

---

## 4. Method, Construction, and Evidence

### 4.1 The Radial Huber Loss Family and Assumption 1

For $a > 0$, define the one-dimensional Huber function $H_a(t) := t^2/(2a)$ for $0 \le t \le a$ and $H_a(t) := t - a/2$ for $t > a$. It is $C^1([0, \infty))$, convex, and nondecreasing, with $H_a'(t) = \min(t/a, 1)$ and $H_a'(0) = 0$. Define $h(x) := H_a(|x|)$ on $\mathbb{R}^d$.

**Lemma 1 (Huber of the norm).** $h$ is convex and $C^1(\mathbb{R}^d)$ with $\nabla h(x) = x/\max(|x|, a) = \Pi_a(x)/a$, where $\Pi_a$ is the Euclidean projection onto $\bar{B}(0, a)$. Hence $|\nabla h(x)| \le 1$, $\nabla h$ is $(1/a)$-Lipschitz globally on $\mathbb{R}^d$, $0 \le h(x) \le |x|$, and $h(x) = |x|^2/(2a)$ on $\bar{B}(0, a)$.

*Proof.* Convexity follows from composing convex nondecreasing $H_a$ with convex $|\cdot|$. For $x \neq 0$, the chain rule gives $\nabla h(x) = H_a'(|x|) x/|x| = x/\max(|x|, a)$; near $0$, $h(x) = |x|^2/(2a)$ gives $\nabla h(0) = 0$, matching the formula. Continuity of $x \mapsto x/\max(|x|, a)$ establishes $C^1(\mathbb{R}^d)$. Since $\Pi_a(x) = a x/\max(|x|, a)$ is nonexpansive, $\nabla h$ is $(1/a)$-Lipschitz globally without boundary-gluing issues on $|x| = a$. Finally, $|\nabla h| \le 1$ and $0 \le H_a(t) \le t$ are immediate. $\square$

**Construction.** Let $W := \bar{B}(0, R) \subset \mathbb{R}^d$ with $R = L/(2\mu)$ (so $D = 2R = L/\mu < \infty$). Let $\mathcal{Z} := \{z_0\} \sqcup \{z_c : c \in W\}$, measurably identified with $\{*\} \sqcup W$ (Borel). For all $w \in \mathbb{R}^d$, define
$$f(w, z_0) := \frac{\mu}{2}|w|^2, \qquad f(w, z_c) := \frac{\mu}{2}|w|^2 + \frac{L}{4} h(w - c).$$
Continuity of $(w, c) \mapsto f(w, z_c)$ makes $f$ jointly Borel on $\mathbb{R}^d \times \mathcal{Z}$.

**Lemma 2 (Assumption 1, items 1–2, and exact tightness).** For every $z \in \mathcal{Z}$, $f(\cdot, z)$ is $C^1(\mathbb{R}^d)$, $\mu$-strongly convex, $\beta$-smooth, and $(3L/4)$-Lipschitz (hence $L$-Lipschitz) on $W$. Moreover, $\mu$, $\beta$, and $3L/4$ are attained.

*Proof.* We have $\nabla f(w, z_c) = \mu w + (L/4)\nabla h(w - c)$. On $W$, $|\nabla f| \le \mu R + L/4 = 3L/4 \le L$, giving $(3L/4)$-Lipschitzness on convex $W$. Adding the convex function $(L/4)h(w-c)$ preserves $\mu$-strong convexity. By Lemma 1 and the triangle inequality, $|\nabla f(x, z_c) - \nabla f(y, z_c)| \le (\mu + L/(4a))|x - y| = \beta|x - y|$. For tightness: $\nabla f(\cdot, z_0)$ is exactly $\mu$-Lipschitz ($\nabla^2 f(\cdot, z_0) = \mu I$). For $c = 0 \in W$, since $\kappa \ge 21$ implies $a \le L/(80\mu) < R$, the **open** ball $B(0, a) \subset \mathrm{int}(W)$ is nonempty and satisfies $\nabla^2 f(w, z_0') = (\mu + L/(4a))I = \beta I$ for every $w \in B(0, a)$. (On the boundary sphere $|w - c| = a$, the Hessian is undefined in general, while the gradient remains continuous and globally $\beta$-Lipschitz.) Finally, at $w = Re_1$ and $c = -Re_1$, $|w - c| = 2R > a$, so $|\nabla f(Re_1, z_{-Re_1})| = \mu R + L/4 = 3L/4$. $\square$

**Lemma 3 (Assumption 1, item 3, for every $P \in \Delta(\mathcal{Z})$).** For every Borel probability measure $P$ on $\mathcal{Z}$, $F_P$ is finite, continuous, $\mu$-strongly convex, and differentiable on $\mathbb{R}^d$. Its unique minimizer over $W$ lies in $\bar{B}(0, L/(4\mu)) \subset \mathrm{int}(W)$ and satisfies $\nabla F_P(w_P^*) = 0$.

*Proof.* Because $c \in W$ is bounded, on every compact $K \subset \mathbb{R}^d$ both $f(w, z)$ and $|\nabla f(w, z)|$ are bounded uniformly in $z$ (on $W$, $0 \le f \le \mu R^2/2 + (L/4)(2R) = 3L^2/(8\mu)$). By dominated convergence, $F_P$ is finite, continuous, and differentiable on $\mathbb{R}^d$ with $\nabla F_P(w) = \mu w + v(w)$, where $v(w) := (L/4)\mathbb{E}_P[\nabla h(w - c)\mathbf{1}\{z = z_c\}]$ satisfies $|v(w)| \le L/4$. By $\mu$-strong convexity on $\mathbb{R}^d$, $F_P$ has a unique global minimizer $\bar{w}$ with $\nabla F_P(\bar{w}) = 0$, i.e., $\mu\bar{w} = -v(\bar{w})$, so $|\bar{w}| \le L/(4\mu) < R$. Thus $\bar{w} \in \mathrm{int}(W)$, $w_P^* = \bar{w}$, and $\nabla F_P(w_P^*) = 0$. $\square$

### 4.2 Contaminated Populations and Sublevel Sets

Let $P_0 := \delta_{z_0}$, so $F_{P_0}(w) = \mu|w|^2/2$, $F_{P_0}^* = 0$, and $w_{P_0}^* = 0$. For any $u \in \mathbb{R}^d$ with $|u| \le \eta L/(8\mu)$, set
$$c_u := u \frac{\mu + \eta'}{\eta'}, \qquad P_u := (1 - \eta)\delta_{z_0} + \eta\delta_{z_{c_u}},$$
so $F_{P_u}(w) = \mu|w|^2/2 + \eta(L/4) h(w - c_u)$.

**Lemma 4 (Minimizer placement).** For $|u| \le \eta L/(8\mu)$: (a) $|u - c_u| = \mu|u|/\eta' \le a/2$; (b) $|c_u| \le \eta L/(4\mu) < R$, so $c_u \in W$ and $P_u \in \Delta(\mathcal{Z})$; and (c) $u = w_{P_u}^*$.

*Proof.* (a) $\mu|u|/\eta' \le \eta L/(8\eta') = a/2$ since $\eta' a = \eta L/4$. (b) $|c_u| = |u|(1 + 1/K') \le (\eta L/(8\mu))(3/2) \le \eta L/(4\mu) = L/(40\mu) < R$ using $K' \ge 2$. (c) On $\bar{B}(c_u, a)$, Lemma 1 yields $F_{P_u}(w) = \mu|w|^2/2 + \eta'|w - c_u|^2/2 =: q_u(w)$. By (a), $u \in \bar{B}(c_u, a)$ and $\nabla F_{P_u}(u) = \mu u + \eta'(u - c_u) = 0$. Convexity makes $u$ the global minimizer, and $|u| < R$ gives $u = w_{P_u}^*$. $\square$

**Lemma 5 (Sublevel-set containment).** Let $\alpha \ge 0$, $\rho_q := \sqrt{8\alpha/\eta'}$, $\rho_l := 64\alpha/(\eta L)$, and $\rho := \max(\rho_q, \rho_l)$. If $w \in \mathbb{R}^d$ satisfies $F_{P_u}(w) - F_{P_u}^* \le 4\alpha$, then $|w - u| \le \rho$.

*Proof.* Set $t := |w - u|$. If $t \le a/2$, then $|w - c_u| \le t + a/2 \le a$, so $F_{P_u}(w) = q_u(w)$ and $F_{P_u}(w) - F_{P_u}^* = (\mu + \eta')t^2/2 \ge \eta' t^2/2$. Thus $4\alpha \ge \eta' t^2/2$, giving $t \le \rho_q$. If $t > a/2$, let $e := (w - u)/t$ and $\phi(s) := F_{P_u}(u + se) - F_{P_u}^*$. Since $\phi$ is convex with $\phi(0) = 0$, $\phi(s)/s$ is nondecreasing for $s > 0$. By the first case, $\phi(a/2) \ge \eta' a^2/8$, so $\phi(t) \ge (2t/a)(\eta' a^2/8) = \eta' a t/4 = \eta L t/16$. Thus $4\alpha \ge \eta L t/16$, giving $t \le \rho_l$. When $\alpha = 0$, both cases force $t = 0 = \rho$. $\square$

### 4.3 Dry-Run Reference and Contamination Transfer

Fix $n$ even with $n \ge 4K'^2$, $m = n/2$, $\varepsilon = (d + 1)\ln K'$, and a pure $\varepsilon$-unlearner $\tilde{A}$ with finite expected excess unlearning risk $\alpha$. (If no finite $\alpha$ exists, the lower bound holds vacuously.) Let $0_{n-m} := (z_0, \dots, z_0) \in \mathcal{Z}^{n-m}$ and $Q := \tilde{A}(\emptyset, 0_{n-m})$.

**Lemma 6 (Reference cost).** $\mathbb{E}_{W \sim Q}[\mu|W|^2/2] \le \alpha$.

*Proof.* Apply Definition 2 with $P = P_0$, $N = n - m \in [n - m, n]$, and $U(Z) \equiv \emptyset$ (admissible since $|Z \setminus U| = n - m$). Under $P_0^{n-m}$, $Z = 0_{n-m}$ almost surely, and $F_{P_0}(w) - F_{P_0}^* = \mu|w|^2/2$. $\square$

*Essential contract dependency:* Lemma 6 is the only place where $N \in [n - m, n]$ is used, and it is essential to this proof. If Definition 2 only bounded $N = n$, comparing a contaminated run to a baseline deletion run would traverse $\tilde{A}(\emptyset, 0_{n-m})$ twice, costing $e^{2\varepsilon}$; re-tuning $\varepsilon$ eliminates the polynomial gain in $\kappa$.

**Lemma 7 (Contamination transfer).** For every $u$ with $|u| \le \eta L/(8\mu)$, let $E_u := \{w \in W : F_{P_u}(w) - F_{P_u}^* \le 4\alpha\}$. Then $E_u$ is closed (hence Borel) and $Q(E_u) \ge (11/20) e^{-\varepsilon}$.

*Proof.* Closedness follows from continuity of $F_{P_u}$ (Lemma 3). Take $Z \sim P_u^n$ ($N = n$), let $I(Z) := \{i \in [n] : z_i = z_{c_u}\}$, and $K := |I(Z)| \sim \mathrm{Bin}(n, \eta)$. Define the deterministic total request rule:
- if $K \le m$: $U_u(Z) := I(Z) \cup \{\text{the } m - K \text{ smallest indices } i \in [n] \setminus I(Z)\}$;
- if $K > m$: $U_u(Z) := \{1, \dots, m\}$.

Because $\{z_{c_u}\}$ is a Borel singleton, $U_u$ is measurable, takes finitely many values, and satisfies $|U_u(Z)| = m$ and $|Z \setminus U_u(Z)| = n - m$ for every $Z \in \mathcal{Z}^n$. Moreover, on the $P_u^n$-almost-sure event $Z \in \{z_0, z_{c_u}\}^n$ intersected with $\{K \le m\}$, every index $i \notin I(Z)$ has $z_i = z_0$, so $Z \setminus U_u(Z) = 0_{n-m}$ identically.

Let $X := F_{P_u}(\tilde{A}(U_u(Z), Z)) - F_{P_u}^* \ge 0$. Definition 2 gives $\mathbb{E}X \le \alpha$, and since $\tilde{A}$ outputs points in $W$, $\{X \le 4\alpha\} = \{\tilde{A}(U_u(Z), Z) \in E_u\}$. By Markov's inequality (and directly if $\alpha = 0$), $\Pr[\tilde{A}(U_u(Z), Z) \in E_u] \ge 3/4$. Also by Markov's inequality,
$$\Pr[K > m] = \Pr[K \ge m + 1] \le \frac{\mathbb{E}K}{m + 1} = \frac{\eta n}{n/2 + 1} < 2\eta = \frac{1}{5}.$$
For every $Z \in \{z_0, z_{c_u}\}^n$ with $K \le m$, Definition 1 applied to $(U_u(Z), Z)$ yields $\tilde{A}(U_u(Z), Z)(E_u) \le e^\varepsilon \tilde{A}(\emptyset, 0_{n-m})(E_u) = e^\varepsilon Q(E_u)$. Integrating over $Z \sim P_u^n$ gives
$$\frac{3}{4} \le \Pr[\tilde{A}(U_u(Z), Z) \in E_u] \le \Pr[K > m] + e^\varepsilon Q(E_u) \le \frac{1}{5} + e^\varepsilon Q(E_u),$$
hence $Q(E_u) \ge (3/4 - 1/5) e^{-\varepsilon} = (11/20) e^{-\varepsilon}$. $\square$

### 4.4 Packing and Case Analysis ($\alpha \ge c_2 A_0 / K'$)

**Lemma 8 (Volumetric packing).** Let $r, \rho > 0$ and $S := \bar{B}(x_0, r) \subset \mathbb{R}^d$. There exists a finite subset $M \subseteq S$ such that $|u - u'| > 2\rho$ for all distinct $u, u' \in M$ and $|M| \ge \max(1, (r/(2\rho))^d)$.

*Proof.* For any such $M$, the open balls $B(u, \rho)$ are pairwise disjoint subsets of $B(x_0, r + \rho)$, so $|M| \le ((r+\rho)/\rho)^d < \infty$. Thus a maximum-cardinality set $M$ exists; it is nonempty (since $\{x_0\}$ is admissible) and maximal under inclusion. By maximality, $S \subseteq \bigcup_{u \in M} \bar{B}(u, 2\rho)$. Comparing volumes yields $r^d \le |M|(2\rho)^d$. $\square$

**Packing inequality.** Every $u \in \bar{B}(x_0, r_s)$ satisfies $\eta L/(16\mu) = |x_0| - r_s \le |u| \le |x_0| + r_s = \eta L/(8\mu)$, so Lemmas 4, 5, and 7 apply. If $\rho \le r_s$, then for every $u \in \bar{B}(x_0, r_s)$ and $w \in E_u$, Lemma 5 gives $|w - u| \le \rho \le r_s$, so $|w| \ge \eta L/(16\mu) - r_s = r_s$ and $\mu|w|^2/2 \ge \mu r_s^2/2 = A_0/2048$. For any finite $M \subseteq \bar{B}(x_0, r_s)$ with pairwise distances $> 2\rho$, the sets $E_u \subseteq \bar{B}(u, \rho)$ are pairwise disjoint, so Lemmas 6 and 7 give
$$\alpha \ge \mathbb{E}_Q\!\left[\frac{\mu}{2}|W|^2\right] \ge \sum_{u \in M} Q(E_u)\frac{A_0}{2048} \ge |M| c_1 e^{-\varepsilon} A_0. \qquad (\star)$$
In particular, $\alpha = 0$ implies $\rho = 0 \le r_s$, and taking $M = \{x_0\}$ in $(\star)$ gives $0 \ge c_1 e^{-\varepsilon} A_0 > 0$, a contradiction. Hence $\alpha > 0$ and $\rho > 0$.

Now recall $e^{-\varepsilon} = K'^{-(d+1)}$ and $K' \ge 2$:
- **Case 1 ($\rho > r_s$).** Either $\rho_q > r_s$ (so $\alpha > \eta' r_s^2/8 = K' A_0/8192$) or $\rho_l > r_s$ (so $\alpha > r_s \eta L/64 = A_0/2048$). In either case $\alpha \ge A_0/8192 \ge c_2 A_0/K'$.
- **Case 2 ($\rho = \rho_l \le r_s$).** Here $r_s/(2\rho) = A_0/(4096\alpha)$. Lemma 8 and $(\star)$ give $\alpha^{d+1} \ge c_1 4096^{-d} A_0^{d+1} K'^{-(d+1)}$. Taking $(d+1)$-th roots gives $\alpha \ge (A_0/K')(c_1 4096^{-d})^{1/(d+1)} \ge c_1 A_0/(4096 K') \ge c_2 A_0/K'$, because $c_1 < 1$ implies $4096 \ge c_1^d$.
- **Case 3 ($\rho = \rho_q \le r_s$, $\rho_q > \rho_l$).** Here $(r_s/(2\rho))^2 = A_0 K'/(32{,}768\alpha)$. Lemma 8 and $(\star)$ give $\alpha^{(d+2)/2} \ge c_1 32{,}768^{-d/2} A_0^{(d+2)/2} K'^{-(d+2)/2}$ (using $-(d+1) + d/2 = -(d+2)/2$). Taking $2/(d+2)$-th powers yields $\alpha \ge (A_0/K') c_1^{2/(d+2)} 32{,}768^{-d/(d+2)} \ge c_1 A_0/(32{,}768 K') = c_2 A_0/K'$, because $32{,}768^2 \ge c_1^d$.

Thus **$\alpha \ge c_2 A_0/K' = c_2 \eta^2 L^2/(\mu K')$** in all cases, uniformly in $d$.

### 4.5 Comparison with $B(n, m, d, \varepsilon)$

With $m/n = 1/2$ and $T := e^{-2\varepsilon/(d+2)} = K'^{-2(d+1)/(d+2)}$, we have $(L^2/\mu)(m/n)^2 T = 100 A_0 \cdot T/4 = 25 A_0 T$. Since $2(d+1)/(d+2) \le 2$ and $K' \ge 1$, we have $T \ge K'^{-2}$. Together with $n \ge 4K'^2$ this gives $1/n \le 1/(4K'^2) \le T/4$, so $(L^2/\mu)/n \le 25 A_0 T$ and therefore $(L^2/\mu) B(n, m, d, \varepsilon) \le 50 A_0 T$. Consequently,
$$\frac{\alpha}{(L^2/\mu) B(n, m, d, \varepsilon)} \ge \frac{c_2 A_0/K'}{50 A_0 T} = \frac{c_2}{50} K'^{\frac{2(d+1)}{d+2} - 1} = \frac{c_2}{50} K'^{\frac{d}{d+2}}.$$
For $\kappa \ge 21$ we have $K' = (\kappa - 1)/10 \ge \kappa/20$, and $20^{d/(d+2)} \le 20$, so
$$\alpha \ge \frac{c_2}{1000} \kappa^{d/(d+2)} \frac{L^2}{\mu} B(n, m, d, \varepsilon) = c_0 \kappa^{d/(d+2)} \frac{L^2}{\mu} B(n, m, d, \varepsilon).$$
Side conditions: $\kappa \ge 21$ ensures $K' \ge 2$ and $\varepsilon = (d+1)\ln K' > 0$; $n$ even with $n \ge 4K'^2 \ge 16$ ensures $1 \le m = n/2 \le n/2$. This proves Theorems 1 and 2. $\square$

### 4.6 Domain-Coverage Argument for Computation 1 (`C1`)

The exact-rational verifier `verification/verify.py` uses Python's unbounded `int` and `fractions.Fraction` exclusively (zero floating-point comparisons); irrational quantities ($e^{-\varepsilon} = K'^{-(d+1)}$, square roots, fractional powers) are eliminated by squaring or raising both sides to exact integer powers. It checks 361,800 positive assertions across:
- constant identities over $(L, \mu) \in \{(1, 1), (3, 1/7), (7/2, 5)\}$, $\kappa \in \{21, 22, 100.5, 10^3, 10^6, 10^{12}\}$, and root-extraction inequalities for $d = 1, \dots, 40$;
- exponent identities for $d = 1, \dots, 40$;
- a dense rational $\alpha$-grid over all three cases (108 parameter sets; 5,379 admissible $\alpha$ all satisfying $\alpha \ge c_2 A_0/K'$; 1,224 values below target all violating the necessary inequality);
- 1-D Huber loss properties (smoothness, strong convexity, tightness, finite-mixture stationarity, minimizer placement, sublevel containment) and 2-D Lemma 1 checks at exact Pythagorean-norm points;
- exact binomial tails for $n \le 60$ and an exhaustive census of all $5{,}460 = \sum_{j=1}^6 4^j$ binary request-rule configurations for even $n \in \{2, 4, 6, 8, 10, 12\}$;
- integer-power comparisons with $B$ and corollary instances for $\kappa_0 \in \{1, \dots, 10^{40}\}$;
- a constructive 1-D packing and 14 negative controls (all rejected).

**Coverage boundary:** Because the parameter spaces $(L, \mu, \kappa, d, n, \alpha)$, the Borel probability simplex $\Delta(\mathcal{Z})$, and general-$d$ geometric packings are infinite, the finite checks in `C1` do *not* by themselves prove Theorems 1 and 2. They serve as exact finite consistency and regression checks on the algebraic, combinatorial, and low-dimensional ingredients; the universal theorems rest on the analytical proof in Sections 4.1–4.5.

---

## 5. Limitations and Open Questions

1. **Existential parameter choice.** The hard instances fix $m = n/2$ and $\varepsilon = (d + 1)\ln((\kappa - 1)/10)$, tying $\varepsilon$ to $\kappa$. The theorem does not give lower bounds for fixed $\varepsilon$ independent of $\kappa$ or for small deletion fractions $m/n \ll 1$.
2. **Essential dependence on Definition 2's $N$-range.** Lemma 6 requires $N = n - m$ with $U = \emptyset$. If Definition 2 is restricted to $N = n$ only, the transfer incurs $e^{2\varepsilon}$ and this proof loses its polynomial gain in $\kappa$ (checked by negative control `N11`).
3. **Unoptimized constant.** $c_0 = 11/1{,}342{,}177{,}280{,}000 \approx 8.2 \times 10^{-12}$ is far from sharp.
4. **Source transcription.** Fidelity of Assumption 1 and Definitions 1–2 to [1] rests on the transcribed definitions in our problem specification rather than a re-check against the typeset PDF during proof verification.
5. **Unverified high-dimensional observation (open/conjectural).** Because $c_0$ is uniform in $d$, choosing $d \asymp \ln \kappa$ yields $\kappa^{2/(d+2)} \le e^2$, which would suggest an $\Omega(\kappa (L^2/\mu) B)$ lower bound matching Theorem 1 of [1] up to constants. This corollary was *not* audited in our proof review and is stated here solely as an open observation, not an established claim.
6. **Analytical verification in this package.** In this release, `T1` and `T2` are verified by written proof rather than a machine-checked proof assistant; `C1` covers only finite exact-rational checks.
7. **Standard proof techniques.** Volumetric packing, Huber penalties, and single-step $e^\varepsilon$ transfer are standard tools; the contribution lies in combining them under Assumption 1 and Definitions 1–2 to resolve the $\kappa$-gap question.

---

## 6. Provenance, Verification Summary, and References

**Provenance and review.** This discovery was developed through AI-assisted research and proof authoring. Prior to publication, the written proof and exact-rational checker underwent two independent blind internal model reviews (reporting no blocking defects and two minor non-blocking wording refinements—total padding of $U_u(Z)$ outside $\{z_0, z_{c_u}\}^n$ and stating the Hessian $\beta I$ on the open Huber core ball $B(c, a)$—both of which are incorporated in Section 4 above). The self-contained verification script `verification/verify.py` was executed locally and passed all 361,800 positive checks and 14 negative controls. No external peer review or human mathematical refereeing has been performed.

### References

1. Regehr, Kamath, and Lowy (2026). *Near-Optimal Machine Unlearning Utility for Smooth Strongly Convex Losses*. arXiv:2606.01527.
2. Sekhari, Acharya, Kamath, and Suresh (2021). *Remember What You Want to Forget: Algorithms for Machine Unlearning*. NeurIPS 2021. arXiv:2103.03279.
3. Allouah, Kazdan, Guerraoui, and Koyejo (2025). *The Utility and Complexity of in- and out-of-Distribution Machine Unlearning*. ICLR 2025. arXiv:2412.09119.
