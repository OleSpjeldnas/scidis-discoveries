# Polynomial-Time Recovery at the Information Threshold for Sublinear Quantitative Group Testing

## Abstract

A pool reports the number of defective items it contains. For a uniform support of size $k=\lfloor n^\theta\rfloor$, we achieve exact recovery within arbitrary fixed relative slack of $2(1-\theta)k/\theta$ pools. The decoder corrects each compartment before using it to interpret overlapping pools. A factorial moment estimate controls the largest local error count, so all correction measurements together cost $o(k)$.

## 1. Problem, Prior Work, and Contribution

How few parallel counts suffice when decoding time must be polynomial? Hahn-Klimroth et al. [1, Section 1.2, equation (1)] report the probabilistic threshold $m_{\inf}=2(1-\theta)k/\theta$. Their SCIENT guarantee [1, Theorem 1.1] uses up to $(1+\delta)(1+\sqrt{\theta})m_{\inf}/(1-\sqrt{\theta})$ pools for binary labels. We remove the factor $(1+\sqrt{\theta})/(1-\sqrt{\theta})$ from that sufficient budget. The converse enters only in interpreting the leading constant.

The key change is to allow both missed defectives and false positives in the initial decisions. A bound on the mean error count alone could leave one compartment too damaged to decode. We separate pools shared by several candidate errors from those touching only one, then bound the probability of simultaneous errors. Local measurements can therefore be sized in advance.

## 2. Setup, Definitions, and Assumptions

The support of $\sigma$ is uniform among all size-$k$ subsets of $n$ items. A binary row of $G$ selects a subset and returns its exact sum. All rows are chosen before outcomes are observed. We take $n,k$ as known and use natural logarithms unless indicated otherwise.

Fix $\theta \in (0, 1)$ and $\delta > 0$. Without loss of generality assume $\delta \in (0, 1]$ (if $\delta > 1$, apply the construction with $\delta' = 1$, which uses at most $2 m_{\inf} < (1 + \delta) m_{\inf}$ pools).

### 2.1 Explicit Constants

Define the following positive constants depending only on $(\theta, \delta)$:
$$
\gamma := \frac{\delta}{4} \in \left(0, \frac{1}{4}\right], \qquad
\varepsilon_3 := \frac{\delta}{4 + 2\delta} \in \left(0, \frac{1}{6}\right], \qquad
\varepsilon_2 := \frac{\varepsilon_3}{2}, \qquad
\varepsilon_1 := \frac{3}{4} \theta \varepsilon_3.
$$
Observe the exact identities:
$$
\left(1 + \frac{\delta}{2}\right)(1 - \varepsilon_3) = \frac{2+\delta}{2}\cdot\frac{4+\delta}{4+2\delta} = 1 + \frac{\delta}{4} = 1 + \gamma,
$$
$$
\beta_0 := \theta \varepsilon_3 - \varepsilon_1 = \frac{1}{4}\theta\varepsilon_3 > 0, \qquad
\varepsilon_0 := \varepsilon_1 - \theta(\varepsilon_3 - \varepsilon_2) = \frac{1}{4}\theta\varepsilon_3 = \beta_0 > 0.
$$
Define further:
$$
\eta := \frac{\gamma^2}{4(1+\gamma)}(1 - \theta) > 0, \qquad
r := \left\lceil \frac{6}{\eta} \right\rceil \in \mathbb{N}, \qquad
\alpha := \frac{2 + \gamma}{2(1 + \gamma)} \in \left(\frac{1}{2}, 1\right),
$$
$$
\zeta := \frac{0.05\,\gamma^2}{16(1+\gamma)^2} > 0, \qquad
C_{\mathrm{RIP}} := 1920.
$$
Note the exact identities
$$
\alpha^2 (1 + \gamma)(1 - \theta) = \frac{(2+\gamma)^2}{4(1+\gamma)}(1-\theta) = \left(1 + \frac{\gamma^2}{4(1+\gamma)}\right)(1-\theta) = (1 - \theta) + \eta,
$$
$$
(1 - \alpha)^2 (1 + \gamma)(1 - \theta) = \frac{\gamma^2}{4(1+\gamma)}(1-\theta) = \eta,
$$
and the uniform lower bound (valid for all $\theta \in (0,1)$ and $\delta \in (0,1]$):
$$
r(1 - \theta) \ge \frac{6(1-\theta)}{\eta} = \frac{24(1+\gamma)}{\gamma^2} \ge \frac{24 \cdot (5/4)}{(1/4)^2} = 480.
$$

### 2.2 Compartments and Virtual Boundary Padding

Let $k = \lfloor n^\theta \rfloor$ and define the compartment count and coupling window:
$$
\ell := \left\lfloor k^{1 - \varepsilon_2} \right\rfloor, \qquad
s := \left\lfloor k^{1 - \varepsilon_3} \right\rfloor.
$$
For all sufficiently large $n$, $2 \le s < \ell < k < n$.

1. **Real item compartments:** Deterministically partition the $n$ real items $V_{\mathrm{bulk}} = \{1, \dots, n\}$ into $\ell$ disjoint compartments $V[s], V[s+1], \dots, V[s+\ell-1]$ of sizes $n_i := |V[i]| \in \{\lfloor n/\ell \rfloor, \lceil n/\ell \rceil\}$. Set $n_0 := \lceil n/\ell \rceil$.
2. **Virtual boundary compartments:** Introduce $s - 1$ virtual left-seed compartments $V[1], \dots, V[s-1]$ and $s - 1$ virtual right-padding compartments $V[s+\ell], \dots, V[2s+\ell-2]$, each consisting of $n_0$ virtual items, disjoint from $V_{\mathrm{bulk}}$ and from each other. Let $V_{\mathrm{virt}} := \bigcup_{q < s \text{ or } q \ge s+\ell} V[q]$. For each virtual compartment $q$, independently choose a uniformly random subset of $k_0 := \lfloor k/\ell \rfloor$ virtual items to be virtual defectives ($\sigma_y = 1$) and set $\sigma_y = 0$ for the remaining $n_0 - k_0$ virtual items. These virtual labels $\sigma|_{V_{\mathrm{virt}}}$ are generated independently of $\sigma|_{V_{\mathrm{bulk}}}$ and are known to the decoder in software; physical pools in $G$ contain **only** real items from $V_{\mathrm{bulk}}$.

### 2.3 The Three Non-Adaptive Pool Blocks

Let
$$
m_1 := \left\lfloor \left(1 + \frac{\delta}{2}\right) \cdot 2 \frac{1 - \theta}{\theta} k \right\rfloor, \qquad
m_{\mathrm{comp}} := \left\lfloor \frac{m_1}{\ell + s - 1} \right\rfloor, \qquad
d_0 := \left\lfloor \frac{n^{1 - \varepsilon_1}}{2s} \right\rfloor, \qquad
\Gamma := s d_0.
$$
Define the pooling matrix $G \in \{0, 1\}^{m \times n}$ by vertically stacking three independent blocks:

- **Block 1 (Spatially coupled bulk pools $G_{\mathrm{SC}}$):** Introduce $\ell + s - 1$ pool compartments $F[s], F[s+1], \dots, F[2s+\ell-2]$, each containing $m_{\mathrm{comp}}$ pools. Independently for every pool $a \in F[q]$ and every $t \in \{0, 1, \dots, s-1\}$, choose a uniformly random subset $\partial a \cap V[q - t]$ of size $d_0$ without replacement from $V[q - t]$. The physical row of $G_{\mathrm{SC}}$ corresponding to pool $a$ is the indicator vector $\mathbf{1}_{\partial a \cap V_{\mathrm{bulk}}} \in \{0, 1\}^n$. Thus each item in $V_{\mathrm{bulk}}$ appears in each pool at most once. The total number of pools in Block 1 is $m_{\mathrm{SC}} := (\ell + s - 1) m_{\mathrm{comp}} \le m_1$.
- **Block 2 (Local compartment count pools $G_{\mathrm{cnt}}$):** For each real compartment $i \in \{s, \dots, s+\ell-1\}$, include one deterministic pool $A_i$ whose row is $\mathbf{1}_{V[i]} \in \{0, 1\}^n$. Its measurement gives the exact compartment defective count $k[i] := \sum_{x \in V[i]} \sigma_x = \hat{\sigma}_{A_i}$. The number of pools in Block 2 is $m_{\mathrm{cnt}} := \ell$.
- **Block 3 (Local compartment cleanup pools $G_{\mathrm{clean}}$):** Set
  $$
  e_{\max} := \max\left(2r, \left\lceil \frac{k}{\ell} n^{-0.4\eta} \right\rceil\right), \qquad
  K := 3 e_{\max}, \qquad
  m_{\mathrm{clean}} := \left\lceil C_{\mathrm{RIP}} \, K \ln\left(\frac{e n_0}{K}\right) \right\rceil.
  $$
  For each real compartment $i \in \{s, \dots, s+\ell-1\}$, generate an independent random binary matrix $B_i \in \{0, 1\}^{m_{\mathrm{clean}} \times n_i}$ with i.i.d. $\mathrm{Bern}(1/2)$ entries, and embed its rows into $\{0, 1\}^{m_{\mathrm{clean}} \times n}$ by placing zeros on all coordinates outside $V[i]$. The total number of pools in Block 3 is $m_{\mathrm{clean,tot}} := \ell m_{\mathrm{clean}}$.

Clearly $G \in \{0, 1\}^{m \times n}$ is strictly non-adaptive, simple binary, and independent of $\sigma$.

---

## 3. Main Results

<a id="t1"></a>

**Theorem 1 (Exact IT Threshold in Polynomial Time for Sublinear Non-Adaptive QGT).**
*For every fixed sparsity exponent $\theta \in (0, 1)$ and every $\delta > 0$, there exist a polynomial-time randomized non-adaptive simple binary pooling design generating $G \in \{0, 1\}^{m \times n}$ (independent of $\sigma$, with each item included in each pool at most once) using for all sufficiently large $n$ at most*
$$
m \le (1 + \delta) \cdot 2 \frac{1 - \theta}{\theta} k
$$
*pools, where $k = \lfloor n^\theta \rfloor$, and a polynomial-time decoding algorithm that, given $G$ and the exact noiseless pooled counts $\hat{\sigma} = G \sigma \in \mathbb{Z}_{\ge 0}^m$ for a uniformly random $k$-sparse vector $\sigma \in \{0, 1\}^n$ (Hamming weight exactly $k$), outputs $\tilde{\sigma} = \sigma$ with probability at least $1-O(n^{-1})$ as $n \to \infty$.*

Probability includes the random design, virtual padding and support. The decoder may sample the virtual labels and virtual parts of rows locally since they are independent of the physical matrix and signal.

## 4. Method, Construction, and Evidence

### Sequential decoder

Given $G$, the exact pooled counts $\hat{\sigma} = G \sigma \in \mathbb{Z}_{\ge 0}^m$, and the known virtual labels $\sigma|_{V_{\mathrm{virt}}}$:

1. **Initialization:** Set $\tilde{\sigma}_y := \sigma_y$ for all $y \in V_{\mathrm{virt}}$, and set $k[q] := \hat{\sigma}_{A_q}$ for $q \in \{s, \dots, s+\ell-1\}$ and $k[q] := k_0$ for virtual $q$. For every pool $a \in F[q]$ in Block 1, form the virtual-augmented count
   $$
   \hat{\sigma}_a^{\mathrm{full}} := \hat{\sigma}_a + \sum_{y \in \partial a \cap V_{\mathrm{virt}}} \sigma_y = \sum_{y \in \partial a} \sigma_y.
   $$
   Define the deterministic scaling constants
   $$
   p_0 := \frac{d_0}{n_0}, \qquad
   \rho_0 := \frac{k/\ell}{n_0}, \qquad
   c_0 := m_{\mathrm{comp}} p_0, \qquad
   S_0 := \sqrt{c_0 d_0 \rho_0}, \qquad
   T_\alpha := \alpha \sqrt{\frac{m_1}{k}} \ln s.
   $$

2. **Sequential loop over real compartments $i = s, s+1, \dots, s+\ell-1$:**

   - **Spatially Coupled Thresholding:** For each $j \in \{0, 1, \dots, s-1\}$ and each pool $a \in F[i+j]$, compute the unexplained count from compartments $V[i], \dots, V[i+j]$ using the already-decoded compartments $V[i+j-s+1], \dots, V[i-1]$:
     $$
     U_a^{(i)} := \hat{\sigma}_a^{\mathrm{full}} - \sum_{q = i + j - s + 1}^{i - 1} \sum_{y \in \partial a \cap V[q]} \tilde{\sigma}_y.
     $$
     Compute the exact compartment-count baseline
     $$
     \bar{\mu}_{i,j} := (d_0 - 1)\frac{k[i]}{n_i - 1} + \sum_{q = i + 1}^{i + j} d_0 \frac{k[q]}{n_q}.
     $$
     For every item $x \in V[i]$, compute the standardized score
     $$
     N_x := \frac{1}{S_0} \sum_{j = 0}^{s - 1} \frac{1}{j + 1} \sum_{a \in \partial x \cap F[i+j]} \left(U_a^{(i)} - \bar{\mu}_{i,j}\right),
     $$
     and form the preliminary estimate $\tilde{\sigma}_i^{(0)} \in \{0, 1\}^{n_i}$ by setting $\tilde{\sigma}_x^{(0)} := \mathbf{1}\{N_x \ge T_\alpha\}$ for each $x \in V[i]$.

   - **Exact Local Rademacher-IHT Cleanup:** Let $y_{\mathrm{clean}, i} = B_i \sigma|_{V[i]} \in \mathbb{Z}_{\ge 0}^{m_{\mathrm{clean}}}$ be the Block-3 measurements on $V[i]$, and let $R_i := 2 B_i - \mathbf{1}_{m_{\mathrm{clean}}} \mathbf{1}_{n_i}^T \in \{-1, +1\}^{m_{\mathrm{clean}} \times n_i}$. Form the Rademacher residual vector
     $$
     z_i := 2\left(y_{\mathrm{clean}, i} - B_i \tilde{\sigma}_i^{(0)}\right) - \left(k[i] - \mathbf{1}_{n_i}^T \tilde{\sigma}_i^{(0)}\right) \mathbf{1}_{m_{\mathrm{clean}}} \in \mathbb{Z}^{m_{\mathrm{clean}}}.
     $$
     Since $k[i] = \mathbf{1}_{n_i}^T \sigma|_{V[i]}$, this satisfies the exact identity
     $$
     z_i = (2 B_i - \mathbf{1}\mathbf{1}^T)\left(\sigma|_{V[i]} - \tilde{\sigma}_i^{(0)}\right) = R_i r_i, \qquad r_i := \sigma|_{V[i]} - \tilde{\sigma}_i^{(0)} \in \{-1, 0, +1\}^{n_i}.
     $$
     Run Iterative Hard Thresholding (IHT) with sparsity $e_{\max}$ for $T := \lceil \log_2(4 \sqrt{n_i}) \rceil$ iterations starting from $x^{(0)} := 0 \in \mathbb{R}^{n_i}$:
     $$
     u^{(t)} := x^{(t)} + \frac{1}{m_{\mathrm{clean}}} R_i^T \left(z_i - R_i x^{(t)}\right), \qquad
     x^{(t+1)} := H_{e_{\max}}\!\left(u^{(t)}\right), \qquad t = 0, 1, \dots, T - 1,
     $$
     where $H_{e_{\max}}(u)$ retains the $e_{\max}$ entries of $u$ with largest absolute value (breaking ties arbitrarily by index) and sets all other entries to $0$. Round $x^{(T)}$ coordinatewise to the nearest integer to obtain $\hat{r}_i := \mathrm{round}(x^{(T)}) \in \mathbb{Z}^{n_i}$, and set
     $$
     \tilde{\sigma}_i := \tilde{\sigma}_i^{(0)} + \hat{r}_i \in \mathbb{Z}^{n_i}
     $$
     (clipping to $\{0, 1\}^{n_i}$ if any entry lies outside $\{0, 1\}$).

3. **Output:** Return $\tilde{\sigma} = (\tilde{\sigma}_s, \dots, \tilde{\sigma}_{s+\ell-1}) \in \{0, 1\}^n$.

**Polynomial running time.** Even recomputing each unexplained count from scratch visits at most $s$ windows per bulk row, for $O(s m_{\mathrm{SC}}\Gamma)$ work on incidences. Generating the subsets by random permutations, forming all baselines and accumulating the scores take polynomial time. Compare the rational numerator of the score with $S_0 T_\alpha$ approximated to absolute error $n^{-2}$. Since $S_0$ grows polynomially by Lemma 1, this changes the standardized cutoff by $o(1)$, absorbed by the strict exponent margins in Lemma 4. Sums of polynomially many fractions with polynomially bounded denominators have polynomial bit length.

The cleanup iteration uses a common denominator $m_{\mathrm{clean}}^t$ at step $t$. Each update multiplies the largest absolute numerator or denominator by at most a polynomial in $n$, including on failure events, since the matrices have bounded entries and polynomial dimensions. Thus $O(\log n)$ iterations need only $O(\log^2 n)$ bits per entry. Select the largest magnitudes by exact comparisons, breaking ties by index.

### Lemma 1 (Parameters, Scaling Exponents, and Pool Budget)

**Statement.** *For every fixed $\theta \in (0, 1)$ and $\delta \in (0, 1]$, there exists $n_1(\theta, \delta) \in \mathbb{N}$ such that for all $n \ge n_1(\theta, \delta)$:*
1. *$1 \le d_0 \le n_i / 2$ for all $i$, $d_0 / n_0 = \Theta(n^{-\beta_0})$, $c_0 = \Theta(n^{\beta_0})$, $d_0 \rho_0 = \Theta(n^{\beta_0})$, and $S_0 = \Theta(n^{\beta_0})$.*
2. *$\frac{c_0}{d_0 \rho_0} = \frac{m_1}{k}(1 + O(k^{-\varepsilon_3/2}))$, and $\frac{1}{2}\frac{m_1}{k}\ln s = (1 + \gamma)(1 - \theta)\ln n + O(1)$.*
3. *$K \le n_0 / 2$, $m_{\mathrm{clean}} \ge 1$, and the total number of pools satisfies*
   $$
   m = m_{\mathrm{SC}} + \ell + \ell m_{\mathrm{clean}} \le (1 + \delta) \cdot 2 \frac{1 - \theta}{\theta} k.
   $$

**Proof.**
Since $\theta \in (0, 1)$ and $\delta \in (0, 1]$, we have $0 < \varepsilon_2 < \varepsilon_3 \le 1/6$, $\varepsilon_1 = \frac{3}{4}\theta\varepsilon_3 < \theta/8 < 1/8$, and $\beta_0 = \varepsilon_0 = \frac{1}{4}\theta\varepsilon_3 > 0$.

1. Observe that $s = \Theta(n^{\theta(1-\varepsilon_3)})$, $\ell = \Theta(n^{\theta(1-\varepsilon_2)})$, and $n_0 = \Theta(n^{1 - \theta(1-\varepsilon_2)})$. Therefore
   $$
   d_0 = \left\lfloor \frac{n^{1-\varepsilon_1}}{2s} \right\rfloor = \Theta\!\left(n^{1 - \varepsilon_1 - \theta(1-\varepsilon_3)}\right) = \Theta\!\left(n^{1 - \theta + \beta_0}\right),
   $$
   which grows as a positive power of $n$ since $1 - \theta + \beta_0 > 0$. Moreover,
   $$
   \frac{d_0}{n_0} = \Theta\!\left(\frac{n^{1 - \theta + \beta_0}}{n^{1 - \theta + \theta\varepsilon_2}}\right) = \Theta\!\left(n^{\beta_0 - \theta\varepsilon_2}\right) = \Theta\!\left(n^{-\beta_0}\right),
   $$
   since $\theta\varepsilon_2 = \frac{1}{2}\theta\varepsilon_3 = 2\beta_0$. Hence $1 \le d_0 \le n_i/2$ for all sufficiently large $n$. Next, since $s/\ell = \Theta(k^{-(\varepsilon_3 - \varepsilon_2)}) = \Theta(k^{-\varepsilon_3/2}) = o(1)$ and $m_{\mathrm{comp}} = \lfloor m_1 / (\ell + s - 1) \rfloor = \frac{m_1}{\ell}(1 + O(k^{-\varepsilon_3/2}))$, we have
   $$
   c_0 = m_{\mathrm{comp}} \frac{d_0}{n_0} = \Theta\!\left(\frac{k}{\ell} \cdot n^{-\beta_0}\right) = \Theta\!\left(n^{\theta\varepsilon_2 - \beta_0}\right) = \Theta\!\left(n^{\beta_0}\right),
   $$
   and
   $$
   d_0 \rho_0 = d_0 \frac{k/\ell}{n_0} = \Theta\!\left(n^{-\beta_0} \cdot n^{\theta\varepsilon_2}\right) = \Theta\!\left(n^{\beta_0}\right),
   $$
   so $S_0 = \sqrt{c_0 d_0 \rho_0} = \Theta(n^{\beta_0})$.

2. Directly from the definitions, $d_0$ and $n_0$ cancel identically:
   $$
   \frac{c_0}{d_0 \rho_0} = \frac{m_{\mathrm{comp}} d_0 / n_0}{d_0 (k/\ell) / n_0} = \frac{m_{\mathrm{comp}} \ell}{k} = \frac{m_1}{k}\left(1 + O\!\left(k^{-\varepsilon_3/2}\right)\right).
   $$
   Since $m_1 = (1 + \delta/2) \cdot 2\frac{1-\theta}{\theta} k + O(1)$ and $\ln s = (1 - \varepsilon_3)\theta \ln n + O(1)$, we obtain
   $$
   \frac{1}{2}\frac{m_1}{k}\ln s = \left(1 + \frac{\delta}{2}\right)(1 - \varepsilon_3)(1 - \theta)\ln n + O(1) = (1 + \gamma)(1 - \theta)\ln n + O(1).
   $$

3. For Block 3, $e_{\max} = \max(2r, \lceil (k/\ell) n^{-0.4\eta} \rceil) \le 2r + 1 + (k/\ell) n^{-0.4\eta}$. Since $k/\ell = \Theta(n^{\theta\varepsilon_2})$ and $n_0 = \Theta(n^{1 - \theta + \theta\varepsilon_2})$, we have $K / n_0 = 3 e_{\max} / n_0 = O(n^{-(1-\theta) - 0.4\eta} + n^{-(1-\theta+\theta\varepsilon_2)}) = o(1)$, so $K \le n_0 / 2$ and $\ln(e n_0 / K) \le \ln(e n)$ for large $n$. Consequently,
   $$
   \ell m_{\mathrm{clean}} \le \ell \left(1 + 3 C_{\mathrm{RIP}} e_{\max} \ln(e n)\right)
   = O\!\left(\ell r \ln n + k n^{-0.4\eta} \ln n\right)
   = O\!\left(k^{1-\varepsilon_2} \ln n + k n^{-0.4\eta} \ln n\right) = o(k).
   $$
   Since $m_{\mathrm{SC}} \le m_1 \le (1 + \delta/2) m_{\inf}$ and $\ell = O(k^{1-\varepsilon_2}) = o(k)$, we conclude that for all sufficiently large $n$,
   $$
   m = m_{\mathrm{SC}} + \ell + \ell m_{\mathrm{clean}} \le \left(1 + \frac{\delta}{2}\right) m_{\inf} + o(k) \le (1 + \delta) \cdot 2 \frac{1 - \theta}{\theta} k. \qquad \square
   $$

---

### Lemma 2 (Compartment Defective-Count Concentration)

**Statement.** *Let $\mathcal{E}_\sigma$ be the event that for every real compartment $q \in \{s, \dots, s+\ell-1\}$,*
$$
\left| k[q] - \frac{k}{\ell} \right| \le \frac{k}{\ell} \, n^{-\theta\varepsilon_2 / 4}.
$$
*Then $\Pr(\mathcal{E}_\sigma^c) \le 2\ell \exp\big(-\Omega(n^{\theta\varepsilon_2/2})\big) = o(n^{-10})$.*

**Proof.**
Because $\sigma$ is a uniformly random $k$-sparse vector in $\{0, 1\}^n$, for each real compartment $q$ the count $k[q] = \sum_{x \in V[q]} \sigma_x$ follows the hypergeometric distribution $\mathrm{Hyp}(n, k, n_q)$ with mean $\mu_q := n_q k / n$. Since $|n_q - n/\ell| \le 1$, we have
$$
\left|\mu_q - \frac{k}{\ell}\right| \le \frac{k}{n} = O(n^{-(1-\theta)}) \le \frac{1}{2}\frac{k}{\ell} n^{-\theta\varepsilon_2/4}
$$
for all sufficiently large $n$ (as $\frac{k/\ell}{k/n} = n/\ell \ge n^{1-\theta}$ and $\theta\varepsilon_2/4 < \theta/48 < 1/48$, while $(k/\ell) n^{-\theta\varepsilon_2/4} = \Theta(n^{\frac{3}{4}\theta\varepsilon_2}) \to \infty$).

To compare sampling laws, give each population member weight $e^{\lambda}$ if defective and $1$ otherwise. The expected product for a uniform subset of fixed size is maximized at equal weights with the same sum. Indeed, averaging two weights preserves terms involving just one in aggregate and increases or preserves their product. Among maximizers on the compact nonnegative simplex choose one minimizing the sum of squares. Any unequal pair would contradict minimality. The equal-weight product is the moment generating function for independent draws. Thus, for every $\lambda \in \mathbb{R}$ and $X_q \sim \mathrm{Bin}(n_q, k/n)$,
$$
\mathbb{E}\!\left[e^{\lambda k[q]}\right] \le \mathbb{E}\!\left[e^{\lambda X_q}\right].
$$
Applying the standard multiplicative Chernoff bound for $\mathrm{Bin}(n_q, k/n)$ with $\xi := \frac{1}{2} n^{-\theta\varepsilon_2/4} \in (0, 1)$ (which uses only the MGF upper bound $\mathbb{E}[e^{\lambda X_q}] \le \exp(\mu_q (e^\lambda - 1))$) yields
$$
\Pr\!\left(|k[q] - \mu_q| \ge \xi \mu_q\right) \le 2 \exp\!\left(-\frac{\xi^2 \mu_q}{3}\right) = 2 \exp\!\left(-\Omega\!\left(n^{\theta\varepsilon_2/2}\right)\right).
$$
By the triangle inequality, $|k[q] - \mu_q| < \xi \mu_q$ implies $|k[q] - k/\ell| \le \frac{k}{\ell} n^{-\theta\varepsilon_2/4}$ for large $n$ (since $\mu_q = (k/\ell)(1 + O(\ell/n))$). A union bound over all $\ell \le n$ compartments gives $\Pr(\mathcal{E}_\sigma^c) \le 2\ell \exp(-\Omega(n^{\theta\varepsilon_2/2})) = o(n^{-10})$. Moreover, for every virtual right-padding compartment $q \in \{s+\ell, \dots, 2s+\ell-2\}$, the count $k[q] = k_0 = \lfloor k/\ell \rfloor$ deterministically satisfies $|k[q] - k/\ell| \le 1 \le \frac{k}{\ell} n^{-\theta\varepsilon_2/4}$ for all sufficiently large $n$, so the $\mathcal{E}_\sigma$ bound applies uniformly to all real and virtual compartments $q \ge s$. $\qquad \square$

---

### Lemma 3 (Private and Shared Pool Incidence Concentration)

Fix a real compartment $i \in \{s, \dots, s+\ell-1\}$, a realization of $\sigma$, and an ordered $r$-tuple $\mathbf{x} = (x_1, \dots, x_r)$ of $r$ distinct items in $V[i]$. For each offset $j \in \{0, 1, \dots, s-1\}$ and each pool $a \in F[i+j]$, let $S(a) := \partial a \cap \{x_1, \dots, x_r\}$. Partition the pools in $F[i+j]$ incident to $\mathbf{x}$ into:
- **Private pools of $x_u$:** $P_{u,j} := \{a \in F[i+j] : S(a) = \{x_u\}\}$, with count $D_{u,j}^{\mathrm{priv}} := |P_{u,j}|$.
- **Shared pools:** $P_{\mathrm{sh}, j} := \{a \in F[i+j] : |S(a)| \ge 2\}$, and $P_{u,j}^{\mathrm{sh}} := \{a \in P_{\mathrm{sh}, j} : x_u \in S(a)\}$, with count $D_{u,j}^{\mathrm{sh}} := |P_{u,j}^{\mathrm{sh}}|$.

Define the incidence concentration event $\mathcal{E}_{\mathrm{inc}} = \mathcal{E}_{\mathrm{inc}}(i, \mathbf{x})$ to be the intersection over all $u \in \{1, \dots, r\}$ and $j \in \{0, \dots, s-1\}$ of:
$$
\left| D_{u,j}^{\mathrm{priv}} - c_0 \right| \le n^{-\beta_0 / 4} c_0
\qquad \text{and} \qquad
D_{u,j}^{\mathrm{sh}} \le \tau_{\mathrm{sh}} := \left\lceil n^{\beta_0 / 2} \right\rceil.
$$

**Statement.** *For all sufficiently large $n$, uniformly over $i$, $\mathbf{x}$, and $\sigma$,*
$$
\Pr(\mathcal{E}_{\mathrm{inc}}^c | \sigma) \le \exp\!\left(-\Omega\!\left(n^{\beta_0 / 2}\right)\right) \ll n^{-r - 10}.
$$

**Proof.**
Since $G_{\mathrm{SC}}$ is independent of $\sigma$, the pools in $F[i+j]$ are i.i.d. For a single pool $a \in F[i+j]$:
- The probability that $a \in P_{u,j}$ is
  $$
  p_{\mathrm{priv}} := \frac{d_0}{n_i} \prod_{t=1}^{r-1} \left(1 - \frac{d_0 - 1}{n_i - t}\right) = \frac{d_0}{n_0}\left(1 + O\!\left(r n^{-\beta_0} + n_0^{-1}\right)\right) = p_0 \left(1 + O\!\left(n^{-\beta_0}\right)\right),
  $$
  because $n_0 - n_i \le 1$ and $d_0 / n_i = \Theta(n^{-\beta_0})$ by Lemma 1. Hence $D_{u,j}^{\mathrm{priv}} \sim \mathrm{Bin}(m_{\mathrm{comp}}, p_{\mathrm{priv}})$ has mean $\mu_{\mathrm{priv}} := m_{\mathrm{comp}} p_{\mathrm{priv}} = c_0 (1 + O(n^{-\beta_0}))$. For large $n$, $|\mu_{\mathrm{priv}} - c_0| \le \frac{1}{2} n^{-\beta_0/4} c_0$, so by the multiplicative Chernoff bound with deviation $\frac{1}{2} n^{-\beta_0/4}$,
  $$
  \Pr\!\left(|D_{u,j}^{\mathrm{priv}} - c_0| > n^{-\beta_0/4} c_0\right)
  \le \Pr\!\left(|D_{u,j}^{\mathrm{priv}} - \mu_{\mathrm{priv}}| > \frac{1}{2} n^{-\beta_0/4} \mu_{\mathrm{priv}}\right)
  \le 2 \exp\!\left(-\frac{n^{-\beta_0/2} \mu_{\mathrm{priv}}}{12}\right)
  = \exp\!\left(-\Omega\!\left(n^{\beta_0/2}\right)\right),
  $$
  since $\mu_{\mathrm{priv}} = \Theta(c_0) = \Theta(n^{\beta_0})$.
- By a union bound over the $r - 1$ other items in $\mathbf{x}$, the probability that $a \in P_{u,j}^{\mathrm{sh}}$ satisfies
  $$
  p_{\mathrm{sh}} := \Pr(a \in P_{u,j}^{\mathrm{sh}}) \le (r - 1) \frac{d_0(d_0 - 1)}{n_i(n_i - 1)} \le r \left(\frac{d_0}{n_i}\right)^2.
  $$
  Hence $D_{u,j}^{\mathrm{sh}} \sim \mathrm{Bin}(m_{\mathrm{comp}}, p_{\mathrm{sh}})$ has mean
  $$
  \mu_{\mathrm{sh}} := m_{\mathrm{comp}} p_{\mathrm{sh}} \le r c_0 \frac{d_0}{n_i} \cdot \frac{n_0}{n_i} = O(r),
  $$
  because $c_0 = \Theta(n^{\beta_0})$ and $d_0 / n_i = \Theta(n^{-\beta_0})$ cancel to $\Theta(1)$! Using the elementary binomial upper tail $\Pr(\mathrm{Bin}(m, p) \ge \tau) \le \binom{m}{\tau} p^\tau \le (e m p / \tau)^\tau$ with $\tau = \tau_{\mathrm{sh}} = \lceil n^{\beta_0/2} \rceil$, we obtain
  $$
  \Pr\!\left(D_{u,j}^{\mathrm{sh}} \ge \tau_{\mathrm{sh}}\right)
  \le \left(\frac{e \mu_{\mathrm{sh}}}{\tau_{\mathrm{sh}}}\right)^{\tau_{\mathrm{sh}}}
  = \exp\!\left(-\Omega\!\left(n^{\beta_0/2} \ln n\right)\right).
  $$

Union-bounding over all $r s \le r n$ pairs $(u, j)$ completes the proof. $\qquad \square$

---

### Lemma 4 (Elementary Hypergeometric MGF Bound and Concentration of $N_{x_u}^{\mathrm{priv}}$ and $N_{x_u}^{\mathrm{sh}}$)

Let $N_x^{\mathrm{oracle}}$ denote the preliminary score computed with exact prefix labels $\tilde{\sigma}_y = \sigma_y$ for all $y \in \bigcup_{q < i} V[q]$. For a fixed compartment $i$ and $r$-tuple $\mathbf{x} = (x_1, \dots, x_r)$ of distinct items in $V[i]$, decompose
$$
N_{x_u}^{\mathrm{oracle}} = N_{x_u}^{\mathrm{priv}} + N_{x_u}^{\mathrm{sh}},
$$
where
$$
N_{x_u}^{\mathrm{priv}} := \frac{1}{S_0} \sum_{j=0}^{s-1} \frac{1}{j+1} \sum_{a \in P_{u,j}} \left(U_a^{\mathrm{oracle}, (i)} - \bar{\mu}_{i,j}\right), \qquad
N_{x_u}^{\mathrm{sh}} := \frac{1}{S_0} \sum_{j=0}^{s-1} \frac{1}{j+1} \sum_{a \in P_{u,j}^{\mathrm{sh}}} \left(U_a^{\mathrm{oracle}, (i)} - \bar{\mu}_{i,j}\right).
$$
Let $\mathcal{F}_{\mathrm{inc}}$ denote the $\sigma$-algebra generated by $\sigma$ and the full incidence partition $\{S(a) : a \in \bigcup_{j=0}^{s-1} F[i+j]\}$ (i.e., which pools contain which subset of $\mathbf{x}$, without revealing any other neighbours of those pools).

**Claim 4A (Elementary Hypergeometric MGF Bound).** *If $H \sim \mathrm{Hyp}(N, K, d)$ with mean $\mu = d K / N$, then for every $\lambda \in [-1, 1]$,*
$$
\ln \mathbb{E}\!\left[e^{\lambda(H - \mu)}\right] \le \frac{\lambda^2}{2}\mu\left(1 + |\lambda|\right).
$$

**Proof of Claim 4A.**
Let $X \sim \mathrm{Bin}(d, p)$ with $p = K/N$, so $\mathbb{E}[X] = \mu$. By the averaging argument of Lemma 2, $\mathbb{E}[e^{\lambda H}] \le \mathbb{E}[e^{\lambda X}]$ for all $\lambda \in \mathbb{R}$. Using $\ln(1 + u) \le u$,
$$
\ln \mathbb{E}\!\left[e^{\lambda(H - \mu)}\right]
\le \ln \mathbb{E}\!\left[e^{\lambda(X - \mu)}\right]
= d \ln\!\left(1 + p(e^\lambda - 1)\right) - \lambda \mu
\le \mu\left(e^\lambda - 1 - \lambda\right).
$$
For $\lambda \in [-1, 1]$, Taylor's series gives
$$
e^\lambda - 1 - \lambda = \frac{\lambda^2}{2} + \sum_{t=3}^{\infty} \frac{\lambda^t}{t!}
\le \frac{\lambda^2}{2} + \frac{|\lambda|^3}{6}\sum_{t=0}^\infty \frac{1}{4^t}
= \frac{\lambda^2}{2}\left(1 + \frac{4}{9}|\lambda|\right)
\le \frac{\lambda^2}{2}\left(1 + |\lambda|\right). \qquad \square
$$

**Statement of Lemma 4.** *Define the shifted private-pool misclassification event*
$$
E_{x_u}^{\mathrm{priv}}(\zeta) :=
\begin{cases}
\left\{N_{x_u}^{\mathrm{priv}} \ge (\alpha - 2\zeta)\sqrt{\frac{m_1}{k}}\ln s\right\} & \text{if } \sigma_{x_u} = 0, \\
\left\{N_{x_u}^{\mathrm{priv}} \le (\alpha + 2\zeta)\sqrt{\frac{m_1}{k}}\ln s\right\} & \text{if } \sigma_{x_u} = 1.
\end{cases}
$$
*Then for all sufficiently large $n$, uniformly on the event $\mathcal{E}_\sigma \cap \mathcal{E}_{\mathrm{inc}}$:*
1. *(Conditional independence)* *The random variables $N_{x_1}^{\mathrm{priv}}, \dots, N_{x_r}^{\mathrm{priv}}$ are mutually independent conditional on $\mathcal{F}_{\mathrm{inc}}$.*
2. *(Shared-pool bound)* *For every $u \in \{1, \dots, r\}$,*
   $$
   \left|\mathbb{E}\!\left[N_{x_u}^{\mathrm{sh}} | \mathcal{F}_{\mathrm{inc}}\right]\right| \le \zeta \sqrt{\frac{m_1}{k}} \ln s,
   \qquad
   \Pr\!\left(\left| N_{x_u}^{\mathrm{sh}} - \mathbb{E}\!\left[N_{x_u}^{\mathrm{sh}} | \mathcal{F}_{\mathrm{inc}}\right] \right| \ge \zeta \sqrt{\frac{m_1}{k}} \ln s \;\Big|\; \mathcal{F}_{\mathrm{inc}}\right) \le 2\exp\!\left(-\Omega\!\left(n^{\beta_0/2}\ln s\right)\right) \ll n^{-r-10}.
   $$
3. *(Private-pool misclassification probability)* *For every $u \in \{1, \dots, r\}$,*
   $$
   \Pr\!\left(E_{x_u}^{\mathrm{priv}}(\zeta) \;\Big|\; \mathcal{F}_{\mathrm{inc}}\right) \le
   \begin{cases}
   n^{-(1 - \theta) - 0.9\eta} & \text{if } \sigma_{x_u} = 0, \\
   n^{-0.9\eta} & \text{if } \sigma_{x_u} = 1.
   \end{cases}
   $$

**Proof.**
Condition on $\mathcal{F}_{\mathrm{inc}}$ on the event $\mathcal{E}_\sigma \cap \mathcal{E}_{\mathrm{inc}}$.

1. *Conditional independence:* Because each pool $a \in F[i+j]$ independently draws $d_0$ neighbours from each compartment $V[q]$, conditioning on $S(a) = \partial a \cap \{x_1, \dots, x_r\}$ leaves the remaining $d_0 - |S(a)|$ neighbours of $a$ in $V[i]$ uniformly distributed without replacement on $V[i] \setminus \{x_1, \dots, x_r\}$, and leaves the $d_0$ neighbours of $a$ in each $V[q]$ ($q \in \{i+1, \dots, i+j\}$) uniformly distributed without replacement on $V[q]$, **mutually independently across all pools $a$ and all compartments $q$**. Because the sets $\{P_{1,j}\}, \dots, \{P_{r,j}\}$ are pairwise disjoint, $N_{x_1}^{\mathrm{priv}}, \dots, N_{x_r}^{\mathrm{priv}}$ are functions of disjoint collections of conditionally independent random variables, hence are conditionally mutually independent given $\mathcal{F}_{\mathrm{inc}}$.

2. *Shared-pool mean and tail:* For each pool $a \in P_{u,j}^{\mathrm{sh}}$ with $s_a := |S(a)| \in \{2, \dots, r\}$,
   $$
   U_a^{\mathrm{oracle}, (i)} = \sum_{x \in S(a)} \sigma_x + H_{a,i} + \sum_{q = i + 1}^{i + j} H_{a,q},
   $$
   where $H_{a,i} \sim \mathrm{Hyp}(n_i - r, k[i] - \sum_{v=1}^r \sigma_{x_v}, d_0 - s_a)$ and $H_{a,q} \sim \mathrm{Hyp}(n_q, k[q], d_0)$ ($q > i$) are mutually independent. The conditional mean shift is
   $$
   \left|\mathbb{E}\!\left[U_a^{\mathrm{oracle}, (i)} - \bar{\mu}_{i,j} | \mathcal{F}_{\mathrm{inc}}\right]\right|
   = \left|\sum_{x \in S(a)} \sigma_x + (d_0 - s_a)\frac{k[i] - \sum_{v=1}^r \sigma_{x_v}}{n_i - r} - (d_0 - 1)\frac{k[i]}{n_i - 1}\right|
   \le s_a + (s_a - 1)\frac{k[i]}{n_i - 1} + (d_0 - s_a)\frac{2r}{n_i - r} \le 2r
   $$
   for all sufficiently large $n$. Summing over $j = 0, \dots, s-1$ and $a \in P_{u,j}^{\mathrm{sh}}$ using $D_{u,j}^{\mathrm{sh}} \le \tau_{\mathrm{sh}} = \lceil n^{\beta_0/2} \rceil$ and $H_s := \sum_{j=0}^{s-1} \frac{1}{j+1} = \ln s + O(1)$, we obtain
   $$
   \left|\mathbb{E}\!\left[N_{x_u}^{\mathrm{sh}} | \mathcal{F}_{\mathrm{inc}}\right]\right|
   \le \frac{2r \tau_{\mathrm{sh}} H_s}{S_0}
   = O\!\left(r n^{-\beta_0 / 2} \ln s\right)
   \le \zeta \sqrt{\frac{m_1}{k}} \ln s
   $$
   for large $n$.

   For the tail, let $\Delta_{\mathrm{sh}} := \zeta \sqrt{m_1/k} \ln s = \Theta(\ln s)$. For each $a \in P_{u,j}^{\mathrm{sh}}$, the sum of means of the Hypergeometric variables $H_{a,i}, H_{a,i+1}, \dots, H_{a,i+j}$ is at most $(j+1) d_0 \rho_0 (1 + o(1))$ on $\mathcal{E}_\sigma$. Define the variance proxy
   $$
   V_{\mathrm{sh}}^* := \frac{2 \tau_{\mathrm{sh}} H_s}{c_0} = \Theta\!\left(n^{-\beta_0/2} \ln s\right),
   $$
   so that on $\mathcal{E}_\sigma \cap \mathcal{E}_{\mathrm{inc}}$,
   $$
   \sum_{j=0}^{s-1} \sum_{a \in P_{u,j}^{\mathrm{sh}}} \frac{1}{(j+1)^2 S_0^2}\left(\mathbb{E}[H_{a,i}] + \sum_{q=i+1}^{i+j} \mathbb{E}[H_{a,q}]\right)
   \le \sum_{j=0}^{s-1} \frac{\tau_{\mathrm{sh}} (j+1) d_0 \rho_0 (1 + o(1))}{(j+1)^2 c_0 d_0 \rho_0}
   \le V_{\mathrm{sh}}^*
   $$
   for large $n$. Set $t := \pm \frac{\Delta_{\mathrm{sh}}}{2 V_{\mathrm{sh}}^*} = \pm \Theta(n^{\beta_0/2})$. For every $j \ge 0$, the effective MGF parameter on every Hypergeometric summand satisfies
   $$
   \frac{|t|}{(j+1) S_0} \le \frac{|t|}{S_0} = \Theta\!\left(n^{-\beta_0/2}\right) \le \frac{1}{2}
   $$
   for large $n$. Applying Claim 4A to each independent Hypergeometric summand yields
   $$
   \ln \mathbb{E}\!\left[e^{t (N_{x_u}^{\mathrm{sh}} - \mathbb{E}[N_{x_u}^{\mathrm{sh}} | \mathcal{F}_{\mathrm{inc}}])} \;\Big|\; \mathcal{F}_{\mathrm{inc}}\right]
   \le \frac{t^2}{2}\left(1 + \frac{1}{2}\right) V_{\mathrm{sh}}^*
   = \frac{3}{4} t^2 V_{\mathrm{sh}}^*.
   $$
   By Markov's inequality on both signs of $t$,
   $$
   \Pr\!\left(\left|N_{x_u}^{\mathrm{sh}} - \mathbb{E}\!\left[N_{x_u}^{\mathrm{sh}} | \mathcal{F}_{\mathrm{inc}}\right]\right| \ge \Delta_{\mathrm{sh}} \;\Big|\; \mathcal{F}_{\mathrm{inc}}\right)
   \le 2 \exp\!\left(-|t| \Delta_{\mathrm{sh}} + \frac{3}{4} t^2 V_{\mathrm{sh}}^*\right)
   = 2 \exp\!\left(-\frac{5}{16}\frac{\Delta_{\mathrm{sh}}^2}{V_{\mathrm{sh}}^*}\right)
   = 2 \exp\!\left(-\Omega\!\left(n^{\beta_0/2} \ln s\right)\right).
   $$

3. *Private-pool mean and tail:* For each pool $a \in P_{u,j}$, $S(a) = \{x_u\}$, so
   $$
   U_a^{\mathrm{oracle}, (i)} - \bar{\mu}_{i,j} = \sigma_{x_u} + \left(H_{a,i} - (d_0 - 1)\frac{k[i]}{n_i - 1}\right) + \sum_{q=i+1}^{i+j} \left(H_{a,q} - d_0 \frac{k[q]}{n_q}\right),
   $$
   where $H_{a,i} \sim \mathrm{Hyp}(n_i - r, k[i] - \sum_{v=1}^r \sigma_{x_v}, d_0 - 1)$ and $H_{a,q} \sim \mathrm{Hyp}(n_q, k[q], d_0)$ are mutually independent. The bias from excluding $\{x_1, \dots, x_r\} \setminus \{x_u\}$ is
   $$
   \left|\mathbb{E}[H_{a,i} | \mathcal{F}_{\mathrm{inc}}] - (d_0 - 1)\frac{k[i]}{n_i - 1}\right|
   = (d_0 - 1)\left|\frac{(r-1)k[i] - (n_i - 1)\sum_{v=1}^r \sigma_{x_v}}{(n_i - r)(n_i - 1)}\right|
   \le \frac{2r d_0}{n_i - r} = O\!\left(r n^{-\beta_0}\right).
   $$
   On $\mathcal{E}_{\mathrm{inc}}$, $D_{u,j}^{\mathrm{priv}} = c_0 (1 + O(n^{-\beta_0/4}))$, and by Lemma 1, $\frac{c_0}{S_0} = \sqrt{\frac{c_0}{d_0 \rho_0}} = \sqrt{\frac{m_1}{k}}(1 + O(k^{-\varepsilon_3/2}))$. Summing over $j = 0, \dots, s-1$ therefore gives
   $$
   \mathbb{E}\!\left[N_{x_u}^{\mathrm{priv}} | \mathcal{F}_{\mathrm{inc}}\right] = \sigma_{x_u} \sqrt{\frac{m_1}{k}} \ln s \cdot (1 + o(1)) + o\!\left(\sqrt{\frac{m_1}{k}} \ln s\right).
   $$
   In particular, for all sufficiently large $n$:
   - If $\sigma_{x_u} = 0$, then $E_{x_u}^{\mathrm{priv}}(\zeta)$ implies $N_{x_u}^{\mathrm{priv}} - \mathbb{E}[N_{x_u}^{\mathrm{priv}} | \mathcal{F}_{\mathrm{inc}}] \ge \Delta_0 := (\alpha - 3\zeta)\sqrt{\frac{m_1}{k}}\ln s$.
   - If $\sigma_{x_u} = 1$, then $E_{x_u}^{\mathrm{priv}}(\zeta)$ implies $\mathbb{E}[N_{x_u}^{\mathrm{priv}} | \mathcal{F}_{\mathrm{inc}}] - N_{x_u}^{\mathrm{priv}} \ge \Delta_1 := (1 - \alpha - 3\zeta)\sqrt{\frac{m_1}{k}}\ln s$.

   Let $V_{\mathrm{priv}} := \sum_{j=0}^{s-1} \sum_{a \in P_{u,j}} \frac{1}{(j+1)^2 S_0^2} \big(\mathbb{E}[H_{a,i} | \mathcal{F}_{\mathrm{inc}}] + \sum_{q=i+1}^{i+j} \mathbb{E}[H_{a,q} | \mathcal{F}_{\mathrm{inc}}]\big)$. On $\mathcal{E}_\sigma \cap \mathcal{E}_{\mathrm{inc}}$, every $\mathbb{E}[H_{a,q}] = d_0 \rho_0 (1 + O(n^{-\theta\varepsilon_2/4} + n^{-\beta_0}))$ and $D_{u,j}^{\mathrm{priv}} = c_0 (1 + O(n^{-\beta_0/4}))$, whence
   $$
   V_{\mathrm{priv}} = \sum_{j=0}^{s-1} \frac{c_0 (j+1) d_0 \rho_0}{(j+1)^2 c_0 d_0 \rho_0} (1 + o(1)) = \ln s \cdot (1 + o(1)).
   $$
   For $\sigma_{x_u} = 0$ (respectively $\sigma_{x_u} = 1$), apply Claim 4A with $\lambda = +\frac{\Delta_0}{V_{\mathrm{priv}}}$ (respectively $\lambda = -\frac{\Delta_1}{V_{\mathrm{priv}}}$). Since $\Delta_0, \Delta_1 = \Theta(\ln s)$ and $V_{\mathrm{priv}} = \Theta(\ln s)$, we have $|\lambda| = \Theta(1)$, so the effective MGF parameter on every Hypergeometric summand is $\frac{|\lambda|}{(j+1)S_0} \le \frac{|\lambda|}{S_0} = O(n^{-\beta_0}) = o(1)$. By Claim 4A and Markov's inequality:
   - For $\sigma_{x_u} = 0$:
     $$
     \Pr\!\left(E_{x_u}^{\mathrm{priv}}(\zeta) \;\Big|\; \mathcal{F}_{\mathrm{inc}}\right)
     \le \exp\!\left(-\frac{\Delta_0^2}{2 V_{\mathrm{priv}}}(1 - o(1))\right)
     = \exp\!\left(-(\alpha - 3\zeta)^2 \cdot \frac{1}{2}\frac{m_1}{k}\ln s \cdot (1 - o(1))\right).
     $$
     Check the exponent using $\zeta = \frac{0.05\,\gamma^2}{16(1+\gamma)^2}$ and $\alpha \in (1/2, 1)$:
     $$
     (\alpha - 3\zeta)^2 (1+\gamma)(1-\theta)
     \ge \left(\alpha^2 - 6\alpha\zeta\right)(1+\gamma)(1-\theta)
     \ge \left(\alpha^2(1+\gamma) - 6(1+\gamma)\zeta\right)(1-\theta).
     $$
     Since $6(1+\gamma)\zeta = \frac{0.3\,\gamma^2}{16(1+\gamma)} = \frac{0.3}{4}\cdot\frac{\gamma^2}{4(1+\gamma)} < 0.08 \frac{\gamma^2}{4(1+\gamma)}$, we get
     $$
     (\alpha - 3\zeta)^2 (1+\gamma)(1-\theta) > (1 - \theta) + 0.92\,\eta.
     $$
     Combined with Lemma 1(2) ($\frac{1}{2}\frac{m_1}{k}\ln s = (1+\gamma)(1-\theta)\ln n + O(1)$), this yields $\Pr(E_{x_u}^{\mathrm{priv}}(\zeta) | \mathcal{F}_{\mathrm{inc}}) \le n^{-(1-\theta) - 0.9\eta}$ for all sufficiently large $n$.
   - For $\sigma_{x_u} = 1$:
     $$
     (1 - \alpha - 3\zeta)^2 (1+\gamma)(1-\theta)
     \ge \left((1-\alpha)^2 - 6(1-\alpha)\zeta\right)(1+\gamma)(1-\theta).
     $$
     Since $1 - \alpha = \frac{\gamma}{2(1+\gamma)}$ and $\gamma \le 1/4$, we have
     $$
     6(1-\alpha)(1+\gamma)\zeta = 3\gamma \cdot \frac{0.05\,\gamma^2}{16(1+\gamma)^2} = \frac{0.15\,\gamma}{4(1+\gamma)} \cdot \frac{\gamma^2}{4(1+\gamma)} < 0.01\,\frac{\gamma^2}{4(1+\gamma)},
     $$
     so $(1 - \alpha - 3\zeta)^2 (1+\gamma)(1-\theta) > 0.99\,\eta$. Hence $\Pr(E_{x_u}^{\mathrm{priv}}(\zeta) | \mathcal{F}_{\mathrm{inc}}) \le n^{-0.9\eta}$ for all sufficiently large $n$. $\qquad \square$

---

### Lemma 5 ($r$-th Falling Factorial Moment and Preliminary Compartment Error Tail)

For each real compartment $i \in \{s, \dots, s+\ell-1\}$, let
$$
e_i^{\mathrm{oracle}} := \sum_{x \in V[i]} \mathbf{1}\!\left\{\mathbf{1}\{N_x^{\mathrm{oracle}} \ge T_\alpha\} \neq \sigma_x\right\}
$$
be the number of preliminary errors in compartment $i$ when the prefix labels $\sigma|_{\bigcup_{q < i} V[q]}$ are exact.

**Statement.** *For all sufficiently large $n$ and every realization of $\sigma$ satisfying $\mathcal{E}_\sigma$,*
$$
\Pr\!\left(e_i^{\mathrm{oracle}} \ge e_{\max} \;\Big|\; \sigma\right) = O(n^{-3}) \qquad \text{for every } i \in \{s, \dots, s+\ell-1\}.
$$
*Consequently, the event $\mathcal{E}_{\mathrm{prelim}} := \bigcap_{i=s}^{s+\ell-1} \{e_i^{\mathrm{oracle}} < e_{\max}\}$ satisfies $\Pr(\mathcal{E}_{\mathrm{prelim}}^c | \sigma) = O(\ell n^{-3}) = O(n^{-2})$ on $\mathcal{E}_\sigma$.*

**Proof.**
Fix $i \in \{s, \dots, s+\ell-1\}$ and $\sigma \in \mathcal{E}_\sigma$. For any ordered $r$-tuple $\mathbf{x} = (x_1, \dots, x_r)$ of distinct items in $V[i]$, let $E_{x_u} := \{\mathbf{1}\{N_{x_u}^{\mathrm{oracle}} \ge T_\alpha\} \neq \sigma_{x_u}\}$. On the event $\mathcal{E}_{\mathrm{inc}}$, if $|N_{x_u}^{\mathrm{sh}} - \mathbb{E}[N_{x_u}^{\mathrm{sh}} | \mathcal{F}_{\mathrm{inc}}]| < \zeta\sqrt{m_1/k}\ln s$, then by Lemma 4(2), $|N_{x_u}^{\mathrm{sh}}| < 2\zeta\sqrt{m_1/k}\ln s$, so $E_{x_u} \subseteq E_{x_u}^{\mathrm{priv}}(\zeta)$. Therefore,
$$
\Pr\!\left(\bigcap_{u=1}^r E_{x_u} \;\Big|\; \sigma\right)
\le \Pr(\mathcal{E}_{\mathrm{inc}}^c | \sigma)
+ \mathbb{E}\!\left[\mathbf{1}_{\mathcal{E}_{\mathrm{inc}}} \left(\sum_{u=1}^r \Pr\!\left(\left|N_{x_u}^{\mathrm{sh}} - \mathbb{E}[N_{x_u}^{\mathrm{sh}} | \mathcal{F}_{\mathrm{inc}}]\right| \ge \zeta\sqrt{\frac{m_1}{k}}\ln s \;\Big|\; \mathcal{F}_{\mathrm{inc}}\right)
+ \Pr\!\left(\bigcap_{u=1}^r E_{x_u}^{\mathrm{priv}}(\zeta) \;\Big|\; \mathcal{F}_{\mathrm{inc}}\right)\right) \;\Big|\; \sigma\right].
$$
By Lemma 3 and Lemma 4(2), the first two error terms are at most $n^{-r-9}$ for large $n$. By Lemma 4(1) (conditional independence) and Lemma 4(3), on $\mathcal{E}_\sigma \cap \mathcal{E}_{\mathrm{inc}}$,
$$
\Pr\!\left(\bigcap_{u=1}^r E_{x_u}^{\mathrm{priv}}(\zeta) \;\Big|\; \mathcal{F}_{\mathrm{inc}}\right)
= \prod_{u=1}^r \Pr\!\left(E_{x_u}^{\mathrm{priv}}(\zeta) \;\Big|\; \mathcal{F}_{\mathrm{inc}}\right)
\le \prod_{u=1}^r \left(n^{-(1-\theta) - 0.9\eta}\right)^{1 - \sigma_{x_u}} \left(n^{-0.9\eta}\right)^{\sigma_{x_u}}.
$$
Let $(m)_r := m(m-1)\cdots(m-r+1)$ denote the $r$-th falling factorial. Summing over all ordered $r$-tuples $(x_1, \dots, x_r)$ of distinct items in $V[i]$ gives
$$
\mathbb{E}\!\left[(e_i^{\mathrm{oracle}})_r | \sigma\right]
= \sum_{\substack{x_1, \dots, x_r \in V[i] \\ \text{distinct}}} \Pr\!\left(\bigcap_{u=1}^r E_{x_u} \;\Big|\; \sigma\right)
\le n_i^r n^{-r-9} + \sum_{x_1, \dots, x_r \in V[i]} \prod_{u=1}^r \left(n^{-(1-\theta) - 0.9\eta}\right)^{1 - \sigma_{x_u}} \left(n^{-0.9\eta}\right)^{\sigma_{x_u}}.
$$
The second sum factors exactly as
$$
\left((n_i - k[i])\, n^{-(1-\theta) - 0.9\eta} + k[i]\, n^{-0.9\eta}\right)^r.
$$
On $\mathcal{E}_\sigma$, $k[i] = (k/\ell)(1 + o(1))$ and $n_i n^{-(1-\theta)} = (n/\ell)(1+o(1)) n^{-(1-\theta)} = (k/\ell)(1 + o(1))$, so for large $n$,
$$
(n_i - k[i])\, n^{-(1-\theta) - 0.9\eta} + k[i]\, n^{-0.9\eta} \le 3 \frac{k}{\ell} n^{-0.9\eta}.
$$
Hence
$$
\mathbb{E}\!\left[(e_i^{\mathrm{oracle}})_r | \sigma\right] \le n^{-9} + \left(3 \frac{k}{\ell} n^{-0.9\eta}\right)^r.
$$
Now apply Markov's inequality to the non-negative monotone function $m \mapsto (m)_r$ at $m = e_{\max}$. Because $e_{\max} \ge 2r$, we have $e_{\max} - t \ge \frac{1}{2} e_{\max}$ for all $0 \le t \le r - 1$, so $(e_{\max})_r \ge (e_{\max}/2)^r$. Moreover, $e_{\max} \ge \frac{k}{\ell} n^{-0.4\eta}$. Therefore,
$$
\Pr\!\left(e_i^{\mathrm{oracle}} \ge e_{\max} \;\Big|\; \sigma\right)
\le \frac{\mathbb{E}\!\left[(e_i^{\mathrm{oracle}})_r | \sigma\right]}{(e_{\max})_r}
\le n^{-9} + \left(\frac{6 (k/\ell) n^{-0.9\eta}}{(k/\ell) n^{-0.4\eta}}\right)^r
= n^{-9} + \left(6 n^{-0.5\eta}\right)^r.
$$
Since $r = \lceil 6/\eta \rceil$ is a fixed constant, $0.5 \eta r \ge 3$, so $(6 n^{-0.5\eta})^r \le 6^r n^{-3} = O(n^{-3})$. A union bound over all $\ell \le n$ compartments gives $\Pr(\mathcal{E}_{\mathrm{prelim}}^c | \sigma) = O(\ell n^{-3}) = O(n^{-2})$. $\qquad \square$

---

### Lemma 6 (Self-Contained Rademacher RIP and Exact IHT Recovery of Integer Residuals)

For each real compartment $i \in \{s, \dots, s+\ell-1\}$, let $\Phi_i := \frac{1}{\sqrt{m_{\mathrm{clean}}}} R_i \in \{-m_{\mathrm{clean}}^{-1/2}, +m_{\mathrm{clean}}^{-1/2}\}^{m_{\mathrm{clean}} \times n_i}$, where $R_i = 2 B_i - \mathbf{1}\mathbf{1}^T$ has i.i.d. uniform $\{-1, +1\}$ (Rademacher) entries. We say $\Phi_i$ satisfies $\mathrm{RIP}(K, \delta_{\mathrm{RIP}})$ if
$$
(1 - \delta_{\mathrm{RIP}}) \|v\|_2^2 \le \|\Phi_i v\|_2^2 \le (1 + \delta_{\mathrm{RIP}}) \|v\|_2^2
$$
for every $K$-sparse vector $v \in \mathbb{R}^{n_i}$.

**Statement.**
1. *(Rademacher RIP)* *Let $\mathcal{E}_{\mathrm{RIP}}$ be the event that $\Phi_i$ satisfies $\mathrm{RIP}(3 e_{\max}, 1/4)$ simultaneously for every $i \in \{s, \dots, s+\ell-1\}$. For all sufficiently large $n$, $\Pr(\mathcal{E}_{\mathrm{RIP}}^c) \le 2 \ell n^{-2} \le 2 n^{-1}$.*
2. *(Exact IHT Recovery)* *Deterministically, whenever $\Phi_i$ satisfies $\mathrm{RIP}(3 e_{\max}, 1/4)$ and $r_i \in \{-1, 0, +1\}^{n_i}$ has $\|r_i\|_0 \le e_{\max}$, the local IHT iteration with $z_i = R_i r_i$ satisfies*
   $$
   \|x^{(t+1)} - r_i\|_2 \le \frac{1}{2} \|x^{(t)} - r_i\|_2 \qquad \text{for all } t \ge 0.
   $$
   *In particular, after $T = \lceil \log_2(4 \sqrt{n_i}) \rceil$ iterations, $\|x^{(T)} - r_i\|_\infty \le 1/4 < 1/2$, so coordinatewise nearest-integer rounding recovers $\hat{r}_i = r_i$ **exactly**.*

**Proof.**

#### Part 1: Self-Contained Proof of Rademacher RIP

Fix a compartment $i$ and abbreviate $m_c := m_{\mathrm{clean}}$ and $K := 3 e_{\max}$.

**Step 1a (Single-vector concentration).** Fix a unit vector $v \in \mathbb{R}^{n_i}$ ($\|v\|_2 = 1$). Write $\|\Phi_i v\|_2^2 = \frac{1}{m_c} \sum_{a=1}^{m_c} X_a^2$, where $X_a = \sum_{j=1}^{n_i} (R_i)_{a,j} v_j$ are i.i.d. Rademacher sums. Fix $\varepsilon \in (0, 1/2)$.

- *Upper tail:* For any $t \in (0, 1/2)$, introduce an independent standard normal $g \sim \mathcal{N}(0, 1)$ and use $\mathbb{E}_g[e^{\sqrt{2t}\, g X_a}] = e^{t X_a^2}$. Taking expectations over $R_i$ first and using $\cosh(u) \le e^{u^2/2}$ for all $u \in \mathbb{R}$:
  $$
  \mathbb{E}\!\left[e^{t X_a^2}\right]
  = \mathbb{E}_g\!\left[\prod_{j=1}^{n_i} \cosh\!\left(\sqrt{2t}\, g v_j\right)\right]
  \le \mathbb{E}_g\!\left[e^{t g^2 \sum_{j=1}^{n_i} v_j^2}\right]
  = \mathbb{E}_g\!\left[e^{t g^2}\right]
  = (1 - 2t)^{-1/2}.
  $$
  Choosing $t = \frac{\varepsilon}{2(1+\varepsilon)} \in (0, 1/6)$ and applying Markov's inequality gives
  $$
  \Pr\!\left(\|\Phi_i v\|_2^2 \ge 1 + \varepsilon\right)
  \le \exp\!\left(m_c \left(-t(1+\varepsilon) - \frac{1}{2}\ln(1 - 2t)\right)\right)
  = \exp\!\left(-\frac{m_c}{2}\left(\varepsilon - \ln(1 + \varepsilon)\right)\right)
  \le \exp\!\left(-\frac{m_c \varepsilon^2}{6}\right),
  $$
  where the last inequality uses $\varepsilon - \ln(1+\varepsilon) \ge \frac{\varepsilon^2}{2} - \frac{\varepsilon^3}{3} \ge \frac{\varepsilon^2}{3}$ for $\varepsilon \in (0, 1/2)$.

- *Lower tail:* Note that $\mathbb{E}[X_a^2] = \sum_j v_j^2 = 1$ and $\mathbb{E}[X_a^4] = \sum_j v_j^4 + 6 \sum_{j < l} v_j^2 v_l^2 \le 3(\sum_j v_j^2)^2 = 3$. For every $u \ge 0$, $e^{-u} \le 1 - u + \frac{u^2}{2}$, so for any $t > 0$,
  $$
  \mathbb{E}\!\left[e^{-t X_a^2}\right]
  \le 1 - t \mathbb{E}[X_a^2] + \frac{t^2}{2}\mathbb{E}[X_a^4]
  \le 1 - t + \frac{3}{2} t^2
  \le \exp\!\left(-t + \frac{3}{2} t^2\right).
  $$
  Choosing $t = \varepsilon / 3$ and applying Markov's inequality gives
  $$
  \Pr\!\left(\|\Phi_i v\|_2^2 \le 1 - \varepsilon\right)
  \le \exp\!\left(m_c \left(t(1-\varepsilon) - t + \frac{3}{2} t^2\right)\right)
  = \exp\!\left(-\frac{m_c \varepsilon^2}{6}\right).
  $$
Combining both tails, $\Pr(|\|\Phi_i v\|_2^2 - 1| \ge \varepsilon) \le 2 \exp(-m_c \varepsilon^2 / 6)$ for all $\varepsilon \in (0, 1/2)$.

**Step 1b ($\tau$-net and union bound over $K$-sparse subspaces).** Fix a support $T \subseteq \{1, \dots, n_i\}$ of size $|T| = K$, and let $S_T := \{v \in \mathbb{R}^{n_i} : \mathrm{supp}(v) \subseteq T, \; \|v\|_2 = 1\}$. Choose a maximal $\tau$-separated subset $\mathcal{N}_T \subset S_T$ with $\tau := 1/4$. Then $\mathcal{N}_T$ is a $\tau$-net of $S_T$, and the open balls of radius $\tau/2$ around points of $\mathcal{N}_T$ are disjoint and contained in the ball of radius $1 + \tau/2$ in $\mathbb{R}^K$, so by volume comparison:
$$
|\mathcal{N}_T| \le \left(\frac{1 + \tau/2}{\tau/2}\right)^K = \left(1 + \frac{2}{\tau}\right)^K = 9^K.
$$
Suppose that $|\|\Phi_i w\|_2^2 - 1| \le \varepsilon$ for all $w \in \mathcal{N}_T$, where $\varepsilon := 1/8$. Let $M_T := \sup_{v \in S_T} |\|\Phi_i v\|_2^2 - 1|$. For any $v \in S_T$, pick $w \in \mathcal{N}_T$ with $\|v - w\|_2 \le \tau$. Note that for any $u_1, u_2 \in \mathbb{R}^K$ supported on $T$, the bilinear form $\langle \Phi_i u_1, \Phi_i u_2 \rangle - \langle u_1, u_2 \rangle = \langle (\Phi_{i,T}^T \Phi_{i,T} - I_K) u_1, u_2 \rangle$ has operator norm $M_T$, so
$$
\left|\|\Phi_i v\|_2^2 - 1\right|
\le \left|\|\Phi_i w\|_2^2 - 1\right| + \left|\langle (\Phi_{i,T}^T \Phi_{i,T} - I_K)(v - w), v + w \rangle\right|
\le \varepsilon + M_T \cdot \tau \cdot 2
= \varepsilon + \frac{1}{2} M_T.
$$
Taking the supremum over $v \in S_T$ yields $M_T \le 2\varepsilon = 1/4$.

Now union-bound over all $\binom{n_i}{K} \le (e n_0 / K)^K$ supports $T$ and all $w \in \mathcal{N}_T$:
$$
\Pr\!\left(\Phi_i \text{ fails } \mathrm{RIP}(K, 1/4)\right)
\le \left(\frac{e n_0}{K}\right)^K \cdot 9^K \cdot 2 \exp\!\left(-\frac{m_c \varepsilon^2}{6}\right)
= 2 \exp\!\left(K \ln\!\left(\frac{e n_0}{K}\right) + K \ln 9 - \frac{m_c}{384}\right).
$$
Since $K \le n_0 / 2$ (Lemma 1(3)), we have $\ln(e n_0 / K) \ge \ln(2e) > 1.69$, so $\ln 9 < 2.2 < 2 \ln(e n_0 / K)$. Moreover, checking both branches of $e_{\max} = \max(2r, \lceil (k/\ell) n^{-0.4\eta} \rceil)$: if $K = 6r$, then $e n_0 / K = \Theta(n^{1-\theta+\theta\varepsilon_2})$; if $K = 3\lceil (k/\ell) n^{-0.4\eta} \rceil$, then $e n_0 / K = \Theta(n^{1-\theta+0.4\eta})$; in both cases $\ln(e n_0 / K) \ge (1-\theta)\ln n - o(\ln n)$. Combining this with $K \ge 6r$ and the uniform bound $r(1-\theta) \ge 480$ from Section 2.1, for large $n$:
$$
K \ln\!\left(\frac{e n_0}{K}\right) \ge 6r \ln\!\left(\frac{e n_0}{K}\right)
\ge 6r \left((1 - \theta)\ln n - o(\ln n)\right)
\ge 2000 \ln n \ge \ln n.
$$
Because $m_c = \lceil C_{\mathrm{RIP}} K \ln(e n_0 / K) \rceil$ with $C_{\mathrm{RIP}} = 1920 = 5 \times 384$, we obtain
$$
K \ln\!\left(\frac{e n_0}{K}\right) + K \ln 9 - \frac{m_c}{384}
\le 3 K \ln\!\left(\frac{e n_0}{K}\right) - 5 K \ln\!\left(\frac{e n_0}{K}\right)
= -2 K \ln\!\left(\frac{e n_0}{K}\right)
\le -2 \ln n.
$$
Hence $\Pr(\Phi_i \text{ fails } \mathrm{RIP}(K, 1/4)) \le 2 n^{-2}$. A union bound over all $\ell \le n$ compartments gives $\Pr(\mathcal{E}_{\mathrm{RIP}}^c) \le 2 \ell n^{-2} \le 2 n^{-1}$.

#### Part 2: Exact IHT Contraction and Rounding

Assume $\Phi_i$ satisfies $\mathrm{RIP}(3 e_{\max}, \delta_{\mathrm{RIP}})$ with $\delta_{\mathrm{RIP}} = 1/4$, and let $r_i \in \{-1, 0, +1\}^{n_i}$ satisfy $\|r_i\|_0 \le e_{\max}$. Notice that the IHT update is equivalently
$$
u^{(t)} = x^{(t)} + \Phi_i^T\left(\Phi_i r_i - \Phi_i x^{(t)}\right) = r_i + \left(I - \Phi_i^T \Phi_i\right)\left(x^{(t)} - r_i\right), \qquad x^{(t+1)} = H_{e_{\max}}(u^{(t)}).
$$
Let $S^* := \mathrm{supp}(r_i)$, $S^{(t)} := \mathrm{supp}(x^{(t)})$, $S^{(t+1)} := \mathrm{supp}(x^{(t+1)})$, and $\Omega := S^* \cup S^{(t)} \cup S^{(t+1)}$. Then $|\Omega| \le 3 e_{\max}$. Let $u_\Omega^{(t)}$ denote the restriction of $u^{(t)}$ to $\Omega$ (zeroing coordinates outside $\Omega$).

Because $x^{(t+1)} = H_{e_{\max}}(u^{(t)})$ is the best $e_{\max}$-sparse approximation to $u^{(t)}$ in $\ell_2$-norm, and both $x^{(t+1)}$ and $r_i$ are $e_{\max}$-sparse vectors supported on $\Omega$, we have $\|x^{(t+1)} - u_\Omega^{(t)}\|_2 \le \|r_i - u_\Omega^{(t)}\|_2$. By the triangle inequality,
$$
\|x^{(t+1)} - r_i\|_2 \le \|x^{(t+1)} - u_\Omega^{(t)}\|_2 + \|u_\Omega^{(t)} - r_i\|_2 \le 2 \|u_\Omega^{(t)} - r_i\|_2.
$$
Since $\mathrm{supp}(x^{(t)} - r_i) \subseteq \Omega$,
$$
u_\Omega^{(t)} - r_i = \left(I_\Omega - \Phi_{i,\Omega}^T \Phi_{i,\Omega}\right)\left(x^{(t)} - r_i\right)_\Omega.
$$
Because $\Phi_i$ satisfies $\mathrm{RIP}(3 e_{\max}, \delta_{\mathrm{RIP}})$ and $|\Omega| \le 3 e_{\max}$, all eigenvalues of the symmetric matrix $I_\Omega - \Phi_{i,\Omega}^T \Phi_{i,\Omega}$ lie in $[-\delta_{\mathrm{RIP}}, +\delta_{\mathrm{RIP}}]$, so its operator norm is at most $\delta_{\mathrm{RIP}} = 1/4$. Therefore,
$$
\|x^{(t+1)} - r_i\|_2 \le 2 \|u_\Omega^{(t)} - r_i\|_2 \le 2 \delta_{\mathrm{RIP}} \|x^{(t)} - r_i\|_2 = \frac{1}{2} \|x^{(t)} - r_i\|_2.
$$
By induction from $x^{(0)} = 0$, since $\|r_i\|_2 \le \sqrt{n_i}$, after $T = \lceil \log_2(4 \sqrt{n_i}) \rceil$ iterations we obtain
$$
\|x^{(T)} - r_i\|_\infty \le \|x^{(T)} - r_i\|_2 \le 2^{-T} \|r_i\|_2 \le \frac{1}{4 \sqrt{n_i}} \cdot \sqrt{n_i} = \frac{1}{4} < \frac{1}{2}.
$$
Because every coordinate of $r_i$ is an integer in $\{-1, 0, +1\}$, coordinatewise nearest-integer rounding satisfies $\hat{r}_i = \mathrm{round}(x^{(T)}) = r_i$ with zero error. $\qquad \square$

---

### Proof of Theorem 1


For a fixed $\theta \in (0, 1)$ and $\delta > 0$ (WLOG $\delta \in (0, 1]$), take the pooling design of Section 2 and the sequential decoder of Section 4. By Section 2.3 and Lemma 1, for all $n \ge n_1(\theta, \delta)$, $G \in \{0, 1\}^{m \times n}$ is non-adaptive, simple binary, independent of $\sigma$, generated in polynomial time, and uses at most $m \le (1 + \delta) \cdot 2 \frac{1-\theta}{\theta} k$ pools. By Section 4, the decoder runs in $\mathrm{poly}(n)$ time.

Define the global good event
$$
\mathcal{E}_{\mathrm{good}} := \mathcal{E}_\sigma \cap \mathcal{E}_{\mathrm{prelim}} \cap \mathcal{E}_{\mathrm{RIP}}.
$$
By Lemmas 2, 5, and 6(1),
$$
\Pr(\mathcal{E}_{\mathrm{good}}^c)
\le \Pr(\mathcal{E}_\sigma^c) + \mathbb{E}\!\left[\mathbf{1}_{\mathcal{E}_\sigma}\Pr(\mathcal{E}_{\mathrm{prelim}}^c | \sigma)\right] + \Pr(\mathcal{E}_{\mathrm{RIP}}^c)
= o(n^{-10}) + O(n^{-2}) + O(n^{-1}) = O(n^{-1}) = o(1).
$$
We prove by induction on $i = s, s+1, \dots, s+\ell-1$ that on the event $\mathcal{E}_{\mathrm{good}}$, the decoder recovers $\tilde{\sigma}_i = \sigma|_{V[i]}$ with zero errors.

- *Base / Inductive Hypothesis:* Assume $\tilde{\sigma}_q = \sigma|_{V[q]}$ for all $q < i$ (for the base case $i = s$, all $q < s$ are virtual left-seed compartments whose labels are initialized exactly to $\sigma|_{V[q]}$).
- *Inductive Step:* Because $\tilde{\sigma}_q = \sigma|_{V[q]}$ for all $q < i$, the preliminary unexplained counts $U_a^{(i)}$ and scores $N_x$ in compartment $i$ coincide identically with the oracle quantities $U_a^{\mathrm{oracle}, (i)}$ and $N_x^{\mathrm{oracle}}$. Hence the preliminary residual $r_i = \sigma|_{V[i]} - \tilde{\sigma}_i^{(0)} \in \{-1, 0, +1\}^{n_i}$ has Hamming weight $\|r_i\|_0 = e_i^{\mathrm{oracle}}$.
  On $\mathcal{E}_{\mathrm{prelim}} \supseteq \mathcal{E}_{\mathrm{good}}$, $\|r_i\|_0 = e_i^{\mathrm{oracle}} < e_{\max}$.
  On $\mathcal{E}_{\mathrm{RIP}} \supseteq \mathcal{E}_{\mathrm{good}}$, $\Phi_i = m_{\mathrm{clean}}^{-1/2} R_i$ satisfies $\mathrm{RIP}(3 e_{\max}, 1/4)$.
  By Lemma 6(2), local cleanup outputs $\hat{r}_i = r_i$ exactly, so $\tilde{\sigma}_i = \tilde{\sigma}_i^{(0)} + r_i = \sigma|_{V[i]}$.

By induction, on $\mathcal{E}_{\mathrm{good}}$ we have $\tilde{\sigma} = \sigma$ across all $\ell$ real compartments. Thus $\Pr(\tilde{\sigma} = \sigma) \ge \Pr(\mathcal{E}_{\mathrm{good}}) = 1 - O(n^{-1}) = 1 - o(1)$ as $n \to \infty$. $\qquad \blacksquare$



## 5. Limitations and Open Questions

The threshold size $n_1(\theta,\delta)$ is unspecified and may be extremely large. The moment order grows as $\eta$ shrinks. The theorem gives no uniform guarantee for varying exponents or vanishing slack, practical sample size, noisy measurements or adversarial supports. Can one reduce the finite-size cost of correction while retaining the leading constant?

The evidence consists of a written proof and two blind internal reports generated by the same model, which also assessed prior work. This limits review independence. The original machine-verification criterion remains unmet. Sampling concentration, the factorial moment argument and restricted isometry with integer recovery all remain unformalized.

## 6. Provenance, Verification Summary, and References

This exposition follows the internally reviewed six-lemma proof. It clarifies the runtime accounting and the direction of the event inclusions in the induction. The accompanying Python checks sample parameter inequalities and simulate local recovery. They neither establish the asymptotics nor certify priority.

### References

[1] Max Hahn-Klimroth, Remco van der Hofstad, Noela Müller and Connor Riddlesden. [On a Near-Optimal & Efficient Algorithm for the Sparse Pooled Data Problem](https://arxiv.org/abs/2312.14588). arXiv:2312.14588, Sections 1.1–1.3.
