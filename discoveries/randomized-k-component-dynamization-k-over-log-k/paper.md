# A randomized (1+o(1))k/ln k-competitive algorithm for k-Component Dynamization

## Abstract

In $k$-Component Dynamization (Mathieu, Rajaraman, Young and Yousefi), disjoint batches of weighted items arrive online. After each arrival the algorithm must cover all items so far by at most $k$ components, and it pays the weight of every newly built component. The best deterministic competitive ratio is exactly $k$, and the authors asked whether a randomized algorithm can achieve $o(k)$. We give an explicit randomized online algorithm that, against an oblivious adversary and for arbitrary non-negative weights, holds at most $k$ components at every step and has expected cost at most $c(k)\,\mathrm{OPT}_k$, where $c(k)$ depends on $k$ only and $c(k) = (1+o(1))\,k/\ln k$. The proof combines a quadrangle inequality for the offline optimum, an online primal-dual fractional solution inside random geometric weight epochs, and loss-free rounding by a random shift that is drawn afresh in each epoch. The proof is written by hand and has not been machine-checked. The gain over $k$ is asymptotic: the bound is below $k$ only for $k \ge 166$ (for the closed form, $k \ge 352$), and no matching lower bound for randomized algorithms is known.

## 1. Problem, Prior Work, and Contribution

### 1.1 Problem

Dynamization turns a static data structure into a dynamic one by storing the items in a collection of static containers, called components. Insertions add new components and destroy old ones, and queries examine every current component. In log-structured merge (LSM) storage systems the rule that decides which components to merge is called a merge or compaction policy. Mathieu, Rajaraman, Young and Yousefi [1] modelled non-uniform workloads by two online set-cover problems. In *$k$-Component Dynamization* [1, Definitions 1.1] the input is a sequence of pairwise-disjoint sets of weighted items revealed one at a time. After each set arrives, the algorithm must hold a cover of all items revealed so far by at most $k$ components. Every newly built component costs its total item weight, and the objective is the total build cost.

### 1.2 Prior work

Mathieu et al. [1] settle the deterministic competitive ratio of this problem:

- no deterministic online algorithm has competitive ratio less than $k$ [1, Theorem 3.1];
- the deterministic algorithm Greedy-Dual is $k$-competitive for plain $k$-Component Dynamization and for its decreasing-weights variant [1, Theorem 3.2], and the recursive deterministic algorithm $B_k$ is $k$-competitive for a general variant with set-based build costs [1, Theorem 3.9];
- every instance has an optimal offline solution that is *newest-first* (and lightest-first) [1, Theorem 4.1], so that optimal solutions can be computed by a natural dynamic program in time $O(kn^3)$ [1, Sections 1.4 and 5].

Their list of open problems for $k$-Component Dynamization asks: "Is there a randomized algorithm with competitive ratio $o(k)$?" [1, Section 5.1]. The adversary in the proof of [1, Theorem 3.1] chooses each batch after seeing the algorithm's response, so that lower bound applies to deterministic algorithms only. Mathieu et al. note that dynamic TCP acknowledgement, a generalization of ski rental, is perhaps technically the closest well-studied problem [1, Section 1.2]. Buchbinder and Naor [2] survey the online primal-dual method and show that ski rental and dynamic TCP acknowledgement can be solved optimally by a simple primal-dual approach. We use that method as a template, not as a black box.

### 1.3 Contribution

Theorem 1 (Section 3) answers the question of [1, Section 5.1] for oblivious adversaries. An explicit recursive randomized algorithm $\mathcal{A}_k$ holds at most $k$ components at every step, for every realization of its coins, and has expected build cost at most $c(k)\,\mathrm{OPT}_k(I)$ on every input $I$. Here
$$c(k) \;\le\; 4e\ln(2k) + \frac{4k\ln(2k)}{(\ln(k+1))^3} + \frac{k-1}{\ln\!\big(e + k/(\ln(k+1))^3\big)} \;=\; (1+o(1))\frac{k}{\ln k}.$$
The bound holds for all $n$ and all non-negative weights. It does not depend on $n$, on the number of non-empty insertions or on weight ratios.

Like $B_k$ in [1], $\mathcal{A}_k$ keeps one "root" component holding everything up to its most recent full merge and runs $\mathcal{A}_{k-1}$ on the batches since then. The difference lies in when to merge. Three ingredients replace the deterministic rule:

1. **A quadrangle inequality.** The interval optimum $P_j(a,b)$ of the offline problem satisfies $P_j(a_1,t_2)+P_j(a_2,t_1) \ge P_j(a_1,t_1)+P_j(a_2,t_2)$ (Lemma 2). Its second differences are non-negative weights $g_j(a,t)$ on index pairs $a \le t$, and they sum to $P_j(u,v)$ over every triangle $u \le a \le t \le v$. The cost of the recursive child on a phase therefore becomes a covering cost over pairs, and a pair is covered once a full merge falls inside $[a,t]$.
2. **Fractional merges and a random shift.** The algorithm maintains fractional full-merge amounts $z_t \in [0,1]$, computed online by an exponential primal-dual rule, and performs a full merge whenever the running total $\sum z_s$ crosses a point of $\mathbb{Z}+\theta$, for a uniform shift $\theta$ drawn afresh at each epoch boundary. In expectation this rounding loses nothing: the expected merge cost plus the expected covering cost of the phases equals the fractional covering cost (Lemma 4).
3. **Random geometric epochs.** The cost of a full merge is the current total weight $W_t$, which can grow without bound. A uniformly random phase $\phi$ cuts time into epochs within which $W_t$ varies by a factor less than $\gamma$, at an expected extra cost of at most $\mathrm{wt}(I)/\ln\gamma$ per recursion level (Lemma 6). Inside an epoch an exact dual-feasibility argument charges the fractional cost to a global newest-first optimum (Lemma 5).

The recursion multiplies the ratio by only $1+\beta_j \le 1+1/(2k)$ per level, so $c_k < 2C_0 = O(k/(\ln k)^2)$. The additive epoch cost $a_k = (k-1)/\ln\gamma$ dominates, and the choice $\gamma \approx k/(\ln k)^3$ gives $k/\ln k$ to leading order.

## 2. Setup, Definitions, and Assumptions

**Instances and solutions** [1, Definitions 1.1]. An input is a sequence $I = (I_1,\dots,I_n)$ of pairwise-disjoint finite sets of items, where every item $x$ has a weight $\mathrm{wt}(x) \ge 0$. Write $U_t := I_1 \cup \dots \cup I_t$ and $\mathrm{wt}(S) := \sum_{x\in S}\mathrm{wt}(x)$. A solution is a sequence $O = (O_1,\dots,O_n)$ where each $O_t$ is a finite collection of subsets of $U_t$ (components) whose union is $U_t$. Its build cost at time $t$ is $\sum_{S \in O_t\setminus O_{t-1}} \mathrm{wt}(S)$ with $O_0 := \emptyset$, and $\mathrm{cost}(O)$ is the sum over $t$. It is a *$j$-component solution* if $|O_t| \le j$ for all $t$. $\mathrm{OPT}_j(I)$ is the minimum cost of a $j$-component solution. For $1 \le u \le v \le n$ write $\Delta_u^v(O)$ for the build cost of $O$ during the steps $u,\dots,v$.

**Online algorithms and the adversary.** An online algorithm chooses $O_t$ knowing only $I_1,\dots,I_t$ (with weights) and its own random coins. It knows $k$ but not $n$ or future batches. The adversary is oblivious: it fixes $I$ (including $n$) before any coin is drawn. A randomized algorithm $\mathcal{A}$ is $c$-competitive if $\mathbb{E}[\mathrm{cost}(\mathcal{A}(I))] \le c\cdot \mathrm{OPT}_k(I)$ for every input $I$, the expectation being over the coins. All coins below are independent and uniform on $[0,1)$. The algorithm uses exact real arithmetic, including $\exp$ and $\ln$.

**Batch notation.** Let $w_t := \mathrm{wt}(I_t)$. For $1 \le a \le b \le n$ let $U_{[a,b]} := I_a\cup\dots\cup I_b$ and $W(a,b) := w_a+\dots+w_b$, with $U_{[a,b]} := \emptyset$ and $W(a,b) := 0$ when $a > b$. Let $W_t := W(1,t)$ and $\mathrm{wt}(I) := W_n$.

**Interval optima.** For $j \ge 1$ and $a \le b$ let $P_j(a,b) := \mathrm{OPT}_j(I_a,\dots,I_b)$, and let $P_j(a,b) := 0$ when $a > b$. For $j = 0$ let $P_0(a,b) := +\infty$ when $a \le b$ and $P_0(a,b) := 0$ when $a > b$.

**Newest-first solutions** [1, Definition 1.6]. A solution is newest-first if at each time $t$ with $I_t \ne \emptyset$ it creates exactly one new component, by merging $I_t$ with some number $i \ge 0$ of the newest current components (destroying them). When all batches are non-empty, every cover of a newest-first solution partitions $U_t$ into blocks $U_{[a,b]}$ [1, Section 1.3], and the component built at time $t$ is a block $U_{[a_t,t]}$.

**Parameters.** Fix an integer $k \ge 2$ and set
$$\gamma := e + \frac{k}{(\ln(k+1))^3}, \qquad C_0 := 2\gamma\ln(2k), \qquad c_1 := C_0, \qquad a_1 := 0,$$
and for $j = 2,\dots,k$
$$\beta_j := \frac{1}{e^{c_{j-1}/\gamma}-1}, \qquad c_j := c_{j-1}(1+\beta_j), \qquad a_j := a_{j-1} + \frac{1}{\ln\gamma}.$$
Since $c_{j-1} \ge C_0 > 0$, every $\beta_j$ is well defined and positive, and $c_j \ge c_{j-1}$. Finally $c(k) := c_k + a_k$.

## 3. Main Results

<a id="t1"></a>
### Theorem 1 (`T1`): A randomized o(k)-competitive algorithm

For every integer $k \ge 2$, every $n \ge 1$ and every input $I = (I_1,\dots,I_n)$ of pairwise-disjoint finite sets of items with arbitrary non-negative weights, fixed in advance, the randomized online algorithm $\mathcal{A}_k$ of Section 4.4 satisfies:

1. **(Hard component bound.)** For every realization of its coins and every step $t$, its cover $O_t$ consists of at most $k$ components whose union is $U_t$.
2. **(Competitive ratio.)** $\mathbb{E}[\mathrm{cost}(\mathcal{A}_k(I))] \le c(k)\cdot\mathrm{OPT}_k(I)$, where $c(k) = c_k + a_k$ depends on $k$ only and
$$c(k) \;\le\; U(k) := 4e\ln(2k) + \frac{4k\ln(2k)}{(\ln(k+1))^3} + \frac{k-1}{\ln\!\big(e+k/(\ln(k+1))^3\big)}.$$
3. **(Asymptotics.)** $c(k) = (1+o(1))\,k/\ln k$ and $U(k) = (1+o(1))\,k/\ln k$. In particular $c(k)/k \to 0$ as $k \to \infty$.

*Evidence:* analytical proof in Section 4 (not machine-checked). Finite regression checks of individual steps are described in Section 4.11; they are supporting only.

*Remark.* Since $k$ is known in advance, running the deterministic $k$-competitive algorithm of [1] when $c(k) \ge k$ and $\mathcal{A}_k$ otherwise gives ratio $\min(k, c(k))$.

## 4. Method, Construction, and Evidence

### 4.1 A restriction fact and two reductions

**Fact R (restriction).** Let $O$ be a $j$-component solution for $(I_1,\dots,I_n)$ and let $1 \le u \le v \le n$. For $t \in [u,v]$ let $\widetilde O_t := \{S \cap U_{[u,v]} : S \in O_t\}\setminus\{\emptyset\}$. Then $\widetilde O$ is a $j$-component solution for $(I_u,\dots,I_v)$ of cost at most $\Delta_u^v(O)$. If moreover a fixed set $S^*$ with $S^* \cap U_{[u,v]} = \emptyset$ belongs to $O_t$ for every $t \in [u,v]$, then $\widetilde O$ is a $(j-1)$-component solution.

*Proof.* Since every component of $O_t$ is a subset of $U_t$, the union of $\widetilde O_t$ is $U_t \cap U_{[u,v]} = U_{[u,t]}$, and $|\widetilde O_t| \le |O_t|$, with one less if $S^*$ is present (it restricts to $\emptyset$). Let $C$ be new in $\widetilde O_t$ (with $\widetilde O_{u-1} := \emptyset$) and pick $S \in O_t$ with $C = S\cap U_{[u,v]}$. Then $S \notin O_{t-1}$. For $t > u$ this holds because otherwise $C \in \widetilde O_{t-1}$. For $t = u$, the set $S$ meets $U_{[u,v]}$ and lies in $U_u$, so it meets $I_u$, whereas every set of $O_{u-1}$ lies in $U_{u-1}$. Distinct $C$ come from distinct $S$, and $\mathrm{wt}(C) \le \mathrm{wt}(S)$ because weights are non-negative. $\square$

The algorithm $\mathcal{A}_j$ of Section 4.4 ignores empty batches, and it pays nothing while the total weight is zero. Two reductions follow. In both we only need that the optimum does not increase when passing to the reduced instance $I'$. Then $\mathrm{wt}(I') = \mathrm{wt}(I)$ and the algorithm's cost is unchanged, so any bound $\mathbb{E}[\mathrm{cost}(\mathcal{A}_j(I'))] \le c\,\mathrm{OPT}_j(I') + a\,\mathrm{wt}(I')$ transfers to $I$.

- **Empty batches.** Let $I'$ delete the empty batches of $I$, and let $s_1 < s_2 < \dots$ be the non-empty steps (with $s_0 := 0$ and $O_0 := \emptyset$). Given a $j$-component solution $O$ for $I$, the sequence $O'_i := O_{s_i}$ is a valid $j$-component solution for $I'$. Every $S \in O_{s_i}\setminus O_{s_{i-1}}$ is new in $O$ at some step $s \in (s_{i-1},s_i]$, namely the first step from which $S$ stays in $O$ up to $s_i$. Hence $\mathrm{cost}(O') \le \mathrm{cost}(O)$ and $\mathrm{OPT}_j(I') \le \mathrm{OPT}_j(I)$. The algorithm sets $O_t := O_{t-1}$ at an empty step, so its behaviour and cost on $I$ and $I'$ coincide.
- **Zero-weight prefix.** Let all batches be non-empty with $W_n > 0$, let $t_0 := \min\{t : w_t > 0\}$, and let $I' := (I_{t_0},\dots,I_n)$. Fact R with $[u,v] = [t_0,n]$ gives $\mathrm{OPT}_j(I') \le \mathrm{OPT}_j(I)$. For $j \ge 2$, $\mathcal{A}_j$ holds $\{U_t\}$ at cost $0$ for $t < t_0$ and then behaves on $I$ exactly as on $I'$: all its decisions depend only on batch weights and coins, and corresponding blocks $U_{[1,b]}$ and $U_{[t_0,b]}$ have equal weight. For $j = 1$ both costs equal $\sum_t W_t$. If $W_n = 0$, every solution, and the algorithm, costs $0$.

Hence, when proving bounds of this additive form, we may assume that **all batches are non-empty and $w_1 > 0$**.

### 4.2 Offline structure

**Lemma 1.** Let all batches be non-empty and $j \ge 1$.

1. *(Newest-first optimality, [1, Theorem 4.1].)* Every instance has an optimal $j$-component solution that is newest-first.
2. *(Monotonicity.)* $P_j(a,b) \ge P_j(a',b')$ whenever $a \le a'$ and $b' \le b$.
3. *(Superadditivity.)* $P_j(a_1,t_2) \ge P_j(a_1,t_1) + P_j(a_2,t_2)$ whenever $a_1 \le t_1 < a_2 \le t_2$.
4. *(Dynamic program.)* For $a \le b$,
$$P_j(a,b) = \min_{a \le m \le b}\Big(P_j(a,m-1) + W(a,m) + P_{j-1}(m+1,b)\Big).$$

*Proof.* Part 1 is [1, Theorem 4.1], which states that every instance of $k$-Component Dynamization has an optimal solution that is newest-first and lightest-first. We use only the newest-first property, and we apply it to the instances $(I_a,\dots,I_b)$.

Part 2. If $[a',b'] \subseteq [a,b]$ is non-empty, apply Fact R to an optimal solution for $(I_a,\dots,I_b)$, restricting to the steps $a',\dots,b'$. If it is empty, the right side is $0$.

Part 3. Apply Fact R to an optimal solution for $(I_{a_1},\dots,I_{t_2})$ on the two disjoint step ranges $[a_1,t_1]$ and $[a_2,t_2]$. The costs incurred on disjoint step ranges add.

Part 4, "$\le$". Fix $m$, with $m = b$ if $j = 1$. Use an optimal $j$-component solution for $(I_a,\dots,I_{m-1})$, then build $U_{[a,m]}$ at step $m$, then keep $U_{[a,m]}$ untouched and use an optimal $(j-1)$-component solution for $(I_{m+1},\dots,I_b)$ alongside it. At most $j$ components are held at every step.

Part 4, "$\ge$". Let $O^*$ be an optimal newest-first $j$-component solution for $(I_a,\dots,I_b)$ (Part 1), and let $m$ be the last step at which $O^*$ builds a component containing $I_a$. Since $O^*$ is newest-first, that component is the block $U_{[a,m]}$, of cost $W(a,m)$. A block is destroyed only by being merged into a new component, which would contain $I_a$. So $S^* := U_{[a,m]}$ belongs to $O^*_t$ for every $t \in [m,b]$. Fact R on $[a,m-1]$ shows that $O^*$ pays at least $P_j(a,m-1)$ there. Fact R on $[m+1,b]$ with this $S^*$ shows that it pays at least $P_{j-1}(m+1,b)$ there. (When $j = 1$ this forces $m = b$, since a $0$-component solution cannot cover a non-empty set.) The three step ranges are disjoint, so their costs add. $\square$

### 4.3 The quadrangle inequality

**Lemma 2 (quadrangle inequality).** Let all batches be non-empty. For every $j \ge 1$, all $1 \le a_1 \le a_2 \le n+1$ and all $0 \le t_1 \le t_2 \le n$,
$$P_j(a_1,t_2) + P_j(a_2,t_1) \;\ge\; P_j(a_1,t_1) + P_j(a_2,t_2).$$

*Proof.* Induction on the pair $(j, t_2 - a_1)$ in lexicographic order.

*Boundary cases.* If $a_1 = a_2$ or $t_1 = t_2$, both sides agree. If $a_1 > t_2$, all four terms vanish. Suppose $a_1 < a_2$, $t_1 < t_2$ and $a_2 > t_1$, so that $P_j(a_2,t_1) = 0$. If $a_1 > t_1$ the claim is $P_j(a_1,t_2) \ge P_j(a_2,t_2)$, and if $a_2 > t_2$ it is $P_j(a_1,t_2) \ge P_j(a_1,t_1)$; both are Lemma 1(2). Otherwise $a_1 \le t_1 < a_2 \le t_2$, and the claim is Lemma 1(3).

*The case $j = 1$, $a_1 < a_2 \le t_1 < t_2$.* With one component, the only solution builds $U_t$ at every step, so $P_1(a,b) = \sum_{i=a}^{b}(b-i+1)w_i$. Direct expansion gives
$$P_1(a_1,t_2)+P_1(a_2,t_1)-P_1(a_1,t_1)-P_1(a_2,t_2) = (t_2-t_1)\,W(a_1,a_2-1) \ge 0.$$

*Inductive step: $j \ge 2$ and $a_1 < a_2 \le t_1 < t_2$.* By Lemma 1(4) choose minimizers $m_1 \in [a_1,t_2]$ for $P_j(a_1,t_2)$ and $m_2 \in [a_2,t_1]$ for $P_j(a_2,t_1)$:
$$P_j(a_1,t_2) = P_j(a_1,m_1-1) + W(a_1,m_1) + P_{j-1}(m_1+1,t_2),$$
$$P_j(a_2,t_1) = P_j(a_2,m_2-1) + W(a_2,m_2) + P_{j-1}(m_2+1,t_1).$$

*Case $m_1 \le m_2$.* Then $m_1 \in [a_1,t_1]$ and $m_2 \in [a_2,t_2]$, so Lemma 1(4) gives
$$P_j(a_1,t_1) \le P_j(a_1,m_1-1) + W(a_1,m_1) + P_{j-1}(m_1+1,t_1),$$
$$P_j(a_2,t_2) \le P_j(a_2,m_2-1) + W(a_2,m_2) + P_{j-1}(m_2+1,t_2).$$
Subtracting, the $P_j$ and $W$ terms cancel, and it remains to show
$$P_{j-1}(m_1+1,t_2) + P_{j-1}(m_2+1,t_1) \ge P_{j-1}(m_1+1,t_1) + P_{j-1}(m_2+1,t_2).$$
This is the induction hypothesis for $j-1$, with $1 \le m_1+1 \le m_2+1 \le n+1$ and $t_1 < t_2$.

*Case $m_1 > m_2$.* Then $a_1 < a_2 \le m_2 < m_1 \le t_2$ and $m_2 \le t_1$, so $m_2 \in [a_1,t_1]$ and $m_1 \in [a_2,t_2]$. Lemma 1(4) gives
$$P_j(a_1,t_1) \le P_j(a_1,m_2-1) + W(a_1,m_2) + P_{j-1}(m_2+1,t_1),$$
$$P_j(a_2,t_2) \le P_j(a_2,m_1-1) + W(a_2,m_1) + P_{j-1}(m_1+1,t_2).$$
Since $W(a_1,m_1)+W(a_2,m_2) = W(a_1,a_2-1)+W(a_2,m_1)+W(a_2,m_2) = W(a_1,m_2)+W(a_2,m_1)$, the $W$ terms cancel, and the $P_{j-1}$ terms cancel identically. It remains to show
$$P_j(a_1,m_1-1) + P_j(a_2,m_2-1) \ge P_j(a_1,m_2-1) + P_j(a_2,m_1-1).$$
This is the induction hypothesis for $j$ with $a_1 < a_2$ and right endpoints $m_2-1 < m_1-1$. Its measure is $(m_1-1)-a_1 < t_2-a_1$. $\square$

**Corollary 1 (non-negative pair weights).** Let all batches be non-empty. For $j \ge 1$ and $1 \le a \le t \le n$ let
$$\Delta_j(a,t) := P_j(a,t) - P_j(a,t-1), \qquad \Delta_j(t+1,t) := 0, \qquad g_j(a,t) := \Delta_j(a,t) - \Delta_j(a+1,t).$$
Then $g_j(a,t) \ge 0$, and for every $1 \le u \le v \le n$
$$\sum_{t=u}^{v}\sum_{a=u}^{t} g_j(a,t) = P_j(u,v).$$

*Proof.* $g_j(t,t) = P_j(t,t) = w_t \ge 0$. For $a < t$, $g_j(a,t) = P_j(a,t)+P_j(a+1,t-1)-P_j(a,t-1)-P_j(a+1,t)$, which is non-negative by Lemma 2 with $(a_1,a_2,t_1,t_2) = (a,a+1,t-1,t)$. The inner sum telescopes to $\Delta_j(u,t)$, and summing over $t$ telescopes to $P_j(u,v) - P_j(u,u-1) = P_j(u,v)$. $\square$

The pair weights $g_j(a,t)$ depend only on $w_a,\dots,w_t$, so an online algorithm can compute them at step $t$.

### 4.4 The algorithm

A **full merge** at step $t$ outputs $O_t := \{U_t\}$, at cost $W_t$, and becomes the new root.

Empty batches are skipped entirely (step 1 below). By Section 4.1 the analysis may assume there are none, and in the other steps indices refer to the subsequence of non-empty batches.

**$\mathcal{A}_1$.** At every step output $\{U_t\}$.

**$\mathcal{A}_j$ for $2 \le j \le k$.** At the start draw a phase $\phi$. The state consists of the current epoch start $e$, its reference weight $W_{\mathrm{ep}}$, a shift $\theta$, the fractional amounts $z_s$ for steps $s$ of the current epoch, their running total $M$, the time $r$ of the most recent full merge, and possibly a running child copy of $\mathcal{A}_{j-1}$. At each step $t$:

1. If $I_t = \emptyset$, set $O_t := O_{t-1}$.
2. If $W_t = 0$, output $\{U_t\}$ (cost $0$).
3. If $W_t > 0 = W_{t-1}$, or if
$$\big\lfloor \log_\gamma W_t - \phi \big\rfloor > \big\lfloor \log_\gamma W_{t-1} - \phi \big\rfloor,$$
then $t$ is an **epoch boundary**. Do a full merge, discard the child, set $W_{\mathrm{ep}} := W_t$ and $e := t+1$, draw a fresh shift $\theta$, and reset $M := 0$.
4. Otherwise $t$ lies in the current epoch, so $e \le t$ and $W_{\mathrm{ep}} = W_{e-1} > 0$. Compute $g_{j-1}(a,t)$ for $a \in [e,t]$ by the dynamic program of Lemma 1(4) applied to $w_e,\dots,w_t$. Let $Z(a) := \sum_{s=a}^{t-1} z_s$ for $a \in [e,t]$, so that $Z(t) = 0$ and $Z$ is non-increasing in $a$. Let $z(\lambda)$, $\lambda \in [0,1]$, be the continuous solution of
$$z(0) = 0, \qquad \frac{dz}{d\lambda} = \frac{c_{j-1}}{\gamma W_{\mathrm{ep}}}\sum_{a \in [e,t]:\; Z(a)+z(\lambda) < 1} g_{j-1}(a,t)\,\big(Z(a)+z(\lambda)+\beta_j\big) \qquad\text{(1)}$$
and set $z_t := z(1)$. Then let $M_{\mathrm{new}} := M + z_t$.
   - If $\lfloor M_{\mathrm{new}} - \theta\rfloor > \lfloor M - \theta\rfloor$, do a full merge and discard the child.
   - Otherwise feed $I_t$ to the child, starting a fresh child copy of $\mathcal{A}_{j-1}$ (with fresh coins) if there is none. The child produces a cover $O'_t$ of $U_{[r+1,t]}$. Output $O_t := \{U_r\}\cup O'_t$, where $r$ is the time of the most recent full merge.
   - Finally set $M := M_{\mathrm{new}}$.

The term $a = t$ of (1) is active while $z < 1$, because $Z(t) = 0$. Once $z$ reaches $1$, every term is inactive and $z$ stays at $1$. Lemma 3 shows that (1) has a unique solution in closed form. Each step therefore needs polynomially many arithmetic operations: dynamic-programming tables over the current epoch, and a piecewise solution of (1) with at most $t-e+1$ pieces.

**Proposition 1 (validity).** For every $j$, $\mathcal{A}_j$ is online, and for every realization of its coins and every step $t$, $O_t$ consists of at most $j$ sets whose union is $U_t$. Its cost at a step where it feeds the child equals the child's cost at that step.

*Proof.* Induction on $j$. Full merges and step 2 output covers of size $1$. Step 1 repeats $O_{t-1}$, which is valid because $U_t = U_{t-1}$ when $I_t = \emptyset$ (at $t = 1$ it is the empty cover of $U_1 = \emptyset$). At a child step, the root $U_r$ is disjoint from the child's cover $O'_t$ of $U_{[r+1,t]}$, which has at most $j-1$ sets, so $O_t$ covers $U_t$ with at most $j$ sets. The root was already present at the previous step and no set of $O'_t$ equals $U_r$, so the new sets of $O_t$ are exactly the child's new sets. (At the first step after a full merge, every set of $O'_t$ is new for both.) All quantities used at step $t$ depend only on $I_1,\dots,I_t$ and on coins drawn so far. $\square$

### 4.5 The inductive claim

We prove by induction on $j = 1,\dots,k$:

**Claim $\mathcal{H}(j)$.** For every input $I$, $\;\mathbb{E}[\mathrm{cost}(\mathcal{A}_j(I))] \le c_j\,\mathrm{OPT}_j(I) + a_j\,\mathrm{wt}(I)$.

For $j = 1$ there is exactly one $1$-component solution, the one $\mathcal{A}_1$ outputs, so $\mathrm{cost}(\mathcal{A}_1(I)) = \mathrm{OPT}_1(I) \le c_1\,\mathrm{OPT}_1(I)$, because $c_1 = C_0 \ge 1$ and $a_1 = 0$.

Fix $j \in [2,k]$ and assume $\mathcal{H}(j-1)$ for all inputs. By Section 4.1 assume that all batches are non-empty and $w_1 > 0$, so $W_t > 0$ for all $t$ and step 1 is an epoch boundary. Fix an optimal newest-first $j$-component solution $O^*$ for $I$ (Lemma 1(1)).

Condition on $\phi$. This fixes the epoch boundaries $1 = d_0 < d_1 < \dots < d_q \le n$ and the epochs $E_r = [d_r+1, d_{r+1}-1]$ for $0 \le r \le q$, where $d_{q+1} := n+1$; some epochs may be empty. In a non-empty epoch $[e,f]$ the amounts $z_e,\dots,z_f$ are deterministic functions of $I$ and $\phi$. They depend neither on $\theta$, nor on the child coins, nor on where merges occur. Write $M(e-1) := 0$, $M(t) := \sum_{s=e}^{t} z_s$ and $Z(a,t) := M(t) - M(a-1)$ for $e \le a \le t \le f$.

### 4.6 The epoch invariant and the ODE

**Lemma 3.** Let $[e,f]$ be a non-empty epoch with $W_{\mathrm{ep}} = W_{e-1}$.

1. $W_{\mathrm{ep}} \le W_t < \gamma\,W_{\mathrm{ep}}$ for all $t \in [e,f]$.
2. For each $t \in [e,f]$, (1) has a unique continuous, non-decreasing, piecewise-$C^1$ solution $z:[0,1]\to[0,1]$, given in closed form.

*Proof.* 1. No boundary occurs in $[e,f]$, so $\lfloor\log_\gamma W_f - \phi\rfloor = \lfloor\log_\gamma W_{e-1} - \phi\rfloor$ and therefore $\log_\gamma W_f - \phi < \log_\gamma W_{e-1} - \phi + 1$. Monotonicity of $W_t$ gives $W_{e-1} \le W_t \le W_f < \gamma W_{e-1}$.

2. Since $Z(\cdot)$ is non-increasing in $a$, the active set $\{a : Z(a)+z < 1\}$ is a suffix of $[e,t]$, and it shrinks only when $z$ reaches one of the at most $t-e+1$ thresholds $1-Z(a)$. Between thresholds the active set $A$ is fixed and (1) reads $z' = Pz + Q$ with
$$P = \frac{c_{j-1}}{\gamma W_{\mathrm{ep}}}\sum_{a\in A} g_{j-1}(a,t) \ge 0, \qquad Q = \frac{c_{j-1}}{\gamma W_{\mathrm{ep}}}\sum_{a\in A} g_{j-1}(a,t)\big(Z(a)+\beta_j\big) \ge 0.$$
Its solution from $z(\lambda_0)$ is $z(\lambda) = (z(\lambda_0)+Q/P)e^{P(\lambda-\lambda_0)} - Q/P$ if $P > 0$. If $P = 0$ then $Q = 0$ and $z$ is constant. Concatenating the pieces, and keeping $z \equiv 1$ once $1$ is reached, gives the unique solution. $\square$

### 4.7 Loss-free rounding by a random shift

**Lemma 4.** For a non-empty epoch $[e,f]$, assuming $\mathcal{H}(j-1)$,
$$\mathbb{E}\big[\Delta_e^f(\mathcal{A}_j) \,\big|\, \phi\big] \;\le\; \sum_{t=e}^{f} W_t z_t \;+\; c_{j-1}\sum_{t=e}^{f}\sum_{a=e}^{t}\big(1-Z(a,t)\big)_+ g_{j-1}(a,t) \;+\; a_{j-1}W(e,f),$$
where $\Delta_e^f(\mathcal{A}_j)$ is the algorithm's cost during $[e,f]$ and $(x)_+ := \max(x,0)$.

*Proof.* Fix $\theta$. Let $F(\theta)$ be the set of steps $t \in [e,f]$ with $\lfloor M(t)-\theta\rfloor > \lfloor M(t-1)-\theta\rfloor$ (the shift merges). The rest of $[e,f]$ splits into maximal runs $[a,b]$, the *phases*. Each phase starts right after a full merge at $a-1$, which is either $e-1$ or a shift merge. During a phase the algorithm holds $U_{a-1}$ and runs a fresh child copy of $\mathcal{A}_{j-1}$ on $(I_a,\dots,I_b)$. Given $\phi$ and $\theta$, the phases are fixed, and the child coins are independent of them. The child is online, so its cost on the first $b-a+1$ batches is its cost on the input $(I_a,\dots,I_b)$. By Proposition 1 and $\mathcal{H}(j-1)$,
$$\mathbb{E}\big[\Delta_e^f(\mathcal{A}_j)\,\big|\,\phi,\theta\big] \le \sum_{t\in F(\theta)} W_t + \sum_{\text{phases }[a,b]}\Big(c_{j-1}P_{j-1}(a,b) + a_{j-1}W(a,b)\Big).$$
The phases are disjoint subsets of $[e,f]$, so the last terms sum to at most $a_{j-1}W(e,f)$.

Now average over $\theta$. The half-open interval $(M(t-1),M(t)]$ has length $z_t \le 1$, so it contains a point of $\mathbb{Z}+\theta$ with probability $z_t$, and $\mathbb{E}_\theta\sum_{t\in F(\theta)}W_t = \sum_t W_t z_t$.

For the phase costs write $P_{j-1}(a,b) = \sum_{t=a}^{b}\Delta_{j-1}(a,t)$. Then
$$\mathbb{E}_\theta\sum_{\text{phases}}P_{j-1}(a,b) = \sum_{t=e}^{f}\sum_{a=e}^{t} p_t(a)\,\Delta_{j-1}(a,t),$$
where $p_t(a)$ is the probability that $t \notin F(\theta)$ and the most recent full merge before $t$ is at $a-1$.

- For $a = e$, the event is that $(0, M(t)]$ contains no point of $\mathbb{Z}+\theta$, so $p_t(e) = (1-M(t))_+ = (1-Z(e,t))_+$.
- For $a \in [e+1,t]$, the event is that some $m+\theta$ ($m \in \mathbb{Z}$) lies in $(M(a-2),M(a-1)]$ and the next point $m+1+\theta$ exceeds $M(t)$. Equivalently, $m + \theta$ lies in the interval $\max(M(a-2),M(t)-1) < m+\theta \le M(a-1)$. This interval has length at most $z_{a-1} \le 1$, so
$$p_t(a) = \Big(M(a-1)-\max\big(M(a-2),M(t)-1\big)\Big)_+ = \big(1-Z(a,t)\big)_+ - \big(1-Z(a-1,t)\big)_+ .$$
The second equality holds in each of the three regimes. If $M(t)-1 \ge M(a-1)$, both sides are $0$. If $M(a-2) \le M(t)-1 < M(a-1)$, both sides equal $1-Z(a,t)$. If $M(t)-1 < M(a-2)$, both sides equal $z_{a-1}$.

Summation by parts at fixed $t$, using $\Delta_{j-1}(t+1,t) = 0$, gives
$$\sum_{a=e}^{t}p_t(a)\Delta_{j-1}(a,t) = \sum_{a=e}^{t}\big(1-Z(a,t)\big)_+\big(\Delta_{j-1}(a,t)-\Delta_{j-1}(a+1,t)\big) = \sum_{a=e}^{t}\big(1-Z(a,t)\big)_+ g_{j-1}(a,t).$$
Combining the three parts proves the lemma. $\square$

### 4.8 The primal-dual bound inside an epoch

**Lemma 5.** For every non-empty epoch $[e,f]$,
$$\sum_{t=e}^{f} W_t z_t + c_{j-1}\sum_{t=e}^{f}\sum_{a=e}^{t}\big(1-Z(a,t)\big)_+ g_{j-1}(a,t) \;\le\; c_j\,\Delta_e^f(O^*).$$

*Proof.* Write $g := g_{j-1}$, $c := c_{j-1}$ and $\beta := \beta_j$. At step $t$ let $z_t(\lambda)$ be the solution of (1), and let $Z^t_a(\lambda) := \sum_{s=a}^{t-1}z_s + z_t(\lambda)$, so that $Z^t_a(1) = Z(a,t)$. Define the dual variables
$$\alpha_{a,t} := g(a,t)\cdot\big|\{\lambda\in[0,1] : Z^t_a(\lambda) < 1\}\big| \;\in\; [0, g(a,t)], \qquad e \le a \le t \le f,$$
where $|\cdot|$ denotes length.

*Step 1 (primal at most $c_j$ times dual).* Fix $t$. By Lemma 3(1), $W_t z_t \le \gamma W_{\mathrm{ep}} z_t = \int_0^1 \gamma W_{\mathrm{ep}}\, z_t'(\lambda)\,d\lambda$. Since $z_t(\lambda)$ is non-decreasing, $(1-Z(a,t))_+ \le \int_0^1 (1-Z^t_a(\lambda))_+\,d\lambda$. Where $z_t(\lambda) < 1$, call $a$ active if $Z^t_a(\lambda) < 1$; by (1) the integrand satisfies
$$\gamma W_{\mathrm{ep}}z_t' + c\sum_{a=e}^{t}\big(1-Z^t_a\big)_+ g(a,t) = c\sum_{a\text{ active}} g(a,t)\big(Z^t_a+\beta+1-Z^t_a\big) = c(1+\beta)\sum_{a\text{ active}}g(a,t).$$
Where $z_t(\lambda) = 1$, every $Z^t_a(\lambda) \ge 1$ and both sides vanish. Integrating over $\lambda$ and summing over $t$,
$$\sum_{t=e}^{f}W_tz_t + c\sum_{t=e}^{f}\sum_{a=e}^{t}\big(1-Z(a,t)\big)_+g(a,t) \le c_j\sum_{e\le a\le t\le f}\alpha_{a,t}. \qquad\text{(2)}$$

*Step 2 (dual packing).* We show that for every $s \in [e,f]$
$$\sum_{t=s}^{f}\sum_{a=e}^{s}\alpha_{a,t} \le W_{\mathrm{ep}}. \qquad\text{(3)}$$
Concatenate the steps $s,\dots,f$ into one time axis $\tau \in [0, f-s+1]$, with $\tau = (t-s)+\lambda$, and let $Z_s(\tau) := Z^t_s(\lambda)$. Because $z_t(1) = z_t$ and $z_{t+1}(0) = 0$, $Z_s$ is continuous, non-decreasing and piecewise $C^1$, with $Z_s(0) = 0$. Let $\tau^*$ be the first time with $Z_s(\tau^*) = 1$, or $f-s+1$ if there is none.

- For $\tau > \tau^*$ and $a \le s$, $Z^t_a \ge Z_s \ge 1$, so no $\alpha_{a,t}$ with $a \le s$ grows.
- For $\tau < \tau^*$ (outside finitely many points), $z_t(\lambda) \le Z_s(\tau) < 1$, so (1) applies. Every $a \le s$ satisfies $Z^t_a \ge Z_s$, and $g \ge 0$ (Corollary 1). Dropping the terms with $a > s$ from (1) gives
$$Z_s'(\tau) = z_t'(\lambda) \ge \frac{c}{\gamma W_{\mathrm{ep}}}\big(Z_s(\tau)+\beta\big)\sum_{e\le a\le s:\;Z^t_a(\lambda)<1} g(a,t).$$

Hence
$$\sum_{t=s}^{f}\sum_{a=e}^{s}\alpha_{a,t} = \int_0^{\tau^*}\sum_{e\le a\le s:\;Z^t_a<1}g(a,t)\,d\tau \le \frac{\gamma W_{\mathrm{ep}}}{c}\int_0^{\tau^*}\frac{Z_s'(\tau)}{Z_s(\tau)+\beta}\,d\tau = \frac{\gamma W_{\mathrm{ep}}}{c}\ln\frac{Z_s(\tau^*)+\beta}{\beta} \le \frac{\gamma W_{\mathrm{ep}}}{c}\ln\frac{1+\beta}{\beta}.$$
By the definition of $\beta_j$, $(1+\beta)/\beta = e^{c/\gamma}$, so the right side equals $W_{\mathrm{ep}}$.

*Step 3 (charging to $O^*$).* Let $m_1 < \dots < m_\ell$ be the steps in $[e,f]$ at which $O^*$ builds a component containing $I_1$, and set $m_0 := e-1$ and $m_{\ell+1} := f+1$. Since $O^*$ is newest-first, the component built at $m_i$ is $U_{[1,m_i]}$, so $\Delta_{m_i}^{m_i}(O^*) = W_{m_i} \ge W_{\mathrm{ep}}$. On a gap $[m_i+1, m_{i+1}-1]$ no component containing $I_1$ is built. The block $S^*$ of $O^*_{m_i}$ containing $I_1$ is therefore never destroyed during the gap, and $S^* \subseteq U_{m_i}$ is disjoint from the gap's batches. By Fact R with this $S^*$, $\Delta_{m_i+1}^{m_{i+1}-1}(O^*) \ge P_{j-1}(m_i+1, m_{i+1}-1)$. Now split the pairs $e \le a \le t \le f$:

- *Pairs inside a gap* ($m_i < a \le t < m_{i+1}$). Since $\alpha \le g$, Corollary 1 gives
$$\sum_{m_i<a\le t<m_{i+1}}\alpha_{a,t} \le P_{j-1}(m_i+1,m_{i+1}-1) \le \Delta_{m_i+1}^{m_{i+1}-1}(O^*).$$
- *Pairs containing some $m_i$.* Assign each to the smallest $m_i \in [a,t]$. All pairs assigned to $m_i$ satisfy $a \le m_i \le t$, so by (3) with $s = m_i$ their total is at most $W_{\mathrm{ep}} \le \Delta_{m_i}^{m_i}(O^*)$.

The gaps and the steps $m_i$ partition $[e,f]$, so $\sum_{e\le a\le t\le f}\alpha_{a,t} \le \Delta_e^f(O^*)$. Together with (2) this proves the lemma. $\square$

### 4.9 Epoch crossings and completion of the induction

**Lemma 6.** Assuming $\mathcal{H}(j-1)$, $\;\mathbb{E}[\mathrm{cost}(\mathcal{A}_j(I))] \le c_j\,\mathrm{OPT}_j(I) + a_j\,\mathrm{wt}(I)$.

*Proof.* Given $\phi$, the algorithm pays $W_1 = w_1$ at step $1$, pays $W_{d_r} = W_{d_r-1}+w_{d_r}$ at each boundary $d_r$ with $r \ge 1$, and pays $\Delta_{E_r}(\mathcal{A}_j)$ inside each epoch. By Lemmas 4 and 5,
$$\mathbb{E}[\mathrm{cost}\mid\phi] \le w_1 + \sum_{r\ge1}\big(W_{d_r-1}+w_{d_r}\big) + \sum_{r}\Big(c_j\,\Delta_{E_r}(O^*) + a_{j-1}W(E_r)\Big).$$
Every item of $I_t$ lies in a component that $O^*$ builds at step $t$, so $w_1 \le \Delta_1^1(O^*)$ and $w_{d_r} \le \Delta_{d_r}^{d_r}(O^*)$. Since $c_j \ge 1$, and the boundaries and epochs partition $[1,n]$, we get
$$\mathbb{E}[\mathrm{cost}\mid\phi] \le c_j\,\mathrm{OPT}_j(I) + a_{j-1}\mathrm{wt}(I) + \sum_{t=2}^{n}\mathbf{1}[t\text{ is a boundary}]\;W_{t-1}.$$
For real $x \le y$ and uniform $\phi$, $\Pr[\lfloor y-\phi\rfloor > \lfloor x-\phi\rfloor] = \min(1, y-x)$, because the event says that $(x,y]$ contains a point of $\mathbb{Z}+\phi$. Hence, for $t \ge 2$,
$$W_{t-1}\Pr[t\text{ is a boundary}] = W_{t-1}\min\Big(1,\log_\gamma\frac{W_t}{W_{t-1}}\Big) \le \frac{W_{t-1}}{\ln\gamma}\ln\Big(1+\frac{w_t}{W_{t-1}}\Big) \le \frac{w_t}{\ln\gamma}.$$
Summing over $t$ and taking the expectation over $\phi$ gives the bound with $a_{j-1}+1/\ln\gamma = a_j$. $\square$

By induction, $\mathcal{H}(k)$ holds.

### 4.10 Proof of Theorem 1

Part 1 is Proposition 1. For part 2, every item of $I_t$ lies in a component built at step $t$ in any solution, so $\mathrm{wt}(I) \le \mathrm{OPT}_k(I)$, and $\mathcal{H}(k)$ gives $\mathbb{E}[\mathrm{cost}(\mathcal{A}_k(I))] \le (c_k+a_k)\,\mathrm{OPT}_k(I) = c(k)\,\mathrm{OPT}_k(I)$.

*Explicit bound.* Since $c_{j-1} \ge C_0$, we have $e^{c_{j-1}/\gamma} \ge e^{2\ln(2k)} = 4k^2$. Hence $\beta_j \le 1/(4k^2-1) \le 1/(2k)$, using $4k^2-2k-1 > 0$ for $k \ge 2$. Then
$$c_k = C_0\prod_{j=2}^{k}(1+\beta_j) \le C_0\Big(1+\frac{1}{2k}\Big)^{k-1} \le C_0\,e^{(k-1)/(2k)} < e^{1/2}C_0 < 2C_0 = 4e\ln(2k) + \frac{4k\ln(2k)}{(\ln(k+1))^3},$$
and $a_k = (k-1)/\ln\gamma$ exactly. Adding the two gives $c(k) \le U(k)$.

*Asymptotics.* Let $L := \ln(k+1)$. Then $\ln\gamma = \ln k - 3\ln L + \ln(1 + eL^3/k) = (1-o(1))\ln k$, so $a_k = (1+o(1))\,k/\ln k$. Also $2C_0 = O(\ln k + k/(\ln k)^2) = o(k/\ln k)$. Since $a_k \le c(k) \le U(k) \le a_k + 2C_0$, both $c(k)$ and $U(k)$ equal $(1+o(1))\,k/\ln k$. Convergence is slow: $U(k)\ln k/k - 1$ is of order $\ln\ln k/\ln k$. $\square$

### 4.11 Supporting finite checks

The script `verification/verify_k_comp_sublinear.py` (standard library only, fixed seeds) runs regression checks of individual steps. They are not part of the proof and cover no infinite domain, so no domain-coverage argument applies; the public claim relies on Sections 4.1 to 4.10 only. The blocks are:

1. *Exact rational arithmetic.* The dynamic program of Lemma 1(4) agrees with a brute-force search on 20 random weight vectors with $n = 4$ and $k \le 3$ (60 checks). The search enumerates covers built by adding, in a fixed order, sets that each cover a new item. This family contains every partition into at most $k$ sets, hence every newest-first solution, but not every cover. That both values equal the optimum over all covers therefore rests on [1, Theorem 4.1]. Lemma 2 holds for every index quadruple on 60 random weight vectors with $n = 9$ and $j \le 4$ (486,000 checks).
2. *Floating point.* The identity behind Lemma 4, integrated over all breakpoints of $\theta$, on 75 random instances with arbitrary $z$ (maximum relative error about $5\cdot10^{-16}$).
3. *Floating point.* The closed-form solution of (1), inequality (2) and the packing bound (3) on 160 random single epochs with ad hoc parameters. The largest load in (3) equals $W_{\mathrm{ep}}$ to nine digits, consistent with the tightness of Step 2.
4. *Floating point.* An end-to-end simulation of $\mathcal{A}_k$ for $k \in \{2,3,4\}$ over 4,200 steps, checking every cover and an empirical mean below $c(k)\,\mathrm{OPT}_k$. For these $k$, $c(k) > k$, so this block says nothing about sublinearity.
5. *Floating point.* The parameter bounds $\beta_j \le 1/(4k^2-1)$ and $c_k+a_k \le U(k)$ for $2 \le k \le 500$, and values of $U(k)$ up to $k = 10^9$.
6. *Floating point.* The smallest $k$ from which $c_k+a_k < k$, and from which $U(k) < k$, over $2 \le k \le 5000$.

## 5. Limitations and Open Questions

1. **The gain is asymptotic.** In double-precision evaluation, $c(k) = c_k+a_k$ is about $114.8$ at $k = 100$, so it exceeds $k$. It is at least $k$ for every $k \le 165$ and below $k$ for every $166 \le k \le 5000$. The closed form $U(k)$ is $154.3$ at $k = 100$ and is below $k$ exactly from $k = 352$ on in the same range. At $k = 10^6$, $c(k)/(k/\ln k) \approx 2.48$, and at $k = 10^9$, $U(k)/(k/\ln k) \approx 1.98$. The $(1+o(1))$ factor converges very slowly. For the small $k$ typical of storage systems, the deterministic ratio $k$ of [1] remains the better guarantee.
2. **Scope of the question.** The result answers one of several open questions that [1, Section 5.1] lists for this problem. It is a specialized question, not a central named problem of online algorithms.
3. **No matching lower bound.** We prove no lower bound. The lower bound $k$ of [1, Theorem 3.1] concerns deterministic algorithms only. We know of no non-trivial lower bound for randomized algorithms, so the true randomized ratio could lie anywhere from a constant up to $O(k/\log k)$. Our analysis of $\mathcal{A}_k$ is also not known to be tight.
4. **Oblivious adversary only.** The input must be fixed before the coins are drawn. The proof uses this when it applies the inductive hypothesis to phases determined by $\phi$ and $\theta$, which must be independent of the child coins. Adaptive adversaries are not covered.
5. **Plain additive weights only.** The decreasing-weights, LSM and general set-cost variants of [1] are not covered. Lemma 2 uses the additive identity $W(a_1,m_1)+W(a_2,m_2) = W(a_1,m_2)+W(a_2,m_1)$ and newest-first optimality. Mathieu et al. list newest-first optimality as open for the decreasing-weights and LSM variants [1, Section 5.1].
6. **Hand proof, not machine-checked.** Theorem 1 rests on the written argument above. Internal review of an earlier draft found two local gaps. The first was in a self-contained re-proof of the cited newest-first theorem: its greedy step did not restrict successor intervals to those starting no earlier than the item's arrival, and its final structural step needed a different justification. The second was the extension step of the zero-weight-prefix reduction. This manuscript replaces both passages: it cites [1, Theorem 4.1] directly and uses only the restriction direction of the reductions (Section 4.1). The replacement text was written after the blinded review and has not been re-reviewed by those reviewers (Section 6.1). An informal remark of that draft about an $\Omega(\log k)$ lower bound concerned a recurrence for one family of algorithms. It is not a lower bound for all randomized algorithms and is omitted here.
7. **Finite checks are regression only.** Most checks use floating point and small $n$. The simulator's tolerance cutoffs depart from the exact-arithmetic algorithm at extreme weights: it skips the update (1) when its coefficient falls below $10^{-30}$, and it fails with an overflow error for weights near $10^{308}$. The end-to-end simulation covers only $k \le 4$, where $c(k) > k$. Its input format has no empty batches (one weight per step), and its harness would divide by zero on an all-zero instance, where $\mathrm{OPT}_k = 0$.
8. **Model of computation.** The algorithm uses real-valued uniform random variables and exact evaluation of $\exp$ and $\ln$. An implementation with finite precision only approximates it.
9. **Literature coverage.** The priority screen behind this release capped secondary forward-citation hits and read the primal-dual monograph [2] only at the abstract level. We cite [2] only for the general method its abstract describes. Unindexed or concurrent work cannot be ruled out.

Open questions: Is the randomized ratio $\Theta(k/\log k)$, polylogarithmic in $k$, or in between? Can a constant-factor improvement in the analysis move the crossover to small $k$? Do similar bounds hold for the decreasing-weights and LSM variants, or against adaptive adversaries?

## 6. Provenance, Verification Summary, and References

### 6.1 Provenance and review

This result was produced by an AI-driven research workflow. The problem is the open question of [1, Section 5.1]. AI models selected the problem, ran a literature and priority screen, wrote the proof and the regression checks, and prepared this manuscript. Blinded internal proof review by AI models from two different model families covered an earlier draft of the proof. Each reviewer re-derived that draft's argument and reported no blocking defect. Between them they noted the local repairs described in Section 5, item 6, and the limits of the finite checks. The following parts of this manuscript were written after that review and were not re-reviewed by those reviewers: the restriction fact and both reductions in Section 4.1, the cited form of Lemma 1(1) together with the restriction-based proofs of Lemma 1(2) to 1(4), the expanded proof of Proposition 1, and the crossover scan (block 6 of the script) that gives the values 166 and 352. An automated literature screen found no prior randomized $o(k)$ bound for this problem. No human mathematical review, external peer review or third-party reproduction has been performed (`review_status: internally-reviewed`).

### 6.2 Verification summary

The verifier `python3 tools/verify.py randomized-k-component-dynamization-k-over-log-k --publish` runs the auxiliary script of Section 4.11 and checks its summary lines. It reports `MANUAL REVIEW`, because the claim rests on the written proof.

| Claim | Kind | Evidence | Anchor |
| :--- | :--- | :--- | :--- |
| `T1` | `theorem` | `analytical-proof` | `#t1` |


### 6.3 References

1. C. Mathieu, R. Rajaraman, N. E. Young, and A. Yousefi. Competitive data-structure dynamization. Proceedings of the ACM-SIAM Symposium on Discrete Algorithms (SODA 2021), pp. 2269-2287; ACM Transactions on Algorithms 20(4), 2024, doi:10.1145/3672614; [arXiv:2011.02615v4](https://arxiv.org/abs/2011.02615v4). Used: Definitions 1.1 and 1.6, Theorems 3.1, 3.2, 3.9 and 4.1, Sections 1.2, 1.3, 1.4, 5 and 5.1.
2. N. Buchbinder and J. Naor. The design of competitive online algorithms via a primal-dual approach. Foundations and Trends in Theoretical Computer Science 3(2-3):93-263, 2009, [doi:10.1561/0400000024](https://doi.org/10.1561/0400000024).
