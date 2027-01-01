# A 5/3-Competitive Deterministic Algorithm for Preemptive FIFO Buffer Management

## Abstract

We present a deterministic online algorithm for preemptive FIFO buffer management with arbitrary positive real packet values and prove that its competitive ratio is at most $5/3 \approx 1.66667$ with zero additive constant, for every integer buffer capacity $B \ge 1$. On each arrival of value $v > 0$, the algorithm deletes the earliest buffered packet of value at most $v/3$ if one exists, then deletes the earliest remaining packet of value at most $v/15$ if one exists, and appends $v$ (performing these preemptions even when free space remains, so up to two stored packets may be discarded per arrival); if no packet has value at most $v/3$, it appends $v$ when space permits and otherwise replaces the earliest minimum when $v$ strictly exceeds it. The proof combines a maximum-first shadow priority queue with an order-dependent potential defined as an infimum over all FIFO prefix cuts and a value threshold. This strictly improves upon the previously best known deterministic upper bound of $\sqrt{3} \approx 1.73205$ (Englert and Westermann, 2009) by $\delta = \sqrt{3} - 5/3 > 0.06538$. We further prove that $5/3$ is tight for this rule as a uniform bound over all capacities $B \ge 1$ (even allowing sequence-independent additive constants $C_B$; at $B = 1$ the ratio is $1$) and optimal over all deterministic FIFO policies defined by finite descending lists of fixed preemption thresholds (varying arbitrarily with $B$ and permitting sequence-independent additive constants $C_B$). A single-threshold specialization of the same proof establishes a new upper bound showing that Preemptive Greedy $\mathrm{PG}(2 + \sqrt{2})$ (at most one discard per arrival, even with free space) achieves competitive ratio at most $1 + 1/\sqrt{2} \approx 1.70711$ with zero additive constant (beating $\sqrt{3}$ by $\sqrt{3} - (1 + 1/\sqrt{2}) > 0.02494$), matching the $2 - 1/\beta$ waiting-phase lower bound of Kesselman, Mansour, and van Stee (2005; CWI Report SEN-E0317, 2003, Theorem 3.7) evaluated at $\beta = 2 + \sqrt{2}$ and the $1 + 1/\sqrt{2}$ lower bound of Englert and Westermann (2009, Theorem 8). This proves Englert and Westermann's (2009, Section 1.3) conjecture that their $1 + 1/\sqrt{2}$ lower bound on the competitive ratio of PG is tight—specifically settling that the best uniform competitive ratio of the single-threshold $\mathrm{PG}(\beta)$ family over $\beta > 1$ (with free-space preemption) is exactly $1 + 1/\sqrt{2}$, attained at $\beta = 2 + \sqrt{2}$ (it does not settle the general deterministic FIFO optimum, which remains open in $[1.419, 5/3]$, nor fixed small capacities such as $B = 1$, nor other individual values of $\beta$). Thus $1 + 1/\sqrt{2}$ is tight uniformly over $B \ge 1$ and optimal among all fixed-ratio, earliest-eligible single-threshold FIFO rules with greedy fallback (state-dependent one-discard rules are not covered). To our knowledge as of 2027-01-01, no published deterministic online algorithm for general-value preemptive FIFO buffer management achieves a competitive ratio below $\sqrt{3}$, and no prior source proves the $1 + 1/\sqrt{2}$ upper bound for $\mathrm{PG}(2 + \sqrt{2})$ or settles the PG conjecture. Finally, we report exact finite verification checking the Section 2.3 constant identities, sampled Section 4.2 barrier parameter inequalities, $t = 1$ cuts and two action deltas, $22$ rational witness replays (comparing online reward against the shadow queue upper bound, not an explicit FIFO offline schedule), exact $\mathbb{Q}(\sqrt{2})$ checks and $7$ witness replays for $\mathrm{PG}(2 + \sqrt{2})$, and the scaled potential across all $107{,}829$ states and $646{,}974$ events over alphabet $\{1,3,5,15,16\}$ for $B \le 4$.

---

## 1. Problem Model, Prior Work, and Overview

### 1.1 Model

A buffer of integer capacity $B \ge 1$ starts empty and processes a finite sequence of discrete time steps (slots). Each slot consists of:

1. **Arrival phase:** Zero or more packets with positive real values arrive sequentially in a fixed order. Upon each arrival $v > 0$, an online algorithm may discard any subset of currently stored packets (including when the buffer is not full), and must accept or reject $v$. Accepted packets are appended to the tail of the queue, preserving FIFO order, and the queue size may never exceed $B$.
2. **Transmission phase:** If the queue is nonempty, the packet at its head is transmitted and removed, contributing its value to the algorithm's total reward.

After the final arrival batch, the buffer drains via empty-arrival transmission steps until empty (so every packet remaining in the queue is eventually sent). For a deterministic algorithm $\mathrm{ALG}$ and an optimal offline schedule $\mathrm{OPT}$ (which knows the entire arrival sequence in advance), $\mathrm{ALG}$ has competitive ratio at most $r$ with zero additive constant if $\mathrm{OPT}(\sigma) \le r \cdot \mathrm{ALG}(\sigma)$ for every capacity $B \ge 1$ and every finite arrival sequence $\sigma$.

**Disclosure on discards.** The two-threshold algorithm of Claim C1 may discard up to **two** stored packets per arrival, and performs threshold-triggered discards **even when free space remains** in the buffer. Discarding without a full-buffer condition is permitted in the general preemptive FIFO buffer management model of Kesselman, Mansour, and van Stee (2005; ESA 2003), which allows the algorithm to decide at each step which packets to drop; their Preemptive Greedy ($\mathrm{PG}(\beta)$)—also analyzed under the same free-space-preemption definition in Englert and Westermann (2009, author PDF, Section 3)—preempts one packet at threshold $v/\beta$ with no full-buffer condition (at most one discard per arrival). Performing up to two discards per arrival is admissible in that general model and is a real difference from $\mathrm{PG}$. (By contrast, Hsieh and Liang, 2026, Section 2.1, allow preempting "any resident packet to free capacity", which does not expressly address discarding when free space remains.) Our single-threshold result for $\mathrm{PG}(2 + \sqrt{2})$ (Claim C4, Section 4.1) performs at most **one** discard per arrival, matching $\mathrm{PG}$'s discard limit while still preempting with free space.

### 1.2 Prior work

| Model | Policy | Upper bound | Lower bound | Reference |
| :--- | :--- | :--- | :--- | :--- |
| Arbitrary values | Greedy | $2$ *(secondary)* | $2$ (tight; e.g., Li, 2011; §3 with $x = 0$) | Kesselman et al. (2004; STOC 2001) |
| Arbitrary values | General deterministic | — | $\sqrt{2} \approx 1.414$ *(secondary)* | Andelman, Mansour, and Zhu (2003) |
| Arbitrary values | General deterministic | — | $1.419$ | Kesselman, Mansour, and van Stee (2005; CWI 2003) |
| Arbitrary values | Preemptive Greedy($\beta$) | $1.983$ | $\phi \approx 1.618$ (every $\beta$; Thm. 3.7, CWI report) | Kesselman, Mansour, and van Stee (2005; CWI 2003) |
| Arbitrary values | Modified PG($\beta$) | $7/4 = 1.75$ *(secondary)* | — | Bansal et al. (2004) |
| Arbitrary values | PG ($\beta = 2 + \sqrt{3}$) | $\sqrt{3} \approx 1.732$ | $1 + 1/\sqrt{2} \approx 1.707$ (for PG; Thm. 8, conjectured tight in §1.3) | Englert and Westermann (2009) |
| Arbitrary values | PG ($\beta = 2 + \sqrt{2}$) | **$1 + 1/\sqrt{2} \approx 1.707$** (new; settles PG conjecture) | $1 + 1/\sqrt{2}$ (KMvS 2003 Thm. 3.7 at $\beta = 2+\sqrt{2}$; EW 2009 Thm. 8; §4.1 handles $B$-dependent $x_B$, $C_B$) | **This work (C4, upper bound)**; Kesselman et al. (2003/2005); Englert and Westermann (2009) |
| Arbitrary values | Two-threshold $(1/3, 1/15)$ | **$5/3 \approx 1.667$** | **$5/3$** (fixed-threshold family) | **This work (C1, C2)** |

*(Table entries marked "secondary" were not verified against those papers' full PDFs directly; see `literature.md` for exact provenance. The non-preemptive two-value Greedy policy of Aiello et al. is omitted because it forbids preemption and has unbounded ratio here as $\alpha \to \infty$.)*

Hsieh and Liang (`arXiv:2604.26349v1`, 2026-04-29) explicitly confirm that $\sqrt{3}$ remained the best known deterministic upper bound for classical preemptive FIFO buffer management alongside the general deterministic lower bound $1.419$ of Kesselman, Mansour, and van Stee (2005). *(Note that $\phi \approx 1.618$ is Kesselman et al.'s lower bound for $\mathrm{PG}(\beta)$, Theorem 3.7 of CWI Report SEN-E0317, 2003—not for Greedy, which is tight at $2$, as also noted even for two values by Li, 2011, `arXiv:1005.3835v3`, and reproduced by our Section 3 waiting phase with $x = 0$.)* Moreover, Hsieh and Liang's Corollary 15 states that substituting any $\beta$-competitive fallback algorithm into their learning-augmented framework yields 1-consistency, $\eta$-smoothness, and asymptotic $\beta$-robustness. (Note that Veselý, Chrobak, Jeż, and Sgall, *SIAM J. Comput.* 51(5):1626–1691, 2022; `arXiv:1807.07177`, achieve $\phi \approx 1.618$ for the distinct bounded-delay/deadline packet scheduling problem, not the FIFO buffer model. Also, Al-Bawani, Englert, and Westermann, LATIN 2016 / *Algorithmica* 80(3):1073–1092, 2018, state in their primary publisher abstract that they prove a $1 + 1/\sqrt{2}$ lower bound for deterministic *comparison-based* FIFO algorithms; this does not conflict with ratio-threshold policies such as $\mathrm{PG}(\beta)$ or $(1/3, 1/15)$.)

An external literature search conducted on 2027-01-01 across arXiv and indexed web/scholarly sources found no published deterministic online algorithm for general-value preemptive FIFO buffer management with competitive ratio below $\sqrt{3}$, nor the $(1/3, 1/15)$ two-threshold rule or its prefix-cut potential. Full search coverage and excluded non-matching bounds are documented in `literature.md`.

### 1.3 Why a second preemption helps

A single-threshold specialization of our proof (Section 4.1) gives $r = 1 + 1/\sqrt{2} \approx 1.70711$ using $b = 1/\sqrt{2}$, $c = b^2 = 1/2$, and $\theta = 1 - b = 1/(2+\sqrt{2})$, where the crude prefix-charge increase bound $(1 - c)t = ct$ suffices for a single deletion. Lowering $c$ below $1/2$ breaks that crude bound when exactly one deletion lies in the analyzed prefix. Adding a second preemption threshold $\eta = (1 - 2c)/r = 1/15$ forces every surviving packet in a one-deletion prefix to exceed $\eta v$, reducing the charge increase from $(1 - c)t$ back to $ct$, while $r(\theta + \eta) = b = 2/3$ absorbs the total deletion loss. *(Related direction: Englert and Westermann, 2009, author PDF, Section 3, p. 11, suggested overcoming PG's limitation at large $\beta$ by combining the values of more than one packet for preemption, as achieved for two values by their account strategy. Our rule pursues the complementary direction of allowing one arriving packet to preempt up to two resident packets at fixed thresholds $v/3$ and $v/15$.)*

---

## 2. Algorithm, Shadow Dominance, and Potential Function

### 2.1 Algorithm

Fix thresholds $\theta = 1/3$ and $\eta = 1/15$. Process each arrival $v > 0$ sequentially on the current ordered FIFO queue $Q = (q_1, \dots, q_n)$, $0 \le n \le B$:

- **Preemption branch:** If there is any packet in $Q$ with value at most $v/3$, remove the earliest such packet to obtain $R$. Then, if there is any packet in $R$ with value at most $v/15$, remove the earliest such packet. Append $v$ to the tail. *(Performed even when $n < B$.)*
- **Non-preemption branch:** Otherwise (every $q \in Q$ satisfies $q > v/3$), append $v$ if $n < B$. If $n = B$, let $y = \min(v, \min Q)$; if $v \le \min Q$, reject $v$; otherwise remove the earliest index with value $y$ and append $v$.

After each batch, transmit the head packet if $Q$ is nonempty. No operation reorders surviving packets or allows $|Q| > B$. In the preemption branch, if two packets $y_1, y_2$ are removed (first at $\le v/3$, second at $\le v/15$), then $y_1$ necessarily precedes $y_2$ in the original queue $Q$, because every packet preceding $y_1$ strictly exceeds $v/3 > v/15$.

### 2.2 Maximum-first shadow dominance

For analysis, maintain a virtual multiset $S$ of size at most $B$ that starts empty, inserts every arriving packet $v$ and discards a minimum element if $|S| > B$, and removes a maximum element at each transmission step when nonempty.

**Lemma 1 (Shadow dominance).** After draining, the total value transmitted by $S$ is at least the total value transmitted by any feasible schedule $\mathcal{A}$ (including schedules that reject, discard voluntarily, or even reorder packets).

*Proof.* Fix any threshold $x > 0$. For any schedule, let $D(x)$ count transmitted packets of value $\ge x$, and let $T(x)$ count transmitted plus currently buffered packets of value $\ge x$. Initially $D = T = 0$ for both $S$ and $\mathcal{A}$.

- On arrival of $v$, let $I = \mathbf{1}[v \ge x]$. For $S$, $D'_S = D_S$ and $T'_S = \min(T_S + I, D_S + B)$. For $\mathcal{A}$, even with rejections or voluntary discards, $D'_{\mathcal{A}} = D_{\mathcal{A}}$ and $T'_{\mathcal{A}} \le \min(T_{\mathcal{A}} + I, D_{\mathcal{A}} + B)$. Any extra voluntary discards between events leave $D_{\mathcal{A}}$ unchanged and only decrease $T_{\mathcal{A}}$.
- On transmission, $S$ updates $D'_S = \min(D_S + 1, T_S)$ and $T'_S = T_S$, whereas $\mathcal{A}$ satisfies $D'_{\mathcal{A}} \le \min(D_{\mathcal{A}} + 1, T_{\mathcal{A}})$ and $T'_{\mathcal{A}} \le T_{\mathcal{A}}$.

Both update maps for $S$ are coordinatewise nondecreasing, so by induction $D_{\mathcal{A}}(x) \le D_S(x)$ and $T_{\mathcal{A}}(x) \le T_S(x)$ hold at every step. After $B$ drain slots, both buffers are empty and $D_{\mathcal{A}}(x) \le D_S(x)$ holds for every $x > 0$. Integrating $\int_0^\infty D(x)\,dx$ yields $\mathrm{value}(\mathcal{A}) \le \mathrm{value}(S)$. $\square$

### 2.3 Potential function

Set the exact rational constants
$$b = \frac{2}{3}, \qquad r = 1 + b = \frac{5}{3}, \qquad c = b^2 = \frac{4}{9}, \qquad \theta = \frac{1 - c}{r} = \frac{1}{3}, \qquad \eta = \frac{1 - 2c}{r} = \frac{1}{15}.$$
These satisfy
$$r(\theta + \eta) = b, \qquad b - c = b\theta, \qquad c + r\theta = 1, \qquad r\eta = 1 - 2c, \qquad \eta < \theta < c < b < 1, \qquad 1 - c \le 2c.$$

Write $Q = (q_1, \dots, q_n)$ with $0 \le n \le B$. For each cut $0 \le i \le n$, let $P_i = (q_1, \dots, q_i)$ be the prefix and $R_i = (q_{i+1}, \dots, q_n)$ be the suffix. For $u \in \mathbb{R}$, write $u_+ = \max(u, 0)$. For $t \ge 0$, define
$$E_t(X) = \sum_{x \in X} (x - t)_+, \qquad a_t(q) = \min(t, ct + rq) = ct + r\min(q, \theta t).$$
The two expressions for $a_t(q)$ agree since $c + r\theta = 1$; in particular $ct \le a_t(q) \le t$.

Define $H_i(Q, S, t)$ as the sum of the $i$ largest entries (counting multiplicities) of the combined multiset
$$\{a_t(q) : q \in P_i\} \uplus \{\min(s, t) : s \in S\},$$
with $H_0(Q, S, t) = 0$. (Since $|P_i| = i$, the combined multiset always has at least $i$ entries.) Define the cut potential and overall potential by
$$V_i(Q, S, t) = r \sum_{q \in P_i} q + r E_t(R_i) + bBt - E_t(S) - H_i(Q, S, t),$$
$$V(Q, S) = \inf_{0 \le i \le n,\; t \ge 0} V_i(Q, S, t).$$

**Finiteness and empty states.** Because $H_i \le ict + r\sum_{q \in P_i} q + \sum_{s \in S} s$ and $b \ge c$ with $i \le n \le B$, we have $V_i(Q, S, t) \ge (bB - ic)t - 2\sum_{s \in S} s \ge -2\sum_{s \in S} s$. Thus $V(Q, S)$ is finite for every $(Q, S)$. When $Q = \emptyset$, only $i = 0$ exists and $V_0(\emptyset, S, t) = bBt - E_t(S)$ is strictly increasing in $t \ge 0$ (its right-derivative is at least $bB > 0$), so its infimum is attained at $t = 0$:
$$V(\emptyset, S) = -\sum_{s \in S} s, \qquad \text{and in particular} \qquad V(\emptyset, \emptyset) = 0.$$

**Lemma 2 (Last cut).** For every state $(Q, S)$ with $|Q| = n \le B$ and every $t \ge 0$, $V_n(Q, S, t) \ge V_0(Q, S, \theta t)$.

*Proof.* Every prefix term satisfies $a_t(q) \ge ct$. Any choice of $n$ entries from $\{a_t(q) : q \in Q\} \uplus \{\min(s, t) : s \in S\}$ starts from the $n$ prefix terms and substitutes some subset of shadow terms, each displacing a prefix term at least $ct$. Therefore
$$H_n(Q, S, t) \le nct + r \sum_{q \in Q} \min(q, \theta t) + \sum_{s \in S} (\min(s, t) - ct)_+.$$
Using the exact identity $(s - t)_+ + (\min(s, t) - ct)_+ = (s - ct)_+$ (valid for all $s \in \mathbb{R}$, $t \ge 0$, and $0 \le c \le 1$) and $q - \min(q, \theta t) = (q - \theta t)_+$, we obtain
$$V_n(Q, S, t) \ge r E_{\theta t}(Q) + (bB - cn)t - E_{ct}(S) \ge r E_{\theta t}(Q) + bB\theta t - E_{\theta t}(S) = V_0(Q, S, \theta t),$$
where the second inequality uses $n \le B$, $b - c = b\theta$, and $\theta \le c$. $\square$

In particular, whenever $Q'$ is nonempty (of length $n' \ge 1$), to lower-bound $V(Q', S')$ it suffices to bound $V'_i(t)$ for cuts $0 \le i \le n' - 1$, ensuring that any newly appended packet lies in the suffix $R'_i$.

---

## 3. Headline Claims and Proofs

<a id="c1"></a>
### Claim C1: $5/3$-competitiveness for all $B \ge 1$ and arbitrary positive packet values

**Theorem 1.** *For every integer $B \ge 1$ and every finite arrival sequence of positive real packet values (processed sequentially in batches, sending the head after each batch and draining after the last batch), the two-threshold FIFO algorithm of Section 2.1 satisfies $\mathrm{OPT} \le \frac{5}{3}\,\mathrm{ALG}$ with zero additive constant. In particular, it improves upon $\sqrt{3}$ by $\delta = \sqrt{3} - 5/3 > 0.06538$ (since $25 < 27$).*

*Proof.* Let $A$ and $O$ denote the cumulative transmitted values of the online algorithm and the shadow queue $S$, respectively. Using primes for post-event quantities and omitting unchanged arguments, we prove that the invariant
$$rA - O + V(Q, S)$$
never decreases at any service or arrival event.

#### Service events

Let $h$ be the value sent by $Q$ ($0$ if $Q$ is empty) and $m = \max S$ ($0$ if $S$ is empty). We show $rh - m + V(Q', S') \ge V(Q, S)$.

If $Q = \emptyset$, then $Q' = \emptyset$, $h = 0$, and $V(\emptyset, S') - V(\emptyset, S) = -\sum S' + \sum S = m$, so equality holds.

Otherwise $|Q| = n \ge 1$, $h = q_1$, and $|Q'| = n - 1$. Fix any new cut $0 \le i \le n - 1$ and any $t \ge 0$. The old cut $i + 1$ has the same suffix ($R_{i+1} = R'_i$), prefix $P_{i+1} = (h) + P'_i$, and shadow excess difference $E_t(S) - E_t(S') = (m - t)_+$. The combined list for $H_{i+1}(Q, S, t)$ contains all entries of the list for $H'_i(Q', S', t)$ together with $a_t(h)$ and (if $S \ne \emptyset$) $\min(m, t)$. Selecting the $i$ maximizing entries for $H'_i(Q', S', t)$ plus $\min(m, t)$ (or $a_t(h) \ge 0 = \min(m, t)$ if $S = \emptyset$) yields
$$H_{i+1}(Q, S, t) \ge H'_i(Q', S', t) + \min(m, t).$$
Consequently,
$$V'_i(t) - V_{i+1}(t) = -rh + (E_t(S) - E_t(S')) + (H_{i+1} - H'_i) \ge -rh + (m - t)_+ + \min(m, t) = -rh + m.$$
Hence $rh - m + V'_i(t) \ge V_{i+1}(t) \ge V(Q, S)$ for all $0 \le i \le n - 1$ and $t \ge 0$. Taking infima gives the service inequality.

#### Arrival events

For an arriving packet $v > 0$, $A$ and $O$ are unchanged, so we show $V(Q', S') \ge V(Q, S)$. First observe two general bounds for any fixed prefix $P$ of length $i$ and threshold $t \ge 0$:

1. $E_t(S') - E_t(S) \le (v - t)_+$, since $S'$ inserts $v$ and discards at most one packet.
2. If every $q \in P$ satisfies $a_t(q) \ge L$, then
   $$H_i(P, S', t) - H_i(P, S, t) \le (\min(v, t) - L)_+.$$
   Indeed, for $i = 0$ the left-hand side is $0$. For $i \ge 1$, discarding a shadow element cannot increase the top-$i$ sum, so $H_i(P, S', t) \le H_i(P, S \uplus \{v\}, t)$. If a maximizing $i$-selection for $(P, S \uplus \{v\})$ does not use the new copy of $\min(v, t)$, the difference is at most $0$. Otherwise remove that copy, leaving $i - 1$ entries from the old list; since $|P| = i$, at least one prefix entry $a_t(q) \ge L$ remains unused and can replace it, giving the bound.
   In particular, whenever every $q \in P$ satisfies $q \ge \theta v$, we have
   $$a_t(q) = ct + r\min(q, \theta t) \ge ct + r\theta\min(v, t) = ct + (1 - c)\min(v, t) \ge \min(v, t),$$
   so taking $L = \min(v, t)$ gives $H_i(P, S', t) \le H_i(P, S, t)$.

Every arrival leaves a nonempty queue $Q'$ of length $n' \ge 1$. By Lemma 2, it suffices to show that for every $0 \le i < n'$ and every $t \ge 0$, there exists an old cut with $V'_i(t) \ge V_{i_{\text{old}}}(t)$ (or $V'_i(t) \ge V(Q, S)$).

**Case 1: Preemption branch or free append.** Here $Q'$ is formed from $Q$ by deleting $d \in \{0, 1, 2\}$ entries $y_1, \dots, y_d$ (in their original queue order) and appending $v$, with $y_j \le \alpha_j v$ where $\alpha_1 = \theta = 1/3$ and $\alpha_2 = \eta = 1/15$. Fix $0 \le i < n'$ and $t \ge 0$.

If $i = 0$, take $k = 0$ and pair $P'_0 = \emptyset$ with $P_0 = \emptyset$; all $d$ deletions lie in the old suffix $R_0$. If $i \ge 1$, the last packet of $P'_i$ lies in $Q$ (since $i < n'$ and $v$ is last); write its index in $Q$ as $i + k$, so $P'_i$ is obtained from $P_{i+k}$ by deleting the first $k$ deletions $y_1, \dots, y_k$ ($0 \le k \le d$), and $R'_i$ is obtained from $R_{i+k}$ by deleting $y_{k+1}, \dots, y_d$ and appending $v$.

Holding the shadow fixed at $S$, the list for $(P_{i+k}, S)$ consists of the list for $(P'_i, S)$ together with $a_t(y_1), \dots, a_t(y_k)$, so selecting the $i$ maximizers of $(P'_i, S)$ plus all $k$ terms gives
$$H_{i+k}(Q, S, t) - H_i(P'_i, S, t) \ge \sum_{j=1}^k a_t(y_j).$$
Now bound the increase $H_i(P'_i, S', t) - H_i(P'_i, S, t)$ using observation (2) above:

- **$k = 0$:** Every packet in $P'_i$ precedes the first deletion (or no packet was eligible), so every $q \in P'_i$ satisfies $q > \theta v$. Thus the increase is at most $0$.
- **$k = 1$:** Every packet in $P'_i$ either preceded $y_1$ (hence $> \theta v > \eta v$) or lay between $y_1$ and any second deletion (hence $> \eta v$, because the earliest remaining packet $\le \eta v$ was chosen for $y_2$, or none existed). Using $\eta < \theta$ and $r\eta = 1 - 2c$, every $q \in P'_i$ satisfies
  $$a_t(q) = ct + r\min(q, \theta t) \ge ct + r\eta\min(v, t) = ct + (1 - 2c)\min(v, t) \ge \min(v, t) - ct,$$
  since $2ct \ge 2c\min(v, t)$. Thus taking $L = \min(v, t) - ct$ bounds the increase by at most $ct$.
- **$k = 2$:** Every $q \in P'_i$ satisfies $a_t(q) \ge ct$, so the increase is at most $(\min(v, t) - ct)_+ \le (1 - c)t \le 2ct$ (as $1 - c = 5/9 \le 8/9 = 2c$).

In all three cases the increase is at most $kct$, so
$$H_{i+k}(Q, S, t) - H'_i(Q', S', t) \ge \sum_{j=1}^k a_t(y_j) - kct.$$
Substituting $a_t(y_j) - ry_j - ct = -r(y_j - \theta t)_+$ and $r - 1 = b$, we get
$$\begin{aligned}
V'_i(t) - V_{i+k}(t)
&\ge b(v - t)_+ + \sum_{j=1}^k \big(a_t(y_j) - ry_j - ct\big) - r \sum_{j=k+1}^d (y_j - t)_+ \\
&= b(v - t)_+ - r \sum_{j=1}^k (y_j - \theta t)_+ - r \sum_{j=k+1}^d (y_j - t)_+ \\
&\ge \Big(b - r \sum_{j=1}^d \alpha_j\Big)(v - t)_+ \ge \big(b - r(\theta + \eta)\big)(v - t)_+ = 0.
\end{aligned}$$
Here we used $(y_j - \theta t)_+ \le \alpha_j(v - t)_+$ (from $y_j \le \alpha_j v$ and $\alpha_j \le \theta$, $t \ge 0$) and $(y_j - t)_+ \le \alpha_j(v - t)_+$ (from $y_j \le \alpha_j v$ and $\alpha_j \le 1$, $t \ge 0$).

**Case 2: Full queue ($n = B$) with no eligible packet.** Every $q \in Q$ satisfies $q > \theta v$. Set $y = \min(v, \min Q) > 0$; every entry of $Q'$ is at least $y$. Fix $0 \le i < B$ and $t \ge 0$.

- *Subcase $t \ge y$.*
  - If $v$ is rejected ($v = y \le \min Q$), then $Q' = Q$, $(v - t)_+ = 0$, and every $q \in P_i$ exceeds $\theta v$, so $E_t(S') \le E_t(S)$ and $H'_i \le H_i$, giving $V'_i(t) \ge V_i(t)$.
  - If $v$ replaces an earliest minimum $q_j = y < v$ with $j > i$, then $P'_i = P_i$ (all $> \theta v$), so $H'_i \le H_i$. In the suffix, removing $y$ leaves $E_t$ unchanged since $t \ge y$, and appending $v$ contributes $r(v - t)_+$, so $V'_i(t) - V_i(t) \ge b(v - t)_+ \ge 0$.
  - If $v$ replaces an earliest minimum $q_j = y < v$ with $j \le i < B$, put $w = q_{i+1}$. Then $w \ge y$ and all entries of $P'_i$ come from $Q$ (hence exceed $\theta v$). Thus $P'_i$ replaces $y$ by $w$ in $P_i$, and $R'_i$ replaces $w$ by $v$ in $R_i$. Because $a_t(w) \ge a_t(y)$, replacing $a_t(y)$ by $a_t(w)$ increases the top-$i$ sum at fixed shadow $S$ by at most $a_t(w) - a_t(y)$, and changing $S$ to $S'$ does not increase it further since all entries of $P'_i$ exceed $\theta v$. Using $w - (w - t)_+ = \min(w, t)$, we obtain
    $$V'_i(t) - V_i(t) \ge b(v - t)_+ + r(\min(w, t) - y) - \big(a_t(w) - a_t(y)\big).$$
    Now $a_t(w) - a_t(y) = r(\min(w, \theta t) - \min(y, \theta t))$. For fixed $w \ge y$, the function $u \mapsto \min(w, u) - \min(y, u)$ is nondecreasing on $\mathbb{R}$. Since $\theta t \le t$ and $y \le t$, we have $\min(w, \theta t) - \min(y, \theta t) \le \min(w, t) - \min(y, t) = \min(w, t) - y$, so $V'_i(t) - V_i(t) \ge b(v - t)_+ \ge 0$.

- *Subcase $0 \le t < y$.* Every entry of $Q'$ is at least $y > t$, and $|Q'| = B$. For every $q \in P'_i$, we have $q = (q - t)_+ + t$, so $r\sum_{q \in P'_i} q + r E_t(R'_i) = r E_t(Q') + rit$. Since every entry in the combined list for $H'_i$ is at most $t$, we have $H'_i \le it$, hence
  $$V'_i(t) - V'_0(t) = rit - H'_i(Q', S', t) \ge (r - 1)it = bit \ge 0.$$
  Next, raising the threshold from $t$ to $y$ decreases $r E_t(Q')$ by exactly $rB(y - t)$ (all $B$ entries are $\ge y$), increases $bBt$ by $bB(y - t)$, and increases $-E_t(S')$ by at most $B(y - t)$ (since $|S'| \le B$). Because $r - b - 1 = 0$, we obtain $V'_0(t) \ge V'_0(y)$. Applying the already proved subcase $t = y$ at $i = 0$ yields $V'_0(y) \ge V_0(y) \ge V(Q, S)$.

Thus $rA - O + V(Q, S)$ never decreases. Starting empty ($A = O = 0$, $V(\emptyset, \emptyset) = 0$) and draining completely after the final batch ($V(\emptyset, \emptyset) = 0$) yields $rA \ge O$. By Lemma 1, $\mathrm{OPT} \le O \le \frac{5}{3} A$. $\square$

---

<a id="c2"></a>
### Claim C2: Tightness of $5/3$ and optimality over fixed descending threshold lists

**Theorem 2.** *The competitive ratio $5/3$ is tight for the $(1/3, 1/15)$ rule (as a uniform bound over all capacities, even with sequence-independent additive constants $C_B$). More generally, consider any family of deterministic FIFO policies specified at each capacity $B \ge 1$ by a finite descending list of fixed thresholds $1 > x_B \ge y_B \ge a_{B,3} \ge \cdots \ge 0$ (padded by zeros): on arrival $v$, for each successive threshold $a$, delete the earliest remaining packet of value $\le av$ if present, stopping at the first failure (even with free space); if any deletion occurred, append $v$, and otherwise apply the earliest-minimum greedy fallback. If such a family achieves a uniform ratio $R$ (even allowing a sequence-independent additive constant $C_B$), then $R \ge 5/3$.*

*(Remark: uniformity over $B$ is essential; at fixed capacity $B = 1$, the queue empties after every transmission slot, so every policy in this family retains and transmits the maximum packet of each batch and has competitive ratio exactly $1$.)*

*Proof.* First note that for every policy in this family, all decisions are homogeneous (scale-invariant) under multiplying all packet values by any $\lambda > 0$. Consequently, at any fixed capacity $B$, any finite witness achieving $\mathrm{OPT} / \mathrm{ALG} > R$ defeats any sequence-independent additive constant $C_B$ upon scaling $\lambda \to \infty$, so $R \ge \sup_\sigma \mathrm{OPT}(\sigma)/\mathrm{ALG}(\sigma)$ at that capacity $B$.

**Sharpness of the $(1/3, 1/15)$ rule.** Define single-batch sequences recursively by $T_0(v) = [v]$ and
$$T_d(v) = T_{d-1}(v/3),\; T_{d-1}(v/15),\; [v] \qquad (d \ge 1).$$
The sequence $T_d(v)$ has length $2^{d+1} - 1$. Set $B = 2^{d+1} - 1$. By induction on $d$, starting from any queue prefix $P$ whose entries are all strictly greater than $v/3$ (and with $|P| + |T_d(v)| \le B$), feeding $T_d(v)$ without intervening service leaves $P$ followed by $[v]$: for $d = 0$ this is a free append; for $d \ge 1$, the first subtree leaves $P, v/3$, the second subtree leaves $P, v/3, v/15$ (since $v/3 > v/45$), and the final $v$ removes $v/3$ (at threshold $v/3$) and then $v/15$ (at threshold $v/15$) while leaving $P$ untouched. Starting from empty, online transmits only $v$, whereas offline retains and drains all arrivals of total value
$$v \sum_{j=0}^d \left(\frac{1}{3} + \frac{1}{15}\right)^j = v \sum_{j=0}^d \left(\frac{2}{5}\right)^j \xrightarrow{d \to \infty} \frac{5}{3}\,v.$$

**Lower bound for arbitrary fixed descending lists.** If $R > 5/3$ we are done; otherwise assume $R \le 5/3$. Pass to a subsequence of even capacities $B = 2L \to \infty$ along which $(x_B, y_B) \to (x, y) \in [0, 1]^2$. Three witness families hold along this subsequence:

1. **Preemption tree ($x + y \le 2/5$).** *(For a single threshold $y_B = 0$, this reduces to the geometric preemption chain in the first scenario of Theorem 3.7 of Kesselman, Mansour, and van Stee, CWI Report SEN-E0317, 2003, which yields $\beta/(\beta - 1) = 1/(1 - x)$ for $\beta = 1/x$; the two-child tree generalizes it to two thresholds.)* For any fixed $d$ and all sufficiently large $B$ (so $B \ge 2^{d+1} - 1$), feed the tree $T_d^{(B)}(v)$ with children $x_B v$ and $y_B v$ (omitting any zero-valued child subtree). Every packet in the second subtree is at most $y_B v$, so its first threshold is at most $x_B y_B v < x_B v$ (as $x_B < 1$), leaving the earlier child root untouched. After the final $v$ removes $x_B v$ and $y_B v$, any third threshold $a_{B,3} \le y_B \le x_B$ finds only older prefix packets strictly above $x_B v$, so stops immediately. Thus $R \ge \sum_{j=0}^d (x_B + y_B)^j$. Letting $B \to \infty$ on the subsequence and then $d \to \infty$ gives $x + y \le 1 - 1/R \le 2/5$. In particular $x < 1$.

2. **Waiting behind a full phase ($x \ge 1/3$, $y \le 1/15$).** *(This adapts the waiting-phase construction in the second scenario of Theorem 3.7 of Kesselman, Mansour, and van Stee, CWI Report SEN-E0317, 2003, and the $\beta > 2 + \sqrt{2}$ case of Theorem 8 of Englert and Westermann, 2009, author PDF, both of which yield $2 - 1/\beta = 2 - x$ for $\mathrm{PG}(\beta)$ with $\beta = 1/x$; taking a strict factor $z \in (x, 1)$ along a convergent subsequence accommodates arbitrary $B$-dependent threshold lists and additive constants $C_B$.)* Fix $z \in (x, 1)$, so $z > x_B$ for all large $B$. Set $w_j = z^{-j}$ for $j = 0, \dots, m$. Begin with $B - 1$ copies of $w_0$, followed (with no intervening service before the first phase arrival) by $m$ phases where phase $j$ consists of $B - 1$ slots each receiving a single packet $w_j$. At the start of phase $j$, the queue holds $B - 1$ copies of $w_{j-1} = z w_j > x_B w_j$; no preemption occurs, and each slot transmits one $w_{j-1}$ while retaining the new $w_j$. Finish with a batch of $B$ copies of $w_m$ and drain. Online transmits $(B - 1)\sum_{j=1}^m w_{j-1} + B w_m$, while a FIFO offline schedule that rejects $w_0$ and transmits every $w_j$ immediately plus the final $B$ copies of $w_m$ achieves $(B - 1)\sum_{j=1}^m w_j + B w_m$. Dividing by $B w_m$ and letting $B \to \infty$ then $m \to \infty$ gives
   $$R \ge \frac{\frac{1}{1 - z} + 1}{\frac{z}{1 - z} + 1} = 2 - z.$$
   Letting $z \downarrow x$ yields $R \ge 2 - x$, so $x \ge 2 - R \ge 1/3$. Combined with $x + y \le 2/5$, we obtain $y \le 1/15 < 1/3 \le x$.

3. **Rising phases with fillers ($R \ge 5/3$).** *(For a single threshold $y_B = 0$ and fixed $\beta = 1/x \le 2 + \sqrt{2}$, this construction is already in Englert and Westermann, 2009, author PDF, Theorem 8, first case—half-buffer fillers of value $\varepsilon \to 0$ followed by half-buffer high packets of value $\beta^i$, yielding $1 + \frac{\beta}{2(\beta - 1)} = 1 + \frac{1}{2(1 - x)}$; here we generalize the filler ratio to $f \downarrow y$ and allow $B$-dependent $(x_B, y_B)$ and additive constants $C_B$.)* Fix $f \in (y, 1)$. For all sufficiently large even $B = 2L$ on the subsequence, $0 < x_B < 1$ and $y_B < \min(x_B, f)$. Put $w_j = x_B^{-j}$ for $j = 0, \dots, m$. Start with $L$ copies of $w_0$, then without intervening service run $m$ phases: phase $j$ arrives as a single batch of $L$ copies of $f w_j$ followed by $L$ copies of $w_j$, followed by $L$ transmission steps ($L - 1$ empty-arrival slots). Before phase $j$, the queue holds $L$ copies of $w_{j-1} = x_B w_j$. Each filler $f w_j$ causes no deletion (since $x_B f w_j = f w_{j-1} < w_{j-1}$ and $x_B < 1$), filling the buffer to $2L = B$. Each high arrival $w_j$ deletes exactly one $w_{j-1}$ at threshold $x_B$ (equality $x_B w_j = w_{j-1}$); neither any remaining $w_{j-1}$ (value $x_B w_j > y_B w_j$), nor any filler ($f w_j > y_B w_j$), nor any earlier $w_j$ ($w_j > y_B w_j$) is eligible under $y_B$, so the algorithm stops at threshold $y_B$ and appends $w_j$. The $L$ transmissions then send all $L$ fillers and leave $L$ copies of $w_j$. Finish with a batch of $B$ copies of $w_m$ and drain. Online earns $Lf\sum_{j=1}^m w_j + B w_m$, while offline rejects all $w_0$ and fillers and sends all phase highs and the final batch to earn $L\sum_{j=1}^m w_j + B w_m$. Dividing by $L w_m$, taking the subsequence limit $B \to \infty$, then letting $m \to \infty$ and $f \downarrow y$, gives
   $$R \ge \frac{\frac{1}{1 - x} + 2}{\frac{y}{1 - x} + 2} = \frac{3 - 2x}{2 - 2x + y}.$$

For $x \in [1/3, 2/5]$ and $y \in [0, 1/15]$, the partial derivative in $x$ is $\frac{2(1 - y)}{(2 - 2x + y)^2} > 0$ and the partial derivative in $y$ is $-\frac{3 - 2x}{(2 - 2x + y)^2} < 0$. Hence the right-hand side is minimized at $(x, y) = (1/3, 1/15)$, where it equals $\frac{7/3}{7/5} = \frac{5}{3}$. Thus $R \ge 5/3$. $\square$

---

<a id="c3"></a>
### Claim C3: Exact finite potential regression and witness replays

**Proposition 3.** *The standalone script `verification/check.py --json` (exact integer, rational, and $\mathbb{Q}(\sqrt{2})$ arithmetic, no floating point) verifies:*

1. *The Section 2.3 constant identities (at $b = 2/3$, $r = 5/3$, $c = 4/9$, $\theta = 1/3$, $\eta = 1/15$), the inequality $25 < 27$, and the lower-bound corner $(3 - 2x)/(2 - 2x + y) = 5/3$ at $(1/3, 1/15)$.*
2. *For the Section 4.2 potential-barrier witness at five sampled values $b \in \{3/5, 5/8, 63/100, 65/100, 666/1000\}$: parameter inequalities, the $t = 1$ cut values $G_i(1)$ ($0 \le i \le 11$), the two action deltas ($a_1(y) - 1 = -rd$ and $-ry + a_1(y) + 1 + a_1(z) - 2 = -rd$), the threshold checks $u > b/r$, $1 > b/r$, and $r(y + z) = b + 2rd$, and the $b = 2/3$ endpoint $z = 1/15 > 0$.*
3. *$22$ exact `fractions.Fraction` lower-bound witness replays covering all three constructions of Theorem 2 for threshold lists $(1/3, 1/15)$, $(7/20, 1/25, 1/100)$, and $(1/4)$ across capacities $B \in \{2, 6, 20\}$, plus the explicit depth-2 batch $[25, 5, 75, 5, 1, 15, 225]$ at $B = 7$ (online sends $225$, shadow queue sends $351$).*
4. *Exact $\mathbb{Q}(\sqrt{2})$ checks for Claim C4 ($\mathrm{PG}(2 + \sqrt{2})$): constant identities for $b = 1/\sqrt{2}$, $r = 1 + 1/\sqrt{2}$, $c = 1/2$, $\theta = 1 - 1/\sqrt{2} = 1/(2 + \sqrt{2})$, the gap inequalities $\sqrt{3} - (1 + 1/\sqrt{2}) > 0.02494$ and $(1 + 1/\sqrt{2}) - 5/3 > 0.04044$, the lower-bound equalities $2 - \theta = (3 - 2\theta)/(2 - 2\theta) = 1 + 1/(2(1 - \theta)) = r$, and $7$ exact $\mathbb{Q}(\sqrt{2})$ witness replays (depth-6 preemption tree at $B = 7$, waiting phase and rising phase with fillers for $B \in \{2, 6, 20\}$).*
5. *The exact scaled potential inequalities $9V(Q', S') \ge 9V(Q, S)$ (all five arrivals) and $15h - 9m + 9V(Q', S') \ge 9V(Q, S)$ (service) over all ordered queue words $Q$ and shadow multisets $S$ of size $\le B$ drawn from $\{1, 3, 5, 15, 16\}$ (including unreachable pairs):*
   - *$B = 1$: $36$ states, $216$ events;*
   - *$B = 2$: $651$ states, $3{,}906$ events;*
   - *$B = 3$: $8{,}736$ states, $52{,}416$ events;*
   - *$B = 4$: $98{,}406$ states, $590{,}436$ events;*
   - *Total: $107{,}829$ states, $646{,}974$ events.*

*Scope note.* The script does **not** verify the functional identities used in the analytical proofs (such as $(s - t)_+ + (\min(s, t) - ct)_+ = (s - ct)_+$ or $a_t(y) - ry - ct = -r(y - \theta t)_+$), nor $G_i(t) \le 0$ for all $t \ge 0$, nor all feasible actions at the barrier state. The witness replays compare the online value against the maximum-first shadow queue value $O$ (an upper bound on $\mathrm{OPT}$ by Lemma 1), rather than constructing an explicit FIFO offline schedule.

*Correctness of the breakpoint evaluation.* For fixed $(Q, S, i)$, between consecutive breakpoints in $\{0\} \cup S \cup R_i \cup \{3q : q \in P_i\}$, every term in $H_i$ and in $E_t$ is affine in $t$. Therefore $H_i$ is convex (a maximum of affine functions), so $-H_i$ and hence $V_i$ is concave on each bounded interval and achieves its minimum at an endpoint. On the final unbounded ray, concavity together with the finite lower bound precludes any decrease. Thus evaluating at these breakpoints yields the exact infimum without invoking Lemma 2 or the local event inequalities.

---

<a id="c4"></a>
### Claim C4: Single-threshold Preemptive Greedy

See [Section 4.1](#pg-proof) for the full statement and proof.

## 4. Related Remarks and Open Problems

<a id="pg-proof"></a>
### 4.1 Claim C4: Exact competitive ratio of single-threshold Preemptive Greedy ($\mathrm{PG}(2 + \sqrt{2})$)

**Theorem 4.** *Consider single-threshold Preemptive Greedy $\mathrm{PG}(\beta)$ with $\beta = 2 + \sqrt{2}$, i.e., threshold $\theta = 1/\beta = 1 - 1/\sqrt{2}$: on arrival $v > 0$, even with free space, discard the earliest resident packet of value at most $v/\beta$ if one exists and append $v$ (at most one discard per arrival); otherwise append $v$ if space permits, or if full reject $v$ when $v \le \min Q$ and else remove the earliest minimum and append $v$. For every integer buffer capacity $B \ge 1$ and every finite arrival sequence of positive real packet values (sequential within batches, sending the head after each batch and draining after the last batch), $\mathrm{PG}(2 + \sqrt{2})$ satisfies*
$$\mathrm{OPT} \le \left(1 + \frac{1}{\sqrt{2}}\right)\mathrm{ALG} \approx 1.70711\,\mathrm{ALG}$$
*with zero additive constant, strictly improving upon $\sqrt{3} \approx 1.73205$ by $\sqrt{3} - (1 + 1/\sqrt{2}) > 0.02494$. Moreover, $1 + 1/\sqrt{2}$ is tight for $\mathrm{PG}(2 + \sqrt{2})$ as a uniform bound over all capacities $B \ge 1$ (even allowing sequence-independent additive constants $C_B$; at $B = 1$ the ratio is $1$) and optimal over all families of fixed-ratio, earliest-eligible single-threshold FIFO policies with greedy fallback defined by $1 > x_B \ge 0$ (allowed to vary arbitrarily with $B$, preempting even with free space; state-dependent one-discard rules are not covered).*

*(Originality note and scope of the 2009 conjecture: The new contribution of Claim C4 is the matching $1 + 1/\sqrt{2}$ **upper bound** for $\mathrm{PG}(2 + \sqrt{2})$. In their Section 1.3 (author PDF `qos_algo08.pdf`, p. 3), Englert and Westermann (2009) wrote: "We conjecture that the lower bound is tight", referring specifically to their $1 + 1/\sqrt{2} \approx 1.707$ lower bound on the competitive ratio of the single-threshold Preemptive Greedy strategy $\mathrm{PG}(\beta)$ (which preempts even with free space, Section 3, p. 10). Claim C4 proves that conjecture, settling that $\inf_{\beta > 1} \mathrm{cr}(\mathrm{PG}(\beta)) = 1 + 1/\sqrt{2}$ uniformly over all buffer capacities $B \ge 1$ (attained at $\beta = 2 + \sqrt{2}$). Scope caveat: this resolves only the best uniform ratio of the $\mathrm{PG}(\beta)$ family over $\beta > 1$; it does not settle the optimal ratio over all deterministic FIFO algorithms (open in $[1.419, 5/3]$), all one-discard-per-arrival rules (open in $[1.419, 1 + 1/\sqrt{2}]$), full-buffer-only preemption, fixed small capacities (at $B = 1$ the ratio is $1$), or individual values $\beta \ne 2 + \sqrt{2}$ (where Theorem 8 gives strictly larger lower bounds). On the lower-bound side, for fixed $\beta$, the constructions themselves are already in prior work: Kesselman, Mansour, and van Stee (CWI Report SEN-E0317, 2003, Theorem 3.7) proved the preemption-chain ($\beta/(\beta - 1)$) and waiting-phase ($2 - 1/\beta$) lower bounds for $\mathrm{PG}(\beta)$ (already giving $1 + 1/\sqrt{2}$ at $\beta = 2 + \sqrt{2}$), and Englert and Westermann (2009, author PDF, Theorem 8) proved the rising-phases-with-fillers lower bound ($1 + \frac{\beta}{2(\beta - 1)} = 1 + \frac{1}{2(1 - x)}$) for $\beta \le 2 + \sqrt{2}$ together with the waiting-phase lower bound ($2 - 1/\beta$) for $\beta > 2 + \sqrt{2}$. What our lower-bound proof below adds is handling arbitrary $B$-dependent thresholds $x_B \in [0, 1)$, sequence-independent additive constants $C_B$, explicit $x_B = 0$, and strict vs. non-strict threshold conventions. To our knowledge as of 2027-01-01, no published source proves the $1 + 1/\sqrt{2}$ upper bound for $\mathrm{PG}(2 + \sqrt{2})$ or settles the 2009 conjecture.)*

*Proof.* **Upper bound.** Set
$$b = \frac{1}{\sqrt{2}}, \qquad r = 1 + b = 1 + \frac{1}{\sqrt{2}}, \qquad c = b^2 = \frac{1}{2}, \qquad \theta = \frac{1 - c}{r} = 1 - \frac{1}{\sqrt{2}} = \frac{1}{2 + \sqrt{2}}.$$
Direct algebraic verification gives $r\theta = 1 - c = 1/2 < b$, $b - c = b\theta$, $c + r\theta = 1$, $1 - c = c$, $r - b - 1 = 0$, and $0 < \theta < c < b < 1$. Define $a_t(q)$, $H_i(Q, S, t)$, $V_i(Q, S, t)$, and $V(Q, S)$ by the exact formulas of Section 2.3 using these constants. Every step prior to Arrival Case 1 carries over verbatim: shadow dominance (Lemma 1), finiteness and $V(\emptyset, S) = -\sum S$ (using $b \ge c$), the last-cut lemma $V_n(t) \ge V_0(\theta t)$ (using $0 \le c \le 1$, $b - c = b\theta$, and $\theta \le c$), the service inequality, and arrival observations (1) and (2) (using $c + r\theta = 1$).

For Arrival Case 1 (preemption branch or free append), the single-threshold rule deletes $d \in \{0, 1\}$ packet $y_1 \le \theta v$ and appends $v$. Fix $0 \le i < n'$ and $t \ge 0$, and define $k \in \{0, d\} \subseteq \{0, 1\}$ exactly as in Theorem 1 (with $k = 0$ if $i = 0$):
- **$k = 0$:** Every packet in $P'_i$ precedes $y_1$ (or $d = 0$), so every $q \in P'_i$ satisfies $q \ge \theta v$; observation (2) yields $H_i(P'_i, S', t) - H_i(P'_i, S, t) \le 0$.
- **$k = 1$:** Every packet in $P'_i$ satisfies $a_t(q) \ge ct$; observation (2) with $L = ct$ yields $H_i(P'_i, S', t) - H_i(P'_i, S, t) \le (\min(v, t) - ct)_+ \le (1 - c)t = ct$ (since $c = 1/2$).

In both cases the increase is at most $kct$, so
$$V'_i(t) - V_{i+k}(t) \ge b(v - t)_+ - r\sum_{j=1}^k (y_j - \theta t)_+ - r\sum_{j=k+1}^d (y_j - t)_+ \ge (b - r\theta)(v - t)_+ = \left(\frac{1}{\sqrt{2}} - \frac{1}{2}\right)(v - t)_+ \ge 0.$$
Arrival Case 2 (full queue with no eligible packet) carries over verbatim, since it uses only $q \ge \theta v$, $\theta \le 1$, and $r - b - 1 = 0$. Starting and ending empty yields $\mathrm{OPT} \le O \le (1 + 1/\sqrt{2})\mathrm{ALG}$. *(Note: because observation (2) uses only $q \ge \theta v$, the same upper bound holds if the preemption condition is strict, $q < v/\beta$.)*

**Uniform lower bound and single-threshold optimality.** Consider any family of fixed-ratio, earliest-eligible single-threshold FIFO rules with greedy fallback specified by $1 > x_B \ge 0$ (i.e., the setting of Theorem 2 with $y_B = a_{B,3} = \cdots = 0$; state-dependent one-discard rules are not covered) achieving a uniform competitive ratio $R$ with sequence-independent additive constants $C_B$. Homogeneity again defeats $C_B$ at each fixed $B$. If $R > 1 + 1/\sqrt{2}$, we are done; otherwise assume $R \le 1 + 1/\sqrt{2} < 2$. Pass to a subsequence of even capacities $B = 2L \to \infty$ along which $x_B \to x \in [0, 1]$. For fixed $\beta = 1/x$, items 1 and 2 adapt the two scenarios of Theorem 3.7 of Kesselman, Mansour, and van Stee (CWI Report SEN-E0317, 2003), and items 2 and 3 match the two cases of Theorem 8 of Englert and Westermann (2009, author PDF: waiting phase for $\beta > 2 + \sqrt{2}$ and rising phases with fillers for $\beta \le 2 + \sqrt{2}$); at fixed $\beta = 2 + \sqrt{2}$, either item 2 or item 3 already yields $1 + 1/\sqrt{2}$. Our proof adds $B$-dependent $x_B \in [0, 1)$, additive constants $C_B$, explicit $x_B = 0$, and strict vs. non-strict thresholds.
1. **Preemption tree ($x \le 1 - 1/R < 1$).** If $x_B = 0$, the single-packet tree gives $R \ge 1$ and $x_B \le 1 - 1/R$ trivially; if $x_B > 0$, feeding $T_d^{(B)}(v)$ with $y_B = 0$ (omitting the second subtree) gives $R \ge \sum_{j=0}^d x_B^j$. Taking $B \to \infty$ along the subsequence and then $d \to \infty$ yields $x \le 1 - 1/R < 1$.
2. **Waiting phase ($R \ge 2 - x$, hence $x > 0$).** Fix $z \in (x, 1)$. For all large $B$, $z > x_B$ (whether $x_B = 0$ or $x_B > 0$), so the waiting-phase witness of Theorem 2 gives $R \ge 2 - z$. Letting $z \downarrow x$ yields $R \ge 2 - x$. In particular $R > 1$ (since $x < 1$) and $x \ge 2 - R \ge 1 - 1/\sqrt{2} > 0$, so $0 < x_B < 1$ for all sufficiently large $B$ on the subsequence.
3. **Rising phases with fillers ($R \ge 1 + \frac{1}{2(1 - x)}$).** Fix $f \in (0, 1)$. For all sufficiently large even $B = 2L$ on the subsequence, $0 < x_B < 1$ and $y_B = 0 < \min(x_B, f)$. The rising-phase construction of Theorem 2 applies verbatim (each high arrival $w_j$ deletes one $w_{j-1}$ at threshold $x_B$ and immediately appends $w_j$, with no second threshold). Dividing by $L w_m$, taking $B \to \infty$ along the subsequence, then $m \to \infty$ and $f \downarrow 0$, yields
   $$R \ge \frac{\frac{1}{1 - x} + 2}{2} = 1 + \frac{1}{2(1 - x)}.$$

Since $0 < 1 - x \le R - 1$, inverting gives
$$R - 1 \ge \frac{1}{2(1 - x)} \ge \frac{1}{2(R - 1)},$$
so $(R - 1)^2 \ge 1/2$ and thus $R \ge 1 + 1/\sqrt{2}$. For $\mathrm{PG}(2 + \sqrt{2})$ specifically ($x_B = 1 - 1/\sqrt{2}$ for all $B$), both the waiting phase ($2 - x = 1 + 1/\sqrt{2}$) and the rising phase ($1 + \frac{1}{2(1 - x)} = 1 + 1/\sqrt{2}$) witness uniform tightness as $B \to \infty$, while at $B = 1$ the rule retains and sends the maximum packet of each batch and achieves ratio $1$. *(Under strict preemption $q < x_B v$, the same lower bound holds by replacing $x_B v$ with $(1 - \varepsilon)x_B v$ in the preemption tree and setting $w_j = ((1 - \varepsilon)x_B)^{-j}$ with $0 < \varepsilon < 1 - f$ in the rising phase, then letting $\varepsilon \downarrow 0$ and $f \downarrow 0$; the waiting phase is already strict.)* $\square$

The two-threshold rule of Claim C1 adds a second preemption threshold $\eta = 1/15$ to beat $\mathrm{PG}(2 + \sqrt{2})$ by $(1 + 1/\sqrt{2}) - 5/3 > 0.04044$.

### 4.2 Barrier against lowering $b$ with the same potential (fixed $c = b^2$)

Attempting to prove a ratio strictly below $5/3$ simply by lowering $b$ while keeping the exact same potential formula with **$c = b^2$** (and $r = 1 + b$, $\theta = 1 - b$) and optimizing the online action fails even locally. *(This does not rule out using the same potential formula with a different choice of $c$.)* For any $3/5 \le b < 2/3$, set $r = 1 + b$, $c = b^2$, $\theta = 1 - b$, and
$$d = \frac{2 - 3b}{4}, \quad y = \theta - d, \quad z = \frac{1 - 2c}{r} - d, \quad u = \frac{1 + c}{r}, \quad s = \frac{11 - 12b - c - 2rd}{19}.$$
Take $B = 20$, $Q = (y, u, z, 1, \dots, 1)$ (eight ones), and $S$ consisting of $19$ copies of $s$. Here $0 < d \le 1/20$, $0 < z < y < \theta < u < 1$, and $0 < s < c$. Defining $G_i(t) = r\sum Q - \sum S - V_i(t) = r\sum_{q \in R_i}\min(q, t) + H_i(t) - 20bt - 19\min(s, t)$, one verifies analytically that $G_i(t) \le 0$ for all $(i, t)$ with equality at $(0,0)$, $(1,1)$, and $(3,1)$:
- On $[0, s/c]$, $H_i \le it$ gives $G_i(t) \le (11r - 20b)t - 19\min(s, t) \le 0$ since $11r - 20b = 11 - 9b \le 19c \le 19$.
- On $[s/c, 1]$, every shadow entry is $s \le ct \le a_t(q)$, so $H_i = \sum_{q \in P_i} a_t(q)$. For $i \le 3$, the eight suffix ones give slope at least $8r - 20b = 8 - 12b \ge 0$, so $G_i$ is nondecreasing to $G_i(1)$ (which equals $0$ for $i \in \{1, 3\}$ and $-c$ for $i \in \{0, 2\}$). For $i > 3$, moving past cut $3$ subtracts $bt$ on $[s/c, 1]$, so $G_i(t) \le G_3(t) \le 0$.
- On $[1, \infty)$, all suffix minima are constant and each of the $i \le 11$ terms $a_t(q)$ has slope at most $1$; since $11 \le 20b$, $G_i(t) \le G_i(1) \le 0$.

When a new packet of value $1$ arrives before service, $|S| = 19 < 20$ so $S'$ gains $1$ without eviction. Cut $(0, 0)$ forces retaining the new $1$ and deleting total old value at most $b/r$. This forbids deleting $u$ or any $1$ (both exceed $b/r$) and forbids deleting both $y$ and $z$ (since $r(y + z) = b + 2rd > b$). If $y$ survives, then $V'_1(1) - V_1(1) = a_1(y) - 1 = -rd < 0$. If $y$ is deleted, then $P'_2 = (u, z)$ and $H'_2(1) = 2$, so $V'_2(1) - V_3(1) = -ry + a_1(y) + 1 + a_1(z) - 2 = -rd < 0$. Thus every feasible action (even allowing arbitrary multiple discards) strictly decreases $V$. Any further improvement must change the potential (possibly including changing $c$), how it is applied, or the event inequalities. *(No reachability claim is made for $(Q, S)$. Note that `verification/check.py` checks only the parameter inequalities, $G_i(1)$ for $0 \le i \le 11$, the threshold checks, and the two action deltas at five sampled values of $b$.)*

### 4.3 Open problems

- The optimal deterministic competitive ratio among **all** deterministic online FIFO policies remains open in $[1.419, 5/3]$.
- For rules that discard **at most one** packet per arrival (even with free space), Claim C4 ($\mathrm{PG}(2 + \sqrt{2})$) already achieves $1 + 1/\sqrt{2} < \sqrt{3}$; whether such a rule can achieve competitive ratio $5/3$, or anything strictly below $1 + 1/\sqrt{2}$, remains open.
- For rules that discard **only when the buffer is full**, whether a deterministic rule can achieve competitive ratio $5/3$, or below $\sqrt{3}$, remains open.
- Formalizing Theorems 1, 2, and 4 in a proof assistant (such as Lean 4) would remove residual human-reading risk.

---

## 5. Verification Summary and Limitations

- **Analytical proof vs. formal kernel:** Claims C1, C2, and C4 rest on the analytical proofs in Sections 3 and 4.1. No machine-checked formal proof is included.
- **Exact finite verification:** Claim C3 runs `verification/check.py --json` with zero third-party dependencies in exact integer, rational, and $\mathbb{Q}(\sqrt{2})$ arithmetic (Section 2.3 constant identities and lower-bound corner, sampled Section 4.2 barrier parameter inequalities, $t = 1$ cuts and two action deltas, $22$ rational witness replays, exact $\mathbb{Q}(\sqrt{2})$ PG checks and $7$ witness replays, and $107{,}829$ states / $646{,}974$ events for $B \le 4$ on alphabet $\{1,3,5,15,16\}$). It does not verify the functional identities in the proofs, $G_i(t) \le 0$ for all $t \ge 0$, or all feasible barrier actions; the witness replays compare online reward against the shadow queue upper bound (Lemma 1), not an explicit FIFO offline schedule.
- **Model boundary:** The $(1/3, 1/15)$ algorithm (C1) performs up to two discards per arrival, including when the buffer has free space (admissible in Kesselman, Mansour, and van Stee, 2005, though distinct from $\mathrm{PG}$'s one-discard limit). Single-threshold $\mathrm{PG}(2 + \sqrt{2})$ (C4) performs at most one discard per arrival, still including when free space remains. Standard draining is assumed after the last arrival batch.
- **Priority boundary:** Literature coverage is dated 2027-01-01 across arXiv and indexed web/scholarly sources (see `literature.md`). The full texts of Kesselman, Mansour, and van Stee's CWI report version (SEN-E0317, 2003), Li (2011, `arXiv:1005.3835v3`), Hsieh and Liang (2026, `arXiv:2604.26349v1`), and Englert and Westermann's author PDF (`qos_algo08.pdf`, Wayback copy; not the publisher-typeset PDF) were read on 2027-01-01, along with the full PDF of Aiello et al. (`AMRR.pdf`, confirming it is non-preemptive and therefore omitted) and the primary publisher/arXiv abstracts of Englert and Westermann (2009), Al-Bawani, Englert, and Westermann (2018), and Veselý et al. (`arXiv:1807.07177`). The full PDFs of Al-Bawani, Englert, and Westermann (2018), Andelman, Mansour, and Zhu (2003), Bansal et al. (2004), and Kesselman et al. (2004) were not read directly; results from the latter three are qualified as secondary citations in Table 1 and `literature.md`.

---

## References

1. N. Andelman, Y. Mansour, and A. Zhu. Competitive queueing policies for QoS switches. In *Proceedings of SODA 2003*, pp. 761–770, 2003. *(Secondary citation; full PDF not read.)*
2. N. Bansal, L. K. Fleischer, T. Kimbrel, M. Mahdian, B. Schieber, and M. Sviridenko. Further improvements in competitive guarantees for QoS buffering. In *Proceedings of ICALP 2004*, pp. 196–207. Springer, 2004. *(Secondary citation; full PDF not read.)*
3. M. Englert and M. Westermann. Lower and upper bounds on FIFO buffer management in QoS switches. *Algorithmica*, 53(4):523–548, 2009 (online 2008-10-25; preliminary version in *ESA 2006*). Author PDF (Wayback copy, not publisher PDF): `https://web.archive.org/web/2020id_/https://www.dcs.warwick.ac.uk/~englert/publications/qos_algo08.pdf`.
4. W.-H. Hsieh and Y.-C. Liang. Asymptotically robust learning-augmented algorithms for preemptive FIFO buffer management. *arXiv preprint arXiv:2604.26349v1*, 2026-04-29.
5. A. Kesselman, Z. Lotker, Y. Mansour, B. Patt-Shamir, B. Schieber, and M. Sviridenko. Buffer overflow management in QoS switches. *SIAM Journal on Computing*, 33(3):563–583, 2004. (Preliminary version in *STOC 2001*.) *(Secondary citation; full PDF not read.)*
6. A. Kesselman, Y. Mansour, and R. van Stee. Improved competitive guarantees for QoS buffering. *Algorithmica*, 43(1–2):63–80, 2005. (Preliminary version in *ESA 2003*; CWI Report SEN-E0317, December 19, 2003, `https://ir.cwi.nl/pub/4101/04101D.pdf`.)
7. F. Li. A near-optimal memoryless online algorithm for FIFO buffering two packet classes. *arXiv preprint arXiv:1005.3835v3*, 2011-08-01.
8. P. Veselý, M. Chrobak, Ł. Jeż, and J. Sgall. A $\phi$-competitive algorithm for scheduling packets with deadlines. *SIAM Journal on Computing*, 51(5):1626–1691, 2022 (`arXiv:1807.07177`, DOI `10.1137/21m1469753`).
9. K. Al-Bawani, M. Englert, and M. Westermann. Comparison-based buffer management in QoS switches. *Algorithmica*, 80(3):1073–1092, 2018 (online 2017-11-04; preliminary version in *LATIN 2016*).
