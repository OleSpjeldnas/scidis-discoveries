# The Exact Variance Exponent of WSEPT on a Fixed Number of Machines

**Slug:** `wsept-fixed-machines-exact-variance-exponent` · **Category:** `Research Result` · **Published:** `2026-12-24` · **Version:** `1.0.0`

## Abstract

In stochastic scheduling on $m$ identical parallel machines, jobs have independent random processing times and the goal is to minimize the expected total weighted completion time. The WSEPT rule list-schedules jobs in order of weight divided by expected processing time. Its performance is usually measured against the optimal adaptive non-anticipatory policy, in terms of an upper bound $\Delta$ on the squared coefficients of variation. Known guarantees grow like $\sqrt\Delta$ for every $m$, and known lower bounds of polynomial order need the number of machines to grow with $\Delta$. Whether WSEPT has a $\Delta$-independent guarantee on a fixed number of machines was open. We show that for every fixed $m\ge2$ the worst-case ratio is $\Theta_m(\Delta^{(m-1)/(2m)})$. The lower bound comes from an explicit weighted family with rare long jobs. The upper bound rests on an adaptive self-blocking inequality: if the jobs exceeding length $t$ carry total tail probability $Q$, every policy pays $\Omega_m(t^2\min\{Q,1\}^{m+1})$. A start-time bound for list scheduling that does not depend on $\Delta$, and a cut-off estimate of the total expected work, complete the argument. Both directions, including the probabilistic model of adaptive, randomized, idling policies, are machine-checked in Lean 4. The constants are exponential in $m$.

## 1. Problem, Prior Work, and Contribution

### 1.1 Problem statement

An instance has $n$ jobs. Job $j$ has weight $w_j\ge0$ and an independent processing time $P_j\ge0$ with mean $0<\mu_j<\infty$. Jobs run without preemption on $m$ identical machines, all available at time $0$. A *policy* decides when to start which job on which machine. It may use the job data, the observed start and completion events so far, and its own randomness, but not the length of a job before that job completes. Policies may leave machines idle. The cost of a policy is $\mathbb E\sum_jw_jC_j$, where $C_j$ is the completion time. $\mathrm{OPT}$ is the infimum of the cost over all policies.

*WSEPT* orders jobs by nonincreasing ratio $w_j/\mu_j$ and list-schedules them: whenever a machine is free, the next unstarted job in the order starts on it. For $\Delta\ge0$, we say an instance has *SCV at most $\Delta$* if $\mathbb E[P_j^2]\le(\Delta+1)\mu_j^2$ for all $j$, that is, $\mathrm{Var}\,P_j\le\Delta\mu_j^2$. The question is how large $\mathrm{WSEPT}/\mathrm{OPT}$ can be over instances with SCV at most $\Delta$ on $m$ machines.

### 1.2 Closest prior work

Möhring, Schulz and Uetz [1] proved a guarantee of order $1+\Delta$ for WSEPT. Jäger and Skutella [2] improved the constants. In Section 5 of [2] they ask whether WSEPT has a $\Delta$-independent constant guarantee for a fixed number of machines, and note that the known gap examples need both $\Delta$ and $m$ to grow. Von Aspern, Schulz and Vairo [3, Theorem 3] proved the guarantee $1+(1+\Delta)/(3+\sqrt{7+2\Delta})$ for $\Delta\ge1$ and every number of machines, which is $O(\sqrt\Delta)$, and in Section 6 they restate the fixed-$m$ question as open.

On the lower-bound side, [3] cites an $\Omega(\sqrt\Delta)$ gap example of Cheung, Fischer, Matuschke and Megow and an $\Omega(\Delta^{1/3})$ example of Im, Moseley and Pruhs [4]. According to [2], these examples need $m$ to grow with $\Delta$. Eberle, Fischer, Matuschke and Megow [5] give an $\Omega(\Delta^{1/4})$ lower bound for every index policy, a class that contains WSEPT. We could not access [5] and do not know whether its construction works with a fixed number of machines. If it works with $m=2$, our lower bound is not new at $m=2$. Hwang [6, Theorem 7.1] shows that every list policy loses a factor $\Omega(\log N)$ on two machines, for $N$ unweighted jobs. Its instances have $\Delta<M^2$ with $N=M\log_2M$, so it gives $\Omega(\log\Delta)$ for WSEPT at $m=2$. This already rules out a constant guarantee at $m=2$, but leaves the rate open.

Our lower-bound family pits deterministic jobs that block the machines against many rare long jobs, and compares two list orders. We credit this general mechanism to the Cheung et al. example, which we know only from citations. The weighted fixed-$m$ family and its analysis are new to our knowledge.

### 1.3 Summary of contributions

- **Exact exponent (`T1`):** for every $m\ge2$ there are $0<c_m\le C_m$ such that for all $\Delta\ge2^{2m}$, WSEPT is within $C_m\Delta^{(m-1)/(2m)}\,\mathrm{OPT}$ on every instance with SCV at most $\Delta$, and some such instance has $\mathrm{OPT}>0$ and WSEPT at least $c_m\Delta^{(m-1)/(2m)}\,\mathrm{OPT}$.
- **Upper bound for all $\Delta$ (`T2`):** $\mathrm{WSEPT}\le C^{\mathrm{up}}_m(\Delta+1)^{(m-1)/(2m)}\,\mathrm{OPT}$ for every $\Delta\ge0$ and every $n$.
- **Lower-bound family (`T3`):** explicit instances with $\Delta=k^{2m}-1$ and ratio at least $(k^{m-1}+2m)/(m(m+1)+3)$.
- **Self-blocking and start-time lemmas (`T4`, `T5`)** and finiteness of list-scheduling costs (`T6`).

All six claims are machine-checked in Lean 4 against a formal model of adaptive, randomized, idling policies with censored observations.

## 2. Setup, Definitions, and Assumptions

**Instances.** In Lean an instance (`WseptFixedMachines.Instance n`) consists of probability laws on $\mathbb R_{\ge0}$ with $0<\mu_j<\infty$ and weights $w_j\in\mathbb R_{\ge0}$. Processing times are independent, distributed according to the product measure. Zero processing times are allowed. The SCV condition is `Instance.SCVLe Δ`: $\mathbb E[P_j^2]\le(\Delta+1)\mu_j^2$, which also requires finite second moments. For a set $J$ of jobs let
$$q_j(u)=\Pr[P_j>u],\qquad Q_J(u)=\sum_{j\in J}q_j(u),\qquad t^*_J=\inf\{u\ge0:Q_J(u)\le1\}.$$
$Q_J$ is nonincreasing and right-continuous, so $Q_J(t^*_J)\le1$, and $Q_J>1$ on $[0,t^*_J)$. The *equal-ratio version* of $J$ has the same laws and weights $w_j=\mu_j$.

**Policies.** A policy (`Policy m n`) has a probability space $(\Xi,\nu)$ of random seeds and a measurable decision function. At each decision it sees the current clock and, for every job, whether and when it started, on which machine, and whether it completed, with the completion time revealed only after completion. A decision either waits until the next completion, or asks to start a given unstarted job on a given free machine at a time $\tau\ge$ the current clock. If some running job completes at or before $\tau$, the simulator first advances to that completion and asks the policy again. Several jobs may start at the same instant, one decision after another. Every run ends after at most $2n+1$ decisions. Unstarted jobs get completion time $+\infty$. The cost is $\mathbb E\sum_jw_jC_j\in[0,\infty]$, and $\mathrm{OPT}$ is the infimum over all policies.

The re-consultation rule means a policy can always react to a completion before committing to a later start. So the formal class is at least as strong as the usual class of non-anticipatory policies. That is the safe direction for lower bounds on $\mathrm{OPT}$, and for list scheduling the rule is exact.

**WSEPT.** An order is a bijection $\sigma$ of the jobs. It is a *WSEPT order* if $w_{\sigma(k)}/\mu_{\sigma(k)}$ is nonincreasing in $k$ (`Antitone`). `staticListPolicy` is non-idling list scheduling in that order. Costs and $\mathrm{OPT}$ are values in $[0,\infty]$, and the theorems compare their real parts (`toReal`). By `T6` the list-scheduling cost is finite, so $\mathrm{OPT}$ is finite too, and the real parts are the true values.

**Constants.** With $\theta=(m-1)/(2m)$:
$$c_H=\frac1{2(8m)^m},\qquad c_W=\min\Bigl\{\frac1{8m},\frac{c_H}{4m^2}\Bigr\},\qquad C_B=\Bigl(1+\frac1{m!}\Bigr)c_W^{-1/2}+\frac{4m}{(m-1)\,m!}\,c_H^{-1/2},$$
$$C^{\mathrm{up}}_m=1+C_B\Bigl(c_W^{-1/2}+\frac{m+1}{m-1}\,c_H^{-1/(m+1)}+\frac12\Bigr),\qquad c_m=\frac1{2^{m-1}\,(m(m+1)+3)}.$$
In Lean these are `cH`, `cW`, `CB`, `CUpperLF` and `cLower`.

## 3. Main Results

<a id="t1"></a>
### Theorem 1 (`T1`): Exact Exponent

For every integer $m\ge2$ there are reals $0<c_m\le C_m$ such that for every real $\Delta\ge2^{2m}$:

1. for every $n$, every instance with SCV at most $\Delta$ and every WSEPT order, $\mathrm{WSEPT}\le C_m\,\Delta^{(m-1)/(2m)}\,\mathrm{OPT}$;
2. there are an instance with SCV at most $\Delta$, $\mathrm{OPT}>0$, and a WSEPT order with $c_m\,\Delta^{(m-1)/(2m)}\,\mathrm{OPT}\le\mathrm{WSEPT}$.

One may take $c_m$ as in Section 2 and $C_m=\max\{c_m,2C^{\mathrm{up}}_m\}$.

*Verification:* Machine-checked in Lean 4 as `WseptFixedMachines.main_log_free` (`WseptFixedMachines`), using only the standard axioms `{propext, Classical.choice, Quot.sound}` and zero `sorry`.

<a id="t2"></a>
### Theorem 2 (`T2`): Upper Bound for All $\Delta$

For every $m\ge2$, $\Delta\ge0$, $n$, every instance with SCV at most $\Delta$ and every WSEPT order,
$$\mathrm{WSEPT}\ \le\ C^{\mathrm{up}}_m\,(\Delta+1)^{(m-1)/(2m)}\,\mathrm{OPT}.$$

*Verification:* Machine-checked in Lean 4 as `WseptFixedMachines.upper_general_log_free`, standard axioms only.

<a id="t3"></a>
### Theorem 3 (`T3`): Lower-Bound Family

For all integers $m,k\ge2$, the instance $I_{m,k}$ of Section 4.8 has SCV at most $k^{2m}-1$, $\mathrm{OPT}>0$, and, for its WSEPT order,
$$\frac{k^{m-1}+2m}{m(m+1)+3}\ \mathrm{OPT}\ \le\ \mathrm{WSEPT}.$$

*Verification:* Machine-checked in Lean 4 as `WseptFixedMachines.lb_ratio_discrete`, standard axioms only.

<a id="t4"></a>
### Theorem 4 (`T4`): Adaptive Self-Blocking

For every $m\ge2$, every instance and every $t>0$, the equal-ratio version satisfies
$$\mathrm{OPT}\ \ge\ c_H\,t^2\,\min\{Q(t),1\}^{m+1}.$$

*Verification:* Machine-checked in Lean 4 as `WseptFixedMachines.hsb_OPT_bound`, standard axioms only.

<a id="t5"></a>
### Theorem 5 (`T5`): List Start Times

For every $m\ge2$, every instance, every order and every job $j$, list scheduling of the equal-ratio version in that order gives
$$\mathbb E\,S_j\ \le\ C_B\sqrt{\mathrm{OPT}},$$
where $\mathrm{OPT}$ is that of the equal-ratio version.

*Verification:* Machine-checked in Lean 4 as `WseptFixedMachines.blk_start_bound`, standard axioms only.

<a id="t6"></a>
### Theorem 6 (`T6`): Finite List Costs

For every $m\ge1$, every instance and every order, non-idling list scheduling has finite expected cost.

*Verification:* Machine-checked in Lean 4 as `WseptFixedMachines.listPolicy_cost_lt_top`, standard axioms only.

## 4. Method, Construction, and Evidence

Throughout, $J$ is a set of jobs and costs are those of its equal-ratio version unless weights are given explicitly.

### 4.1 Preliminaries

**Lemma 1 (start/size independence).** For every policy and job $j$, the start time $S_j$ is independent of $P_j$. Hence $\mathbb E[P_j\,g(S_j)]=\mu_j\,\mathbb E\,g(S_j)$ for every nonnegative measurable $g$, and the same holds with $P_j$ replaced by $\min(P_j,a)$ and $\mu_j$ by $\mathbb E\min(P_j,a)$. In particular $\mathbb E\,C_j=\mathbb E\,S_j+\mu_j$ and $\mathrm{OPT}\ge\mathrm{own}:=\sum_jw_j\mu_j$.

*Proof.* Until $j$ starts, the observations do not depend on $P_j$, because a job's length is revealed only at its completion. So $S_j$ is a function of the seed and of $(P_k)_{k\ne j}$, which are independent of $P_j$. The last claim uses $C_j\ge P_j$. $\square$

**Lemma 2 (removal).** Let $J'\subseteq J$ keep the weights of $J$. For every policy $\pi$ for $J$ there is a policy for $J'$ whose cost is $\sum_{j\in J'}w_j\mathbb E\,C^\pi_j$. In particular $\mathrm{OPT}(J')\le\mathrm{OPT}(J)$.

*Proof.* Run $\pi$. Whenever $\pi$ starts a job $k\notin J'$, draw an independent copy of $P_k$ from the seed and keep the chosen machine busy for that long. The jobs of $J'$ then have the same joint law of completion times as under $\pi$. $\square$

**Identities.** By Fubini, $\int_0^\infty Q_J=\sum_{j\in J}\mu_j=:G(J)$, $\int_0^aQ_J=\sum_j\mathbb E\min(P_j,a)$, and
$$\int_0^\infty u\,Q_J(u)\,du=\tfrac12\sum_j\mathbb E P_j^2\ \le\ \tfrac12(\Delta+1)\sum_j\mu_j^2\ \le\ \tfrac12(\Delta+1)\,\mathrm{OPT}(J)\tag{1}$$
when $J$ has SCV at most $\Delta$, because $\sum_j\mu_j^2$ is the own cost of the equal-ratio version.

### 4.2 Reduction to equal ratios

Let $1,\dots,n$ be a WSEPT order with ratios $r_1\ge\dots\ge r_n$, $r_j=w_j/\mu_j$, and $r_{n+1}=0$. Let $I_t$ be the equal-ratio version of the prefix $\{1,\dots,t\}$. List scheduling of the first $t$ jobs is unaffected by later jobs. So with $L_t=\sum_{j\le t}\mu_j\mathbb E\,C^{\mathrm{list}}_j$, the list cost of $I_t$, Abel summation gives
$$\mathrm{WSEPT}=\sum_jr_j\mu_j\mathbb E\,C_j=\sum_{t=1}^n(r_t-r_{t+1})\,L_t.$$
For any policy $\pi$, the same summation and Lemma 2 give $\mathrm{cost}(\pi)=\sum_t(r_t-r_{t+1})\sum_{j\le t}\mu_j\mathbb E\,C^\pi_j\ge\sum_t(r_t-r_{t+1})\,\mathrm{OPT}(I_t)$. All differences $r_t-r_{t+1}$ are nonnegative. Hence:

**Lemma 3.** If $L_t\le\rho\,\mathrm{OPT}(I_t)$ for every $t$, then $\mathrm{WSEPT}\le\rho\,\mathrm{OPT}$.

Each $I_t$ has SCV at most $\Delta$ whenever the instance does. So it suffices to bound list scheduling, in any order, for equal-ratio instances.

### 4.3 Adaptive self-blocking (Theorem 4)

Fix $t>0$, write $q_j=q_j(t)$, $Q=Q_J(t)$, $\hat Q=\min\{Q,1\}$ and $\delta=\hat Q/(4m)$. Note $\mu_j\ge\mathbb E[P_j\mathbf 1(P_j>t)]\ge tq_j$. It suffices to bound the cost of an arbitrary policy of finite cost, which starts every job almost surely.

*Case $\max_jq_j>\delta$.* By Lemma 1, the cost is at least $\sum_j\mu_j^2\ge t^2\max_jq_j^2\ge t^2\hat Q^2/(16m^2)\ge c_Ht^2\hat Q^{m+1}$, since $\hat Q\le1$ and $2(8m)^m\ge16m^2$.

*Case $\max_jq_j\le\delta$.* List the jobs in the order in which the policy starts them, $J_1,J_2,\dots,J_n$. Let $H_r=\sum_{k\le r}q_{J_k}$ and assign to $J_r$ the segment $[H_{r-1},H_r)$ of length $q_{J_r}\le\delta$. The segments tile $[0,Q)$. Call a job *long* if $P_j>t$.

*Coupling.* We place random points in the segments, using fresh randomness. If $J_r$ is long, with probability $(1-e^{-q})/q$ (where $q=q_{J_r}$) we place a rate-1 Poisson configuration on its segment conditioned to be nonempty; otherwise the segment stays empty. Let $\mathcal F_{r-1}$ contain the seed, the identities and lengths of $J_1,\dots,J_{r-1}$, the points already placed, and the identity of $J_r$. The identity of $J_r$ is determined by information about earlier jobs, so given $\mathcal F_{r-1}$ the length $P_{J_r}$ has its original law. Hence, given $\mathcal F_{r-1}$, segment $r$ is nonempty with probability $q\cdot(1-e^{-q})/q=1-e^{-q}$ and, when nonempty, carries a conditioned Poisson configuration. So it carries exactly a rate-1 Poisson configuration on $[H_{r-1},H_r)$, whose endpoints are $\mathcal F_{r-1}$-measurable. Backward induction over $r$, applied to the Laplace functional $\mathbb E\exp(-\sum f(\text{points}))$, shows that all the points together form a rate-1 Poisson process on $[0,Q)$. Segments of length zero receive no points.

*The event.* Let $A$ be the event that each interval $I_a=[2a\delta,(2a+1)\delta]$, $a=0,\dots,m-1$, contains a point. These intervals are disjoint and lie in $[0,\hat Q/2]\subseteq[0,Q]$, so
$$\Pr[A]=(1-e^{-\delta})^m\ge(\delta/2)^m=(\hat Q/(8m))^m,$$
using $1-e^{-x}\ge x/2$ on $[0,1]$. Consecutive intervals are separated by gaps of length $\delta$. A segment, of length at most $\delta$, cannot contain points of two different $I_a$. So on $A$ there are $m$ distinct long jobs whose segments meet $[0,(2m-1)\delta]$, and these segments end by $2m\delta=\hat Q/2$. Let $r^*$ be the largest of their indices. Then $H_{r^*}\le\hat Q/2$.

*Blocking.* Let $\tau=S_{J_{r^*}}$. Every job started after $J_{r^*}$ starts at time at least $t$. If $\tau\ge t$ this is clear, since starts are chronological. If $\tau<t$, the $m$ long jobs above started by time $\tau$ and finish after $t$, so all $m$ machines are busy on $[\tau,t]$ and nothing else starts before $t$. The jobs after $r^*$ have total tail $Q-H_{r^*}\ge\hat Q/2$, hence total weight $\sum\mu_j\ge t\hat Q/2$, and each has $C_j\ge t$. Therefore
$$\mathrm{cost}\ \ge\ \Pr[A]\cdot t\cdot\frac{t\hat Q}2\ \ge\ \frac{t^2\hat Q^{m+1}}{2(8m)^m}=c_Ht^2\hat Q^{m+1}.$$
Taking the infimum over policies proves Theorem 4. $\square$

The Lean proof avoids constructing the Poisson process. It proves $\Pr[A']\ge(1-e^{-\delta})^m$ directly by backward induction over the decisions, where $A'$ is the event that every $I_a$ meets the segment of some long job, using $1-q\le e^{-q}$.

### 4.4 Work below $t^*$

**Lemma 4.** $\mathrm{OPT}(J)\ge c_W\,G'^2$ with $G'=\int_0^{t^*}Q_J=\sum_j\mathbb E\min(P_j,t^*)$.

*Proof.* Write $P'_j=\min(P_j,t^*)$ and $\mu'_j=\mathbb E P'_j\le\mu_j$.

*Case $G'\ge2mt^*$.* At time $s$, the jobs started by $s$ satisfy $\sum_{S_j\le s}P'_j\le ms+mt^*$. Completed jobs contribute at most the work done by time $s$, which is at most $ms$, and the at most $m$ running jobs add at most $t^*$ each. By Lemma 1, $\mathbb E\sum_{S_j\le s}\mu'_j\le ms+mt^*$. Hence
$$\mathrm{cost}\ \ge\ \sum_j\mu'_j\,\mathbb E\,S_j=\int_0^\infty\mathbb E\!\!\sum_{S_j>s}\!\!\mu'_j\,ds\ \ge\ \int_0^\infty(G'-mt^*-ms)^+ds=\frac{(G'-mt^*)^2}{2m}\ge\frac{G'^2}{8m}.$$

*Case $G'<2mt^*$.* Then $t^*>0$ and $Q>1$ on $[0,t^*)$. Theorem 4 at every $t<t^*$ gives $\mathrm{OPT}\ge c_Ht^2$, hence $\mathrm{OPT}\ge c_Ht^{*2}>c_HG'^2/(4m^2)$. $\square$

### 4.5 List start times (Theorem 5)

Fix an order and job $j$, and let $Q=Q_{J_{<j}}$ and $t^*=t^*_{J_{<j}}$ for the jobs before $j$. For almost every $u<S_j$, all $m$ machines run jobs from $J_{<j}$, since list scheduling never leaves a machine idle while a job waits. Let $a(u)$ be the smallest age among the running jobs, and split $[0,S_j)$ by the value of $a(u)$.

- $\{a(u)<t^*\}$: some running job $k$ has age below $t^*$, so $u\in[S_k,S_k+\min(P_k,t^*))$. The measure is at most $\sum_{k<j}\min(P_k,t^*)$, with expectation $\int_0^{t^*}Q$.
- $\{a(u)\in[2^it^*,2^{i+1}t^*)\}$ for $i\ge0$: fix an $m$-set $T\subseteq J_{<j}$. The set of $u$ where exactly $T$ runs lies in the common running interval of $T$. There $a(u)=u-\max_{k\in T}S_k$ has slope one, so this piece has measure at most $2^it^*$. It is nonempty only if $P_k>2^it^*$ for all $k\in T$. Since $T$ is fixed, independence bounds the expectation by $2^it^*\prod_{k\in T}q_k(2^it^*)$. Summing over $T$ gives at most $2^it^*e_m(q(2^it^*))\le2^it^*Q(2^it^*)^m/m!$, where $e_m$ is the elementary symmetric polynomial.
  - For $i=0$: $Q(t^*)\le1$ and $t^*\le\int_0^{t^*}Q$.
  - For $i\ge1$: $2^it^*Q(2^it^*)^m\le2\int_{2^{i-1}t^*}^{2^it^*}Q^m$, because $Q$ is nonincreasing.
- If $t^*=0$, use the levels $[2^i,2^{i+1})$ for all $i\in\mathbb Z$ instead.

So
$$\mathbb E\,S_j\ \le\ \Bigl(1+\frac1{m!}\Bigr)\int_0^{t^*}Q+\frac2{m!}\int_{t^*}^\infty Q^m.$$
Lemma 4 for $J_{<j}$ gives $\int_0^{t^*}Q\le\sqrt{\mathrm{OPT}(J_{<j})/c_W}$. On $[t^*,\infty)$ we have $Q\le1$, and Theorem 4 gives $u^2Q(u)^{m+1}\le M^2$ with $M=\sqrt{\mathrm{OPT}(J_{<j})/c_H}$. Hence $Q^m\le\min\{1,(M/u)^{2m/(m+1)}\}$, and
$$\int_{t^*}^\infty Q^m\le\int_0^\infty\min\{1,(M/u)^{2m/(m+1)}\}\,du=\frac{2m}{m-1}M.$$
Finally $\mathrm{OPT}(J_{<j})\le\mathrm{OPT}(J)$ by Lemma 2. This gives $\mathbb E\,S_j\le C_B\sqrt{\mathrm{OPT}(J)}$. $\square$

### 4.6 Total expected work

**Lemma 5.** If $J$ has SCV at most $\Delta$ and $O=\mathrm{OPT}(J)$, then
$$G(J)\ \le\ \Bigl(c_W^{-1/2}+\frac{m+1}{m-1}c_H^{-1/(m+1)}+\frac12\Bigr)(\Delta+1)^\theta\sqrt O.$$

*Proof.* Let $T=(\Delta+1)^{(m+1)/(2m)}\sqrt O$ and $M'=\max\{t^*,T\}$, and split $G=\int_0^\infty Q$ into three parts.

1. $[0,t^*]$: at most $\sqrt{O/c_W}$, by Lemma 4.
2. $(t^*,M']$: here Theorem 4 gives $Q(u)\le c_H^{-1/(m+1)}O^{1/(m+1)}u^{-2/(m+1)}$. Integrating over $(0,T]$,
$$\int_{t^*}^{M'}Q\le c_H^{-1/(m+1)}O^{1/(m+1)}\frac{m+1}{m-1}T^{(m-1)/(m+1)}=\frac{m+1}{m-1}c_H^{-1/(m+1)}(\Delta+1)^\theta\sqrt O,$$
since $T^{(m-1)/(m+1)}=O^{(m-1)/(2(m+1))}(\Delta+1)^\theta$ and $\frac1{m+1}+\frac{m-1}{2(m+1)}=\frac12$. The interval is empty when $t^*\ge T$.
3. $(M',\infty)$: by (1), $\int_{M'}^\infty Q\le\frac1T\int_0^\infty uQ\le\frac{(\Delta+1)O}{2T}=\frac12(\Delta+1)^\theta\sqrt O$.

Use $(\Delta+1)^\theta\ge1$ for the first part. $\square$

### 4.7 Proof of Theorem 2

By Lemma 3 it suffices to show $L(J)\le C^{\mathrm{up}}_m(\Delta+1)^\theta\,\mathrm{OPT}(J)$ for every equal-ratio $J$ with SCV at most $\Delta$ and every order. Let $K_m=c_W^{-1/2}+\frac{m+1}{m-1}c_H^{-1/(m+1)}+\frac12$, so that $C^{\mathrm{up}}_m=1+C_BK_m$. By Lemma 1, Theorem 5 and Lemma 5,
$$L(J)=\sum_j\mu_j^2+\sum_j\mu_j\mathbb E\,S_j\le\mathrm{OPT}(J)+G(J)\max_j\mathbb E\,S_j\le\bigl(1+C_BK_m(\Delta+1)^\theta\bigr)\mathrm{OPT}(J)\le C^{\mathrm{up}}_m(\Delta+1)^\theta\,\mathrm{OPT}(J).\ \square$$

### 4.8 The lower-bound family (Theorem 3)

For $m,k\ge2$, the instance $I_{m,k}$ has:

- $m$ deterministic jobs $A$ of length $1$ and weight $2$ (ratio $2$, SCV $0$);
- $N=k^{2m-2}$ jobs $B$ with $P=L:=k^{m+1}$ with probability $p=k^{-2m}$ and $P=0$ otherwise, and weight $k^{1-m}=\mathbb E P$ (ratio $1$).

For a $B$ job, $\mathbb E P^2=pL^2=k^2$ and $\mu^2=k^{2-2m}$, so $\mathbb E P^2=k^{2m}\mu^2$ and the SCV is $k^{2m}-1$. For an $A$ job, $\mathbb E P^2=1\le k^{2m}$.

*WSEPT.* The WSEPT order puts the $A$ jobs first. They occupy all machines on $[0,1]$, so every $B$ job completes at time at least $1$:
$$\mathrm{WSEPT}\ \ge\ 2m+N k^{1-m}=k^{m-1}+2m.$$

*An alternative list.* List-schedule all $B$ jobs first, then the $A$ jobs. This is a fixed order, hence a policy. Let $K$ be the number of long $B$ jobs. All long jobs have the same length $L$, and each job goes to a machine that becomes free first. So after the $B$ jobs, the machine free times are $Lq$ or $L(q+1)$, with $q=\lfloor K/m\rfloor$ and at least one machine at $Lq$. Every zero-length $B$ job completes by $Lq$, and every long one by $Lq+L$. The $A$ jobs also go to machines that become free first. Since $L=k^{m+1}>m$, all $m$ of them run on machines free at $Lq$ and complete by $Lq+1,Lq+2,\dots,Lq+m$ at worst. So, pathwise,
$$\mathrm{ALT}\ \le\ k^{1-m}(NLq+LK)+2\Bigl(mLq+\frac{m(m+1)}2\Bigr)=(Nk^{1-m}+2m)\,L\,q+k^{1-m}L\,K+m(m+1).$$
Now $\mathbb E K=Np=k^{-2}$, and $q\le\binom Km$ (for $K\ge m$, $\binom Km=\frac Km\binom{K-1}{m-1}\ge\frac Km$). So $\mathbb E q\le\binom Nmp^m\le(Np)^m/m!=k^{-2m}/m!$. With $Nk^{1-m}=k^{m-1}$ and $Lk^{-2m}=k^{1-m}$,
$$\mathbb E\,\mathrm{ALT}\ \le\ \frac{(k^{m-1}+2m)\,k^{1-m}}{m!}+k^{1-m}k^{m+1}k^{-2}+m(m+1)\ \le\ 2+1+m(m+1).$$
Hence $\mathrm{OPT}\le m(m+1)+3$, and $\mathrm{OPT}\ge\mathrm{own}\ge2m>0$ by Lemma 1. The ratio bound follows. $\square$

### 4.9 Proof of Theorem 1

*Lower bound.* Let $\Delta\ge2^{2m}-1$, $x=(\Delta+1)^{1/(2m)}\ge2$ and $k=\lfloor x\rfloor\ge2$. Then $k^{2m}-1\le\Delta$, so $I_{m,k}$ has SCV at most $\Delta$. Also $k\ge x/2$, so $k^{m-1}\ge(\Delta+1)^\theta/2^{m-1}\ge\Delta^\theta/2^{m-1}$. Theorem 3 gives ratio at least $k^{m-1}/(m(m+1)+3)\ge c_m\Delta^\theta$. (Lean: `lb_ratio_continuous`.)

*Upper bound.* For $\Delta\ge1$ and $\theta\le1$, $(\Delta+1)^\theta\le(2\Delta)^\theta\le2\Delta^\theta$. Theorem 2 gives $\mathrm{WSEPT}\le2C^{\mathrm{up}}_m\Delta^\theta\,\mathrm{OPT}$. $\square$

### 4.10 Formalization

The Lean development `WseptFixedMachines` has about 10,000 lines in ten files.

- `Policy`: the scheduling model and list scheduling.
- `BasicLemmas`: Lemma 1, finiteness (`T6`) and $\mathrm{OPT}<\infty$.
- `Reduction`: Lemma 2, as `OPT_sub_le`.
- `HSB`: Theorem 4.
- `WRK_BLK`: Lemma 4 (`wrk_OPT_bound`) and Theorem 5.
- `Exponent` and `Main`: Lemma 5, as `mass_log_free`; the reduction of Lemma 3; Theorems 1 and 2.
- `GapGeneral` and `LowerBridge`: the exact rational cost comparison for $I_{m,k}$ and its transfer into the policy model (Theorem 3, `lb_ratio_continuous`).

`Main` also contains an earlier statement `main` with an extra factor $(\log(\Delta+2))^{(m+1)/(2m)}$. Theorem 1 supersedes it.

## 5. Limitations and Open Questions

1. **Constants.** $c_H=1/(2(8m)^m)$ and the derived constants are exponential in $m$. The ratio $C_m/c_m$ is far from tight, and the exact constant is open.
2. **Lower-bound family.** The family is weighted, uses zero processing times, and its number of jobs grows with $\Delta$. The rate for unweighted jobs on a fixed number of machines is not addressed.
3. **Range of $\Delta$.** Theorem 1 is stated for $\Delta\ge2^{2m}$. Theorem 2 holds for all $\Delta\ge0$ but is only meaningful as a growth rate.
4. **Policy model.** The formal class re-consults a policy after each completion and allows arbitrary seed spaces. It contains the usual non-anticipatory policies, as discussed in Section 2. The correspondence with other formalizations of policies is argued, not proved.
5. **Priority.** We could not read [5], nor a 2013 thesis by Labonté that is cited secondhand for an $\Omega(\Delta^{1/4})$ bound with many machines. The exponent $1/4$ equals ours at $m=2$. If either bound works with two machines, the lower bound at $m=2$ is not new, so priority for that single case is provisional. Our search for later citations of the key papers stopped after one level of references.

## 6. Provenance, Verification Summary, and References

### 6.1 Provenance and review

This discovery was developed through AI-assisted research and formalization (`review_status: internally-reviewed`). All six claims are verified mechanically by Lean 4 (`v4.36.0` with Mathlib) with zero `sorry` and standard axioms only. The written upper-bound proof (Lemmas 1–4, Theorems 4 and 5, and Lemma 5 with a logarithmic factor) and the lower-bound family were each reviewed by blinded internal referees from two model families, with no blocking defect. The cut-off argument that removes the logarithm in Lemma 5 was suggested by one of these referees. The complete Lean development of the upper bound was added afterwards. Its kernel check and axiom audit were rerun for this publication, but it has not had a separate internal review. No external human peer review or third-party reproduction has been performed.

### 6.2 Verification summary

| Claim ID | Kind | Evidence method | Paper anchor |
| :--- | :--- | :--- | :--- |
| `T1` | `theorem` | `lean-formalized` | `#t1` |
| `T2` | `theorem` | `lean-formalized` | `#t2` |
| `T3` | `theorem` | `lean-formalized` | `#t3` |
| `T4` | `theorem` | `lean-formalized` | `#t4` |
| `T5` | `theorem` | `lean-formalized` | `#t5` |
| `T6` | `theorem` | `lean-formalized` | `#t6` |

### 6.3 References

1. R. H. Möhring, A. S. Schulz, and M. Uetz, *Approximation in stochastic scheduling: the power of LP-based priority policies*, Journal of the ACM 46(6):924–942, 1999, [doi:10.1145/331524.331530](https://doi.org/10.1145/331524.331530).
2. S. Jäger and M. Skutella, *Generalizing the Kawaguchi–Kyan bound to stochastic parallel machine scheduling*, STACS 2018, LIPIcs 96, 43:1–43:14; [arXiv:1801.01105](https://arxiv.org/abs/1801.01105).
3. M. von Aspern, A. S. Schulz, and E. Vairo, *Via a new LP relaxation: stronger performance guarantees for WSEPT, and an LP-based proof of Kawaguchi & Kyan*, 2026, [arXiv:2611.30731](https://arxiv.org/abs/2611.30731).
4. S. Im, B. Moseley, and K. Pruhs, *Stochastic scheduling of heavy-tailed jobs*, STACS 2015, LIPIcs 30, 474–486, [doi:10.4230/LIPIcs.STACS.2015.474](https://doi.org/10.4230/LIPIcs.STACS.2015.474).
5. F. Eberle, F. Fischer, J. Matuschke, and N. Megow, *On index policies for stochastic minsum scheduling*, Operations Research Letters 47(3):213–218, 2019, [doi:10.1016/j.orl.2019.03.007](https://doi.org/10.1016/j.orl.2019.03.007).
6. J. Hwang, *A QPTAS for stochastic scheduling of Bernoulli jobs*, 2026, [arXiv:2610.11481](https://arxiv.org/abs/2610.11481).
