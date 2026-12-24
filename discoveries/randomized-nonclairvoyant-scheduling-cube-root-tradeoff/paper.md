# Randomized Non-Clairvoyant Scheduling with Predictions: The Cube-Root Consistency–Robustness Tradeoff

**Slug:** `randomized-nonclairvoyant-scheduling-cube-root-tradeoff` · **Category:** `Research Result` · **Published:** `2026-12-24` · **Version:** `1.0.0`

## Abstract

We study preemptive single-machine non-clairvoyant scheduling with predicted job sizes, with total completion time as the objective. An algorithm is $(1+\varepsilon)$-consistent if it is $(1+\varepsilon)$-competitive whenever the predictions are exact. Its robustness is its competitive ratio for arbitrary predictions. For deterministic algorithms, the optimal robustness at consistency $1+\varepsilon$ is $\varepsilon^{-1/2}+1/6+O(\sqrt\varepsilon)$. A randomized algorithm of Benomar and Perchet improves the leading term to $(3\varepsilon)^{-1/2}$, and they list the randomized frontier as open. We show that, against an oblivious adversary, the optimal randomized robustness at consistency $1+\varepsilon$ is $\Theta(\varepsilon^{-1/3})$. An explicit dyadic-probing scheduler is $(1+\varepsilon)$-consistent and $1000\,\varepsilon^{-1/3}$-robust for $0<\varepsilon\le1/8$. Conversely, for $0<\varepsilon<1/256$, every $(1+\varepsilon)$-consistent causal randomized scheduler, on an arbitrary probability space, has robustness at least $\tfrac1{10}\varepsilon^{-1/3}$. In particular, no randomized algorithm is both $(1+o(1))$-consistent and $O(1)$-robust. Both bounds are machine-checked in Lean 4. The constants are far apart, and the upper bound beats $(3\varepsilon)^{-1/2}$ only for $\varepsilon$ below about $10^{-19}$.

## 1. Problem, Prior Work, and Contribution

### 1.1 Problem statement

There are $n$ jobs, all released at time $0$, with unknown sizes $p\in(0,\infty)^n$ and predicted sizes $y\in(0,\infty)^n$. A single machine of unit speed may be shared: at each time it gives job $j$ a rate $r_j(t)\ge0$ with $\sum_jr_j(t)\le1$. Job $j$ completes when its accumulated work reaches $p_j$. The scheduler knows $n$ and $y$, and learns $p_j$ only when job $j$ completes. The cost is the total completion time $\sum_jC_j$, compared with the clairvoyant optimum $\mathrm{OPT}(p)$. A randomized scheduler draws its random seed independently of the instance (oblivious adversary), and its cost is the expected total completion time $\mathbb E[\mathrm{ALG}(y,p)]$.

A scheduler is *$(1+\varepsilon)$-consistent* if $\mathbb E[\mathrm{ALG}(y,y)]\le(1+\varepsilon)\,\mathrm{OPT}(y)$ for all $n$ and $y$. It is *$\rho$-robust* if $\mathbb E[\mathrm{ALG}(y,p)]\le\rho\,\mathrm{OPT}(p)$ for all $n$, $y$ and $p$. The question is how small $\rho$ can be at consistency $1+\varepsilon$ as $\varepsilon\to0$.

### 1.2 Closest prior work

Without predictions, Round-Robin is $2$-competitive and this is optimal [6]. Purohit, Svitkina and Kumar [4] showed that time sharing between the predicted schedule and Round-Robin is $c$-consistent and $(2c-1)/(c-1)$-robust. The best earlier algorithm, by Benomar, Cosson, Lindermayr and Schlöter [5], is $c/(c-1)$-robust. Wei and Zhang [3] proved a lower bound of order $\varepsilon^{-1/2}$ for deterministic algorithms at consistency $1+\varepsilon$.

In October 2026 two papers closed the deterministic gap. Benomar and Perchet [1] determined the deterministic frontier exactly. Its robustness at consistency $1+\varepsilon$ is $\varepsilon^{-1/2}+\frac16+O(\sqrt\varepsilon)$. Li, Christianson and Li [2] independently proved a deterministic lower bound $1/\sqrt\varepsilon$ as $n\to\infty$, and gave an algorithm within a factor $3/2$ of it. [1] also gives a randomized algorithm $\mathrm{RT}_\rho$ that uses predicted sizes and is $(1+\varepsilon)$-consistent and $((3\varepsilon)^{-1/2}+O(1))$-robust, strictly below the deterministic frontier. In Section 6 of [1], the authors list three open questions:

- the exact randomized frontier;
- whether consistency $1+o(1)$ and robustness $2+o(1)$ can be achieved together;
- whether randomization helps when only a predicted order is available.

We answer the second question negatively and determine the first up to constant factors. The third remains open.

### 1.3 Summary of contributions

- **Upper bound (`T1`–`T3`):** an explicit randomized scheduler with consistency $1+512/R^3$ on every seed and expected robustness $100R$, for every integer $R\ge16$. With $R=\lceil8\varepsilon^{-1/3}\rceil$ it is $(1+\varepsilon)$-consistent and $1000\,\varepsilon^{-1/3}$-robust for $0<\varepsilon\le1/8$.
- **Lower bound (`T4`, `T5`):** for $0<\varepsilon<1/256$, every $(1+\varepsilon)$-consistent causal randomized scheduler on an arbitrary probability space, with measurable work curves or with measurable rate functions, pays at least $\frac1{10}\varepsilon^{-1/3}\,\mathrm{OPT}(p)$ on some instance.
- **Exact exponent (`T6`):** the optimal randomized robustness at consistency $1+\varepsilon$ lies between $\frac1{10}\varepsilon^{-1/3}$ and $1000\,\varepsilon^{-1/3}$.

`T1`–`T5` are machine-checked in Lean 4. `T6` combines them with an argument, given in Section 4.8, that the upper-bound scheduler belongs to the class of the lower bound.

## 2. Setup, Definitions, and Assumptions

**Optimum.** For $q\in[0,\infty)^n$ let
$$\mathrm{OPT}(q)=\frac12\Bigl(\sum_{i,j}\min(q_i,q_j)+\sum_iq_i\Bigr)=\sum_{i=0}^{n-1}(n-i)\,q_{(i)},$$
where $q_{(0)}\le\dots\le q_{(n-1)}$ is the sorted order. This is the cost of Shortest Processing Time first (SPT, Smith's rule [7]). It is optimal among all preemptive rate-sharing schedules. Indeed, when the $k$-th job completes, the machine has done at least as much work as the $k$ smallest sizes together, so the $k$-th completion time is at least $q_{(0)}+\dots+q_{(k-1)}$, and SPT meets all these bounds. In Lean, `optCost` is defined by the first formula and `optCost_eq_spt` proves the second. The optimality of SPT among all schedules is this classical argument and is not formalized; the Lean theorems are stated in terms of `optCost`.

**Upper-bound model.** The scheduler is formalized as a `CausalRandomizedScheduler`. For each $(n,y)$ it has a finite nonempty seed set $\Omega_{n,y}$ with the uniform distribution. For each seed $\omega$ it has a deterministic map from true sizes $p$ to a schedule. A schedule is a finite list of pieces, each with a positive duration and a constant rate vector $r\ge0$ with $\sum_jr_j\le1$. For positive $y$ and $p$, every job must complete (`completes`), and the map must be causal (`IsCausalAt`). Causality is defined as follows. Suppose that up to time $t$, every job that completed under $p$ has the same size in $p'$, and every job not yet completed has received less work than its size in $p'$. Then the schedules for $p$ and $p'$ have the same rates on $[0,t)$. The expected cost is the uniform average over $\Omega_{n,y}$.

**Lower-bound model.** The general class `GeneralCausalRandomizedScheduler` has an arbitrary probability space $(\Omega,\mu)$. For each $n$, $y$, $p$ and $\omega$ it has a run, given by cumulative work curves $x_k(t)$. Each curve has $x_k(0)=0$, is nondecreasing on $[0,\infty)$, and the curves together satisfy the capacity bound $\sum_k(x_k(t)-x_k(s))\le t-s$ for $0\le s\le t$. The work and the cost must be measurable in $\omega$. Causality says the following. If, under sizes $q$, every job $k$ has received less than $\min(p_k,q_k)$ at all times $t<T$, then the runs for $p$ and $q$ coincide on $[0,T]$. Completion times $C_k=\inf\{t\ge0:x_k(t)\ge p_k\}$ take values in $[0,\infty]$, so a scheduler need not complete every job. The class `MeasurableRateCausalScheduler` specifies runs by measurable rate functions with $\sum_kr_k\le1$ almost everywhere. It has a no-completion trajectory depending only on $(n,y,\omega)$, which the run must follow until the first completion. Lean embeds it into the general class (`toGeneral`).

**Assumptions.** One machine; all jobs released at $0$; sizes and predictions strictly positive; exact real arithmetic; oblivious adversary; numerical size predictions.

## 3. Main Results

<a id="t1"></a>
### Theorem 1 (`T1`): Explicit Cube-Root Upper Bound

For $0<\varepsilon\le1/8$ let $R_\varepsilon=\max\{16,\lceil(512/\varepsilon)^{1/3}\rceil\}$ and let $A_\varepsilon$ be the scheduler of Section 4.2 with parameter $R_\varepsilon$. Then for every $n$ and all positive $y$ and $p$:
$$\mathbb E[A_\varepsilon(y,y)]\le(1+\varepsilon)\,\mathrm{OPT}(y),\qquad\mathbb E[A_\varepsilon(y,p)]\le1000\,\varepsilon^{-1/3}\,\mathrm{OPT}(p).$$

*Verification:* Machine-checked in Lean 4 as `CubeRootScheduling.Upper.cubeRootScheduler_explicit_bounds` (`CubeRootScheduling`), using only the standard axioms `{propext, Classical.choice, Quot.sound}` and zero `sorry`.

<a id="t2"></a>
### Theorem 2 (`T2`): Consistency

For every integer $R\ge16$, every $n$ and every positive $y$, the scheduler with parameter $R$ satisfies $\mathbb E[A(y,y)]\le(1+512/R^3)\,\mathrm{OPT}(y)$. The bound holds for every seed.

*Verification:* Machine-checked in Lean 4 as `CubeRootScheduling.Upper.dyadicProbeScheduler_consistency`, standard axioms only. The seedwise form is `dyadicRun_consistency`.

<a id="t3"></a>
### Theorem 3 (`T3`): Robustness

For every integer $R\ge16$, every $n$ and all positive $y$ and $p$, the scheduler with parameter $R$ satisfies $\mathbb E[A(y,p)]\le100R\,\mathrm{OPT}(p)$.

*Verification:* Machine-checked in Lean 4 as `CubeRootScheduling.Upper.dyadicProbeScheduler_robustness`, standard axioms only.

<a id="t4"></a>
### Theorem 4 (`T4`): Lower Bound for General Causal Schedulers

Let $0<\varepsilon<1/256$ and let $A$ be a `GeneralCausalRandomizedScheduler` with $\mathbb E[A(y,y)]\le(1+\varepsilon)\,\mathrm{OPT}(y)$ for all $n$ and all positive $y$. Then there are $n\ge1$ and positive $y$, $p$ with
$$\mathbb E[A(y,p)]\ \ge\ \tfrac1{10}\,\varepsilon^{-1/3}\,\mathrm{OPT}(p).$$
The witness has $n=m+1$ jobs with $m=\lfloor(4\varepsilon)^{-1/3}\rfloor$.

*Verification:* Machine-checked in Lean 4 as `CubeRootScheduling.Lower.randomized_nonclairvoyant_lower_bound_general`, standard axioms only. Expected costs are in $[0,\infty]$.

<a id="t5"></a>
### Theorem 5 (`T5`): Lower Bound for Measurable Rate Schedulers

The statement of Theorem 4 holds for every `MeasurableRateCausalScheduler`.

*Verification:* Machine-checked in Lean 4 as `CubeRootScheduling.Lower.randomized_nonclairvoyant_lower_bound_measurable_rates`, standard axioms only.

<a id="t6"></a>
### Theorem 6 (`T6`): Exact Randomized Exponent

For $0<\varepsilon<1/256$, let $\rho^*(\varepsilon)$ be the infimum of the robustness of $(1+\varepsilon)$-consistent schedulers in the general class. Then
$$\tfrac1{10}\,\varepsilon^{-1/3}\ \le\ \rho^*(\varepsilon)\ \le\ 1000\,\varepsilon^{-1/3}.$$
In particular, no randomized scheduler is $(1+o(1))$-consistent and $O(1)$-robust.

*Verification:* Analytical proof in Section 4.8. It combines `T1` and `T4` with an argument, not formalized, that the scheduler of `T1` embeds into the general class with the same expected costs.

## 4. Method, Construction, and Evidence

### 4.1 Facts about the optimum

The following hold for nonnegative size vectors.

1. *Monotonicity.* If $q\le q'$ coordinatewise then $\mathrm{OPT}(q)\le\mathrm{OPT}(q')$. Restricting to a subset of the jobs does not increase $\mathrm{OPT}$.
2. *Pairwise minima.* $\sum_{i,j}\min(q_i,q_j)\le2\,\mathrm{OPT}(q)$, and $\sum_iq_i\le\mathrm{OPT}(q)$.
3. *Packing.* If $s$ jobs each have size at least $a\ge0$, then $\mathrm{OPT}(q)\ge\frac{s(s+1)}2a\ge\frac{s^2}2a$.
4. *Round-Robin.* Suppose Round-Robin starts at time $t_0$ on $N$ jobs with remaining work $r$. Job $j$ then completes at $t_0+\sum_i\min(r_i,r_j)$, so the $N$ completion times sum to at most $Nt_0+2\,\mathrm{OPT}(r)$.

Facts 1–3 follow from the first formula for $\mathrm{OPT}$. Fact 4 holds because, until job $j$ completes, every other job $i$ receives the same work as $j$ or completes first.

### 4.2 The scheduler

Sort the predictions so that $y_0\le\dots\le y_{n-1}$, with ties broken by index, and work in sorted coordinates. Let $P_k=\sum_{j<k}y_j$. For $T\in(0,P_n]$ define:

- $k(T)$, the index with $P_{k(T)}<T\le P_{k(T)+1}$;
- $e(T)=T-P_{k(T)}\in(0,y_{k(T)}]$;
- the tail $S(T)=\{k(T)+1,\dots,n-1\}$, of size $m(T)=n-1-k(T)$;
- $x(T)=(y_0,\dots,y_{k(T)-1},e(T))$, the nominal prefix at progress $T$, and $A(T)=\mathrm{OPT}(x(T))$.

An integer $\ell$ is an *active scale* if $T=2^\ell$ satisfies
$$y_0<T\le P_n,\qquad m(T)\ge R,\qquad R\,A(T)\le m(T)\,T.$$
Its *probe target* is $\tau_\ell=8\cdot2^\ell/(R\,m(2^\ell))$.

**Seed.** The seed is uniform on a finite product. Its coordinates are a pair $(u_1,u_2)$ with each entry uniform in $\{1,\dots,n-1\}$, and, for each active scale $\ell$, a pair $(v_1^\ell,v_2^\ell)$ with each entry uniform in $S(2^\ell)$. All coordinates are independent. If $n\le1$ the scheduler runs Round-Robin.

**Plan.** The seed and $y$ determine a list of planned steps. Each step has a duration, a rate vector and an optional *check job*. Write $w$ for the planned accumulated work. To *top up* job $v$ to level $a$ means: if $w_v<a$, run $v$ alone at rate $1$ for time $a-w_v$, with no check job; otherwise add no step.

- *Regime 1 (job 0).* If $n-1<R$, run job $0$ alone for time $y_0$. Otherwise let $\alpha_0=1/(R(n-1))$. Run job $0$ at rate $1-2\alpha_0$ and jobs $u_1,u_2$ at rate $\alpha_0$ each, or $2\alpha_0$ if $u_1=u_2$, for time $d_0=y_0/(1-2\alpha_0)$. The check job is $0$.
- *Regime 2 (jobs $k=1,\dots,n-1$ in turn).* For each active scale $\ell$ with $P_k<2^\ell<P_{k+1}$, in increasing order: top up job $k$ to $2^\ell-P_k$, then top up $v_1^\ell$ and $v_2^\ell$ to $\tau_\ell$. Next top up job $k$ to $y_k$, with check job $k$. Finally, for each active scale with $2^\ell=P_{k+1}$, top up $v_1^\ell$ and $v_2^\ell$ to $\tau_\ell$.

**Execution.** Steps run in order on the true sizes. The scheduler *aborts*, and runs Round-Robin on all remaining work, as soon as one of the following happens:

- a job with positive rate in the current step is already complete when the step starts;
- such a job completes before the step's planned end;
- such a job completes exactly at the planned end but is not the check job;
- the check job has not completed at the planned end.

Every decision uses only $y$, the seed, elapsed time, accumulated work and observed completions, so the scheduler is causal (`causal_execPlan`). Lean also proves that every job completes.

### 4.3 Scale lemmas

**Lemma 1.** $T^2\le2\,y_{k(T)}A(T)$ for every $T\in(0,P_n]$.

*Proof.* Let $Y=y_{k(T)}$. The entries of $x(T)$ are at most $Y$ and sum to $T$. Hence $T^2=\sum_{i,j}x_ix_j\le Y\sum_{i,j}\min(x_i,x_j)\le2Y\,\mathrm{OPT}(x(T))$. $\square$

**Lemma 2.** Let $\ell$ be active, $T=2^\ell$, $m=m(T)$ and $Y=y_{k(T)}$. Then $RT\le2mY$, $\tau_\ell\le16Y/R^2<y_j$ for every $j\in S(T)$, and $R^2T\le4\,\mathrm{OPT}(y)$.

*Proof.* By Lemma 1 and activity, $RT^2\le2YRA(T)\le2YmT$, so $RT\le2mY$. Then $\tau_\ell=8T/(Rm)\le16Y/R^2\le Y/16<Y\le y_j$ for $j\in S(T)$. The $m$ tail jobs have predictions at least $Y$, so packing gives $\mathrm{OPT}(y)\ge m^2Y/2$. Using $R\le m$, $R^2T\le2RmY\le2m^2Y\le4\,\mathrm{OPT}(y)$. $\square$

**Lemma 3 (wall-clock time).** Let $E_1=d_0-y_0$ be the extra time of Regime 1, with $E_1=0$ if $n-1<R$. For $T\ge y_0$,
$$T+E_1+\sum_{\ell\text{ active},\,2^\ell\le T}2\tau_\ell\ \le\ 2T.$$

*Proof.* If $n-1\ge R$ then $R(n-1)\ge256$, so $E_1=y_0\cdot2\alpha_0/(1-2\alpha_0)\le4\alpha_0y_0\le T/64$. Each active scale has $Rm\ge R^2\ge256$, so $2\tau_\ell\le2^\ell/16$. Distinct powers of two up to $T$ sum to less than $2T$, so the probe time is at most $T/8$. $\square$

### 4.4 Proof of Theorem 2 (consistency)

Let $p=y$ and fix a seed. *No step aborts.* In Regime 1, job $0$ receives exactly $y_0$ and completes at the planned end as the check job. A probe there receives at most $2\alpha_0d_0\le4\alpha_0y_0<y_0\le y_u$. In Regime 2, job $k$ is topped up only to $2^\ell-P_k<y_k$ before its final step. By Lemma 2, every probe target at a scale where job $j$ is in the tail is below $y_j$. So no job completes before its own final step, and the final step brings it exactly to $y_k$.

*Completion times.* Job $j$ completes when the steps up to and including its final step have run. Their main-job durations total at most $P_{j+1}$. The extra time comes from Regime 1 and from the probes of scales with $2^\ell<P_{j+1}$. Hence
$$C_j\le P_{j+1}+E_1+\sum_{\ell\text{ active},\,2^\ell<P_{j+1}}2\tau_\ell.$$
Summing over $j$, the first terms give $\sum_jP_{j+1}=\mathrm{OPT}(y)$.

*Regime 1 overhead.* The term $nE_1$ is nonzero only if $n-1\ge R$. Then $nE_1\le4ny_0/(R(n-1))\le8y_0/R$. Packing all $n$ jobs gives $\mathrm{OPT}(y)\ge(n-1)^2y_0/2\ge R^2y_0/2$, so $nE_1\le16\,\mathrm{OPT}(y)/R^3$.

*Regime 2 overhead.* Fix an active scale $\ell$ with $T=2^\ell$ and $m=m(T)$. The jobs with $P_{j+1}>T$ are among $k(T),\dots,n-1$, and there are at most $m+1\le2m$ of them. Their total delay from this scale is at most $2m\cdot2\tau_\ell=32T/R$. Let $\ell^*$ be the largest active scale. Then $\sum_\ell2^\ell\le2\cdot2^{\ell^*}$, and Lemma 2 gives the bound $64\cdot2^{\ell^*}/R\le256\,\mathrm{OPT}(y)/R^3$.

Altogether, the cost is at most $(1+272/R^3)\,\mathrm{OPT}(y)\le(1+512/R^3)\,\mathrm{OPT}(y)$ on every seed. $\square$

### 4.5 Proof of Theorem 3 (robustness)

Let $O=\mathrm{OPT}(p)$. For $n\le1$ the cost is $O$. Assume $n\ge2$. Let $t_1$ be the actual duration of the Regime 1 step, which depends only on $(u_1,u_2)$ and $p$.

**Step 1: the first phase.** We show $\mathbb E_{u_1,u_2}[nt_1]\le\frac52RO$. If $n-1<R$, then $t_1\le p_0$ and $n\le R$, so $nt_1\le Rp_0\le RO$. Otherwise, each probe $u\in\{u_1,u_2\}$ runs at rate at least $\alpha_0$, and its completion would abort the step. Hence $t_1\le p_u/\alpha_0=R(n-1)p_u$, and so $t_1\le R(n-1)\min(p_{u_1},p_{u_2})$. Averaging over the uniform independent pair, Fact 2 gives $\mathbb E[\min(p_{u_1},p_{u_2})]\le2O/(n-1)^2$. Since $n\ge17$, $n/(n-1)\le5/4$, so $\mathbb E[nt_1]\le2RO\,n/(n-1)\le\frac52RO$.

**Step 2: cost at an abort.** Fix the whole seed.

- *No abort.* Then every job is validated as a check job, so $p=y$ and the cost is at most $2O$ by Theorem 2.
- *Abort in Regime 1.* By Fact 4 the cost is at most $nt_1+2O$.
- *Abort after Regime 1.* Let $K\ge1$ be the number of validated jobs. These are jobs $0,\dots,K-1$, with $p_j=y_j$. Define the abort progress $T$ as follows. If the abort occurs at the probes of scale $\ell$, let $T=2^\ell$. If job $K$ itself completes early or late, let $T=P_K+\min(p_K,y_K)$.

  In every case $k(T)\in\{K-1,K\}$, so $n-K\le m(T)+1$. Every scale executed before the abort has $2^\ell\le T$, and job $K$ has received at most $T-P_K$ main-job work. Lemma 3 then bounds the abort time by $t_a\le2T$. The nominal prefix $x(T)$ is at most $p$ on its coordinates: the validated jobs agree with $p$, and job $K$ had not completed at level $e(T)$, or completed exactly there. So Fact 1 gives $T\le A(T)\le O$.

  Each validated job $j$ completed by time $2P_{j+1}$, by Lemma 3 with $T=P_{j+1}$. Their sum is at most $2\sum_{j<K}P_{j+1}\le2O$, since the validated jobs are the $K$ smallest predictions and equal their true sizes. By Fact 4, the other $n-K$ jobs cost at most $(n-K)t_a+2O$. Hence the cost is at most
  $$4O+2\,(m(T)+1)\,T.$$

**Step 3: bad scales.** Let $D_\ell=\{j\in S(2^\ell):p_j\le\tau_\ell\}$. An active scale is *bad* if $m(2^\ell)<2|D_\ell|$; otherwise it is *safe*. Bad scales depend only on $p$ and $y$. Set $B=nt_1+2RO$.

*Claim A.* After a successful Regime 1, every integer $\ell$ with $S=2^\ell\le T$ that is not a bad scale satisfies $(m(T)+1)S\le B$.

*Proof.* Note that $m(T)\le m(S)$, since $S\le T$.

- If $S\le y_0$: Regime 1 ran fully, so $t_1=d_0\ge y_0$ and $(m(T)+1)S\le ny_0\le nt_1$.
- If $S>y_0$ and $\ell$ is inactive with $m(S)<R$: then $(m(T)+1)S\le RS\le RT\le RO$.
- If $S>y_0$ and $\ell$ is inactive with $RA(S)>m(S)S$: then $(m(T)+1)S<RA(S)+S\le RA(T)+T\le2RO$, since $A$ is nondecreasing in $T$ by Fact 1.
- If $\ell$ is active and safe: then at least $m(S)/2$ tail jobs have $p_j>\tau_\ell$. Packing gives $O\ge m(S)^2\tau_\ell/8=m(S)S/R$, so $(m(T)+1)S\le RO+S\le2RO$. $\square$

*Claim B.* Let $\ell_0=\lfloor\log_2T\rfloor$. If $\ell_0$ is not bad, then $(m(T)+1)T<2(m(T)+1)2^{\ell_0}\le2B$. Suppose $\ell_0$ is the bad scale with index $i$ in increasing order, starting from $0$. At most $i$ of the $i+1$ integers $\ell_0-1,\dots,\ell_0-i-1$ are bad, so one of them, $\ell'$, is not bad. Then $T<2^{\ell_0+1}\le2^{i+2}2^{\ell'}$, and $(m(T)+1)T\le4\cdot2^iB$.

*Claim C.* Say that a bad scale $\ell$ *survives* if its probe steps are reached and cause no abort. A probe $v\in D_\ell$ is a tail job, so it is not a check job before its own phase. If it had already completed, that completion would have caused an earlier abort. So topping it up to $\tau_\ell\ge p_v$ completes it in a step without a check job, which aborts. Survival therefore requires $v_1^\ell,v_2^\ell\notin D_\ell$. This event has probability $(1-|D_\ell|/m)^2<1/4$ and depends only on the seed coordinates of scale $\ell$.

**Step 4: averaging.** Fix $(u_1,u_2)$ with a successful Regime 1, and let $b_0<b_1<\dots$ be the bad scales. If the abort progress has $\ell_0=b_i$, then the scales $b_0,\dots,b_{i-1}$ lie below $T$, were executed, and survived. By Claim C this event lies in an intersection of $i$ independent events, each of probability below $1/4$, so its probability is at most $4^{-i}$. Taking the expectation over the probe coordinates,
$$\mathbb E\bigl[(m(T)+1)T\bigr]\le2B+\sum_{i\ge0}4\cdot2^iB\cdot4^{-i}\le10B.$$
Together with the other cases of Step 2, the expected cost given $(u_1,u_2)$ is at most $4O+20\,nt_1+40RO$. This is Lean's `dyadicPlan_avg_probes_le`. Averaging over $(u_1,u_2)$ with Step 1 gives
$$\mathbb E[\mathrm{ALG}(y,p)]\le4O+50RO+40RO\le100RO.\qquad\square$$

### 4.6 Proof of Theorem 1

Let $x=(512/\varepsilon)^{1/3}=8\varepsilon^{-1/3}$. For $\varepsilon\le1/8$ we have $x\ge16$, so $R_\varepsilon=\lceil x\rceil$. Then $512/R_\varepsilon^3\le512/x^3=\varepsilon$, and Theorem 2 gives $(1+\varepsilon)$-consistency. Also $R_\varepsilon<x+1\le\frac{17}{16}x$, so $100R_\varepsilon\le850\,\varepsilon^{-1/3}\le1000\,\varepsilon^{-1/3}$, and Theorem 3 gives the robustness bound. $\square$

### 4.7 Proof of Theorems 4 and 5 (lower bound)

**Instance.** For an integer $m\ge1$, let $H_k=\sum_{r=1}^k1/r$ and $n=m+1$. Define
$$y_0=1,\quad y_j=1+\frac{H_j}m,\qquad p^*_0=1,\quad p^*_j=\frac1{mj}\qquad(1\le j\le m).$$

**Lemma 4.** (a) $1=y_0<y_1<\dots<y_m\le2$, and $y_j-y_i\ge1/(mj)=p^*_j$ for $0\le i<j$. (b) $\mathrm{OPT}(p^*)=2+H_m/m\le3$. (c) $\mathrm{OPT}(y)\le(m+1)(m+2)\le2m^2$ for $m\ge4$.

*Proof.* (a) $y_j-y_{j-1}=1/(mj)>0$, $H_j\le j\le m$, and $H_j-H_i$ contains the term $1/j$. (b) $p^*_m\le\dots\le p^*_1\le p^*_0$, so job $j\ge1$ has SPT multiplier $j+1$ and job $0$ has multiplier $1$. Thus $\mathrm{OPT}(p^*)=1+\sum_{j=1}^m(j+1)/(mj)=2+H_m/m$. (c) Each $y_j\le2$, so $\mathrm{OPT}(y)\le2\sum_{j=0}^m(m+1-j)=(m+1)(m+2)$. Finally, $2m^2-(m+1)(m+2)=m^2-3m-2>0$ for $m\ge4$. $\square$

**Lemma 5 (pairwise excess).** Let $q_0\le\dots\le q_m$ be positive and consider any run with all $C_k<\infty$. Then
$$\sum_iC_i-\mathrm{OPT}(q)\ \ge\sum_{i<j}\Delta_{ij},\qquad\Delta_{ij}=x_j(C_i)+x_i(C_j)-q_i.$$
Moreover $\Delta_{ij}\ge0$, and if $C_i\ge1$ then $\Delta_{ij}\ge\min(x_j(1),\,q_j-q_i)$.

*Proof.* Capacity gives $C_i\ge\sum_kx_k(C_i)$. The work curves are $1$-Lipschitz, hence continuous, so $x_i(C_i)\ge q_i$. Summing over $i$ and separating the diagonal gives $\sum_iC_i\ge\sum_iq_i+\sum_{i<j}(x_j(C_i)+x_i(C_j))$. Subtract $\mathrm{OPT}(q)=\sum_iq_i+\sum_{i<j}q_i$.

If $C_i\le C_j$ then $x_i(C_j)\ge q_i$, so $\Delta_{ij}\ge x_j(C_i)$, which is at least $x_j(1)$ when $C_i\ge1$. If $C_j<C_i$ then $x_j(C_i)\ge q_j$, so $\Delta_{ij}\ge q_j-q_i\ge0$. $\square$

**Lemma 6 (probing costs $1/m$).** Consider any run on true sizes $y$. If $x_j(1)\ge p^*_j$ for some $j\ge1$, then $\sum_kC_k\ge\mathrm{OPT}(y)+1/m$. In every case $\sum_kC_k\ge\mathrm{OPT}(y)$.

*Proof.* If some $C_k=\infty$ the claim is trivial. For $i<j$, capacity gives $x_i(1)\le1-x_j(1)<1\le y_i$, so $C_i>1$. By Lemmas 4(a) and 5, $\Delta_{ij}\ge\min(x_j(1),\,y_j-y_i)\ge1/(mj)$. Summing over the $j$ values $i<j$ gives at least $1/m$, and the other terms are nonnegative. $\square$

**Lemma 7 (coincidence).** Fix a seed with $x^{y}_j(1)<p^*_j$ for all $j\ge1$, where $x^{y}$ is the run on true sizes $y$. Then the run on true sizes $p^*$ has $C_k\ge1$ for every $k$, so its cost is at least $m+1$.

*Proof.* For $t<1$ we have $x^y_0(t)\le t<1=\min(p^*_0,y_0)$. For $j\ge1$, $x^y_j(t)\le x^y_j(1)<p^*_j\le\min(p^*_j,y_j)$. Causality, applied with $q=y$, $p=p^*$ and $T=1$, shows that the runs coincide on $[0,1]$. So under $p^*$ no job reaches its size before time $1$. $\square$

**Proof of Theorem 4.** Let $m=\lfloor(4\varepsilon)^{-1/3}\rfloor$. Since $\varepsilon<1/256$, $(4\varepsilon)^{-1/3}>4$ and $m\ge4$. Also $m^3\le1/(4\varepsilon)$ and $m+1>(4\varepsilon)^{-1/3}$.

Let $E$ be the measurable event that some $j\ge1$ has $x^y_j(1)\ge p^*_j$. By Lemma 6, consistency and Lemma 4(c),
$$\tfrac1m\Pr(E)\le\mathbb E[\mathrm{ALG}(y,y)]-\mathrm{OPT}(y)\le\varepsilon\,\mathrm{OPT}(y)\le2\varepsilon m^2,$$
so $\Pr(E)\le2\varepsilon m^3\le1/2$. By Lemma 7, $\mathbb E[\mathrm{ALG}(y,p^*)]\ge(m+1)/2$.

Lemma 4(b) gives $\frac1{10}\varepsilon^{-1/3}\,\mathrm{OPT}(p^*)\le\frac3{10}\varepsilon^{-1/3}$. Let $a=\frac35\varepsilon^{-1/3}$. Then $a^3=\frac{27}{125\varepsilon}\le\frac1{4\varepsilon}$, so $a\le(4\varepsilon)^{-1/3}<m+1$ and $\frac3{10}\varepsilon^{-1/3}=a/2<(m+1)/2$. $\square$

Theorem 5 follows by applying Theorem 4 to the embedding `toGeneral`, which preserves expected costs (`expectedRateCost_eq_expectedCost`).

### 4.8 Proof of Theorem 6

The lower bound is Theorem 4. For the upper bound, embed the scheduler $A_\varepsilon$ of Theorem 1 into the general class.

- *Seed space.* Let $\Omega=\prod_{(n,y)}\Omega_{n,y}$ with the product of the uniform measures. An arbitrary product of probability measures exists.
- *Runs.* For positive $y$ and $p$, let the run be the work curves of the piecewise-constant schedule $A_\varepsilon(n,y,\omega_{n,y},p)$. For other inputs, use the zero schedule.
- *Capacity and measurability.* Capacity follows from $\sum_jr_j\le1$ on each piece. Work and cost depend on $\omega$ only through the finite coordinate $\omega_{n,y}$, so they are measurable.
- *Causality.* Suppose that under $q$ every job has work below $\min(p_k,q_k)$ on $[0,T)$. If some $p_k$ or $q_k$ is not positive and $T>0$, the hypothesis already fails at $t=0$. For $T=0$ both runs have zero work at $t=0$. Otherwise, for each $t<T$, no job has completed under $q$ by time $t$, and every job has work below its size in $p$. So `IsCausalAt` gives equal rates on $[0,t)$. Letting $t\uparrow T$ and integrating, the work curves agree on $[0,T]$.
- *Costs.* The expected cost under the product measure equals the uniform average over $\Omega_{n,y}$.

Hence the embedded scheduler is $(1+\varepsilon)$-consistent and $1000\,\varepsilon^{-1/3}$-robust. $\square$

### 4.9 Formalization

The Lean development `CubeRootScheduling` has about 8,200 lines.

- `Opt`: `optCost`, `optCost_eq_spt`, monotonicity and packing (Section 4.1).
- `Upper/Defs`: pieces, schedules, completion times, `IsCausalAt`, `CausalRandomizedScheduler` and `expectedCost`.
- `Upper/Alg`: Round-Robin, the plan executor `execPlan`, the scale quantities, `activeScales`, `tau`, the seed space `DyadicOmega`, `dyadicProbeScheduler`, and Lemmas 1–2.
- `Upper/Consistency`: Theorem 2.
- `Upper/Robustness`: Lemma 3 (`pre_mismatch_time_le_two_mul`), Step 1 (`avg_mul_regime1ActualDur_le`), `badScales`, Claims A–C and Theorem 3.
- `Upper/Main`: Theorem 1. It also contains `randomized_nonclairvoyant_scheduling_cube_root_tradeoff`, an existential form with witnesses $\varepsilon_0=1/8$, $\gamma=1/6$, $C=1000$ and robustness $C\varepsilon^{-1/2+\gamma}$. Its statement records only $\varepsilon_0>0$ and $\gamma>0$, not $\gamma\le1/2$, although the witnesses satisfy both.
- `Lower/GeneralDefs`, `Lower/LowerBound`, `Lower/Main`: the general classes, Lemmas 4–7 and Theorems 4–5.

## 5. Limitations and Open Questions

1. **Constants.** The constants $1/10$ and $1000$ differ by a factor of about $10^4$. The proof of Theorem 1 gives $850$. The exact randomized frontier remains open.
2. **Practical range.** The bound $1000\,\varepsilon^{-1/3}$ is below the $(3\varepsilon)^{-1/2}$ of $\mathrm{RT}_\rho$ [1] only for $\varepsilon$ below about $10^{-19}$. The improvement is in the exponent only.
3. **Small witnesses.** The lower-bound instance has about $(4\varepsilon)^{-1/3}$ jobs. It says nothing about guarantees restricted to large instances.
4. **Two formal classes.** The upper bound is formalized for finite uniform seeds and piecewise-constant schedules, and the lower bound for the general measurable class. Theorem 6 relies on the embedding argued in Section 4.8, which is not formalized.
5. **Model scope.** One machine, a common release time, an oblivious adversary and numerical size predictions. Release dates, weights, adaptive adversaries and predicted orders [8] are not covered. Whether randomization helps with a predicted order only is open [1].
6. **Technique.** The lower-bound argument, Markov's inequality plus causal indistinguishability, is classical. The new parts are the harmonic calibration of the instance and the dyadic probing design.
7. **Concurrent work.** The question is recent, and several groups work on it. Our search found no randomized lower bound or $\varepsilon^{-1/3}$ algorithm up to the publication date, but concurrent results are possible.

## 6. Provenance, Verification Summary, and References

### 6.1 Provenance and review

This discovery was developed through AI-assisted research and formalization (`review_status: internally-reviewed`). `T1`–`T5` are verified mechanically by Lean 4 (`v4.36.0` with Mathlib) with zero `sorry` and standard axioms only. The kernel checks and axiom audits were rerun for this publication. The upper bound and the lower bound were each reviewed by blinded internal referees from two model families. Each referee re-derived the argument and found no blocking defect. `T6` rests on the written argument of Section 4.8. No external human peer review or third-party reproduction has been performed.

### 6.2 Verification summary

| Claim ID | Kind | Evidence method | Paper anchor |
| :--- | :--- | :--- | :--- |
| `T1` | `theorem` | `lean-formalized` | `#t1` |
| `T2` | `theorem` | `lean-formalized` | `#t2` |
| `T3` | `theorem` | `lean-formalized` | `#t3` |
| `T4` | `theorem` | `lean-formalized` | `#t4` |
| `T5` | `theorem` | `lean-formalized` | `#t5` |
| `T6` | `theorem` | `analytical-proof` | `#t6` |

### 6.3 References

1. Z. Benomar and V. Perchet, *Pareto-optimal non-clairvoyant scheduling with predictions*, 2026, [arXiv:2610.32503](https://arxiv.org/abs/2610.32503).
2. S. Li, N. Christianson, and T. Li, *Near-optimal consistency–robustness bounds for non-clairvoyant scheduling*, 2026, [arXiv:2610.29037](https://arxiv.org/abs/2610.29037).
3. A. Wei and F. Zhang, *Optimal robustness-consistency trade-offs for learning-augmented online algorithms*, NeurIPS 2020, [arXiv:2010.11443](https://arxiv.org/abs/2010.11443).
4. M. Purohit, Z. Svitkina, and R. Kumar, *Improving online algorithms via ML predictions*, NeurIPS 2018.
5. Z. Benomar, R. Cosson, A. Lindermayr, and J. Schlöter, *Non-clairvoyant scheduling with progress bars*, NeurIPS 2025, [arXiv:2509.19662](https://arxiv.org/abs/2509.19662).
6. R. Motwani, S. Phillips, and E. Torng, *Nonclairvoyant scheduling*, Theoretical Computer Science 130(1):17–47, 1994.
7. W. E. Smith, *Various optimizers for single-stage production*, Naval Research Logistics Quarterly 3(1–2):59–66, 1956.
8. A. Lindermayr and N. Megow, *Permutation predictions for non-clairvoyant scheduling*, SPAA 2022, [arXiv:2202.10199](https://arxiv.org/abs/2202.10199).
