# Heterogeneous Online Bin Stretching Frontier: Uniform Upper Bound 77/40, Lower Bound ρ ≈ 1.415918 (m ≥ 3), and Equal-Pair Bound √2

## Abstract

We study deterministic, irrevocable online bin stretching (equivalently, semi-online nonpreemptive makespan minimization with a known feasible target on uniformly related machines) for an arbitrary finite list of known positive capacities $(s_0,\dots,s_{m-1})$. Relative to the published fixed-target factor $2$ of Aspnes, Azar, Fiat, Plotkin, and Waarts (1993), we establish three results, each formalized in pure-Std Lean 4.37.1. First (**T1**), an explicit one-bit priority rule guarantees per-bin load $L_i \le (77/40)s_i = 1.925\,s_i$ for every original bin label $i$ at every prefix of every integrally feasible positive job stream—and even under weaker fractional and finite price-test promises—improving the factor-$2$ benchmark by $3/40$. Second (**T2**), letting $\rho$ be the unique root of $6x^3+8x^2-17x-9=0$ on $[1,2]$ ($1.4159184612549 < \rho < 1.4159184612550$), we prove that the uniform deterministic stretch satisfies $R_m \ge \rho > \sqrt{2}$ for every $m \ge 3$ on a fixed positive capacity vector $C_n$, persisting even when exact job count $m+6$, exact total work $\sum C_n$, and $\mathrm{OPT}=1$ are revealed up front; a compact integer instance $(89,206,292)$ forces at least $413/292 > \sqrt{2}$. Third (**T3**), every equal-pair triple $(a,1,1)$ with $a>0$ admits a deterministic irrevocable online policy achieving stretch at most $\sqrt{2}$ at every prefix, separating equal-pair triples from general unequal triples. Finally (**N1**), we show that the T1 rule is tight at $77/40$ on $(40,41)$ and that the underlying local payment inequality hits an exact real proof-technique barrier at $R_\star = 3(1+\sqrt{17})/8 \approx 1.9211646$, distinct from global optimality. The optimal uniform ratio $R_m$ remains open within $[\rho, 77/40]$.

## 1. Problem, Prior Work, and Contribution

Given known positive machine speeds $v_0,\dots,v_{m-1} > 0$ and a known feasible makespan target $T > 0$, rescale capacities to $s_i = T v_i$. Positive jobs arrive one at a time and must be assigned immediately and irrevocably to one machine without preemption, migration, sorting, or knowledge of future arrivals. The input admits an integral offline packing with load at most $s_i$ on bin $i$. The goal is to minimize the worst-case deterministic stretch $R$ such that every online load satisfies $L_i \le R s_i$. Write $R_m$ for the infimum uniform deterministic stretch over all positive capacity vectors of length $m$, and $R^* = \sup_{m\ge 1} R_m$.

### Prior Work (Literature Search Cutoff: 2026-12-29)

1. **General related machines with a known feasible target.** Aspnes, Azar, Fiat, Plotkin, and Waarts [1, Lemma 3.2, Fig. 3] (STOC 1993 / JACM 1997) give the subroutine `Assign-R`, scanning machines in increasing speed order and accepting at load at most $2\Lambda$ for a feasible guess $\Lambda$, obtaining factor **$2$** uniformly across all machine counts $m$ and all speed ratios. Pruhs, Sgall, and Torng [2, §3.4] explicitly state factor $2$ for the matching nonpreemptive semi-online problem (and $1$ with preemption), along with the $4R$ deterministic doubling conversion for unknown optimum. Berman, Charikar, and Karpinski [3, §2.1] use a strict fit test at a fixed feasible guess, which yields no uniform gap below $2$ (on $n$ unit machines with capacity $n$, sending $n-1$ ones followed by $n$ jobs of size $n-1$ forces load $2-2/n$ under fixed index ties, with exact optimum $n$).

2. **Ordinary online related machines (unknown optimum).** Ebenlendr and Sgall [4, Thm. 2.2] give a deterministic lower bound $\approx 2.5649877$ using changing prefix optima; the supplied feasible target invalidates that argument here. Recent 2026 preprints without known targets include Chen and Xiao [5] (upper bound $\alpha = (2+t)e^t \approx 4.8572$, $t=(\sqrt{5}-1)/2$, and randomized lower bound approaching $e$), Karia and Stein [6] ($\alpha+\varepsilon$ and randomized lower bound $2.4521$), and Correia [7] (claiming a slightly smaller deterministic constant $P < \alpha$, pending independent review). Direct specialization of those rules to a known feasible target $1$ still hits the $2-2/n$ barrier on the construction above.

3. **Two and three related machines.** Epstein [8] defines unequal-capacity bin stretching explicitly and analyzes two machines, obtaining an upper curve peaking at $\sqrt{2}$ (at speed ratio $\sqrt{2}$) and lower bound $(1+\sqrt{3})/2$. Ng, Tan, He, and Cheng [9, §3.1] close the exact two-machine OPT supremum at $(1+\sqrt{3})/2$. Dósa, Fügenschuh, Tan, Tuza, and Węsek [10, 11] refine pointwise two-machine bounds under OPT and SUM. For three related machines with preemption and known total work (SUM), Ebenlendr and Sgall [12, §3.1] maximize their ratio at speed vector $(\sqrt{2},1,1)$ with value $(2+\sqrt{2})/3$; that model allows splitting and uses a smaller offline benchmark. A 2010 CNKI record (He Long-min) studies $Q_3$ with the largest job announced; only the indexed abstract was accessible.

4. **Identical bins.** In the identical-capacity model, Azar and Regev [13] give $13/8$, exact $4/3$ for $m=2$, and lower bound $4/3$ for all $m\ge 2$. Böhm, Sgall, van Stee, and Veselý [14] prove $3/2$ uniformly across $m\ge 2$. For $m=3$ identical bins, Böhm et al. [15] give an $11/8 = 1.375$ upper bound and Böhm and Simon [16] Coq-certify a $112/82 = 56/41 \approx 1.36585$ lower bound. Lhomme et al. [17] give $15/11$ for $6\le m\le 8$, and Böhm et al. [18] prove $139/93 \approx 1.4946$ for $m\ge 60000$. Identical-bin upper bounds do not transfer to arbitrary speeds, and the three-identical-bin $11/8$ bound lies strictly below our unequal-triple lower bound $\rho$.

5. **Methodological precedent.** Coq certification of bin-stretching lower bounds [16] and game-tree search [17] are established methods; our novelty claim rests on the resulting bounds and separation, not on formal certification or game search as techniques.

**Provisional priority statement.** To our knowledge (literature search cutoff **2026-12-29**), no prior published result establishes a deterministic uniform stretch strictly below $2$ for heterogeneous online bin stretching with unrestricted machine count and arbitrary positive capacities, a deterministic lower bound strictly above $\sqrt{2}$ for $m \ge 3$ in this model, or the $\sqrt{2}$ upper bound across the full $(a,1,1)$ family. Direct Google Scholar access returned HTTP 403 and automated DBLP endpoints returned challenges; indexed publisher pages, author repositories, arXiv, alphaXiv, OpenAlex, Semantic Scholar, Crossref, DataCite, and Zenodo were searched, with residual risk from unindexed theorems or unadvertised specializations.

## 2. Setup, Definitions, and Assumptions

Let $K$ be a linearly ordered field (`Lean.Grind.Field` with compatible linear order, ordered-ring laws, lawful strict order, and decidable comparisons). Every theorem holds over any such $K$, covering $\mathbb{Q}$ (instantiated via Std `Rat`) and $\mathbb{R}$ (with exact comparisons supplied). No discreteness, minimum granularity, bounded capacity ratio, distinctness of capacities, or bound on job count is assumed. Completeness is formalized explicitly via `HasSuprema K` (every nonempty bounded-above predicate has a least upper bound) only where $\rho$ or $\sqrt{2}$ is constructed existentially.

- **Integral feasibility (`Feasible cs js`).** There exists a list of bins pairing a permutation of `cs` with a partition (up to permutation, preserving multiplicities) of `js` into nonnegative job lists whose sums are each at most their bin's capacity. Strict positivity of all capacities and jobs is imposed at every outer theorem boundary.
- **Fractional relaxation (`Fractional cs js`).** Each capacity row $s$ carries nonnegative fractional multiplicities over supported sizes $0 \le x \le s$, conserving the count of every size across rows, with total fractional work at most $s$ and total fractional count of jobs **strictly exceeding** $4s/5$ at most $1$.
- **Finite price tests (`Dominates cs js`).** For cutoff $t \ge 0$, define $w_t(x) = 0$ if $x \le t$, $w_t(x) = t$ if $t < x \le 5t/4$, and $w_t(x) = x$ if $x > 5t/4$. `Dominates` requires $\sum_{x\in js} w_t(x) \le \sum_{s\in cs} w_t(s)$ for all $t \in \{0\} \cup \{s_i, 4s_i/5\}$ (at most $2m+1$ distinct tests). Integral feasibility strictly implies `Fractional`, which strictly implies `Dominates`.
- **Online policy and irrevocability.** For T1, `Window.init` sorts `(capacity, originalIndex)` stably by capacity; `Window.step` scans once per arrival, returning `some (i, nextState)` for a zero-based original index `i`. `Window.batch` emits `(job, optionIndex)` pairs satisfying `batch cs (l ++ r) = batch cs l ++ emit (run cs l) r`, proving strict online irrevocability. For T2 and T3, a deterministic policy is an arbitrary function from nonempty observed histories (and any announced public constants) to bin indices.

## 3. Main Results

<a id="t1"></a>
### T1. Uniform upper bound $R^* \le 77/40 = 1.925$

Set $R = 77/40$, $A = 4/5$, $G = 1/8$, and $H = R - 1 = 37/40 = A + G$. Start each bin with load $0$ and an unset Boolean bit. On arriving job $x$, consider only fitting bins with $L + x \le R s$ and minimize the priority key (breaking ties by smaller capacity, then smaller original index):
$$
k(s,x) = \begin{cases}
As & \text{if the bit is unset and } x \le As,\\
s & \text{otherwise.}
\end{cases}
$$
Add $x$ to the chosen bin; if the new load lies in the closed interval $[Gs, Hs]$, permanently set that bin's bit (a job that jumps from below $Gs$ to above $Hs$ leaves the bit unset).

Then for every finite list of positive capacities `cs` and every finite stream of positive jobs `js` satisfying `Feasible cs js` (or more generally `Fractional cs js` or `Dominates cs js`), every arrival is assigned to an in-range original label $i$, and every label satisfies $40 L_i \le 77 s_i$ at every prefix (`Window.streaming`, `Window.fractional`, `Window.finite_tests`). This lowers the published Aspnes et al. (1993) fixed-target factor $2$ by $3/40$. The nine generic polymorphic online functions (`init`, `select`, `step`, `run`, `dispatch`, `ledger`, `emit`, `batch`, `assigned`) have **empty** axiom dependencies; closed `Rat` wrappers depend on the three standard axioms via `Rat`'s field instance.

<a id="t2"></a>
### T2. Uniform lower bound $R_m \ge \rho \approx 1.41591846$ for all $m \ge 3$

Let $F(x) = 6x^3 + 8x^2 - 17x - 9$. Over any complete linearly ordered field (`HasSuprema K`), $F$ has a unique root $\rho \in [1,2]$ satisfying
$$
q = \frac{14159184612549}{10^{13}} < \rho < \frac{14159184612550}{10^{13}}, \qquad \rho - \sqrt{2} \approx 0.0017049.
$$
For every $n \ge 0$ (so $m = 3 + n \ge 3$), fix the positive capacity vector $C_n = (3\rho^2+\rho-7, 1, \rho, 0.1, \dots, 0.1)$ with $n$ copies of $0.1$.

1. **Ordinary promise (`Stretch.Trap.endpoint`).** For every deterministic irrevocable policy $P$, there exists an integrally feasible stream of at most $6$ positive jobs forcing $L_i \ge \rho C_{n,i}$ on some bin $i$.
2. **Announced count, total work, and OPT = 1 (`Corollaries.fixedAnnouncements`).** On the same fixed $C_n$, for every deterministic policy $P$ receiving $(C_n, m+6, \sum C_n, 1)$ in advance and every $t < \rho$, there exists a feasible stream of exactly $m+6$ positive jobs with total work $\sum C_n$ and exact offline optimum $\mathrm{OPT} = 1$ forcing $L_i > t C_{n,i}$ on some bin $i$.
3. **Compact integer instance (`Stretch.Trap.compact`).** On three machines of capacities $(89, 206, 292)$, every deterministic policy faces an integrally feasible stream of at most $6$ positive integer jobs forcing load at least $(126, 292, 413)$ on one bin, i.e. stretch at least $413/292 > \sqrt{2}$ ($413^2 - 2\cdot 292^2 = 41$).

Thus $R_m \ge \rho$ for every $m \ge 3$, even with exact job count, total work, and $\mathrm{OPT}=1$ disclosed.

<a id="t3"></a>
### T3. Equal-pair upper bound $(a, 1, 1) \le \sqrt{2}$ for all $a > 0$

Over any linearly ordered field with decidable comparisons containing $s > 0$ with $s^2 = 2$ (derived from `HasSuprema K` over complete fields), for every positive $a > 0$—both $0 < a \le 1$ (`Stretch.Frontier.Extra.New.equal_big`, including $a = 2/3$) and $a > 1$ via label exchange between bins $0$ and $2$ from $(1,1,a)$ (`Corollaries.equalPairCuts`)—there exists one deterministic irrevocable online policy for capacities $(a, 1, 1)$ achieving per-bin load at most $s \cdot c_i$ at every prefix of every integrally feasible finite list of positive jobs. Together with T2 (`Corollaries.pairAndFailure`), this sharply separates the equal-pair family $(a,1,1)$ from general unequal triples $(a,1,c)$ over every complete ordered field.

<a id="n1"></a>
### N1. Policy tightness and proof-technique barrier

1. **Rule tightness (`Window.Example.reaches`).** On capacities $(40, 41)$ with feasible jobs $(37, 40)$, job $37$ sets the bit on bin $0$ at its upper endpoint $Hs_0 = 37$, so job $40$ fits bin $0$ exactly and wins at its ordinary key, yielding trace $(0,0)$ and load $77 = (77/40)\cdot 40$. This establishes tightness for the T1 rule only.
2. **Local payment barrier (`Window.Limit.obstruction`, `Review.two_cases`, `Review.at_endpoint`).** Generalizing $(A, G)$ to $(a, g)$ with $a \ge 1/2$, $g > 0$, $g + a \le R - 1$, $R < 2$, and plateau $w_t(x) = t$ on $(t, t/a]$, the local deficit inequality fails for every positive margin whenever $R < 1/2 + \sqrt{2} \approx 1.9142136$ using the fixed window-bottom job $g$. Allowing the window-setting job to vary inside the window yields the exact real threshold
$$
R_\star = \frac{3(1+\sqrt{17})}{8} \approx 1.9211646096
$$
for this local inequality alone: no positive margin holds for $R < R_\star$ (`Review.two_cases`), while the full multiplier $h = R_\star$ succeeds at the equality point $v = (1+\sqrt{17})/8$, $R_\star = 3v$, $a = 2v-1/2$, $g = v-1/2$ (`Review.at_endpoint`). This characterizes the proof technique only and yields no lower bound on online bin stretching.

## 4. Proofs, Constructions, and Verification Evidence

### Proof overview for T1 (disjoint residual intervals)

Suppose a stream satisfying `Dominates` encounters a first refusal on job $p$. Let $r = Rs - L$ be each bin's residual just before $p$. Choose cutoff $t$ as the maximum of $0$, every capacity $s$ with $r \ge s$, and every unset capacity $As$ with $r \ge As$. Then $t < p$, and every earlier job routed at key strictly above $t$ exceeded $t$ (otherwise a witnessing bin would have been a cheaper fit). Write $W = \sum w_t(x)$ over a bin's assigned jobs and $\Delta = w_t(s) - W$ for its signed deficit:

- Bins with $s \le t$ cost $0$. Bins with $t < s \le 5t/4$ have $r < s$, hence $L > Hs$, forcing at least one job above $t$ (either post-bit or jumping the window).
- Unset bins with $s > 5t/4$ have $r < As$, hence $L > (R-A)s = 9s/8$. A fully priced jump job $x > As$ gives $W \ge AL + (1-A)x > 1.06s$; a discounted jump forces $s < 25t/16 < 2t$, where two charged jobs cover $s$ (or a singleton exceeds $s$).
- Every remaining positive-deficit bin has a last post-bit job $z$. Let $v \ge s/8$ and $q \ge \max(t, 4v/5)$ be the remaining mass and price. The target inequality $r \ge z + R\Delta$ is equivalent to $R(w_t(z)+q) \ge 2z+v$, which holds both when $w_t(z)=z$ (since $2q-v \ge 3s/40 > (2-R)(z+q)$) and when $w_t(z)=t$ (since $2z+v \le \frac{5}{4}(2t+q) \le \frac{15}{8}(t+q)$).

Ordering the positive-deficit bins in increasing `(capacity, label)` order, every earlier residual is strictly below every later post-bit job $z$ (earlier bins have key at most the ordinary key of $z$ and win ties). Thus the intervals $[z, r]$ are pairwise disjoint inside $(0, p)$, so $\sum \Delta < p/R = 40p/77 < 4p/5 \le w_t(p)$, contradicting `Dominates` at $t$.

### Proof overview for T2 (six-job adversary tree and padding)

For $(a, M, B)$ and thresholds $(h, B, C)$ with $d = B-M$, $e = M+B-C$, $f = 3d/2-e$, $g = e-d/2$, $a = 4d-3e$, $h = 3g$, and $k = d+f$, the first job is $f$. Internal nodes present $(X: a,\, XZ: k,\, Y: g,\, YX: e,\, YXZ: 2g,\, YZ: h,\, Z: h)$; any omitted $X$ branch immediately hits threshold $h$ and shares the feasible continuation of its $Y$ sibling. The 11 leaves each complete with 1 or 2 jobs (at most 6 total) packing integrally offline while every placement hits one threshold. Setting $M=1, B=b, C=b^2$ gives $a = 3b^2+b-7$ and $2(ba-h) = F(b) \le 0$. Exact signs give $F(q) < 0 < F(q+10^{-13})$, and two-sided secant bounds $17(y-x) \le F(y)-F(x) \le 87(y-x)$ on $[1,2]$ yield existence and uniqueness from `HasSuprema K`. Appending $n$ capacities of $0.1$ transfers the bound to every $m=3+n$ (using an extra bin forces stretch $\ge 2$). Given $t < \rho$, scaling by $D = 1+(\rho-t)/2$ and halving each offline slack into $1+6-r$ positive jobs completes every leaf to $m+6$ jobs with total work equal to total capacity ($\mathrm{OPT}=1$); rescaling back by $D^{-1}$ restores the original fixed $C_n$ (`Corollaries.fixedAnnouncements`).

### Proof overview for T3 (equal-pair cone)

Writing $s = \sqrt{2}$ and $U = (s-1)(a+1+c)$ for $0 < a \le 1 \le c$, `Main.lean` extends the base sufficient region with $c \le U$ and $(s \le c \land U \le 2a)$. For $c=1$, either $a+1 \le s$ (covered by the base low-sum region) or $a+1 > s$, giving $U > (s-1)(s+1) = 1 = c$ (`equal_big`). For $a > 1$, `Corollaries.equalPairCuts` invokes `wide_cone` on $(1,1,a)$, exchanges labels `right` and `fast` both offline and online, and extracts the prefix bound by permutation and deletion.

### Formal and exact-arithmetic verification

- **Lean 4.37.1 (`verification/lean/`):** 50 pure-Std modules (no Mathlib or external dependencies), built with `warningAsError = true`. `Audit.lean` verifies all 11 upper-bound modules (607 declarations, 411 theorem declarations, 0 `sorry`, 0 custom axioms, 9 axiom-free generic online functions). `LowerAudit.lean` verifies all 35 lower-bound and equal-pair modules (2,199 serialized entries / 2,192 distinct declarations, 0 `sorry`, 0 custom axioms, only `propext`, `Classical.choice`, `Quot.sound`). `Corollaries.lean` and `LocalCheck.lean` likewise pass with only the three standard axioms.
- **Differential verifier (`verification/scripts/check.py`):** Python standard-library exact rational implementation compared against the compiled Lean `Driver.lean` over 8,268 streams (73,843 decisions, 1,410 marked promised), checking all separating inequalities on refusals, the two strict-relaxation examples, and a detuned `19/10` fractional control (refusing job 877 on 579 bins while `77/40` accepts it).
- **Exact minimax verifier (`verification/scripts/certificate.py`, `witness.json`):** Reconstructs all 11 streams independently in exact rational arithmetic, checks all offline packings and omitted $X$ branches, and solves the full prefix minimax game directly. Yields exact values $413/292$ (integer instance) and $q = 14159184612549/10^{13}$ (rational instance), and exact values divided by $1+10^{-14}$ for the 9-job full-volume completed games.

## 5. Limitations and Open Questions

- **Global optimality remains open.** The gap $R_m \in [\rho, 77/40]$ ($\approx [1.415918, 1.925]$) remains wide for every $m \ge 3$. Neither rule tightness at $77/40$ nor the proof-technique barrier $R_\star = 3(1+\sqrt{17})/8 \approx 1.9211646$ implies any lower bound on optimal online policies; the $1.90$ integral question remains open.
- **Model boundaries.** Theorems assume exact ordered-field arithmetic and comparisons (no floating-point error analysis or arbitrary computable real comparison claim), finite positive job streams, no release times, no preemption or migration, and related-machine scaling ($p_{ij} = x_j/v_i$). Randomized expected stretch against oblivious adversaries is not addressed; strict failure at exact threshold $t = \rho$ with announcements is not proved (only $t < \rho$).
- **Priority residual uncertainty.** Literature coverage reflects public records available through **2026-12-29**; direct Google Scholar and automated DBLP queries were blocked, and one 2010 CNKI record was inspected only at abstract level.
- **Technological and economic status.** No empirical workload frequency, latency, utilization, hardware, or cost outcome was measured. The worst-case ceiling improvement is $3T/40$ relative to factor $2$ for a certified feasible target $T$.

## References

1. J. Aspnes, Y. Azar, A. Fiat, S. Plotkin, and O. Waarts, *On-line routing of virtual circuits with applications to load balancing and machine scheduling*, STOC 1993 / JACM 44 (1997), Lemma 3.2 and Fig. 3.
2. K. Pruhs, J. Sgall, and E. Torng, *Online scheduling*, in Handbook of Scheduling (2004), §3.4, pp. 31–32.
3. P. Berman, M. Charikar, and M. Karpinski, *On-line load balancing for related machines*, J. Algorithms 35 (2000), 108–121, §2.1.
4. T. Ebenlendr and J. Sgall, *A lower bound for deterministic online scheduling on uniformly related machines*, Thm. 2.2.
5. T. Chen and J. Xiao, *Improved bounds for online makespan minimization on related machines*, arXiv:2611.38415 (Nov 2026).
6. N. Karia and C. Stein, *Better bounds for online makespan minimization on related machines*, arXiv:2612.17199 (Dec 2026).
7. T. Correia, *Related machines online makespan barriers*, Zenodo, doi:10.5281/zenodo.25282992 (Dec 2026).
8. L. Epstein, *Bin stretching revisited*, Acta Informatica 39 (2003), 97–117.
9. C. T. Ng, Z. Tan, Y. He, and T. C. E. Cheng, *Two semi-online scheduling problems on two uniform machines*, Theor. Comput. Sci. 410 (2009), 776–792, §3.1.
10. G. Dósa, A. Fügenschuh, Z. Tan, Z. Tuza, and K. Węsek, *Semi-online scheduling on two uniform machines with known optimum — upper bounds*, CEJOR 26 (2018).
11. G. Dósa, A. Fügenschuh, Z. Tan, Z. Tuza, and K. Węsek, *Semi-online scheduling on two uniform machines with known optimum — lower bounds*, CEJOR 27 (2019).
12. T. Ebenlendr and J. Sgall, *Optimal and online preemptive scheduling on uniformly related machines*, STACS 2009, LIPIcs 3, §3.1.
13. Y. Azar and O. Regev, *On-line bin-stretching*, Theor. Comput. Sci. 268 (2001), 17–41.
14. M. Böhm, J. Sgall, R. van Stee, and P. Veselý, *A two-phase algorithm for bin stretching with stretching factor 1.5*, J. Comb. Optim. 34 (2017), 810–828.
15. M. Böhm, J. Sgall, R. van Stee, and P. Veselý, *Online bin stretching with three bins*, arXiv:1404.5569 (2014).
16. M. Böhm and B. Simon, *Discovering and certifying lower bounds for the online bin stretching problem*, arXiv:2001.01125 (2020).
17. M. Lhomme, O. G. C., et al., *Game-tree search for online bin stretching lower bounds*, arXiv:2207.04931 (2022).
18. M. Böhm, M. Lieskovský, C. Schmitt, J. Sgall, and R. van Stee, *Improved online load balancing with known makespan*, APPROX/RANDOM 2024, LIPIcs 317, 10:1–10:18.
