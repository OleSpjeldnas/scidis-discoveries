# Near-linear queue scaling for input-queued switches at arbitrary admissible rates

## Abstract

An input-queued switch must schedule packets across competing inputs and outputs. We bound the optimal stationary mean total backlog by $C n(1+\ln(2n))^3/(1-\rho)$ for independent Bernoulli arrivals at any admissible positive load. Splitting the traffic at sparse cuts lets each class use its own batching scale. The cost of waiting for longer blocks is offset by the smaller total rate in those classes. Lean verifies the upper bound and its consequence for every exponent above one.

## 1. Problem, Prior Work, and Contribution

Shah, Tsitsiklis and Zhong [1, equation (2)] ask how small a power of switch size suffices if dependence on spare capacity must remain reciprocal. Their discussion contrasts a quadratic size bound for MaxWeight with batching estimates that deteriorate faster as capacity fills.

Ameen and Wang [2] obtain load exponents approaching one under uniform traffic in a large-system regime. An unrefereed candidate [3] also studies uniform traffic. The hierarchy of blocks, terminal queue and vanishing-discount argument develop ideas from these works. We prove the needed steps here. The contribution for heterogeneous rates is to group pairs by cut strength, secure feasible packet counts across all cuts within each group, then share the capacity of each port across groups.

## 2. Setup, Definitions, and Assumptions

There are $n\ge 1$ inputs and $n$ outputs. Each slot uses a zero-one matrix $s$ with row and column sums at most one. Given the current queue matrix $x$, the next state is $(x-s)^++a$ entrywise. Arrivals $a_{ij}$ are independent Bernoulli variables across pairs and slots with fixed means $\lambda_{ij}\in[0,1]$. Write $\rho$ for the largest row or column sum of $\lambda$ and assume $0<\rho<1$.

A stationary rule maps the queue matrix to a schedule. Starting empty, assign infinite cost if the expected first return time to zero is infinite. Otherwise divide expected visits to each state before return, including time zero, by the expected cycle length. The cost is the mean sum of entries under this stationary law. Let $Q^*$ be the infimum over these rules.

## 3. Main Results

<a id="t1"></a>

### T1. Uniform upper bound

An absolute $C>0$ works simultaneously for all sizes and rates above,
$$
Q^*(n,\lambda)\le C n(1+\ln(2n))^3/(1-\rho).
$$

<a id="t2"></a>

### T2. Power bounds

For every $\delta>0$ there exists $c(\delta)>0$ with
$$
Q^*(n,\lambda)\le c(\delta)n^{1+\delta}/(1-\rho)
$$
throughout the same domain.

<a id="c1"></a>

### C1. Infimum exponent

The infimum of powers $b$ admitting a uniform bound $c n^b/(1-\rho)$ is one. This conclusion uses the external lower bound in [1, equation (8)].

## 4. Method, Construction, and Evidence

The numbered steps below are local to this proof. Steps 1 through 5 prove T1. We use plain-text formulas with subscripts for the detailed estimates.

We write `N = 2n`, for the number of ports. A *weighted graph* `Q` is a nonnegative `n x n` matrix, seen as a
bipartite graph on the ports. `Q(X,Y) = Sum_{u in X,v in Y} Q_uv`. `q_v` is the row/column sum at port `v`. `w(Q)` the sum of all entries.
For a port set `S = X union W` (`X` inputs, `W` outputs) inside a port set `C = In union Out` we write complements inside `C`. The cut is
`beta(S) = Q(X, W^c) + Q(X^c, W)`. `Lambda = 1 + ln N`, `eps = min(1-rho, 1/2)`. `K = 5000`, `A = 4*10^4*K`, `eta = 2 sqrt(K/A) = 1/100`.

### 1. Tools

**1.1 Cut decomposition.** *Let `Q` be a weighted graph and `theta > 0`. There is a partition of the ports such that inside each part `C`
every `empty != S proper-subset C` has internal cut `>= theta`, and the total weight of entries joining different parts is `<= theta(N-1)`.*
Start with one part. While a part `C` has a proper nonempty `S` with internal cut `< theta`, split `C` into `S`, `C\S`. Each split raises the
number of parts by one and turns weight `< theta` into weight between parts. At most `N-1` splits occur.

**1.2 Number of cuts.** *If all proper nonempty `S subset C`, `|C| = M <= N`, have cut `>= kappa > 0`, then for each integer `r >= 2` the number of `S subset C` with
cut `<= r kappa/2` is at most `(2N)^r <= e^{r Lambda}`.* Induct on `M`, allowing multigraphs on `C` (non-bipartite weights, no loops). Claim: at most
`2^r binom(max(M,r), r)`. For `M <= r` the count is `<= 2^M`. For `M > r`: the singletons give total weight `Z >= M kappa/2`. Contracting the pair `e` keeps
minimum cut `>= kappa` on `M-1` vertices, and the sets not separating `e` correspond to sets of the contraction. Let `Family` be the family counted. Then
`Sum_e Q_e #{S in Family : S does not separate e} = Sum_{S in Family}(Z - cut(S)) >= |Family| (Z - r kappa/2)`, so `|Family| <= max_e(count of contraction)/(1 - r kappa/(2Z)) <= 2^r binom(M-1,r)/(1-r/M) = 2^r binom(M,r)`. (Karger.)

**1.3 Cut concentration.** *Let a partition as in 1.1 with threshold `kappa` be given, let `Q` be the weight inside parts, entries `<= 1`. Let `0 <= ell <= t` be integers and `G` the sum of `ell`
independent matrices with independent Bernoulli(`Q_uv`) entries. Let `H >= Lambda`, `0 < Delta <= t`, `Delta^2 >= K t H/kappa`. With probability `>= 1 - e^{-12H}`, for every part
`C` and all `X, W subset C`: `|G(X,W^c) - ell Q(X,W^c)| <= Delta beta(X union W)/10`.*
If `X union W` is `empty` or `C` then `X x W^c` is empty and both sides vanish. Otherwise `beta >= kappa`. `G(X,W^c)` is a sum of independent indicators of variance at most
`t beta`. Bernstein with `y = Delta beta/10 <= t beta/10` bounds the failure for one set by `2 exp(-y^2/(2(t beta+y/3))) <= 2 exp(-Delta^2 beta/(207 t)) <= 2 exp(-(K/207) H beta/kappa) <= 2exp(-24H beta/kappa)`.
For integers `k >= 1` at most `e^{(2k+2) Lambda} <= e^{4kH}` sets of `C` have `k kappa <= beta < (k+1) kappa` (1.2 with `r = 2k+2`). There are at most `N <= e^H` parts, so the total is at most
`e^H Sum_{k>=1} 2 e^{-20kH} <= e^{-12H}`.

**1.4 Exact degrees.** *Let `C = In union Out`, `G` a nonnegative integer matrix on `In x Out`, `f : C -> Z_{>=0}` with `f(In) = f(Out)`. If
`f(X) - f(W) <= G(X, W^c)` for all `X, W`, there is an integer `0 <= x <= G` with degree exactly `f(v)` at every `v`.* Integral max-flow min-cut
(source -> u with capacity `f(u)`, `u -> v` with capacity `G_uv`, `v -> ` sink with capacity `f(v)`): the cut with source side `X union W` has capacity
`f(X^c) + G(X,W^c) + f(W) >= f(In)`.

**1.5 König.** *A bipartite multigraph with all degrees `<= d` is a union of `d` matchings. Its edges can be split in two halves with all degrees `<= ceil(deg/2)`.* The first is
König's theorem. For the second, pair up the edges at each port (one edge may stay single), split each port into its pairs, and 2-colour the resulting bipartite graph of maximum degree `<= 2`.

### 2. Classes

Put `theta_i = 2^{-i}` and let `I >= 1` be least with `2^I >= 2n`. `I <= log_2(2n)+1 <= 2 Lambda`. Set `R_0 = lambda`. For `i = 1..I` apply 1.1 to `R_{i-1}` with threshold `theta_i`. `Q_i` is the
part of `R_{i-1}` inside parts, `R_i` the rest. So every pair `(u,v)` belongs entirely to one `Q_i` or to `R := R_I`, and `lambda = Sum Q_i + R`. With `w_i = w(Q_i)`:
`w_1 <= n = 2 theta_1 n`, and for `i >= 2`, `w_i <= w(R_{i-1}) <= 2^{-(i-1)}*2n`. So `w_i <= 4 theta_i n` always, and `w(R) <= 2^{-I}*2n <= 1`.
Write `q^i_v`, `r_v` for the degrees of `Q_i`, `R`. `Sum_i q^i_v + r_v <= rho <= 1-eps`. If `v` is in a part of `Q_i` with one element then `q^i_v = 0`. Otherwise `q^i_v >= theta_i`.

*Time.* Frame length `tau = ceil((I+3)/eps)`. So `tau >= 8` and `tau <= 8 Lambda/eps`. All blocks below have length `2^k tau` and are aligned (start at multiples of their length). In every frame, `I` slots are kept for terminal queues, one per class (the last `I` slots). The first `tau-I` slots are *batch slots*.

### 3. One class

Fix `i`, write `Q, kappa = theta_i, q_v, w`. Let `m` be least with `2^m >= tau` (so `m >= 3`, `2^{m-1} < tau`), `B` the least power of two `>= A Lambda/kappa`, `B < 2A Lambda/kappa`.
`t_j = 2^j B tau` for `0 <= j <= m`, `t = t_m`, `S = t/tau = 2^m B` (the number of terminal slots of this class in a block of length `t`). For `0 <= j < m`:
`H_j = Lambda + m - j`, `Delta_j = ceil(sqrt(K t_j H_j/kappa))`.

**3.1 Sizes.** Let `x_j = sqrt(K t_j H_j/kappa) >= 1`, so `x_j <= Delta_j <= 2x_j`. `l = m-j >= 1`.
(a) `Delta_{j-1} <= Delta_j`, since `H_{j-1} = H_j + 1 <= 2H_j`.
(b) `Delta_j <= eta S sqrt((1+l)2^{-l})`: `x_j^2/S^2 = K tau H_j 2^{j-2m}/(kappa B) <= K 2^{-l} H_j/(kappa B) <= (K/A) 2^{-l}(1+l)`. Also `Sum_{l>=1} sqrt((1+l)2^{-l}) <= 6`.
(c) `Delta_j/2^j <= eta t_0 2^{-j/2}`: `Delta_j/(2^j t_0) <= 2 sqrt(K H_j 2^{-j}/(kappa B tau)) <= eta sqrt((1+m)/tau) 2^{-j/2}` and `1+m <= 2+log_2 tau <= tau`. So `Delta_j <= eta t_j`.
(d) `Delta_j >= 2^j`: `x_j^2 >= K 2^j tau >= 4^j` since `2^j <= 2^{m-1} < tau`.
(e) `t_0 = B tau <= S`.
(f) for `j < i' < m`: `Delta_{i'} 2^{j-i'} <= 2 Delta_j 2^{-(i'-j)/2}`, since `H_{i'} <= H_j`.

**3.2 Marks.** For `1 <= j < m` let `c_j = ceil(2 Delta_j/2^j) <= 3 Delta_j/2^j`. In every block of length `t_0` (*0-block*) mark `c_j` slots by `j`, in a fixed position. The other slots get mark 0. Possible: `Sum c_j <= 3 eta t_0 Sum_{j>=1}2^{-j/2} <= t_0/2`.
Let `a_j` be the number of slots with mark `<= j` in a `j`-block (block of length `t_j`), `u_j` with mark exactly `j`. Then `u_0 = a_0 >= t_0/2 >= 2 Delta_0`. For `j >= 1`: `2 Delta_j <= u_j = 2^j c_j <= 3 Delta_j`, `a_j = 2a_{j-1}+u_j`.
`a_{m-1} = t_{m-1}`. `a_j >= t_j/2 >= Delta_j`. And `t_j - a_j = Sum_{i'>j} 2^j c_{i'} <= 3 Sum_{i'>j}Delta_{i'}2^{j-i'} <= 6 Delta_j Sum_{s>=1}2^{-s/2} <= 15 Delta_j`.
A packet inherits the mark of its arrival slot.

**3.3 Target degrees.** By 1.3 (with `ell = a_j - Delta_j`, `t = t_j`, `Delta_j`, `H_j`. Positive probability) choose once and for all an integer matrix `N_j`, supported inside parts, with
`|N_j(X,W^c) - (a_j-Delta_j)Q(X,W^c)| <= Delta_j beta/10` for all `C, X, W`. Let `F_j(v)` be the degree of `N_j` at `v`, `F_{-1} = 0`, `f_j = F_j - 2F_{j-1}`. With `X union W = {v}` or its complement: `|F_j(v) - (a_j-Delta_j)q_v| <= Delta_j q_v/10`.
Hence `f_j(v) >= (u_j - 1.1 Delta_j)q_v >= 0`. `f_0(v) <= t_0 q_v`. And for `j >= 1`, `f_j(v) <= (u_j - 0.9 Delta_j + 2.2 Delta_{j-1})q_v <= 5 Delta_j q_v`. Always `f_j(v) <= S q_v`. In every part `f_j(In) = f_j(Out)`.

**3.4 Selection.** Within a `t`-block consider its `j`-blocks, `0 <= j < m`. At the end of a `j`-block, in increasing order of `j` when ends coincide: let `G` be the packets of this `j`-block with mark `<= j` not yet selected.
If all selections of lower levels inside this block succeeded and there is an integer `0 <= x <= G` with degrees exactly `f_j`, select such an `x` (fixed rule). The selection *succeeds*. Otherwise select nothing: it *fails*.
The outcome is a function of the arrivals of that `j`-block.

**Lemma 3.5.** `P(the level-j selection of a j-block fails) <= 3e^{-12H_j}`.
*Proof.* Let `E` be the packets of the block with mark `<= j` and `U` those with mark `< j`. These are sums over `a_j` and `a_j-u_j` slots. By 1.3, off an event of probability `2e^{-12H_j}`, for all `C, X, W`:
`|E(X,W^c) - a_jQ(X,W^c)| <= Delta_j beta/10`, `|U(X^c,W) - (a_j-u_j)Q(X^c,W)| <= Delta_j beta/10`. Assume this, and that lower levels succeeded. Let `T subset U` be the packets selected at lower levels. The degree of `T` at `v` is
`Sum_{j'<j}2^{j-j'}f_{j'}(v) = 2F_{j-1}(v)`. Put `p = Q(X^c,W)`, `d = q(X) - q(W)`. Then `Q(X,W^c) = d+p >= 0`, `beta = d+2p`. Counting edges of `T`, `T(X,W^c) = 2F_{j-1}(X) - 2F_{j-1}(W) + T(X^c,W) <= 2F_{j-1}(X) - 2F_{j-1}(W) + U(X^c,W)`. So
`G(X,W^c) = E(X,W^c) - T(X,W^c) >= a_j(d+p) - (a_j-u_j)p - 2F_{j-1}(X) + 2F_{j-1}(W) - Delta_j beta/5 = a_jd + u_jp - 2F_{j-1}(X)+2F_{j-1}(W) - Delta_j beta/5`.
Also `F_j(X) - F_j(W) = N_j(X,W^c) - N_j(X^c,W) <= (a_j-Delta_j)d + Delta_j beta/5`. Therefore
`G(X,W^c) - (f_j(X)-f_j(W)) >= Delta_jd + u_jp - (2/5) Delta_j(d+2p) = (3/5) Delta_jd + (u_j - (4/5) Delta_j)p`.
If `d >= 0` this is `>= 0`. If `d < 0`, then `|d| <= p` and it is `>= (u_j - (7/5) Delta_j)p >= 0`, as `u_j >= 2 Delta_j`. By 1.4, applied in each part, the selection succeeds.
A failure therefore implies the exceptional event for some block of level `j' <= j` inside the block, so its probability is at most `Sum_{j'<=j}2^{j-j'}*2e^{-12(H_j+j-j')} <= 3e^{-12H_j}`.

**3.6 Leftovers.** At the end of a `t`-block all its unselected packets join the terminal queue of the class. Let `R_v` be their number at `v`, `Z_v` the number of arrivals of the class at `v` in the block, `Theta_v = Sum f_j(v)` over the failed selections in the block.
Since `Sum_j 2^{m-j}f_j(v) = 2F_{m-1}(v)`, `R_v = (Z_v - tq_v) + (tq_v - 2F_{m-1}(v)) + Theta_v`. Here `0 <= tq_v - 2F_{m-1}(v) <= 2.2 Delta_{m-1}q_v <= 0.022 S q_v`. Next `||Z_v - tq_v||_2 <= sqrt(tq_v) <= sqrt(t/kappa)q_v <= 0.001 S q_v`
because `t/kappa = S tau/kappa <= S^2/(B kappa) <= S^2/A`. And `||Theta_v||_2 <= Sum_{l>=1}2^l S q_v sqrt3 e^{-6(Lambda+l)} <= 0.001 S q_v`. Hence **`||R_v||_2 <= S q_v/32`** and `E Theta_v <= 0.001 S q_v`.
The batches `(R_v)_v` of successive `t`-blocks are independent.

**3.7 Terminal queue.** In each terminal slot of the class serve a maximal matching of its current terminal queue (fixed rule). There are `S` such slots per `t`-block. Let `V = Sum_v z_v^2`, `z_v` the terminal degrees. A step that finds `q_c` packets and serves `M` of them
changes `V` by `Sum_{v matched}(1-2z_v) <= 2M - 2q_c`, since every packet has a matched endpoint. Let `q'` be the queue at the end of a `t`-block before the new batch joins. During the block the queue does not grow, so `V` changes by at most `2*(served) - 2S q'`. The new batch is independent of the state before it and changes the conditional mean of `V` by at most
`2 Sum_v z'_v E R_v + Sum_v E R_v^2 <= 2(S/32)(2q') + (S^2/1024) Sum_v q_v^2 <= Sq'/8 + S^2 w/512`. (`q_v <= 1`, `Sum_v q_v = 2w`.) Services up to any time number at most the arrivals to the queue, whose mean is `<= Sw/32` per block. Summing over blocks from the empty state,
`(15/8)S Sum E q' <= (#blocks)(S^2 w/512 + Sw/16)`, so the average of `E q'` over the first blocks is `<= S w`. At any time the terminal queue is at most the previous `q'` plus the last batch: time average `<= 2Sw`.

**3.8 Packets of the class not in the terminal queue.** In Step 4 the packets selected at the end of a `j`-block are all transmitted during the next `j`-block. So at any time, for each `j`, at most one level-`j` selection is waiting. Together at most `Sum_j f_j(In) <= Sw(1 + 5 eta*6) <= 2Sw` packets.
Not yet selected packets of the current `t`-block: split its elapsed part into complete aligned blocks, at most one `j`-block for each `j < m`, and an incomplete 0-block. The incomplete block has mean at most `t_0w <= Sw`. A complete `j`-block has, in the mean, at most
`Sum_{v in In}(t_jq_v - F_j(v)) + (mean of f over failures)` unselected packets and `t_jq_v - F_j(v) <= (t_j - a_j + 1.1 Delta_j)q_v <= 17 Delta_jq_v`. The sum over `j` is at most `17 eta*6*Sw + 0.001Sw <= 1.1Sw`. In total `<= 3Sw`.

So one class has long-run mean backlog at most `7Sw`. As `S < 2 tau B < 4A Lambda tau/kappa` and `w <= 4 kappa n`, this is at most `112 A Lambda tau n`.

### 4. The common schedule

**4.1 The residual `R`.** Let `h` be least with `2^h >= n`, `T = 2^h tau`, and for `R_uv > 0` let `c_uv = ceil(T R_uv + 2^h/n)` (else 0). The degree of `c` at `v` is at most `T r_v + 2^h + n <= T r_v + 2*2^h`. In every `T`-block except the first, `c_uv` batch slots are reserved for the residual packets of `(u,v)`
present at the start of that `T`-block. If `y_k` is the number of these left at the end of the `k`-th block, `y_{k+1} = (y_k + A - c)^+`, where `A` is Binomial(`T`,`R_uv`) independent of `y_k`. Write `g = c - T R_uv >= 2^h/n` and `y_{k+1} = y_k + A - c + J_k`, `J_k >= 0`, `J_ky_{k+1} = 0`. So `y_{k+1}^2 + J_k^2 = (y_k+A-c)^2` and
`E y_{k+1}^2 + E J_k^2 = E y_k^2 - 2gE y_k + Var A + g^2`. Averaging over `k` blocks from `y = 0`: the average of `E J` is at least `g`, so by Jensen the average of `E J^2` is at least `g^2`. Hence the average of `E y` is at most `Var A/(2g) <= T R_uv n/(2*2^h) = n tau R_uv/2`.
At any time the residual packets of `(u,v)` are at most `y` plus the arrivals of the current and the previous `T`-block. Summing (`w(R) <= 1`, `2^h < 2n`): long-run mean at most `n tau/2 + 2T <= 5n tau`.

**4.2 Distributing batches.** We have finitely many *streams* `J`: each level `(i,j)` with scale `k = h_i + j` (`B_i = 2^{h_i}`) and degree bound `g_J(v) = f^i_j(v)`, and the residual with scale `h` and `g_J(v) = T r_v + 2*2^h`. For a block `b >= 0` of length `2^{k}tau`, `Y_J(b)` is the matrix to be transmitted during block `b`: the selection made from
block `b-1`, or `c`. It is `0` for `b = 0`. It is a function of the arrivals before block `b` and has degrees `<= g_J`. Let `k*` be the largest scale. For every scale `k <= k*` define for a block `b` of length `2^k tau`
`M_{k}(b) = Half_{b mod 2}(M_{k+1}(floor(b/2))) + Sum_{J: scale k}Y_J(b)`, `M_{k*+1} = 0`,
where `M = Half_0(M)+Half_1(M)` is the splitting of 1.5 (fixed rule). By induction `M_k(b)` depends only on the arrivals before block `b`. Everything in `Y_J(b)` is distributed over the frames of block `b`. And the largest degree at `v` satisfies `D_k(v) <= D_{k+1}(v)/2 + 1/2 + Sum_{J: scale k}g_J(v)`. Hence
`D_0(v) <= 1 + Sum_J g_J(v)2^{-k_J}`. For class `i`, `Sum_{j<m}f_j(v)2^{-(h_i+j)} = tau Sum_j(F_j-2F_{j-1})(v)/t_j = tau F_{m-1}(v)/t_{m-1} <= tau q^i_v`, by telescoping and 3.3 (`a_{m-1} = t_{m-1}`). The residual gives `tau r_v + 2`. So `D_0(v) <= 3 + tau(1-eps) <= tau - I`.
By 1.5 the multigraph `M_0(b)` is a union of `tau-I` matchings. Use them in the batch slots of frame `b`. Every packet concerned arrived before the frame.

**4.3 The causal policy.** In each slot offer the matching just defined (batch slot) or the maximal matching of the terminal queue of the relevant class (terminal slot). It is a function of past arrivals. The number of packets of `(u,v)` in the switch never exceeds the number in the bookkeeping above: both receive the same arrivals, and whenever the bookkeeping removes a packet of `(u,v)`
(at most one per slot), the pair `(u,v)` is offered service. So by 3.7, 3.8, 4.1 the policy has, from the empty state,
`limsup_T (1/T) Sum_{t<T}E|Q(t)| <= I*112A Lambda tau n + 5n tau <= 2000 A Lambda^3 n/eps <= 4000 A Lambda^3 n/(1-rho)`, using `I <= 2 Lambda`, `tau <= 8 Lambda/eps`, `eps >= (1-rho)/2`. Averages over whole blocks bound averages up to any time, since the horizon can be rounded up to a multiple of the largest block.

### 5. A stationary policy of the queue matrix

**Proposition 5.1.** *Fix `n, lambda`. If a causal policy has `limsup_T T^{-1}Sum_{t<T}E|Q(t)| <= b < infinity` from `Q(0)=0`, then there is a stationary policy `pi` for which the chain from the zero matrix is positive recurrent and its stationary mean of `|Q|` is `<= b`.*
*Proof.* A causal policy is a history-dependent policy of the Markov decision process with countable state space `Z_{>=0}^{n x n}`, finite action set `S`, cost `|Q|`. *Discounted problem.* For `alpha in (0,1)` let `V_alpha^{(0)} = 0`, `V_alpha^{(k+1)}(x) = |x| + alpha min_sigma E V_alpha^{(k)}((x-sigma)^+ + a)`. These increase in `k`, and are nondecreasing in each coordinate of `x`
(induction, common `sigma`, `a`). They are bounded by `Sum_t alpha^t(|x| + n^2 t) < infinity`, so they increase to a finite `V_alpha` which satisfies `V_alpha(x) = |x| + alpha min_sigma E V_alpha((x-sigma)^+ + a)` (finitely many actions, monotone convergence). `V_alpha^{(k)}(x)` is a lower bound for the `k`-step discounted cost of every history-dependent policy, by backward induction. Hence `V_alpha(0) <= E Sum_t alpha^t|Q(t)|` for the given policy.
Let `pi_alpha(x)` attain the minimum. By monotonicity, at `x != 0` a `sigma` serving no packet may be replaced by one serving a packet. Do so. Iterating the equation, `Sum_{t<k}alpha^tE|Q(t)| <= V_alpha(0)` under `pi_alpha`.
*Occupation laws.* Let `nu_alpha = (1-alpha) Sum_t alpha^t Law_{pi_alpha}(Q(t))` from 0. For nonnegative `(c_t)`, `(1-alpha) Sum alpha^tc_t = Sum_T(1-alpha)^2(T+1) alpha^T*(1/(T+1)) Sum_{t<=T}c_t`, a weighted mean of Cesàro means whose weights leave every finite set as `alpha up to 1`. So `limsup_{alpha up to 1}nu_alpha(|Q|) <= limsup(1-alpha)V_alpha(0) <= b`.
*Limit.* `{|Q| <= c}` is finite, so by Markov's inequality `(nu_alpha)` is tight. By a diagonal argument choose `alpha_k up to 1` with `pi_{alpha_k}(x)` eventually constant, `= pi(x)`, for each `x`, and `nu_{alpha_k}(x) -> nu(x)` for each `x`. By tightness `nu` is a probability and convergence is in `ell^1`. From `nu_alpha = (1-alpha) delta_0 + alpha nu_alpha P_{pi_alpha}`:
for each `y`, on a finite set of `x` the terms `nu_{alpha_k}(x)P_{pi_{alpha_k}}(x,y)` converge to `nu(x)P_pi(x,y)`, the rest is uniformly small. So `nu = nu P_pi`, and `nu(|Q|) <= b` by Fatou.
*Recurrence.* `pi` serves a packet at every nonzero state. No arrivals occur in a slot with probability `Prod(1-lambda_uv)`. If this is positive, the zero matrix is reached from every state with positive probability. Since `nu` is an invariant probability, its mass is on positive recurrent states. From any of these 0 is reached, so 0 is in the same closed class, 0 is positive recurrent, `nu` lives on the class of 0 and is the stationary law of the chain from 0.
Here `lambda_uv <= rho < 1`, so the product is positive.

Steps 4 and 5 prove T1 with `C = 4000A`.

### Proof modules

| Proof step | Lean |
|---|---|
| 1.1, 2 | `Classes.lean` |
| 1.2 | `CutCount.lean` |
| 1.3 | `Concentration.lean` |
| 1.4 / 1.5 | `Flow.lean` / `Koenig.lean`, `Dyadic.lean` |
| 3.1–3.2, 3.3 | `Levels.lean`, `Targets.lean` |
| 3.4, Lemma 3.5 | `SchemeDefs.lean`, `SelFacts.lean` |
| 3.6, 3.8 | `SchemeA.lean`, `SchemeB.lean`, `SchemeC.lean`, `Scheme.lean` |
| 3.7 | `Terminal.lean` |
| 4.1 | `Residual.lean` |
| 4.2 | `Dyadic.lean`, `Policy.lean` |
| 4.3 | `Policy.lean`, `PolicyBound.lean`, `PolicyMain.lean` |
| 5 | `StationaryA.lean`, `StationaryB.lean`, `Stationary.lean` |

Lean uses `tau = ceil((I+4)/eps)`. It bounds the backlog in the middle of a frame by the backlog at its start plus the arrivals of the frame. The drift in 3.7 and the idle-time step in 4.1 are done without the service count and Jensen. The limit in Step 5 is taken along an ultrafilter.

### Deducing T2 and C1

For $a=\delta/3>0$, integrating $1/x\le x^{a-1}$ from one to $n$ gives $\ln n\le n^a/a$. Since $1+\ln 2\le 2n^a$, cubing gives T2 with $c(\delta)=C(2+3/\delta)^3$. Thus the infimum is at most one. For uniform rates $\lambda_{ij}=\rho/n$, [1, equation (8)] gives a positive constant times $n/(1-\rho)$ in heavy traffic. A uniform bound with $b<1$ would imply $n^{1-b}$ is bounded for arbitrarily large $n$ after cancellation of the common load factor. This proves C1.

## 5. Limitations and Open Questions

Removing the logarithms for general rates remains open. The argument gives an upper bound for independent Bernoulli traffic only. It leaves MaxWeight unresolved. The stationary rule depends on the rates and comes from a nonconstructive limit. We supply no algorithm for computing that rule, complexity guarantee or rate-oblivious policy.

The constant is of order $10^{12}$. Even using the smaller written estimate $8\cdot10^{11}$, an internal reviewer estimated that improvement over $n^2/(1-\rho)$ starts only around $5\cdot10^{16}$ ports per side.

The same AI model wrote the proof and Lean sources, conducted the priority search and supplied both internal reviews when alternative reviewers were unavailable. No person or other model family reviewed the original argument. Confidence in correctness rests chiefly on kernel verification. The priority search could not read the two papers identified in the access note below. Available information did not suggest anticipation, but priority remains uncertain. The uniform-traffic antecedents in Section 1 are essential context for judging the contribution.

## 6. Provenance, Verification Summary, and References

The study recorded a clean Lean build, fresh kernel replay and an axiom audit limited to propositional extensionality, classical choice and quotient soundness. The public entry file `verification/lean/Switch.lean` assembles the causal bound, transfers it to stationary cost and proves T1 and T2. The proof also checks a nonuniform two-port example. C1 uses a separate literature result. The two internal reviews found no blocking defect.

### References

1. Devavrat Shah, John N. Tsitsiklis and Yuan Zhong. [Optimal scaling of average queue sizes in an input-queued switch: an open problem](https://www.mit.edu/~jnt/Papers/J132-11-switch-open.pdf). Queueing Systems (2011). DOI 10.1007/s11134-011-9234-1. Equations (2) and (8).
2. Taha Ameen and Weina Wang. [Approaching Optimal Scaling of Queue Size for an Input-Queued Switch](https://arxiv.org/abs/2610.37521). arXiv:2610.37521, abstract.
3. Anonymous. [Optimal queue-size scaling for input-queued switches under uniform traffic](https://doi.org/10.5281/zenodo.25212400). Zenodo, unrefereed research candidate. Scope verified from the deposited description.

Access note for the original search only. The unread identifiers were 10.1007/s11134-021-09726-7 and 10.1007/s11134-025-09955-0. No result here relies on either.
