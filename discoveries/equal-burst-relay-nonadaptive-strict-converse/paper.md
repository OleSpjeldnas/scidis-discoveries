# A strict rate ceiling for non-adaptive equal-burst relay streaming

## 1. Background

[Wang, Ma, Li and Zhang](https://arxiv.org/abs/2611.18137) obtain the same numerical bound for ordinary coordinate forwarding in Theorem 17. Their Section VII-C asks whether relaxing that restriction can attain the higher benchmark.

## 2. Setting

Use the model in Section II-C of that paper. Each link has burst length at most $b$ in a sliding window of $T+1$ slots. The destination must reconstruct each source packet by delay $T$. The relay receives before transmitting in each slot. For a fixed source sequence, the relay's output is independent of the first-hop erasure history.

## 3. Claims

<a id="t1"></a>

**T1.** Every zero-error fixed-rate non-adaptive three-node streaming code in the equal-burst sliding-window model with integers $b≥2$, $p≥1$, $0<q<b$, and $T=(p+1)b+q$ satisfies $R≤bp(p+1)/(b(p+1)^2-q)$. The gap to $(T-b)/T$ is $q(b-q)/(T[b(p+1)^2-q])>0$, uniformly over packet sizes.

<a id="c1"></a>

**C1.** Exact arithmetic checks the cleared gap identity on a degree-sufficient tensor grid, 65,536 finite entropy cases, and 6,480 burst-index cases. These are supporting checks for the written proof.

## 4. Proof

### Prefixes on a common clock


Time starts at zero. Use half-open intervals and write $P^v=P[0:v)$ for the first $v$ packets of a stream. Use independent uniform source packets of entropy $k$ each. Each link carries at most $n$ units of log alphabet size per slot, with $R=k/n$ (use the larger link size for unequal dimensions). The base of entropy cancels. The guarantee is exact for every source sequence. As usual, encoders are deterministic, with no feedback to the source. Even zero-error random tapes can be fixed if the same output independence holds pathwise, since the finite input and erasure prefixes form a countable set.

Write $X$ for the causal source transmissions and $Z$ for relay transmissions. Each hop can independently erase at most one burst of length at most $b$ in every $T+1$ window. All the tests below use at most one burst per hop over the whole timeline, hence are necessary even with recurrence allowed. The relay sees its current input before transmitting. Its internal state may adapt but $Z$ for a fixed source sequence is identical under all admissible first-hop histories.

For slot $s$ erase the last $\min(b,s+1)$ first-hop packets through $s$. Then $Z[s]$ depends only on sources through $s-b$ and is constant if $s<b$. Independence of the output from the erasures transfers this to the same $Z$ for every history. Put $Y[j]=Z[j+b]$. Both $X^v$ and $Y^v$ are functions of $S^v$, where $S$ is the source. All random variables in the proof are functions of a single source stream. We can compare alternative erasures without imposing them simultaneously.

Put $L=T-2b=(p-1)b+q$. For $v\ge L$, each of $X^v,Y^v$ determines $S^{v-L}$. Indeed, erase the last $b$ second-hop packets in $Z^{v+2b}$, leaving precisely the constant prefix and $Y^v$. All packets in $S^{v-L}$ have deadlines before $v+2b$. To compute that same $Y^v$ from $X^v$, erase first-hop slots $[v,v+b)$ and simulate the relay through slot $v+b-1$. This uses same-slot processing. Consequently
$$
 D_v=2vk-H(X^v)-H(Y^v)\quad\text{satisfies}\quad 0\le D_v\le 2Lk
$$
also for $v<L$ by causality and nonnegativity.

## A burst inequality

Fix $t\ge0$, $u=t+pb$. Use two stream and target pairs
$$
 (P,A)=(X,Y^u),\qquad (P,A)=(Y,S^{u-L}).
$$
For each $a=t+ib$, $0\le i<p$, the target $A$ is determined by $P^a$ and $B=P[a+b:u+b)$. For the first pair, simulate the relay with $[a,a+b)$ erased through the end of $Z^{u+b}$. For the second, erase physical second-hop slots $[a+b,a+2b)$, prepend the constant prefix, and run the decoder through the end of $Z^{u+2b}$. Erasure positions are fixed in each test. The target stays the same as $a$ varies.

The drop in uncertainty about $A$ from seeing the erased block satisfies
$$
\begin{aligned}
 H(A\mid P^a)-H(A\mid P^{a+b})
 &= I(A;P^{a+b}\mid P^a)\\
 &\le I(B;P^{a+b}\mid P^a)\\
 &\le (u-a)n-H(P^{u+b})+H(P^{a+b}).
\end{aligned}
$$
The first inequality follows by adjoining $B$ to $A$ and using the stated determinism. For the second, $H(B\mid P^a)\le (u-a)n$ and $B$ appends to $P^{a+b}$ to form $P^{u+b}$.

Sum over $i$ for both pairs. The left sides telescope. For $X$ the resulting difference is at least
$$
 H(Y^u)-H(X^t)-[uk-H(X^u)],
$$
since $H(Y^u\mid X^u)\le H(S^u\mid X^u)=uk-H(X^u)$. For $Y$ it equals $(u-L)k-H(Y^t)$, since $u-L=t+b-q\ge t$, $Y^t$ is a function of $S^{u-L}$, and $Y^u$ determines $S^{u-L}$. Together these give a lower bound $((p+1)b-q)k+D_t-D_u$. Substituting the definition of $D$ on the right and using $2\sum_i(u-a)=bp(p+1)$ gives
$$
 ((p+1)b-q)k \le bp(p+1)(n-k)
  + D_u-D_t + \sum_{j=1}^{p}(D_{u+b}-D_{t+jb}).
$$

## Removing boundary effects

Average over $t=0,b,\ldots,(N-1)b$. For fixed integers $h\ge l\ge0$ the sum of $D_{t+hb}-D_{t+lb}$ is bounded above by $2Lk(h-l)$ by cancellation, including when the two ranges are disjoint. Thus the total error after averaging is at most $2Lk[p+p(p+1)/2]/N$. Let $N$ tend to infinity for this code. Rearranging gives $[b(p+1)^2-q]k\le bp(p+1)n$. Subtracting the ratio from $(pb+q)/T$ gives the displayed gap. No stationary limit of either stream is needed.


## 5. Limitations

Tightness and the exact non-adaptive capacity remain open. The claim covers equal bursts and deterministic zero-error codes, including the stated pathwise erasure-independent extension. The proof is analytical. The priority check concerned a recent preprint, used a bounded forward-citation search, and did not inspect one earlier paper about adaptive relaying.

## 6. Verification

Two internal automated reviewers independently re-derived the argument without identifying a blocking defect. The executable support checks a gap identity, finite entropy examples, and sample index calculations. Verification of the general result requires reading the argument in Section 4.

## 7. References

- Wang, Ma, Li and Zhang. [arXiv:2611.18137](https://arxiv.org/abs/2611.18137), Section II-C, Theorem 17, and Section VII-C.
