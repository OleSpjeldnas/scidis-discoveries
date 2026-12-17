# A square-root quantum query lower bound above n/2 for total Boolean functions

## Abstract

For every integer $n\ge 10$, some total Boolean function on $n$ bits requires at least $n/2+\sqrt n/4$ quantum bit queries at worst-case error $1/12000$. The proof combines a sum-of-squares restriction on quantum acceptance probabilities, a lower bound on the dimension of a high-degree Walsh subspace, and restricted invertibility to select an accepting set. Lean formalizes the query model and the lower bound. The accepting set is existential, and the error guarantee is specific to the stated constant.

## 1. Problem, Prior Work, and Contribution

Van Dam's oracle-interrogation algorithm gives a universal upper bound of $n/2+O(\sqrt n)$ queries for any fixed positive error. Beals, Buhrman, Cleve, Mosca, and de Wolf showed that a $T$-query quantum algorithm has a multilinear acceptance polynomial of degree at most $2T$. Because every function on the Boolean cube has degree at most $n$, the approximate-degree lower bound from this argument reaches at most $n/2$. Ambainis, Bačkurs, Smotrovs, and de Wolf used stronger sum-of-squares information to obtain an $n/2-o(n)$ lower bound for almost all Boolean functions at fixed error. Kimmel's question, recorded by Aaronson in 2014, asked whether a total function can require more than $n/2$ bounded-error queries. [Van Dam](https://arxiv.org/abs/quant-ph/9805006), [Beals et al.](https://arxiv.org/abs/quant-ph/9802049), [Ambainis et al.](https://arxiv.org/abs/1208.1122), [Aaronson, problem 5](https://scottaaronson.blog/?p=1792).

Deng et al. obtained an $n/2+\Omega(n^{1/3})$ lower bound at a small fixed error using an explicit symmetric family, proved a matching upper bound for the symmetric class, and asked whether some total Boolean function needs $n/2+\Omega(\sqrt n)$ queries. They also stated a signed sum-of-squares dual criterion. The construction here uses that type of criterion with an accepting set selected by restricted invertibility, without a symmetry constraint on the set. At the stated error, its additive order matches van Dam's universal upper bound. [Deng et al., Sections 1.1 and 2.2](https://arxiv.org/html/2611.09809v1), [Van Dam](https://arxiv.org/abs/quant-ph/9805006).

## 2. Setup, Definitions, and Assumptions

Write $X=\{0,1\}^n$ and $N=2^n$. The algorithm uses a finite workspace and a computational basis indexed by $(i,b,w)$, with input address $0\le i<n$, response bit $b$, and workspace label $w$. The bit oracle for $x\in X$ maps $|i,b,w\rangle$ to $|i,b\oplus x_i,w\rangle$. A $T$-query algorithm begins in an input-independent unit state, alternates the oracle with $T+1$ input-independent unitaries, and measures an accepting effect $E$ with $0\preceq E\preceq I$. Its acceptance probability is the expectation of $E$ in the final state.

The algorithm computes $f:X\to\{0,1\}$ with worst-case error at most $\epsilon$ if its acceptance probability is at least $1-\epsilon$ on $f^{-1}(1)$ and at most $\epsilon$ on $f^{-1}(0)$. Write $Q_\epsilon(f)$ for the minimum feasible natural query count. Lean uses `QuantumQueryAlg` for the algorithm model, `ComputesWithQueries` for feasibility, and `Q_eps` for the minimum.

For $S\subseteq\{0,\ldots,n-1\}$, let $\chi_S(x)=(-1)^{\sum_{i\in S}x_i}$. Use the unweighted Euclidean inner product on $\mathbb R^X$, so the normalized Walsh basis is $\chi_S/\sqrt N$. Let $V_t$ be the span of the basis vectors with $|S|\le t$, let $P$ project onto $V_t$, and write $H=I-P$ for the projector onto the high-degree subspace.

## 3. Main Results

<a id="t1"></a>

**T1.** For every natural number $n\ge 10$, there exists a total Boolean function $f:X\to\{0,1\}$ such that every natural query count $T$ sufficient to compute $f$ in the finite-workspace bit-oracle model with worst-case error at most $1/12000$ satisfies

$$T\ \ge\ \frac n2+\frac{\sqrt n}{4}.$$

The same function satisfies

$$Q_{1/12000}(f)\ \ge\ \frac n2+\frac{\sqrt n}{4}.$$

Both inequalities are over the reals. [Lean declaration `BooleanQuantumQueryLB.main`](verification/lean/BooleanQuantumQueryLB.lean).

## 4. Method, Construction, and Evidence

**Acceptance probabilities.** An oracle call updates each amplitude by choosing between the responses at $b$ and $1-b$. The selector functions $(1\pm\chi_{\{i\}})/2$ raise Walsh degree by at most one. Fixed unitaries preserve the amplitude degree bound, so the real and imaginary parts of every final amplitude lie in $V_T$. Diagonalizing the accepting effect shows that the acceptance probability $a$ is a nonnegative linear combination of squares of real functions in $V_T$. Consequently $\sum_x\lambda_x a(x)\ge0$ whenever $\sum_x\lambda_x p(x)^2\ge0$ for every $p\in V_t$ and $T\le t$.

**Dimension of the high-degree subspace.** Set $t=\lfloor n/2+\sqrt n/4\rfloor$, and let $d$ count the subsets of size greater than $t$. For uniform $x\in X$, put $Z=|x|-n/2$. The second and fourth moments of the sum of independent centered bits are $\mathbb E Z^2=n/4$ and $\mathbb E Z^4=(3n^2-2n)/16\le3n^2/16$. For $A=\{Z^2>n/8\}$, Cauchy–Schwarz gives

$$\frac n4\le \frac n8+\sqrt{\mathbb E Z^4\,\Pr(A)}.$$

Thus $\Pr(A)\ge1/12$. By symmetry the positive tail has probability at least $1/24$, and $Z>\sqrt{n/8}$ implies $|x|>t$. Identifying each string with its support gives $d\ge N/24$.

**Selecting the accepting set.** For each $x\in X$, form the nonzero column $v_x=(\chi_S(x)/\sqrt N)_{|S|>t}$. The matrix $F$ of these columns satisfies $FF^\top=I_d$ and $F^\top F=H$. The Parseval-frame restricted-invertibility lemma proved in Lean selects a set $B\subseteq X$ of size $r=\lfloor d/4\rfloor$ with $H_{B,B}\succeq\gamma I$, where $\gamma=d/(4N)$. The argument follows the rank-one update method of Spielman and Srivastava. [Spielman and Srivastava](https://arxiv.org/abs/0911.1114).

Set $\eta=1/N$, $b_k=d/(2N)-k\eta$, and $\Phi_b(A)=\operatorname{tr}(A-bI)^{-1}$. At step $k$ the sum $A$ of the selected outer products has rank $k$, its positive eigenvalues exceed $b_k$, and $\Phi_{b_k}(A)\le-2N$. At $k=0$, $A=0$ and $\Phi_{b_0}(0)=-2N$. For $k<r$, put $b=b_k$, $b'=b-\eta>0$, $M=(A-b'I)^{-1}$, and $\Delta=\Phi_b(A)-\Phi_{b'}(A)>0$. For a positive eigenvalue $a>b$, the contribution $(a-b')^{-2}$ to $\operatorname{tr}M^2$ is at most its contribution to $\Delta/\eta$. The $z=d-k$ zero eigenvalues contribute $z/b'^2$ to $\operatorname{tr}M^2$ and $\Delta_0=z\eta/(bb')$ to $\Delta$. Since $b\le z\eta$, the zero part satisfies $z/b'^2\le \Delta_0/\eta+\Delta_0^2$. Summing gives $\operatorname{tr}M^2\le \Delta(N+\Delta)$.

Now $\operatorname{tr}M=\Phi_b(A)-\Delta\le-2N-\Delta$. Summing $v_x^\top M^2 v_x$ and $v_x^\top M v_x$ over the frame gives the corresponding traces, so some column $v$ satisfies $v^\top M^2 v\le\Delta(-1-v^\top Mv)$. The left side is positive, so $-1-v^\top Mv>0$. This forces $v$ outside the span of the selected columns, on which $M$ is positive. Taking the Schur complements of the diagonal blocks of

$$\begin{pmatrix} A-b'I & v \\ v^\top & -1 \end{pmatrix}$$

shows that the update adds one eigenvalue above $b'$. The rank is now $k+1$, so the remaining eigenvalues of $A+vv^\top$ are zero. The Sherman–Morrison formula gives $\Phi_{b'}(A+vv^\top)=\operatorname{tr}M+v^\top M^2v/(-1-v^\top Mv)\le\Phi_b(A)$. At $k=r$ the barrier is at least $\gamma$. The selected columns' Gram matrix has the same positive eigenvalues as the outer-product sum, giving the asserted lower bound on $H_{B,B}$.

**The signed certificate.** For $p\in V_t$, let $c=1_Bp$. The Gram bound gives $\|Pc\|^2\le(1-\gamma)\|c\|^2$. Since $\|c\|^2=\langle c,p\rangle=\langle Pc,p\rangle$, Cauchy–Schwarz gives $\|c\|^2\le(1-\gamma)\|p\|^2$. It follows that the weights $\lambda_x=1-\gamma-1_B(x)$ are nonnegative on squares of functions in $V_t$. Choose $f=1_B$. If an algorithm with $T\le t$ computes $f$ with error at most $\epsilon$, its acceptance probability obeys

$$0\le\sum_x\lambda_x a(x)\le (1-\gamma)\epsilon(N-r)-\gamma(1-\epsilon)r\le \epsilon N-\gamma r.$$

For $n\ge10$ the tail estimate gives $d\ge43$. Writing $d=4q+s$ with $0\le s\le3$ gives $r=q\ge d/5$. The displayed inequality then implies $\epsilon\ge\gamma r/N\ge1/11520$, which rules out $\epsilon=1/12000$ for any integer $T<n/2+\sqrt n/4$.

Every total function has a zero-error algorithm with $n$ queries. It reads the input bits into workspace and evaluates $f$ with a diagonal final effect. In Lean, `exists_alg_n_queries` supplies a feasible query count, so the minimum is attained and obeys the same bound.

## 5. Limitations and Open Questions

The theorem uses the small fixed worst-case error $1/12000$. Whether the same additive order holds at error $1/3$ remains open here. Standard repetition gives a multiplicative comparison of query complexities and loses the additive lower bound around $n/2$.

The accepting set comes from restricted invertibility and classical choice. Efficient evaluation remains open for the existential family. The coefficient $1/4$ is unoptimized. The argument's fourth-moment cutoff allows a coefficient below $\sqrt{1/8}$ with adjusted parameters. The exported inequality is over the reals as stated in T1, with an integer query count on the left. When the real cutoff is an integer, the theorem's type allows equality at that cutoff.

The proof combines known ingredients in a construction beyond the symmetric setting. The prior-art check covered the cited work and a partial forward-citation search around the recent Deng et al. preprint. Concurrent results may exist.

## 6. Provenance, Verification Summary, and References

The original Lean proof passed an isolated build from source, a kernel check, and an axiom audit under the matching Lean and Mathlib versions. Its only axiom dependencies were `propext`, `Classical.choice`, and `Quot.sound`. The proof itself establishes feasibility through the $n$-query algorithm. The original verification had no separate automated check for that witness. The public declaration places the original numerical witnesses directly in its type and carries over the proof after witness selection.

Two internal model-assisted reviews independently re-derived the mathematical argument and checked its correspondence to the formal definitions and proof. They relied on the original machine-check results for compilation. The literature comparison is outside the Lean theorem. [Verification commands and proof guide](verification/README.md).

| Claim | Evidence | Declaration |
| :--- | :--- | :--- |
| T1 | Lean 4 proof of both inequalities at the stated constants | `BooleanQuantumQueryLB.main` |

### References

- Van Dam, Wim. “Quantum Oracle Interrogation: Getting All Information for Almost Half the Price.” FOCS, 1998. [Preprint](https://arxiv.org/abs/quant-ph/9805006), [proceedings](https://doi.org/10.1109/SFCS.1998.743486).
- Beals, Robert, Harry Buhrman, Richard Cleve, Michele Mosca, and Ronald de Wolf. “Quantum Lower Bounds by Polynomials.” FOCS, 1998, and Journal of the ACM, 2001. [Preprint](https://arxiv.org/abs/quant-ph/9802049).
- Spielman, Daniel A., and Nikhil Srivastava. “An Elementary Proof of the Restricted Invertibility Theorem.” Israel Journal of Mathematics, 2012. [Preprint](https://arxiv.org/abs/0911.1114).
- Ambainis, Andris, Artūrs Bačkurs, Juris Smotrovs, and Ronald de Wolf. “Optimal Quantum Query Bounds for Almost All Boolean Functions.” STACS, 2013. [Preprint](https://arxiv.org/abs/1208.1122).
- Aaronson, Scott. “The NEW Ten Most Annoying Questions in Quantum Computing.” Problem 5, 2014. [Problem list](https://scottaaronson.blog/?p=1792).
- Deng, Yuan, Zihan Hao, Honghao Lin, Qipeng Liu, Vahab Mirrokni, Jianan Shao, and David P. Woodruff. “Beyond the $n/2$ Threshold: Quantum Query Complexity for Computing Hamming Weight and Symmetric Functions.” Preprint, 2026. [arXiv:2611.09809v1](https://arxiv.org/abs/2611.09809v1).
