# Quadratic Separating Degree for Real Symmetric Matrices

## Abstract

Two real symmetric matrices that differ under every simultaneous permutation of rows and columns can be distinguished by an invariant polynomial of degree at most $20n^2$ for $n\ge3$. The proof controls interpolation costs by tracking the possible images of vertices during a sequence of restrictions. A cyclic construction forces degree at least $p(p+1)$ for $p=\lfloor(n-1)/2\rfloor$. Together the bounds determine the exponent of the separating degree.

## 1. Problem, Prior Work, and Contribution

A weighted graph can have many labellings. We ask how much polynomial degree is needed to distinguish every pair of different graphs independently of labelling. Hordan, Derksen, Petrache and Dym [1, Proposition 5] bounded the separating degree for $n\ge3$ between $(n^2/4-1)/2$ and $(5n^3-2n^2-n)/2$. The main contribution here is a quadratic upper bound. We also give a self-contained formal proof of a quadratic lower bound. The upper bound supersedes an intermediate estimate of $16n^2(\lfloor\sqrt n\rfloor+1)$.

## 2. Setup, Definitions, and Assumptions

Let $H_n$ denote the real symmetric arrays of size $n$. Allow arbitrary diagonal entries and real edge weights. Write $A^\pi_{ij}=A_{\pi(i),\pi(j)}$ for $\pi\in S_n$. Two arrays are conjugate if one is a relabelling of the other.

Use real polynomials in the $n^2$ entries, graded by total degree. Let $D(n)$ be the least integer $d$ such that for each nonconjugate pair in $H_n$ some polynomial of degree at most $d$ takes different values on the pair and satisfies $P(X^\pi)=P(X)$ for all real arrays and permutations. Define $D_s(n)$ by requiring this identity only on $H_n$. The upper bound ensures existence of both minima in the range considered.

## 3. Main Results

<a id="t1"></a>
### T1. Bounds and hard pairs

For every $n\ge3$,
$$
n^2/8\le D(n)\le20n^2,\qquad
\lim_{n\to\infty}\frac{\log D(n)}{\log n}=2.
$$
With $p=\lfloor(n-1)/2\rfloor$, there are nonconjugate symmetric arrays agreeing on every polynomial invariant on $H_n$ of degree less than $p(p+1)$.

<a id="t2"></a>
### T2. Restricted invariance

The same inequalities and logarithmic limit hold for $D_s(n)$.

<a id="c1"></a>
### C1. Independent coordinates

The least degree in the upper triangular entries, including the diagonal, equals $D_s(n)$.

<a id="c2"></a>
### C2. Square point clouds

For $n\ge3$, real $n\times n$ point clouds with columns as points admit separation under left orthogonal transformations and column permutations in degree at most $40n^2$.

## 4. Method, Construction, and Evidence

### Interpolation

Fix nonconjugate inputs $A_0,A_1$. Begin with all $2n!$ states $(b,\pi)$ representing $A_b^\pi$, counting different permutations separately. On the current nonempty set $S$, a varying coordinate $ij$ takes values in a set $V$ of size $r$. Keep the fibre at $x\in V$ by multiplying the running polynomial by
$$
\prod_{y\in V\setminus\{x\}}\frac{X_{ij}-y}{x-y}.
$$
Starting with one, the product remains the indicator of the surviving states on the original set. Each step strictly reduces the state count.

For position $i$ write $U_i(S)=\{(b,\pi(i)):(b,\pi)\in S\}$. A row is active if some entry varies. At the start $R$ of a round choose an active row $i$ minimizing $m=|U_i(R)|$ among active rows. Restrict varying entries of this row until it is constant. Denote the final set of the round by $E$. Constant rows stay constant.

### Small value sets

When $r\le4n$, a smallest fibre $T$ has size at most $|S|/r$. By concavity of the logarithm on $[1,4n]$,
$\log r\ge (r-1)\log(4n)/(4n-1)$.
Hence $(2n)^{r-1}|T|^{4n}\le |S|^{4n}$. Multiplication over these steps telescopes with an inequality because intervening restrictions only decrease size. Since $2n!\le(2n)^n$ and at least one state survives, these steps cost at most $4n^2$ degrees.

### Large value sets

Put $\Phi(S)=\sum_j|U_j(S)|$ and $t=|U_i(S)|$. For $r>4n$, inspect the table of $t$ labelled rows $(b,u)$ with entries $A_b(u,v)$ over all $n$ columns $v$. Every current coordinate value occurs in the table. Call a value light if it occurs at most $t/2$ times. Fewer than $2n$ values are heavier, so more than $r/2$ current values are light.

Rows containing fewer than $r/(2t)$ light entries together contain fewer than $r/2$ such entries. Choose a current light value absent from all these rows. Its fibre retains at most $t/2$ labelled rows and every retained row contains at least $r/(2t)$ light entries.

Take a state surviving to $E$. Its chosen row places those light entries at distinct positions $j$. Each such entry varied at the start of the round. Indeed, if already constant, all $t$ current labelled rows would contain its value, contradicting lightness. By symmetry row $j$ was active then, so $|U_j(R)|\ge m$. At the end the entry is fixed. Every possible labelled image at $j$ now occurs as a column of a table occurrence of that fixed value, giving $|U_j(E)|\le t/2$. Each position thus loses at least $m/2$ images.

Consequently $\Delta=\Phi(R)-\Phi(E)\ge mr/(4t)$. The successive pre-step counts $t$ for large steps sum to at most $2m$ by halving. Summing $r-1\le4t\Delta/m$ costs at most $8\Delta$ per round. Initially $\Phi\le2n^2$, so large steps cost at most $16n^2$ overall.

Once no row varies, all survivors represent one array and therefore share one input bit. Summing the product evaluated on $X^\pi$ over all permutations gives a polynomial invariant on every array. It is positive on the surviving input and zero on the other, proving the upper bounds.

### Cyclic witnesses and the limit

Put $q=p+1$, $L=pq$, and take a primitive $2L$-th root $\zeta$ with $\omega=\zeta^2$. On disjoint blocks indexed modulo $p$ and $q$, set the symmetric cross entries of $Z$ to $\omega^{qa-pb}$ at indices $a,b$. Set all other entries to zero, including any unused vertices. Simultaneous unit shifts multiply $Z$ by $\omega$ since $q-p=1$. For unit $z$ put $X(z)=zZ+\overline{zZ}$. The array $X(1)$ contains 2, whereas $X(\zeta)$ cannot, since no odd power of $\zeta$ equals one.

For an invariant of degree below $L$, substitution of $X(z)$ gives a Laurent polynomial with exponents strictly between $-L$ and $L$. Invariance on symmetric inputs makes its value equal to its average over $z\omega^k$ for $0\le k<L$. The geometric sum kills every nonzero exponent, leaving the same constant at both inputs. Thus $D(n)\ge D_s(n)\ge L$. For odd $n$, $L=(n^2-1)/4$, and for even $n$, $L=n(n-2)/4$. Both imply the asserted lower bound. Taking logs puts either ratio within $\log(20)/\log n$ of two.

### Written consequences

For C1 identify $X_{ji}$ with $X_{ij}$ for $i<j$. This preserves evaluations on symmetric inputs and cannot raise degree. Conversely use only the upper triangular variables in the full grid.

For C2 apply the Gram argument of [1, Proposition 5]. If two Gram matrices are conjugate, reorder columns to make them equal. Corresponding linear combinations then have equal squared norms, so matching columns defines a well-defined linear isometry of spans. Extend orthonormal bases to obtain an ambient orthogonal map. Thus inequivalent clouds have nonconjugate Gram matrices. Substituting $X^\top X$ into the separator respects both symmetries and at most doubles degree. This written deduction updates the earlier $64n^{5/2}$ consequence using T1.

## 5. Limitations and Open Questions

The optimal leading constant remains open. The asymptotic lower and upper coefficients are $1/4$ and $20$, with no assertion that the normalized degree converges. A quadratic lower bound was already known. The existential, pair-dependent construction gives no evaluation cost, separating family size or generating degree guarantee. It gives no new exponent for fixed-dimensional clouds such as dimension three, where [1] already gives quadratic bounds, and no lower bound on neural representation order.

C1 and C2 are written arguments outside the formalization. No separate nonvacuity test was configured. The bounds assume only $n\ge3$. One internal reviewer and the priority check used the same model, limiting independence. The October 2026 preprint is recent and concurrent work may exist.

## 6. Provenance, Verification Summary, and References

The package adapts the internally reviewed Lean proof to the WeightedGraphDegree namespace. The original proof underwent kernel replay and two internal reviews. The accompanying verification guide maps T1 and T2 to the declarations and axiom checks. The cyclic and interpolation arguments establish the bounds independently of the comparison in [1].

### References

[1] Snir Hordan, Harm Derksen, Mircea Petrache and Nadav Dym. [Degree Bounds for Separating Polynomial and Neural Invariants for Point Clouds](https://arxiv.org/pdf/2610.26612). arXiv:2610.26612, Proposition 5, p. 6.
