# A deterministic two-sided matrix-vector query lower bound for box-simplex games

## Abstract

How many products with a matrix and its transpose suffice to find an approximately optimal box strategy? For every $0<\varepsilon<1/3$ we construct dimensions at most $\varepsilon^{-2}$ and a query count $T\ge 1/(3\varepsilon)-1$ at which every deterministic algorithm can fail. Each call returns both products, with unrestricted query vectors. A chain of hidden directions makes the optimal payoff at least $1/(3T)$ while forcing a feasible output to earn at most zero. We give the construction and a machine-checked proof in Lean 4.

## 1. Problem, Prior Work, and Contribution

Kornowski and Shamir [1, Corollary 6.4] give a deterministic two-sided query lower bound of order $\varepsilon^{-2/3}$ up to logarithmic factors for box-simplex games in polynomial dimensions. We obtain an inverse-linear obstruction for the exact query count and dimensions specified below. The key is to hide information from **both** products. A direction invisible to the forward queries can still be exposed by a transpose query. We cancel its coefficient in the transpose answers by pairing rows with opposite signs.

## 2. Setup, Definitions, and Assumptions

Let $A$ be a real $n$-by-$d$ matrix with $\|A_i\|_1\le 1$ for each row $A_i$. The maximizer plays $w\in[-1,1]^d$ and the minimizer chooses a probability distribution on the rows. Since a distribution can concentrate on a minimizing row, the guaranteed payoff is
$$f_A(w)=\min_i (Aw)_i.$$
An output $\widehat w$ succeeds if it belongs to the box and $f_A(\widehat w)\ge f_A(w)-\varepsilon$ for every box strategy $w$.

At call $k$ a deterministic rule chooses $(p_k,w_k)\in\mathbb R^n\times\mathbb R^d$ using the preceding answers. It receives $(Aw_k,A^\top p_k)$ exactly. Neither query vector has to be a feasible strategy. The final output is a deterministic function of the transcript.

## 3. Main Results

<a id="t1"></a>

**T1.** For every $0<\varepsilon<1/3$, there are positive integers $n,d,T$ with $n,d\le\varepsilon^{-2}$ and $T\ge 1/(3\varepsilon)-1$ such that for every deterministic algorithm making exactly $T$ calls, some matrix satisfying the row norm bound makes its output fail.

## 4. Method, Construction, and Evidence

### 4.1 A chain of rows

Fix an integer $T\ge1$ and put $\alpha=1/(3T)$. Index rows by triples $(g,b,a)$ with $0\le g<T$, $b\in\{-1,1\}$ and $1\le a\le T+1$. Partition the columns into $T+1$ disjoint blocks of $T+2$ coordinates each, numbered from zero. Thus
$$n=2T(T+1),\qquad d=(T+1)(T+2).$$
Choose $u_j$ supported on block $j$ with $\|u_j\|_1=1$, and $x_g\in\mathbb R^{T+1}$ with $\|x_g\|_\infty=1/3$. The final rows will be
$$A_{g,b,a}=\alpha u_0+b\,x_g(a)(u_{g+1}-u_g).$$
Every row has norm at most $\alpha+2/3\le1$. We choose these vectors as the transcript unfolds.

### 4.2 Hiding information in both products

After seeing query $k$, for $0\le k<T$, choose $u_k$ orthogonal to $w_0,\ldots,w_k$. Within block $k$ this imposes at most $T$ homogeneous constraints on $T+2$ coordinates. Choose $x_k$ satisfying
$$\sum_{a=1}^{T+1} x_k(a)\big(p_i(k,+1,a)-p_i(k,-1,a)\big)=0
\qquad(0\le i\le k).$$
Here there are at most $T$ constraints on $T+1$ coordinates. In both cases a nonzero solution exists by rank-nullity, and rescaling gives the prescribed norm. After the final answer choose $u_T$ orthogonal to all $T$ query vectors $w_i$ and to the output $\widehat w$. Even these $T+1$ constraints leave a nonzero solution.

To see that answers can actually be given in this order, consider call $k$. The common term $\alpha u_0$ is known. For $g<k$ all terms in row group $g$ are known, including $u_{g+1}$. For $g\ge k$, both $u_g$ and $u_{g+1}$ are orthogonal to $w_k$, so their difference contributes zero to the forward product. In the transpose product, the coefficient of that difference is zero by the displayed constraint for $x_g$ with $i=k$. Thus the oracle can omit these differences in both answers. Every subsequent choice preserves those answers. Induction on $k$ now shows that the deterministic algorithm run on the single final matrix produces exactly this transcript and output.

### 4.3 Forcing a gap

On each block let $w^*$ equal the coordinatewise sign of $u_j$. Disjoint supports give a single feasible vector with $\langle u_j,w^*\rangle=1$ for every $j$. All row payoffs are therefore $\alpha$.

An infeasible output already fails. Otherwise put $c_j=\langle u_j,\widehat w\rangle$. Since $c_T=0$, telescoping gives
$$|c_0|\le\sum_{g=0}^{T-1}|c_{g+1}-c_g|.$$
Some group has $|c_{g+1}-c_g|\ge |c_0|/T$. Choose an index $a$ attaining $|x_g(a)|=1/3$ and the sign $b$ making the difference term nonpositive. That row bounds the payoff by
$$f_A(\widehat w)\le\alpha c_0-\tfrac13|c_{g+1}-c_g|
\le\frac{c_0-|c_0|}{3T}\le0.$$

### 4.4 Choosing the dimensions

Set $s=1/(3\varepsilon)>1$ and $T=\lceil s\rceil-1$. Then $T\ge1$ and $s-1\le T<s$, so the gap $\alpha$ strictly exceeds $\varepsilon$, even when $s$ is integral. Since $T+1\le2s$ and $T+2\le3s$, we have $n\le4s^2$ and $d\le6s^2$, both at most $9s^2=\varepsilon^{-2}$. This completes the proof.

## 5. Limitations and Open Questions

The declaration fixes exactly $T$ calls and the constructed dimensions. Padding shorter transcripts and extending the dimensions are outside its scope. It leaves randomized algorithms, smaller dimensions, stronger oracles and a matching upper bound for this exact model open for investigation.

## 6. Provenance, Verification Summary, and References

AI agents carried out the research, Lean formalization and manuscript preparation. Two models from different families reviewed the result internally. This is neither external replication nor journal peer review. The [Lean source](verification/lean/BoxSimplex.lean) defines `NormOK` and `EpsSubopt` and proves `BoxSimplex.main`. The release verifier rebuilds the target and audits its axiom dependencies.

### References

1. G. Kornowski and O. Shamir, *The Oracle Complexity of Simplex-based Matrix Games*, [arXiv:2412.06990v4](https://arxiv.org/abs/2412.06990v4), Corollary 6.4.
