# Uniform calibrated PhaseLift from logarithmically many coded diffraction masks

## Abstract

For bounded admissible masks we prove that $L\ge C(M)\omega\ln n$ coded diffraction patterns suffice for exact calibrated PhaseLift recovery of all unit signals on one event of probability at least $1-n^{-\omega}$. The key estimate controls a bounded cosine average uniformly over a ball. We change entries of the masks in blocks of decreasing coordinate size and use Fourier orthogonality to bound the combined cost. Lean verifies the result including the probability estimate.

## 1. Problem, Prior Work, and Contribution

Can a signal chosen after seeing the masks defeat a guarantee proved for a predetermined signal? Huang and Li [1, Assumption 1, equation (6), Theorem 1] obtain logarithmic mask complexity for each fixed signal. Their discussion on page 7, item 6, identifies simultaneous recovery as open. We use their normalization with second absolute moment $\nu=1$. Our event excludes failures for every unit signal at once, including failures due to feasible matrices of rank greater than one.

## 2. Setup, Definitions, and Assumptions

Use zero-based indices. Let $D_\ell$ be diagonal with entries $d_{\ell j}$ drawn independently from a common probability law on $\mathbb C$. Admissibility for $(n,M)$ means invariance under negation,
$$
\mathbb E d=0,\quad \mathbb E|d|^2=1,\quad \mathbb E|d|^4=2,\quad
|d|\le M\ \text{almost surely},\quad
\kappa=\mathbb E d^2=0\ \text{if }n\text{ is even}.
$$
Write $E_{jk}=\exp(-2\pi\mathrm i jk/n)$ and $f_k(j)=\overline{E_{jk}}$. Define
$$
\widehat z_{\ell k}=f_k^*D_\ell z,\qquad
\mathcal A(Z)_{\ell k}=f_k^*D_\ell ZD_\ell^*f_k.
$$
Thus $\mathcal A(xx^*)=|\widehat x|^2$ entrywise. A feasible matrix is Hermitian positive semidefinite with trace one and these same measurements. Write $B$ for averaging over all $Ln$ pairs of mask and frequency indices.

## 3. Main Results

<a id="t1"></a>
### T1. Simultaneous uniqueness

For every real $M\ge\sqrt{2}$ there exists $C(M)>0$ such that for every integer $n\ge2$, real $\omega\ge1$, integer $L\ge C(M)\omega\ln n$ and admissible law there is a measurable set of draws of probability at least $1-n^{-\omega}$ on which the feasible set equals $\{xx^*\}$ simultaneously for every unit $x\in\mathbb C^n$.

<a id="c1"></a>
### C1. An admissible law

Put mass $1/2$ at zero and $1/8$ at each of $\sqrt{2}$ times $1,-1,\mathrm i,-\mathrm i$. This works for every natural $n$ and $M\ge\sqrt{2}$. Opposite points cancel in the mean, real and imaginary squares cancel in the second complex moment, and the absolute moments are $2/2$ and $4/2$. The support gives the required bound.

## 4. Method, Construction, and Evidence

### A sufficient comparison

Suppose every unit $y$ has nonnegative weights $w$ with
$$
B(w|\widehat y|^2)\ge1.9,\qquad B(w|\widehat u|^2)\le1.2
$$
for every unit $u\perp y$. A nonzero feasible difference $N=Z-xx^*$ is traceless and nonnegative on $x^\perp$. A negative eigenspace of dimension two would intersect this hyperplane, so there is exactly one negative eigenvalue. Write
$N=\sum_i m_i u_i u_i^*-t yy^*$ with $m_i>0$, $u_i\perp y$ and $\sum_i m_i=t>0$ by the spectral theorem. Then $0=B(w\mathcal A(N))\le(1.2-1.9)t$, a contradiction.

### Uniform control of cosines

For a coordinate set $A$ let $F_A(z)=B\cos(\operatorname{Re}\widehat{z_A})$, with omitted coordinates zeroed, and write $F$ for the full set. For fixed $\rho,\delta>0$ we show that
$$
\sup_{\|z\|^2\le\rho}|F(z)-\mathbb EF(z)|\le\delta
$$
on an event of probability at least $1-n^{-4\omega}$ for a sufficiently large coefficient in the mask bound. Work on the compact disk of radius $M$ with the restricted probability law, which loses no mass. Fourier orthogonality gives
$$
B\left|\sum_j b_{\ell j} E_{jk}z_j\right|^2
=L^{-1}\sum_{\ell,j}|b_{\ell j}|^2|z_j|^2.
$$
Consequently $F$ is $M$-Lipschitz. Round both components to a grid of spacing $1/q$ with $q$ a sufficiently large constant times $n$. This costs at most $\delta/8$ each for the average and expectation and leaves energy bounded by a fixed $\rho'$.

For a grid point put $A_i=\{j:|z_j|^2>2^{-i}\}$, $J_i=A_{i+1}\setminus A_i$, $p_i=\|z_{J_i}\|^2$ and $a_i=\sum_{J_i}|z_j|^4$. Starting at a fixed large $i_0$, only $O(\ln n)$ steps are needed to include every nonzero entry. We have $\sum p_i\le\rho'$ and $\sum 2^{-i}|A_{i+1}|\le4\rho'$ by summing a geometric series for each coordinate.

Resample the entries in $J_i$ conditional on the earlier blocks. Symmetry eliminates sine terms and multiplies each earlier cosine by the product of factors
$$
\mathbb E\cos(\operatorname{Re}(dw))
=1-(|w|^2+\operatorname{Re}(\kappa w^2))/4+O(M^4|w|^4),
\qquad w=E_{jk}z_j.
$$
Replacing each factor by the exponential of its quadratic term costs $O(M^4a_i)$ in total by Taylor's inequality and telescoping products of contractions. The extra quadratic term vanishes for even $n$. For odd $n$, doubling indices is injective modulo $n$, so Parseval and Cauchy–Schwarz bound the frequency average of $|\sum_{J_i}E_{jk}^2z_j^2|$ by $\sqrt{a_i}$. Since $|\kappa|\le1$, both exponents being compared are nonpositive. Thus the conditional mean differs from $e^{-p_i/4}F_{A_i}$ by $O(M^4a_i+\sqrt{a_i})$.

Changing one entry changes the average by at most $2M|z_j|/L$. Bounded differences therefore give conditional probability at least one half of error at most
$$
\eta_i=O\left(M^4a_i+\sqrt{a_i}+M(\epsilon p_i+1/(\epsilon L))\right)
$$
relative to the same target, using $\sqrt{p_i/L}\le(\epsilon p_i+1/(\epsilon L))/2$.

### Paying for all grid points

Distance in Hamming coordinates to this closed good set changes by at most one per entry. For $V=L|J_i|>0$ the lower bounded-difference tail at zero and the half-mass bound give mean distance at most $\sqrt{V\ln(2)/2}$. The upper tail then gives distance at most $2\sqrt{VH_i}$ except with probability $e^{-H_i}$ for $H_i\ge1$. Empty blocks need no changes.

Extend a chain of corrected blocks by such a modification. For each fixed earlier realization admitting a chain, any one earlier chain gives the conditional failure bound for extension. Existence is measurable by projection of closed constraints on compact products, so no measurable choice is required. At step $i$ only the restriction to $A_{i+1}$ matters. For size $N$ there are at most $n^{cN}$ restrictions since both positions and grid values have polynomially many choices per entry. Take $H_i=(bN+c'\omega)\ln n$. Choosing $b>c+2$ and $c'$ sufficiently large makes the sum over sizes and steps at most $n^{-4\omega}/2$.

Write $d'$ for the corrected draw. The squared change in Fourier values averaged by $B$ is bounded by
$$
\frac{8M^2}{L}\sum_i 2^{-i}\sqrt{L|J_i|H_i}.
$$
For arbitrarily small fixed $\beta>0$ increase the mask coefficient so $H_i/L\le\beta^2(N+1)$. Since $|J_i|\le2^{i+1}p_i$, the arithmetic-geometric mean inequality bounds the display by a constant times
$M^2\beta\sum_i(p_i+2^{-i}(|A_{i+1}|+1))$.
This is uniformly small. Cauchy–Schwarz controls the change in $F$ by its square root.

The corrected averages telescope with multipliers $e^{-p_i/4}\le1$, and expectations obey the same recursion up to the conditional mean errors. Since $a_i\le2^{-i}p_i$, first increasing $i_0$, then decreasing $\epsilon$, then increasing $L/(\omega\ln n)$ makes $\sum\eta_i$ arbitrarily small. The base support has at most $2^{i_0}\rho'$ entries. Bounded differences there give a tail $2\exp(-c_\delta L)$ for fixed positive tolerance and bounded energy. A union bound over polynomially many base restrictions costs at most the remaining $n^{-4\omega}/2$. Together with rounding this proves the uniform estimate.

### From cosines to weights

Independence and the moment assumptions give
$$
\mathbb E B(|\widehat y|^2|\widehat u|^2)
=\|y\|^2\|u\|^2+|\langle u,y\rangle|^2.
$$
In the expansion only paired indices survive. The two conjugate pairings count the diagonal twice, exactly its fourth moment. The remaining off-diagonal pairing requires $2(j-j')=0$ modulo $n$ and carries $|\kappa|^2$, hence contributes zero. For unit $y$ the sixth moment is bounded by $K=11520\exp(M^2/2)$ at each frequency. Indeed each real or imaginary part has expected hyperbolic cosine at most $\exp(M^2/2)$ by independence, symmetry and $\cosh t\le e^{t^2/2}$. Use $t^6\le720\cosh t$ and $(a^2+b^2)^3\le8(a^6+b^6)$.

Take $w=q_s(\widehat y)$ with
$$
q_s(v)=2s^2(2-\cos(\operatorname{Re}v/s)-\cos(\operatorname{Im}v/s)).
$$
Taylor bounds give $0\le q_s(v)\le\min(|v|^2,8s^2)$ and $|v|^2-q_s(v)\le |v|^4/s^2$. For orthogonal unit vectors the expected averages of $w^2$, $wq_r(\widehat u)$ and $q_r(\widehat u)$ are respectively at least $2-2K/s^2$, at most one and at least $1-2/r^2$. For $s,r\ge1$ cosine product identities express these averages as fixed linear combinations of $F$ at energies at most four, including imaginary rotations. Choose the uniform tolerance to make all three errors at most $\tau$.

By bounded differences on each column and a union bound, $\max_j L^{-1}\sum_\ell |d_{\ell j}|^2\le1+\gamma$ except with probability at most $n^{-4\omega}$ after increasing the coefficient. Parseval gives the same upper bound for $B|\widehat u|^2$. Hence
$$
B(w|\widehat y|^2)\ge Bw^2\ge2-2K/s^2-\tau,\qquad
B(w|\widehat u|^2)\le1+\tau+8s^2(\gamma+2/r^2+\tau).
$$
Choose $s$ large, then $r$ large, then $\tau,\gamma$ small to obtain the required comparison. The combined failure probability is at most $2n^{-4\omega}\le n^{-\omega}$. Pulling the good event back from the disk gives T1.

## 5. Limitations and Open Questions

Exact noiseless uniqueness requires known energy here. Stability, unknown norm, solver complexity and nonconvex behavior remain outside the result. The proof does not evaluate $C(M)$. Its parameter choices suggest a scale above $10^{40}$, an informal estimate with no practical prescription.

Any claim of optimal logarithmic order across the class relies on an external erasure lower bound [1, page 6, item 2 and Appendix A]. This lower bound is outside the formalization. The real erasure example in [1, equation (5)] fits our odd dimensions. Particular laws might require fewer masks.

The literature review left four potentially relevant works unread in full, including the improved coded diffraction guarantee by Gross, Krahmer and Kueng. Follow-up citation searches were capped. One automated reviewer also conducted the priority challenge. The uniform question appeared in August 2026 and concurrent work by active groups may overlap this result. We make no priority claim.

## 6. Provenance, Verification Summary, and References

The study supplied a proof guide and the Lean sources reproduced here. Its offline build, fresh kernel replay and axiom audit covered uniform_cos, uniform_separation, unique_of_separating, uniform_phaselift and nonvacuity_witness. Only propext, Classical.choice and Quot.sound were permitted. C1 points directly to quat_admissible, used to prove the existential witness. Two internal automated reviews examined the argument without rerunning the kernel. A separate assessment lacked the chaining modules and relied on the replay and reviews for those steps.

### References

[1] Gao Huang and Song Li. [PhaseLift for Coded Diffraction Patterns: Optimal Sampling Rate](https://arxiv.org/abs/2608.02450). arXiv:2608.02450 (2026). Assumption 1, equations (5) and (6), Theorem 1, discussion items 2 and 6, Appendix A.
