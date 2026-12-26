# The square minimizes magnetic Dirichlet ground state energy among rectangles of equal area

## Abstract

A computer-assisted proof establishes the square comparison for every constant magnetic field. Long rectangles admit a one-dimensional comparison. On the remaining shapes, two overlapping computations control the energy at moderate fields and the reciprocal of its excess over the field at strong fields. Near the square the latter argument proves simplicity and bounds a second derivative. The detailed proof appendices and numerical programs are integral parts of this paper.

## 1. Problem, Prior Work, and Contribution

Krejčiřík [1, Conjecture 1] asked whether preserving area while changing the sides of a square can lower the magnetic ground energy. His Theorem 1 rules this out for sufficiently weak fields. Lotoreichik and Morin [2, Theorem 2] show that minimizing rectangles approach the square in the strong-field limit. Convergence still allows a different optimizer at every finite field. We compare with the square at each field, including for arbitrarily small changes in shape.

## 2. Setup, Definitions, and Assumptions

Write $\Omega_{a,b}=(-a/2,a/2)\times(-b/2,b/2)$ for $a,b>0$. For a smooth potential $A$ with constant curl $B$, define
$$
\lambda_1^B(\Omega)=\min_{u\in H^1_0(\Omega),\ \|u\|_2=1}
\int_\Omega |(-i\nabla-A)u|^2.
$$
Compact embedding gives attainment. Potentials differ by a gradient on the rectangle, so multiplication by a phase identifies the forms. Write $Q=\Omega_{1,1}$ and $\lambda(B,t)=\lambda_1^B(\Omega_{e^t,e^{-t}})$. The numerical hypotheses are specified in Section 7 of the moderate-field appendix and Appendix B of the large-field appendix.

## 3. Main Results

<a id="t1"></a>
### T1. Fixed area

For every $a>0$ and $B\in\mathbb R$,
$$
\lambda_1^B(\Omega_{a,1/a})\geq\lambda_1^B(Q).
$$

<a id="c1"></a>
### C1. Fixed perimeter

For every positive perimeter and real constant field the square minimizes the same energy among rectangles. This is a deduction from T1 as anticipated in [1, Remark 1].

## 4. Method, Construction, and Evidence

### Reduction and long rectangles

In the symmetric gauge put $P_1=-i\partial_x+By/2$ and $P_2=-i\partial_y-Bx/2$. Pullback to $Q$ has unit Jacobian and gives
$$
h_t[u]=e^{-2t}\|P_1u\|^2+e^{2t}\|P_2u\|^2 .
$$
A quarter turn exchanges the terms' directional norms. Conjugation reverses the field. Thus take $B,t\geq0$.

Let $n(b)$ be the first Dirichlet energy of $-\partial_y^2+B^2y^2$ on the centered interval of length $b$. In gauge $(-By,0)$, extend by zero and Fourier transform horizontally. Each frequency $k$ gives potential $(By+k)^2$. For $B>0$ translate to center the potential, take modulus and rearrange symmetrically. The derivative energy decreases weakly by Pólya–Szegő and the weighted integral decreases weakly by centering each superlevel set. The support has length at most $1/a$. At zero field discard $k^2$. Integration gives the lower bound $n(1/a)$.

On the square take the product of two real unit-interval ground states for frequency $B/2$. The mixed terms vanish, and scaling gives twice the unit-interval energy at that frequency, exactly $n(1/\sqrt 2)$. Thus domain inclusion proves T1 for $a\geq\sqrt 2$. See the [reduction proof](verification/theorem.md) and [1, equation (29) and Remark 2].

### Moderate fields

For $0\leq B\leq140.5$ set $g=\tanh(2t)$ and $\sigma=\sqrt{1-g^2}$. Up to $t=\log\sqrt 2$ we have $0\leq g\leq3/5$. The form $q_g=\sigma h_t$ has weights $1-g,1+g$ and splits by inversion parity. Subtract an upper bound for $\sigma\lambda(B,0)$ times the squared norm to obtain $\tau$.

Suppose $\tau[y]\geq\kappa\|y\|^2$ on $w^\perp$, with $\kappa>0$. For a polynomial trial $x$ let $\tau(x,f)=\langle z,f\rangle$. If
$$
0<\tau[x]<\kappa\|x\|^2,\qquad \|z\|^2\leq\kappa\tau[x],
$$
then $x$ lies outside that complement. Write $u=cx+y$ with $y\perp w$. The lower bound
$|c|^2\tau[x]-2|c|\|z\|\|y\|+\kappa\|y\|^2$
is nonnegative by completing the square.

The [moderate-field proof](verification/moderate/moderate_field.md), Sections 5–9, bounds the complement by finite sine matrices with tail and interpolation errors, and checks the scalar inequalities by polynomial bounds. The low-field odd sector admits a direct bound. Near zero the two quarter-turn eigenspaces in the even sector couple only through the term proportional to $g$. Writing $r=(1-\sigma)/2$, rescale the invariant component by $\sqrt{r_0/r}$ for $0<r\leq r_0$. Its nonnegative square-energy surplus can only increase, while the coupling becomes $2\sqrt{r_0(1-r)}$. This removes the vanishing scale from the test in Lemma 6.7. At zero the comparison is equality.

### Strong fields

For $B\geq140$ solve $-\Delta\Phi=1$ with zero boundary data. Taking $A=B(\partial_y\Phi,-\partial_x\Phi)$ gives by differentiation
$$
D=2e^{B\Phi}\partial_{\bar z}e^{-B\Phi},\qquad
(-i\nabla-A)^2=D^*D+B.
$$
The kernel is trivial since a holomorphic function with zero Dirichlet trace vanishes. Thus $T=(D^*D)^{-1}$ is compact positive and $\lambda=B+1/N$ with $N=\|T\|$. We need $N(B,t)\leq N(B,0)$.

If $D^*W=f$, then $\langle f,Tf\rangle=\|DTf\|^2=\langle W,DTf\rangle\leq\|W\|\|DTf\|$. Hence constructing dual solutions bounds the quadratic form from above. A square trial gives a lower bound for $N(B,0)$ via $\|u\|^2/\|Du\|^2$. The [large-field proof](verification/large/large_field.md), Sections 1–3, constructs these bounds.

Near zero, Sections 4–6 separate the leading even eigenvalue from both the odd sector and the second even eigenvalue. This proves simplicity and permits analytic differentiation. In the moving coordinates of Section 4.1 split off the normalized trial direction. If the complementary compression has norm $\nu<N$ and the off-diagonal block has norm $C$, solving the complementary eigenvector equation bounds its contribution to the first equation by $C^2/(N-\nu)$. At the base point $C=0$. Lemma 4.2 controls the second-order cost of this term by first derivatives of trial residuals. The resulting upper bound for $\partial_t^2\log N$ is negative. Evenness gives zero initial slope, hence the desired comparison.

### Coverage and conclusion

The moderate plan matches scalar records to gap and square bounds in both sectors. It uses 198 certificates with 2,775 records. The strong-field plan uses 279 tasks with 19,898 cells and boxes. For $140\leq B\leq350$ the curvature argument reaches $t=0.0296$ and direct comparison starts at $0.029$. For $B\geq350$ these endpoints are $0.054$ and $0.0535$. Sections 3 and 6 of the large-field proof extend the estimates by monotonicity of the bounding expressions from 350. Both direct covers reach $0.34658>\log\sqrt 2$. The [addendum](verification/addendum.md) proves auxiliary assumptions on widths, radii, cutoffs, products and trials. The field intervals overlap and the long-rectangle bound completes T1.

For C1, dilation by $s$ multiplies the energy by $s^{-2}$ when the original problem uses field $s^2 B$ and the dilated one uses $B$, by substitution in the symmetric gauge. Thus T1 applies at every area. The equal-area square has side $\sqrt{ab}\leq(a+b)/2$. Enlarging it to the equal-perimeter square can only lower the energy by zero extension of test functions. This proves C1.

## 5. Limitations and Open Questions

No step is proof-assistant verified. The written proof invokes standard results including square-root concavity of planar torsion [3,4]. Numerical validity assumes IEEE binary64 arithmetic, the stated NumPy and BLAS accuracy bounds and correct Arb ball arithmetic. Uniqueness, quantitative stability, higher eigenvalues, general quadrilaterals and Conjecture 2 of [1] remain outside the result.

Internal review had limited independence. Both referees and the decisive auditor belonged to one model family, and one model served in both roles in separate calls. This overlap was accepted for this study alone. A repeat audit from another family stopped at an account limit without a report. The initial priority check could not read the entire Stuttgart thesis identified by DOI 10.18419/opus-18816. The study reports that a later full-text search found the strong-field problem described as open and located no solution there. This search cannot establish priority conclusively.

## 6. Provenance, Verification Summary, and References

An early internal audit identified a faulty rounding statement without finding an incorrectly accepted box. The repaired argument includes running error bounds. Further review prompted the addendum. The study's offline replay reproduced the two certificate outputs and the run manifest. Public code uses descriptive names for some bounds and coverage labels, so output hashes can differ. The [verification guide](verification/README.md) separates the plan check from numerical replay. C1 follows analytically and requires no additional computation.

### References

1. David Krejčiřík, [Is the optimal magnetic rectangle a square?](https://arxiv.org/pdf/2508.16152), Conjecture 1, Remark 1, Theorem 1 and Section 5.
2. Vladimir Lotoreichik and Léo Morin, [On shape optimization with large magnetic fields in two dimensions](https://arxiv.org/pdf/2509.08412), Theorem 2 and discussion on page 3.
3. L. G. Makar-Limanov, [Solution of Dirichlet's problem for the equation $\Delta u=-1$ in a convex region](https://api.crossref.org/works/10.1007/BF01405053), Mathematical Notes 9, 52–53 (1971). For the precise concavity statement and attribution see [4].
4. Paolo Salani, [Optimal Concavity for Newtonian Potentials](https://doi.org/10.6092/issn.2240-2829/7795), page 27, The Torsion Problem, equation (1) and following sentence.
