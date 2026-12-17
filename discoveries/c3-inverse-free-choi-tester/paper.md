# Forward-only testing for the third qubit Clifford-hierarchy level

**Discovery** c3-inverse-free-choi-tester · **Research result** · **Published** 2026-12-17 · **Version** 1.0.0

## Abstract

We give a one-sided test of membership in the third qubit Clifford-hierarchy level using $O(1/\varepsilon)$ forward calls, independent of the qubit count. Each trial applies the six-copy Bell-difference stabilizer test to the Choi state of $UP_xU^T$ for a uniformly random Pauli $P_x$. Perfect completeness rests on a phase-square theorem for monomial unitaries. Soundness follows by averaging products of these transpose-paired matrices to bound a Pauli uniformity norm. Lean proves the algebraic results and the moment bounds with explicit premises. The circuit and the derivation of those premises from prior work are given analytically.

## 1. Problem, Prior Work, and Contribution

How many calls to an unknown $n$-qubit unitary $U$ suffice to distinguish exact membership in the third Clifford-hierarchy level from distance at least $\varepsilon$, when the only oracle is a forward call to $U$? The distance used here is phase invariant and based on the normalized trace overlap.

Beigi and Shor's 2008 preprint, published in 2010, proves that every third-level qubit unitary is generalized semi-Clifford. This gives a monomial form between Clifford factors. Gross, Nezami, and Walter's 2017 preprint, published in 2021, gives a six-copy stabilizer test and applies it to inverse-free Clifford testing. Anderson (2024) studies permutation and diagonal structure in the hierarchy, with the general diagonal-factor membership question left open in Appendix A. Hinsche et al. (2025 preprint, STOC 2026) study inverse-free Clifford testing with additional test settings, including tolerant testing. See [Beigi and Shor](https://arxiv.org/html/0810.5108v2), [Gross, Nezami, and Walter](https://arxiv.org/html/1712.08628v3), [Anderson](https://arxiv.org/abs/2212.05398), and [Hinsche et al.](https://arxiv.org/abs/2510.07164).

Bao et al. (2026) give a tolerant third-level tester over prime local dimensions using access to the unitary and its inverse, with $O(1/\varepsilon)$ queries using amplitude estimation. Section 1.2 asks for an efficient inverse-free test. We address exact membership versus far instances in the qubit case with a random-Pauli Choi construction. The algebraic contribution is the phase-square and transpose-product identities, and the soundness argument uses translation-invariant averaging over a Pauli anchor. [Bao et al.](https://arxiv.org/html/2605.26983v1)

## 2. Setup, Definitions, and Assumptions

Let $n$ be a natural number, $q=2^n$, and $x\in\mathbb F_2^{2n}$ label the $n$-qubit Paulis. Take Hermitian representatives $P_x$ for calculations, which differ from Lean's representatives by unit phases and yield the same absolute-valued moments and hierarchy memberships. Write $U^T$ for computational-basis transpose and $U^\dagger$ for adjoint. Define $\mathcal C^{(1)}(n)$ to be the Paulis with arbitrary unit phases, and $\mathcal C^{(k+1)}(n)$ to be the unitaries $U$ such that $UP_xU^\dagger\in\mathcal C^{(k)}(n)$ for every $x$. Write $\mathcal C^{(2)}$ for the Clifford group and omit $n$ where clear. Set
$$
\langle V,U\rangle=q^{-1}\operatorname{Tr}(V^\dagger U),
\qquad \operatorname{dist}(V,U)=1-|\langle V,U\rangle|.
$$

A regular affine action in T1 and T2 consists of affine maps $f_a(y)=A_a y+b_a$ for labels $a,y\in\mathbb F_2^n$, with $A_0=I$, $b_0=0$, $f_af_c=f_{a+c}$, and $a\mapsto b_a$ bijective. The degree of a Boolean function means the degree of its multilinear polynomial over $\mathbb F_2$. Let $P_\pi|y\rangle=|\pi(y)\rangle$ for a permutation $\pi$. The class $\mathcal D_2(n)$ comprises diagonal matrices with entries $\alpha i^{p(y)}(-1)^{s(y)}$, where $|\alpha|=1$, $\deg p\le1$, and $\deg s\le2$. Exponents take values in $\{0,1\}$.

For $j=4,6$ set
$$
M_j(W)=q^{-2}\sum_{a,b\in\mathbb F_2^{2n}}|\langle P_b,WP_aW^\dagger\rangle|^j,\qquad
B(U)=\mathbb E_y M_4(UP_yU^\dagger),
$$
$$
W_x=UP_xU^T,\qquad
p_j(U)=\tfrac12(1+\mathbb E_x M_j(W_x)),\qquad
T=\lceil256L\ln(3)/\varepsilon\rceil,\qquad P_j=p_j(U)^T .
$$

Pauli-label averages are uniform. The Lean trial count is the natural-number ceiling, and the defined query count is $12T$. The formal premises are as follows.

- `BeigiShorThm11 n` says that for every $U\in\mathcal C^{(3)}(n)$ there are Cliffords $C_1,C_2$, a unit-modulus function $d$, and a permutation $\pi$ with $U=C_1(\operatorname{diag}(d)P_\pi)C_2$.
- `GNWStabilityHyp n` says that for every unitary $W$, $0\le M_4(W)\le1$, $M_4(W)=1$ if $W$ is Clifford, $|\langle C,W\rangle|^8\le M_4(W)$ for every Clifford $C$, and some Clifford $C$ satisfies $1-|\langle C,W\rangle|^2\le4(1-M_4(W))$.
- `BaoP4InverseHyp n L` says that $L>1$ and that for every unitary $U$ there exists $V\in\mathcal C^{(3)}(n)$ with $1-|\langle V,U\rangle|^2\le L(1-B(U)^{1/16})$.

## 3. Main Results

<a id="t1"></a>
### T1. Degree from affine differences

For every natural $n$, every regular affine action $a\mapsto f_a$ of the additive group of $\mathbb F_2^n$ on itself, and every Boolean function $g$, if $g(y)+g(f_a(y))$ has degree at most one in $y$ for every $a$, then $g$ has degree at most two.

<a id="t2"></a>
### T2. Degree from coupled phase differences

For every natural $n$, every such action, and Boolean functions $p,s,\gamma$ on $\mathbb F_2^n$, suppose $p(y)+p(f_a(y))=\gamma(a)$ for all $a,y$ and $s(y)+s(f_a(y))+\gamma(a)p(y)$ has degree at most one in $y$ for every $a$. Then $p$ has degree at most one.

<a id="t3"></a>
### T3. The square of a monomial unitary's diagonal factor

For every natural $n$, phase function $d$ on $\mathbb F_2^n$ with $|d(y)|=1$, and permutation $\pi$ of $\mathbb F_2^n$, if $DP_\pi\in\mathcal C^{(3)}(n)$ for $D=\operatorname{diag}(d)$, then $D^2\in\mathcal D_2(n)$.

<a id="t4"></a>
### T4. Clifford transpose product

For every natural $n$ and every $n$-qubit Clifford $C$, $CC^T$ is Pauli up to unit phase.

<a id="t5"></a>
### T5. Third-level transpose products

For every natural $n$, assume `BeigiShorThm11 n`. If $U\in\mathcal C^{(3)}(n)$, then $UU^T$ and $UP_xU^T$ for every Pauli label $x$ are Clifford.

<a id="t6"></a>
### T6. Fourth-moment proxy

For $n\ge1$, real $L$, and $0<\varepsilon\le1/2$, assume `BeigiShorThm11 n`, `GNWStabilityHyp n`, and `BaoP4InverseHyp n L`. The defined query count is $12\lceil256L\ln(3)/\varepsilon\rceil$. For every $U\in\mathcal C^{(3)}(n)$, $P_4=1$ and $P_4\ge2/3$. For every unitary $U$ with $\operatorname{dist}(V,U)\ge\varepsilon$ for all $V\in\mathcal C^{(3)}(n)$, $1-P_4\ge2/3$.

<a id="t7"></a>
### T7. Sixth-moment bounds

For $n\ge1$, real $L$, and $0<\varepsilon\le1/2$ under the three hypotheses in T6, fix a unitary $U$. If $U\in\mathcal C^{(3)}(n)$, then $P_6=1$ and $P_6\ge2/3$. We have $0\le p_6\le p_4$. If $\operatorname{dist}(V,U)\ge\varepsilon$ for all $V\in\mathcal C^{(3)}(n)$, then $P_6\le1/3$. The defined query count is 12 times the defined trial count.

<a id="a1"></a>
### A1. Forward-only tester

For every $n\ge1$ and $0<\varepsilon\le1/2$, the random-Pauli Choi tester uses $12\lceil256L\ln(3)/\varepsilon\rceil$ forward calls to $U$ with no inverse, complex-conjugate, or controlled calls, where $L>1$ is a universal constant from Bao et al. It accepts $U\in\mathcal C^{(3)}(n)$ with probability one. It rejects every unitary $U$ with $\operatorname{dist}(V,U)\ge\varepsilon$ for all $V\in\mathcal C^{(3)}(n)$ with probability at least $2/3$.

<a id="n1"></a>
### N1. Fixing the identity Pauli fails

On one qubit, replacing the random Pauli by the identity in every trial makes the test accept a unitary at positive distance from $\mathcal C^{(3)}(1)$ with probability one.

## 4. Method, Construction, and Evidence

### 4.1 Algebra of the transpose products

The Lean degree proofs in T1 and T2 proceed by induction on $n$. The affine action admits an invariant translation hyperplane and a complementary involution interchanging its two affine slices. In coordinates on the slices, restriction gives the lower-dimensional degree hypotheses. The involution and the difference constraints then control the coefficient of the last Boolean variable. The base case has a one-point domain. The coordinate splitting, restrictions, and degree bounds are in `C3AffineAlgebra.lean`.

For T3, the permutation parts of $(DP_\pi)X^a(DP_\pi)^\dagger$ are the maps $f_a(y)=\pi(\pi^{-1}(y)+a)$. Conjugating diagonal Pauli characters by each of these monomial Cliffords makes their permutation maps affine. Removing the affine permutation from each Clifford leaves a diagonal Clifford, so the ratios $d(y)\overline{d(f_a(y))}$ have diagonal Clifford phase form. Squaring the ratios, using regularity of the action and fixing the value at zero, gives $w(y)=d(y)^2\overline{d(0)}^2=i^{p(y)}(-1)^{s(y)}$. The Boolean components of $w(y)/w(f_a(y))$ satisfy the coupled hypotheses of T2. Once $p$ is affine, the difference of $s$ along each $f_a$ is affine as well, so T1 gives $\deg s\le2$. A diagonal matrix of the resulting phase form is Clifford, as proved by `C3.InD2.toInC2`. In particular its ratios under translations are phases times linear signs, so its conjugations of $X^a$ and $Z^b$ are phased Paulis.

For T4, write $C^\dagger P_x C=\pm P_{x'}$ with Hermitian representatives. Transposing this relation and using $P_z^T=\pm P_z$ gives $CC^TP_x(CC^T)^\dagger=\pm P_x$. Conjugations by individual Paulis are diagonal on the Pauli basis and their joint characters are distinct by nondegeneracy of the symplectic pairing. Thus a matrix that conjugates each Pauli to itself up to sign has Pauli expansion supported at a single label. The coefficient has unit modulus by unitarity.

For T5, let $M=DP_\pi$ in the decomposition of $U$. Clifford factors preserve third-level membership by the hierarchy definition, so $M\in\mathcal C^{(3)}$. Then $MM^T=D^2$ is Clifford by T3. By T4, $C_2 C_2^T$ is a phased Pauli, and
$$
UU^T=C_1\big(M(C_2 C_2^T)M^\dagger\big)(MM^T)C_1^\dagger(C_1C_1^T)
$$
is a product of Cliffords. For each $x$, $UP_xU^T=(UP_xU^\dagger)(UU^T)$ is Clifford.

### 4.2 The three hypotheses in the notation of the tester

**Monomial form.** Beigi–Shor Theorem 1.1 gives a pair of maximal commuting Pauli spans related by conjugation by $U$. Each such span is Clifford-conjugate to the computational diagonal algebra. Indeed the independent commuting Pauli generators extend to a symplectic basis of labels. Take Hermitian representatives $Z'_i$ of the commuting generators and $X'_i$ of their symplectic partners, so the $X'_i$ pairwise commute and anticommute with $Z'_j$ exactly when $i=j$. Signs of the $Z'_i$ can be chosen to fix a joint eigenvector. Applying products of $X'_i$ to it produces an orthonormal joint eigenbasis of all $2^n$ patterns. The basis change intertwines each $X_i,Z_i$ with its counterpart and is therefore Clifford. In these bases $U$ normalizes the diagonal algebra. It permutes its minimal projections and is therefore of the form $DP_\pi$. This gives `BeigiShorThm11 n`. For $n=0$ the form follows directly from unitarity in dimension one. [Beigi and Shor, Definition 1.3 and Theorem 1.1](https://arxiv.org/html/0810.5108v2)

**Fourth moment and Clifford fidelity.** A column of the Pauli transfer matrix of $W$ has squared norm one because conjugation by $W$ preserves the normalized Hilbert–Schmidt inner product. Its entries have modulus at most one, giving $M_4\in[0,1]$. A Clifford has a phased permutation transfer matrix, giving $M_4=1$. Multiplying $W$ by $C^\dagger$ on the left permutes and rephases the transfer rows for any Clifford $C$. Take $A=C^\dagger W$ and expand $A$ in the Pauli basis as $A=\sum_b\widehat A_bP_b$. The diagonal transfer coefficients are
$$
t_a=\langle P_a,AP_aA^\dagger\rangle=\sum_b|\widehat A_b|^2(-1)^{[a,b]},
$$
where $[a,b]$ is the binary symplectic pairing. The uniform average of $t_a$ is $|\widehat A_0|^2$. Keeping the diagonal terms in the moment and applying convexity to $|t_a|^4$ therefore gives $M_4(W)=M_4(A)\ge|\widehat A_0|^8=|\langle C,W\rangle|^8$.

For the remaining stability inequality, set $\psi=|W\rangle\rangle=(W\otimes I)|\Phi\rangle$ with $|\Phi\rangle=q^{-1/2}\sum_y|y,y\rangle$. Let $r=q^2$ be the dimension of the Choi space. For each Hermitian Pauli $Q$ on the Choi space let $v_Q=|\langle\psi|Q|\psi\rangle|^2$. Since
$\langle\psi|P_b\otimes P_a^T|\psi\rangle=\langle P_b,WP_aW^\dagger\rangle$,
the numbers $v_Q/r$ sum to one and $\sum_Q v_Q^2/r=M_4(W)$. The sum-to-one identity is also Parseval for $|\psi\rangle\langle\psi|$ in the Pauli basis. Apply the threshold argument in the proof of GNW Theorem 3.3 directly to this fourth moment. With $\eta=1-M_4(W)$, the $v_Q/r$ mass of the set $S=\{Q:v_Q>1/2\}$ is at least $1-2\eta$, since
$$
\sum_{Q\notin S}v_Q/r\le2\sum_Q(v_Q/r)(1-v_Q)=2\eta .
$$
Two anticommuting Hermitian Paulis have squared expectations summing to at most one. This follows by taking the expectation of their real linear combination with coefficients equal to the two expectations and squaring the combination using anticommutation. Thus $S$ extends, at the label level, to a maximal commuting group $K$ with $r$ labels. In its stabilizer eigenbasis the outcome probabilities $\lambda_j$ obey $\sum_j\lambda_j^2=r^{-1}\sum_{Q\in K}v_Q$, because dephasing is twirling by $K$ and the Pauli expansion retains exactly the $K$ terms. Hence some stabilizer has squared overlap at least $1-2\eta$. This is the fourth-moment threshold step underlying GNW Eq. (3.10). [Gross, Nezami, and Walter, Theorem 3.3](https://arxiv.org/html/1712.08628v3)

When $\eta<1/4$ that squared overlap exceeds $1/2$. A pure stabilizer state has a reduced spectrum flat on a support of power-of-two rank. To see this, write its projector as the average of its signed stabilizer group and take the partial trace, retaining only elements with identity on the traced subsystem. The retained subgroup average on the remaining subsystem is a projector, and elementary rank counting gives rank $q$ divided by the retained subgroup size. A state of Schmidt rank $s$ has squared overlap at most $s/q$ with a maximally entangled state, by projecting the latter onto its first-register Schmidt support and applying Cauchy–Schwarz. The stabilizer found here must therefore have rank $q$, so it is maximally entangled and has the form $|C\rangle\rangle$ for a unitary $C$. Its stabilizer has $q^2$ Pauli labels. Projection of these labels onto the second-register labels is injective, since a maximally mixed first-register reduction rules out a nonidentity first-register-only stabilizer. It is therefore bijective. The identity $(A\otimes B)|\Phi\rangle=(AB^T\otimes I)|\Phi\rangle$ now implies that $C$ conjugates each Pauli to a phased Pauli. Thus $C$ is Clifford, with squared overlap at least $1-2\eta\ge1-4\eta$. For $\eta\ge1/4$ the desired lower bound $1-4\eta$ is nonpositive and any Clifford suffices. This proves the last part of `GNWStabilityHyp n` without equating the fourth moment with circuit acceptance.

**Pauli uniformity norm.** Use Bao et al.'s qubit Pauli derivative $\partial_a A=P_a A P_a^\dagger A^\dagger$ and their nesting identity $\|A\|_{P^k}^{2^k}=\mathbb E_a\|\partial_a A\|_{P^{k-1}}^{2^{k-1}}$. For $k\ge2$, the norm is invariant under unit phases, Pauli conjugation, and multiplication by a Pauli on either side. A phase drops out of the first derivative. Pauli conjugation conjugates each derivative by that Pauli because Pauli commutation phases cancel. Left or right Pauli multiplication changes the first derivative by a unit phase and, for left multiplication, a Pauli conjugation. The phase drops out of the next derivative and conjugation leaves the final trace unchanged. With $\|A\|_{P^2}^4=\sum_b|\langle P_b,A\rangle|^4$ from Lemma 16, nesting gives
$$
\|W\|_{P^3}^8=\mathbb E_a\|WP_a^\dagger W^\dagger\|_{P^2}^4=M_4(W),
\qquad
\|U\|_{P^4}^{16}=\mathbb E_y M_4(UP_yU^\dagger)=B(U).
$$
Here $P_y^\dagger=P_y$ for the Hermitian representatives. Theorem 2 gives `BaoP4InverseHyp n L` with this normalization when $n\ge1$. Its maximizing element exists since each hierarchy level is a closed subset of the compact unitary group. Closedness starts with the finite union of phase circles for the Paulis and follows inductively by the finitely many continuous Pauli conjugation tests. [Bao et al., Definitions 7–8, Eq. (3), Lemma 16, and Theorem 2](https://arxiv.org/html/2605.26983v1)

### 4.3 Moment bounds and amplification

Take $W_x=UP_xU^T$, $\eta(x)=1-M_4(W_x)$, and $\delta=1-p_4(U)=\mathbb E_x\eta(x)/2$. From the stability inequality choose a Clifford $C_x$ and align its phase with $W_x$. With $\|A\|_2^2=\langle A,A\rangle$, this gives
$$
\|W_x-C_x\|_2^2=2(1-|\langle C_x,W_x\rangle|)\le8\eta(x).
$$
For any anchor $x_0$ and any $y$, $W_{x_0+y}W_{x_0}^\dagger$ is $UP_yU^\dagger$ up to phase, since $U^T\overline U=I$ and Pauli labels add under multiplication. Subtract the product $C_{x_0+y}C_{x_0}^\dagger$ by adding and subtracting the mixed product $W_{x_0+y}C_{x_0}^\dagger$. The triangle inequality, unitary invariance, and $(u+v)^2\le2(u^2+v^2)$ give a squared distance at most $16(\eta(x_0+y)+\eta(x_0))$. Absorb the Pauli product phase into this Clifford product, denoting the resulting Clifford by $C'$. For $t=|\langle C',UP_yU^\dagger\rangle|$ we have $1-t\le8(\eta(x_0+y)+\eta(x_0))$, since $\|A-B\|_2^2=2-2\operatorname{Re}\langle A,B\rangle$ for unitaries. Consequently
$$
1-M_4(UP_yU^\dagger)\le1-t^8\le8(1-t)\le64(\eta(x_0+y)+\eta(x_0)).
$$
Average over $x_0$ and then $y$. Uniform measure is invariant under translation by $y$, so $1-B(U)\le256\delta$. If $U$ is far, the inverse hypothesis and $0\le B(U)\le1$ give
$$
\varepsilon\le1-|\langle V,U\rangle|^2
\le L(1-B(U)^{1/16})\le L(1-B(U))\le256L\delta
$$
for the $V$ supplied by that hypothesis. Thus $P_4\le \exp(-\delta T)\le1/3$. On members, T5 makes every $W_x$ Clifford, so $M_4(W_x)=M_6(W_x)=1$. On all unitaries $0\le M_6(W_x)\le M_4(W_x)$ because transfer entries have modulus at most one. This proves the sixth-moment bounds with the same repetition count. The fourth- and sixth-moment arguments are also proved in `C3Main.lean` under the three explicit hypotheses.

### 4.4 A1 circuit identity and query count

In each trial draw a fresh uniform label $x$ and prepare six copies of the same state $(U\otimes U)(P_x\otimes I)|\Phi\rangle$. On these copies run the GNW six-copy Bell-difference sampling test. In that test, Bell measurements on two pairs of copies produce two Pauli labels. Their sum specifies the Pauli measured on each of the last two copies, and the trial accepts when the two signs agree. Run $T$ independent trials and accept exactly when all pass. [Gross, Nezami, and Walter, Algorithm 1](https://arxiv.org/html/1712.08628v3)

Expanding $|\Phi\rangle$ gives $(A\otimes B)|\Phi\rangle=(AB^T\otimes I)|\Phi\rangle$ and $\langle\Phi|A\otimes B|\Phi\rangle=q^{-1}\operatorname{Tr}(AB^T)$. The prepared state is thus $|W_x\rangle\rangle$. On this $2n$-qubit state the GNW acceptance formula is $(1+q^{-2}\sum_Q|\langle W_x|Q|W_x\rangle|^6)/2$, where the ket abbreviates the normalized Choi state and $Q$ ranges over Hermitian Pauli labels. Using $Q=P_b\otimes P_a^T$ up to signs and the trace identity reduces the sum to $M_6(W_x)$. Averaging over $x$ gives $p_6$, and independence gives $P_6$. This applies the sixth-moment bounds using the premises justified in Section 4.2. Each copy makes two forward calls to $U$, and all other operations use known states, gates, or measurements. Six copies per trial give $12T$ calls. [Gross, Nezami, and Walter, Eqs. (3.12) and (3.14)](https://arxiv.org/html/1712.08628v3)

### 4.5 N1 counterexample

Let $R$ be the real one-qubit rotation through angle $\pi/12$, with first row $(\cos(\pi/12),-\sin(\pi/12))$. Then $RR^T=I$. With the usual Pauli matrices $X,Z$, $Q=RZR^\dagger=(\sqrt3/2)Z+(1/2)X$ satisfies $QZQ^\dagger=(1/2)Z+(\sqrt3/2)X$. The latter is outside the phased Pauli set, so $Q$ is outside the Clifford group and $R$ is outside $\mathcal C^{(3)}(1)$. By compactness of that set, $R$ has positive distance from it: zero distance would require a maximizer with normalized trace overlap of modulus one, which by equality in Cauchy–Schwarz would place $R$ in the set up to phase. The identity-only choice produces the Choi state of $I$ every time, so it accepts $R$ surely, including for positive thresholds at most $\min\{1/2,\min_V\operatorname{dist}(V,R)\}$ with $V\in\mathcal C^{(3)}(1)$.

## 5. Limitations and Open Questions

The test is for qubits and uses an exact-membership versus far promise. Tolerant inverse-free testing and analogous guarantees for other local dimensions remain outside this result. The trial count is explicit in terms of the universal $L$ from Bao et al. The package does not select a numerical value.

The Lean implications use three explicit premises. The original automated replay and internal technical review left the precise correspondence of the GNW and Bao formulations to the cited results outside their verified scope. Section 4.2 gives analytical bridges, including the fourth-moment cutoff needed for a maximally entangled stabilizer, hence a Clifford Choi state, and the Pauli-norm exponent. No joint nonvacuity witness is supplied in Lean. The Choi preparation identity and the identification of GNW acceptance with the sixth moment are analytical. The query count in Lean is by definition, and Section 4.4 accounts for the actual oracle calls.

T3 proves the phase-square conclusion $D^2\in\mathcal D_2(n)$. It leaves the diagonal-factor membership question discussed by Anderson open. The related-work assessment was scoped to the cited comparisons, with several recent structural results inspected at abstract level. See [Anderson, Appendix A](https://arxiv.org/abs/2212.05398) and [Aftab](https://arxiv.org/abs/2610.06699).

## 6. Provenance, Verification Summary, and References

The original Lean development used AI assistance and underwent an internal automated clean-room kernel replay. That replay audited six declarations with the standard Lean axioms `propext`, `Classical.choice`, and `Quot.sound`. The public verifier also targets the phase-square theorem explicitly. The original workspace manifest had a package-name mismatch. This edition imports the same proof development under the shared public Lake library with the compatible dependency pins and matching package name.

Two blind internal AI-assisted technical reviews checked aspects of the Choi construction, moment normalization, transpose argument, and soundness calculation, and reported scoped limits. The review status is internally reviewed. The circuit proof and identity-only counterexample are checked by reading the manuscript. See the [verification guide](verification/README.md) for declarations and commands.

| Claims | Evidence | Scope |
| --- | --- | --- |
| T1–T4 | Lean | Boolean degree, diagonal phase square, and Clifford transpose product |
| T5 | Lean | Third-level transpose products with the decomposition premise |
| T6–T7 | Lean | Moment inequalities and amplification with the three explicit premises |
| A1 | Analytical proof | Circuit construction, query count, and link to the hypotheses and moments |
| N1 | Analytical proof | One-qubit example and positive distance |

### References

1. S. Beigi and P. W. Shor, *C₃, Semi-Clifford and Generalized Semi-Clifford Operations*. Quantum Information & Computation 10, 41–59 (2010). [arXiv:0810.5108](https://arxiv.org/html/0810.5108v2)
2. D. Gross, S. Nezami, and M. Walter, *Schur–Weyl Duality for the Clifford Group with Applications: Property Testing, a Robust Hudson Theorem, and de Finetti Representations*. Communications in Mathematical Physics 385, 1325–1393 (2021). [arXiv:1712.08628](https://arxiv.org/html/1712.08628v3)
3. J. T. Anderson, *On Groups in the Qubit Clifford Hierarchy*. Quantum 8, 1370 (2024). [DOI](https://doi.org/10.22331/q-2024-06-13-1370)
4. M. Hinsche et al., *Clifford Testing: Algorithms and Lower Bounds*. Preprint (2025), STOC (2026). [arXiv:2510.07164](https://arxiv.org/abs/2510.07164)
5. Z. Bao, J. Briët, D. Castro-Silva, P. van Dordrecht, and J. Helsen, *On Clifford Hierarchy Testing and Near-Extremizers of Noncommutative Uniformity Norms*. Preprint (2026). [arXiv:2605.26983](https://arxiv.org/html/2605.26983v1)
6. J. Aftab, *A Cohomological Characterization of the Clifford Hierarchy*. Preprint (2026). [arXiv:2610.06699](https://arxiv.org/abs/2610.06699)
