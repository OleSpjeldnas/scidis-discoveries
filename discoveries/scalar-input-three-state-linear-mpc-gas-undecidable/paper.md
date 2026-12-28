# Undecidability of global asymptotic stability for three-state scalar-input horizon-one linear MPC

## Abstract

A scalar quadratic optimization can implement a shift that appends the maximum of finitely many linear forms. We construct such shifts whose global asymptotic stability encodes halting. One fixed number of mixed inequalities suffices across the family. The reduction controls trajectories from every real initial state, including states that encode no valid computation.

## 1. Problem, Prior Work, and Contribution

Löfberg [1, Proposition 11 and Theorem 12] realizes a difference of two vector maxima with six inputs in dimension three. His undecidability theorem permits the inequality count to vary. Section V asks whether a scalar input suffices for a few states or a fixed simple constraint structure suffices. We answer the scalar question by using three consecutive shifts to implement one guarded planar update. The row count stays fixed, although the row coefficients carry program information.

## 2. Setup, Definitions, and Assumptions

Let $m>0$ and take rational $A$ of size $3\times 3$, $b\ne 0$ of length three, $C$ of size $m\times 3$, and vectors $d,h$ of length $m$ with $h\ge 0$. For each $x\in\mathbb R^3$ assume $U(x)=\{u\in\mathbb R:Cx+du\le h\}$ is nonempty. Define
$$
\kappa(x)=\arg\min_{u\in U(x)}(\|x\|_2^2+u^2+\|Ax+bu\|_2^2),\qquad T(x)=Ax+b\kappa(x).
$$
At zero the feasible zero control achieves zero cost. GAS requires $T^k x\to 0$ for every $x$ and, for each $\varepsilon>0$, some $\delta>0$ such that $\|x\|_2<\delta$ implies $\|T^k x\|_2<\varepsilon$ for every integer $k\ge 0$.

## 3. Main Results

<a id="t1"></a>
### T1. Undecidability

There exists a positive $m$ such that every deterministic binary-input Turing machine fails to return a correct Boolean GAS answer on some promised instance with $m$ rows, $b=(0,0,1)^T$, $d_i=-1$ and $h_i=0$ throughout. Divergence counts as failure. Behavior outside the promise is unrestricted.

<a id="t2"></a>
### T2. Reduction to binary inputs

There is a primitive recursive function taking each partial recursive program code $c$ to the canonical bits of a promised instance with a common positive row count and the restrictions above. Its loop is GAS if and only if $c$ halts on zero.

## 4. Method, Construction, and Evidence

### The feedback is well defined

For a feasible witness of cost $B$, every competitor of cost at most $B$ belongs to $[-\sqrt B,\sqrt B]$. Intersecting this interval with the closed feasible set gives a nonempty compact set on which the continuous objective attains its global minimum. The midpoint of distinct feasible minimizers would be feasible and strictly improve the scalar square term relative to its average, while the other terms are convex. Hence the optimizer is unique.

### Realizing a single maximum

Let $\gamma_1,\ldots,\gamma_m$ be rational rows of length three. Use the second and third coordinate projections followed by $2\gamma_1$ as the rows of $A$. Set $C_i=\gamma_i-2\gamma_1$ with the fixed actuator and bounds from T1. Put $G(x)=\max_i\gamma_i x$. Feasibility means $u\ge G(x)-2\gamma_1 x$. The variable part of the cost is $u^2+(2\gamma_1 x+u)^2$, minimized freely at $-\gamma_1 x$. Since $G(x)\ge\gamma_1 x$, the feasible left endpoint is optimal. Thus $T(x)=(x_2,x_3,G(x))$.

### Why three successive updates suffice

[Lift.lean](verification/lean/ScalarMpc/Lift.lean) starts from a guarded planar map. A step sends $(y,z)$ to $(t,H(z,t))$ where $t=F(y,z)$, and requires $J(y,z)=F(y,z)$ with $J\ge F$. The three functions are maxima of affine pieces. After translation and scaling, three groups of linear forms compete in a single maximum with a small additional row $-\lambda(1,1,1)$. For a triple $(x,y,z)$, write $w=x-y-z$. With the scaled functions the first group forms $X=w+p+H(z,p,w)$ for $p=F(y,z,w)$. The next groups implement the implicit guard and the remaining coordinate. The slope and denominator inequalities allow the implicit inequalities to be solved as maxima of linear forms.

When the first group is active and w is positive, the next aligned value of w cannot increase. Equality forces the guarded update. Conversely a guarded orbit can be embedded with w = 1. Small common scales keep the intended group active at each of the three successive phases. This gives an orbit that cannot tend to zero.

The converse must control every starting triple. In Core.lean, positive homogeneity allows a finite trajectory prefix to be normalized by its largest absolute coordinate. The small additional row bounds negative outputs. A late peak forces the first group to be active and w to be large. Propagating this estimate backward in steps of three bounds the whole prefix by a constant times the initial norm. This proves Lyapunov stability. A trajectory failing to converge then has a nonzero compact limit set. Normalize this set by its maximum norm. Its subset maximizing w has positive w and each point there has a three-step predecessor in that subset, by the peak and monotonicity bounds. Nested compact sets yield a trajectory staying there forever. Equality at each aligned step decodes a guarded survivor. This argument needs no assumption that the initial state encodes a program.

### From halting to survival

[SuccessBit.lean](verification/lean/ScalarMpc/SuccessBit.lean) tests bounded evaluation on input zero. The test is primitive recursive and eventual success is undecidable. A single finite counter program enumerates reports e+1 exactly for successful indices e. The construction compiles primitive recursion to counted loops and then to counter operations with bounded addresses and a finite set of continuation labels. [ScanProgram.lean](verification/lean/ScalarMpc/ScanProgram.lean) implements these instructions with gaps between markers. A forward sweep tests a decrement, the return sweep assigns a new blank to the incremented or spare gap, and a blocked expansion starts cleanup. A call with enough room initializes another scan from zero. Short calls cross directly. The report test uses the exact length of the observed gap. The finite rewrite rule sees a bounded window and preserves the unread tails. [ScanRadius.lean](verification/lean/ScalarMpc/ScanRadius.lean) proves this on arbitrary streams.

An uninitialized tape could otherwise sustain a false computation. [ScanProper.lean](verification/lean/ScalarMpc/ScanProper.lean) proves that if a report occurs at time t, all surviving calls have a uniform gap bound K, since enough initial blanks force the fresh computation to reach that report. Conversely a missing report gives a surviving orbit, proved by safety at every finite horizon. [ScanSafety.lean](verification/lean/ScalarMpc/ScanSafety.lean) counts blanks over a bounded number of adjacent gaps, capping each at K+1, even when the next marker never occurs. Ordinary crossings preserve the score bound from below. Expansion gains one unit. Cleanup erases separators, and the next bounded call rules out losing the gain to truncation. Thus the existence of a surviving arrival of score at least j would imply one of score at least j+1, contrary to the uniform bound. [ScanForged.lean](verification/lean/ScalarMpc/ScanForged.lean) brings arbitrary starting modes into this argument. In [ScanFinal.lean](verification/lean/ScalarMpc/ScanFinal.lean), source_scanner gives one fixed finite rule whose absence of an infinite orbit at parameter e+1 is equivalent to the report for e.

The two tape streams admit positional encodings. Finite prefix tests and balanced rewrites give separated domains and paired affine updates. A cyclic sequence of register operations implements these updates. The clock construction enforces its phases using the planar guard. [Uniform.lean](verification/lean/ScalarMpc/Uniform.lean) and [CommonLift.lean](verification/lean/ScalarMpc/CommonLift.lean) choose common clock and lift parameters across the family. A common envelope bounds the varying affine pieces. The resulting list has constant length. [Reduction.lean](verification/lean/ScalarMpc/Reduction.lean) proves a primitive recursive presentation for the actual rational matrices and the equivalence between stability and absence of an infinite machine orbit.

### Binary input and decision

[Binary.lean](verification/lean/ScalarMpc/Binary.lean) lists A row by row, b, then each row of C followed by $d_i$ and $h_i$. A rational is represented by the nonnegative positive and negative parts of its numerator and a positive denominator. ScanReduced.lean reduces the fractions. The canonical code pairs m with the list of triples using Mathlib's natural number encodings, then writes the number in binary, most significant bit first, with a single zero bit for zero. The representation is injective and effectively convertible to ordinary binary rational data. No complexity bound on this conversion is needed.

[ScanBinaryTM.lean](verification/lean/ScalarMpc/ScanBinaryTM.lean) models finite states and a finite alphabet with arbitrary read, halt, write and move tables. The two lists represent the tape on either side of the head with implicit blanks. The right list starts at the scanned square. A halted configuration is fixed. Simulation by a partial recursive Boolean function therefore preserves exactly the possible answers. A correct decider composed with the reduction would decide halting on zero. The final theorems use the canonical bits and the unique feedback, with no supplied correctness hypotheses on an auxiliary encoding or simulator.

## 5. Limitations and Open Questions

The proof extracts no numerical row count. General mixed state-input rows leave open pure input boxes and predicted-state boxes with scalar input, as well as the broader question about simple constraint structures. Fewer than three states remain outside the result. Exact rational data give no conclusion about perturbation robustness, approximate decision procedures or designs with terminal ingredients guaranteeing stability. Conversion to other ordinary binary encodings lies outside the formal proof. No complexity bound is claimed.

No separate nonvacuity witness was tested. T1 itself supplies an instance for every machine without assuming machine correctness. One of the two internal reviewers used the same model as the priority check, so those assessments are dependent. The September 2026 source preprint is recent and concurrent work may exist. The unrefereed preprint [2] concerns gradient descent from a fixed ball in $\mathbb R^4$, a different dynamical system and initial set.

## 6. Provenance, Verification Summary, and References

The study reports internal review and successful Lean kernel and axiom checks. The public sources preserve the proof under the ScalarMpc namespace. The final module derives T1 and T2 using the canonical encoding and the unique optimizer. See [verification instructions](verification/README.md) for replay and the distinction between the checked statements and their interpretation.

### References

1. Johan Löfberg. [The Global Asymptotic Stability Problem for Linear MPC Is Undecidable](https://arxiv.org/abs/2609.09930). arXiv:2609.09930, Proposition 11, Theorem 12 and Section V.
2. Anonymous. [Convergence of Gradient Descent on Strongly Convex Losses Is Undecidable From a Fixed Ball](https://doi.org/10.5281/zenodo.25273199). Zenodo, preliminary preprint, abstract.
