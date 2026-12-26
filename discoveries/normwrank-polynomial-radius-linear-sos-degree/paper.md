# How the norm budget determines sum-of-squares degree for weak rank

## Abstract

A product of two matrices with inner dimension half the target rank cannot equal the identity. How much polynomial degree does it take to certify this contradiction when the factors have a joint norm budget? We determine the degree up to absolute factors throughout the positive excess range. The lower bound compensates for a deficit of column directions by evaluating row polynomials at two points. Matching trace certificates use different parities of Chebyshev polynomials on opposite sides of a transition.

## 1. Problem, Prior Work, and Contribution

Kunisky and Yu [1, Theorem 2.6] give a sufficient hyperbolic-sine inequality for a bounded-degree refutation. Their Theorem 2.9 excludes degrees through $2r+1$ for some sufficiently large budget depending on $n,r$. That existence statement leaves the scale of the budget unspecified. Here we fix half rank and vary the budget continuously. Linear degree requires and suffices to have excess of order at least $n^2$. At excess $n^{3/4}$ the degree is already of order $n^{1/4}$. We claim no independent priority for the upper certificates.

## 2. Setup, Definitions, and Assumptions

Let $X,Y$ be distinct matrices of real indeterminates of size $n\times r$ with $r=\lfloor n/2\rfloor$, and let $t$ be a separate real indeterminate. Write $D=B-2n$. The equations are the entries of $XY^T-I_n=0$ and the scalar equation $\|X\|_F^2+\|Y\|_F^2+t^2-B=0$. A refutation is a polynomial identity
$$
-1=\sum_a p_a^2+\sum_b h_b f_b
$$
where $f_b$ range over the left sides and all coefficients are real.
Degree bounds apply to each equation times its multiplier and to the
sum of squares. Roots have at most half the latter degree bound by
noncancellation of the top squares.

## 3. Main Results

<a id="t1"></a>

### T1. Uniform degree

For all sufficiently large integers $n$, every real $B>2n$ and
$r=\lfloor n/2\rfloor$, the minimum degree of a real SoS refutation of
$$
 XY^T=I_n,\qquad \|X\|_F^2+\|Y\|_F^2+t^2=B
$$
for two $n\times r$ matrices of variables and a scalar variable is
$$
 \Theta(1+F),\qquad D=B-2n,\quad F=\min(n,\sqrt D,D/\sqrt n).
$$
The constants are absolute. In particular the lower bound is $\max(1,10^{-16}F)$. For $B\ge3n$ we have $D/\sqrt n\ge\sqrt D$, so this also implies the weaker bound $10^{-16}\min(n,\sqrt D/\log n)$ for large $n$.

<a id="t2"></a>

### T2. Explicit polynomial budget

For $n\ge200$ and $B=n^{28}$ the degree exceeds $2\lfloor n/100\rfloor$ and hence is at least $n/100$. This quantitative constant requires a separate argument.

## 4. Method, Construction, and Evidence

### Proof of T1

Step numbers and equation numbers are local to each proof.

All constants are absolute. For the lower bound put $s=\min(1,\sqrt{D/n})$,
$K=10^9$, $d=\lfloor10^{-16}F\rfloor$, so $F=\min(n,s\sqrt D)$.
We exclude degrees through $2d$. If $d=0$ this follows immediately
since neither quadratic equation type admits nonzero constant-degree
products and constant squares cannot sum to $-1$. Thus the degree
is at least $\max(1,10^{-16}F)$, retaining in particular the previous
$10^{-16}\min(n,\sqrt D/\log n)$ for $D\ge n$. Assume $d\ge1$
in Steps 1–5 and put $H=K^2d/s^2$.

The proof uses formal orthogonal rows with two directions per row.
There are too few columns for this to be a real assignment. In squared
tensor norms the shortfall appears as signed counts of unused labels.
We compensate by extracting two point evaluations from each available
row, one for each possible direction. A low-degree restriction makes
the combined counts positive. Keeping track of the degrees in each row
also controls the norm constraint.

#### 1. Reduction to formal tensor norms

Set $U=(X+Y)/2$, $V=(X-Y)/2$ and let $W$ list the $2n$ rows of $U,V$.
Average a putative identity for $-1$ under the sign of $t$ and replace
$t^2$ by $B-2\|W\|_F^2$. Even and odd parts of each root give ordinary
squares and squares weighted by $B-2\|W\|_F^2$, with root degrees
at most $d$ and $d-1$ respectively. The remaining terms are multiples
of the row equations with multiplier degrees at most $2d-2$.

Average under simultaneous orthogonal transformations of the $r$ columns
using normalized Haar measure. We detail the invariant algebra needed.
An invariant tensor of order $m\le 2d$ is spanned by pairings (products
of Kronecker deltas on paired slots). Indeed sign changes force each
index to occur evenly. On components with every used index occurring
twice, subtract the corresponding pairing times its component value,
well-defined by permutations. The remaining tensor is zero by downward
induction on the number of distinct indices. For an index occurring
$2s\ge4$ times rotate its basis vector to the normalized sum with an
unused basis vector. Mixed terms vanish by induction or parity and
the two pure terms give $2^{1-s}$ times the old value. There are
enough indices since $r\ge 2d$. This also covers odd order by parity.

Thus invariant scalar polynomials through degree $2d$ are polynomials
in row inner products through degree $d$ (apply the tensor fact to
homogeneous coefficients, symmetrized in variable slots). These Gram
polynomials have no relations in this range. For a homogeneous relation
of degree $j\le d$, substitute a sum of $j$ arbitrary rank-one outer
squares with positive scalar weights, realizable with $r$ columns.
Extract the product of the weights. The polarized form vanishes on
arbitrary rank-one squares, which span the symmetric matrices. Separate
degrees by scaling. This permits arbitrary formal Gram substitution.

For precision about positivity, collect all ordered tensor words in rows
of lengths zero through the root degree bound into a direct sum vector
$Z$. The averaged sum of squares is $Z^T M Z$ with $M$ the average of
the conjugates of a positive semidefinite coefficient matrix. Its positive
square root commutes with the orthogonal action by uniqueness. Hence
each component tensor of $M^{1/2} Z$ is a sum of pairings of input and
output slots applied to row words, by the invariant tensor fact (identify
duals by the Euclidean metric). We have a sum of squared tensor norms.
Apply this separately to both groups. In each tensor of order $k\le d$
a term pairs some output slots by deltas, puts individual rows into
the remaining slots and multiplies by input inner products. Each term
uses at most the root degree bound in row factors, counting inner
products twice. Squaring and contracting gives Gram polynomials, with
each closed delta loop valued at $r$.

Substitute orthogonal rows with squared lengths
$1+x_i$ for $U_i$ and $x_i$ for $V_i$, $1\le i\le n$.
All row equations vanish since $(U+V)(U-V)^T=I$. The weight becomes
$D-4\sum_i x_i$. Write $G$ for any one resulting formal squared norm.
We will construct independent nonnegative $x_i$ such that
$$
 \mathbb E G\ge0,\qquad
 \mathbb E[(\sum_i x_i)G]\le (ns^2/100+40000 Hd)\mathbb E G.       \tag{1}
$$
The coefficient is below $D/4$ since $ns^2\le D$ and
$Hd=K^2d^2/s^2\le10^{-14}D$.
Taking expectations would give $-1\ge0$.

#### 2. A univariate inner product

Take a real symmetric tridiagonal matrix indexed from 0 through $8d+20$,
diagonal zero, with successive off-diagonals
$$
 \ell_m=K\lceil\sqrt{dm}\rceil/s\ (m\ge1),\quad
 b_1=s/100,\quad b_2=\sqrt{\ell_1/s},\quad b_{2m+1}=\ell_m\ (m\ge1),
 \quad b_{2m}=\sqrt{\ell_{m-1}\ell_m}\ (m\ge2).
$$
Use its spectral measure at the first basis vector for $y$ and the law
of $x=y^2$ for each row. With $p_0=1$ and $b_0p_{-1}=0$ the recurrence
$yp_j=b_{j+1}p_{j+1}+b_jp_{j-1}$ gives orthonormal polynomials through
the last index, since applying them to the matrix and first vector
gives successive basis vectors. They have the parity of their index.
In particular $p_{2j}(y)$ give an orthonormal basis in $x$ by degree.
Write $I$ for this polynomial inner product through degree $d$ in $x$,
and $E_z(f,g)=f(z)g(z)$.

We claim $E_0,E_{-1}\preceq1.01 I$. At $y=\mathrm i$ write
$p_j(\mathrm i)=\mathrm i^j a_j$ with $a_0=1,a_1=100/s$ and
$b_{j+1}a_{j+1}=a_j+b_j a_{j-1}$. These numbers also dominate
$|p_j(0)|$ by induction. Put $e_m=\sqrt{s\ell_m}a_{2m}$,
$o_m=\sqrt{s^3\ell_m}a_{2m+1}$ for $m\ge1$. Substitution gives
$e_1=100+s^2/100$, $o_1=100+s e_1/\ell_1$ and for $m\ge2$
$$
 e_m=e_{m-1}+o_{m-1}/(s\ell_{m-1}),\qquad
 o_m=o_{m-1}+s e_m/\ell_m.
$$
Each update multiplies the running maximum by at most one plus
the coefficient of the added term. Since
$\sum_{m=1}^d1/(s\ell_m)\le\int_0^d t^{-1/2}dt/(K\sqrt d)=2/K$
and $s\le1$, both sequences stay below $101\exp(4/K)<102$ through $d$.
Thus $\sum_{m=0}^d a_{2m}^2\le1+2\cdot102^2/K<1.01$.
Cauchy–Schwarz in the even basis proves the claim.
Fix $c=0.94$. In particular $I-cE_z\succeq0.05 I$ for either point.

We need bounds for the form of multiplication by $x$ with several
local inner products $A$. These are $I$, $I-cE_z$, and integration
against the law of $x$ times $w=x^a(1+x)^b$, $a,b\in\{0,1\}$.
Write $J_A$ for insertion of $x$ in that form (for the residual,
$J_I-zcE_z$). Let $P_{A,j}$ denote the quadratic form giving the
squared coefficient at degree $j$ in the $A$-orthonormal basis,
so $A=\sum_{j=0}^d P_{A,j}$. All weighted forms are definite by the
available polynomial degrees in $y$. Then
$$
 J_A\preceq 10000 H\sum_{j=0}^d(j+1)P_{A,j},\qquad
 J_I\preceq s^2 I/100+10000 H\sum_{j=1}^d j P_{I,j}.             \tag{2}
$$
Indeed $\ell_m^2\le4Hm$ and $b_2^2\le2K\sqrt d/s^2$, so
$b_i^2\le4H(j+1)$ through $i=2j+3$. On degrees through $2j+2$
multiplication by $y$ is the sum of two shifts, each of norm at most
$2\sqrt{H(j+1)}$. For $x$-degree $j$, expand $w$ in nonnegative
powers with nonnegative coefficients and apply this to $y^h f(y^2)$
for each power $x^h$, $h\le2$. The ratio $J_A/A$ is at most
$16H(j+1)$ for the integrated forms. For the residual it is at most
$(16H(j+1)+1.01)/0.05$ by the evaluation estimate.
In the degree basis each $J_A$ is tridiagonal by symmetry and
degree, and positive semidefinite since $z\le0$. Its quadratic form
is bounded by three times its diagonal by pairwise Cauchy–Schwarz.
For $I$ the degree-zero diagonal is $b_1^2=s^2/10000$, and
$j+1\le2j$ for $j\ge1$. This proves (2).

#### 3. A counting lemma

Put $M=2n-r$ and $R=c(E_{-1}+E_0)$. Use $N$ row variables,
$n-3d-1\le N\le n$, each with a form $A_i$ equal to $I$ or
$A_* = I-\tfrac12\sum_{j=1}^d P_{I,j}$. Then for $0\le h\le d$ the form
$$
 K_h=\left[u^h\right]\,(1+u)^{-M}\bigotimes_{i=1}^N (A_i+u R)                 \tag{3}
$$
is nonnegative on polynomials of total degree at most $d$. We set
$K_{-1}=0$. Positivity also applies with spectator variables having
positive forms, by expanding in their orthonormal bases.

Use the tensor product of the $A_i$ as reference. In each factor
diagonalize $R$ relative to $A_i$. Eigenvalues $\lambda_i$ belong to
$[0,4]$ by Step 2, and in the unit constant vector the spectral
mean is $2c=1.88$. In the product eigenbasis the scalar entries of
(3) are $C_h=\left[u^h\right]\,(1+u)^{-M}\prod_i(1+u\lambda_i)$.
For $S=\sum_i\lambda_i-M\ge n/8$, they satisfy
$$
 C_h\ge (n/16)^h/h! .
$$
Indeed $C_0=1$, and logarithmic differentiation gives
$h C_h=S C_{h-1}+\sum_{j=2}^h(-1)^{j-1}(\sum_i\lambda_i^j-M)C_{h-j}$.
Inductively $C_{h-j}\le (16d/n)^{j-1} C_{h-1}$ using the successive
ratio bound $l C_l\ge(n/16)C_{l-1}$. Thus the tail in absolute value
is at most $n C_{h-1}\sum_{j\ge2}3\cdot4^j(16d/n)^{j-1}
\le n C_{h-1}/16$, proving that bound.
For all eigenvalues $|C_h|\le (16n)^h/h!$, by majorizing coefficients
by $(1-4u)^{-(N+M)}$ and using $N+M+h\le4n$.

To control the exceptional spectral projection $S<n/8$, decompose a
unit polynomial by its exact subsets of nonconstant factors in the
degree bases. These components are orthogonal and use subsets of
size at most $d$. On each normalized component the untouched constant
factors give independent spectral draws in $[0,4]$ of mean $1.88$.
Even ignoring all touched factors, the expected sum exceeds $M+n/8$
by at least $n/5$ for large $n$. Thus the squared projected norm is
at most $e^{-n/200}$. Indeed a centered draw has log moment generating
function with second derivative at most 4 (variance under exponential
tilt, by the interval length), hence at most $2t^2$ for the function
itself. Use parameter $-1/20$ and Markov's inequality.
There are at most $(en/d)^d$ subsets by expanding $(1+d/n)^n$.
Triangle and Cauchy-Schwarz therefore give squared exceptional mass
at most $(en/d)^d e^{-n/200}$ on the entire unit polynomial. This
times $1+256^d$ is below 1 for large $n$, since $d/n\le10^{-16}$
and $v\log(e/v)$ increases up to 1. Comparing the two coefficient
bounds proves (3).

#### 4. Grouping tensor entries

For a tensor from Step 1, temporarily compute its norm in integer
dimension $m\ge 2n+k$, keeping all coefficients fixed. Put each row
in its own coordinate direction of the prescribed length. Call the
two labels of row index $i$ the $U$ and $V$ labels of $i$, and the
other $m-2n$ labels empty. Expansion by contractions gives a polynomial
in $m$, changing only the loop values. Evaluation at $m=r$ recovers
$G$. Equivalently, sum squares of entries by the partition of the
$k$ output positions into equal-label blocks. Blocks have distinct
labels. Assign some injectively to real labels. The remaining $b$
blocks have empty labels, giving $(m-2n)_{\underline b}$ assignments
(falling factorial), all with the same entry. This formula too is
polynomial, so at $r$ the count is $(-M)_{\underline b}$.
For $k=0$ use the empty partition.

A block assigned an empty label must be even for a nonzero term, since
only delta pairs can occupy it. In any block carrying a real label
the number of individual row factors there has the parity of the
block size. Indeed the remaining positions are paired internally.
Factor out one length per odd block. The entry left is a polynomial
$f$ in the $x_i$ of total degree at most $d$, since remaining lengths
come in pairs and input inner products specialize to zero or squared
lengths. Squaring supplies the weights $w$ of Step 2 for the odd
blocks. For a row index carrying **only one** block, of even size,
substitution of $x_i=z$ with $z=-1$ for $U$ and $z=0$ for $V$
turns that block into an empty one: terms placing any individual
row there have a factor $1+x_i$ or $x_i$ and vanish. All other
terms agree with the entry for an empty label evaluated at the same
point, including any input inner products. This holds simultaneously
on distinct such rows.

In the product expectation of $f^2$, split the local form at each such
single even assignment as $(I-cE_z)+cE_z$. In the evaluation summand
erase that assignment by the preceding identity. Retain every other
assignment, including both blocks whenever both labels of a row
index occur. Call indices with retained assignments active. For each
fixed partition and retained assignment, the active forms are now
$A_i=I-cE_z$ for a single even block and otherwise the integrated
forms with the appropriate odd weights. Let $h$ be the number of
unassigned blocks, all even. Use the polynomial $f$ of this pattern
with all those blocks empty, before evaluating any $x_i$.

The remaining $N$ inactive indices give precisely the form
$$
 h!\left[u^h\right]\,(1+u)^{-M}\bigotimes_{i\ \mathrm{inactive}}(I+uR)         \tag{4}
$$
on this polynomial, tensored with the active forms. Indeed choosing
$l$ distinct indices for erased assignments gives a choice of either
label per index summed by $R$, and $h!/(h-l)!$ injections of these
indices into the unassigned blocks. The other $h-l$ blocks contribute
$(-M)_{\underline{h-l}}$. This counts each expansion once, since
double assignments were never split. As at most $d$ indices are
active, (3) proves nonnegativity group by group.

#### 5. Inserting the norm

In each group insert one $x_i$ and sum over $i$. For active indices
the insertion gives $J_{A_i}$, as the splitting at $z$ subtracts
$zcE_z$ in the retained term. For an inactive index replace its factor
in (4) by $J_I+uc(-E_{-1}+0E_0)$, since an erased assignment
evaluates the inserted variable too. The second term contributes
nonpositively by (3) on the remaining indices at order $h-1$, so
drop it for an upper bound. Applying (2) to the first term is valid
by (3) on the remaining indices at order $h$. Likewise (2) applies
to active indices. Positive form comparisons here can be tensored
with (3) because coefficients after any local linear functional still
have total degree at most $d$ in the remaining variables.

For each inactive index the term $s^2 I/100$ costs at most $s^2/100$ of
the original group, since restoring $uR$ adds a nonnegative form by
(3). To sum all degree costs without a factor of $n$, expand the
original group simultaneously at every inactive index as
$$
 I+uR=(A_*+uR)+\tfrac12\sum_{j=1}^d P_{I,j},
$$
and at every active index as $A_i=\sum_{j=0}^d P_{A_i,j}$.
Call a choice of a projection a tag of degree $j$. Any term with
total tagged degree greater than $d$ vanishes by orthogonality on
each monomial of $f$. Thus at most $d$ inactive indices are tagged
in a surviving term. Every term is nonnegative by (3) on the
untagged inactive indices with $A_*$.

For the bound from (2), a specified active projection selects exactly
the terms carrying that tag. A specified positive-degree inactive
projection with no $uR$ selects twice the terms carrying that tag,
because of the half in the expansion. Thus in each surviving term
the total additional multiplier is at most
$$
 10000 H\left(\sum_{\rm active}(j+1)+
                 2\sum_{\rm inactive\ tagged}j\right)
 \le 10000 H(2d+2d).
$$
Together with the constant costs this proves (1), completing the
contradiction. All estimates use the same constants over the full
real radius range, including where the minimum saturates at $n$.

#### 6. Trace certificates

In this section write $R=D/4$, $M=VV^T$, $A=UU^T$, $C=U^TU$.
Modulo the equations,
$$
 A=I+M,\qquad R=\operatorname{tr}M+t^2/4.
$$
The first comes from symmetrizing $XY^T=I$, the second from
the budget and the trace of the first. Both use constant multipliers.
For any real polynomial $P$, apply cyclicity to each positive power
in $P(z-1)^2$ and compare the constant terms to get
$$
 \operatorname{tr}P(M)^2=(n-r)P(-1)^2+\operatorname{tr}P(C-I)^2.
$$
Here and below trace of a square means trace of the matrix product.
The last trace is SoS by symmetry. Also $RI-M$ is a sum of matrix
squares modulo the equations. For each column $v$ of $V$ use
$\|v\|^2I-vv^T=\sum_{i<j}(v_i e_j-v_j e_i)(v_i e_j-v_j e_i)^T$
and add $t^2I/4$ once. Thus $\operatorname{tr}Z^T(RI-M)Z$
is SoS for any polynomial matrix $Z$ with $n$ rows.

Take $z^2=x/R$. Use the Chebyshev identity
$1-T_k(z)^2=(1-z^2)U_{k-1}(z)^2$, where here $U_j$ denotes
the second kind. It follows by setting $z=\cos\theta$ and using
$\cos(k\theta)$ and $\sin(k\theta)/\sin\theta$, respectively.
The double-angle recurrence $f_{j+1}=2zf_j-f_{j-1}$ gives degree
and parity $j$ for both families. At $x=-1$ take
$z=i/\sqrt R=\cos(\pi/2-iu)$ with $u=\operatorname{asinh}(1/\sqrt R)$.
The modulus of $T_k(z)$ is $\cosh(ku)$ for even $k$ and
$\sinh(ku)$ for odd $k$. Convexity gives
$\sinh(au)\ge a\sinh u$ for $a\ge1$.

**Small slack, $0<D\le n$.** Take $k=1+2\lfloor D/\sqrt n\rfloor$.
Write $T_k(z)=z h(x)$, $U_{k-1}(z)=g(x)$ and $P(x)=x h(x)$.
Then $P(-1)^2=R\sinh^2(ku)\ge k^2$. Multiplying the identity by $Rx$
gives
$$
 Rx-P(x)^2=x(R-x)g(x)^2.
$$
At $M$, the trace of the right side is SoS by taking $Z=g(M)V$.
Adding $Rt^2/4$ gives $R^2-\operatorname{tr}P(M)^2$ modulo the equations.
Yet $(n-r)k^2>D^2/16=R^2$ since $k>D/\sqrt n$.

**Large slack, $D\ge n$.** Take $k=2\lceil\sqrt D/2\rceil$.
Write $T_k(z)=P(x)$ and $U_{k-1}(z)=z h(x)$. Then
$|P(-1)|=1+2\sinh^2(ku/2)\ge1+k^2/(2R)\ge3$.
Now
$$
 1-P(x)^2=x(R-x)h(x)^2/R^2.
$$
Use $Z=h(M)V/R$ to obtain $n-\operatorname{tr}P(M)^2$ as SoS,
while $(n-r)P(-1)^2\ge9n/2$.

In either case adding the trace square at $C-I$ yields a strictly
negative constant modulo the equations. Rescale to $-1$.
All terms have degree at most $2(k+1)$ in the original variables:
the scalar identities have degree at most $k+1$ in $x$, the sandwich
uses one column factor on each side in place of one $M$, and the
budget replacement is quadratic. Replacing $M$ by $A-I$ in each
power telescopes one quadratic difference at a time without raising
degree. Finally the leading $(r+1)$-square submatrix of $XY^T$
has identically zero determinant by multilinearity in its columns
(each lies in the span of the same $r$ columns). Replacing its
columns successively by identity columns telescopes to 1 with
equation products of degree at most $2r+2$. Negating gives the
radius-independent cap. Taking the better certificate proves the
uniform upper bound, including arbitrarily small positive slack.

### Proof of T2

**Special case.** For every integer $n\ge 200$, set $r=\lfloor n/2\rfloor$.
Every real sum-of-squares refutation of
$$
XY^\top=I_n,\qquad \|X\|_F^2+\|Y\|_F^2+t^2=n^{28}
$$
with two distinct $n\times r$ matrices of indeterminates and a scalar
indeterminate $t$ has degree at least $n/100$.

We prove an algebraic lower bound. A signed functional enforcing the
inner products can be negative on individual squares. We choose where
to apply it **after** seeing the entire proposed sum of squares. The key
is to control Taylor coefficients in the remaining columns by the
largest weighted evaluation of the vector of square roots. A rotation
and trace argument bounds the cost of each unrestricted derivative slot
separately. This avoids paying an exponential conditioning cost at each
successive degree.

#### 1. Normalization

Put $d=\lfloor n/100\rfloor$, $\epsilon=n^{-24}$. Divide the variables
$X,Y,t$ by $n^{12}$ and call the new variables $x,y,s$. Write
$N=\|x\|_F^2+\|y\|_F^2$ and $f_{ij}=x_i\cdot y_j-\epsilon\delta_{ij}$
using row vectors. Suppose there is a degree at most $2d$ refutation,
meaning an identity for $-1$ as a sum of squares plus polynomial multiples
of the defining equations, each product and the sum of squares of degree
at most $2d$. The same holds after scaling with equations $f_{ij}=0$
and $N+s^2=n^4$. Each square root has degree at most $d$ since a sum of
squares of nonzero leading forms cannot vanish identically over the reals.

Average under $s\mapsto-s$ and substitute $s^2=n^4-N$. Each square
of $a(s^2)+s b(s^2)$ becomes $a(n^4-N)^2+(n^4-N)b(n^4-N)^2$,
allowing $x,y$ in the coefficients. This gives
$$
-1=\|P\|^2+(1-N/n^4)\|Q\|^2+\sum_{ij} h_{ij} f_{ij}. \tag{1}
$$
Here $P,Q$ list the resulting even and odd parts with the latter
multiplied by $n^2$. Their degrees are at most $d,d-1$, respectively,
and $\deg h_{ij}\le 2d-2$ since the substitution preserves degree bounds.
All vector norms are Euclidean. Write $F=(P,Q)$.

#### 2. Evaluations with spare columns

In any orthonormal basis of the common ambient row space $\mathbb R^r$,
choose $a$ active coordinates and a disjoint set $R$ of exactly $d$
coordinates. Each active coordinate carries an arbitrary column in
$[-1,1]^n$ of either $x$ or $y$, with the other column zero.
The remaining coordinates outside $R$ are zero. On $R$ use variables
$u,v$ for $x,y$. Apply the following linear functional $L_R$ after
this restriction. A monomial has value zero unless every used column
contains exactly one $u$ and one $v$ with equal row indices. In that
case its value for $j$ used columns is
$$
\epsilon^j/(d)_j,\qquad (d)_j=d(d-1)\cdots(d-j+1),\quad (d)_0=1.
$$
Call the resulting evaluation $E$. This scales the auxiliary functional
in [Kunisky and Yu, proof of Proposition 4.1](https://arxiv.org/pdf/2611.05250v1).
For every monomial of degree at most $2d-2$, multiplication by
$\sum_{b\in R}u_{ib}v_{jb}$ gives under $L_R$ exactly its old value
times $\epsilon\delta_{ij}$. A defective column cannot be repaired by
adding a pair. For a valid monomial with $l\le d-1$ pairs only the
$d-l$ unused columns contribute when $i=j$. Active coordinates have
zero cross products. Thus $E(h_{ij}f_{ij})=0$. Also
$E(Ng)=N_0 E(g)$ for $\deg g\le 2d-2$, where $N_0\le an\le n^2$
is the active squared norm, since every squared spare variable kills
the monomial. Both identities hold in every chosen basis.

Maximize $n^{-a}\|E F\|$ over these choices. The parameter sets are
finite unions of compact sets and the maps continuous. If the maximum
is zero take $a=0$. Otherwise any maximizer has $a\le d$. Indeed if
$a>d$, select $d+1$ active columns. The alternating sum over zeroing
subsets of them vanishes since each monomial misses at least one.
Hold the basis and $R$ fixed. Deleting $l$ columns reduces the allowed
unweighted value by $n^{-l}$ relative to the maximizer. The triangle
inequality would give
$$
1\le \sum_{l=1}^{d+1}\binom{d+1}{l}n^{-l}
\le\sum_{l\ge1}((d+1)/n)^l<1.
$$

Fix such a maximizer and let $M=\|EF\|$. Keep its active columns fixed.
In their orthogonal complement of dimension $q=r-a\ge 48d$ temporarily
allow **all** columns to vary. Every extension by $b$ additional active
columns in this complement, in any orthonormal basis there, and with
any $d$ disjoint spare columns there, satisfies
$$
\|E' F\|\le n^b M. \tag{2}
$$
In particular the spare set can change even when $b=0$. Allowing new
bases is essential. Even mixing over assignments in a fixed frame can
fail positivity. For distinct coordinates $l,m$, the square of
$x_{il}y_{il}-x_{im}y_{im}$ has value $-2\epsilon^2/(d(d-1))$
if both are spare and zero otherwise, by the monomial rule. Some pair
is jointly spare with positive probability under any such mixture.

#### 3. Local harmonic representatives

Call the variables on the complement $u,v$ again. On this space
the equations are $g_{ij}=\sum_{l=1}^q u_{il}v_{jl}-\epsilon\delta_{ij}$.
Replace the restriction of each component of $F$ by a polynomial $H$
(componentwise, collectively $H=(H_P,H_Q)$) of no higher degree such that
$$
\Delta_{ij}H=\sum_{l=1}^q \partial_{u_{il}}\partial_{v_{jl}}H=0
\quad\text{for every }i,j.
$$
For existence, make monomials orthogonal with squared norm $\alpha!$
for exponent vector $\alpha$. In each homogeneous degree $m$, the
orthogonal complement to the sum of images of multiplication by
$\sum_l u_{il}v_{jl}$ from degree $m-2$ is exactly the common kernel
of these operators, by taking adjoints on monomials. Split off the
image part and replace its quadratic factors by $\epsilon\delta_{ij}$,
descending in degree. The difference from the input is a sum of $g_{ij}$
times multipliers of degree at most the input degree minus two. Hence
all evaluations in (2) agree on $H$ and the restricted $F$, and likewise
on corresponding component squares by factoring their difference.
This reduction is local to the chosen active columns. In particular the
trace defining harmonicity runs over all $q$ remaining coordinates,
without any derivative in the fixed active columns. The same representative
works throughout (2), since each extension still annihilates the local
equations with all eligible multipliers.

#### 4. A derivative estimate with one slot at a time

For $0\le k\le d$ let $T_k$ be the vector-valued $k$th derivative
of $H$ at zero. Each slot specifies a type ($u$ or $v$), a row, and
a unit direction in $\mathbb R^q$ for that row. Let $D_k(m)$ be the
supremum of its norm when at most $m$ slots are unrestricted and the
other slots are **separated**. This means their directions are members
of one orthonormal basis, with repetitions allowed but no basis vector
shared by the two types. The unrestricted slots may be any unit directions.
Take $T_0=H(0)$ and $D_k=D_k(0)$. We claim
$$
D_k(m)\le n^4 D_k(m-1)\quad(1\le m\le k). \tag{3}
$$

We use the elementary bound that a vector trigonometric polynomial
of degree at most $k$ and sup norm $A$ has derivative of norm at most
$k(k+1)A$. In fact each complex Fourier coefficient is bounded by $A$
by integrating against a unit exponential over a period, and the sum of
absolute frequencies is $k(k+1)$. In particular the derivative at zero
of an ordinary polynomial bounded by $A$ on $[-1,1]$ obeys the same
estimate by composing with sine.

Fix $k,m$ with $1\le m\le k$. It suffices to treat exactly $m$ designated
unrestricted slots since designating more only relaxes the conditions. Set $D=D_k(m-1)$. Leave $m-1$ slots arbitrary, and expand
the last unrestricted direction in the basis of the separated slots.
For a basis term the only difficulty is a collision, say a distinguished
$v$ in direction $e_i$ used by $a_i>0$ separated $u$ slots. Let $W$ be
the supremum of the norm in such collisions **divided by** $a_i$, including
also collisions with types interchanged and all choices of the other slots.
Take zero for an empty class. This is finite by compactness and $a_i\ge1$.

Let $A,B$ be the index sets used by the separated $u,v$ slots, with
multiplicities $a_j,b_j$ respectively, excluding the distinguished slot
and the $m-1$ arbitrary slots. For each fresh index $c$ outside $A\cup B$,
start the distinguished slot at $e_c$. Rotate the separated $e_i$ slots
towards $e_c$ and the distinguished $e_c$ towards $-e_i$ by the same
angle, keeping arbitrary slots fixed. The resulting tensor evaluation
has norm at most $D$ throughout and trigonometric degree at most $k$.
Differentiating at zero gives
$$
\left\| -T_{\rm col}+\sum_{h=1}^{a_i}T_h(c,c)\right\|
\le k(k+1)D,
$$
where $T_{\rm col}$ is the desired collision and $T_h(j,j)$ puts
the $h$th of those $u$ slots and the distinguished $v$ both at $e_j$,
leaving all other slots as in the collision.

For each $h$, $\sum_{j=1}^q T_h(j,j)=0$ by the mixed Laplacian identity
differentiated in the other slots, invariant under orthogonal basis change.
On $j\in A$ the norm is at most $(a_j+1)W$, with the distinguished
$v$ still the exceptional slot. On $j\in B$ it is at most $(b_j+1)W$,
now treating the moved $u$ as exceptional and the distinguished $v$
as separated. The sum of these weights is at most $2k$.
Average the derivative identity over fresh $c$, use the trace to replace
their sum by the negative sum over $A\cup B$, and divide by $a_i$.
Taking suprema, including the symmetric argument, yields
$$
W\le k(k+1)D+\frac{2k}{q-k}W\le k(k+1)D+\tfrac12 W.
$$
Each basis term is thus bounded by $\max(D,2k^2(k+1)D)$.
The sum of absolute expansion coefficients is at most $q\le n$,
so (3) follows for $k\le n/100$. This normalization by multiplicity
is important when many slots use the same direction.

#### 5. From evaluations to Taylor coefficients

For a separated choice of $k$ slots, activate their $b\le k$ distinct
directions with the indicated types. Choose any $d$ other directions
of that basis as spare columns. This is possible since $q\ge48d$.
Evaluate $H$ over the spare variables by $L_R$ in this new frame, leaving
the new active entries as parameters. The resulting vector polynomial
is bounded on the full parameter cube by $n^k M$ by (2). Its indicated
$k$th partial derivative at zero, allowing repetitions, has norm at most
$n^{4k} M$. To see this, use $k$ separate parameters $z_h\in[-1,1]$, inserting $z_h/k$
additively in the entry required by slot $h$ for $k>0$. This stays in
the cube. Apply the univariate estimate of Step 4 once per parameter at
zero, keeping a uniform bound in all remaining parameters at each step.
Multiply by $k^k$ to recover the desired partial derivative. The cost is at most $(k d(d+1))^k n^k\le n^{4k}$.
For $k=0$ simply use (2).

The constant-in-spares contribution to this derivative is precisely
the desired $T_k$ on the separated slots. Each surviving spare monomial
with $j\ge1$ pairs contributes a derivative with $2j$ extra slots.
Its spare exponents are all one, so no factorials are needed. There
are $\binom dj n^j\le n^{2j}$ choices, each of weight at most
$\epsilon^j$. Using (3) only for the extra slots gives
$$
D_k\le n^{4k}M+\sum_{1\le j\le(d-k)/2} n^{2j}\epsilon^j n^{8j}D_{k+2j}.
$$
Let $Z=\max_{0\le k\le d} n^{-4k}D_k$. Thus
$$
Z\le M+\eta Z,\qquad \eta=\sum_{j\ge1} n^{-6j}=1/(n^6-1).
$$
In particular $D_k(k)\le 2 n^{8k} M$ by (3). At the original maximizing
evaluation all complement coordinates outside its spare set vanish.
The same spare expansion for $k=0$ gives
$\|EF-H(0)\|\le 2\eta M$, so $\|H(0)\|\ge(1-2\eta)M$.

#### 6. Contradiction

Put $w=1-N_0/n^4\in[1/2,1]$ and let $J$ be the diagonal matrix with
entries $1$ on the $P$ block and $w$ on the $Q$ block. Apply the original
maximizing evaluation to (1). By Steps 2 and 3 this gives
$$
-1=L_R(H^\top J H)
$$
with non-spare complement coordinates set to zero. The constant term
is at least $\tfrac12(1-2\eta)^2 M^2$. For a surviving monomial with
$j\ge1$ pairs, distribute its $2j$ distinct variables between the two
factors. Each of the $2^{2j}$ terms has absolute value at most
$4 n^{16j} M^2$ by Step 5 and $\|J\|\le1$, with derivatives above
degree $d$ zero. Consequently all nonconstant contributions together
have absolute value at most
$$
4 M^2\sum_{j\ge1}(4n^{2+16-24})^j
=\frac{16}{n^6-4} M^2.
$$
For $n\ge200$ this coefficient is less than $1/8$, while
$\tfrac12(1-2\eta)^2>1/8$. The right hand side is nonnegative even
if $M=0$, a contradiction. Thus the degree exceeds $2\lfloor n/100\rfloor
\ge n/100$ as asserted.

This proves a lower bound for an explicit exponent. It does not identify
the smallest such exponent or establish the full unbounded degree at this
radius. No positivity for every square under a single fixed $E$ was used.

### Finite evidence

The auxiliary program compares the two grouping formulas for two rows at $(2,3)$, including insertion of either coordinate. It enumerates all nondecreasing positive block sizes of total at most six, including the empty profile. Each block receives a distinct used label among four directions or, for even sizes only, an empty label that may repeat. This gives 651 assignments across 30 profiles. Dropping injections changes five profile comparisons. The program also checks rational inequalities, 20 scaled kernels and 101 Chebyshev identities.

## 5. Limitations and Open Questions

Only $A=I_n$ and $r=\lfloor n/2\rfloor$ are covered. The endpoint $B=2n$ is excluded. T1 gives an order of growth with no explicit threshold in $n$. Since $F\le n$, the factor $10^{-16}$ cannot improve on one until $n>10^{16}$. T2 gives a better constant at one budget. Neither argument determines the exact degree or when the determinant cap becomes sharp.

Both proofs are written arguments. The invariant-theory reduction in the first step of T1 is compressed and deserves particular scrutiny. Finite checks cannot establish positivity in all dimensions. Priority remains uncertain. The source preprint was about seven weeks old at publication, the secondary forward-citation search was capped and two potentially relevant minor sources remained unread.

## 6. Provenance, Verification Summary, and References

The explicit polynomial-budget argument preceded the uniform proof. Two internal blind reviews of the uniform argument reported no blocking defect, one with scope qualifications. The accompanying Python program adapts the supporting arithmetic checks to compare the computed totals directly with the recorded values. Neither theorem has been machine-checked.

### References

[1] Dmitriy Kunisky and Xifan Yu. [The sum-of-squares complexity of linear-algebraic principles](https://arxiv.org/pdf/2611.05250v1). arXiv:2611.05250v1, Theorems 2.6 and 2.9 and proof of Proposition 4.1.
