# Sharp Paz Length for Regular Doubled-Spectrum Matrix Pencils

## 1. Introduction and context

Guterman–Laffey–Markova–Šmigoc [1] obtained Paz's sharp length bound $2n - 2$ in the presence of a nonderogatory matrix (each geometric eigenspace has dimension one). Adding elements of $V$ to the generating set preserves all word spaces. Theorem `T1` below treats a different sufficient condition allowing two-dimensional eigenspaces throughout a generic projective line in $V$. The word “sharp” refers to the conjectured bound, with no assertion of attainment in a particular example.

Vorotnikov–Glebskii–Shipova–Afanasev [2, Theorem 1.1] give $(3/\sqrt 2)n-2$ generally and $2n-2$ for $n\le33$ and odd $n\le43$. For context only, their Proposition 8.1 (8.1) with $k=2$ gives $(3/\sqrt 2)(n-3)$ if $2D<n$. For $n=34,36,38,40,42,44$ the values of $2(2n-1)^2-9(n-3)^2$ are respectively $329,281,225,161,89,9$, all positive. Integrality then gives $2n-2$, including 44 by exact arithmetic. Thus only $D=n/2$ could remain in those orders by Section 4.1. The equality of degrees alone controls a generic matrix under failure, without controlling every exceptional parameter. A rank drop could introduce a common factor in the minors in Section 4.2 or destroy the evaluation isomorphism at a limiting point in Section 4.3. Theorem `T1` therefore gives no full resolution through order 44.

## 2. Scope and notation

Length is the least word degree spanning the full algebra, counting the identity at degree zero. The line means $sX+tY$ for independently generic $X,Y$ in $V$, tested at all geometric $[s:t]$. It need not generate on its own. There are no separability, reducedness, factor-count, transversality or reciprocity assumptions.

**Scope.** The full Paz conjecture (length at most $2n - 2$ for all orders, fields and generating sets) remains OPEN. Neither Branch A (general proof) nor Branch B (counterexample) is claimed. T1 leaves open generic pencils with exceptional directions of eigenspace dimension $\ge 3$ and the regime $D < n/2$ for $n \ge 45$, where $D$ is the maximum minimal-polynomial degree in $V$ after scalar extension. It does not settle every order through 44.

The evidence is an analytical hand proof with finite exact regression checks. There is no Lean formalization of T1.

## 3. Main theorem

### T1

For every integer $d\ge1$, every field $F$, and every subset $S\subseteq\mathrm{Mat}_{2d}(F)$ generating that matrix algebra as a unital $F$-algebra, put $n=2d$ and $V=F I+\mathrm{span}_F(S)$. If over an algebraic closure of $F$ a generic projective line in $V$ has every eigenspace of dimension at most two at every parameter, including infinity, then $\ell(S)\le4d-2=2n-2$.

## 4. Proof of T1

### 4.1 Reduction to two equal blocks

Put $L_i=V^i$ (linear span of products), with $L_0=FI$. Since $I\in V$, these are exactly the word spaces through degree $i$. Their dimensions are unchanged on extension of scalars by the matrix rank test. Assume failure and work over algebraically closed constants $K$, extending them further when needed. Put $E=K^n$. Fix $T\ne0$ with $\operatorname{tr}(L_{2n-2}T)=0$, possible since the trace pairing pairs matrix units with their transposes. Failure and this witness persist over every extension.

We give the needed arguments of Vorotnikov–Glebskii–Shipova–Afanasev [2, §7, Lemmas 7.2–7.4 and the upper half of Proposition 7.1] to specify the exact word costs.

**Rank exclusion.** For $X\in L_n$, $XT$ cannot have rank one. Indeed $L_i U$ for any nonzero subspace $U$ grows strictly until it fills $E$, since equality gives invariance under the whole algebra. For $X\in L_{n-1}$, writing $XT=v\phi$ of rank one gives $\phi(Yv)=0$ for $Y\in L_{n-1}$, impossible since $L_{n-1}v=E$. In fact $L_{n-2}v=E$ for each nonzero $v$. Otherwise $F_i=L_i v$ is a complete flag through $i=n-1$ by strict growth. Choose $B\in V$ preserving none of its proper steps, possible since finitely many proper linear subspaces cannot cover a vector space over an infinite field. Then $F_i+BF_i=F_{i+1}$ and $v$ is cyclic for $B$. Consequently $E=Kv+(B-\lambda I)E$ for every $\lambda$. Remove a linear factor $y-\lambda$ from the least monic polynomial killing $T$ under left multiplication by $B$. Its degree before removal is between one and $n$ by Cayley–Hamilton. The remaining polynomial applied to $T$ has nonzero image in the at most one-dimensional eigenspace, contradicting the result through degree $n-1$. Now repeat the trace argument with $Y\in L_{n-2}$ for $X\in L_n$.

Write $U_i=L_i\operatorname{im}T$, $g_i=\dim U_i$. If $P\in L_e$ acts first nontrivially on $U_a$ and $e+a\le n$, then
$$g_j\ge 2+2j\qquad(0\le j\le a).$$
Indeed $g_0\ge2$. Choose a word $w$ of length $a$ with $PwT\ne0$. For $j<a$ split $w=yz$ with suffix length $j+1$. Since $Py$ kills $U_j$, the product factors through $U_{j+1}/U_j$ and has rank at least two.

**Kernel count.** Fix $A\in V$ and call $A-\lambda I$ a shift. Suppose a product $P$ of $s$ shifts kills $U_i$ and no proper subproduct does. If $i\le B$, $s\le B+1$, $i+s\le n+1$, then $\dim(U_B\cap\ker P)\ge2s$.

Induct on $i$. Start at $Q=I$ for $i=0$, otherwise at a shortest subproduct killing $U_{i-1}$. With $e$ its number of factors, the starting kernel inside $U_B$ has dimension at least $2e$ by induction or trivially. Insert the remaining factors successively. In each of the last $\min(s-e,B+1-i)$ steps write $P=CHM$ with current product $M$, next shift $H$ and at most $B-i$ factors in $C$. Some $X\in L_i$ has $CMXT\ne0$ by minimality. Its rank is at least two since $s-1+i\le n$. The image of $CXT$ lies in $U_B\cap\ker(HM)$ and $M$ maps it to rank at least two by commutation. Thus the kernel grows by at least two there. If these steps do not suffice by themselves, $s-e>B+1-i$, so $i>0$ and $Q$ first acts nontrivially at $i$. Since $e+i\le n$, the preceding growth estimate gives $g_{i-1}\ge2i$. Starting with $U_{i-1}$ in the kernel gives at least $2i+2(B+1-i)\ge2s$.

**Shift test.** If a nonzero product $P$ of $s$ shifts satisfies $2s\le n+1$, then for $k\ge0$, $k\ge s-1$, $k+s+\operatorname{rank}P>n$, one has $PU_k\ne0$. Induct on $s$, the empty case immediate. Otherwise suppose $PU_k=0$ and put $B=s-1$. Strict growth gives
$$g_B\le n-\operatorname{rank}P-k+B<2s.$$
Every proper subproduct $Q$ of length $e$ is nonzero and acts nontrivially on $U_{n-e}$ by induction. If it killed $U_B$, the first nonzero action would occur after $B$ but by $n-e$, forcing $g_B\ge2+2B=2s$. Therefore the kernel count applies to $P$ with $i=B$, again a contradiction.

**Degree and block count.** Start with $P=I$ and maintain $2s+\rho\le n$ where $\rho=\operatorname{rank}P$. For $\rho>0$ take $k=n+1-s-\rho\ge s+1$. The shift test gives $X\in L_k$ with $PXT\ne0$. Its image is in the $A$-invariant image of $P$, so the least monic polynomial annihilating $PXT$ on the left under $A$ has degree at most $\rho$. Strip off a factor $y-\lambda$. The resulting nonzero product has cost before $T$ at most $\rho-1+s+k=n$, hence rank at least two. Its image lies in $\operatorname{im}P\cap\ker(A-\lambda I)$. Adjoining that shift lowers rank by at least two and preserves the bound. Termination gives $\deg\mu_A\le d$ for the minimal polynomial of every $A\in V$.

In fact a unique longest block at any eigenvalue would give a rank-one product $P$ by evaluating $\mu_A/(y-\lambda)$, by Jordan form. With $s=\deg\mu_A-1$, the shift test at $k=n-s$ contradicts rank exclusion. In particular wherever eigenspaces have dimension at most two, each eigenvalue has exactly two equal blocks. Equivalently, counting at most twice the largest size at each eigenvalue forces equality in $n\le2\deg\mu_A\le2d$.

### 4.2 Which eigenplanes detect each other?

Take the generic matrix $A$ with independent coordinates in a basis of $V$. Its minimal polynomial $f$ over the rational function field is unchanged by extension (linear dependence of powers). By the hypothesis and §1 its characteristic polynomial is $f^2$, $\deg f=d$. Write
$$f=\prod_i u_i^{e_i},\qquad m_i=\deg_y u_i,$$
with distinct monic irreducibles. We suppress dependence on $A$ or write $f_A,u_{i,A}$. These are polynomials in the coordinates and $y$, homogeneous of total degree equal to their $y$-degree. Indeed factor the monic characteristic polynomial in the polynomial unique factorization domain, using Gauss's lemma. The leading coefficients are units and each factor is homogeneous by comparing lowest and highest total degrees. These factors stay irreducible when enlarging algebraically closed constants. A factorization with new coefficients would solve a finite polynomial system over $K$ with the leading terms normalized, hence would already exist over $K$ by the Nullstellensatz.

Along a generic projective line the polynomial identities $f_A(A)=0$ and $\chi_A=f_A^2$ specialize everywhere. At every point there are paired blocks, so $f_A$ is still the minimal polynomial. For any monic divisor $h$ formed from the factors, of degree $m$, $E_h=\ker h(A)$ has dimension $2m$ even at collisions, by counting the two chains at each root. On this space the operator consists of two copies of multiplication by $y$ modulo $h$, as follows by splitting into the root powers and using the Chinese remainder theorem.

**Widths.** For a rectangular homogeneous matrix $G$ of degree $m>0$ on a projective line of constant rank $a$, let $c,b$ be the degrees of primitive homogeneous tuples of maximal exterior coordinates (Plücker coordinates) of its right and left kernels. Then
$$c+b=ma.$$
Indeed the matrix of $a$-minors is the exterior power of a rank-$a$ map, hence has rank one. Its column and row directions are the exterior coordinates of image and row space, respectively, which by complementary indices and fixed signs give the left and right kernel coordinates (expand a determinant in complementary columns). Divide a nonzero column and row separately by their polynomial gcds. The minors matrix is their outer product times a rational scalar. No irreducible denominator can remain since each tuple is primitive. This scalar polynomial has no projective zero by constant rank, hence is constant over algebraically closed constants. For rank zero use the empty minor. The same argument shows the canceled tuples represent the kernels everywhere.

For square size $n$ let the right kernels span a fixed space of dimension $P$. Restricting the domain to it leaves right kernel degree $c$ unchanged, since the fixed embedding on exterior powers has a fixed left inverse. The new rank is $P-(n-a)$, so $P\ge n-a+c/m$. Dually the left span has dimension at least $n-a+b/m$. Spans are unchanged on deleting finitely many parameters because linear containment is closed in the minor charts.

For $G=u_i(A)$ on our line set $x_i=m_i+c_i/m_i$. The right and left spans have dimensions at least $x_i+m_i$ and $n-x_i+m_i$, respectively. Thus for $x_k\ge x_j$ the left kernels for $j$ do not annihilate the right kernels for $k$ at independent parameters. This also holds for independent generic elements of $V$. An identity of annihilation there would specialize on the line wherever the kernel ranks persist, using bases obtained by inverting nonzero minors.

**Passage to eigenplanes.** On the irreducible hypersurface $u_i(A,\lambda)=0$ set
$$R_i(A,\lambda)=\left(\frac{f_A(y)-f_A(\lambda)}{y-\lambda}\right)(A).$$
At generic points its image and row space are the right and left eigenplanes by the paired blocks. More explicitly, the polynomial kills the other primary parts, and on each of the two blocks at $\lambda$ it is the highest nonzero power of the nilpotent part times a unit. Their constant spans contain, after scalar extension, the corresponding generic kernels of $u_i(A)$. To see this take a constant row annihilating the images on a dense open. It kills the eigenplane, hence on $\ker u_i(A)$ kills the divided difference of $u_i$ at $\lambda$, since the latter maps into that plane. This restricted expression in $\lambda$ has degree at most $m_i-1$ with leading coefficient the restricted row. In a kernel basis over the rational function field, independence of $1,\lambda,\ldots,\lambda^{m_i-1}$ forces that row to vanish there. Transpose for left kernels. This argument uses field degree even for inseparable factors.

Consequently for independent generic target and source points,
$$R_j(A,\mu)R_k(X,\lambda)\ne0\qquad(x_k\ge x_j). \tag{1}$$
Indeed identically zero products would give annihilation of the constant spans by density of closed points on both hypersurfaces. Their product is irreducible by persistence under extension of constants, so nonvanishing holds generically. Each geometric root over a generic matrix gives a generic point, since evaluation embeds the corresponding root field. In particular, with $X,\lambda$ fixed generically and $A$ independently generic, a frame onto the source plane has full height on the $j$ primary component of $A$. In detail, if its annihilator under $A$ over the rational function field lacked the full exponent $e_j$, it would divide $f/u_j$. Then $f/(y-\mu)$ would also kill the frame, contrary to (1). Here and below we may first enlarge constants to the algebraic closure of the source field. No geometric root count replaces field degree.

### 4.3 Two-column maps and their stable spaces

Use $B=K^2$ as input plane. Say a subspace $H\subseteq\operatorname{Hom}(B,E)$ is rank-one-free if every nonzero member is injective, also after extending scalars. Over algebraically closed constants this persists by the polynomial minor equations and the Nullstellensatz (normalize a nonzero entry to one). For a paired matrix $A$, the largest subspace of $H$ stable under left action by $A$ is given by
$$A^i C\in H\quad(0\le i<d),$$
by reduction modulo $f$. To restrict it to $E_h$ impose also $h(A)C=0$. Denote this space by $\mathcal S_h(H,A)$.

Every stable subspace $M$ of $H$ is cyclic for $A$. Indeed at a given eigenvalue any nonzero eigenmap is an isomorphism onto the same eigenplane. Two independent ones would yield a nonzero singular combination by taking an eigenvalue of their change of basis over an algebraic closure. Thus there is at most one Jordan block per eigenvalue on $M$, proving cyclicity by the Chinese remainder theorem. A generator over an infinite field before splitting exists too, since the determinant of the power basis is a nonzero polynomial. Moreover
$$M\otimes B\longrightarrow E,\qquad C\otimes v\longmapsto Cv$$
is injective. A nonzero kernel after splitting would contain an eigenvector since evaluation intertwines the operators. Such a vector must be $C\otimes v$ by the one-dimensional eigenspace on $M$, impossible. Thus $\dim M\le d$. If $M$ is killed by $h$, its dimension is at most $\deg h$, and equality implies it is all of $\mathcal S_h(H,A)$ and evaluates isomorphically onto $E_h$. In particular if a cyclic space of polynomial $p$ lies in $H$, its subspace killed by $h\mid p$ is the full $\mathcal S_h(H,A)$, of dimension $\deg h$ by the model $K[y]/p$.

When this equality holds at independent generic $A$, the spaces for that $h$ vary regularly on an open neighborhood of a generic point. Their equations above are polynomial and Gaussian elimination with a nonzero maximal minor gives regular bases there. On a generic projective line they extend to stable spaces of the same dimension at **all** parameters. Take exterior coordinates of a rational basis, clear denominators, homogenize to a common degree and cancel common factors. The tuple has no common zero on the projective line. On each chart of a nonzero coordinate the basis normalized to have that row minor equal to the identity matrix is regular by minor ratios. Stability, membership in $H$ and annihilation by $h$ persist by these equations, using local affine representatives of the pencil. Thus equality and evaluation still hold by the dimension argument. This also proves agreement with the original kernel construction wherever it is regular. Scaling the pencil scales $A$ and the spectral coordinate together and does not change these subspaces.

### 4.4 Constructing sources at every depth

Let $g=\prod_i u_i^{a_i}$ be the least monic polynomial with $g_A(A)T=0$ at a generic $A$. It divides $f$, has positive degree and is unchanged by scalar extension, by dependence of the matrices $A^iT$. Put $r=d-\deg g$, $N=d+r+1$. Order the active indices ($a_i>0$) by decreasing $x_i$, resolving ties arbitrarily.

Fix a generic matrix $X$, an active $k$, and a geometric root $\lambda$ of $u_{k,X}$ of multiplicity $l$ in that factor. Work over algebraically closed constants containing these data. Set $s=l a_k$, $R=K[\epsilon]/(\epsilon^s)$ and $z=\lambda+\epsilon$. Here $K$ denotes the enlarged constant field. The following construction also explains our use of eigenframes over nonreduced rings.

On the two chains of $E_{g_X}$ for $\lambda$, take top vectors $v_1,v_2$ of length $s$. The columns
$$\sum_{i=0}^{s-1}\epsilon^i(X-\lambda I)^{s-1-i}v_j\qquad(j=1,2)$$
form a free basis $C(\epsilon)$ of $\ker(X-z)$ over $R$ in $E\otimes R$. Indeed a solution is killed by $(X-\lambda I)^s$, hence belongs to these chains, and comparison of successive coordinates in a chain leaves exactly one free coordinate. Any other basis differs by an invertible matrix over $R$. We always allow such a choice. The divided difference
$$Z=\left(\frac{g_X(y)-g_X(z)}{y-z}\right)(X)T=C(\epsilon)D(\epsilon)$$
has this factorization since $g_X(z)=0$ in $R$ and $(X-z)Z=0$. Its reduction is nonzero by minimality of $g_X$ even after splitting, and of rank two by §1 since its image lies in the eigenplane and its cost before $T$ is at most $\deg g-1$. Hence $D(0)$ is onto $B$.

The $R$-span of $L_N C(\epsilon)$ lies in a free direct summand $H'$ of the ambient two-column maps over $R$ whose reduction is rank-one-free. To prove this, take any element with first nonzero coefficient $M$ at order $i<s$. Right multiplication by $D(\epsilon)$ gives coefficient $MD(0)$ there, in $L_{2d}T$ since
$$N+\deg g-1=2d=n.$$
It has the same rank as $M$, hence rank two. All possible leading coefficients together with zero form a vector space, obtained by shifting each to order $s-1$ and taking that coefficient in the intersection with $\epsilon^{s-1}$ times the ambient module. For a generating matrix of the submodule, pivot a nonzero entry of least order, divide out its unit factor and clear its row and column since it divides every other entry. Iteration in the remaining rectangle gives generators $\epsilon^{i_j}v_j$ for part of an ambient basis $v_j$, with $i_j<s$. Their unsuppressed span $\sum Rv_j$ is the desired $H'$, as its reduction is precisely that leading space. In particular $L_N C(0)$ is rank-one-free over the field.

For the first active index choose once and for all such a generic source plane with frame $U=C(0)$ and set $H=L_N U$. For independently generic $A$ take the least monic polynomial $p$ killing $U$ under $A$ and put
$$\mathcal S=K[A]U,\quad t=\deg p,\quad u=t-\deg g,\quad q=f/p,\quad b=d-t+1=r-u+1.$$
Here and below linear spans and dimensions are taken over the current field of parameters as needed. We have $p\mid f$. By (1) it contains the full powers $u_j^{e_j}$ of **every active** $j$, hence $g\mid p$. In particular $u\ge0$. The space $\mathcal S$ has dimension $t$, lies in $L_{t-1}U\subseteq H$ and equals $\mathcal S_p(H,A)$. Write $\mathcal S_h$ for its subspace killed by $h\mid p$. As $A$ varies we use the same factor exponents in $p$ and its divisors. All later generic matrices are independent of this initial source.

### 4.5 A constant projective change of frame

Here is the comparison needed to transport chains. On a generic projective line write $A$ for the moving matrix. Let $h\mid p$ have degree $m>0$. The stable spaces $\mathcal S_h$ of §3 are available everywhere. Let $H'$ be fixed along the line as in §4, over $R=K[\epsilon]/(\epsilon^s)$, with constants enlarged as necessary. Suppose over the function field of the line there is a map $P$ into $E_h$ over $R$ with all powers $A^iP$ in $H'$ whose reduction generates a space of dimension $m$. Then there exists one $D\in\mathrm{GL}_2(R)$ up to unit scalar, independent of the line parameter, such that
$$\mathcal S_h D\subseteq H'$$
over $R$ everywhere on the line.

**Local equations.** Near each parameter choose a cyclic generator $C$ of $\mathcal S_h$ by taking a combination of a regular basis cyclic at that point, and shrinking where the power basis minor stays nonzero. Write $h(y)=y^m+\cdots$ in that chart. Work over the algebra of the monic relation $h(z)=0$, retaining its nilpotents and adjoining $R$. Define
$$F(z)=\left(\frac{h(y)-h(z)}{y-z}\right)(A)C.$$
Its columns form a free basis of $\ker(A-z)$ there. Indeed any eigenvector belongs to $E_h$ since $h(z)=0$. The kernel defining $E_h$ commutes with base change locally by an invertible rank minor and vanishing of larger minors. In the evaluation basis $A^i C$ on both columns, solving $(y-z)v(y)=0$ modulo $h(y)$ gives $v(y)$ equal to its top coefficient times the divided difference, by monic division and cancellation of the monic $y-z$. The same reasoning applies over the generic base with $P$ in place of $C$, since its reduced power basis evaluates isomorphically by §3 for the reduction of $H'$. The lifted evaluation determinant is a unit, and $h(A)P=0$. Thus generically over the entire spectral algebra there is an invertible matrix $D(z)$ solving
$$F(z)D(z)\in H'.$$
Indeed use the two eigenbases, the second built from $P$.

These are linear equations on four entries after projection to a fixed free complement of $H'$. Every four-rowed minor vanishes generically, since an invertible solution has entries generating the unit ideal (apply the adjugate to each square subsystem). The minors vanish everywhere, because the spectral algebra with $R$ is free over the base chart by monicity and so injects into its generic localization. At each closed spectral point after reduction there is consequently a nonzero solution. It must be invertible by rank exclusion in the reduction of $H'$ and injectivity of $F$. Two independent solutions are impossible by eigenvalue subtraction. Thus the coefficient matrix has rank exactly three there. A unit three-rowed minor locally solves three variables in terms of the fourth, and all other equations follow from the vanishing four-rowed minors. Normalizing that free variable to one gives an invertible matrix locally, after shrinking. This proves projective uniqueness over the full ring, including infinitesimal parameters.

Changing cyclic generator replaces $C$ by $a(A)C$ for a polynomial $a$ and multiplies $F(z)$ by the unit $a(z)$, since multiplication by $a$ changes one power basis to another. Coordinate rescaling multiplies the divided difference by the corresponding unit of weight $m-1$. Hence these local solutions agree projectively.

**Constancy.** Each ratio $D_{ij}D_{kl}/\det D$ is a globally regular function on the spectral equation with $R$. Such functions are exactly $R$. Indeed on the chart with coordinate $v$ write the unique expansion $\sum_{i<m}a_i(v)z^i$ with polynomial coefficients in $R[v]$. At infinity use $v'=1/v$, $z'=z/v$. Regularity requires $v^i a_i(v)$ to be polynomial in $1/v$, so only the constant term with $i=0$ survives. This uses uniqueness of the monic power basis on both charts, also with nilpotents. Choose an entry of $D$ nonzero at one reduced point. Its square divided by the determinant is a unit constant, hence that entry is locally a unit everywhere. Dividing the other ratios by this one gives all normalized entries in $R$. This is the asserted single projective change. Finally the coefficients of $F(z)$ in descending powers of $z$ are $C,AC,\ldots,A^{m-1}C$ up to a unit triangular transformation, by expanding the divided difference. Membership of $F(z)D$ in $H'$ therefore gives the claimed containment for the whole stable space.

**Exhaustion.** At a generic parameter all maps into $E_h$ whose powers belong to $H'$ lie in the $R$-span of $\mathcal S_h D$. Modulo $\epsilon$ this follows from the dimension bound of §3 and equality for the displayed space. Subtract a lift in that span. At each subsequent order the leading coefficient again satisfies the reduced conditions because $H'$ is a direct summand and $h(A)$ is constant in $\epsilon$. Subtract the corresponding lift times that power of $\epsilon$ and iterate to order $s$. This proves the assertion without assuming flatness of an arbitrary solution kernel.

### 4.6 One-sided alignment

For each active $k$, each active $j$ at or after $k$, and $W\in L_b$, we claim that
$$\pi_j W\mathcal S_{u_k^{a_k}}\subseteq\mathcal S_{u_j^{e_j}}, \tag{2}$$
where $\pi_j$ is the primary projection of the generic $A$ (a polynomial in $A$ by the Chinese remainder theorem). Multiplication by $q(A)$ preserves this containment.

First choose $X$ independently generic of $A$ and of the fixed $H$, and use the source space $\mathcal S_{u_{k,X}^{a_k}}(H,X)$ at $X$ on the left of (2). At each geometric root $\lambda$ of $u_{k,X}$ use the truncation of §4. Choose the frame $C(\epsilon)$ **inside** this stable space coefficientwise. Explicitly on its $\lambda$ chain of length $s=l a_k$ take a cyclic top map $C_*$ and use
$$C(\epsilon)=\sum_{i=0}^{s-1}\epsilon^i(X-\lambda I)^{s-1-i}C_*.$$
The evaluation isomorphism of §3 makes its columns exactly the paired basis construction of §4. Its coefficients span the chain. Form $H'$ as there, fixed once $X,\lambda$ and this frame are chosen. In particular $C(\epsilon)\in H'$.

Take $h=u_k^{e_k}u_j^{e_j}$ if $j\ne k$, and only $u_k^{e_k}$ otherwise. Use the line with endpoints $X$ and $A$. This line is generic over the constants of $H$, since the two endpoints were chosen independently over those constants. Its moving point $Y=X+vA$ with variable $v$ is generic even over the enlarged source constants containing $X,\lambda,H'$ prior to choosing $A$. In fact the change from $(A,v)$ to $(Y,v)$ is rationally invertible for $v\ne0$. Thus the full-height test (1) applies to both selected factors for $C(0)$ at $Y$, before adjoining further constants to study the line. The resulting power ranks persist after all extensions. This distinction avoids any irreducibility assumption on factors after restricting to a particular line.

Let $P$ be the projection of $C(\epsilon)$ onto the sum of the selected primary components of $Y$. Its reduction has least polynomial $h$ by full height on each and coprimality. Every power of $P$ under left action by $Y$ belongs to $H'$ since the projecting polynomial times a power reduces modulo $f_Y$ to degree at most $d-1$. Thus §5 applies. At the endpoint $X$ the spaces for $H$ are regular by §3, as $X$ is generic over $H$ and their defining equations do not use $H'$. Their extensions along this line agree with those spaces. In particular the coefficients of $C(\epsilon)$ lie in the $h_X$ space. The constant change $D$ therefore satisfies $C(\epsilon)D\in H'$ there, while $C(\epsilon)$ itself is in $H'$. The equations $C(\epsilon)D_0\in H'$ on four entries have a unit three-rowed minor, since on reduction the identity solves them and any independent solution yields a singular nonzero combination. Solving with that minor over $R$ gives only scalar multiples of the identity. Thus $D$ is projectively the identity. This argument specializes only a regular family for $H$ while keeping $H'$ fixed.

At the other endpoint $A$ the same containment holds, and exhaustion holds there by the identical reduction argument, since $\mathcal S_h$ has full dimension there. All powers of $\pi_j W C(\epsilon)$ are in $H'$ by reduction of the polynomial to degree $d-1$ and
$$d-1+b\le d+r+1=N.$$
The projection has image in $E_h$, so its coefficients belong to $\mathcal S_h(H,A)$ by exhaustion with identity change, and hence to its $j$ part. Taking all roots gives the claimed inclusion with input at $X$, since the chains span the entire input including inseparable multiplicities.

Finally fix generic $A$ and specialize the input $X$ to $A$. The inclusion just proved is a linear containment in a fixed target for each fixed $W$ (a basis of $L_b$ suffices). It holds over the generic input field by descent of linear equations after the root extension. The input has a rational basis by the kernel equations of §3 with a nonzero maximal minor at $A$. Applying the fixed linear conditions to that basis gives rational identities regular there. Substitution proves (2). No primary projection at a collision is specialized in this step.

### 4.7 Paying for the other components

In the chosen order prove
$$q(A)L_b\mathcal S_{u_k^{a_k}}\subseteq\mathcal S.$$
Let $G$ be the sum of earlier input spaces, $c=\dim G=\sum_{\text{earlier }i}m_i a_i$. The quotient $\mathcal S/G$ is cyclic of dimension $t-c$ generated by the class of $U$. Thus any current input $C$ is $h_0(A)U$ modulo $G$ with $\deg h_0\le t-c-1$. Set $M=q(A)WC$ with $W\in L_b$. The error from $G$ after this operation belongs to $\mathcal S$ by induction and stays there under powers of $A$. For $0\le i<c+u$, $A^iM\in H$, because the representative costs at most
$$(t-c-1)+b+(d-t)+(c+u-1)=d+r-1.$$
Here $b=d-t+1$ and $u=t-\deg g$. If $c+u=0$ this range is empty.

Now $p(A)M=0$ since $pq=f$. On each active component at or after $k$ the projection already belongs to $\mathcal S$ by (2). In the quotient of all two-column maps by $\mathcal S$, the class of $M$ is therefore killed by the product of the powers in $p$ on earlier active and all inactive factors. Its degree is at most $c+u$, since $c$ counts the earlier exponents in $g$ with their degrees and $u=\deg(p/g)$ counts all excess powers. Monic reduction modulo this product gives every power of $M$ in $H$, with errors in $\mathcal S$. For the empty product $M$ is already in $\mathcal S$. Thus $M\in\mathcal S_p(H,A)=\mathcal S$, completing the induction.

The inputs just processed sum to $\mathcal S_g$. Modulo it every member of $\mathcal S$ has a representative of degree less than $u$ on $U$ by cyclicity, with nothing left if $u=0$. Applying $W$ to a representative costs at most $b+u-1=r$. After left multiplication by $q(A)$ and any power of $A$, reduce that left polynomial modulo $f$ to degree at most $d-1$. The results are in $H$ and killed by $p(A)$. The processed error is already in $\mathcal S$. We conclude
$$q(A)L_b\mathcal S\subseteq\mathcal S. \tag{3}$$

### 4.8 Growth and contradiction

Maintain an $A$-stable space $\mathcal S'$ in $H$ containing $\mathcal S$, of dimension $t+w$, satisfying
$$\mathcal S'\subseteq L_{t+w-1}U,\qquad \mathcal S'\subseteq L_w\mathcal S.$$
Start with $w=0$. By §3, $t+w\le d$. If $V\mathcal S'\subseteq\mathcal S'$, evaluation at any fixed nonzero vector of $B$ gives a nonzero invariant subspace of dimension $t+w\le d<n$ by injectivity, contradicting generation. Choose $M\in V\mathcal S'$ outside $\mathcal S'$. Since $w+1\le b$, (3) gives $q(A)M\in\mathcal S$. If $q=1$ this is already impossible. Otherwise through power $d-t-1$ the cost from $U$ is at most
$$t+w+d-t-1=d+w-1\le d+r-1,$$
using $w\le d-t\le r$. All higher powers remain in $H$ by reduction modulo $q$ with errors in $\mathcal S$.

Let $m$ be the degree of the least monic polynomial killing the class of $M$ modulo $\mathcal S'$. It is positive and at most $\deg q$. Adjoin $M,AM,\ldots,A^{m-1}M$. These maps are independent modulo $\mathcal S'$ and their span together with $\mathcal S'$ is stable by the defining relation. They cost at most $t+w+m-1$ from $U$ and $w+m$ from $\mathcal S$. Thus both bounds persist with $w$ increased by $m$. Strict growth within dimension $d$ cannot continue, contradicting failure. This proves T1 over the extended field and hence over $F$. $\square$

## 5. Illustrative arithmetic for the regression script

Over the prime field of order $1000003$ use $d=17,\ldots,22$ sites of dimension two indexed from zero. Put $A_{kk}=kI_2$ with no other blocks, $B=A^2+R$. Give $R$ blocks $R_{0k}=I_2$ for $k>0$, $R_{1k}=H_k$ for $k\ge2$, reverse blocks their classical adjugates, all other blocks zero. Take
$$H_2=\begin{pmatrix}0&0\\1&0\end{pmatrix},\qquad
H_k=\begin{pmatrix}k&1\\0&k\end{pmatrix}\quad(k\ge3).$$
For these examples the maximum minimal-polynomial degree is $d$. Indeed all linear combinations are self-adjoint for the alternating form described below. The cyclic space of any vector is isotropic since pairing two powers on that vector transfers both powers to one side, and self-adjointness and skew symmetry give zero in odd characteristic. An isotropic space has dimension at most $d$ by containment in its orthogonal complement, and a vector of maximal cyclic degree exists by combining top vectors for the largest blocks at distinct eigenvalues. The diagonal $A$ attains $d$.

The site projections are polynomials in $A$ by interpolation. Products through sites $0,k,1,0$ yield $H_k$ in the site-zero corner (in matrix order $R_{01}R_{1k}R_{k0}$). The four blocks $I,H_2,H_3,H_2H_3$ span all two-square matrices by the rank check, and the identity links transport them to all site pairs. Thus these examples generate.

To check regularity over the algebraic closure, scalar shifts are immaterial. For nonzero coefficient of $B$ scale to $zI-xA-B$. Among interior sites $k\ge2$ at most two scalars $z-kx-k^2$ vanish, by the quadratic equation in distinct site labels. Eliminate the nonzero interior blocks by row and column operations. With no vanishing scalar, the remaining four-square matrix has off-diagonal block $-I-\sum_k\operatorname{adj}(H_k)/(z-kx-k^2)$ with nonzero lower-left entry from site 2 alone. Its rank is even because the original matrix becomes skew-symmetric on multiplication by the block diagonal standard alternating form (use $JH=\operatorname{adj}(H)^tJ$ for the two-square form $J$), and the eliminated rank is even. An alternating matrix has even rank by successively splitting off a nonsingular paired plane. Hence the remainder has rank at least two. With one zero scalar the remaining six-square matrix has an invertible four-square submatrix on that site and site zero by the identity links and zero site diagonal. With two zero scalars the coupling to the two hubs is invertible by block subtraction since each $H_i-H_j$ is invertible, as checked. The reverse coupling is invertible by the form, so the eight-square remainder with zero interior corner is invertible. In every case nullity is at most two. The direction $A$ itself is immediate. A generic line in the three-dimensional span avoids the scalar point, so the condition follows.

## References

1. A. Guterman, T. Laffey, O. Markova and H. Šmigoc, [A resolution of Paz’s conjecture in the presence of a nonderogatory matrix](https://doi.org/10.1016/j.laa.2018.01.002), Linear Algebra and its Applications 543 (2018), 234–250.
2. I. Vorotnikov, N. Glebskii, A. Shipova and I. Afanasev, [A linear upper bound in Paz’s length conjecture](https://arxiv.org/abs/2612.41381), arXiv:2612.41381v1, 24 December 2026, §§7–9.
