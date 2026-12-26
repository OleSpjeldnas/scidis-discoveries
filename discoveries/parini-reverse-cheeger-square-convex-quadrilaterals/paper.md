# The square uniquely minimizes the reverse Cheeger ratio among convex quadrilaterals

## Abstract

For a convex quadrilateral the first Dirichlet eigenvalue divided by the square of the Cheeger constant is at least $2\pi^2/(2+\sqrt{\pi})^2$. Only squares attain this bound. We control the Cheeger constant by following the sides of an inward moving polygon. Loss of a side allows comparison with a triangle. For the remaining shapes we certify spectral estimates by interval subdivision, using a separate Taylor expansion at equality.

## 1. Problem, Prior Work, and Contribution

Parini discusses the square as a candidate among planar convex sets and the regular polygon problem for fixed side count in Section 6 [1]. Even if a shape minimizes the eigenvalue at fixed area, a competing shape could lower the ratio by increasing its Cheeger constant. The two estimates must therefore agree sharply at the proposed optimizer.

Endo, Liu and Mariano [2, Theorem 1.4] obtain equality only for equilateral triangles in their two triangle inequalities. We need only a weaker strict comparison with the square, which we verify separately. The contribution here is the combination of a Cheeger bound exact at the square, a geometric reduction when a side disappears and a certified cover of the four shape parameters.

## 2. Setup, Definitions, and Assumptions

Let $Q$ be the interior of a convex hull with four extreme vertices and positive area $A$, with perimeter $P$. We use its closure in geometric constructions. Write $\lambda_1,\lambda_2$ for the first two eigenvalues of the negative Laplacian with zero boundary values, counted with multiplicity. Put
$$
h(Q)=\inf_{E\subseteq Q,\ |E|>0}\frac{P(E)}{|E|},\qquad
J(Q)=\frac{\lambda_1(Q)}{h(Q)^2},\qquad C=\frac{2\pi^2}{(2+\sqrt{\pi})^2}.
$$
The infimum ranges over measurable sets of finite perimeter. We use the planar convex characterization [3] and assume the arithmetic model at the end of Section 4.

## 3. Main Results

<a id="t1"></a>

### T1. Sharp inequality

Every convex quadrilateral satisfies $J(Q)\ge C=1.38701727354\ldots$, with equality if and only if it is a square. This is a computer-assisted theorem.

## 4. Method, Construction, and Evidence

The numbered steps below use local numbering for lemmas and equations. The geometric steps reduce the comparison to strict spectral tests away from a single equality point. Step 8 explains how the program covers the continuum.

### 1. Normal form

`J` is invariant under similarity. Pick a diagonal of `Q`, scale it to length one and place it from
`(0,0)` to `(1,0)`. Let `(x,0)` be the crossing of the diagonals, `(dx,dy)`, `dy>0`, the other diagonal
as a vector, and `f` the fraction of it below the axis. With `z=(x,f,dx,dy)` the vertices in
counterclockwise order are

$$
v_0=(0,0),\quad v_1=(\alpha_2,-\beta_2),\quad v_2=(1,0),\quad v_3=(\alpha_1,\beta_1),
$$

$$
p(z)=(\alpha_1,\beta_1,\alpha_2,\beta_2)=(x+(1-f)dx,(1-f)dy,x-fdx,fdy),\quad A=dy/2.
$$


Reflecting in `x=1/2` replaces `(x,dx)` by $(1-x,-dx)$; reflecting in the axis replaces `(f,dx)` by
$(1-f,-dx)$. So $x\ge 1/2$, $f\le 1/2$ may be assumed. The smaller division ratios of the two diagonals are
$1-x$ and `f`; taking as first diagonal the one with the smaller ratio gives also $1-x\le f$, that is
$x+f\ge 1$. A square is the single point `z=(1/2,1/2,0,1)`.

`p` is affine in each coordinate of `z`, so for a box `B` of parameters `p(B)` lies in the convex hull of
the 16 images of the corners of `B`. This is used throughout: a function convex in `p` is bounded
above on `B` by its maximum over the 16 images, a concave one below by its minimum.

**Thin lemma.** If $dy \le  .04\cdot max(1,dx^{2}+dy^{2})$ then `J(Q)>C`. The same holds for a triangle `T` in the
coordinates of step 4.

Proof. Let `D` be the diameter, along the `t`-axis, and $\ell$ the longest chord perpendicular to it. On
every such chord the one-dimensional Dirichlet inequality gives $\lambda _{1}\ge \pi ^{2}/\ell ^{2}$. `Q` contains the triangle
with side this chord and apex the farther end of the diameter, at height $t_{0}\ge D/2$; the foot of the
height lies on the chord, so the other two sides have total length at most $2t_{0}+\ell$. The inradius `R` of
`Q` is at least that of the triangle, so $R \ge  \ell t_{0}/(2t_{0}+2\ell ) \ge  \ell /(2(1+2\rho ))$, $\rho =\ell /D$. The square root of the
area `a(r)` of the inner parallel set is concave on `[0,R]` (Brunn–Minkowski), so
$\sqrt{a(r)}\ge \sqrt{A}(1-r/R)$, and the characterisation of `h` in step 2 gives $h \le  1/R+\sqrt{(\pi /A)}$. As $A\ge D\ell /2$,

$$
\ell h\le 2(1+2\rho)+\sqrt{2\pi\rho}.
$$


Also $\rho =\ell /D \le  2A/D^{2} = dy/D^{2}$ and $D^{2}\ge max(1,dx^{2}+dy^{2})$, so $\rho \le .04$ and $\ell h \le  2.6614 < 2.6675 < \pi /\sqrt{C}$.
Hence $J \ge  \pi ^{2}/(\ell h)^{2} > C$.

If `Q` is not thin then `dy>.04` and $dy>.04(dx^{2}+dy^{2})$, so `dy<25` and $dx^{2} < 25dy-dy^{2} \le  156.25$. All
non-thin quadrilaterals therefore lie in

$$
x\in[1/2,1],\quad f\in[0,1/2],\quad dx\in[-12.5,12.5],\quad dy\in[.04,25].
$$


### 2. An upper bound for h

For a convex polygon with exterior angles `e_j` and interior angles $\theta _j=\pi -e_j$ put
$\kappa =\sum cot(\theta _j/2)=\sum tan(e_j/2)$. As $\sum e_j=2\pi$, convexity of the tangent gives $\kappa \ge 4$ for a quadrilateral
and $\kappa \ge 3\sqrt{3}$ for a triangle; a marked point on a side has `e=0` and contributes nothing.

**Characterisation** (Kawohl and Lachand-Robert, Pacific J. Math. 225 (2006) 103–118). For `K` convex with
inner parallel sets $K_r={y\in K: dist(y,\partial K)\ge r}$ of area `a(r)`, `h(K)=1/r*`, where `r*` is the unique
solution of $a(r)=\pi r^{2}$ in `(0,R)`.

**Lemma 2.1.** $h \le  h_{4} := (P+\sqrt{(P^{2}-4A(\kappa -\pi ))})/(2A)$.

Proof. Let `p(r)`, $\kappa (r)$ belong to `K_r`. Then $a'=-p$, and $p'=-2\kappa (r)$ except at finitely many `r`,
with `p` continuous. When a side disappears two exterior angles merge, and
$tan((e+e')/2) \ge  tan(e/2)+tan(e'/2)$ when $e+e'<\pi$; so $\kappa (r)$ is non-decreasing and $\kappa (r)\ge \kappa$. Integrating
twice, $a(r) \ge  A-Pr+\kappa r^{2}$ on `[0,R]`. Put $g(r)=A-Pr+(\kappa -\pi )r^{2}$. Then `g(0)>0` and $g(r*) \le  a(r*)-\pi r*^{2} = 0$.
So `g` has real roots, and since $\kappa >\pi$ both are positive, the smaller one $r_{4}$ satisfying $r_{4}\le r*$. The
reciprocal of $r_{4}$ is the larger root of $Ah^{2}-Ph+(\kappa -\pi )=0$, which is $h_{4}$.

$h_{4}$ increases in `P/A` and decreases in $\kappa$; for fixed `P/A` it increases in `A`. At the square with unit diagonal
$P=2\sqrt{2}$, `A=1/2`, $\kappa =4$, $h_{4}=2\sqrt{2}+\sqrt{(2\pi )}=h$, $\lambda _{1}=4\pi ^{2}$, and $\lambda _{1}/h_{4}^{2}=C$.

**Lemma 2.2.** For a quadrilateral with consecutive sides $l_{0},l_{1},l_{2},l_{3}$,
$P^{2}-4\kappa A = \prod _j cot(\theta _j/2)\cdot (l_{0}+l_{2}-l_{1}-l_{3})^{2}$.

To verify this, orient the first edge along the horizontal axis. For $t_j=\tan(e_j/2)$ rotate each unit edge direction by the next turn using cosine $(1-t_j^2)/(1+t_j^2)$ and sine $2t_j/(1+t_j^2)$. Solve the two closure equations for the last two lengths by Cramer's rule. The determinant is the sine of the last turn and is positive. The total turn gives
$$
t_0=-\frac{t_1+t_2+t_3-t_1t_2t_3}{1-t_1t_2-t_2t_3-t_1t_3}.
$$
With directed edges $E_i$, substitute $2A=\sum_{0\le i<j\le 2}\det(E_i,E_j)$ and clear denominators. The difference reduces to zero, as reproduced in `verification/discriminant_identity.py`. The
program evaluates the discriminant as $4\pi A+\prod cot(\theta _j/2)(l_{0}+l_{2}-l_{1}-l_{3})^{2}$, which has no cancellation. It
computes $cot(\theta /2)$ as $(|u\Vert v|+u\cdot v)/|u\times v|$ or $|u\times v|/(|u\Vert v|-u\cdot v)$ for the edges `u,v` at the vertex.

**What is certified.** Put $q=C h_{4}^{2}$. A parameter box is *settled by the eigenvalue* if $\lambda _{1}>q$ on all of it.
Then $\lambda _{1}>Ch_{4}^{2}\ge Ch^{2}$ there. The upper bound of $h_{4}$ on a box is the least of a bound from interval data
and first- and second-order Taylor bounds (`jet.h`, forward differentiation in the four variables).
The perimeter is convex in `p`, so its maximum is taken over the 16 images.

### 3. A side that collapses early

The side of length `c` between angles $\theta ,\theta '$ has length $c-r(cot(\theta /2)+cot(\theta '/2))$ in `Q_r` as long as no side
has disappeared.

**Lemma 3.1.** If $c\cdot h_{4} \le  cot(\theta /2)+cot(\theta '/2)$ for some side, there is a triangle $T\supsetneq Q$ with
`h(T)=h(Q)`. Hence `J(Q)>J(T)`.

Proof. Let $r_{1}$ be the first radius at which a side has length zero. By hypothesis $r_{1}\le r_{4}\le r*<R$, so $Q_{r_{1}}$
has interior points. A side of $Q_{r_{1}}$ has length zero, so its half-plane is redundant and
$Q_{r_{1}}$ is the intersection of the other three shifted half-planes. Being bounded with interior, it is a triangle.
Hence the three unshifted half-planes meet in a bounded triangle $T\supseteq Q$; $T\ne Q$. For
$r\ge r_{1}$, $T_r=(T_{r_{1}})_{r-r_{1}}=(Q_{r_{1}})_{r-r_{1}}=Q_r$. As $r*\ge r_{1}$, `r*` solves the equation of step 2 for `T` too, so
`h(T)=h(Q)`. Strict domain monotonicity gives $\lambda _{1}(Q)>\lambda _{1}(T)$.

The program also uses two sufficient forms of the hypothesis: the second-order upper bound of
$c\cdot h_{4}-cot-cot'$, and $c\cdot h_{4}\le 2tan((e+e')/4)$, which suffices by convexity of the tangent.

### 4. Triangles

**Proposition 4.1 (computer-assisted).** `J(T)>C` for every triangle.

Let the apex be `(0,0)` and the midpoint of the opposite side `(1,0)`, after scaling the median to length one.
This is step 1 with `x=1`, `f=1/2`: the other vertices are $(1\pm dx/2,\pm dy/2)$, and `v2` has angle $\pi$. By reflection
$dx\ge 0$. The opposite side has length $(dx^{2}+dy^{2})^{1/2}$ and the diameter is at least one, so the thin lemma applies
with the same proof. The non-thin triangles lie in $dx\in [0,12.5]$, $dy\in [.04,25]$. Lemma 2.1 holds with the angle $\pi$
contributing zero to $\kappa$. The program covers this two-parameter box with cells settled by the thin lemma
or by the eigenvalue. It never uses step 3 there, so Lemma 3.1 and Proposition 4.1 are not circular.
(Endo, Liu and Mariano, arXiv:2605.04331, Theorem 1.4, prove a sharper statement for triangles; it is not used.)

With Lemma 3.1: if some side satisfies the collapse condition then `J(Q)>C`.

### 5. Eigenvalue bounds from slices

The scalar spectral threshold denoted by `s` below is distinct from the second component of the chosen direction.

Fix a direction `(c,s)`, $N=c^{2}+s^{2}$, and coordinates `T=cx+sy` and `S` along the orthogonal direction with the same
scaling. In these coordinates the Laplacian is $N(\partial _T^{2}+\partial _S^{2})$, so $\lambda _k(Q)=N\cdot \lambda _k$ of the scaled polygon.
Let $\ell (T)$ be the length in `S` of the slice at `T`, on $(T_-,T_+)$.

**5.1 First eigenvalue.** For $u\in H^{1}_{0}$, $\int u_S^{2}dS \ge  (\pi ^{2}/\ell ^{2})\int u^{2}dS$ on each slice. For almost every `S` the function
$u(S,\cdot )$, extended by zero, is in $H^{1}_{0}(T_-,T_+)$. So if

$$
\int [(\phi')^2+(\pi^2/\ell(T)^2-s)\phi^2]\,dT\ge0\quad(\phi\in H^1_0(T_-,T_+)).\qquad(5.1)
$$


then $\lambda _{1}(Q)\ge Ns$. Upper bounds of $\ell$ may replace $\ell$.

**5.2 The one-dimensional test.** Let `y` be bounded, piecewise $C^{1}$ with only downward jumps $[y]_t=y(t+)-y(t-)$, and
$y' \le  V-s-y^{2}$ between them. For $\phi \in H^{1}_{0}$,

$$
\int[(\phi')^2+(V-s)\phi^2]=\int(\phi'-y\phi)^2+\int(V-s-y^2-y')\phi^2-\sum_t[y]_t\phi(t)^2\ge0.
$$


With piecewise constant lower bounds of `V` the program propagates a lower bound of $y=w'/w$ for $w''=(V-s)w$ from
$y=10^{12}$ at the left end, exactly on each bin (hyperbolic or trigonometric case), and fails if `w` could vanish.
Replacing `y` by a lower bound at the end of a bin is a downward jump.

**5.3 Upper bounds of $\ell$.** (a) *Support lines.* `Q(z)`, $z\in B$, is contained in the hull of 34 points: `(0,0)`, `(1,0)` and the
16 images of each of `v3`, `v1`. Validated supporting lines above and below this hull bound $\ell$ by an affine function on each bin.
(b) *Knots.* When the order $T(e_{0})<T(k)<T(e_{1})$ of the extreme vertices and the middle vertices `k`
is certain on the box, use that $\ell$ is concave, piecewise affine with knots at the middle vertices, and zero at $e_{0},e_{1}$.
Let $L_k=\ell (T_k)$. For the first middle vertex `k`, $\ell$ agrees with the line through $(T_{e_{0}},0)$ and `(T_k,L_k)` up to `T_k` and lies below it
afterwards. So $L_k(1+(T-T_k)/(T_k-T_{e_{0}}))\ge \ell (T)$ everywhere. The mirror statement holds for the last middle vertex and $e_{1}$.
If the order of the two middle vertices is not certain, the maximum over both is taken, which is at least the correct one. For fixed `z`
these bounds are affine in `T`, so on a bin they are bounded by their end values.
`L_k` is the length of the chord through `v_k`, cut off by the edge that spans `T_k` on the opposite chain. It is computed
from the slopes of that edge as `N/|E|`, where `E` is the ratio of `T`-increment to cross product written out in
`geo.h` as a cancellation-free function of `z`.

**5.4 Second eigenvalue.** Write the slice at `T` as `(a(T),b(T))`, $\ell =b-a$, $\phi _T=\sqrt{(2/\ell )}sin(\pi (S-a)/\ell )$, and
$u=c(T)\phi _T+u^\perp$ with $u^\perp \perp \phi _T$ on every slice. Then $c\in H^{1}_{0}(T_-,T_+)$,
$\int u_S^{2}dS \ge  (\pi ^{2}/\ell ^{2})c^{2}+(4\pi ^{2}/\ell ^{2})\Vert u^\perp \Vert ^{2}$, and as $(\phi _T,\partial _T\phi _T)=0$,

$$
c'=(u_T,\phi_T)+(u^\perp,\partial_T\phi_T),\quad \|\partial_T\phi_T\|^2=K/\ell^2,\quad K=\pi^2(a'^2+a'b'+b'^2)/3+(b'-a')^2/4.
$$


Let `s>0` with $g=4\pi ^{2}-s\ell ^{2}>0$ and `p=g/(K+g)`. When `K=0` the transverse mode is constant in T and one may take `p=1`. Otherwise, from $X^{2}+(g/K)Y^{2}\ge p(X+Y)^{2}$,

$$
\int |\nabla u|^2-s\int u^2\ge\int[p(c')^2+(\pi^2/\ell^2-s)c^2]\,dT.\qquad(5.2)
$$


If for some `t*` the form on the right is nonnegative on $H^{1}_{0}(T_-,t*)$ and on $H^{1}_{0}(t*,T_+)$, then the left side is nonnegative on
`{u: c(t*)=0}`. This is the kernel of a continuous functional on $H^{1}_{0}(Q)$, so its codimension is at most one, and
$\lambda _{2}(Q)\ge Ns$ by min–max. The program tests the two forms as in 5.2 with the flux $y=p\cdot w'/w$, restarting once from $10^{12}$.
It uses lower bounds of `p` and of $\pi ^{2}/\ell ^{2}$. `K` is convex in the slopes, and each slope is a ratio of functions affine in `p`, so
it lies between its values at the 16 images; `K` is bounded by its values at the corners.

**5.5 Other bounds for $\lambda _{2}$.** $\lambda _{2}\ge 2\pi j_{01}^{2}/A$ (Hong–Krahn–Szegő) and, by domain monotonicity,
$\lambda _{2}\ge \pi ^{2}(4/u^{2}+1/v^{2})$ for a rectangle with sides $u\ge v$ containing `Q`.

### 6. Finite-element cells

**Lemma 6.1.** Let $\gamma$ be a bounded function on `Q` with $\gamma \ge q$, $a(v,w)=\int \nabla v\cdot \nabla w-\gamma vw$, $0<\Lambda _{2}\le \lambda _{2}$, $G=sup \gamma <\Lambda _{2}$, $\kappa _{0}=1-G/\Lambda _{2}$.
Let $u\in H^{1}_{0}$ and let $\sigma$ be a square-integrable field with $-div \sigma =\gamma u$. Put `F=a(u,u)`, $\epsilon =\Vert \nabla u-\sigma \Vert$. If $\epsilon ^{2}<\kappa _{0}F$ then $\lambda _{1}>q$.

Proof. $a(u,v)=\int (\nabla u-\sigma )\cdot \nabla v$, so $|a(u,v)|\le \epsilon \Vert \nabla v\Vert$. Let $\phi _{1}$ be the first eigenfunction. If $v\perp \phi _{1}$ in $L^{2}$ then
$a(v,v)\ge \kappa _{0}\Vert \nabla v\Vert ^{2}$. Suppose $a(w,w)\le 0$, $w\ne 0$. Then $(w,\phi _{1})\ne 0$, and with $t=(u,\phi _{1})/(w,\phi _{1})$ the function $v=u-tw$ is
orthogonal to $\phi _{1}$. Now $a(v,v)=F-2t a(u,w)+t^{2}a(w,w) \le  2a(u,v)-F \le  2\epsilon \Vert \nabla v\Vert -F$. With $X=\Vert \nabla v\Vert$,
$\kappa _{0}X^{2}-2\epsilon X+F\le 0$, which has no real solution as $\epsilon ^{2}<\kappa _{0}F$. So `a` is positive on nonzero functions, and the first eigenfunction gives
$\lambda _{1}\int \phi _{1}^{2}>\int \gamma \phi _{1}^{2}\ge q\int \phi _{1}^{2}$.

**Setting.** The first diagonal splits `Q` into triangles `i=1,2`. Reflect the lower one and map both from the reference triangle
${\xi ,\eta \ge 0, \xi +\eta \le 1}$ by $(\xi ,\eta )\mapsto (\xi +\alpha _i\eta ,\beta _i\eta )$. Then $\nabla u=(u_\xi ,(u_\eta -\alpha _iu_\xi )/\beta _i)$. Take $\gamma =\theta _i/\beta _i$ constant on each triangle, and

$$
\sigma=\frac1\beta\begin{pmatrix}1&\alpha\\0&\beta\end{pmatrix}\hat\sigma,\quad \hat\sigma=(-\theta A_u+\psi_\eta,-\psi_\xi),\quad A_u(\xi,\eta)=\int_0^\xi u(s,\eta)\,ds.
$$


Then $-div \sigma =\gamma u$ on each triangle. The normal component of $\sigma$ is continuous across the diagonal if $\psi _{2}=-\psi _{1}$ there. Further

$$
\|\nabla u-\sigma\|^2=\sum_i(\|R_1\|^2+\|R_2\|^2)/\beta_i,\quad R_1=\beta u_\xi+\theta A_u-\psi_\eta+\alpha\psi_\xi,\quad R_2=u_\eta-\alpha u_\xi+\beta\psi_\xi,
$$

$$
F=\sum_i\left(\beta_i\|u_\xi\|^2+\|u_\eta-\alpha_i u_\xi\|^2/\beta_i-\theta_i\|u\|^2\right),
$$


norms on the reference triangle. `u` and $\psi$ are piecewise polynomials found in floating point. Any choice is admissible, so no property of
the linear solvers is used. Their inner products are enclosed (rounding model).

**A box.** Let $p_{0}$ be the image of the centre and $\delta =p-p_{0}$. $\theta _i$ is an affine function of $\delta$ which is at least $q\beta _i$ on the box: the
offset is a second-order Taylor bound of $q\beta _i-g_i\cdot \delta$. `u` is fixed, and $\psi =\psi _{0}+\sum _{j\ge 1}d_j\psi _j$, where $d=(1,\delta ,off_{1},off_{2})$ is affine in
`p`. Then:

* $\theta _i/\beta _i$ is monotone along segments in `p`, so `G` is the maximum over the 16 images.
* $\Vert u_\eta -\alpha u_\xi \Vert ^{2}/\beta$ is jointly convex in $(\alpha ,\beta )$, so replacing it by its tangent plane at $p_{0}$ gives an affine lower bound $F_{\mathrm{lin}}\le F$.
* The parts of `R1,R2` affine in `d` give $Q_{\mathrm{lin}}=\sum _i d\cdot (\text{Gram matrix})\cdot d/\beta _i$, which is convex in `p`. The remaining parts are
  $\delta \alpha _iX_i$, $\delta \beta _iX_i$ with $X_i=\sum _{j\ge 1}d_j\partial _\xi \psi _j$, of total size at most $E_{2}^{2}=\sum _i max((\delta \alpha _i)^2+(\delta \beta _i)^2)\cdot max\Vert X_i\Vert ^{2}/min \beta _i$.
* For every fixed $\tau >0$, $\epsilon ^{2} \le  (1+\tau )Q_{\mathrm{lin}}+(1+1/\tau )E_{2}^{2}$. So $\kappa _{0}F_{\mathrm{lin}}-(1+\tau )Q_{\mathrm{lin}}-(1+1/\tau )E_{2}^{2}$ is concave in `p`, and if it is positive at the 16
  images then Lemma 6.1 applies on the whole box.

### 7. The square

At the square $\alpha _i=\beta _i=1/2$, $q=\lambda _{1}=4\pi ^{2}$ and $\theta _i=2\pi ^{2}$. Lemma 6.1 needs `F>0`, which fails at the square itself, so a neighbourhood is
treated by Taylor models. Let $\delta =p-(\tfrac12 ,\tfrac12 ,\tfrac12 ,\tfrac12 )$, $|\delta |_\infty \le T$, where the box `B` for `z=(x,f,d_x,d_y)` is $|z-(\tfrac12 ,\tfrac12 ,0,1)|_\infty \le .025$ with
endpoints as rounded in binary64. Its exact endpoints are the dyadic rationals (hexadecimal floating-point notation)

    x, f in [0x1.e666666666666p-2, 0x1.0cccccccccccdp-1],   d_x in [-0x1.999999999999ap-6, 0x1.999999999999ap-6],
    d_y  in [0x1.f333333333333p-1, 0x1.0666666666666p+0].

The upper `d_y` endpoint is $1.025-2^{-50}/10$, so `B` is not all of the real box $|z-(\tfrac12 ,\tfrac12 ,0,1)|_\infty \le 1/40$. Nothing is claimed for the
missing sliver here: the `square` leaves of step 8 are tested against these same binary endpoints. Put $\theta _i=q\beta _i$ exactly, and

$$
u=u_0+\sum_k\delta_k u_k,\quad u_0=\sin(\pi\xi)\sin(\pi(\xi+\eta)),\quad\psi=\psi^{(0)}+\sum_{1\le |m|\le4}\delta^m\psi_m.
$$


$u_{0}$ is the eigenfunction of the square and $\psi ^{(0)}$ its exact stream function, for which `R1=R2=0` at $\delta =0$. With $s_{1}=sin \pi \eta$, $s_{2}=sin \pi (2\xi +\eta )$,
$a_i=\delta \alpha _i$, $b_i=\delta \beta _i$, $w=\sum \delta _ku_k$, $\theta _{0}=2\pi ^{2}$ and $\psi$ now without $\psi ^{(0)}$:

$$
R_1=b\pi s_2+a\pi s_1+(\theta-\theta_0)A_{u_0}+\beta w_\xi+\theta A_w-\psi_\eta+\alpha\psi_\xi,
$$

$$
R_2=b\pi s_1-a\pi s_2+w_\eta-\alpha w_\xi+\beta\psi_\xi.
$$


`F` and $E=\epsilon ^{2}$ are then functions of $\delta$, computed as polynomials of degree six with interval coefficients plus a remainder $r|\delta |_\infty ^{7}$.

**Lemma 7.1.** The terms of order zero and one of `F` vanish.

Proof. Order zero is $\int |\nabla u_{0}|^{2}-4\pi ^{2}\int u_{0}^{2}=0$. For order one the `u_k` contribute $2a(u_{0},u_k)=0$. What is left is the derivative of the
quadratic form with $u_{0}$ transported, which is $\Vert u_{0}\Vert ^{2}$ times the derivative of $\lambda _{1}-q$ at the square ($\lambda _{1}$ is simple). As $\lambda _{1}=q$ there, it
suffices that $\lambda _{1}/h_{4}^{2}$ is stationary. This function is differentiable at the square and invariant under similarity and relabelling, so its
gradient at the square is a linear functional on vertex displacements invariant under the dihedral group of order 8. By averaging it
is determined by its value on invariant displacements. Such a displacement is fixed by its value at one vertex, which must be fixed by the
reflection in the diagonal through that vertex; so it is a dilation. The functional vanishes on dilations.

The program checks that the computed enclosures of these five coefficients contain zero and then sets them to zero. It also sets
$\theta _i(0)=2\pi ^{2}$ after the analogous check. `E` has no terms of order below two, because `R1` and `R2` vanish at $\delta =0$.
With $\kappa _{0}$ a lower bound of $1-q/\lambda _{2}$ on the box, it proves $(\kappa _{0}F-E)/t^{2}>0$ for $\delta =t\omega$, $|\omega |_\infty =1$, $0\le t\le T$, by bisection
over the eight faces of the cube. By Lemma 6.1 $\lambda _{1}>Ch_{4}^{2}$ at every point of the box other than the square.

### 8. Domain-Coverage Argument

The program covers the root box of step 1 and the triangle box of step 4 by bisection. A box is a leaf if one of these holds on all of it:

| Leaf | Reason |
| --- | --- |
| `dom` | `x+f<1`: excluded by the normal form (step 1) |
| `thin` | thin lemma (step 1) |
| `square` | contained in the box of step 7 |
| `collapse` | Lemma 3.1 for some side; not allowed in the triangle box |
| `slice` | (5.1) for some direction with $Ns\ge q$ |
| `fe6 ... fe12` | step 6 with polynomial degree 6 to 12, $\Lambda _{2}$ from steps 5.4, 5.5 |

Any other box is bisected. Which coordinate is halved is a heuristic choice; it affects the size of the cover, not its validity. The program reports failure if a box becomes too small or the node budget is reached, and the exit status is then
nonzero. The root boxes are split first into 15,984 sub-roots, a list that does not depend on the order of work, so the cover can be run in
independent parts. Bisection points are doubles, and each half contains the common end point, so no point is lost.

**Conclusion, given a complete cover.** Let `Q` be a convex quadrilateral in normal form. If it is thin, `J>C`. Otherwise it lies in a leaf. For a `collapse`
leaf use Lemma 3.1 and Proposition 4.1. For a `slice` leaf the test gives $\lambda _{1}\ge Ns\ge q$, where `q` is the computed upper bound of $Ch_{4}^{2}$ on the box. Each upward
rounding moves by more than the rounding error, so $q>Ch_{4}^{2}$ strictly, and $\lambda _{1}>Ch_{4}^{2}\ge Ch^{2}$. For a finite-element leaf Lemma 6.1 gives $\lambda _{1}>Ch_{4}^{2}\ge Ch^{2}$. In the box of the square the same strict
inequality holds except at the square, where `J=C`. This is the target, with the equality case.

The program starts the height coordinate at 0.03999999 to include the lower boundary. The preliminary subdivision yields 15,392 quadrilateral and 592 triangle subroots. Offset $i$ handles all indices congruent to $i$ modulo 32. Thus offsets 0 through 15 each handle 500 subroots and the rest each handle 499. The archived sums count 1,712 domain exclusions and 453 thin leaves in every preliminary pass. Subtracting 31 extra copies gives 9,908,238 leaves. The count also follows from the binary forest identity $(19796162+15984)/2+2165=9908238$.

### Rounding model

The program assumes IEEE binary64 arithmetic, round to nearest, without contraction (`-ffp-contract=off`), correctly rounded
$+ - \times  \div  \surd$, and correctly rounded explicit fused multiply-add calls in the double-double product.

* *Intervals* (`iv.h`). Each end point is computed in round to nearest and moved outward by $2.3\cdot 10^{-16}|x|+10^{-300}$, which exceeds the rounding error
  $2^{-53}|x|+2^{-1075}$. The radius of an interval `[a,b]` about its *computed* midpoint `m` is $rad=up(max(up(b-m),up(m-a)))$, the outward-rounded larger distance from
  `m` to an end point. It is not half the width: if `m` rounds to an end point, as for adjacent `a,b`, it is at least $b-a$. So $[a,b]\subset [m-rad,m+rad]$
  whatever the error in `m` (`verification/rad_enclosure.cpp`). Reciprocals of intervals containing zero give the whole line, and so does any
  operation with an undefined end point (NaN). The whole line encloses every value, and a test that needs the lost end point fails.
  `verification/nan_leaf_injection.cpp` checks this on finite-element leaves by overwriting their inputs.
* *Constants.* $\pi \in [3.141592653589793, 3.1415926535897936]$, $j_{01}\in [2.4048255576957, 2.4048255576958]$.
* *Quadrature* (`dd.h`, `fe.h`). Gauss nodes and weights and the tables of basis functions use double-double arithmetic with an explicit
  error radius. Let $u=2^{-53}$, so $u^{2}=2^{-106}$. For the sum `z` or product `z` of two normalised double-doubles, the computed $\hat z=h+l$ satisfies $|z-\hat z|\le cu^{2}|z|$, where
  `c<3+13u` for the sum (Alg. 6) and `c=5` for the product (Alg. 12) in Joldes, Muller and Popescu [4]. The program charges $U2\cdot |h|$ with
  $U2=2^{-102}=2^{4}\cdot 2^{-106}=16u^{2}$. This is enough: $\hat z$ is normalised, so $|l|\le u|h|$ and $|\hat z|\le (1+u)|h|$; also $|z|\le |\hat z|/(1-5u^{2})$; hence
  $|z-\hat z|\le 5u^{2}(1+u)/(1-5u^{2})\cdot |h|<5.01u^{2}|h|<16u^{2}|h|$. The radii of the two operands are propagated separately and added, and the summand $10^{-300}$ in `fup` covers underflow.
  Nodes are enclosed by sign
  changes of the Legendre polynomial; as many disjoint enclosures as the degree are found, so they are all of its zeros. The products integrated are
  polynomials within the exactness degree of the rule, so $\int AB=\sum _qW_qA_qB_q$ with the exact weights `W_q` and nodal values `A_q,B_q`.
* *Integral enclosure* (`fe.h`, `Space` and `ip`). Let `w_q=W.h` be the stored weight and `r_q=fup(|W.l|+W.e)`, so $|W_q-w_q|\le r_q$. The constructor accumulates,
  rounding up, $ws\ge \sum _q(w_q+r_q)$ and $wr\ge \sum _qr_q$ from the stored numbers. Stored fields satisfy $|a_q|\le a.m$, $|a_q-A_q|\le a.e$, and likewise for `b`:
  `a.m` is the maximum of the stored values, and `field` and `comb` form `a.e` from the table radii `rd`, the errors of the combined fields and $1.2\cdot 10^{-16}$ per rounding. Then
  1. $|\sum _qW_q(A_qB_q-a_qb_q)| \le  ws(a.m\cdot b.e+b.m\cdot a.e+a.e\cdot b.e)$, because $|W_q|\le w_q+r_q$;
  2. $|\sum _q(W_q-w_q)a_qb_q| \le  wr\cdot a.m\cdot b.m$;
  3. the computed sum `s` of the `Q` products `w_qa_qb_q` differs from their exact sum by at most $ws\cdot a.m\cdot b.m\cdot (Q+6)\cdot 1.2\cdot 10^{-16}$: a term meets at
     most `Q+1` roundings, `Q <= 676`, and `(1+2^(-53))^{Q+1}-1<(Q+6)*1.2*10^(-16)`.

  By the triangle inequality $|\int AB-s|\le E$, where the code line is

      D E=ws*(a.m*b.e+b.m*a.e+a.e*b.e)+a.m*b.m*(ws*((Q+6)*1.2e-16)+wr);E=E*1.0001+1e-290;return I(dn(s-E),up(s+E));

  The factor `1.0001` covers the roundings in `E` and the summand $10^{-290}$ covers underflow. Of the stored weights only `w_q>0` is used, which the program checks; neither
  their sum nor the size of `r_q` enters except through `ws` and `wr`. When a table is built, before any finite-element or square box is tested, the program stops with exit
  status 2 unless every `w_q>0`, $W.e\ge 0$ and `r_q<w_q`, $\sum _q(w_q-r_q)\le 1/2\le \sum _q(w_q+r_q)$ with outward rounding, and the one-dimensional enclosures of
  $\sum _iw_ix_i^k$ contain `1/(k+1)` for $0\le k\le 2n-1$. Apart from `w_q>0` these are consistency checks, which the bound above does not use.
* *The square.* $u_{0}$ and related functions are replaced by Taylor polynomials with a uniform bound $2\cdot 10^{-13}$ on the distance, carried through all norms.
  In detail, let $f=p+\delta$ and $g=r+\delta '$ on the reference triangle $\hat T$, with polynomials `p,r` of degree at most 24 and $|\delta |\le \rho _f$, $|\delta '|\le \rho _g$ everywhere. Let `a_q,b_q` be the stored nodal values,
  $|a_q|\le a.m$, $|a_q-p(x_q)|\le e_f$, and likewise `b.m`, `e_g` for `r`. The program calls `ip` with $a.e=e_f+\rho _f$ and $b.e=e_g+\rho _g$. This bounds the error in the integral of `fg` and not only at the nodes:
  $p^{2}$ has degree at most 48, for which the 26 by 26 rule is exact, its weights are positive and $\sum _qW_q=|\hat T|=1/2$. By Cauchy–Schwarz

$$
\int |p|\le (1/2)^{1/2}\left(\sum_q W_q p(x_q)^2\right)^{1/2}\le \tfrac12\max_q|p(x_q)|\le\tfrac12(a.m+e_f).
$$


  and similarly for `r`. Hence $|\int fg-\int pr| \le  \tfrac12 [(a.m+e_f)\rho _g+(b.m+e_g)\rho _f+\rho _f\rho _g]$. The nodal errors contribute at most $\tfrac12 [a.m\cdot e_g+b.m\cdot e_f+e_fe_g]$ to $\int pr$. The two brackets add up to exactly
  $a.m\cdot b.e+b.m\cdot a.e+a.e\cdot b.e$, and $\tfrac12 \le ws$, so the first term of `E` covers both. For a linear combination with coefficients `k_j` the distances add up to at most $\sum |k_j|\rho _j$, which `Form::sq` puts into the error of the combined field.
  Where it needs a norm alone it uses $\Vert f\Vert \le \Vert p\Vert +\rho _f|\hat T|^{1/2}\le \Vert p\Vert +\rho _f$.
* *Not certified, and not needed to be:* stiffness matrices, Cholesky factors, inverse iteration, and the choice of $\tau$ and of trial functions.

## 5. Limitations and Open Questions

The written reductions and interval code have no proof-assistant verification. The computation depends on the specified IEEE binary64 rounding model and disabled contraction. Its error estimates apply to this fixed computation. Extreme inputs can produce nonfinite double-double components. The standalone executable can report success with zero workers. The Python replay always gives each process one worker and checks every offset.

One internal reviewer belonged to the same model family as the coordinator who suggested the revised quadrature error estimate. That review was therefore only partly independent. A study-specific exception allowed it to count. A separate exception allowed the second audit of the final sources to follow the blind panel.

This resolves the four-sided case only. The general planar convex conjecture and the regular polygon problem for five or more sides remain open in the study. We give no quantitative stability estimate. Some potentially relevant sources were unread or available only as metadata, and the secondary forward-citation search was capped. We make no exhaustive priority claim. Slicing, equilibrated flux estimates and interval covers are established techniques. The distinctive step is to combine the sharp Cheeger comparison and collapse reduction with the complete cover.

## 6. Provenance, Verification Summary, and References

The AI-assisted study included two internal adversarial audits and blind internal review. Earlier objections led to explicit propagation of the quadrature weight errors, a digest check and clarification of the factor $16u^2$ in the double-double estimate [4]. The final panel reported no blocking defect. The follow-up audit relied on the first audit for unchanged arguments and on the recorded full replay for coverage.

The study reproduced the complete certificate in an isolated replay. The distributed certificate preserves the counts and all 32 output hashes. Its source digest entries reflect a purely lexical change in three C++ files, where the identifier for a spectral or squared length bound became `lambdaTwo`. The verification guide distinguishes checking this record from regenerating it. The archived totals alone cannot establish the interval inequalities.

### References

1. Enea Parini. [Reverse Cheeger inequality for planar convex sets](https://arxiv.org/abs/1501.04520). Section 6.
2. Ryoki Endo, Xuefeng Liu and Phanuel Mariano. [Sharp Dirichlet eigenvalue inequalities on triangles](https://arxiv.org/abs/2605.04331). Theorem 1.4.
3. Bernd Kawohl and Thomas Lachand-Robert. [Characterization of Cheeger sets for convex subsets of the plane](https://doi.org/10.2140/pjm.2006.225.103). Pacific Journal of Mathematics 225 (2006), 103–118. Theorem 1.
4. Mioara Joldes, Jean-Michel Muller and Valentina Popescu. [Tight and Rigorous Error Bounds for Basic Building Blocks of Double-Word Arithmetic](https://doi.org/10.1145/3121432). ACM Transactions on Mathematical Software 44 (2017). Table 1, Algorithms 6 and 12.
