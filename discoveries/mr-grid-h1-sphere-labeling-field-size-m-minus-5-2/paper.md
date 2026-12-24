# Field Size n^(m−5/2+o(1)) for Maximally Recoverable Grid Codes with One Global Parity

**Slug:** `mr-grid-h1-sphere-labeling-field-size-m-minus-5-2` · **Category:** `Research Result` · **Published:** `2026-12-24` · **Version:** `1.0.0`

## Abstract

A maximally recoverable $(m,n,1,1,1)$ grid code places one parity check on each row and each column of an $m\times n$ array and adds one global parity check. Let $q(m,n,1,1,1)$ be the smallest field size over which such a code exists. For a constant number of rows $m\ge4$ and growing $n$, Brakensiek, Dhar and Gopi proved $n\le q(m,n,1,1,1)\le n^{m-1}$ and asked which bound is closer to the truth. Combining their three-row construction from sets without three-term progressions with one private coordinate per extra row gives $n^{m-2+o(1)}$. We prove that for every fixed $m\ge4$ and $\varepsilon>0$ there is an MR $(m,n,1,1,1)$ grid code over a prime field of size at most $n^{m-5/2+\varepsilon}$ for all large $n$. In particular $q(4,n,1,1,1)\le n^{3/2+o(1)}$. The construction labels four rows by three weighted copies of a column pair $(u,v)$, $(u,v)$ and $u+v$, with $u$, $v$ and $u+v$ on three fixed spheres. A strict convexity argument rules out every zero-sum cycle. The four-row core, the private-coordinate extension and the reduction modulo a prime are machine-checked in Lean 4. The counting and exponent steps are a paper proof. An exhaustive computer check confirms the four-row core on a 24-column instance. The result is an upper bound only. The correct exponent for $m\ge4$ remains open.

## 1. Problem, Prior Work, and Contribution

### 1.1 Problem statement

In an $(m,n,a,b,h)$ grid code each of the $mn$ cells of an $m\times n$ array holds a symbol of $\mathbb F_q$. Each column satisfies $a$ parity checks, each row satisfies $b$ parity checks, and $h$ further global checks are imposed. A code is *maximally recoverable* (MR) if it corrects every erasure pattern that some code with the same topology corrects. Gopalan, Hu, Kopparty, Saraf, Wang and Yekhanin [1] introduced these codes. The basic question is the minimum field size $q(m,n,a,b,h)$ of an MR code.

We study $a=b=h=1$ with $m$ fixed and $n\to\infty$. This regime models storage layouts in which a few rows sit in separate zones or data centres, as discussed in [2].

For $h=1$ the code is described by one global parity vector $\gamma:[m]\times[n]\to\mathbb F_q$. Identify $[m]\sqcup[n]$ with the vertices of the complete bipartite graph $K_{m,n}$. For $k\ge2$, pairwise distinct rows $i_1,\dots,i_k$ and pairwise distinct columns $j_1,\dots,j_k$ define a *simple cycle* with edges $(i_1,j_1),(i_2,j_1),(i_2,j_2),\dots,(i_k,j_k),(i_1,j_k)$. Its *cycle sum* is
$$\Sigma_\gamma=\sum_{t=1}^{k}\bigl(\gamma(i_t,j_t)-\gamma(i_{t+1},j_t)\bigr),\qquad i_{k+1}=i_1.$$
By Proposition 7 of Brakensiek, Dhar and Gopi [2] (with $h=1$), the code is MR whenever every simple cycle has nonzero cycle sum. (Every cycle in their criterion is a simple cycle.) So $q(m,n,1,1,1)\le q$ whenever some $\gamma:[m]\times[n]\to\mathbb F_q$ has no zero cycle sum. Only the additive group of $\mathbb F_q$ matters.

### 1.2 Closest prior work

Brakensiek, Dhar and Gopi [2] study the regime of constant $m$. Their Theorem 13 gives $q(m,n,1,1,1)\le n^{m-1}$ when $n$ is a power of two. Their Theorem 17 and Corollary 18 handle $m=3$: a set $A\subseteq\mathbb F_q$ without three-term progressions, with labels $0,a_j,2a_j$, gives an MR code, so a Behrend-type set yields $q(3,n,1,1,1)\le n\cdot2^{O(\sqrt{\log n})}$ over odd primes. Their Corollary 20 gives the lower bound $q(m,n,1,1,1)\ge n$ for $m\ge2$. In their conclusion they ask whether $n$ or $n^{m-1}$ is closer to the truth for constant $m$. The 2026 survey of Brakensiek and Guruswami [3] refers to [2] for this regime and records no further bound.

The three-row construction extends to $m$ rows at a cost of a factor of about $n$ per extra row. Give each extra row its own coordinate, holding the column index, and use the field $\mathbb F_{p^{m-2}}\cong\mathbb F_p^{m-2}$ (the argument of Theorem 3 shows why this works). This gives $n^{m-2+o(1)}$, which is the baseline we compare with. We did not find it stated in print.

For square grids, Kane, Lovett and Rao [4] showed that $q(n,n,1,1,1)=2^{\Theta(n)}$. Their bounds concern growing $m$ and do not bear on constant $m$.

*Lower bounds.* Besides $q\ge n$, a standard removal argument gives a slightly stronger bound. Fix three rows with labels $x_j,y_j,z_j$ and put $a_j=x_j-y_j$, $b_j=y_j-z_j$, $c_j=z_j-x_j$. Then $a_i+b_j+c_k$ is a cycle sum: of a six-edge cycle if $i,j,k$ are distinct, and of a four-edge cycle if exactly two are equal. So $a_i+b_j+c_k=0$ exactly when $i=j=k$. In particular the $a_i$ are distinct, since $a_i=a_j$ with $i\ne j$ would give $a_i+b_j+c_j=0$, and likewise the $b_i$ and the $c_i$. So the $n$ solutions $(a_i,b_i,c_i)$ are pairwise disjoint, and the arithmetic removal lemma of Král', Serra and Vena [5] gives $n=o(q)$. Combining the reduction of [5] with Fox's quantitative graph removal lemma [6] gives $q\ge n\exp(\Omega(\log^*n))$. To our knowledge no lower bound of the form $n^{1+\delta}$ with fixed $\delta>0$ is known for constant $m$.

### 1.3 Summary of contributions

- **Field size (`T1`):** for every fixed $m\ge4$ and $\varepsilon>0$, an MR $(m,n,1,1,1)$ grid code exists over a prime field of size at most $n^{m-5/2+\varepsilon}$ for all $n\ge n_0(m,\varepsilon)$. Hence $q(m,n,1,1,1)\le n^{m-5/2+o(1)}$, half a unit below the baseline in the exponent and $3/2$ below [2, Theorem 13].
- **Four-row core (`T2`):** a four-row integer labeling on column pairs lying on three spheres has no zero cycle sum (Lean).
- **Extension, flattening and reduction (`T3`–`T5`):** private coordinates for extra rows, injective additive maps, and mixed-radix encoding modulo a large prime all preserve the MR property (Lean).
- **Exhaustive check (`C1`):** all simple cycles of the four-row labeling on a 24-column instance are nonzero, and a weakened labeling fails the same check.

## 2. Setup, Definitions, and Assumptions

**Labelings.** A *labeling* of $K_{m,\iota}$ with values in an abelian group $V$ is a map $x:[m]\times\iota\to V$, where the column set $\iota$ may be infinite. Rows are indexed from $0$. A simple cycle is given by $k\ge2$, an injective row list $r:\mathbb Z_k\to[m]$ and an injective column list $c:\mathbb Z_k\to\iota$. Its cycle sum is
$$\Sigma_x(r,c)=\sum_{t\in\mathbb Z_k}\bigl(x(r_t,c_t)-x(r_{t+1},c_t)\bigr),$$
with indices mod $k$. The labeling is *MR* if every such cycle sum is nonzero. These are the Lean definitions `cycleSum` and `IsMR`. Reversing or rotating a cycle negates or preserves its sum, so the definition agrees with Section 1.1. If $x$ is MR on $\iota$ and $S\subseteq\iota$, then $x$ restricted to $S$ is MR, because a simple cycle through columns of $S$ is a simple cycle through columns of $\iota$.

**The four-row labeling.** Fix $d\ge0$. Columns are pairs $(u,v)\in\mathbb Z^d\times\mathbb Z^d$. The weights are
$$w^0=(0,1,2,3),\qquad w^1=(0,1,3,2),\qquad w^2=(0,2,1,3),$$
indexed by rows $0,1,2,3$. Row $i$ labels column $(u,v)$ by
$$\mathrm{lab}_i(u,v)=\bigl(w^0_i\,u,\ w^1_i\,v,\ w^2_i\,(u+v)\bigr)\in(\mathbb Z^d)^3.$$
We call the three components *blocks* $0$, $1$ and $2$. For centres $z_a,z_b,z_c\in\mathbb Z^d$ and integers $\rho_a,\rho_b,\rho_c$, let $P$ be the set of pairs with
$$|2u-z_a|^2=\rho_a,\qquad |2v-z_b|^2=\rho_b,\qquad |2(u+v)-z_c|^2=\rho_c,$$
where $|\cdot|$ is the Euclidean norm. The doubling allows half-integer centres for $u$, $v$ and $u+v$. In Lean these are `wt`, `lab4` and `OnSpheres`.

**Extension.** For $e\ge0$ and $\tau:\iota\to\mathbb Z$, the labeling $\mathrm{ext}(x,\tau)$ on $4+e$ rows takes values in $V\times\mathbb Z^e$. Row $i<4$ gets $(x(i,j),0)$. Row $4+l$ gets $(0,\tau(j)\,\delta_l)$, where $\delta_l$ is the $l$-th unit vector. This is `extend`.

**Mixed-radix encoding.** For radices $L_0,\dots,L_{D-1}\ge1$ and $z\in\mathbb Z^D$, let
$$\mathrm{enc}_L(z)=\sum_{l<D} z_l\prod_{l'<l}L_{l'}\in\mathbb Z.$$
This is `encode`. Labels in $\mathbb F_p$ are written as residues of integers.

## 3. Main Results

<a id="t1"></a>
### Theorem 1 (`T1`): Field Size Upper Bound

For every integer $m\ge4$ and every real $\varepsilon>0$ there is $n_0(m,\varepsilon)$ such that for all $n\ge n_0(m,\varepsilon)$ there are a prime $p\le n^{m-5/2+\varepsilon}$ and an MR $(m,n,1,1,1)$ grid code over $\mathbb F_p$. Consequently $q(m,n,1,1,1)\le n^{m-5/2+o(1)}$ for each fixed $m\ge4$, and in particular $q(4,n,1,1,1)\le n^{3/2+o(1)}$.

*Verification:* Analytical proof in Sections 4.5–4.7. It combines Theorems 2–5 (Lean) with counting, Bertrand's postulate and the exponent estimate, which are not formalized.

<a id="t2"></a>
### Theorem 2 (`T2`): Four-Row Core

For every $d\ge0$, all $z_a,z_b,z_c\in\mathbb Z^d$ and all $\rho_a,\rho_b,\rho_c\in\mathbb Z$, the labeling $\mathrm{lab}$ of $K_{4,P}$ is MR.

*Verification:* Machine-checked in Lean 4 as `MRGridH1Sphere.four_row_mr` (`MRGridH1Sphere`), using only the standard axioms `{propext, Classical.choice, Quot.sound}` and zero `sorry`.

<a id="t3"></a>
### Theorem 3 (`T3`): Private Coordinates

If $x$ is an MR labeling of $K_{4,\iota}$ with values in an abelian group $V$ and $\tau:\iota\to\mathbb Z$ is injective, then $\mathrm{ext}(x,\tau)$ is an MR labeling of $K_{4+e,\iota}$ for every $e\ge0$.

*Verification:* Machine-checked in Lean 4 as `MRGridH1Sphere.extend_mr`, standard axioms only.

<a id="t4"></a>
### Theorem 4 (`T4`): Injective Additive Maps

If $x$ is an MR labeling of $K_{m,\iota}$ with values in $V$ and $\varphi:V\to W$ is an injective additive map of abelian groups, then $\varphi\circ x$ is MR.

*Verification:* Machine-checked in Lean 4 as `MRGridH1Sphere.map_mr`, standard axioms only.

<a id="t5"></a>
### Theorem 5 (`T5`): Reduction Modulo a Prime

Let $x$ be an MR labeling of $K_{m,\iota}$ with values in $\mathbb Z^D$, and let $L_0,\dots,L_{D-1}$ be natural numbers with $2m|x(i,j)_l|<L_l$ for all $i,j,l$. If $p$ is a prime with $\prod_l L_l\le p$, then the labeling $(i,j)\mapsto\mathrm{enc}_L(x(i,j))\bmod p$ with values in $\mathbb F_p$ is MR.

*Verification:* Machine-checked in Lean 4 as `MRGridH1Sphere.encode_mr`, standard axioms only.

<a id="c1"></a>
### Computation 1 (`C1`): Exhaustive Check on 24 Columns

Take $d=2$, $B=8$, $z_a=z_b=(7,7)$, $z_c=(14,14)$, and let $P_0$ be the largest class of pairs $(u,v)\in\{0,\dots,7\}^2\times\{0,\dots,7\}^2$ with equal values of $(|2u-z_a|^2,|2v-z_b|^2,|2(u+v)-z_c|^2)$. It has $24$ columns and key $(50,50,100)$. Exact integer arithmetic finds no zero cycle sum among the $815{,}304$ simple cycles of $\mathrm{lab}$ on $K_{4,P_0}$. With all three weight vectors replaced by $(0,1,2,3)$, the same search finds $64$ zero-sum cycles.

*Verification:* `python3 verification/check_small.py` (standard library only, under a second) prints the counts and `OK`.

## 4. Method, Construction, and Evidence

### 4.1 The sphere lemma

**Lemma 1 (sphere lemma).** Let $P_0,\dots,P_{k-1}\in\mathbb Z^d$ satisfy $|2P_t-z|^2=\rho$ for all $t$. Let $a\in\mathbb Z^k$ satisfy $\sum_t a_t=0$ and $\sum_t a_tP_t=0$, and suppose that for some index $s$ we have $a_t\ge0$ for all $t\ne s$. Then $P_t=P_s$ for every $t$ with $a_t>0$.

*Proof.* Put $Y_t=2P_t-z$. Then $|Y_t|^2=\rho$ and $\sum_ta_tY_t=2\sum_ta_tP_t-(\sum_ta_t)z=0$. For any vector $Z$,
$$\sum_t a_t|Y_t-Z|^2=\sum_ta_t|Y_t|^2-2\Bigl\langle\sum_ta_tY_t,Z\Bigr\rangle+\Bigl(\sum_ta_t\Bigr)|Z|^2=\rho\cdot0-0+0=0.$$
Take $Z=Y_s$. The term $t=s$ vanishes and every other term is a product of two nonnegative numbers. So every term vanishes, and $a_t>0$ forces $Y_t=Y_s$, that is $P_t=P_s$. $\square$

Applying the lemma to $a$ or to $-a$ gives two consequences. Call $a$ *strict* if for some $s$ all $a_t$ with $t\ne s$ are nonzero and have the same sign. Then all $P_t$ are equal. Say $a$ has a *lone sign* if $a\ne0$, $\sum_ta_t=0$, and all nonzero entries but one have the same sign. Then $P_t=P_s$ for two distinct indices $s\ne t$. Indeed, let $s$ be the index of the minority sign, and replace $a$ by $-a$ if needed so that $a_s<0$. Some other entry is then positive. A nonzero integer vector with sum zero and at most three nonzero entries always has a lone sign.

### 4.2 Proof of Theorem 2

Take a simple cycle with $k$ rows, $r:\mathbb Z_k\to\{0,1,2,3\}$ injective, so $2\le k\le4$, and distinct columns $(u_t,v_t)\in P$. For each block $e$ put $c^e_t=w^e_{r_t}-w^e_{r_{t+1}}$. Then $\sum_tc^e_t=0$, and the cycle sum is
$$\Bigl(\sum_tc^0_tu_t,\ \sum_tc^1_tv_t,\ \sum_tc^2_t(u_t+v_t)\Bigr).$$
Suppose it is zero. Then (E0) $\sum c^0_tu_t=0$, (E1) $\sum c^1_tv_t=0$ and (E2) $\sum c^2_t(u_t+v_t)=0$.

*Cycles with two or three rows.* Consecutive rows differ, and each $w^e$ has distinct entries, so every $c^e_t$ is nonzero. Two or three nonzero integers with sum zero form a strict vector. Lemma 1 applied to (E0) on the sphere of the $u_t$ makes all $u_t$ equal, and applied to (E1) makes all $v_t$ equal. Then columns $0$ and $1$ coincide, a contradiction.

*Cycles with four rows.* Up to rotation and reversal, the row order is one of $\sigma_0=(0,1,2,3)$, $\sigma_1=(0,1,3,2)$ and $\sigma_2=(0,2,1,3)$. Along $\sigma_e$ the weights $w^e$ read $0,1,2,3$, so $c^e$ is a rotation of $(-1,-1,-1,3)$ or of its negative, and is strict. The other two coefficient vectors along $\sigma_e$ are:

| Order | Strict block | Other two blocks | Eliminated relation |
| :--- | :--- | :--- | :--- |
| $\sigma_0$ | $c^0=(-1,-1,-1,3)$ | $c^1=(-1,-2,1,2)$, $c^2=(-2,1,-2,3)$ | $(0,5,-4,-1)$ |
| $\sigma_1$ | $c^1=(-1,-1,-1,3)$ | $c^0=(-1,-2,1,2)$, $c^2=(-2,-1,2,1)$ | $(0,3,0,-3)$ |
| $\sigma_2$ | $c^2=(-1,-1,-1,3)$ | $c^0=(-2,1,-2,3)$, $c^1=(-3,2,-1,2)$ | $(0,1,4,-5)$ |

For two relations $\alpha,\beta$, the *eliminated relation* is $\beta_0\alpha-\alpha_0\beta$. Its entry $0$ vanishes. It inherits the properties $\sum=0$ and $\sum(\cdot)P_t=0$ from $\alpha$ and $\beta$.

- *Order class $\sigma_0$.* Block $0$ is strict, so (E0) and Lemma 1 make all $u_t$ equal to some $g$. Then (E2) becomes $\sum c^2_tv_t=0$, because $\sum c^2_t=0$. Together with (E1), the eliminated relation of $c^1$ and $c^2$ is a relation on the $v_t$.
- *Order class $\sigma_1$.* All $v_t$ are equal, (E2) becomes $\sum c^2_tu_t=0$, and the eliminated relation of $c^0$ and $c^2$ is a relation on the $u_t$.
- *Order class $\sigma_2$.* All $u_t+v_t$ equal some $g$. Then $\sum c^1_tv_t=\sum c^1_t(g-u_t)=-\sum c^1_tu_t$, so (E1) gives $\sum c^1_tu_t=0$. With (E0), the eliminated relation of $c^0$ and $c^1$ is a relation on the $u_t$.

In each class the two residual vectors are not proportional, so the eliminated relation is a nonzero sum-zero vector with at most three nonzero entries. It has a lone sign, and Lemma 1 gives $s\ne t$ with equal points in the varying coordinate. The other coordinate is then equal too: it is constant, or determined by $g$. So two columns coincide, a contradiction. Rotation permutes the positions of all coefficient vectors, and reversal also negates them. Since elimination always uses position $0$, the eliminated relations for the other 21 row lists are not literal permutations of the table. The same argument still applies, because every residual coefficient is nonzero and the residual vectors stay non-proportional. The Lean certificate `cert4` checks the needed sign patterns by `decide` for all $24$ injective row lists, and `cert2` and `cert3` do so for $k=2,3$. $\square$

*Remark (the third block is needed).* Delete block $2$ and take order $\sigma_0$ with $u_t=0$ and $(v_0,v_1,v_2,v_3)=((2,1),(-1,2),(-2,1),(1,2))$. The four columns are distinct and lie on spheres with centres $0$, of squared radii $0$, $20$ and $20$. Blocks $0$ and $1$ of the cycle sum vanish, since $-(2,1)-2(-1,2)+(-2,1)+2(1,2)=0$. Block $2$ equals $(2,4)\ne0$. So the third block is what excludes this cycle.

### 4.3 Proof of Theorem 3

Take a simple cycle of $\mathrm{ext}(x,\tau)$. If all its rows are below $4$, its first component is a cycle sum of $x$, which is nonzero. Otherwise some row $r_{t_0}=4+l$. Coordinate $l$ of the second component receives $\tau(c_t)$ from the term with $r_t=4+l$, which is $t=t_0$, and $-\tau(c_t)$ from the term with $r_{t+1}=4+l$, which is $t=t_0-1$. No other row contributes to that coordinate. So the coordinate equals $\tau(c_{t_0})-\tau(c_{t_0-1})$. Since $k\ge2$ we have $t_0\ne t_0-1$, so the two columns are distinct and the injectivity of $\tau$ makes the coordinate nonzero. $\square$

### 4.4 Proofs of Theorems 4 and 5

*Theorem 4.* Additivity gives $\Sigma_{\varphi\circ x}(r,c)=\varphi(\Sigma_x(r,c))$, which is nonzero because $\varphi$ is injective and $\Sigma_x(r,c)\ne0$. $\square$

*Theorem 5.* Encoding is $\mathbb Z$-linear, and reduction mod $p$ is additive. So the cycle sum of the reduced labeling is $\mathrm{enc}_L(s)\bmod p$, where $s=\Sigma_x(r,c)\ne0$.

*Coordinate bound.* An injective row list gives $k\le m$, and $k\ge2$ gives $m\ge1$. The hypothesis gives $2m|x(i,j)_l|\le L_l-1$. Each coordinate $s_l$ is a sum of $k$ differences, so $2m|s_l|\le2k(L_l-1)\le2m(L_l-1)$, hence $|s_l|\le L_l-1$.

*Mixed-radix lemma.* If $|z_l|<L_l$ for all $l$, then $|\mathrm{enc}_L(z)|<\prod_lL_l$, and $\mathrm{enc}_L(z)=0$ implies $z=0$. By induction on $D$, write $\mathrm{enc}_L(z)=E+z_{D-1}Q$ with $Q=\prod_{l<D-1}L_l$ and $|E|\le Q-1$. Then $|E+z_{D-1}Q|\le Q-1+(L_{D-1}-1)Q=L_{D-1}Q-1$. If the sum is zero and $z_{D-1}\ne0$, then $Q\le|z_{D-1}Q|=|E|\le Q-1$, which is impossible. So $z_{D-1}=0$ and $E=0$, and induction finishes the proof.

*Conclusion.* If $p$ divided $\mathrm{enc}_L(s)$, then $|\mathrm{enc}_L(s)|<\prod L_l\le p$ would force $\mathrm{enc}_L(s)=0$, hence $s=0$. This is a contradiction. $\square$

### 4.5 A large sphere class

Fix integers $B\ge2$ and $d\ge1$, let $G=\{0,\dots,B-1\}^d$, and take $z_a=z_b=(B-1)\mathbf 1$ and $z_c=2(B-1)\mathbf 1$. For $(u,v)\in G^2$ let
$$K(u,v)=\bigl(|2u-z_a|^2,\ |2v-z_b|^2,\ |2(u+v)-z_c|^2\bigr).$$
Each coordinate of $2u-z_a$ and $2v-z_b$ lies in $[-(B-1),B-1]$, and each coordinate of $2(u+v)-z_c$ lies in $[-2(B-1),2(B-1)]$. So the entries of $K$ lie in $[0,d(B-1)^2]$, $[0,d(B-1)^2]$ and $[0,4d(B-1)^2]$. With $X=dB^2\ge1$, the number of possible values of $K$ is at most
$$(X+1)^2(4X+1)=4X^3+9X^2+6X+1\le20X^3=20d^3B^6.$$
By pigeonhole, some fibre $P=K^{-1}(\rho_a,\rho_b,\rho_c)$ satisfies
$$|P|\ \ge\ N(d):=\frac{B^{2d}}{20d^3B^6}.$$
Every element of $P$ lies on the three spheres of Section 2.

### 4.6 The field

Fix $m\ge4$, put $e=m-4$, and let $n\le|P|$. Choose $n$ columns $S\subseteq P$ and a bijection $\tau:S\to\{0,\dots,n-1\}$.

1. By Theorem 2 and restriction, $\mathrm{lab}$ is MR on $K_{4,S}$. Its entries satisfy $|w^0_iu_l|,|w^1_iv_l|\le3(B-1)$ and $|w^2_i(u_l+v_l)|\le6(B-1)$.
2. By Theorem 3, $\mathrm{ext}(\mathrm{lab},\tau)$ is MR on $K_{m,S}$. Its private entries lie in $\{0,\dots,n-1\}$.
3. Concatenating the three blocks and the private block is an injective additive map $(\mathbb Z^d)^3\times\mathbb Z^e\to\mathbb Z^{3d+e}$. By Theorem 4 the flattened labeling is MR.
4. Set $L_l=12mB$ on the $3d$ block coordinates and $L_l=2mn$ on the $e$ private coordinates. Then $2m|x_l|\le12m(B-1)<12mB$ and $2m|x_l|\le2m(n-1)<2mn$. By Bertrand's postulate there is a prime $p$ with $\prod_lL_l<p\le2\prod_lL_l$. By Theorem 5, the encoded labeling over $\mathbb F_p$ is MR.

By Proposition 7 of [2], as recalled in Section 1.1, this gives an MR $(m,n,1,1,1)$ grid code over $\mathbb F_p$ with
$$p\ \le\ 2\,(12mB)^{3d}\,(2mn)^{m-4}.\tag{$*$}$$

### 4.7 Proof of Theorem 1

Fix $m\ge4$ and $\varepsilon>0$, and choose an integer $B\ge2$ with $B^{\varepsilon/6}\ge12m$, for example $B=\lceil(12m)^{6/\varepsilon}\rceil$. Then $12mB\le B^{1+\varepsilon/6}$, so
$$(12mB)^{3d}\le B^{3d(1+\varepsilon/6)}=\bigl(B^{2d}\bigr)^{3/2+\varepsilon/4}.$$
Given $n\ge1$, let $d\ge4$ be the least integer with $N(d)\ge n$. It exists because $N(d)\to\infty$. Then $|P|\ge n$, so Section 4.6 applies.

- If $d>4$, then $N(d-1)<n$, so $B^{2d}<20(d-1)^3B^8n$. If $d=4$, then $B^{2d}=B^8$. In both cases $B^{2d}\le21d^3B^8n$.
- There is $d_0(B)$ with $B^{d-6}\ge20d^3$, that is $N(d)\ge B^d$, for all $d\ge d_0(B)$. If $d>\max(4,d_0(B)+1)$, then $n>N(d-1)\ge B^{d-1}$. Hence $d\le\max(4,\,d_0(B)+1,\,1+\log_Bn)=O_B(\log n)$.

Substituting into $(*)$,
$$p\ \le\ 2\,(21d^3B^8n)^{3/2+\varepsilon/4}\,(2mn)^{m-4}\ =\ n^{m-5/2+\varepsilon/4}\cdot2\,(21d^3B^8)^{3/2+\varepsilon/4}(2m)^{m-4}.$$
With $m$, $\varepsilon$ and $B$ fixed, the last factor is $O((\log n)^{9/2+3\varepsilon/4})=n^{o(1)}$. So $p\le n^{m-5/2+\varepsilon}$ for all $n\ge n_0(m,\varepsilon)$.

For the $o(1)$ form, apply this with $\varepsilon=1/j$ for $j=1,2,\dots$ and let $\varepsilon(n)=1/j$ for $n_0(m,1/j)\le n<n_0(m,1/(j+1))$, taking the thresholds increasing. Then $\varepsilon(n)\to0$ and $q(m,n,1,1,1)\le n^{m-5/2+\varepsilon(n)}$ for all large $n$. $\square$

Two remarks on the statement. First, the exponent $m-5/2+\varepsilon$ beats the baseline $m-2$ only for $\varepsilon<1/2$. Second, $B$ must grow as $\varepsilon\to0$. For a fixed $B$, $(*)$ gives only $n^{(3/2)(1+\ln(12m)/\ln B)+m-4+o(1)}$, so the radix overhead adds a positive constant to the exponent.

### 4.8 The exhaustive check

`verification/check_small.py` builds the $24$-column class of Computation 1 and enumerates all simple cycles of the four-row labeling exactly. Cycles with two or three rows are enumerated directly. For four rows, each of the three cyclic orders is handled by meet-in-the-middle: the partial sums of the first two terms are stored, and the script then searches for pairs that cancel them with all four columns distinct. Each row order is taken once up to rotation and reversal. For $k=2$ both column orders are visited, so the $816{,}960$ checks cover $815{,}304$ distinct cycles. The negative control uses the same columns with $w^0=w^1=w^2=(0,1,2,3)$. It finds $64$ zero-sum cycles and recomputes one of them from the definition. This is a sanity check of Theorem 2 on one instance and is independent of the Lean proof.

### 4.9 Formalization

The Lean development is one module, `MRGridH1Sphere`. Lemma 1 is `sphere_eq`, with consequences `all_eq_of_strict` (strict) and `pair_of_pe` (lone sign). The block decomposition is `cyc_components`, the eliminated relation is `comb`, and the sign certificates are `cert2`, `cert3` and `cert4`, proved by `decide`. Section 4.2 is `core_small`, `core4` and `core`, and Theorem 2 is `four_row_mr`. Theorems 3–5 are `extend_mr`, `map_mr` and `encode_mr`, with the mixed-radix lemma `encode_bound`.

Not formalized are the restriction to a subset of columns, the counting of Section 4.5, the flattening map of Section 4.6 step 3 (Theorem 4 is applied to it on paper), Bertrand's postulate, the exponent estimate of Section 4.7, and the equivalence with MR codes from [2, Proposition 7].

## 5. Limitations and Open Questions

1. **Upper bound only.** For constant $m\ge4$ the correct exponent is still unknown. It lies between $1$ and $m-5/2$, and the best lower bound we know is $n\exp(\Omega(\log^*n))$ (Section 1.2). A lower bound $q(4,n,1,1,1)\ge n^{1+\delta}$ with fixed $\delta>0$ would be new.
2. **Where the gain comes from.** The saving of $1/2$ in the exponent comes entirely from the four-row block. Each further row still costs a full factor of about $n$ through its private coordinate.
3. **Fixed $m$.** The constants and $n_0(m,\varepsilon)$ grow quickly with $m$ and $1/\varepsilon$. The theorem says nothing about growing $m$.
4. **What is formalized.** Lean checks Theorems 2–5. The asymptotic Theorem 1 is a paper proof built on them, as listed in Section 4.9.
5. **Method.** Using spheres to force equal points by strict convexity is in the spirit of Behrend's construction of sets without three-term progressions. The new ingredients are the three weighted blocks and the elimination step for four-row cycles.
6. **Literature search.** We checked [2] and the survey [3]. A 2026 survey of MR codes by Martínez-Peñas and Lalitha was available to us only as an abstract. A literature search cannot exclude independent work.

## 6. Provenance, Verification Summary, and References

### 6.1 Provenance and review

This discovery was developed through AI-assisted research and formalization (`review_status: internally-reviewed`). Claims `T2`–`T5` are verified mechanically by Lean 4 (`v4.36.0` with Mathlib) with zero `sorry` and standard axioms only. Claim `C1` is an exact computation. Claim `T1` rests on the paper proof in Sections 4.5–4.7. Two blinded internal referees from different model families re-derived the counting, Bertrand and exponent steps and found no blocking defect. A separate internal literature priority screen found no prior bound of this kind. No external human peer review or third-party independent reproduction has been performed.

### 6.2 Verification summary

| Claim ID | Kind | Evidence method | Paper anchor |
| :--- | :--- | :--- | :--- |
| `T1` | `theorem` | `analytical-proof` | `#t1` |
| `T2` | `theorem` | `lean-formalized` | `#t2` |
| `T3` | `theorem` | `lean-formalized` | `#t3` |
| `T4` | `theorem` | `lean-formalized` | `#t4` |
| `T5` | `theorem` | `lean-formalized` | `#t5` |
| `C1` | `construction` | `exact-computation` | `#c1` |

### 6.3 References

1. P. Gopalan, G. Hu, S. Kopparty, S. Saraf, C. Wang, and S. Yekhanin, *Maximally recoverable codes for grid-like topologies*, Proceedings of the 28th Annual ACM-SIAM Symposium on Discrete Algorithms (SODA 2017), 2092–2108, [doi:10.1137/1.9781611974782.136](https://doi.org/10.1137/1.9781611974782.136).
2. J. Brakensiek, M. Dhar, and S. Gopi, *Improved constructions and lower bounds for maximally recoverable grid codes*, 2025, [arXiv:2509.15013](https://arxiv.org/abs/2509.15013).
3. J. Brakensiek and V. Guruswami, *Maximal recoverability: a nexus of coding theory*, 2026, [arXiv:2602.22042](https://arxiv.org/abs/2602.22042).
4. D. Kane, S. Lovett, and S. Rao, *The independence number of the Birkhoff polytope graph, and applications to maximally recoverable codes*, SIAM Journal on Computing 48(4):1425–1435, 2019, [doi:10.1137/18M1205856](https://doi.org/10.1137/18M1205856).
5. D. Král', O. Serra, and L. Vena, *A combinatorial proof of the removal lemma for groups*, Journal of Combinatorial Theory, Series A 116(4):971–978, 2009, [doi:10.1016/j.jcta.2008.12.003](https://doi.org/10.1016/j.jcta.2008.12.003).
6. J. Fox, *A new proof of the graph removal lemma*, Annals of Mathematics 174(1):561–579, 2011, [doi:10.4007/annals.2011.174.1.17](https://doi.org/10.4007/annals.2011.174.1.17).
