# Stembridge's Monomial Characters on Products of Interval Sums

## Abstract

For any partition, the associated monomial character takes nonnegative values on products of interval sums. We derive this from coefficientwise positivity of monomial immanants in triangular factor coordinates. A Frobenius identity extracts a constant term from a normalized symmetric function of annular holonomy. We identify that function with one cluster theta function, then encode an arbitrary interval product by a single coefficient in larger dimension.

## 1. Problem, Prior Work, and Contribution

The conjecture of Stembridge (1992) asks for positivity after multiplying sums over consecutive symmetric subgroups. Ganesh and Nguyen [GN, Conjecture 1.1 and Theorem 1.5] state this problem and prove the two-row case. In symmetric function terms the question asks whether the cycle enumerator of each product has nonnegative coefficients in the complete basis.

Tang [T, Theorem 1.1] proves nonnegativity on real totally nonnegative matrices. His identification of the normalized holonomy function with a single theta function underlies Parts 2, 3.2–3.3 and 4–7 below. We give the argument in detail. Our contributions are the direct Laurentness calculation in Part 3.1, coefficientwise extraction in Part 8 and the routing construction in Part 9. In particular, coefficient extraction needs control of individual terms that a numerical inequality alone does not supply.

## 2. Setup, Definitions, and Assumptions

**Conventions.** m\_$\lambda$, h\_$\lambda$, e\_$\lambda$, p\_$\lambda$ are the usual symmetric functions, \<,\> is the Hall inner product, c(w) is the cycle type of w. For $\lambda$ $\vdash$ n put $\phi$\_$\lambda$(w) = \<m\_$\lambda$, p\_{c(w)}\>, extended linearly to C[S\_n]. Since \<m\_$\lambda$, h\_$\mu$\> = $\delta$\_{$\lambda \mu$}, $\phi$\_$\lambda$(w) is the coefficient of h\_$\lambda$ in p\_{c(w)}. For 1 $\le$ i \< j $\le$ n, x\_{ij} is the sum of all w in S\_n fixing every k outside {i,...,j}.

Write $e_{ij}$ for a matrix unit. For $N\ge 1$ put $r=N-1$. Multiply factors from left to right in the following orders, omitting empty blocks.

- For $U$, use $I+u e_{i,i+1}$ with indices $(1,\ldots,r)(1,\ldots,r-1)\cdots(1)$.
- For $L$, use $I+\ell e_{i+1,i}$ with indices $(r,\ldots,1)(r,\ldots,2)\cdots(r)$.

Use independent commuting variables for every occurrence and for the entries of $T=\operatorname{diag}(t_1,\ldots,t_N)$. Set $\operatorname{Imm}_f(A)=\sum_w f(w)\prod_i a_{i,w(i)}$.

**Notation.** For a Laurent polynomial f, [X\^a]f is the coefficient of X\^a, and CT is the constant term. [a]\_+ = max(a,0). N includes 0.

## 3. Main Results

<a id="t1"></a>

**T1 (Theorem 0.1).** For every $n\ge 1$, every $\lambda\vdash n$ and every finite product $\pi$ of interval sums $x_{ij}$ in $\mathbb C[S_n]$, including the empty product, $\phi_\lambda(\pi)\ge 0$.

<a id="t2"></a>

**T2 (Theorem 0.2).** For every $N\ge 1$ and every $\lambda\vdash N$, the polynomial $\operatorname{Imm}_{\phi_\lambda}(UTL)$ has nonnegative integer coefficients in the independent variables of Section 2.

## 4. Method, Construction, and Evidence

Parts 1–8 prove T2 and Part 9 derives T1. Local equation and lemma numbers refer to these parts. We use the four published results listed under [GHK], [GS], [GHKK] and [DM] as external inputs. We use only the classical limits of the quantum results.

### Part 1. The Frobenius identity

For g $\in$ GL\_n put F\_$\lambda$(g) = m\_$\lambda$(eig g)/det g, where m\_$\lambda$(eig g) is the corresponding polynomial in the coefficients of the characteristic polynomial. It is conjugation invariant and invariant under g $\to$ cg.

**Lemma 1.1.** For Z = diag(z\_1,...,z\_n) and any n$\times$n matrix A, [z\_1...z\_n] m\_$\lambda$(eig(ZA)) = Imm\_{$\phi$\_$\lambda$}(A). If A is invertible, Imm\_{$\phi$\_$\lambda$}(A) = det(A)$\cdot$[z\^0] F\_$\lambda$(ZA).

*Proof.* p\_j(eig(ZA)) = tr (ZA)\^j. In p\_$\rho$(eig(ZA)), a term of squarefree degree z\_1...z\_n determines a permutation w of cycle type $\rho$. Each j-cycle has j starting points and the traces of equal length can be assigned to the cycles in m\_j($\rho$)! ways, so [z\_1...z\_n]p\_$\rho$(eig ZA) = z\_$\rho$ $\Sigma$\_{c(w)=$\rho$} $\Pi$ a\_{i,w(i)}. Now m\_$\lambda$ = $\Sigma$\_$\rho$ z\_$\rho$\^{-1}\<m\_$\lambda$,p\_$\rho$\> p\_$\rho$. The second formula follows from det(ZA) = z\_1...z\_n det A. $\square$

From here to the end of Part 7, n $\ge$ 2 and r = n$- 1$.

---

### Part 2. Word seeds and local moves

Put E\_i = I + e\_{i,i+1}, F\_i = I + e\_{i+1,i}, H\_i(t) = diag(t,...,t,1,...,1) with i entries t (1 $\le$ i $\le$ r); H\_0(t) = I, H\_n(t) = tI. The letter i stands for E\_i and $-$i for F\_i.

**Seeds.** A seed is a basis (e\_v) of a lattice with an integral skew form $\Omega$; B\_{uv} = $\Omega$(e\_u,e\_v), and X\_v = X\^{e\_v}. Mutation at k:

(2.1) X\_k' = X\_k\^{-1}, X\_v' = X\_v (1 + X\_k\^{$-$sgn B\_{vk}})\^{$-$B\_{vk}} for v $\ne$ k,

B' has the signs in row and column k changed and B'\_{uv} = B\_{uv} + [B\_{uk}]\_+[B\_{kv}]\_+ $-$ [$-$B\_{uk}]\_+[$-$B\_{kv}]\_+ otherwise. In lattice terms e\_k' = $-$e\_k, e\_v' = e\_v + [$\Omega$(e\_v,e\_k)]\_+ e\_k, combined with A\_p(X\^a) = X\^a(1+X\^p)\^{$\Omega$(p,a)}, p = e\_k: indeed A\_p(X\^{e\_v'}) equals X\_v(1+X\_k)\^{$-$B\_{vk}} if B\_{vk} $\le$ 0, and X\_vX\_k\^{B\_{vk}}(1+X\_k)\^{$-$B\_{vk}} = X\_v(1+X\_k\^{-1})\^{$-$B\_{vk}} if B\_{vk} \> 0.

**Cyclic words.** Let D be a cyclic word in the letters $\pm 1$,...,$\pm$r in which every root i occurs. It has one variable for each interval between cyclically successive occurrences of $\pm$i, for each i. The *evaluation* of D is the product of its letters in order, starting at any cut, with H\_i(x) inserted in each root-i interval with variable x (the place inside the interval is irrelevant, as H\_i commutes with E\_j, F\_j for j $\ne$ i; an interval through the cut is put at one end). Changing the cut conjugates the evaluation. The exchange form is a sum of tile forms, one for each letter: for a letter +i with left and right root-i intervals L, R, and j a neighbouring root with interval J through the letter,

(2.2) B\_{L,R} = $- 1$, B\_{L,J} = 1/2, B\_{R,J} = $- 1$/2 (and skew-symmetric entries);

for $-$i the opposite form. For two intervals of neighbouring roots the number of contributing ends is even, so the sums are integers.

**Local moves.** Letters of opposite sign and different roots commute, as do letters whose roots differ by at least 2. Put c = x/(1+x). The following identities hold in GL\_n.

(2.3) *Merge.* E\_iH\_i(x)E\_i = H\_i(1+x)E\_iH\_i(c), F\_iH\_i(x)F\_i = H\_i(c)F\_iH\_i(1+x).

(2.4) *Braid*, |i$-$j| = 1:
H\_i(a)H\_j(b)E\_iH\_i(x)E\_jH\_j(c)E\_iH\_i(d) = H\_i(a(1+x)) H\_j(bx/(1+x)) E\_jH\_j(x\^{-1})E\_iH\_i(dx/(1+x))E\_jH\_j(c(1+x)),
and the same with F for E and a' = ax/(1+x), b' = b(1+x), c' = cx/(1+x), d' = d(1+x). (Here c in H\_j(c) is a free variable.)

(2.5) *Mixed swap.*
E\_iH\_i(x)F\_i = H\_{i$- 1$}(c)H\_i(1+x)F\_iH\_i(x\^{-1})E\_iH\_i(1+x)H\_{i+1}(c),
F\_iH\_i(x)E\_i = H\_{i$- 1$}(1+x)H\_i(c)E\_iH\_i(x\^{-1})F\_iH\_i(c)H\_{i+1}(1+x).

*Check.* (2.3): 2$\times 2$ blocks. (2.4): after removing the common outer H-factors both sides have, in rows i..i+2 (or i$- 1$..i+1), the block [[x,x+1,1],[0,1,1],[0,0,1]] for j = i+1 and [[x,x,x],[0,x,x+1],[0,0,1]] for j = i$- 1$, with x above and 1 below; the F-version is the transpose. (2.5): the 2$\times 2$ blocks are [[x+1,1],[1,1]] and [[x,x],[x,x+1]], with x above (c$^{2}$(1+x)$^{2}$/x = x) and 1 below. $\square$

Each move is the mutation (2.1) at the interval x. The column of B at x, before cyclic identification, is: merge (positive) ($- 1$,+1) on (i\_L,i\_R); positive braid ($- 1$,+1,+1,$- 1$) on (i\_L,i\_R,j\_L,j\_R); swap E\_iF\_i $\to$ F\_iE\_i: ($- 1$,$- 1$) on the exterior root-i intervals and +1 on each neighbouring-root interval; the negative or reverse moves have the opposite column. With (2.1) this gives exactly the H-factors in (2.3)–(2.5). For the forms: for u,v $\ne$ x the change B'\_{uv}$-$B\_{uv} is +1 if (B\_{ux},B\_{vx}) = (1,$- 1$), $- 1$ if ($- 1$,1), 0 otherwise. For a positive merge this changes B(i\_L,i\_R) by $- 1$ (from two tiles with x between them to one tile); for the positive braid the changes are $- 1$ on (i\_L,i\_R), $- 1$ on (i\_L,j\_L), +1 on (i\_R,j\_R), +1 on (j\_L,j\_R); for a mixed swap $- 1$ from each exterior root-i interval to each neighbouring-root interval. Comparing with (2.2) these are the differences between the tile sums of the two words.

**Cyclic identification.** Intervals that are exterior to a local patch may coincide in the cyclic word. Replace identified coordinates by their product and add the exchange entries. Mutation at an un-identified vertex x commutes with this as long as, in every fibre, the entries B\_{$\cdot$,x} have one weak sign: multiply the factors in (2.1), and use [$\Sigma$b\_j]\_+ = $\Sigma$[b\_j]\_+ for numbers of one weak sign. In all words used below every root occurs with both signs. For a braid or merge a letter of the opposite sign and the same root lies outside the patch, so i\_L $\ne$ i\_R and j\_L $\ne$ j\_R. For a mixed swap the two exterior root-i intervals may coincide, but their entries have equal sign (the sum is $\pm 2$); the interval x itself is a single vertex. So all moves are mutations of cyclic word seeds.

**Retained vertices.** After a merge, the word seed has one interval fewer. Keep the mutated middle vertex in the full seed and call it *inactive*. The active principal submatrix is the matrix of the current word, and the evaluation involves only active variables. This persists: mutation at an active vertex changes active coordinates and the active submatrix by formulas involving only these.

**The source seed.** Let S\_b = (r,r$- 1$,...,b), W = S\_1S\_2...S\_r, $\rho$(i) = r+1$-$i, and

(2.6) D\_0 = ($\rho$(W), $-$W): the positive block (1..r)(1..r$- 1$)...(1), then the negative block $-$(r..1)$-$(r..2)...$-$(r).

Its seed $\Sigma$\_0 has r(r+1) vertices, all mutable. "Full seed" means a seed mutation equivalent to $\Sigma$\_0. Let up(X) be the ring of elements of the function field that are Laurent polynomials in every full seed.

---

### Part 3. F\_$\lambda$ on the full cluster variety

Evaluate D\_0 at its variables and apply F\_$\lambda$; the result is again denoted F\_$\lambda$. It is a Laurent polynomial on the torus of $\Sigma$\_0, since the evaluation has polynomial entries and monomial determinant.

#### 3.1 Universal Laurentness

**Lemma 3.1.** An element of the function field that is Laurent in $\Sigma$\_0 and in each mutation $\mu$\_k($\Sigma$\_0), k running over all vertices, lies in up(X).

*Proof.* This is the X-case of [GHK]. By Lemma 3.8(5) the union of the torus of $\Sigma$\_0 and its neighbours agrees with the variety U\_{$\Sigma$\_0,X} outside codimension two, and by Theorem 3.9(1) the same variety agrees, outside codimension two, with the union of the tori of any finite subtree of seeds containing these. All varieties involved are S\_2, so the rings of functions coincide. No coprimality is assumed in the X-case. The standing assumption there, that no row of the exchange matrix vanishes, holds: the interval k of root i has an adjacent root-i interval, and by (2.2) B between them is $\pm 1$, or $\pm 2$ if the two neighbours of k coincide, which happens only for n = 2 (see the columns in Part 2). $\square$

**Lemma 3.2.** F\_$\lambda$ $\in$ up(X).

*Proof.* Consider the mutation of $\Sigma$\_0 at an interval k of root i. There are three kinds.

*(a) k lies between two successive letters +i of the positive block.* These are in consecutive groups (1..m)(1..m$- 1$) with i $\le$ m$- 1$, so between them there are the letters i+1,...,m,1,...,i$- 1$. Thus there is exactly one letter i+1 and, if i $\ge$ 2, exactly one letter i$- 1$. Letters $\ge$ i+2 commute to the right past 1,...,i, and letters $\le$ i$- 2$ commute to the left past i+1 and i. So, as i$- 1$ and i+1 commute, the positive block contains consecutively i, i$- 1$, i+1, i. Use factor parameters: I + u e\_{i,i+1} = H\_i(u)E\_iH\_i(u)\^{-1} and I + $\ell$ e\_{i+1,i} = H\_i($\ell$)\^{-1}F\_iH\_i($\ell$). In these the evaluation is U T L as in Theorem 0.2 (up to scalars and conjugation), and every variable of $\Sigma$\_0 is a Laurent monomial in u,t,$\ell$:

(3.1) u\_next/u\_prev; (t\_i/t\_{i+1})/(u\_last $\ell$\_first); $\ell$\_prev/$\ell$\_next; o\_i = $\ell$\_last u\_first,

for intervals inside the positive block, across the diagonal, inside the negative block, and across the seam. These monomials are algebraically independent: let a product of powers of them be 1. For each i, only the diagonal variable of root i contains t\_i/t\_{i+1}, so its exponent is 0. Then only o\_i has nonzero total degree in the parameters u of root i, so its exponent is 0. The remaining ratios of successive parameters are independent. Let the four factors have parameters u, v, w, u' (roots i, i$- 1$, i+1, i; v is absent if i = 1). Their product differs from I in the entries: v at (i$- 1$,i), u+u' at (i,i+1), w at (i+1,i+2), vu' at (i$- 1$,i+1), uw at (i,i+2). We have X\_k = u'/u. Put

P = u+u', x' = u/u' = X\_k\^{-1}, $\alpha$ = vu'/(u+u') = v/(1+x'), $\beta$ = wu'/(u+u') = w/(1+x').

By (2.2) the entries B\_{$\cdot$,k} are $- 1$ at the root-i interval to the left, +1 at the one to the right, and, for j = i$\pm 1$, +1 at the root-j interval containing the left letter i and $- 1$ at the one containing the right letter i. (If i\_L and i\_R were equal there would be only two letters of root i; but $-$i also occurs. Likewise for j.) So by (2.1) the mutated variables are obtained from those of (3.1) as follows. The neighbours of root i: u$\cdot$(1+X\_k) = P, so u is replaced by P in the left one, and u' by P in the right one. The neighbours of root j = i$- 1$: the left one contains v as its right end, and v is replaced by v(1+X\_k\^{-1})\^{-1} = $\alpha$; the right one contains v\^{-1}, replaced by v\^{-1}(1+X\_k) = 1/($\alpha$x'). The same for j = i+1 with w, $\beta$. All other variables are unchanged. The change of variables from (u,u',v,w) to (P,x',$\alpha$,$\beta$) is birational, with inverse u = x'P/(1+x'), u' = P/(1+x'), v = $\alpha$(1+x'), w = $\beta$(1+x') (for i = 1 there is no v and no $\alpha$); so P, x', $\alpha$, $\beta$ and the remaining u,t,$\ell$ are independent variables, and all variables of $\mu$\_k($\Sigma$\_0) are Laurent monomials in them. The matrix entries above are

v = $\alpha$(1+x'), u+u' = P, w = $\beta$(1+x'), vu' = $\alpha$P, uw = $\beta$x'P,

so F\_$\lambda$ is a Laurent polynomial in P, x', $\alpha$, $\beta$ and the rest. Now F\_$\lambda$ is also a rational function of the variables of $\mu$\_k($\Sigma$\_0). These are Laurent monomials, and they are algebraically independent because mutation is birational and the variables (3.1) are independent. So they span a sublattice K' of the character lattice K of the bigger torus. Write F\_$\lambda \cdot$h = g with g, h Laurent polynomials with exponents in K', h $\ne$ 0. Decompose F\_$\lambda$ according to K/K'. The components of nonzero degree are annihilated by h, hence vanish. So F\_$\lambda$ has exponents in K', i.e. it is Laurent in $\mu$\_k($\Sigma$\_0).

*(a') k lies between two successive letters $-$i of the negative block.* They are in consecutive groups $-$(r..k\_0)$-$(r..k\_0+1) with k\_0+1 $\le$ i, so i $\ge$ 2, and between them there are the letters $-$(i$- 1$),...,$-$k\_0,$-$r,...,$-$(i+1). Thus there is exactly one letter $-$(i$- 1$) and, if i \< r, exactly one letter $-$(i+1); if i = r there is none. Letters $-$j with j $\ge$ i+2 commute to the left past $-$(i$- 1$),...,$-$k\_0 and past the first $-$i; letters $-$j with j $\le$ i$- 2$ commute to the right past $-$(i+1) and past the second $-$i. So the block contains consecutively $-$i, $-$(i$- 1$), $-$(i+1), $-$i, with parameters $\ell$, m, w, $\ell$'; for i = r the third letter, w, $\beta$ below and the neighbours of root i+1 are absent, and everything else is unchanged. The product has the entries m at (i,i$- 1$), $\ell$+$\ell$' at (i+1,i), w at (i+2,i+1), $\ell$m at (i+1,i$- 1$), w$\ell$' at (i+2,i). Here X\_k = $\ell$/$\ell$'. Put P = $\ell$+$\ell$', x' = $\ell$'/$\ell$, $\alpha$ = m$\ell$/($\ell$+$\ell$') = m/(1+x'), $\beta$ = w$\ell$/($\ell$+$\ell$') = w/(1+x'). The column B\_{$\cdot$,k} is the negative of that in (a). The mutated variables arise by replacing $\ell$, $\ell$' by P in the two root-i neighbours. In the neighbours of root i$- 1$, m\^{-1} in the left one is replaced by m\^{-1}(1+X\_k) = (1+x')/(mx') = 1/($\alpha$x') and m in the right one by m(1+X\_k\^{-1})\^{-1} = $\alpha$; the same for w, $\beta$. The entries are m = $\alpha$(1+x'), P, w = $\beta$(1+x'), $\ell$m = $\alpha$P, w$\ell$' = $\beta$x'P, and we conclude as in (a).

*(b) k is the interval from the last +i to the first $-$i.* Between these letters there are positive letters $\le$ i$- 1$, followed by negative letters $-$j with j $\ge$ i+1. The latter commute to the left past the former and past +i. Then $-$i commutes to the left past the positive letters $\le$ i$- 1$. After these commutations +i and $-$i are adjacent, and by Part 2 $\mu$\_k($\Sigma$\_0) is the seed of the word with the two letters exchanged. F\_$\lambda$ is F\_$\lambda$ of the evaluation of that word, hence Laurent.

*(c) k is the interval from the last $-$i through the seam to the first +i.* Between are negative letters $-$j, j $\ge$ i+1, and then positive letters $\le$ i$- 1$. The latter commute to the left past the former and past $-$i, and +i then commutes to the left past the $-$j. Conclude as in (b).

By Lemma 3.1, F\_$\lambda$ $\in$ up(X). $\square$

#### 3.2 The quiver and the finite theta expansion

**Lemma 3.3.** The quiver of $\Sigma$\_0 is the quiver of the PGL\_n cluster structure (Fock–Goncharov n-triangulation, boundary vertices deleted) of the annulus with one marked point on each boundary circle, for its triangulation by two triangles.

*Proof.* Each tile (2.2) is a sum over the neighbours j = i$\pm 1$ of half-weight oriented 3-cycles on (L,J,R): B\_{L,J} = 1/2, B\_{J,R} = 1/2, B\_{R,L} = 1/2 if both neighbours exist; for i = 1 or i = r one adds the missing neighbour as row 0 or row n, to be deleted as frozen. So the quiver is a union of oriented triangles with half-weight edges. Consider the positive block. Root i occurs n$-$i times and has n$-$i+1 intervals when the block is regarded as a word with two free ends. In the block, the letters i and i+1 alternate: i,i+1,i,...,i+1,i. Put the intervals of root i on the horizontal line at height i of a triangle subdivided into n$^{2}$ small triangles; the line at height i has n$-$i+1 vertices. The letters i give the n$-$i upward small triangles between heights i and i+1 (tile of i with neighbour i+1), and the letters i+1 give the n$-$i$- 1$ downward ones (tile of i+1 with neighbour i); by alternation the incidences are those of the subdivided triangle. Height 0 is the boundary edge and is deleted. This is the n-triangulation of a triangle, with one edge on the boundary, the free left ends on the second edge, and the free right ends on the third. The negative block is the same after i $\to$ n$-$i, and with the opposite orientation of tiles, which corresponds to reading the word from right to left: root i occurs i times, has i+1 intervals, and height n is the boundary edge. The two blocks are glued along the diagonal and along the seam, matching the vertices at equal height i, and adding the half-weights. The result is the n-triangulation of two triangles, glued along two edges each, with the remaining edge of each on a boundary circle; this is the annulus with one marked point on each circle. $\square$

(The identification of all quivers for 2 $\le$ n $\le$ 7 is also checked by computer.)

**Lemma 3.4.** The regular theta functions are a vector-space basis of up(X), for each full seed as initial seed. In particular F\_$\lambda$ = $\Sigma$\_{s$\in$S} c\_s $\vartheta$\_{$\nu$\_s}, with S finite, distinct labels $\nu$\_s, c\_s $\ne$ 0 and every $\vartheta$\_{$\nu$\_s} $\in$ up(X).

*Proof.* By [GS, Definition 1.1, Theorem 1.3] and Lemma 3.3 the Donaldson–Thomas transformation K of this quiver is a cluster transformation, and it is a cluster DT-transformation in the sense of [GS, Definition 1.15]: its tropicalization carries the basic tropical points l\_i\^+ (coordinate vectors) to l\_i\^- (their negatives). As it is a cluster transformation, all l\_i\^+ and l\_i\^- lie in the cluster complex, which is therefore not contained in a half-space; this is the observation in [GS, proof of Theorem 1.17]. [GHKK] uses the same tropical space, up to a global sign and the reversal of all arrows. Neither matters: the set {l\_i\^$\pm$} is stable under the sign, and if i denotes the inversion of all coordinates, then iK\^{-1}i is a cluster DT-transformation of the opposite quiver. The same conclusion is drawn from [GS] in [GHKK, Example 0.15]. Now [GHKK, Definition 8.27, Proposition 8.28] gives the basis. Apply this to F\_$\lambda$, Lemma 3.2. $\square$

By [DM, Theorem 1.1] (or [GHKK]) every regular theta function has nonnegative integer Laurent coefficients in every full seed.

#### 3.3 Reduction to a path

**Lemma 3.5.** There is a sequence of moves, all of them mutations of full seeds, from D\_0 to the word

(3.2) E\_rE\_{r$- 1$}...E\_1F\_1F\_2...F\_r.

*Proof.* Let v be an all-negative word containing every root. Reduce (v,W) to (v,(1,...,r)). The intermediate positive words are T\_{j,k} = (1,...,j)(r$-$k,...,j+1)S\_{j+2}...S\_r, 0 $\le$ j $\le$ r$- 1$, 0 $\le$ k $\le$ r$-$j$- 1$; T\_{0,0} = W, T\_{j,r$-$j$- 1$} = T\_{j+1,0}, T\_{r$- 1$,0} = (1,...,r). Let k $\le$ r$-$j$- 2$ and a = r$-$k $\ge$ j+2. Commute the letter a in the second group left past 1,...,j; move it left through v by commutations and mixed swaps; rotate the cut, so that a is at the end of the word; commute it left past S\_{a+2},...,S\_r. It remains to replace S\_aS\_{a+1}a by S\_aS\_{a+1}. Do this by induction on r$-$a. If a = r it is the merge rr $\to$ r. If a \< r, then, with commutations and one braid,

S\_aS\_{a+1}a = S\_{a+1} a S\_{a+2} (a+1) a $\leftrightarrow$ S\_{a+1}S\_{a+2} a(a+1)a $\leftrightarrow$ S\_{a+1}S\_{a+2}(a+1)a(a+1).

By induction S\_{a+1}S\_{a+2}(a+1) $\to$ S\_{a+1}S\_{a+2}, and a commutes left past S\_{a+2}, giving S\_{a+1}aS\_{a+2}(a+1) = S\_aS\_{a+1}. So (v,T\_{j,k}) $\to$ (v,T\_{j,k+1}), with v restored. Apply the version reflected by $\rho$ to ($-$W,$\rho$(W)), a rotation of D\_0, to get ($-$W,(r,...,1)). Rotate and apply the version with opposite signs, to get (r,...,1,$- 1$,...,$-$r). Every root always occurs with both signs. $\square$

Let x\_i be the variable of the interval following E\_i, and y\_i that following F\_i, in (3.2). These are the 2r active variables; let I be the set of active vertices and J the set of the others. Put d\_n = 1, d\_i = x\_iy\_id\_{i+1}, b\_i = y\_id\_{i+1} for i \< n.

**Lemma 3.6.** (i) The evaluation M of (3.2) is conjugate to a matrix with det(I+tM) = $\Sigma$\_k E\_k(P)t\^k, where P is the path with vertices weighted d\_1,b\_1,d\_2,b\_2,...,b\_r,d\_n in this order and E\_k(P) is the sum over independent sets of size k of products of weights; det M = $\Pi$ d\_i.
(ii) In the order (x\_1,y\_1,...,x\_r,y\_r) the active form B satisfies B\_{j,j+1} = 2, B\_{j,j+2} = $- 1$, B\_{j,k} = 0 for k \> j+2, and det B = n$^{2}$.

*Proof.* (i) Moving the H-factors to the middle gives M = (I+$\Sigma$e\_{i,i+1}) diag(d\_1,...,d\_n)(I+$\Sigma$y\_ie\_{i+1,i}). It is tridiagonal with diagonal entries d\_i+b\_i (i\<n), d\_n, and M\_{i,i+1}M\_{i+1,i} = b\_id\_{i+1}. Let I\_i, J\_i be the independent-set polynomials of the parts of the path beginning at d\_i, b\_i. Then I\_i = J\_i+td\_iI\_{i+1}, J\_i = I\_{i+1}+tb\_iJ\_{i+1}, so I\_i = (1+t(d\_i+b\_i))I\_{i+1} $-$ t$^{2}$b\_id\_{i+1}I\_{i+2}, which is the recurrence of the trailing principal minors of I+tM, with the same initial values. The only independent set of size n is {d\_1,...,d\_n}.
(ii) Both tiles of root i contribute 1 to B(x\_i,y\_i). For consecutive roots, (2.2) gives B(x\_i,x\_{i+1}) = $- 1$, B(y\_i,y\_{i+1}) = $- 1$, B(y\_i,x\_{i+1}) = 2, B(x\_i,y\_{i+1}) = 0. The Pfaffian p\_r satisfies p\_r = 2p\_{r$- 1$}$-$p\_{r$- 2$} by expansion along the first row (after deleting 1 and 3, vertex 2 is joined only to 4, with entry $- 1$), p\_0 = 1, p\_1 = 2; so p\_r = n. $\square$

**The vertex lattice.** Let L be the free lattice on D\_1,B\_1,D\_2,...,B\_r,D\_n, written in this order as V\_1,...,V\_{2n$- 1$}. Let wt(V\_j) = 1, L\_0 = ker wt, and $\Omega$(V\_{j+1},V\_j) = 1, $\Omega$ = 0 on non-adjacent pairs. Put

(3.3) c\_{2i$- 1$} = p\_i = B\_i$-$D\_i, c\_{2i} = q\_i = D\_{i+1}$-$B\_i (1 $\le$ i \< n), $\delta$ = D\_1+...+D\_n.

The c\_j are a basis of L\_0, and with D\_1 a basis of L. $\Omega$(c\_j,c\_{j+1}) = $- 2$, $\Omega$(c\_j,c\_{j+2}) = 1, others 0. So

(3.4) $\iota$(y\_{n$-$i}) = X\^{c\_{2i$- 1$}}, $\iota$(x\_{n$-$i}) = X\^{c\_{2i}}

is an isometry from the active lattice M\_I (with form B) to L\_0. The vector $\delta$ is in the radical of $\Omega$ on L; since $\Omega$ is nondegenerate on L\_0, the radical of L\_R is R$\delta$. Also $\iota$(d\_{n+1$-$i}) = X\^{D\_i$-$D\_1}, $\iota$(b\_{n$-$i}) = X\^{B\_i$-$D\_1}. Let P now denote the path with weights X\^{D\_1},X\^{B\_1},...,X\^{D\_n} and Y its formal spectrum, e\_k(Y) = E\_k(P). The factor X\^{$-$D\_1} cancels in F\_$\lambda$, which has degree 0, and E\_n(P) = X\^$\delta$, so

(3.5) $\iota$(F\_$\lambda$) = X\^{$- \delta$} m\_$\lambda$(Y).

If $\Sigma$a\_jV\_j $\in$ L\_0 then $\Sigma$a\_jV\_j = $- \Sigma$\_j($\Sigma$\_{h$\le$j}a\_h)c\_j. So an element of L\_0 lies in $\Sigma$Nc\_j if and only if all its proper prefix sums are $\le$ 0.

---

### Part 4. Theta function conventions

Let M be the lattice of a full seed (or of the active or the vertex seed; in the latter the c\_j are mutable and D\_1 is frozen), with basis e\_1,...,e\_d, form $\Omega$, and let C = $\Sigma$Ne\_i, summed over mutable i. $\Omega$ may be degenerate, so positions of walls are taken in an extended space. Let $\widehat M$ = M$\oplus$Z\^d, and for v $\in$ M put $\widehat Q$(v) = ($\Omega$\^Tv,v) $\in$ $\widehat M$\^*. The scattering diagram in $\widehat M$\_R has, for each mutable i, the initial wall $\widehat Q$(e\_i)\^$\perp$ with function 1+x\^{e\_i}y\_i (y\_i records root degree), and velocities and exponents lie in E = M$\oplus 0$. The *initial negative chamber* is the set where $\widehat Q$(e\_i) is negative for all mutable i. Endpoints Q are chosen in it and so that

(4.1) Q lies in no proper rational linear hyperplane of $\widehat M$\_R.

Such points are dense in every open set.

*Comparison with [DM].* Let T(m,a) = ($\Omega$\^Tm$-$a,m). With the principal datum P\_A(v) = ($\Omega$\^Tv,v) for roots and Q\_A(v) = (v,0) for normals, one has T(v,0) = P\_A(v) and T\^*($-$Q\_A(v)) = $\widehat Q$(v). Reversing all normals reverses both crossing orientations and pairings and leaves the wall crossings unchanged. So our negative chamber is the positive chamber for the principal A-datum, and T($\nu$,0) = ($\Omega$\^T$\nu$,$\nu$) is the embedding by which the X-theta functions are defined in [DM, §§4.3–4.4, Lemma 4.6, §4.7.2]. In the negative chamber the theta functions are the expansions in the given seed.

*Facts used.* (i) Walls are rational cones in rational hyperplanes, joints span rational subspaces of codimension $\ge$ 2, and modulo any root degree there are finitely many nontrivial walls. (ii) A broken line is a piecewise linear path $\Gamma$: ($- \infty$,0] $\to$ $\widehat M$\_R ending at Q, with velocity $-$m on a segment with exponent m, and with finitely many bends. At a wall with normal $\ell$ and incoming exponent m with $\ell$(m) \> 0 (choose the sign of $\ell$; $\ell$ = $\pm \widehat Q$(v) with v $\in$ C primitive, which is primitive in $\widehat M$\^*; f the product of the wall functions there with multiplicities) the new monomial is a term of x\^m f\^{$\ell$(m)}. Since $\ell$(m) is not changed by the bend, no exponent after a bend is 0; so a broken line with an exponent 0 is constant and belongs to $\nu$ = 0. (iii) The diagram is chosen in its equivalence class so that all wall functions are of the form (1+x\^vy\^v)\^c, v $\in$ C, c a positive integer [GHKK, Theorem 1.13]. So they, and products of them, have nonnegative coefficients and constant term 1; hence the exponents of f\^N, N $\ge$ 1, are exactly the sums of N exponents of f. The coefficients of the theta functions are nonnegative integers too [DM, Theorems 3.9, 3.10; GHKK], and

(4.2) $\Theta$\_$\nu$(x,y) = x\^$\nu$ $\Sigma$\_{q$\in$C} a\_{$\nu$,q}x\^qy\^q, a\_{$\nu$,q} $\in$ N, a\_{$\nu$,0} = 1.

(iv) The structure constants are nonnegative. $\Theta$\_$\nu$ is homogeneous of degree $\nu$ if x\^my\^q has degree m$-$q; so $\Theta$\_$\nu \Theta$\_$\mu$ = $\Theta$\_{$\nu$+$\mu$} + $\Sigma$\_{0$\ne$r$\in$C} $\alpha$\_ry\^r$\Theta$\_{$\nu$+$\mu$+r}, $\alpha$\_r $\in$ N. Iterating, coefficientwise

(4.3) $\Theta$\_{k$\nu$} $\le$ $\Theta$\_$\nu$\^k (k $\ge$ 1).

(v) If $\vartheta$\_$\nu$ is Laurent in the seed, then $\Theta$\_$\nu$ is finite: distinct q give distinct exponents $\nu$+q. Then $\vartheta$\_$\nu$(x) = $\Theta$\_$\nu$(x,1). By (4.3) also $\Theta$\_{k$\nu$} is then finite.

(vi) Mutation [DM, Appendix A; GHKK, Theorem 1.24]: mutation at a mutable root p transports labels by

(4.4) T\_p(m) = m + [$- \Omega$(p,m)]\_+p,

transports expansions by A\_p (which, as in Part 2, takes an expansion in the new chart to the one in the old chart), and transports the scattering diagram by the piecewise linear map which on positions u in the lattice realization is u $\to$ u+[$\Omega$(u,p)]\_+p; walls other than that of p are cut along p\^$\perp$ and the two halves are transported, with their functions, by the respective linear maps; the transported functions lie in the positive root group of the new seed.

For a Laurent polynomial f $\ne$ 0 let Newt(f) be the convex hull of its exponents and v\_w(f) = min\_{a$\in$Supp f}\<w,a\>.

---

### Part 5. Vertices do not cancel

**Lemma 5.1.** Let $\nu$\_s, s $\in$ S, be finitely many distinct labels for which the $\vartheta$\_{$\nu$\_s} are Laurent polynomials in the given seed, and c\_s $\in$ C\^$\times$, S $\ne$ $\emptyset$. Then Newt($\Sigma$c\_s$\vartheta$\_{$\nu$\_s}) = conv $\cup$\_s Newt($\vartheta$\_{$\nu$\_s}). In particular the sum is nonzero, and v\_w($\Sigma$c\_s$\vartheta$\_{$\nu$\_s}) = min\_s v\_w($\vartheta$\_{$\nu$\_s}) for all w.

*Proof.* Fix one endpoint Q as in (4.1). Covectors on M are extended by 0 to $\widehat M$.

*Step 1: rational broken lines.* At a crossing with primitive normal $\ell$, $\ell$(m) \> 0, and function f, call m' = m+$\ell$(m)r with r $\in$ conv\_Q Supp\_x(f) a rational bend. Exponents of f lie in ker $\ell$, so this is the shear T\_r = I+r$\otimes \ell$ applied to m; it fixes $\ell$\^$\perp$ pointwise. Ordinary bends are rational bends, as an exponent of f\^{$\ell$(m)} is a sum of $\ell$(m) exponents of f. Consider a rational broken line with initial exponent $\nu$, final exponent m, ending at Q. Write its r\_i = $\Sigma$\_jb\_{ij}q\_{ij} as rational convex combinations of exponents of f\_i. Choose k $\ge$ 1 clearing the denominators of all exponents and of all $\ell$\_i(m\_{i$- 1$})b\_{ij}. Multiplying all exponents by k and rescaling time gives an ordinary broken line for k$\nu$: the bend k$\ell$\_i(m\_{i$- 1$})r\_i is an exponent of f\_i\^{k$\ell$\_i(m\_{i$- 1$})}, by the positivity of f\_i in (iii). (If f\_i is an infinite product, only finitely many factors are needed.) So by (4.3) km $\in$ Supp $\Theta$\_$\nu$\^k|\_{y=1}, hence km is a sum of k exponents of $\vartheta$\_$\nu$ and

(5.1) m $\in$ Newt($\vartheta$\_$\nu$).

*Step 2: deformation with fixed endpoint.* Let an ordinary broken line for one of the $\nu$\_s minimize w on $\vartheta$\_{$\nu$\_s}. Let its exponents be m\_0,...,m\_e, with bends r\_i, shears T\_i = I+r\_i$\otimes \ell$\_i, m\_i = T\_im\_{i$- 1$}; crossings without bend that are to be tested are included with r\_i = 0. Put A\_i = T\_e...T\_{i+1}. Suppose that at crossing j some admissible r\_j' has \<A\_j\^*w,r\_j'\> \< \<A\_j\^*w,r\_j\>. Replace r\_j by (1$-$s)r\_j+sr\_j', s \> 0 rational and small, leaving the other r\_i. Compute the new exponents m\_i(s) forward from m\_0, and the bend points backward from z\_{e+1} = Q by z\_i(s) = z\_{i+1}(s)+$\tau$\_i(s)m\_i(s), $\tau$\_i(s) = $- \ell$\_i(z\_{i+1}(s))/$\ell$\_i(m\_i(s)). At s = 0 the $\tau$\_i are positive and the bend points lie in the relative interiors of the finitely many walls used; this persists for small s. All other walls are crossed with constant term 1.

We have to see that the new path meets every wall of the full diagram transversally and avoids all joints. The rational invertible maps A\_i(s) unfold it: on the i-th segment A\_i(s)$\Gamma$\_s(t) = Q$-$tm\_e(s), because T\_i(s) fixes the i-th hyperplane pointwise. If the segment met a joint J, then Q $\in$ A\_i(s)span(J)+Rm\_e(s), a proper rational subspace, against (4.1). If it lay in a wall hyperplane H, then m\_i(s) $\in$ H and so Q $\in$ A\_i(s)H, again a contradiction. So the new path is a rational broken line. Its final exponent differs from m\_e by s$\ell$\_j(m\_{j$- 1$})A\_j(r\_j'$-$r\_j), whose pairing with w is negative. This contradicts (5.1) and minimality. Hence at every crossing, bent or straight, a minimizing line makes a choice of r minimizing the transported covector A\_j\^*w on conv\_Q Supp(f). Call such a line *taut*.

*Step 3: backward uniqueness.* Let w be nonzero on all nonzero rational vectors of E. Rational shears preserve this. So a transported covector has at most one minimizer on conv\_Q Supp(f), as two would differ by a rational vector. (If Supp(f) is infinite there may be none.) At a crossing of a taut line there is one, namely the r chosen by the line; call it r\^*. There the outgoing exponent m and the outgoing transported covector determine r\^*, and then the incoming exponent m$- \ell$(m)r\^* (note $\ell$(m) is not changed by the bend) and the incoming covector. Let two taut lines have the same endpoint Q and the same final exponent. Going backwards from Q, at the last point where one of them bends, both are at the same point with the same exponent, both are taut there, so both come in with the same exponent. By induction over the finitely many bends of the two lines, they have the same initial exponent. (If the final exponent is 0, both lines are constant and both labels are 0.)

*Step 4.* Let v be a vertex of conv$\cup$Newt($\vartheta$\_{$\nu$\_s}). The covectors whose unique minimum on this polytope is at v form a nonempty open cone; choose w in it as in Step 3. If v is an exponent of $\vartheta$\_{$\nu$\_s} and $\vartheta$\_{$\nu$\_{s'}}, take a broken line for each with final exponent v. Both minimize w, so both are taut by Step 2, so $\nu$\_s = $\nu$\_{s'} by Step 3. So v occurs in exactly one $\vartheta$\_{$\nu$\_s}, with positive integer coefficient, and its coefficient in the sum is nonzero. $\square$

---

### Part 6. Descent to the active lattice

At a full seed with active set I and inactive set J write M = M\_I$\oplus$M\_J, $\Omega$ = [[B,K],[$-$K\^T,$\Omega$\_J]].

**Lemma 6.1.** Suppose det B $\ne$ 0 and F = $\Sigma$\_sc\_s$\vartheta$\_{$\nu$\_s} is a finite sum of distinct regular theta functions, c\_s $\ne$ 0, which depends only on x\_I. Then every $\vartheta$\_{$\nu$\_s} is a Laurent polynomial in x\_I alone, $\nu$\_s $\in$ M\_I, and $\vartheta$\_{$\nu$\_s} equals the theta function with label $\nu$\_s of the active seed (M\_I,B).

*Proof.* F is Laurent in x\_I,x\_J and rational in x\_I, hence Laurent in x\_I. For j $\in$ J and w = $\pm$e\_j\^* we have v\_w(F) = 0, so v\_w($\vartheta$\_{$\nu$\_s}) $\ge$ 0 by Lemma 5.1. So all exponents of $\vartheta$\_{$\nu$\_s} have vanishing j-component. By (4.2), a\_{$\nu$\_s,0} = 1 gives ($\nu$\_s)\_J = 0, and then q\_J = 0 for all q with a\_{$\nu$\_s,q} $\ne$ 0.

Set y\_j = 0 for j $\in$ J. Since N\^I$\times 0$ is a face of the monoid of root degrees, degrees add under Lie brackets and under bends, and the result is the consistent diagram generated by the initial walls of I, with normals $\widehat Q$(v), v $\in$ M\_I. Its theta functions are the parts of the $\Theta$\_$\nu$ of J-degree zero. (Broken lines of J-degree zero bend only at active walls; conversely a broken line of the quotient diagram with endpoint (4.1) avoids the additional joints of the full diagram by the unfolding argument of Step 2.) So $\vartheta$\_{$\nu$\_s} is a theta function of the quotient diagram.

Consider $\pi$(u,z,a) = u+B\^{-1}(Kz+a\_I), for u $\in$ (M\_I)\_R, z $\in$ (M\_J)\_R and a = (a\_I,a\_J) in the auxiliary summand. For v $\in$ M\_I

\<$\widehat Q$(v),(u,z,a)\> = v\^T(Bu+Kz+a\_I) = v\^TB$\pi$(u,z,a),

and $\pi$ is the identity on M\_I. So the pullback by $\pi$ of the scattering diagram of (M\_I,B) — realized in (M\_I)\_R with normals v\^TB, which is possible as B is nondegenerate — has the initial walls of the quotient diagram, the same brackets, is consistent, and its other walls are outgoing. By uniqueness [DM, Theorem 2.13] it is the quotient diagram. A broken line with initial exponent in M\_I has all exponents in M\_I and constant z, a. So $\pi$ gives a bijection of broken lines, preserving coefficients; the inverse is $\gamma$ $\to$ ($\gamma -$B\^{-1}(Kz\_0+(a\_0)\_I),z\_0,a\_0). The crossings use the same integers $\ell$(m) = $\pm$v\^TBm on both sides; v\^TB need not be primitive in M\_I\^*, and it is not to be replaced by a primitive multiple. $\pi$ maps the negative chamber to the negative chamber, and generic endpoints to generic endpoints since $\pi$ is a rational surjection. $\square$

Real positions are transformed by B\^{-1}; labels and exponents stay in the integral lattice M\_I.

**The vertex lattice.** Use $\iota$: M\_I $\cong$ L\_0 of (3.4). For the vertex seed the lattice is L = L\_0$\oplus$ZD\_1, only the c\_j are mutable, and the extended space consists of (u,a), u $\in$ L\_R, a = (a\_0,a\_1) with a\_0 dual to the coordinates of L\_0. All roots v lie in L\_0, and B\_0 = $\Omega$|\_{L\_0} is nondegenerate by Lemma 3.6. Put

(6.0) $\pi$\_L(u,a) = u+B\_0\^{-1}a\_0 $\in$ L\_R, so that \<$\widehat Q$(v),(u,a)\> = $\Omega$(v,u)+v\^Ta\_0 = $\Omega$(v,$\pi$\_L(u,a)) for v $\in$ L\_0.

So every wall is the preimage under $\pi$\_L of a wall in L\_R with normal $\Omega$(v,$\cdot$), and the diagram may be drawn in L\_R. (As in Lemma 6.1, $\Omega$(v,$\cdot$) need not be primitive in L\^* and is not to be replaced by a primitive multiple.) Velocities lie in L$\oplus 0$, where $\pi$\_L is the identity, so a is constant along a broken line and $\pi$\_L is a bijection from the broken lines with endpoint (u,a) to those with endpoint $\pi$\_L(u,a), with the same exponents and coefficients. The negative chamber becomes {$\Omega$(c\_j,u) \< 0 for all j}. A point u in no proper rational hyperplane of L\_R is the image of a point with (4.1): if a rational functional h $\ne$ 0 vanished on the whole fibre over u, it would vanish on the differences ker $\pi$\_L, so h = g$\circ \pi$\_L with g $\ne$ 0 rational and g(u) = 0, which is excluded; so each of the countably many rational hyperplanes meets the fibre in a proper affine subspace. As v $\to$ $\Omega$(v,$\cdot$) is injective on L\_0, fact (vi) applies to the diagram in L\_R as stated there.

The map $\rho$(z) = z$-$(wt(z)/n)$\delta$ from L\_R to (L\_0)\_R satisfies $\Omega$(c\_j,$\rho$(z)) = $\Omega$(c\_j,z), so the diagram of the vertex seed is the pullback of that of L\_0, and for $\nu$ $\in$ L\_0 the theta functions $\vartheta$\_$\nu$ of L\_0 and $\vartheta$\^L\_$\nu$ of L agree (all exponents of a broken line have weight 0, so its positions have constant weight, and $\rho$ is a translation along it). Moreover

(6.1) X\^$\delta \vartheta$\^L\_$\nu$ = $\vartheta$\^L\_{$\nu$+$\delta$}:

replace $\Gamma$(t) by $\Gamma$(t)$-$t$\delta$; the walls are invariant under R$\delta$ and their normals vanish on $\delta$.

Apply Lemma 6.1 at the terminal seed of Lemma 3.5 to the expansion in Lemma 3.4; det B = n$^{2}$ by Lemma 3.6, and F\_$\lambda$ depends only on x\_I. With (3.5) and (6.1) we get

(6.2) m\_$\lambda$(Y) = $\Sigma$\_sc\_s$\vartheta$\^L\_{m\_s}, m\_s = $\iota$($\nu$\_s)+$\delta$, wt(m\_s) = n,

a finite sum with distinct labels, each $\vartheta$\^L\_{m\_s} being a Laurent polynomial.

---

### Part 7. F\_$\lambda$ is a single theta function

#### 7.1 Rotations

Let $\eta$\_1,...,$\eta$\_{n$- 1$} $\in$ (0,1) be distinct. Put D\_i at time i and B\_i at time i+$\eta$\_i, and join two vertices if their times differ by less than 1. Let

(7.1) $\Omega$(D\_i,D\_j) = 0; $\Omega$(B\_i,D\_i) = 1, $\Omega$(B\_i,D\_{i+1}) = $- 1$, $\Omega$(B\_i,D\_j) = 0 otherwise; $\Omega$(B\_{i+1},B\_i) = 1 if $\eta$\_i \> $\eta$\_{i+1}, else 0; $\Omega$(B\_j,B\_i) = 0 for j \> i+1.

Start with $\eta$\_i = $\theta$\_i, 0 \< $\theta$\_1 \< ... \< $\theta$\_{n$- 1$} \< 1; this is the path P and the form of Part 3.3. For such a graph $\Gamma$ let E\_k($\Gamma$) = $\Sigma$ X\^{$\Sigma$\_{v$\in$S}v} over independent sets S of size k, and Y\_$\Gamma$ its formal spectrum, e\_k(Y\_$\Gamma$) = E\_k($\Gamma$).

Suppose $\eta$\_i is the smallest phase. The *rotation at level i* replaces $\eta$\_i by a phase larger than all others and B\_i by B\_i' = B\_i+D\_{i+1}$-$D\_i. Write p\_i = B\_i$-$D\_i, q\_i = D\_{i+1}$-$B\_i, $\delta$\_i = D\_{i+1}$-$D\_i = p\_i+q\_i for the current vectors.

**Lemma 7.1.** The rotation is mutation of the vertex seed at p\_i, followed by exchanging the two gap indices of level i, and (7.1) holds for the new data. If $\Gamma$' is the new graph, then E\_k($\Gamma$) = A\_{p\_i}(E\_k($\Gamma$')), so f(Y\_$\Gamma$) = A\_{p\_i}(f(Y\_{$\Gamma$'})) for symmetric polynomials f.

*Proof.* Since $\eta$\_i is smallest, $\Omega$(B\_{i+1},B\_i) = 0 and $\Omega$(B\_i,B\_{i$- 1$}) = 1. Hence $\Omega$(p\_i,D\_i) = 1, $\Omega$(p\_i,D\_{i+1}) = $- 1$, $\Omega$(p\_i,B\_i) = 1, $\Omega$(p\_i,B\_{i$- 1$}) = 1$- 1$ = 0 (using $\Omega$(D\_i,B\_{i$- 1$}) = 1), $\Omega$(p\_i,B\_{i+1}) = 0, and the other pairings of p\_i vanish. So $\Omega$(q\_i,p\_i) = 2, $\Omega$(p\_{i+1},p\_i) = $- 1$, $\Omega$(q\_{i$- 1$},p\_i) = $- 1$, and $\Omega$(D\_1,p\_i) = $- 1$ for i = 1, 0 for i \> 1. The basis mutation e $\to$ e+[$\Omega$(e,p\_i)]\_+p\_i therefore changes only p\_i $\to$ $-$p\_i and q\_i $\to$ q\_i+2p\_i. After exchanging the two, p\_i' = B\_i'$-$D\_i = 2p\_i+q\_i and q\_i' = D\_{i+1}$-$B\_i' = $-$p\_i, as claimed. The pairings of B\_i' = B\_i+$\delta$\_i are those of B\_i except for $\Omega$(B\_i',B\_{i$- 1$}) = 1$- 1$ = 0 and $\Omega$(B\_{i+1},B\_i') = 0+1 = 1; these are the ones for the new phase.

For the polynomials, fix an independent set S outside {D\_i,B\_i,D\_{i+1}}, a = 1 if B\_{i$- 1$} $\notin$ S and 0 otherwise, b = 1 if B\_{i+1} $\notin$ S and 0 otherwise (a = 1, b = 1 if the vertex does not exist). B\_i is adjacent, outside the triple, to what D\_i is adjacent to, i.e. B\_{i$- 1$}; B\_i' to what D\_{i+1} is adjacent to, i.e. B\_{i+1}. Let x,y,z,y' = X\^{D\_i},X\^{B\_i},X\^{D\_{i+1}},X\^{B\_i'}, y' = yz/x. The extensions of S contribute

1+u(a(x+y)+bz)+u$^{2}$abxz and 1+u(ax+b(z+y'))+u$^{2}$abxz

respectively (u counts elements). A\_{p\_i} fixes the monomials of the outside vertices, A\_{p\_i}(x) = x(1+y/x) = x+y, A\_{p\_i}(z) = z/(1+y/x) = xz/(x+y), so A\_{p\_i}(z+y') = A\_{p\_i}(z)(1+y/x) = z (as A\_{p\_i}(X\^{p\_i}) = X\^{p\_i}) and A\_{p\_i}(xz) = xz. So it takes the second polynomial to the first. $\square$

Rotate repeatedly at levels 1,2,...,n$- 1$,1,2,...; this is always the smallest phase. One round is a *period*. After k periods the D\_i are unchanged and B\_i\^{(k)} = B\_i+k$\delta$\_i, with $\delta$\_i = D\_{i+1}$-$D\_i, and the order of phases is the original one. In all graphs that occur {D\_1,...,D\_n} is the unique independent set of size n, so E\_n($\Gamma$) = X\^$\delta$. (The graph contains the path D\_1,B\_1,D\_2,...,D\_n.)

These mutations are at active vertices, hence are mutations of the full seed.

#### 7.2 The labels

**Lemma 7.2.** Every label in (6.2) is of the form m = $\Sigma \mu$\_iD\_i with $\mu$\_1 $\ge$ ... $\ge$ $\mu$\_n $\ge$ 0, $\Sigma \mu$\_i = n, and is fixed by all rotations.

*Proof.* Let $\Gamma$\_t be the graph after t rotations. The summands of F\_$\lambda$ in Lemma 3.4 are regular, so they are Laurent in the full seed at time t, where F\_$\lambda$ again depends only on active variables and the active form has determinant n$^{2}$. By Lemma 6.1 at that seed (or because mutation of active coordinates is autonomous), each summand is there the active theta function with the transported label. After multiplication by X\^$\delta$, which is fixed by all A\_{p\_i}, we have m\_$\lambda$(Y\_{$\Gamma$\_t}) = $\Sigma$\_sc\_s$\Psi$\_s\^{(t)}, by Lemma 7.1, with $\Psi$\_s\^{(t)} the theta function in the chart t with the transported label. By Lemma 5.1

Newt(m\_$\lambda$(Y\_{$\Gamma$\_t})) = conv$\cup$\_sNewt($\Psi$\_s\^{(t)}).

The left side is a polynomial in the X\^v, v a vertex of $\Gamma$\_t, homogeneous of degree n. So its Newton polytope is in the simplex {$\Sigma$a\_vv: a\_v $\ge$ 0, $\Sigma$a\_v = n}. Since the label is an exponent of its theta function (4.2), the transported label at each time t has nonnegative coordinates in the current vertex basis, with sum n.

Write the current label as m = $\Sigma \nu$\_jD\_j+$\Sigma \kappa$\_jB\_j. For a rotation at level i let $\epsilon$ = [$- \Omega$(p\_i,m)]\_+. Expressing (4.4) in the new basis, m+$\epsilon$p\_i = m+$\epsilon$(B\_i$-$D\_i) with B\_i = B\_i'$-$D\_{i+1}+D\_i, gives

$\kappa$\_i' = $\kappa$\_i+$\epsilon$, $\nu$\_i' = $\nu$\_i+$\kappa$\_i, $\nu$\_{i+1}' = $\nu$\_{i+1}$- \kappa$\_i'.

So the $\kappa$\_i do not decrease. Let $\tau$\_i = n$- \Sigma$\_{j$\le$i}($\nu$\_j+$\kappa$\_j); 0 $\le$ $\tau$\_i $\le$ n. Rotations at other levels do not change $\tau$\_i: a rotation at level j \< i changes $\nu$\_j+$\kappa$\_j+$\nu$\_{j+1} by $\kappa$\_j+($\kappa$\_j'$- \kappa$\_j)$- \kappa$\_j' = 0, and one at level j \> i does not touch these coordinates. A rotation at level i lowers $\tau$\_i by $\kappa$\_i'. After n+1 periods it was lowered by at least (n+1) times the value $\kappa$\_i\^{(1)} after the first rotation at level i. So $\kappa$\_i\^{(1)} = 0, being an integer in [0,n/(n+1)], and the initial $\kappa$\_i and the first $\epsilon$ vanish. This holds for all i. So the initial label is m = $\Sigma \mu$\_iD\_i, $\mu$\_i $\ge$ 0, and during the first period every $\epsilon$ = 0, so m does not change, and 0 $\le$ $\Omega$(p\_i,m) = $\mu$\_i$- \mu$\_{i+1}. All later roots at level i are p\_i+a$\delta$\_i with a $\ge$ 0, and $\Omega$(p\_i+a$\delta$\_i,m) = $\mu$\_i$- \mu$\_{i+1} $\ge$ 0, so (4.4) always fixes m. $\square$

#### 7.3 Extraction of a coefficient

In this section p\_i,q\_i,c\_j denote the original gaps, (3.3), and C\^+ = $\Sigma$Nc\_j. Labels m as in Lemma 7.2 are called *pure dominant*. For such m, m$-$nD\_1 = $\Sigma$h\_jc\_j with h\_{2i$- 1$} = h\_{2i} = $\Sigma$\_{a\>i}$\mu$\_a $\in$ [0,n].

For positions it is convenient to use the covector V(u) = $\Omega$($\cdot$,u) of a position u $\in$ L\_R. V has kernel R$\delta$ and image $\delta$\^$\perp$. A wall of root direction r lies in {$\Omega$(r,u) = 0} = {V(u)(r) = 0}; a segment with exponent m has covector velocity $-$V(m). Diagrams are invariant under R$\delta$, so theta functions with endpoint u depend only on Q = V(u). Write $\vartheta$\_{$\nu$,Q}. The negative chamber is {Q(c\_j) \< 0 for all j}.

Let $\ell$ = n+1 and let the *final* chart be the one after $\ell$ periods; its gaps are p\_i+$\ell \delta$\_i and q\_i$- \ell \delta$\_i. Define Q\_$\ell$ on L by

Q\_$\ell$(D\_i) = (n+1)/2$-$i, Q\_$\ell$(p\_i) = $\ell - \theta$\_i.

Then Q\_$\ell$($\delta$) = 0, Q\_$\ell$($\delta$\_i) = $- 1$, Q\_$\ell$(q\_i) = $- 1$$- \ell$+$\theta$\_i, and

(7.2) Q\_$\ell$(p\_i+$\ell \delta$\_i) = $- \theta$\_i \< 0, Q\_$\ell$(q\_i$- \ell \delta$\_i) = $- 1$+$\theta$\_i \< 0: Q\_$\ell$ is in the final negative chamber.

(7.3) The mutations performed are at p\_i+a$\delta$\_i, 0 $\le$ a \< $\ell$, and Q\_$\ell$(p\_i+a$\delta$\_i) = $\ell - \theta$\_i$-$a \> 0, while V(m)(p\_i+a$\delta$\_i) = $\Omega$(p\_i+a$\delta$\_i,m) = $\mu$\_i$- \mu$\_{i+1} $\ge$ 0 for pure dominant m.

The piecewise linear map of a mutation at p is u $\to$ u+[$\Omega$(u,p)]\_+p, and $\Omega$(u,p) = $-$V(u)(p). So by (7.3) all these maps are the identity in a neighbourhood of every point of the ray Q\_$\ell$+sV(m), s $\ge$ 0.

**Lemma 7.3.** There is an endpoint Q in the final negative chamber, generic as in (4.1) and arbitrarily close to Q\_$\ell$, such that in the *original* scattering diagram [X\^m]$\vartheta$\_{$\nu$,Q} = $\delta$\_{$\nu$,m} whenever m and $\nu$ are both pure dominant (of weight n).

*Proof.* Fix Q generic and so close to Q\_$\ell$ that (7.2), (7.3) and the strict inequality (7.4) below hold with Q in place of Q\_$\ell$; the last paragraph shows that such Q exist. Let $\Gamma$ be a broken line of the original diagram with initial exponent $\nu$, final exponent m and endpoint Q, both m and $\nu$ pure dominant. m$- \nu$ $\in$ L\_0 is a sum of its bends, each in C\^+, and m$- \nu$ = $\Sigma$(h\_j(m)$-$h\_j($\nu$))c\_j. As $\nu$ is pure dominant, h\_j($\nu$) $\ge$ 0. So each bend r = $\Sigma$a\_jc\_j $\ne$ 0 satisfies 0 $\le$ a\_j $\le$ h\_j(m) $\le$ n. Suppose $\Gamma$ bends, and consider the last bend r. The last segment lies on the ray Q+sV(m), so this ray meets, at some s $\ge$ 0, a wall with function containing the exponents that make up r; r is a positive multiple of the primitive wall direction, and r\^$\perp$ meets the ray at this point.

Transport the diagram through the sequence of $\ell$(n$- 1$) mutations by [DM, Proposition A.1, Lemma A.2], choosing the representative of the diagram of each chart to be the transported one, as in [GHKK, Construction 1.30]. The piecewise linear maps are the identity near the point in question, and the point is not on the cut of any of them, by (7.3). So the wall, with its function, is unchanged near this point. In the final chart its function lies in the positive root group. So the direction, and with it r, lies in the final cone $\Sigma$\_i(N(p\_i+$\ell \delta$\_i)+N(q\_i$- \ell \delta$\_i)), at least after multiplication by a positive rational; the inequalities used next are homogeneous.

Let $\kappa$\_i = a\_{2i$- 1$}$-$a\_{2i}, an integer. In the original vertex basis, the prefix sum of the coefficients of r up to and including B\_i is $-$a\_{2i} (see the end of Part 3; B\_i = V\_{2i}). Let r = $\Sigma \nu$\_jD\_j+$\Sigma \beta$\_jB\_j. The coefficient $\beta$\_i of B\_i is a\_{2i$- 1$}$-$a\_{2i} = $\kappa$\_i. Rewriting B\_i = B\_i\^{($\ell$)}$- \ell$D\_{i+1}+$\ell$D\_i, the coefficients of D\_i and D\_{i+1} change by $\ell \kappa$\_i and $- \ell \kappa$\_i, so the prefix sum up to B\_i in the final vertex basis is $-$a\_{2i}+$\ell \kappa$\_i (the changes from levels \< i cancel within the prefix). For an element of the final gap cone all proper prefix sums in the final basis are $\le$ 0. So $\ell \kappa$\_i $\le$ a\_{2i} $\le$ n \< $\ell$, hence $\kappa$\_i $\le$ 0 for all i. Consequently, using r = $\Sigma$\_i($\kappa$\_ip\_i+a\_{2i}$\delta$\_i),

(7.4) Q\_$\ell$(r) = $\Sigma$\_i($\ell - \theta$\_i)$\kappa$\_i$- \Sigma$\_ia\_{2i} \< 0,

(7.5) V(m)(r) = $\Omega$(r,m) = $\Sigma$\_i$\kappa$\_i($\mu$\_i$- \mu$\_{i+1}) $\le$ 0.

(7.4) is strict: if all $\kappa$\_i = 0 then some a\_{2i} \> 0, as r $\ne$ 0. (7.5) uses $\Omega$($\delta$\_i,m) = 0. By the choice of Q also Q(r) \< 0. So (Q+sV(m))(r) \< 0 for all s $\ge$ 0, which contradicts that r\^$\perp$ meets the ray. So $\Gamma$ is straight, $\nu$ = m, and the coefficient is 1.

*Existence of Q.* The conditions on Q are finitely many strict inequalities, which hold at Q\_$\ell$: (7.2), the first part of (7.3), and (7.4) for the finitely many r = $\Sigma$a\_jc\_j with integers 0 $\le$ a\_j $\le$ n, r $\ne$ 0, $\kappa$\_i $\le$ 0. They persist in a neighbourhood of Q\_$\ell$ in $\delta$\^$\perp$; (7.5) does not involve Q. Since V: L\_R $\to$ $\delta$\^$\perp$ is a surjective linear map, the neighbourhood contains V(u) for some u in no proper rational hyperplane of L\_R, and by (6.0) such a u is the image of a point of the extended space satisfying (4.1). $\square$

**Proposition 7.4.** In (6.2) there is exactly one summand: m\_$\lambda$(Y) = $\vartheta$\^L\_{$\Sigma \lambda$\_iD\_i}. Consequently F\_$\lambda$ is a single regular theta function of the full cluster variety.

*Proof.* By Lemma 7.2 (6.2) is a finite sum over pure dominant labels; let c\_m be the coefficient of $\vartheta$\^L\_m, 0 if it does not occur. Take Q from Lemma 7.3, so close to Q\_$\ell$ that the strict inequalities in (7.2) and (7.3) hold for Q. The composed piecewise linear map fixes Q and is the identity near it, and the label maps (4.4) fix all pure dominant labels. So [DM, Proposition A.3] gives $\vartheta$\_{m,Q}(original diagram) = $\vartheta$\_{m,Q}(final diagram), as Laurent polynomials in the same variables X\^a, a $\in$ L. The latter is the expansion of $\vartheta$\_m in the final chart, since Q is in the final negative chamber. By Lemma 7.1, $\Sigma$\_mc\_m$\vartheta$\_{m,Q}(final) = m\_$\lambda$(Y\_{$\Gamma$\_fin}). By Lemma 7.3, for every pure dominant m

c\_m = [X\^m]m\_$\lambda$(Y\_{$\Gamma$\_fin}).

The vertices D\_i,B\_i\^{($\ell$)} are a basis of L, and m has no B-component, so we may set the variables of the B\_i\^{($\ell$)} to zero. The remaining graph has the n vertices D\_i without edges, so E\_k becomes e\_k(X\^{D\_1},...,X\^{D\_n}), and c\_m = [z\^$\mu$]m\_$\lambda$(z\_1,...,z\_n) = $\delta$\_{$\mu \lambda$} for the weakly decreasing $\mu$. $\square$

---

### Part 8. Proof of Theorem 0.2

For N = 1 the immanant is t\_1. Let N $\ge$ 2, n = N, A = UTL. As noted in the proof of Lemma 3.2, A is, up to conjugation and scalars, the evaluation of D\_0 at the monomials (3.1). By Proposition 7.4 and the positivity of regular theta functions in every full seed, in particular in $\Sigma$\_0, F\_$\lambda$ is a Laurent polynomial with coefficients in N in the variables of $\Sigma$\_0. Let Z = diag(z\_1,...,z\_n). Then ZA = (ZUZ\^{-1})(ZT)L: a parameter u of root i is multiplied by z\_i/z\_{i+1}, t\_i by z\_i, and $\ell$ is unchanged. In (3.1) only the seam variables change, o\_i $\to$ (z\_i/z\_{i+1})o\_i. The characters z\_i/z\_{i+1} are independent, so by Lemma 1.1

Imm\_{$\phi$\_$\lambda$}(A) = det(A)$\cdot$CT\_{o\_1,...,o\_r}F\_$\lambda$, det A = t\_1...t\_n.

CT\_oF\_$\lambda$ has coefficients in N, and substituting the monomials (3.1) and multiplying by t\_1...t\_n gives a Laurent polynomial in u,t,$\ell$ with coefficients in N. So Imm\_{$\phi$\_$\lambda$}(A), which is a polynomial in u,t,$\ell$, has coefficients in N. $\square$

---

### Part 9. Products of interval sums

Let n $\ge$ 1, $\lambda$ $\vdash$ n, and let J\_1,...,J\_m be intervals, J\_s = [p\_s,q\_s] $\subset$ [1,n], p\_s \< q\_s. Let X\_J be the sum of all permutations fixing all points outside J. Put

M = n+$\Sigma$\_s(q\_s$-$p\_s)+1.

**Reading an immanant coefficient.** Let A = UTL be N$\times$N as in Theorem 0.2. Expanding matrix products, $\Pi$\_sA\_{s,w(s)} is a sum over N-tuples of paths. The path of strand s starts at level s; it passes the factors of U in order, and at a factor I+ue\_{i,i+1} a strand at level i may stay or go to i+1, collecting u; then it collects t\_j at its level j; then it passes the factors of L in order, and at I+$\ell$e\_{i+1,i} a strand at level i+1 may stay or go to i, collecting $\ell$; it ends at level w(s). Choose a set of factors of U and L. The coefficient, in Imm\_f(A), of the monomial (product of the parameters of the chosen factors)$\cdot$(a monomial in t) is $\Sigma$f(w) over all tuples such that at each chosen factor exactly one strand moves, at each other factor no strand moves, and the t-monomial is the given one. If in all such tuples the numbers of strands on the levels after U are the same, the condition on t can be dropped.

Block b of U is (1,...,N$-$b); block k of L is (N$- 1$,...,k). A *raise* (x $\to$ y) in block b means: choose the factors x,x+1,...,y$- 1$ of block b. If before it the levels x+1,...,y$- 1$ are empty, then the effect is that one of the strands at level x moves to level y; any strand at x may be the one, and nothing else happens. (A strand at level y does not move, since y is not chosen.) This needs y$- 1$ $\le$ N$-$b. Similarly a *descent* (y $\to$ x) in block k, using y$- 1$,...,x, with x $\ge$ k and y $\le$ N, if the levels x+1,...,y$- 1$ are empty.

**The raises.** Perform the following raises, the b-th one in block b.

1. *Parking:* (k $\to$ M) for k = M$- 1$,M$- 2$,...,n+1. After this, the strands n+1,...,M are at level M, and the levels n+1,...,M$- 1$ are empty.
2. For s = 1,...,m, let J\_s = [p,q], d = q$-$p. Before step s there are n *slots* at levels a\_1 \< ... \< a\_n, each with one strand of {1,...,n}; at first a\_k = k, and slot k has strand k. Do:
 - (a\_k $\to$ a\_k+d) for k = n,n$- 1$,...,q+1;
 - (a\_k $\to$ a\_q) for k = q$- 1$,...,p; now d+1 strands are at level a\_q;
 - (a\_q $\to$ a\_q+e) for e = d,d$- 1$,...,1.

 The new slot levels are a\_k for k \< p, a\_q+(k$-$p) for p $\le$ k $\le$ q, and a\_k+d for k \> q.

*Check.* The levels to be passed are empty in each case: in the first line slot k+1 has already moved to a\_{k+1}+d \> a\_k+d; in the second the slots k+1,...,q$- 1$ were already moved to a\_q; in the third the levels a\_q+1,...,a\_q+d are free of slots \> q, which are at levels $\ge$ a\_{q+1}+d \> a\_q+d, and strands sent before are higher than a\_q+e. The new levels are increasing. Each step raises a\_n by at most d, so always a\_n $\le$ n+$\Sigma$d\_s = M$- 1$, and level M and the strands there are not touched. In the third line one chooses any strand of the pile for the top slot q, then any of the rest for q$- 1$, and so on down to slot p+1, and the last strand stays as slot p. So the strands of the slots p,...,q are redistributed over these slots, each of the (d+1)! bijections occurring exactly once.

Let R be the number of raises, and N = M+R. The b-th raise has b $\le$ R and y $\le$ M, so y$- 1$ $\le$ M$- 1$ \< N$-$b+1 and it fits in block b. The strands M+1,...,N never move. The occupation numbers of the levels after U do not depend on the choices.

**The descents.** For k = 1,...,n: (a\_k $\to$ k) in block k. For k = n+1,...,M$- 1$: (M $\to$ k) in block k. (Here n $\le$ M$- 1$ $\le$ N$- 1$, so these blocks exist, and a descent (k $\to$ k) is empty.)

*Check.* For k $\le$ n, the slots \< k are at levels \< k and the slots \> k above a\_k, so exactly the strand of slot k goes to level k. For k \> n, the levels k,...,M$- 1$ are empty, and any strand of the pile at M can go to k. The last one stays at M. So the pile {n+1,...,M} is distributed over the levels n+1,...,M in all (M$-$n)! ways, each exactly once.

**Conclusion.** Let C be the coefficient of the corresponding monomial in Imm\_{$\phi$\_{$\lambda$'}}(UTL), where

$\lambda$' = $\lambda$ $\cup$ (M$-$n) $\cup$ (1\^{N$-$M}) $\vdash$ N.

The permutations w that occur are w = ($\sigma$\_m$\circ$...$\circ \sigma$\_1)$\times \tau \times$id, with $\sigma$\_s in the symmetric group of J\_s, $\tau$ in that of {n+1,...,M}, each choice of ($\sigma$\_1,...,$\sigma$\_m,$\tau$) exactly once. So C = $\phi$\_{$\lambda$'}($\Sigma$w), the sum being X\_{J\_m}...X\_{J\_1}$\cdot$X\_{[n+1,M]} (with ($\sigma \tau$)(x) = $\sigma$($\tau$(x))). For z = $\Sigma$z\_ww put $\Phi$(z) = $\Sigma$z\_wp\_{c(w)} = $\Sigma$\_$\mu \phi$\_$\mu$(z)h\_$\mu$. Since cycle types are united and $\Sigma$\_{$\tau \in$S\_c}p\_{c($\tau$)} = c!h\_c,

$\Phi$($\Sigma$w) = $\Phi$(X\_{J\_m}...X\_{J\_1})$\cdot$(M$-$n)!$\cdot$h\_{M$-$n}$\cdot$h\_1\^{N$-$M}.

The h\_k are algebraically independent, so multiplication by h\_{M$-$n}h\_1\^{N$-$M} maps h\_$\mu$ to h\_{$\mu \cup$(M$-$n)$\cup$(1\^{N$-$M})} and is injective on the h-basis. Comparing coefficients of h\_{$\lambda$'},

C = (M$-$n)!$\cdot \phi$\_$\lambda$(X\_{J\_m}...X\_{J\_1}).

By Theorem 0.2 C $\ge$ 0. So $\phi$\_$\lambda$(X\_{J\_m}...X\_{J\_1}) $\ge$ 0. The intervals and their order were arbitrary. The empty product is included (M = n+1, no step 2), and $\phi$\_$\lambda$(1) = [h\_$\lambda$]h\_1\^n $\ge$ 0 is clear as well. This proves Theorem 0.1. $\square$

### Coverage of the auxiliary computations

At each triangular factor the direct expansion branches over every subset of eligible strands. A state retains all current levels and the exponent prefix, so combining equal states by adding multiplicities preserves every possible continuation. At the diagonal the occupancies give the full diagonal exponent vector. Distinct final levels are exactly the permutation condition. Expansion in the complete basis tests all partitions simultaneously, with missing coefficients equal to zero. This covers sizes 2, 3 and 4, giving 2, 11 and 184 distinct monomials before character evaluation. Size 1 follows directly in Part 8.

The other checks test ten selected routings and bounded instances of the word, quiver, rotation, wall and Laurent calculations. These computations play no role in the deductions for arbitrary size.

## 5. Limitations and Open Questions

No step is formalized in a proof assistant. The four cluster theory papers supply external theorems. The internal assessment and final reviewers did not compare their exact statements with the papers. The reference locations here refer to the arXiv versions. Checking those statements still leaves their application, including lattice conventions, to mathematical review.

The single theta function argument and much of Parts 2 and 4–7 follow Tang’s unrefereed preprint, written with AI assistance. The contribution claimed here is limited to the direct Laurentness proof, coefficientwise statement and interval embedding. The priority search missed forward citations because of a quota limit, lacked Tang’s full text in its review materials and left some hits unread. Concurrent work remains possible.

Three internal audits, both final reviewers and the priority reviewer came from one model family. One model served in all three roles in separate sessions. Only the final reviewers saw a few subsequent cosmetic edits to the source proof. This limits independence. There is no documented human mathematical review or external peer review.

The proof supplies no combinatorial formula for the character sum. Haiman’s stronger Kazhdan–Lusztig basis conjecture, its graded form and unimodality remain open here.

## 6. Provenance, Verification Summary, and References

The first two internal audits identified gaps, including an overbroad version of Lemma 7.3. The repaired extraction statement requires both labels to be pure dominant of weight n. The third audit and both final reviews reported no blocking defects. In this edition Lemma 3.4 explicitly specifies regular theta functions. The public scripts reproduce the recorded finite output. See the [verification guide](verification/README.md) for inspection instructions.

### References

- [GN] Adhitya Mangudy Venkata Ganesh and Son Nguyen, [Stembridge’s Monomial Characters Conjecture for Two-Row Partitions](https://arxiv.org/abs/2612.02797v1), Conjecture 1.1 and Theorem 1.5.
- [T] Qiyue Tang, [Monomial Immanants of Totally Nonnegative Matrices](https://hexagonmath.org/pdf/2611.00219v3), Hexagon 2611.00219v3, abstract and Theorem 1.1.
- [GHK] Mark Gross, Paul Hacking and Sean Keel, [Birational geometry of cluster algebras](https://arxiv.org/abs/1309.2573v2), Lemma 3.8(5) and Theorem 3.9(1) on agreement outside codimension two for the X charts.
- [GS] Alexander Goncharov and Linhui Shen, [Donaldson-Thomas transformations of moduli spaces of G-local systems](https://arxiv.org/abs/1602.06479v2), Definitions 1.1 and 1.15, Theorem 1.3 and the proof of Theorem 1.17 on the cluster transformation and both signs of the basic tropical points.
- [GHKK] Mark Gross, Paul Hacking, Sean Keel and Maxim Kontsevich, [Canonical bases for cluster algebras](https://arxiv.org/abs/1411.1394v2), Theorems 1.13 and 1.24, Construction 1.30, Definition 8.27 and Proposition 8.28 on positive walls, mutation under the injectivity assumption and the basis for X given a large cluster complex.
- [DM] Ben Davison and Travis Mandel, [Strong positivity for quantum theta bases of quantum cluster algebras](https://arxiv.org/abs/1910.12915v3), Theorems 1.1, 2.13 and 3.9–3.10, Sections 4.3–4.4 and 4.7.2, Lemma 4.6, Proposition 4.8 and Appendix A (A.1–A.4) on consistency, positivity, classical specialization and mutation of broken lines.
