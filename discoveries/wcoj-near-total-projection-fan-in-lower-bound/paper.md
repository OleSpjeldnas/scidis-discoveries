# Near-Total Projection Fan-In for Full Joins Under Local Degree Caps

## Abstract

How many tables must a projection see if its only cost is the number of distinct rows returned? For every $m\ge12$ we construct a full join where even $m-10$ operands are insufficient for a worst-case optimal guarantee in a typed explicit model. A path transmits a dependency needed for an entropy bound. Removing any one link leaves enough solutions to force expensive intermediate results on a common input.

## 1. Problem, Prior Work, and Contribution

Deeds and Merkl [1] ask whether worst-case optimal joins are possible relative to the combinatorial bound under degree constraints. Ngo et al. [2] give a lower bound for conventional join-project plans on Loomis–Whitney queries. Here a fused operation can hide all discarded rows, even when applied to derived tables. Mengel and Romashchenko [3] discuss the exponent $43/11$ for a cyclic Zhang–Yeung example. We recover that exponent on a family with a growing path and prove a work lower bound on the same family.

The path has two more links than a fused operation has operands. Even after reserving a constraint for the result, we can cut a link elsewhere. This lets us reason about a table solely through the types still visible in it.

## 2. Setup, Definitions, and Assumptions

Use finite sets and natural joins retaining every column. For each atom $E$ and $U\subseteq W\subseteq E$, each assignment on $U$ may extend to at most
$$
d^{\min(3,|W|)-\min(3,|U|)}
$$
distinct assignments in the projection onto $W$. These are all the constraints $DC$. Write $CBComb(Q,DC)$ for the supremum of answer cardinalities over legal instances. The target total work is $O_Q(|I|+CBComb(Q,DC))$.

Start from the input tables and require an explicit full answer. Planning and indexes are free. Allow adaptive finite sequences with reuse under the following rules.

* A fused operation joins at most the fan-in limit of existing tables and projects immediately onto any subset of columns. Charge one unit per distinct returned row.
* Allow same-schema unions and type-preserving copies, renamings and identifications. Each original column names a separate type. Different copies can have different values. We need no charge for these operations.
* An exhaustive prefix join may use any number of operands and project after traversal. At each node choose any remaining column and visit every extension whose restriction to each operand's assigned columns belongs to its corresponding projection. Continue to full assignments, charging one unit per visited prefix.

Exclude lookahead, constants, value partitions, subtraction and implicit representations.

## 3. Main Results

<a id="t1"></a>
### T1. Work versus maximum output

For each integer $m\ge12$ there is a connected full join of $m$ distinct four-column atoms on separate relation symbols with pairwise overlap at most two. For $d>1$ its combinatorial bound is at most $d^{43/11}$. For arbitrarily large integers $d$, a single legal instance of $md^3$ rows forces at least $d^4/16$ work for every plan above with projection fan-in at most $m-10$.

<a id="c1"></a>
### C1. Finite certificates

In the core and each of the eight cuts at $m=16$, all triples are independent in both blocks and precisely the retained atoms have rank three in both blocks among quartets. The entropy identity below has zero coefficient residual. The five displayed keys determine every column at path lengths four, five and eight.

## 4. Method, Construction, and Evidence

### Query and extremal bound

Use a fresh relation symbol for each set below. The nine core columns are
`AaBbCXxYy`. Each letter names one column. The eight core atoms are

```text
AaXx  AaYy  BbXx  BbYy  XxYy  AaBC  abCx  AbCy
```

Put $l=m-8$, $z_0=A$, $z_l=b$, with all interior nodes fresh. Link $i$
for $1\le i\le l$ consists of $z_{i-1},z_i$ and the pair `xy` for odd
$i$, `XY` for even $i$. This query is connected. Core pairs intersect
in at most two columns by inspection. No core atom contains `Axy`,
`bxy` or `bXY`. Consecutive links share only their common node, and
nonconsecutive links can share only mask columns. Thus no two atoms
share a triple.

Impose exactly the stated caps, $d^{\min(3,|W|)-\min(3,|U|)}$ within
each atom, $U\subseteq W$. Take $d>1$. In **any** legal database every
triple determines the fourth column in its atom. In the full join,
`AaBb` determines $C$ by `AaBC`, then $x,y$ by `abCx, AbCy`, then
$X,Y$ by the first two atoms. All links can now be followed from $A$.
Also `AaXxYy` determines $b$ by the path and $B$ by `BbXx`. Conversely
`BbXxYy` gives $A$ by the reverse path and $a$ by `AaXx`. Each of
`ABXx` and `ABYy` determines $a,b$ directly.

For a nonempty answer take a uniform answer row and let $H$ be its
base-$d$ entropy. Only in entropy expressions use $A,B,X,Y$ for the
four pairs `Aa,Bb,Xx,Yy` respectively, and $h$ for their joint entropies.
By the keys just proved,
$h(AB)=h(AXY)=h(BXY)=H$. Also $h(A),h(X),h(Y)\ge H-2$ since two
single columns, each of entropy at most one, suffice to complete each
to a key. The first five atoms bound $h(AX),h(AY),h(BX),h(BY),h(XY)$
by three each. Apply Zhang–Yeung in the form

$$
2h(X)+2h(Y)+h(A)+h(AB)+4h(AXY)+h(BXY)
\le 3h(XY)+3h(AX)+3h(AY)+h(BX)+h(BY).
$$

For completeness take $R$ drawn from the conditional law of $A$ given
$XY$, independently of $AB$ given $XY$. Write $ijS$ for conditional
mutual information $I(i;j\mid S)$. The right side minus the left is
the sum of the eleven nonnegative terms

```text
ABR ARX ARY ARBXY BRX BRY BRAXY XYAR XYBR XRABY YRAB
```

plus $\sum_S c_S(h(RS)-h(AS))-3I(R;AB\mid XY)$, with $S$ in order
$\varnothing,X,Y,XY$ and coefficients $1,-2,-2,3$. The latter
correction vanishes by construction. The checker verifies the identity by
integer expansion. Thus $11H-10\le33$ and $CBComb\le d^{43/11}$,
including empty answers.

### Two linear systems that tolerate every single cut

Work first over the prime field of order 1000003. Assign a four-vector
to each column in each of two blocks. In both blocks `A,a,B,b` are the
four standard basis vectors in order and $C=(1,1,1,0)$. The other vectors
are as follows.

```text
      block 0         block 1
X     (1,3,4,8)       (4,8,1,3)
x     (1,3,1,2)       (1,2,1,3)
Y     (5,1,8,16)      (7,14,2,10)
y     (5,1,1,2)       (1,2,2,10)
```

The exact census in `verification/check.py` gives rank three in both blocks on
all 84 triples. Of 126 quartets the eight core atoms and only those have
rank three in both. Twelve have ranks (3,4), twelve (4,3), and 94 (4,4).
For each core atom in each block fix its unique linear dependence up to
scale as an equation on column values, normalizing its first coefficient
to one in the displayed atom order. Every coefficient is nonzero by
triple independence.

Write $u_i,v_i$ for the ordered mask pair on link $i$. In each block
fix the formal equations
$$
z_i=\alpha_i z_{i-1}+\beta_i u_i+\gamma_i v_i
$$
with separate indeterminates for all links and blocks. **Use the same
equations across all choices of cut.** Omit an arbitrary one link.
Extend the vectors outward from both endpoints toward the cut by solving
these equations vectorwise. This defines each interior vector once.
The two components do not need to meet. We claim the same triple and
quartet properties with atoms now meaning the core and the uncut links.

Indeed, when adjoining a new vector its three defining columns $T$ are
already present and independent in both blocks. The new vector is generic
in their three-dimensional span over the field generated by the preceding
coefficients. In the reverse direction the coefficients
$(1/\alpha,-\beta/\alpha,-\gamma/\alpha)$ are again independent
indeterminates up to an invertible rational change. Membership in any
old subspace missing part of that span would impose a nonzero linear
condition. Thus the new vector avoids every old pair span. A quartet
with an old triple $S$ is dependent in both blocks only if the spans of
$S$ and $T$ agree in each block. If $w\in S\setminus T$, then
$T\cup\{w\}$ would be an old atom by induction. This would share a
triple with the new link, which is impossible. Hence $S=T$, and this
quartet is dependent by construction. This proves the claim by induction.

For fixed $m$, retain one nonzero maximal minor for each required rank
in every cut and block. Multiply their numerators and denominators and
all link coefficients, also including the denominators of the vector
coordinates. This finite product is a nonzero polynomial since the
rational function calculations used the same independent variables.
Over a finite extension of size $q$ larger than its total degree it has
a nonzero evaluation, by iterating the univariate root bound on a
nonzero coefficient. Dependences still hold identically. This is uniform,
for example enumerate finite extensions by increasing degree using monic
irreducible polynomials, then coefficient tuples, testing nonzero
coefficients and all cut ranks directly. Fix a single successful field
and assignment for the query before choosing any plan.

### One input

Use $n=q^r$ for any positive integer $r$, and $d=2n$. A value is a bit
and a vector in $\mathbb F_q^r$. Each atom requires even tag sum and its
homogeneous equation coordinatewise, using block $j$ when all four tags
are $j$, block zero otherwise. Each choice of three values determines
exactly one fourth, since the tag fixes the block and all coefficients
are nonzero. Thus every projection of size at most three is full, every
atom has $d^3$ rows, and for each fixed $U$-assignment that occurs the
number of extensions to $W$ equals the stated cap. The full join includes
the all-zero row.

In any cut system and block, dot the column vectors with a common free
four-vector independently in each of the $r$ coordinates. With constant
tag $j$ for block $j$, these rows simultaneously satisfy every uncut
equation. Rank three gives all assignments on any triple and precisely
the whole equation kernel on each uncut atom. A quartet other than such
an atom gives all $n^4$ assignments in at least one block. Only containment
of these rows in the relevant joins will be needed.

### Arbitrarily many adaptive operations

Call a support (the set of original types present) small if it has at most
three types or equals an atom. Every other support contains a nonatom
quartet, since two quartets sharing three types cannot both be atoms.
For a block, diagonal rows have its tag everywhere and equal vectors on
all copies of each type.

Until a charge of at least $n^4$, every nonempty table has small support
and contains every diagonal row in each block, subject only to that
block's equation if its support is an atom. This holds initially. Unions
on the same schema preserve it, as do type-preserving copies, renaming
and identification. Losing types from an atom gives full proper
projections since each coefficient is nonzero. Empty operands yield an
empty join and may be ignored in unions.

For a fused projection collect all atom supports of its nonempty operands,
at most $m-10=l-2$. If the returned schema has atom support, include
that atom too. Some link is still absent. Cut it. Each row constructed
above supplies a compatible diagonal row to every operand by induction,
so its projection must be present. This proves the invariant on small
returns, including the empty schema, and forces $n^4$ distinct rows on
any larger return. This argument counts derived tables by their current
supports regardless of how many inputs went into them.

For an unbounded prefix join with small union of supports, all required
diagonal rows of the union satisfy every operand and are visited to
completion. Projection again preserves the invariant. Otherwise fix one
tag and retain a subtree of diagonal assignments until the first large
support on each branch. Give a small support rank equal to its size
capped at three, and a large one rank four. Reuse the old value for a
repeated type. When adding a new type completes an atom, the old support
must be a triple because an old atom would share three types with the
new one. There is a unique such completion and we choose its prescribed
value even if no operand demands it. Rank stays three. In every other
new-type step rank increases by one and all $n$ vectors pass. Indeed
each assigned portion of an operand extends to a diagonal row, since
any fully represented atom already satisfies its equation and every
proper part projects fully. This remains true at the crossing to rank
four. Each retained path has four rank increases. By induction on
remaining tree depth a retained node of rank $s$ has at least $n^{4-s}$
crossing descendants counting itself if at the crossing. The visited
prefixes therefore cost at least $n^4$ even for choices varying by node.

The explicit nonempty final table has large support, forcing such a
charge. For fixed $m$, $n^4/(m d^3+d^{43/11})$ grows at least as a
positive query-dependent constant times $d^{1/11}$. This excludes the
strict total-time guarantee for implementations of these explicit plans.
The unrestricted algorithm question remains open.

### Domain-Coverage Argument

The checker enumerates unordered subsets without repetition using combinations of the nine core columns or the sixteen columns present after each cut. The two ranks are computed by modular elimination after trial division verifies the modulus is prime. The checker compares each subset against the prescribed atom list before comparing aggregate counts. It expands each information term into entropy coefficients indexed by sets and requires every residual coefficient to vanish. This establishes the finite core ranks and coefficient identity.
It additionally checks overlaps and closures at lengths 4, 5 and 8.
At $m=16$ it uses the prime field itself with link coefficients the
powers $2,5,9$ of $i+2+11j$ in block $j$. It replays all eight cuts,
each on 560 triples and 1820 quartets. This illustrates the six-input
case. The extension, extremal argument and induction above are prose
proofs for all sizes, independent of extrapolation from these examples.

## 5. Limitations and Open Questions

The lower bound applies only to the explicit operators and charges of Section 2. It leaves open the unrestricted worst-case optimal join question of Deeds and Merkl. It gives a sequence of witness sizes and only an upper bound on the legal output extremum. The exact fan-in threshold remains open. For this family the necessary fan-in is at least $m-9$, while $m$ suffices by returning the full join directly under the ideal charge. This upper bound gives no implementation time guarantee.

## 6. Provenance, Verification Summary, and References

The construction and proof received internal review. The accompanying Python replay reproduces the finite census and algebraic checks. The general extension, specialization, entropy argument and adaptive induction are mathematical arguments in Section 4. No proof assistant was used.

### References

1. Kyle Deeds and Timo C. Merkl. [Partition Constraints for Conjunctive Queries: Bounds and Worst-Case Optimal Joins (Technical Report)](https://arxiv.org/abs/2501.04190), discussion preceding Corollary 21.
2. Hung Q. Ngo, Ely Porat, Christopher Ré and Atri Rudra. [Worst-case Optimal Join Algorithms](https://arxiv.org/abs/1203.1952), Lemma 6.1.
3. Stefan Mengel and Andrei Romashchenko. [Size Bounds for CQs Under Acyclic Constraints](https://arxiv.org/abs/2608.26775), Section 3.1, page 7.
