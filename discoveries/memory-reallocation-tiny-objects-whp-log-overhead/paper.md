# Logarithmic Overhead with High Probability for Tiny Object Reallocation

## Abstract

An online memory allocator may have to move surviving objects when a single object arrives or departs. For positive integer sizes at most $\varepsilon^4 M$ and load at most $1-\varepsilon$, we bound the overhead of each fixed update by $O_c(\log(1/\varepsilon))$ except with probability $O_c(\varepsilon^c)$ for any real $c\ge1$. The allocator uses one random shift for the smallest sizes. On the remaining scales it moves the boundaries of storage regions deterministically. Lean verifies the placement invariant and the probability estimate.

## 1. Problem, Prior Work, and Contribution

A bound on expected movement can allow costly reorganizations too frequently to give an arbitrarily high polynomial confidence level. Kuszmaul [1, Theorem III.4] obtained logarithmic expected overhead for tiny objects in a stateless model with the size cutoff relative to total stored volume and space proportional to that volume with $1+O(\varepsilon)$ slack factor. We use the fixed capacity model of Jin [2]. Jin’s Section 6 discusses the power-of-two case and conjectures high-probability polylogarithmic overhead for tiny objects. Theorem 1.4 there obstructs such a guarantee for general sizes.

We answer the conjecture at the suggested cutoff, including equality. Fine classes, slabs and a shared random shift draw on [1, Proposition III.10 and the construction leading to Theorem III.4]. The contribution is an elastic region for moving slabs and a split between scales that depends on the desired failure exponent. This split lets us afford large, rarely changing reservations only where slots are cheap.

## 2. Setup, Definitions, and Assumptions

Let $M$ be a natural number and $0<\varepsilon<1/2$. Start empty. An insertion names an absent identifier and a positive integer size $x\le\varepsilon^4 M$. It must leave total volume at most $(1-\varepsilon)M$. A deletion names a live identifier and takes its current size as $x$. An admissible finite sequence satisfies these rules throughout and is fixed independently of the seed.

A placement assigns each live object of size $z$ an integer start $p$ so its interval $[p,p+z)$ lies in $[0,M)$ and all intervals are pairwise disjoint. The allocator sees the prefix and its seed. Write $D$ for the sum of sizes of survivors with different starts before and after the update. Overhead is $(x+D)/x$. Logs without subscripts are natural.

## 3. Main Results

<a id="t1"></a>

### T1. Per-update tail bound

For every real $c\ge1$ set $K=2^{18c}+107c$. For each $M,\varepsilon$ as above there is a randomized online allocator valid at every prefix for every seed of every admissible sequence. For each index $j$ in that sequence,

$$
\Pr\{\mathrm{overhead}_j>K\log(1/\varepsilon)\}\le K\varepsilon^c.
$$

The index is fixed outside the probability. The logarithm has exponent one for every choice of $c$.

## 4. Method, Construction, and Evidence

### Classes and scale boundaries

For $\varepsilon\ge 2^{-18}$ compact the objects in identifier order. They fit by the load bound and $K\varepsilon^c\ge1$. Otherwise put

$$
e=\lceil8/\varepsilon\rceil,\quad t=4e,\quad n=\lceil\varepsilon^{-c}\rceil,\quad
X=\lfloor\varepsilon^4 M\rfloor,\quad q=\lfloor\varepsilon M/(256ne)\rfloor.
$$

Let $h$ be the binary digit count of $X$ and $\ell=\lfloor\log_2 q\rfloor$, using zero for a zero argument in either definition. At scale $i=\lfloor\log_2 x\rfloor$ round up to a multiple of $g=\lfloor2^i/t\rfloor+1$, capping at $W=2^{i+1}$. Group by scale and $\lfloor(x-1)/g\rfloor$. There are at most $2t$ classes per scale since $g>2^i/t$. Slot width $w$ exceeds $x$ by at most $g-1\le x/t$. Append on insertion and fill a deletion from the last position of its class. At most one survivor changes class position.

### Reservations below the split

Draw $\theta$ uniformly from the integers $0,\ldots,n-1$ once. Pack arenas for all classes below $\ell$ in fixed order starting at zero. A class of count $N$ reserves

$$
n\left(1+\left\lfloor(N+\theta)/n\right\rfloor\right)
$$

slots. This covers $N$ with at most $2n$ extra slots. Write $Y$ for the end of these arenas. For adjacent counts $N,N+1$ a capacity change requires $n\mid N+\theta+1$. This picks at most one seed since counts are fixed by the sequence. The same test covers deletion by using the smaller count. Outside this event all arena starts and $Y$ stay fixed.

### Elastic regions

For $\ell\le i<h$ use slabs of length $S=8e\,2^i$. Each slab holds $\lfloor S/w\rfloor$ consecutive positions of one class. For live scale volume $V_i$, allocate length

$$
T_i=V_i+\lfloor V_i/e\rfloor+(2t+15)S.
$$

A full slab holds slot volume at least $S-W$, so its length divided by actual object volume is at most $(1+1/t)/(1-1/(4e))\le 1+1/e$. Each class has at most one partial slab. Thus for $u$ occupied slabs the length is at least $(u+15)S$. Place regions consecutively from $Y$ in decreasing scale order.

To move a region $[L,R)$ write $L=GS+\alpha$, $R=HS+\beta$ with remainders in $[0,S]$, allowing either representation at grid lines. For each slab $\sigma$ maintain four cell indices $\pi_{ab}(\sigma)$. Store a slot of offset $o$ at $S\pi_{ab}(\sigma)+o$ using bits

$$
a=[o<\alpha],\qquad b=[o+w\le\beta].
$$

Require $G+a\le\pi_{ab}(\sigma)<H+b$. No cell may belong to distinct slabs, even across bit choices. At most one slab can depend on each bit. These conditions ensure containment and disjointness because offsets within a slab occupy disjoint intervals. An empty region satisfies the invariant, and an added slab can use one unused interior cell for all four choices.

Within a grid cell an endpoint displacement $d$ affects only one slab. The affected disjoint slots have starts (left endpoint) or ends (right endpoint) in an interval of length $d$, hence total width at most $d+W$. At a grid crossing retain the active maps as the new active maps. For example when $\alpha=S$ becomes zero, increment $G$ and copy the old $a=1$ maps to both new choices. In the new $a=1$ maps replace any use of the new front cell by a free interior cell. Only one slab can own that cell. The other bit retains its uniqueness since equal entries undergo the same replacement. For a retreating left boundary copy the old zero maps, which already clear the relaxed bound. At the right boundary copy the old one maps when extending and the old zero maps when retreating, replacing uses of the excluded end cell in the latter case. These changes preserve active addresses. With length at least $(u+14)S$ there are at least $u+12$ whole interior cells and at most $u+6$ occupied cells since only two slabs can have extra choices.

Expand first to cover both intervals and then contract to the destination. Each of the four monotone motions of distance $d$ has at most $d/S+2$ pieces. Since $W\le S$, summing gives the movement bound

$$
2(|L'-L|+|R'-R|)+8W.
$$

Discard a disappearing slab before motion and add a new one afterwards. The common slabs fit at both ends. The survivor filling a hole costs at most another $W$.

### Space and number of scales

Above the volume allowance $(1+1/e)\sum_i V_i$, arena waste is bounded by summing $2n$ slots of width at most $2^{i+1}$ over $8e$ classes per scale. This gives $32ne(2^\ell-1)\le32neq\le\varepsilon M/8$. Region reserves total at most

$$
(8e+15)8e(2^h-1)\le(8e+15)16e\varepsilon^4 M\le\varepsilon M/8,
$$

using $e\le9/\varepsilon$ and $\varepsilon<2^{-18}$. Thus total length is at most $(1+\varepsilon/8)(1-\varepsilon)M+\varepsilon M/4\le M$.

Let $m=\max(h-\ell,0)$. If $m>0$, then $2^h\le2\varepsilon^4 M$ and $\varepsilon M/(256ne)<q+1\le2^{\ell+1}$. Hence $2^m\le1024e\varepsilon^3 n\le n$. This also holds for $m=0$. Since $n\le2\varepsilon^{-c}$, we get $m\le3c\log(1/\varepsilon)$.

### Combining the bounds

Outside the exceptional seed, an update of size $x$ changes at most one region length by at most $2x$. Larger scales stay fixed. At each affected scale both endpoints shift by at most $2x$ and $W\le2x$. Movement including a possible hole fill therefore costs at most $8x+9W\le26x$ per scale. A hole fill in an arena costs at most $2x$. Including the update gives overhead at most $3+26m\le K\log(1/\varepsilon)$.

Even at an exceptional seed the new layout fits. The same region construction allows arbitrary endpoint displacements, and arenas may be repacked. Choosing a valid transition with the stated conditional cost for each state and folding these choices over the prefix defines an online allocator. Induction preserves validity. The exceptional set has probability at most $1/n\le\varepsilon^c$, proving T1.

## 5. Limitations and Open Questions

The size cutoff is essential to this analysis. Jin [2, Theorem 1.4 and its following discussion] rules out comparable tails in general using sizes of order $\varepsilon^{3/7}M$. The transition between $\varepsilon^4 M$ and that scale remains open here, as does optimality of logarithmic overhead for tiny objects.

The sequence must be oblivious. The bound does not hold simultaneously by this argument, and the allocator depends on $c,M,\varepsilon$. The unoptimized constant grows exponentially in $c$. For $\varepsilon\ge2^{-18}$ the tail estimate is vacuous. An earlier outline incorrectly confined possible violations to updates below the split. Compaction need not obey that restriction, and even for smaller $\varepsilon$ the formal cost argument permits an exceptional offset for larger classes.

The charge compares final addresses. Execution time, metadata, temporary copies, resizability and history independence are outside the guarantee. The construction describes the moves explicitly, but the Lean allocator uses noncomputable classical choice.

The inherited ideas and the new scale split are distinguished in Section 1. An earlier uncertified manuscript and counterexample search preceded the current argument. Its author read that manuscript. Both automated referee families also contributed to that earlier work, and one referee model performed the priority check. These reviews offer limited independence. Correctness rests chiefly on the kernel proof.

## 6. Provenance, Verification Summary, and References

The included Lean 4 sources define the model in Model.lean and prove the explicit bound in Main.lean under TinyRealloc.exists_allocator. TinyRealloc.tiny_objects_whp_log packages the uniform constant and TinyRealloc.tiny_objects_whp_polylog selects exponent one. The study recorded a fresh kernel replay and an axiom audit using only propext, Classical.choice and Quot.sound. Interpreting the formal definitions as the intended cost model remains a reader check.

For a boundary example take $\varepsilon=1/(k+3)$ and $M=3(k+3)^4$ for natural $k$. Insert sizes three and one, then delete the first object. The cutoff equals three and the peak volume four fits. Main.lean verifies this family as nonvacuity_witness.

### References

1. William Kuszmaul. [Strongly History-Independent Storage Allocation: New Upper and Lower Bounds](https://doi.org/10.1109/FOCS57990.2023.00111). FOCS 2023, Proposition III.10 and Theorem III.4.
2. Ce Jin. [Memory Reallocation with Polylogarithmic Overhead](https://arxiv.org/html/2602.15417). arXiv:2602.15417, Theorem 1.4 and Section 6.
