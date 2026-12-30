# Metric Sum-of-Pairs Multiple Sequence Alignment: ETH Hardness Near Factor 2, Unconditional Relaxation Barriers, and Structured Below-2 Approximations

**Abstract.** Even when every small group can agree on optimal pair alignments, a global alignment can cost nearly twice the pairwise lower bound. The reduction assigns a different offset to each row-label pair. A dense column forces many compatible choices around four-cycles, whereas small subsets can interpolate mutually consistent labels. In the opposite direction, geometric cancellation and overlap among inexpensive pair paths each yield savings over triangle inequalities.

## 1. Model and context

An input consists of k ≥ 2 finite strings and an explicit rational metric d on their letters and a gap symbol −. An alignment pads rows with gaps, preserving every occurrence in order and deleting all-gap columns. Its unweighted sum-of-pairs cost sums d over unordered row pairs in each column. Projection keeps specified rows and deletes newly empty columns. Write S = OPT, q = k(k−1)/2, D = Σᵢ<ⱼ Dᵢⱼ for the sum of pair edit optima, w(x) = d(x,−), and G = (k−1)Σ w(x) over occurrences for the cost of placing each occurrence alone. Thus D ≤ S ≤ G. Zero D means identical strings and is solved directly. Auxiliary symbols such as M and R are local to each theorem.

The prefix grid for any fixed row set starts at zero and ends at its length vector. Each step increments a nonempty subset of coordinates by one and charges the column of consumed symbols padded elsewhere by gaps. This bijection with alignments gives exact shortest-path dynamic programming (DP), polynomial for a fixed row count. The pair grid also optimizes any additive edge rewards. All algorithms below use deterministic tie rules and exact rational arithmetic.

## 2. Center star and prior work

For a center a take one optimal path to each other row. Align their pivot letters, placing insertions singly in their slots in row order. Each projected leaf pair costs at most the sum of its two center distances by triangle inequality. Including the center pairs gives cost ≤ (k−1)Σᵢ Dₐᵢ, averaging to (2−2/k)D. This also bounds arbitrary stars with their chosen path costs substituted.

Gusfield (1993) gave 2−2/k and Bafna–Lawler–Pevzner (1997) gave 2−ℓ/k for fixed ℓ. Bonizzoni–Della Vedova (2001) and Elias (2006) established NP-hardness results. Manthey (2003) proved MAX-SNP hardness for weighted MSA. The subset guarantee compares to the global optimum. A sharp obstruction for the pair denominator does not contradict it. We separate hardness against OPT, unconditional gaps against weaker benchmarks, and improvements on structured inputs.

## 3. Main results and proofs

### T1

For every fixed h ≥ 2 and 0 < δ < 1, deterministic ETH excludes deterministic polynomial-time (2−δ)-approximation of unweighted metric SP-MSA. Randomized ETH excludes bounded-error randomized polynomial-time approximation at the same ratio. Even with a growing polynomial-size alphabet, unique letters, equal lengths L, unit gaps, distances in {0,1,2}, Dᵢⱼ = L+2M for every distinct pair (M the maximum offset), and explicit polynomial-size mutually consistent laws on simultaneously pairwise-optimal alignments of all subsets of at most h rows, distinguishing OPT = D from OPT > (2−δ)D is hard under the respective hypotheses. Here D is the sum of pair optima.

#### Source promise

Use Manurangsi and Raghavendra, [A Birthday Repetition Theorem and Complexity of Approximating Dense CSPs](https://arxiv.org/pdf/1607.02986) (2016), Definitions 4 and 10 and Lemma 18 at arity two. Variables are the vertices V, with a common finite explicit domain. Value maximizes the fraction of predicates accepted under one assignment, for the uniform distribution over **all ordered pairs V² including diagonal pairs**, equivalently two independent draws with replacement. The hard family has perfect completeness versus soundness tending to zero. We need only arbitrarily small fixed soundness. Their proof gives a deterministic subexponential reduction from 3SAT, enumerating the birthday subsets and their assignments after the PCP transformation. A polynomial distinguisher therefore gives a subexponential 3SAT algorithm, with the same bounded-error qualification in the randomized case. ETH here excludes deterministic subexponential 3SAT algorithms and randomized ETH excludes bounded-error ones.

Take k variables with finite common domain [a]. For distinct i,j let R_ij require both ordered predicates (in their respective orders), ignoring diagonal constraints. Perfect completeness survives. If the original value is v, every labeling satisfies at most v k² ordered distinct pairs for R. We may assume k above any fixed constant, since otherwise enumeration is polynomial. All domains and constraints are explicit.

#### A 4-sum-free shift function

Give the ka variable-label pairs distinct indices x from 1 to m=ka. With b=4m^4+1 use

    p(x)=x+b x²+b² x³+b³ x⁴,     M=p(m).

Equal sums of four offsets imply equal multisets. There are no carries, and the first four power sums determine the elementary symmetric functions by Newton's identities and hence the monic polynomial with those four roots. Padding both sides gives the same property for fewer terms.

Here m counts row-label pairs, so with the extra family below replace a by the combined domain size. The maximum offset is O(m¹⁶). Apply this map to the combined label set below, numbering all row-label pairs consecutively.

#### A second family of labels

Take k≥2h, a prime p≥k (one below 2k suffices), and distinct row IDs in F_p. Give each row i the label set of all polynomials f_i of degree at most h−2 over F_p. Prescribe

    f_i(j)+f_j(i) = i^(h−1) j^(h−1).

For any subset S of size ≤h, independently for every unordered pair in S choose uniform opposite-end evaluations subject to this sum (one uniform field element, the other determined). At each vertex independently complete its evaluations to a uniform polynomial of degree ≤h−2. Interpolation gives exactly p^(h−|S|) choices per row. These distributions project consistently. Indeed deleting rows leaves the internal edge choices unchanged. Each retained vertex loses independent uniform evaluations, independent also between retained vertices. Averaging over their values gives uniform completions under just the retained evaluations, since all fibers have equal size.

No assignment of these labels satisfies a complete bipartite graph K_{h,h}. On either side choose coefficients λ_i (respectively μ_j) annihilating all monomials of degrees 0 to h−2 and giving 1 on degree h−1, by invertibility of the h-point Vandermonde matrix. Multiply each constraint by λ_i μ_j and sum. The left side vanishes and the right side equals 1 in F_p, impossible.

Include isolated vertices so there are k vertices. Write d̄ for average satisfied degree. Counting h-subsets of neighbors gives

    Σ_i binom(deg_i,h) ≤ (h−1) binom(k,h),

since any h vertices have at most h−1 common neighbors. By convexity of the positive part raised to h and the falling factorial bound, the left side is ≥ k·max(d̄−h+1,0)^h/h!. Thus d̄ ≤ h−1+(h−1)^(1/h) k^(1−1/h) =: D_h.

#### Clipped placement

Use both label families in disjoint union. Accept only same-family pairs satisfying their respective relation. Let M be the largest offset, choose rational 0 < η < δ/32, and set L = ceil(M/η). Each row consists of fresh symbols (i,t) for 1 ≤ t ≤ L. Write p(i,α) for its label offset, distinct from the field modulus.

For i<j give letters (i,t),(j,u) distance 1 exactly when

    M+1 ≤ t ≤ L−M    and    u−t=p(j,β)−p(i,α)

for some accepted label pair α,β. Use this same rule with the smaller row first regardless of argument order. Other distinct letters cost 2, gaps against letters cost 1, diagonal zero. This is symmetric and every distance through a third distinct point is at least 2. Thus it is a metric including the gap. All sizes are polynomial for fixed h,η.

Each cheap match saves 1 from 2L. There are at most L−2M cheap matches per pair because each consumes a distinct interior position of its smaller row. Conversely for **any** assignment place position t of row i at global time t−p(i,α_i). Fill gaps outside each row and discard empty columns. Each satisfied pair captures every interior position of its smaller row since its partner is displaced by at most M, so costs precisely L+2M. Every pair admits a satisfying assignment by interpolation in type two. Thus D_ij=L+2M for all i≠j. In YES use a global satisfying assignment of type one. For the promised path distributions use the consistent type-two local laws above. The placement rule commutes exactly with projection, including deletion of empty columns. Local supports have polynomial size for fixed h and rational probabilities of polynomial bit length.

#### Four-cycle assignment extraction

In this argument R denotes the combined relation. Let sk² bound the number of ordered distinct pairs satisfied by any single labeling.

For a column with r letters form the simple graph on its active rows with edges the unit-cost matches, and choose witnesses on all edges. On any simple four-cycle the signed offset differences telescope to zero. The two multisets of four offsets coincide. Since the four rows are distinct, each vertex receives the same label on its two cycle edges.

Let e be the edge count, and let C be the number of ordered simple four-cycles. The adjacency matrix A has largest eigenvalue at least 2e/r by the all-ones Rayleigh quotient. Its fourth trace counts closed four-walks, at most 2r³ of which repeat opposite vertices. Thus

    (2e/r)^4 ≤ C+2r³.

Each active vertex independently samples a uniformly random active row (including itself), adopting the witness on the corresponding edge, or an arbitrary label for a nonedge. Assign inactive rows arbitrarily. For ordered edge ij, each ordered cycle i,j,l,h contributes probability 1/r² that i samples h and j samples l. These events for that edge are disjoint and certify satisfaction of the combined relation by cycle consistency. Expected satisfied ordered pairs are at least C/r². Hence C≤s k²r². In particular

    2e/r ≤ (s k²r²+2r³)^(1/4) ≤ k(s+2/k)^(1/4).

#### Summing over arbitrary alignments

Relative to deleting every symbol separately at total cost 2qL, a column saves exactly e. There are no repeated symbols across rows. The sum of r over columns is kL, irrespective of gaps and width. Hence every alignment costs at least

    [2 − k/(k−1) · (s+2/k)^(1/4)] qL.

In NO let v be the original ordered value. Under any label assignment the number of ordered satisfied distinct pairs is at most vk²+kD_h, where D_h=h−1+(h−1)^(1/h)k^(1−1/h). Extend the type-one part arbitrarily to bound its contribution. The type-two satisfied graph has no K_{h,h} by the Vandermonde argument above and therefore has average degree at most D_h even after adding isolated vertices. The clipping only removes cheap edges. Substitute s = v+D_h/k and divide by the pair sum to obtain

    OPT/D ≥ [2−k/(k−1)·(v+D_h/k+2/k)^(1/4)] / (1+2M/L).

For sufficiently large k and sufficiently small v, the subtraction in the numerator is below δ/4. Since 2M/L≤2η<δ/16 the ratio is strictly above 2−δ. In particular a fixed soundness below (δ/16)^4 suffices for all sufficiently large k by the cited Lemma 18. This proves the claim.

For irrational δ one may use a smaller positive rational improvement in the reduction. Compare the computed alignment to (2−δ)D for that rational choice. All output sizes, including the explicit distance table and all local distributions, are polynomial in the source size for fixed parameters.

### T2

Unconditionally, for each fixed k ≥ 3 the supremum of OPT/D for k rows with D > 0 is 2−2/k, even restricted to exact pair regularity and {0,1,2} metrics. Over all k it is 2. Exact projected-path consistency through any fixed arity h ≥ 2, and even 2 ≤ h = o(log k), has integrality gap tending to 2 on polynomial-size {0,1,2}-metric instances.

#### The sharp denominator

Fix k ≥ 3 and give each of the q = k(k−1)/2 unordered edges e a distinct shift s_e = 2^e, numbering from zero. Take k length L strings, all kL symbols distinct, indexed (i,t), 1 ≤ t ≤ L. Set the distance between (i,t) and (j,t+s_ij) to 1 for i<j. Other distinct letters have distance 2. Gaps cost 1 against any letter. Set diagonal zero and extend symmetrically. Triangle follows since all off-diagonal entries lie in [1,2].

Pair ij can shift by s and pay L+s when L>s. This is exact. The baseline of deleting both strings is 2L. The only savings are unit savings at shifted matches, of which there are at most L−s.

In a column containing r≥1 letters, form the graph of unit matches on these rows. A simple cycle would telescope to a signed sum of distinct powers of two equal to zero, impossible by the largest term. Thus at most r−1 savings accrue. The all-deletion baseline k(k−1)L loses at most kL−L=(k−1)L over all columns, since the width is at least L. Consequently

    (k−1)^2 L ≤ OPT ≤ (2−2/k) D,     D=qL+2^q−1.

For the upper bound align all rows optimally to a uniformly chosen center, putting insertions into separate columns in their respective center slots. Each pair is bounded by its two center distances, so the average is (k−1)·2D/k. For each fixed k the supremum is exactly 2−2/k, hence the unrestricted supremum is 2. Already k=5,L=1536 gives 24576/16383 > 3/2. No polynomial size in k is needed for a supremum.

For exact regularity, instead give each incidence (i,e) its own distinct power of two as offset, accepting on edge e only its two incidence labels. Apply T1’s clipping with L > 2M. Every pair costs L+2M optimally. In a simple cycle all signed incidence powers would be distinct, so again each column gives a forest and the same lower bound (k−1)²L. For fixed k let L tend to infinity and divide by q(L+2M). This proves the restricted supremum as well. Taking k arbitrarily large gives 2. We claim no finite attainment from these limits.

#### Exact local paths

Relax alignment to distributions on alignments of each subset of at most h rows, requiring **exact equality of distributions** after every projection (delete other rows and resulting empty columns). Minimize the sum of expected pair costs. This contains every actual alignment as a point mass. No assertion of efficient solvability is needed.

Use only the polynomial labels, with L = kM. By clipped placement the local objective equals D exactly. In any actual column a K_{h,h} of cheap matches would yield consistent labels because any two edges at a vertex of that biclique share a simple four-cycle. This contradicts the field calculation. The same neighbor count, applied on r active rows and using r ≤ k, gives average active degree ≤ D_h. Summing savings gives S ≥ [2−D_h/(k−1)]qL. Since D_h/k tends to zero for h = o(log k), division by q(L+2M) proves the limit. The center bound caps the gap since each pair marginal costs at least its minimum. For fixed h this explicit family has polynomial size in k.

#### Keeping instance size polynomial when h grows

The preceding p^(h−1) labels per row need not be polynomial for growing h. We give a separate existence argument. For 2 ≤ h = o(log k), take a prime P between √((log k)/h) and twice that quantity for sufficiently large k. Put n = hP and divide the k rows into n groups as equally as possible. Here P tends to infinity and n = o(k). Each group label is a vector in the 4h-dimensional space over F_P. Choose n linear forms ℓ₁,…,ℓₙ such that every h are independent. Indeed for independent uniform forms the probability of any failure is at most

    binom(n,h) Σ_{j=0}^{h−1} P^(j−4h) ≤ (eP)^h h P^(−3h),

which tends to zero. At distinct groups i,j accept labels xᵢ,xⱼ when ℓⱼ(xᵢ)+ℓᵢ(xⱼ) = bᵢⱼ. Within groups require equality of labels. For any ≤ h groups sample uniform opposite evaluations with the prescribed sums and complete uniformly at each group. Independence of the forms makes every fiber under s ≤ h specified evaluations have size P^(4h−s). Thus the projection proof of T1 applies verbatim. Use one sample per represented group and copy its label to all its present rows. Deleting some copies or whole groups preserves consistency.

Choose the unordered right sides independently uniformly. For a fixed group assignment and Q = binom(n,2), the probability of satisfying at least t = ceil(Q/√P) edges is at most binom(Q,t)P^(−t) ≤ (e/√P)^t. Even after multiplying by P^(4hn) this tends to zero since t/(hn) grows on the order of √P. Fix right sides with no such assignment. For any row labeling, sample one representative uniformly and independently per group. Its expected satisfied group count is below t, so at most t ceil(k/n)² cross-group row pairs are satisfied. Within groups there are at most n ceil(k/n)²/2 pairs. Together these are o(k²). T1’s four-cycle bound with s = o(1) and L = kM now gives S/D tending to two with the same exact local optimum. There are P^(4h) = exp(O(h log P)) = k^O(1) labels per row, hence the explicit metric and strings have polynomial size. This argument requires neither polynomial enumeration of the growing-arity relaxation nor efficient selection of the right sides.

### T3

Deterministic polynomial algorithms for rational metrics give the following bounds, with G the singleton cost and b, C, T positive fixed integers, 0 < ρ ≤ 1 fixed rational. (a) Squared Euclidean letter metrics (including weighted Hamming, weighted tree and finite ℓ₁ metrics, hence star indel costs) give cost ≤ 2D − M²/(kR), with M the diagonal cost in chosen optimal pair paths and R the sum of squared occurrence norms. With the gap represented at the origin one also gets 2D − D²/(kR) and ratio 2−ρ/4 for OPT ≥ ρG. Letter geometry alone gives ratio 1.96 for equal lengths, unit gaps and cross costs in [c,2c], 0 < c ≤ 1. A zero denominator means zero improvement. Each of (b) at most b symbols per row and OPT ≥ ρG, (c) the polynomial T-path event test ∑Uₐᵢ ≤ 10⁻⁶ TD including its exact-interchangeability variant, and (d) disjoint row alphabets, unit gaps, cross costs in {1,2} constant on at most b classes per row by class rectangles except for ≤ CG arbitrary entries across unordered pairs, gives ratio 2−ε for a positive constant depending only on the fixed parameters.

#### (a) Squared Euclidean geometry

No embedding needs to be computed. It suffices that the metric on **letters** has a representation by vectors with d(x,y)=‖x−y‖². Weighted Hamming distances and weighted tree distances have this representation by assigning each cut of weight w a coordinate √w on one side, zero on the other (for a multivalued Hamming coordinate use one-hot coordinates scaled by √(w/2)). Each finite ℓ₁ coordinate is a sum of threshold cuts weighted by successive coordinate differences. Indel costs d(x,y)=w(x)+w(y) for distinct letters form a star tree rooted at the gap. Arbitrary shortest-path metrics need not qualify.

Compute one optimal path per unordered pair, using its reverse orientation (swap row roles) at the other pivot. Build each center star with single insertions. Let D be the pair sum, M the portion of D spent on letter-letter diagonals, and R the sum of squared norms over all input occurrences, with any single common choice of origin. The best star costs at most

    2D − M²/(kR).

A zero denominator means the improvement term is zero. If the representation includes the gap and the origin is the gap, there is also the bound

    2D − D²/(kR).

**Proof.** At a pivot occurrence x take just its matched leaf letters y_i. Put V_x=Σ_i(x−y_i). The savings against routing through the pivot on unordered pairs of these leaves sum to

    Σ_{i<j} [d(x,y_i)+d(x,y_j)−d(y_i,y_j)] = ‖V_x‖² − Σ_i d(x,y_i).

All other savings are nonnegative by the metric. Because the same paths are used in both orientations, Σ_x ⟨x,V_x⟩=M: each diagonal contributes ⟨x,x−y⟩+⟨y,y−x⟩. Thus Σ_x ‖V_x‖²≥M²/R by Cauchy. The routing bound averages 2(k−1)D/k and the displayed subtracted sum over all pivots is 2M≤2D. This proves the first bound. For the second include gap leaves too, with vector zero. A letter-gap step contributes its entire cost to the inner-product sum at the letter pivot, and nothing in the insertion orientation. Hence the inner-product sum is D and the subtracted sum is at most 2D as required.

**Vanishing scale.** Suppose k≥2, equal length L>0, unit gaps, and all cross-row letter costs in [c,2c] for any 0<c≤1. Under the letter representation alone, take the better of the best star and straight alignment. This gives a **1.96 approximation**, even for vanishing c and unbounded alphabets. Write P=cqL, q=k(k−1)/2. If D≥1.1P the straight cost ≤2P suffices. Otherwise, letting u count unmatched positions on one side summed over unordered pair paths, D≥P+(2−c)u and M≥P−cu≥.9P. Taking any occurring letter as origin gives R≤4ckL by triangle through another row even for two letters on the same row. Hence

    M²/(kR) ≥ .81 P (k−1)/(8k) ≥ .050625 P > .04 D.

**Positive scale.** If the full representation includes the gap then R=G/(k−1), where G is singleton cost. For S≥ρG and 0<ρ≤1, if D<S/2 the star suffices, else D/(kR)≥ρ/4. This gives 2−ρ/4 without alphabet restrictions. Neither argument controls sparse omissions at S/G tending to zero and M near zero.

#### (b) Bounded row alphabets

Let G=(k−1) times the sum of the letter-to-gap weights over all occurrences. Fix b≥1, 0<ρ≤1 rational. For alphabet size at most b and arbitrary rational metric, if optimum S≥ρG, a deterministic polynomial algorithm beats two by ε=ργ/100000, with T=ceil(1000000(b+2)/ρ²), γ=ρ/(10000T²). The same proof works for a row-dependent alphabet of size b per row. No dependence on metric aspect ratio. For a gap pivot take tracked slack zero. A positive slack lost at a gap pivot also has a tiny neighbor relative to a maximum-weight vertex.

Use exact DP for k<100/ρ and handle zero G trivially. Let D sum the pairwise edit optima. Include the best ordinary star, which suffices if D≤(1−ε)S. For each directed pivot-leaf pair generate T paths, allowing all diagonals. Track only the symbol or gap used on the leaf at each pivot letter, with weight the metric cost there. Insertions are free of reward, still costed. In each round maximize by grid DP

    newly seen weight − (2/γ)(path cost − pair optimum).

Only track events whose leaf gap weight is at most four times the pivot gap weight, including leaf gaps of weight zero. A maximizer has nonnegative score and cost at most (1+γ) times pair optimum. Total distinct weight seen over all lists is ≤5(b+1)G by the gap triangle inequality. Compare to each projection of a fixed optimum. The final unseen tracked weight minus the comparison penalty lower bounds each round's maximum. Summing, total unseen tracked comparison weight B satisfies

    B ≤ 5(b+1)G/T + (4/γ)(S−D) ≤ .00005 ρ S.

In an optimum column let w_a be the symbol's gap weight, zero for gaps. Let A sum triangle slacks d(a,i)+d(a,j)−d(i,j) over all columns and all pivots with both events tracked (unordered leaves). All three slacks of an unordered triangle sum to its perimeter, giving (k−2)S without restriction. In each column for each positive w_a put m_a equal to the number of rows with weight strictly below w_a/4. Any triangle losing positive slack has a maximum weight vertex a and a tiny neighbor counted by m_a. Its perimeter is at most 6w_a. Thus

    (k−2)S ≤ A + 6k X,   X = Σ w_a m_a.

If A<kS/4 then X≥S/10. Each pair of tiny neighbors contributes at least w_a slack at a by the gap inequalities, hence

    A ≥ Σ w_a binom(m_a,2) ≥ (X²(k−1)/G−X)/2 ≥ .003 ρ k S,

using X(k−1)/G≥.1ρ(k−1)≥9. The same lower bound holds in the other case. This handles even arbitrary gap-weight ratios.

Discarding terms with either event unseen loses ≤2kB by the metric triangle inequality. Independently draw uniform paths at a uniform pivot, inserting unmatched leaf positions singly. The star upper bound averages ≤2(1+γ)S, and the expected savings from main columns alone are ≥.002ρ S/T² since each retained term survives with probability at least 1/T² given its pivot. This suffices. Enumerate pivots and fix paths by conditional expectation of pair costs. All parameters are fixed. Zero cost events need no coverage as they contribute zero slack.

For the last numerical estimate, X(k−1)/G ≥ .1ρ(k−1) ≥ 9 implies (X²(k−1)/G−X)/2 ≥ (4/9)X²(k−1)/G. Each counted pair of tiny neighbors saves at least 2w_a−2(w_i+w_j) ≥ w_a. Thus the bounds are uniform in the weight ratios.

#### (c) Event overlap on near-optimal paths

Write k for the row count, D for the sum of pairwise optimal costs D_ai over unordered pairs, S for optimum SP, w(x)=d(x,-). For any fixed positive integer T put

    γ = 10^(-11) / T^4,     ε = γ / 10^7.

There is a deterministic polynomial algorithm with a polynomially checkable sufficient condition for cost ≤ (2−ε)S. It always retains the ordinary center bound. The condition holds in particular if the total weight of the distinct events below on pair paths costing at most (1+γ)D_ai, summed over ordered pairs, is ≤ 10^(-6) T D. No assumptions on relative costs, lengths, alphabet, repetitions or row sums. The constants are intentionally loose. Use standard rational input bit complexity.

**Example.** Unit gaps, distinct letters across rows, all cross costs 1 or 2. Suppose the aggregate number of unit cross-position pairs over unordered row pairs is ≤ C times the sum of their maximum lengths, C constant. Each orientation only needs pivot deletions and unit matches, since no secondary near matches exist. D dominates the sum of maximum lengths. Thus T≥2·10^6(1+C) suffices. This covers arbitrary crossing patterns, arbitrary lengths and unbounded maximum degree. Even this count can be weakened to contacts on near-optimal paths, or just those exposed by the algorithm. For general metrics the secondary step is important, especially when many letters agree.

##### Paths and the actual test

For each ordered pair a,i (pivot, leaf), use the pair DP grid, forbidding diagonals of cost w(x)+w(y). They can always be replaced by deleting x then inserting y. A pair path has events

* at each pivot position, the matched leaf **position** or a deletion (independent of the leaf cursor), weighted by the actual column cost,
* for each inserted leaf position, its bucket (number of pivot letters already consumed), weighted by its gap cost.

Omit insertion events from the test and reward if the letter y has no letter z on any other row with 4d(y,z)≤w(y) or 4d(y,z)≤w(z). Retain the actual insertions and their costs. All events occur at most once per path. In particular, the sum of tracked weights on a path is at most its cost. The stronger sufficient condition above is computable by shortest prefix and suffix distances through each grid edge, counting coincident events once.

Generate T paths per ordered pair. Start with no events seen. Each step maximize by DP, with c the path cost,

    weight of unseen tracked events on this path − (2/γ)(c−D_ai),

then mark its events seen. The maximum is nonnegative by an optimal path. Thus c≤D_ai/(1−γ/2)≤(1+γ)D_ai. Write U_ai for the total distinct tracked weight seen. **Test** whether Σ_{a≠i} U_ai ≤ 10^(-6) T D. This depends only on the generated lists, with any fixed deterministic tie rule. For every comparison path of cost c*, its final unseen weight is at most

    U_ai/T + (2/γ)(c*−D_ai).

Indeed the score of that comparison path with final marks lower bounds each maximum, and the sum of maxima is at most U_ai. Each seen event occurs with probability at least 1/T on a uniform list draw.

If D≤(1−ε)S the ordinary best star suffices (it costs ≤2(k−1)D/k by averaging). If k<10^6 T² that star also suffices. The algorithm need not know S. Henceforth assume the opposite in each case and the test passes. Fix an optimal alignment and project to each ordered pair, splitting forbidden diagonals as above. Summing the last display over ordered pairs bounds total unseen comparison weight B by

    B ≤ 10^(-6) D + (4/γ)(S−D) ≤ 2·10^(-6) S.

##### Two sources of savings

Choose a pivot a uniformly. Draw each leaf path independently from its list. Place the main columns on pivot letters. Insertions in each bucket may initially be placed singly. The triangle upper bound for the whole star is (k−1) times the sum of the leaf path costs, averaging at most 2(1+γ)S. Savings from that bound are nonnegative separately at main columns and in insertion buckets. On a main column the savings are the sum over unordered distinct leaves i,j of

    d(a,i)+d(a,j)−d(i,j),

using the symbols actually placed there, possibly gaps. Single insertions give zero savings. Grouping insertions only adds savings by the gap triangle inequality.

For analysis take one optimum column at a time, writing a,i,j also for its symbols. Call an edge cut if d(a,i)=w(a)+w(i), including all edges incident to gaps. For every pivot letter a compute the preceding main slack with each cut neighbor replaced by a gap. For a gap pivot define main slack zero. Let A sum those slacks over all columns, pivots and unordered leaf pairs. They are exactly the comparison main slacks. Define R by summing w(i) over ordered distinct rows a,i,j in each column where both ai,aj are cut and i,j are letters with 4d(i,j)≤w(i). These two letters are inserted into the same bucket relative to a, whether a is a gap or a deleted letter. Splitting a cut diagonal in the specified order ensures this. Both insertions are tracked.

**Claim.** At least one of A,R is at least 0.0002 k S.

Let Z be total cost of unordered cut edges summed over columns. Before modifying any column, total triangle slack over the three pivots of every unordered triple is its perimeter, hence total (k−2)S. Replacing neighbor i by a gap loses at most 2w(i) by triangle inequalities, also valid for gap pivots when all neighbors are replaced. Thus A≥(k−2)S−2(k−2)Z. Indeed each oriented cut endpoint weight occurs in k−2 triples and the two endpoint weights sum to the cut cost. This suffices if Z≤S/4.

Otherwise count wedges consisting of two cut edges ai,aj, unordered in i,j, weighted by d(a,i)+d(a,j). Their total W equals the sum over cut edges ai of d(a,i)(deg(a)+deg(i)−2) using columnwise cut degrees. Cut edges with both degrees below k/32 have total cost ≤ S/16: in each column sum k d(a,i)≤Σ_j(d(a,j)+d(i,j)) over those edges. Consequently

    W ≥ (k/64)(Z−S/16) ≥ 3kS/1024.

On each triple W≤10A+2R locally. With fewer than two cuts it is immediate. With three cuts W is twice the perimeter and A is the perimeter. With exactly two cuts meeting at a, i,j are letters, A=2(w(a)+d(i,j)) by summing the three modified slacks, and W=2w(a)+w(i)+w(j). Each of w(i),w(j) either contributes to R or is at most 4d(i,j). This proves the claim. A per-triple argument ignoring the high degree count would fail: weights 1,1,2 with distances 2,1,1 give one cut and zero modified slack.

##### Recovering the savings

For A discard terms with an unseen main event on either leaf. A slack is at most twice either incident modified cost, hence the loss is at most 2kB. Every surviving positive term has both events drawn with probability ≥1/T² conditional on the pivot (zero-weight events cannot give positive slack). Thus in the A case the average saving is at least 10^(-4) S/T² after averaging over pivots.

For R discard terms with an unseen insertion on either leaf. Since w(j)≥3w(i)/4, the loss is ≤3kB, accounting for either role. To realize the remaining terms choose a secondary row i uniformly among the other rows. In each bucket align each other leaf j's insertion string to i's insertion string by a maximum weight increasing matching with weight w(x) on a secondary letter x paired to y only if 4d(x,y)≤w(x). Use the secondary letters as columns, with unmatched positions singly inserted in order. This is feasible independently in each bucket. For each fixed a,i,j the surviving comparison pairs whose two insertion events were drawn form feasible increasing matchings, including when multiple original columns map to the same bucket. So the computed total weight is at least theirs.

For each a,i and secondary inserted letter x let m count other leaves matched there. Sum over a,i and their secondary insertions and take expectations over the primary draws, without normalizing for a,i. Then

    F = E Σ w(x)m ≥ (R−3kB)/T² ≥ 10^(-4) k S/T²,
    H = E Σ w(x) ≤ 2(1+γ)D ≤ 3S.

Any two matched leaves save at least w(x) against separate insertion since each weight is ≥3w(x)/4 and their distance is ≤w(x)/2. Thus expected savings summed over a,i are at least (F²/H−F)/2 by weighted Cauchy (the zero optimum case is trivial). Since F≥2H this is ≥F²/(12S). Dividing by k(k−1) gives at least 10^(-8) S/(12 T^4).

Either saving exceeds (2γ+ε)S. Derandomize by enumerating a,i and the secondary path, then fixing remaining paths by conditional expectation. With these guesses every leaf's layout relative to the two backbones depends only on its own path with deterministic matching ties. Residual singletons occupy their own columns in row order within their slots, preserving position order within each row. Each pair cost depends on at most two remaining independent draws, so all expectations are computed by polynomial enumeration. Take the cheapest outcome and ordinary star. This proves the stated guarantee.

##### Exact interchangeability

For each directed pair a,i and fixed pivot position t, merge main events matching leaf positions if their costs against the pivot letter at t agree and the leaf letters have identical distances to every letter on every row outside a,i and to the gap. Keep deletions separate and leave all insertion events unchanged. Use these merged keys throughout the greedy algorithm and test. Every path visits at most one event at t, so the scoring and coverage argument is unchanged. Conditional on both leaf classes being drawn at t, the main slack is unchanged: replace one leaf at a time using equality against every possible position on the other leaf, including its replacement. The comparison path still supplies the order witness for insertions, which use exact keys. Thus the entire theorem holds for this weaker test. No row is rearranged to implement equivalence.

In particular the distinct-row-symbol unit-gap 1,2 example extends to arbitrarily dense unit contacts if the average number of distinct such cheap leaf classes per pivot position is bounded (averaging over all directed pairs and their pivot positions). This permits repeated letters within a row. With at most b classes per pivot position, U_ai≤(1+b)|s_a| and Σ U_ai≤2(1+b)D. The bound is independent of how many different row alphabets there are.

#### (d) Latent classes with sparse corruptions

Suppose gap costs are one, distinct rows share no symbols and all cross costs are one or two. Write G=(k−1)N for the all-singleton cost, N the total length. For fixed integers b,C≥1 suppose positions on each row admit a partition into at most b classes so the cross-row tables are constant on class rectangles except for at most CG entries in aggregate over unordered row pairs. This covers an error budget of C times the sum of pair maximum lengths, since that sum is at most G. Neither partition nor exceptions need be given.

A deterministic polynomial algorithm achieves 2−ε, where

    K=10^4 (b+16C), H=10^5 K C, T=KH, ε=1/(1000 T²).

This treats arbitrary signs of corruption, including concentrated expensive exceptions. For k<6 use exact fixed-row DP. Assume G>0.

**Recover a background.** In each row enumerate up to b representative positions minimizing the sum of Hamming distances of each position's cross-row cost vector to its nearest representative. Use those nearest assignments as classes (ignore empty rows). In the promised partition a uniformly random representative per class costs in expectation at most twice the number of directed errors out of the row by comparison via its ideal vectors. Thus the found sum over rows is ≤4CG. Replacing each position independently by a uniform position in its found class has total expected directed discrepancy ≤8CG via the found representatives. For each unordered cross entry replace both endpoints. The probability of changing the entry is bounded by the two successive discrepancies. Summed over entries these cost ≤8CG together since the first replacement preserves uniform counting measure within its row. On each rectangle the resulting value has the empirical distribution of that rectangle, so choosing its majority instead is at least as good in aggregate. Hence at most E=8CG exceptions remain.

**Algorithm.** For each pivot a and leaf i generate T increasing matchings of actual cheap (unit) contacts. Each step maximize cardinality using only previously unseen contacts and excluding ordinary (background cheap) contacts at a pivot position t into a leaf class already having H distinct ordinary contacts seen at t. Use ordinary grid DP and mark chosen contacts. Exceptional cheap contacts have no cap. For a comparison cheap contact call it represented if seen exactly or if ordinary with its class saturated at t. Every unrepresented contact in the comparison alignment was available throughout. They form an increasing matching. Thus the number B of unrepresented optimal cheap contacts summed over directed pairs satisfies

    TB ≤ bHG+2E,   B ≤ .0001 G.

For each pivot draw a matching uniformly from each leaf list independently. Place matched positions in pivot columns and insert all others singly in order in the intervening spaces. This gives a valid alignment. Derandomize by conditional expectations of the number of cheap contacts, enumerating pivots. Each pair's contribution depends on at most two draws. Return the best layout.

**Counting.** Write S for optimum. A pair spends its singleton cost minus one per cheap contact, so S≥G/2. If S≥.5001G even singleton cost suffices. Otherwise consider a random occupied position in the optimum and five other distinct rows sampled uniformly without replacement in order in its column. The probability of a missing cheap edge from the first row to a particular sampled row is

    [G−2(G−S)]/G < .0002.

For two of the five rows, failure includes a gap at the first of the two (probability <.0002). When that row is occupied, the probability mass of failure from it to the second is at most .0002 as well. Indeed for each ordered bad occupied-to-other pair in that column there are at most k−2 choices of original occupied row, canceling the extra sampling denominator. A union bound gives a cheap six-clique with probability ≥.994. On such a clique any two-coloring by ordinary versus exceptional has a monochromatic triangle (three neighbors of one color suffice). Conditional on its unordered vertex set and column the order is uniform. Thus the first three rows give an ordered monochromatic triangle with probability ≥.994/20. Removing triangles with an unrepresented pivot contact costs at most 2B/G in probability. At least .04(k−2)G ordered triangles remain.

**Substitution.** For each retained triangle use the exact leaf position when seen, otherwise all H seen positions in its class at t. In exceptional triangles both positions are exact. In ordinary triangles the leaf pair remains background cheap. Measure loss by the fraction of candidate pairs hitting an expensive exception. Exact-exact loses nothing. For fixed pivot and ordered leaf rows and one specified expensive position pair, mixed exact/diffuse substitutions lose at most 2/H summed over t since each exact comparison endpoint occurs just once. Diffuse/diffuse loses at most T/H² because each position occurs in at most T generated matchings and only once in each. Total loss ≤2E(k−2)(2/H+T/H²) < .001(k−2)G.

Every candidate leaf position has probability at least 1/T and leaf draws are independent. Hence expected cheap unordered leaf contacts after averaging pivots are at least

    .039(k−2)G/(2kT²) ≥ .01G/T².

Each counted contact belongs to a distinct pivot column and unordered leaf pair after dividing out the two orders. The resulting cost ≤(1−.01/T²)G suffices. This proves the claim.

The running time is polynomial for fixed parameters. Representative enumeration takes at most a polynomial of degree depending on b. The list optimizations use increasing grid paths and each conditional expectation sums over at most two list indices per pair. Uniform draws in the proofs describe finite averages only.

## 4. Discussion and limitations

The hardness uses ETH or randomized ETH and a growing polynomial alphabet. Hardness near two under P ≠ NP alone or the Unique Games Conjecture (UGC) remains open here. The proofs are analytical, with finite Python sanity checks, and have not been formalized in a proof assistant. In particular, the exponent loss in the source reduction matters. Here is a direct reason that a polynomial reduction through this same perfect-completeness source would have a surprising consequence.

For the symmetrized constraints, declare self-pairs always accepted. Given a perfect labeling x on k vertices with domain size a, sample s = ceil(log(2ka)/γ) independent uniform vertices for fixed small γ > 0. A vertex-label choice failing against x on more than γk vertices survives the sample with probability at most exp(−γs). A union bound gives a sample eliminating all such choices. Enumerate samples and labels, choose any surviving label per vertex as a left assignment y (skip empty lists), then take independent best responses z on the right. For the good guess at least a 1−γ fraction succeeds because x was an available right assignment. Independently choose y or z at each vertex with equal probability. Symmetry gives expected ordered off-diagonal success at least (1−γ−1/k)/2 measured against k². Conditional expectations suffice. Each success implies the original ordered predicate. This distinguishes perfect from vanishing value in (ka)^O(log(ka)/γ) time, handling bounded k by enumeration. A polynomial NP-hardness reduction through this promise would therefore put NP in quasipolynomial time. This observation supplies no such algorithm for general alignment.

T2 limits guarantees charged to the specified relaxations. It leaves open stronger formulations coupling whole columns. T3(a) gives a quantitative bound even when its improvement vanishes, while (b) requires a positive cost scale. The event criterion can fail for many nearly optimal displaced paths. In (d) aggregate corruption may concentrate arbitrarily but must remain linear in G. None of these results settles the general fixed-alphabet, low-relative-cost case.

## 5. References

* D. Gusfield (1993), Efficient methods for multiple sequence alignment with guaranteed error bounds.
* V. Bafna, E. L. Lawler and P. A. Pevzner (1997), [Approximation algorithms for multiple sequence alignment](https://doi.org/10.1016/S0304-3975(97)00023-6).
* P. Bonizzoni and G. Della Vedova (2001), [The complexity of multiple sequence alignment with SP-score that is a metric](https://doi.org/10.1016/S0304-3975(99)00324-2).
* B. Manthey (2003), [Non-approximability of weighted multiple sequence alignment](https://doi.org/10.1016/S0304-3975(02)00439-5).
* I. Elias (2006), [Settling the intractability of multiple alignment](https://pubmed.ncbi.nlm.nih.gov/17037961/).
* P. Manurangsi and P. Raghavendra (2016), [A Birthday Repetition Theorem and Complexity of Approximating Dense CSPs](https://arxiv.org/abs/1607.02986).
