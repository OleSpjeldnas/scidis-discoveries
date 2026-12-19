# Cost, time and length slack for undirected spanning trees

## Abstract

We prove a cost, stretch and time hardness tradeoff for general undirected spanning trees conditional on the Satisfiability Hypothesis. The proof controls reverse walks in undirected gadgets and bounds the distance to histories that omit paid choices.

## 1. Problem, Prior Work, and Contribution

The optimization problem allows an algorithm to exceed the input length budget while approximating cost against an optimum at the original budget. The hardness region below applies even with fixed stretch constants of arbitrary size. It extends length-exact obstructions to positive stretch in general undirected graphs.

## 2. Setup, Definitions, and Assumptions

All logarithms are base two. Input graphs are connected and simple. Each edge has length one and a positive integer cost. A tree pays each edge once. The radius is the largest tree distance from the prescribed root. The input supplies an integer bound H for which a feasible tree exists.

## 3. Main Results

<a id="t1"></a>


Assume the Satisfiability Hypothesis, meaning that for every constant eta > 0 there is no deterministic 2^O(m^(1-eta))-time algorithm for 3SAT with m clauses after removing unused variables. For all fixed real beta, gamma, tau >= 0 with beta + 2 gamma + tau < 1 there is no deterministic 2^O((log n)^(1+tau))-time algorithm on n-vertex simple connected undirected graphs with unit edge lengths and integer edge costs in [1,n^2+1], a prescribed root and an integer H with a feasible spanning tree of root radius at most H, that always returns a spanning tree of cost at most 2^O((log n)^beta) times the minimum cost at radius H and root radius at most O((log n)^gamma) H.

Radius from a root is the largest root distance. Length is the number of
edges. Cost is the sum of edge costs, paid once each. We write OPT(H) for
the minimum in the statement, and use base-two logarithms. A polynomial
factor in time is harmless. We use the same bit-cost model throughout,
with random access and polynomial overhead for the lengths of addresses
and operands. All exponents and the constants hidden by O are independent
of the instance. In particular there is no restriction on the fixed
constant in the length guarantee.

At polynomial time the theorem excludes all ratios
2^{O((log n)^{1−ε})} at **each fixed length stretch**, for 0 < ε < 1.
It even excludes polylogarithmic cost at stretch O((log n)^{1/2−ε}) for
0 < ε < 1/2. This answers the deterministic general-graph question
described by Hershkowitz, Huang, Jain and Korimilli [1, §§1, 1.3] under
the stated hypothesis. For a diameter budget, feed a proposed algorithm
the bound 2H. A tree of radius H has diameter at most 2H, and radius
from any specified vertex is at most diameter. Thus only a constant
changes. For rooted Steiner tree take all vertices as terminals. If the
output is a subgraph take a shortest-path tree in it. No randomized
hardness is inferred from a deterministic hypothesis.


## 4. Method, Construction, and Evidence

### Proof strategy and parameters


Use two known facts. First, by the near-linear size PCP theorem in the
form of [2, Corollary 5.1], for some constant rational 0 < ρ < 1, under
the stated hypothesis one cannot in deterministic time 2^{O(m^{1−η})}
for any fixed η > 0 distinguish satisfiable 3CNFs with m clauses from
ones for which every assignment violates at least ρm clauses. We may
decrease the gap to make it rational. To match conventions, an algorithm
taking a fixed power saving on the gap problem would also do so on 3SAT,
since after deleting unused variables the number of variables is at
most 3m, and the PCP blowup is polylogarithmic over linear. The version
of SH for unrestricted CNF length used in [2] also follows from the
3SAT size hypothesis here, since 3CNF encodings have length O(m log m).
The second fact is a local encoding from [3], specified below.

The directed decision count of Hajiaghayi and Yun [3, §§8–10] uses the
small image of a false answer at a paid decision. In an undirected
graph a walk can enter that decision for free from below. We retain
recent choices and charge a separate excursion to each bypass that
matters. We use tests of SAT occurrences that tolerate a few erased
stages, even when the set of erasures depends on the walk. Finally we
use distinct histories with repeated labels, adapting the first
mismatch argument of [4]. This step is needed because a spanning tree
must reach even unused decision vertices and all the copies of a
terminal. Bounding root-to-outlet walks in isolation would leave
shortcuts through those vertices unaccounted for.

Write β, γ, τ for beta, gamma, tau. Choose a rational p satisfying

    1/(2−β−2γ) < p < 1/(1+τ).

Take positive rationals u, a, w such that

    u > γp,     a > 1−p+u,     w > βp,     a+w+u < p,     a ≠ w.   (1)

Indeed the limiting sum of the three lower bounds is
1−p+(β+2γ)p < p. We can choose u first, then a and w strictly within
the available slack. Define

    h = ceil(m^a),     s = 2h,     b = r = ceil(m^u),    W = ceil(m^w).

There will be s decisions along a forward route in one gadget. Its
memory length is b. We use r successive gadgets on each route to a
leaf. W is the number of entries in a test. In particular b=o(s),
h=o(m), and W/h tends to zero or infinity at a polynomial rate.
All subsequent bounds are for sufficiently large m. Smaller inputs
can be handled by exhaustive search. Fixed rational powers can be
rounded by integer arithmetic.

### Local choices and tests

Repeat literals as necessary to give each clause three occurrences
(empty clauses can be rejected). Enumerate assignments to variables
with more than 3m/h occurrences. There are at most h such heavy
variables, hence at most 2^h guesses. Fix one guess. Use h stages
partitioning the clauses into bins of size at most ceil(m/h). A
choice at such a stage assigns bits to *occurrences*, respecting the
heavy guess and satisfying each clause of the bin. Use another h
stages partitioning the non-heavy variables. A choice at such a stage
assigns one bit to each variable in its bin. Place each variable in a
currently least loaded bin, measuring load in occurrences. Immediately
before the last insertion into any bin the chosen load is at most 3m/h.
The insertion adds at most that much, so the final load is at most
6m/h. The same bound holds at a clause stage. Each stage has at most
2^{O(m/h)} choices. Empty bins have one choice. If a stage has no
choice, discard the guess.

Each of the 3m indices either is a dummy (heavy variable) or gives one
link, with endpoints at its clause and variable stages. Compare variable
values *before* applying the literal signs. A satisfying assignment
gives a guess and a sequence of choices agreeing on every link. In a
NO instance every sequence for every guess has at least ρm disagreeing
links. Indeed substituting the variable-stage values leaves at least
ρm clauses unsatisfied, and in each such clause some occurrence
must have changed.

A test is an ordered W-tuple of indices, with repetitions permitted.
Retain those tests with at most

    t = ceil(8W/h)

incidences at each stage, counting multiplicity and giving dummies
no incidences. Call the retained set C. Uniform independent draws
from the 3m indices conditioned on retention are uniform on C. If
W/h tends to infinity, each stage has mean at most 2W/h, so the
probability of rejecting a tuple is at most s exp(−Ω(W/h)) = o(1)
by a binomial tail bound. If W/h tends to zero we can insist that
there be no shared stage between different draws. After j draws at
most 2j stages have been used. The probability to conflict on the
next draw is at most 4j/h. The product of 1−4j/h over 0 ≤ j < W
is at least exp(−O(W²/h)) = exp(−o(W)), using 4W/h < 1/2 eventually.
Thus C is nonempty and conditioning inflates expectations of nonnegative
quantities by at most 2^{o(W)} in both cases.

A response supplies one bit per non-dummy draw, with its two endpoints
receiving the same bit. Fix a NO instance, choices at all stages and a
set of at most δs damaged stages, where δ=ρ/1000. Denote the number of
claims disagreeing with the local chosen bits at stage i by e_i, and
the sum of these counts over undamaged stages by e. Put

    x = ρ/100,    λ = ρ/(40 ceil(log(1/x))),    c = ρ/10.

We claim, uniformly in the fixed data, that

    E_{test in C} #{responses with e < λW} ≤ 2^{−cW}.                 (2)

At most 12δm indices have a damaged endpoint and there are at least
(ρ−12δ)m clean disagreeing links. For each test, the sum of x^e over
all responses factors over entries. Its factors are 1+x² on clean
agreeing links, 2x on clean disagreeing links, 1 on dummies and at
most 2 on links with a damaged endpoint. The independent one-entry
mean is at most

    1+x²+4δ−(ρ−12δ)(1−2x)/3 ≤ 1−ρ/5.

For the last inequality divide the excess over one by ρ and use
ρ ≤ 1. Raising to the Wth power gives at most 2^{−ρW/5}. Conditioning
costs at most 2^{o(W)}, and counting the desired responses costs a
factor at most x^{−λW} ≤ 2^{ρW/40}. This proves (2). In particular the
damaged set need not be chosen in advance of the sequence of choices.
It must be fixed before the test is sampled.
### The image test

The precise external encoding fact we use is Hajiaghayi and Yun
[3, Lemma 10.2 and Appendix A]. For M ≥ 4 there is a common alphabet
Z₀ and a common output set X₀ of size F₀ ≥ 2. Each M-bit table y permits
F₀ distinct letters Z₀(y) in Z₀. For each address and proposed bit
there is a public map Z₀ → X₀, independent of y. Restricted to Z₀(y)
its image has size F₀ if correct, F₀/2 otherwise. An idle map is
bijective on every Z₀(y). The bit length of a letter is at most
2^{O(sqrt(log M log log M))}. Enumeration and evaluation take
polynomial time in M per letter. In the cited construction X₀ is a
product of an address space and one bit, so this also gives explicit
enumeration of X₀. No other hardness or encoding claims from [3] are
needed.

Use M=3m and at each stage store the values of the incident links at
their indices, padding all other positions with zero. For a choice v
let its table be y(v). Form a tuple with t slots, each having

    R = ceil(4 min(W,s/λ))

independent copies of a letter. The allowed tuple set Z(v) is
Z₀(y(v))^{tR} in Z = Z₀^{tR}, of cardinality F = F₀^{tR}. The output
space is X = X₀^{tR}, also of size F. For a specified test and response,
use the incident claims in tuple order, one slot per claim, using the
specified map on *all* R copies of the slot. Use idle maps on the
remaining slots. This defines a map P_i from Z to X independently
of the choice at stage i. Consequently

    |P_i(Z(v))| = F 2^{−R e_i}.                                      (3)

In particular a correct response at a stage gives a bijection. If
e ≥ λW, some undamaged i has e_i ≥ max(1,λW/s) and R e_i ≥ 4W.
Moreover tR ≤ 81 W/λ. For W ≥ h use t ≤ 9W/h and R ≤ 9h/λ, and for
W < h use t ≤ 8 and R ≤ 4W. Thus log |Z| and log F are at most
m^{w+o(1)}. The cap at 4W on R matters when W is much smaller than s.

### One undirected gadget

All edges have length one. We temporarily use rational costs including
zero. Create the following vertices and edges, keeping each distinct
state description once. Only forward-realizable states are needed.

* The initial state is the empty S_0. A state in layer S_i records all
  letters z_1,...,z_i and the last min(i,b) choices.
* From each S_{i−1} state, for every choice v at stage i, put a paid
  edge of cost F^{1−i} to a separate decision D_i indexed by that full
  state and v. From this decision put a free edge to each S_i state
  obtained by appending a letter z_i in Z(v) and updating the memory.
  The oldest choice drops out if necessary.
* Run a private free path of length b from each S_s state to a
  collector indexed by the full string z. Only equal strings share
  a collector. From the collector a toll edge of cost F^{−s} goes
  to a single outlet o_z. No copies of the outlet by memory are made.

For each test and each target in X^s, define a group g containing
precisely the outlets o_z for which some response maps z to that
target, coordinate by coordinate via P_i. A group is indexed by its
test and target even when two membership sets happen to coincide.
There are q=|C| F^s groups. The forward length to an outlet, plus
one more edge for entering a child below, is L=2s+b+2.

In YES use the fixed satisfying choices at every reachable forward
state, buying each such decision, its free outputs and all the resulting
tails and tolls. At stage i there are F^{i−1} reached prefixes with
unique memories, giving cost one. The F^s outlet tolls cost one in
total. Every group has a reached member, by the truthful response
and (3). The cost is s+1. If some group is empty during construction,
discard that guess. This cannot discard the satisfying guess.

In NO fix any purchases of cost B within the gadget, granting all free
edges. Let K=floor(δ s b). A group is hit if one of its outlets can
be reached from S_0 in at most K edges. We will prove

    fraction of groups hit ≤ B (2^{−cW}+2^{−3W}).                      (4)

**Last visits.** For each outlet reachable within K fix one witnessing
walk, independently of the random test used later. Stop the walk at its
first arrival there. For each i, consider the last visit to the whole
layer S_{i−1} and the last visit to the whole layer D_i. The former
must be followed immediately by a paid edge into D_i. The latter must
be followed immediately by a free forward crossing to S_i. Indeed
the layers up through the state layers occur in series, with no
edges skipping any. In particular, the last D_i precedes the last S_i.
Write v_i for the choice at the last D_i. The final letter z_i belongs
to Z(v_i), since after this crossing the ith letter cannot change
without returning to D_i. The prefix on the last S_{i−1} equals
z_{<i} for the same reason. The collector forgets only the memory.
The v_i need not together describe the memories seen along the walk.

Mark i damaged if no paid decision for prefix z_{<i} and choice v_i
was purchased, allowing any earlier memory. If damaged, the first D_i
just after the last S_{i−1} and the last D_i have different choices.
In the interval between them S_{i−1} is never visited. The only way
to change the choice at i is to get as far as S_{i+b} when i+b ≤ s,
or as far as a collector otherwise. To verify this, assign the value
at i to each intervening state using its remembered list, and to each
decision using its recorded preceding state or, for D_i, its own
choice. Even D_{i+b} records the preceding choice at i. Along all
edges before the stated boundary these values agree. When i+b>s,
continue the last value along each private tail up to but excluding
the collector. Hence the interval must reach the boundary and has
length at least b. The intervals are disjoint in edges, because
the last D_i precedes the last S_i. At most K/b ≤ δs indices are
damaged.

**Counting targets.** Each reached outlet now has a fixed sequence of
choices and damaged set to which (2) applies. For a uniform test and
uniform independent target, the responses with e < λW at that outlet
give probability at most 2^{−cW}/F^s of a hit, since each response
gives just one target. There are at most BF^s reached outlets by
the tolls. This bounds the first contribution to (4).

For the other responses there is an undamaged i with R e_i ≥ 4W.
Charge the hit to a purchased decision for this prefix and v_i,
which exists by the definition of undamaged. Fix any test. For any
such decision and response, the earlier targets are fixed by the
stored letter prefix, whether or not the earlier choices were damaged.
The ith target has at most F 2^{−4W} possible values by (3) whenever
this charge applies. Allow all F^{s−i} later targets. There are at
most 2^W responses. Dividing by F^s gives a fraction at most

    2^W F 2^{−4W} F^{s−i}/F^s = 2^{−3W} F^{1−i}

per decision, including every walk that might be charged to it.
Summing over purchased decisions gives the second contribution to
(4). There is no factor counting walks or damaged sets.
### Repeated groups and spanning trees

A history at depth j is a sequence of j pairs (z,g) such that o_z
belongs to g. Its label is the word of groups obtained by forgetting
the z's. Histories with the same label remain distinct. Start with
the empty history as root. At every history of depth j<r attach a
private copy of the gadget, identifying its start with the history.
Scale all costs in the copy by q^{−j}. From each outlet add a free
edge to the fresh child history for each incident group. Histories of
depth r are single vertices. Assign every history and all vertices of
its outgoing gadget to the class indexed by its label. In particular
a child belongs to its own class. To each class add a hub with separate
free arms of length A=rL to every member. Set H=3A.

This is a simple undirected graph. Distinct choices use different
decision vertices, and distinct letters from any one decision lead
to distinct states. Tails have private interiors, and even when b=1
each start has one collector. Each child has only one parent link.
All arms have private interiors and distinct ends within their class.
Every history is forward reachable in the full graph since all its
outlets occur in the construction. All other vertices are connected
by the gadget edges or arms. Each history is within A forward steps
of the root. All vertices and arm interiors are within H via a history
of their class. Thus all non-discarded guesses, including on NO inputs,
give feasible instances.

In YES select one representative history per label recursively.
Start with the root. At each representative buy the satisfying
solution in its gadget and use one reached member per group to
select the child representatives. All representatives are within A
and every class is spanned within 2A additional steps via its hub.
At depth j<r there are q^j representatives, so the total cost is at
most r(s+1). Taking a shortest-path tree preserves the radius bound
and cannot increase cost.

In NO take arbitrary purchases of total cost B' and grant all free
edges. For each nonterminal label p' project the union of purchases
from all its copies to one inner gadget, with original unscaled cost
B_{p'}. The projection may introduce extra paths. The cost satisfies

    sum_{j<r} q^{−j} sum_{|p'|=j} B_{p'} ≤ B'.                         (5)

Fix any target word of r groups. A position is a miss if the projected
gadget at the corresponding prefix does not hit the next group in
the sense of (4). Set T=min(A,K). We claim **every path** from the
root to a history of the target label has length at least T times the
number of misses.

Give each history matching a target prefix the base value T times
the number of previous misses, including the position just completed.
At such a history, if the next position is a miss, assign each vertex
of its outgoing gadget the base plus the distance from the start in
the projected purchases truncated at T, using T for infinite distance.
Otherwise give the whole gadget the base. For a child continuing the
match, the parent outlet has exactly the child's base. On a miss this
uses that every outlet belonging to that group has projected distance
greater than K. For a child first breaking the match freeze its parent
outlet's value throughout the child and its entire descendant subtree,
including all owned gadgets.

All purchased non-arm edges now change value by at most one, by
truncated distance in the projection or by equality. At any matching
label the class range is at most T. At a mismatching label all
histories have the same first mismatch index, hence inherit values
from a common interval of width T above the same base. Give the hub
the minimum of its class and interpolate along each arm. The arm
length A is at least T. Every purchased edge changes value by at
most one, which proves the path claim by telescoping. In particular
undirected returns, mixed use of several copies, and visits to
unused terminals cannot evade the bound.

If the returned radius is at most rT/4 then each target word has at
least 3r/4 hits. Every word has a history since all groups are nonempty.
For a uniform word its next letter at each prefix is uniform. By (4)
and (5) the expected number of hits is at most

    (2^{−cW} + 2^{−3W}) sum_{j<r} q^{−j} sum_{|p'|=j} B_{p'}
    ≤ (2^{−cW} + 2^{−3W}) B'.

This is o(1) when

    B' ≤ r(s+1) 2^{floor(cW/2)},                                        (6)

contradicting 3r/4. This establishes the soundness gap.

### Size, costs and time

One gadget has log size O(bm/h + s log |Z| + log m), counting both
vertices and edges. Indeed each state uses at most s letters and b
choices and a decision adds at most one more choice. Enumerate by
forward extensions, merging identical state descriptions after each
layer, retaining all incident edges. Each history has at most q |Z|^s
children. **The memory factor does not enter this branching bound**,
because all last states with the same z share one outlet. Moreover
log q ≤ W log(3m) + s log F. Filtering all candidate tuples, enumerating
targets and responses and evaluating the maps is sufficient to build
the incidence table. The polynomial per-letter time from [3] and the
lengths of the arms add at most polynomial factors in m per relevant
object. Even taking polynomial overhead in the total enumeration,
the logarithm of construction time and log n are at most

    O(bm/h + r(s log |Z| + log q) + log m)
       = O(m^{1+u−a} + m^{a+w+u+o(1)}) = O(m^p)                       (7)

by (1). The extra 2^W responses per test are absorbed in this estimate.

Let J=q^{r−1} F^s. Multiplication by J clears all denominators and
J ≤ q^r ≤ n since there is a distinct leaf history for every group
word. A rational edge cost d in [0,1] becomes the positive integer

    d' = n J d + 1 ≤ n²+1.

A tree always pays exactly n−1 extra. Its original cost can be
recovered exactly. This change has no effect on paths or on (7).

Suppose the claimed algorithm exists. Run it on each non-discarded
guess and verify the returned tree, accepting if its radius is at
most rT/4 and its original cost satisfies (6). NO cannot pass. On the
satisfying guess, OPT in the new units is at most nJr(s+1)+n−1.
Thus the original cost of the output is at most

    2^{O(m^{βp})} (r(s+1)+1),

which satisfies (6) for large m by w>βp. Since b=o(s) and r=b,
T/L=min(r,K/L)=Ω(m^u). Hence O((log n)^γ)H = O(m^{γp}) 3rL is at
most rT/4 for large m by u>γp. This proves completeness. Including
all 2^h guesses, with a<p, the total deterministic time is at most
2^{O(m^{p(1+τ)})}. The exponent p(1+τ) is strictly less than one,
contradicting gap hardness. This proves the theorem.


## 5. Limitations and Open Questions

The theorem is conditional on the Satisfiability Hypothesis and imports a near-linear gap reduction and a local image encoding. It covers deterministic algorithms on general undirected graphs. The boundary β+τ=1 and the region between β+2γ=1 and β+γ=1 for polynomial time remain open. A small finite enumeration tested examples during development. The asymptotic result uses the analytical argument.

## 6. Provenance, Verification Summary, and References

The reduction was internally reviewed. The package verifier identifies the analytical proof for manual review.

### References


The finite enumeration accompanying this proof tests the walk and
projection arguments on small instances. None of the asymptotic
inequalities is inferred from the enumeration. This proof leaves open
the region between β+2γ=1 and β+γ=1 for polynomial time with growing
stretch. The general-graph randomized upper bound [5, Theorem 1.1]
achieves cost O(n^ε/ε) with diameter stretch O(1/ε), outside the
excluded region. At γ=0 the forbidden exponents agree with those in
the directed cost–time tradeoff of [3]. We do not assert the boundary
case β+τ=1.

1. Hershkowitz, Huang, Jain and Korimilli, [A Little Length Slack Goes
   a Long Way in Planar Length-Constrained Network Design](https://arxiv.org/abs/2611.17201v1).
   See also Hershkowitz and Huang, [Planar Length-Constrained Minimum
   Spanning Trees](https://arxiv.org/abs/2510.09002v3), Theorem 1.2.
2. MIT Hardness Group et al., [ETH is Dead, Long Live SH](https://arxiv.org/abs/2611.02650v2).
3. Hajiaghayi and Yun, [Tight Approximation Bounds for Group Steiner Tree
   and Directed Steiner Tree](https://arxiv.org/abs/2612.22610v2).
4. [Unbounded broadcast completion-time gap](../broadcast-completion-time-coding-gap-unbounded/paper.md).
   The construction here uses separate histories and the first mismatch
   principle. All properties needed from that idea are proved above.
5. Hershkowitz and Huang, [Simple Length-Constrained Minimum Spanning
   Trees](https://arxiv.org/abs/2410.08170v2).
