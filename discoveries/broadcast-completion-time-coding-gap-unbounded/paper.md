# An unbounded completion-time coding gap for undirected broadcast

## Abstract

A family of simple undirected graphs has an unbounded broadcast completion-time ratio between fixed-index routing and network coding. The proof uses temporal multicast flow and a potential certificate for routing. The construction grows rapidly in the gap parameter.

## 1. Problem, Prior Work, and Contribution

Emdin, Guerraoui and Paramonov established a logarithmic upper bound and asked whether the gap was bounded by an absolute constant. The explicit family below rules out such a constant.

## 2. Setup, Definitions, and Assumptions

The topology is known and the protocol is deterministic. Each undirected edge carries one B-bit symbol per direction each synchronous round. Routing specifies a fixed packet index and transmits that packet if it was available before the round, or a dummy otherwise. All vertices must recover the entire ordered input for every input value. CODE and ROUTE denote the respective optimal completion times, and τ denotes the first deadline at which every sink has temporal min-cut at least the number of packets. Interpret packet bits as symbols of the finite field of size 2ᴮ.

## 3. Main Results

<a id="t1"></a>

**T1.** For each integer h ≥ 1, an explicit connected simple undirected graph on n vertices has a broadcast instance with coding completion time at most 14h and fixed-index routing completion time at least 2h² for every packet width B ≥ ⌈log₂ n⌉. Thus the ratio is at least h/7.

## 4. Method, Construction, and Evidence

### 4.1 Construction

Write [b] = {1,...,b}. Start with P₀ = T₀ = 1. For i = 1,...,h set

    tᵢ = 4 h² Pᵢ₋₁,      Uᵢ = [2tᵢ],      Sᵢ = {A ⊆ Uᵢ : |A| = tᵢ},
    Pᵢ = Pᵢ₋₁ |Sᵢ|,      Tᵢ = Tᵢ₋₁ tᵢ.

Put M = Tₕ and k = ML. All numbers are finite. The size grows very
rapidly. We require no efficiency in h.

Build an undirected template with positive integer multiplicities on its
links. A **state** at depth j, 0 ≤ j ≤ h, is a history

    ((a₁,A₁),...,(aⱼ,Aⱼ)),     Aᵢ ∈ Sᵢ,   aᵢ ∈ Aᵢ.

Its label is the word (A₁,...,Aⱼ). There are Pⱼ labels and Tⱼ states per
label. The empty state is the root. From each state x at depth i−1 < h,

* for each a ∈ Uᵢ create a separate option vertex (x,a), joined to x
  by a **choice link** at level i of multiplicity M/Tᵢ, indexed by a,
* join (x,a) to each child state obtained by appending (a,A) to x,
  for A ∈ Sᵢ containing a, by a link of multiplicity M.

For each label p form a group consisting of all states of label p and
all options directly descending from those states. This partitions states
and options. Give each group its own new hub. Join each member to that
hub by a private arm of L links of multiplicity M, with fresh internal
vertices. There are no further template links. In particular no arm
directly connects different labels.

Turn the template into a **simple graph**. Replace a template vertex v
by a clique of size M+1 plus the sum of multiplicities incident to v.
Give each incident link copy its own distinct vertex (port) in the clique.
Realize each copy as one edge between its two ports. Choose s to be a
non-port of the root clique. Let n count all vertices, including all
ports and all vertices of cliques along arms. This construction is
connected, has no loops or parallel edges, and uses only unit-time,
unit-capacity physical edges. Any fixed order can be used to assign ports.

### 4.2 Coding upper bound

We give paths for **one target at a time**. For each label p = (A₁,...,Aⱼ)
route M path copies down the history tree from the empty state, taking
every compatible index sequence equally often, M/Tⱼ times each. For
j = 0 use M empty paths. At level i ≤ j any particular prefix through
its choice link has M/Tᵢ copies, since all remaining indices are free
within their prescribed sets. Child links also suffice. These paths
end somewhere in the specified group after 2j hops.

For any template target in this group or on its arms (including its
hub), extend each path inside the star of arms to that target. This adds
at most 2L hops. Tree links and arm links are disjoint, and no arm link
needs more than M copies. Each resulting path is simple as the history
prefix visits the target group only at its endpoint (options on that
prefix belong to earlier groups). Thus every template target has M
paths of length ≤ 2h + 2L = 3L respecting the multiplicities.

For a physical target outside the root clique assign distinct link copies
to these M paths on each link. Connect consecutive ports inside each
clique by one edge. Start from s and finish at the target by using at
most one extra edge in each endpoint clique. If the arrival port is the
target, omit the last hop. Paths have distinct ports on each link and
across links at a vertex. Hence their internal clique edges are disjoint
as well, including the final edges from distinct arrival ports to the
common target. For a target in the root clique other than s use a direct
edge and M−1 two-edge paths via different helpers. Thus every non-source
vertex separately has M edge-disjoint paths of length ≤ 6L+1.

Pipeline L distinct packets per path, launching in rounds 1 through L.
The last arrival is by round 7L. This witnesses temporal flow k to each
sink separately. In the time expansion, storage of k symbols per vertex
suffices and each transmission arc has capacity one. By Theorems 1 and 4
of the cited paper (in particular §6.2), the first deadline with all
these per-sink min-cuts ≥ k equals CODE. Indeed the multicast code on the
acyclic expansion has n−1 receivers and field size 2ᴮ ≥ n. This is where
we use coding to obtain **simultaneous** delivery. No disjointness across
different targets is assumed.

### 4.3 One packet with few choices

Suppose a correct routing schedule takes R < hL rounds. At level i
there are exactly

    Pᵢ₋₁ Tᵢ₋₁ · 2tᵢ · M/Tᵢ = 2Pᵢ₋₁ M

physical edges realizing choice links. For each packet b let Xᵢ(b)
count the distinct indices a ∈ Uᵢ on whose choice edges the schedule
specifies b in either direction, anywhere at level i during those R
rounds. Even counting dummy attempts, summing Xᵢ over b costs at most
4RPᵢ₋₁M by full duplex capacity. Therefore

    (1/k) ∑_b ∑_{i=1}^h Xᵢ(b)/tᵢ
      ≤ ∑_{i=1}^h 4RPᵢ₋₁M / (ML · 4h²Pᵢ₋₁) = R/(hL) < 1.

Fix a packet b with inner sum below one. At every i it uses fewer
than tᵢ indices. Choose Aᵢ* ∈ Sᵢ avoiding all of them. The target label
p* = (A₁*,...,Aₕ*) exists because every set extension is present.
Delete from the template all choice links indexed by a ∈ Aᵢ* at their
respective levels. No transmission of b uses any deleted copy.

### 4.4 A distance certificate against arbitrary detours

Give each state of depth j the following integer potential.

* If its label agrees with p* through j, use j.
* Otherwise let u be the first mismatch. Use u−1 plus the indicator
  that aᵤ ∈ Aᵤ*.

An option (x,a) has its parent's potential, plus one precisely if the
parent label is a prefix of p* and a belongs to the next target set.

Every **remaining** choice link preserves potential because all possible
increments were deleted. Every option-to-child link preserves it too.
An existing mismatch persists. With an agreeing parent, a matching next
set forces membership of a, and a mismatching next set gives exactly the
indicator in the option rule.

In a group with a mismatching label, the first mismatch is fixed and
all potentials are in {u−1,u}. With an agreeing label of length j they
are in {j,j+1}. Give its hub the group's minimum potential and interpolate
linearly along each arm. The absolute change on any remaining template
link is now at most 1/L. Assign every vertex in a physical clique its
template potential. The same bound holds on every physical edge available
to b, in **both** directions, including zero change inside cliques.

The source has potential zero. Every vertex of the clique of any state
of label p* has potential h. Receiving b there requires at least hL
rounds, by following transmissions back to s or by induction on rounds.
Replication and waiting cannot accelerate potential change. In a fixed
index scheme, availability of an index is independent of input values.
If that index never arrives, changing just that input packet cannot
change the target's transcript, so correct output for every input is
impossible. This contradicts R < hL and proves the theorem.

## 5. Limitations and Open Questions

The construction grows roughly as a tower in h, so the ratio demonstrated here grows roughly as an iterated logarithm of graph size. The actual worst-case growth between this separation and the known logarithmic upper bound remains open. The lower bound concerns fixed-index, value-oblivious routing. The stated constants assume full-duplex edges. The analytical proof has internal review and has no machine-checked certificate. The coding-time characterization uses the cited temporal-cut theorems. The upper bound alone follows by applying multicast coding to the constructed time expansion.

## 6. Provenance, Verification Summary, and References

The construction and both bounds were internally reviewed. The package verifier identifies T1 for manual proof review. The underlying finite development checks included the true construction only for h = 1 and cannot establish the asymptotic separation.

### References

- Emdin, Guerraoui and Paramonov. [Broadcast completion-time model and coding characterization](https://arxiv.org/abs/2611.37489), §2, Theorems 1, 3 and 4 and §6.2.
