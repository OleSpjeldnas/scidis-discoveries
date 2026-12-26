# Linear Effective Distance for Union-Find on a Rotated Surface Code Memory Circuit

## Abstract

A logical failure of synchronous Union-Find forces a connected crossing in which at least one seventh of the edges are errors. For a rotated surface code memory circuit, at most two of these edges can arise from one faulty location. Counting crossings gives a uniform exponent $\lceil d/14\rceil$ under local stochastic Pauli noise. The formal result concerns a specific gate schedule. A final readout example establishes the optimal order of the exponent analytically.

## 1. Problem, Prior Work, and Contribution

A guarantee for a fixed total number of faults becomes difficult to use as the circuit grows. At fixed noise strength, many faults may occur far from any logical failure. The question is whether a failure requires a sufficiently dense collection of faults whose possible placements can be counted economically.

Yoshida, Lake and Yamasaki [1, Theorem 3] obtained a Union-Find threshold with exponent $\Omega(d^{\eta/\log\log d})$ for some $\eta>0$. Their Theorem 11 constructs a greedy decoder failure using $O(d^{\log_3 2})$ locations. Here the key step is to account for growth at the vertices where it occurred. This produces a linear exponent for the circuit below. The distinction between schedules matters for both comparisons.

## 2. Setup, Definitions, and Assumptions

Use the $[[d^2,1,d]]$ rotated code for odd $d\ge3$. Prepare logical zero and perform $d$ rounds of ancilla reset, four CNOT layers and measurement, followed by final data readout in the Z basis. In the coordinates of s1ZNb and s1XNb the corner orders are respectively LT, RT, LB, RB and LT, LB, RT, RB (left/right and top/bottom). Data control Z checks and X ancillas control data. Omit missing neighbors. The Pauli frame tracks the bit flips relevant to Z comparisons and logical readout, including the X component of Y. Detector bits compare successive checks with the known initial value and the checks reconstructed from final data.

Let $F$ be the random set of faulty reset, gate, measurement and idle locations, including data idles during ancilla reset and measurement. For every set $S$ require $\Pr(S\subseteq F)\le p^{|S|}$. The distribution on Pauli assignments is arbitrary subject to this condition. A two-qubit gate counts once.

On the detector graph a chain has syndrome given by incident parity off the boundaries. Its logical bit is its left boundary parity. The Delfosse–Nickerson decoder starts with isolated vertices. At each synchronous step every odd component touching neither boundary grows by one half-edge across each outgoing edge. Full edges merge components. Retain a spanning forest, then peel leaves toward a boundary root when available, using a fixed index order. Write $p_L$ for the probability that the correction parity disagrees with the raw logical bit.

The split graph keeps individual boundary vertices. The merged graph identifies each side separately and collapses parallel boundary edges. For transfer to another finite graph require disjoint sides and an injection on interior detectors into its interior. Each physical location and binary fault port must map to an optional edge reproducing both the embedded single-port syndrome (zero elsewhere) and left parity, with absence representing zero. Every edge must be realized. These conditions concern the same physical simulator throughout.

## 3. Main Results

<a id="t1"></a>
### T1. Uniform failure bound

For either concrete graph, and for every other graph meeting Section 2's transfer conditions, set
$$
p_0=(2^{140}1728^{14})^{-1}=2^{-224}3^{-42}.
$$
For every allowed distance and distribution with $0\le p<p_0$,
$$
p_L\le(p/p_0)^{\lceil d/14\rceil},
\qquad p_L^{14}\le(p/p_0)^d.
$$

<a id="c1"></a>
### C1. Order of the exponent

For every $0<p<p_0$ the split graph admits an allowed law with $p_L=p^d$. Thus a uniform bound with fixed base strictly between zero and one cannot have a superlinear exponent.

## 4. Method, Construction, and Evidence

### From physical faults to a crossing

Propagate each bit-flip port separately. A CNOT adds the control bit to the target modulo two, reset clears the frame and readout records it. Thus superposition gives the symmetric difference $N$ of port edges, including cancellations. A data flip affects each neighboring check at its next interaction or at final reconstruction. The two affected comparisons can lie on the same or successive slices. A check readout flip changes two successive comparisons. An X ancilla flip propagates to the remaining targets. A full check support cancels, three targets reduce to the complementary one, and two consecutive remaining targets cancel their shared check, leaving a hook. Missing checks terminate signatures at the boundary. Tracking the left parity in the same calculation gives the raw logical bit.

The split graph has six edge types, each with at most one predecessor and successor per vertex, so $\Delta\le12$. Each step changes horizontal coordinate by at most one, giving crossing distance at least $d$. There are $(d+1)^2/2\le d^2$ left roots. Each location supplies at most $K=2$ ports. Inverting the port table gives at most $M=6$ locations per edge (see the inverse lists preceding s1PhysCircuitMap). A temporal edge can receive contributions from reset, measurement and four gate or idle slots.

An odd boundary-free component has a crossing error edge by parity. Hence growth progresses until all components are valid, since total stored growth is bounded by twice the edge count. Peeling satisfies each removed vertex and leaves even residual parity at any interior root. Consequently the residual chain is even in the interior. On failure it is odd in aggregate on the left, so some component reaches both sides by handshaking. Contract final clusters and take a simple crossing route. Between clusters its edges must belong to $N$, since corrections lie in the forest.

### Paying for paths through clusters

Let $H_t(U)$ count, before step $t$, active endpoints in $U$ of error edges crossing between distinct components at each step. This sum adds exactly on disjoint vertex sets. An edge earns at most three units in total, since its counter saturates at two and the last update can overshoot by one. Write $J$ for the number of selected nonerror edges.

Use simultaneous induction on time with the following assertions.

1. In a boundary-free cluster at time $t$, if the complement of a nonempty anchor set has odd syndrome, one can add vertices and edges, each new component attached to an anchor, with $J\le2H_t$ on the new vertices.
2. In an active cluster at time $t$, any prescribed vertex belongs to a connected subgraph there with surplus $2H_{t+1}-J\ge t+2$.

Here are the accounting details. To earn credit in a touched active cluster, extend the occupied set along internal error edges for free. If no error leaves the occupied set, it is even, so assertion 1 enlarges it at no net cost. Repeating must expose an outgoing error at an occupied vertex. This earns at least one fresh unit. Process steps chronologically so earlier credit on newly added vertices has never been spent.

For a path of $m$ full forest edges, each earlier cluster intersects it in an interval by uniqueness of tree paths. Each active interval can therefore supply at most two increments per step. If $A$ eligible active intervals are counted across steps and $b$ increments are excluded, then $2m\le2A+b$. Starting with the eligible path vertices, the preceding enlargement spends at most $2H-2A$ on added nonerror edges. Including the path costs at most $2H+b/2$.

For assertion 1, follow the union of predecessor clusters meeting the anchors. Its complement inside the final cluster goes from odd to empty. At a change to even at step $s$ (from time $s-1$ to $s$), an odd predecessor joins. Choose a closest such predecessor and connect it to the previously reached union. Continue toward an anchor by shortest paths to successively earlier reached sets, stopping each segment on first contact. Thus at any earlier time only the endpoint cluster along the path can already meet the anchors. Reserve the first edge leaving the odd predecessor and exclude that endpoint cluster from the accounting. This loses at most one increment per step. The remaining swept vertices avoid both anchors and the reserved predecessor. Assertion 2 at $s-1$ supplies surplus $s+1$, enough for $1+s/2$. This proves the extension bound.

For assertion 2 let $s$ start the final uninterrupted active interval of the specified vertex. If $s=0$, the singleton earns two surplus units per step. Otherwise the old even cluster acquired an odd predecessor. Connect a closest such predecessor to the old cluster and follow its tree to the vertex. Reserve the first edge again. This time all remaining intervals count, so the earlier surplus $s+1$ leaves at least $s$ after joining. Covering steps $s$ through $t$ gives $s+2(t-s+1)\ge t+2$. Only assertion 1 at the current time and earlier instances of assertion 2 were needed. At time zero the first assertion is vacuous.

Apply the path estimate without exclusions inside each cluster of the contracted route. The vertex sets are disjoint and joining error edges cost nothing. Hence $J\le2H_T$ at termination. Include all incident error edges of this witness. If their number is $r$, then $J\le6r$, giving a connected crossing of size $d\le L\le7r$.

### Counting and boundary transfer

Doubling every edge gives an Euler walk encoding the rooted set in $2L$ steps. There are at most $\Delta^{2L}$ such walks and $2^L$ choices of marked error subset. Assign one faulty preimage per marked edge in at most $M^r$ ways. Each assignment needs at least $\lceil r/K\rceil$ distinct locations. Local stochasticity therefore bounds the contribution per root and size by $1728^L p^{\lceil L/14\rceil}$.

Group lengths by $q=\lceil L/14\rceil$ starting at $q_0=\lceil d/14\rceil$. Each block contributes at most $14d^2(1728^{14}p)^q$. The ratio is below $2^{-140}$, so summation gives at most
$$
28d^2 2^{-140q_0}(p/p_0)^{q_0}.
$$
The prefactor is at most one since $28d^2\le2^{10+2d}\le2^{140q_0}$. This includes zero noise. Raising to power fourteen gives the other inequality.

For compatible graphs, paired edges have the same interior endpoints and boundary side as determined by their port signatures. Before boundary contact the same interior connections determine activity. After contact the component stays inactive regardless of other identifications on that boundary. Induction therefore preserves corresponding counters, including duplicate edges. Lift each selected correction edge with an interior endpoint to a corresponding full split edge and combine modulo two. Fully boundary-supported signatures contribute no logical bit by port realization and split distance. The lifted correction preserves syndrome and left parity, so on failure its sum with the physical split error chain supplies the crossing by the same handshaking argument. This uses the split graph for counting even when merged degrees grow with distance.

### Proof of C1

Flip precisely the final readouts at $(i,0)$ for $0\le i<d$. Their edges trace the final-slice path $y=x\bmod 2$ from left to right. Every interior incidence cancels and left parity is odd. Empty syndrome gives empty correction. Assign this pattern probability $p^d$ and the clean run the rest. Each nonempty subset of the row has probability $p^d\le p^{|S|}$ of simultaneous faults, and all other nonempty sets have probability zero. At fixed positive $p$, taking logarithms rules out any uniform superlinear exponent.

## 5. Limitations and Open Questions

The encoded McEwen–Bacon–Gidney-style schedule differs from [1, Supplementary S1]. At distance three, s1DataZNb sends the central data site to bulk Z ancilla $(2,2)$ in the first layer, unlike the literal placement in S1. Location-based faults make schedule transfer substantive. Neither literal S1 nor a strict greedy separation follows. Another circuit must supply degree, both multiplicities, root count, distance, fault containment, local stochasticity and the failure-to-walk reduction.

Only Z memory is formalized. The sufficient constant gives no practical threshold estimate. The earlier proof narrative used stale line references, identified the schedules, inferred a greedy separation and overstated counter invariance as identical interior merges. Here the declarations govern scope. No separate automated nonvacuity witness was configured. C1 records a manual check from internal review. The forward-citation search was capped, so priority remains open.

## 6. Provenance, Verification Summary, and References

The supplied Lean development and two internal automated reviews informed this exposition. The public module adjusts local names and schedule comments. UFEffectiveDistance.main_theorem works over a finite probability model parameterized by an ordered field. Its kernel check uses only standard Lean axioms. C1 is an independent pencil-and-paper argument. See [verification instructions](verification/README.md).

### References

[1] Satoshi Yoshida, Ethan Lake and Hayata Yamasaki. [Proof of a finite threshold for the union-find decoder](https://arxiv.org/pdf/2602.20238), arXiv:2602.20238. Definition 2, Theorems 3 and 11, Supplementary S1, equations (S2) and (S5)–(S10).
