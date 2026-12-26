# Linear effective distance for hypergraph Union-Find across transversal CNOT layers

## Abstract

At fixed depth, arbitrary pairings of surface-code blocks can destroy spatial locality while preserving bounded detector incidence. We prove a per-output failure bound with exponent $\lceil d/2175\rceil$ for exact-validity hypergraph Union-Find (HUF) in the Z sector. A connected witness links decoder growth to physical faults. A separate schedule comparison transfers the bound to the S1 equations of Yoshida, Lake and Yamasaki with one target index corrected.

## 1. Problem, Prior Work, and Contribution

Yoshida, Lake and Yamasaki [1] prove a surface-code Union-Find threshold under circuit-level local stochastic noise. Their Discussion identifies a difficulty for hypergraph decoding across long-range transversal gates. The detector geometry can lose the spacetime locality used in their argument. Here we extend the charging and Peierls argument for single-block graph Union-Find to hyperedges. Counting through detector incidence removes the need to bound the volume of a spatial ball. We restrict the question to one logical Z observable at fixed depth.

## 2. Setup, Definitions, and Assumptions

Fix integers $D,r\ge1$. Prepare $m\ge2$ rotated $[[d^2,1,d]]$ blocks in logical zero, with odd $d\ge3$. Each of $D$ layers applies any directed matching of transversal CNOTs, followed by $r$ extraction rounds. Read all data in Z. In S1 [1], equations (S2)–(S10), we read the Z-type target in (S6)–(S9) as $r_{f_Z}$. The printed $r_{f_X}$ has no bound X face in that clause.

Work in the binary X frame of Pauli noise. For every set $S$ of physical locations the random faulty set $F$ satisfies
$$\Pr[S\subseteq F]\le p^{|S|}.$$
Locations cover preparation, resets, gates, measurements and unoccupied qubit steps. The law has finite support. A detector compares a Z check with its predicted value from the preceding round, incorporating control checks into target predictions across CNOTs, with initial and final comparisons against preparation and data readout.

Each detectable single-location mechanism gives a hyperedge on its flipped detectors. A singleton also includes that detector's private virtual vertex. Three- and four-detector events can occur. The encoded graph indexes mechanisms. The S1 formulation allows any bijective vertex labelling and any multiplicity covering every distinct detectable support, with each edge labelled by a realizing mechanism.

Start counters at zero. Clusters are components of edges at two. A cluster is valid when its syndrome on real vertices lies in the binary span of incidence columns of all contained edges. Each synchronous step adds to each counter the number of distinct invalid clusters it crosses, capped at two. Once all clusters are valid, choose any local solutions. Failure means that the observed logical bit differs from the parity predicted by the selected mechanisms.

## 3. Main Results

<a id="t1"></a>
### T1. Encoded schedule

For each $D,r$ there exist $p_0>0$ and a positive integer $C$ such that for every allowed size, matching sequence, noise law with $0\le p<p_0$, block $j$ and local solution choice,
$$\Pr[\text{failure on }Z_{L,j}]\le(p/p_0)^{\lceil d/C\rceil}.$$

<a id="t2"></a>
### T2. Schedule agreement

For every odd $d\ge3$ the corrected S1 equations and the encoded schedule give identical faces, gates at each CNOT step and idle data sites.

<a id="t3"></a>
### T3. Printed target

For every $d\ge3$, every map from Z faces to X faces used to supply the printed target produces two distinct gates sharing a qubit in each of the four steps.

<a id="t4"></a>
### T4. Corrected S1 schedule

T1 holds with the same witnesses for the corrected circuit, uniformly over the indexings of Section 2 and every HUF output on the support of the noise law.

<a id="c1"></a>
### C1. Extracted constants

Put $A=10\cdot2^D(Dr+1)$ and $B=2(5184\cdot36)^2$. The proofs use
$$ C=2175,\qquad p_0=(870 A\,2^{1740}B^{435})^{-1}.$$
The exported theorems quantify existentially over these constants.

## 4. Method, Construction, and Evidence

### Schedule and transfer

In doubled coordinates add each step's diagonal displacement to its face center. For X faces the corners in order are upper left, lower left, upper right, lower right. For Z faces interchange the middle two. Requiring the resulting coordinates to lie in the data square selects precisely the active boundary faces in the equations. The same test gives the encoded neighbor in each case. Taking the complement of the union of the two data supports gives the idle sites. For the printed interpretation, an active X target already participates as a control. Avoiding this forces all active Z faces into inactive X faces. Even the bulk Z faces outnumber the available inactive boundary X faces, so two distinct data controls share a target.

Matching occupied sites step by step maps relevant faults to the encoded locations. Pulling back a set of distinct relevant locations gives the same number of distinct locations, preserving the stochastic bound. Propagating the binary frame by XOR gives identical detectors and logical bits. Random initial X-ancilla Z values contribute check supports with zero detector and logical parity. Parallel copies cross exactly the same clusters and generate the same binary span. Induction thus preserves counters and clusters. Combining selected copies by parity on corresponding base mechanisms preserves the correction's syndrome and logical effect. Applying T1 to this output proves T4.

### From failure to a long connection

Let $N$ encode actual errors and $M$ the correction. In $N\mathbin{\triangle}M$ the syndrome vanishes componentwise since different components share no detector. Failure selects a component with odd logical parity. XOR adjacent column readouts. Interior data cancel in the intervening strip of Z checks. Summing detector differences over time cancels intermediate checks when the output block is followed backwards through the matching, adding the control whenever the target contributes. Thus adjacent columns agree on this component and every column flips.

A single mechanism affects a local box of at most three by three faces in at most two blocks and two detector times. Hence edge size is at most $w=36$ and doubled horizontal span at most four. Reversing this enumeration gives at most $2\cdot2\cdot3\cdot3\cdot41\cdot3\le5184$ incident mechanisms per vertex. The first and last column pairs force contacts at doubled coordinates at most three and at least $2d-5$. Rounding the span divided by four upwards gives at least $h=(d-3)/2$ edges for odd $d\ge5$. At three use two distinct endpoints of one edge and set $h=1$. In both cases $d\le5h$. The starting strip has at most $2d(Dr+1)2^D$ possible anchors since the backward block set at most doubles per layer.

### Charging the connection

An invalid cluster admits a binary linear functional annihilating the contained columns and pairing oddly with the syndrome. Extend a basis of their span by the syndrome to construct it. Since the syndrome is the sum of error columns, an error must exit the cluster. Its counter can still increase. The sum of counters bounds growth by $2|E|$ rounds.

The charging induction counts incidences of exiting errors during growth. A crossing can contribute for at most two rounds before saturation, with at most $w$ endpoints per error. To connect two terminals inside a final cluster, minimize the path by edge birth times so that its visits to each earlier cluster are contiguous. Otherwise replacing the excursion by an earlier internal path improves the ordering. Sweep the path through the rounds, counting a crossed active cluster once per visit. At an active terminal attach a connected set reaching the odd syndrome remaining outside the part already covered. Orthogonality restricts to earlier contained columns, so the same argument applies recursively to the earlier clusters. The simultaneous induction in `HUFCharging.lean` tracks both the cost of this attachment and the reserve for an active terminal at round $t$, namely $t+2$ in addition to its nonerror edge count. This permits charging at most twice the accumulated incidence credit for a two-terminal connection.

Take a shortest chain of final clusters joined by actual errors. Its clusters are distinct, so their internal charges add without overlap. Include the errors supplying credit and the joining errors. For the resulting connected witness of length $L$ containing $q$ actual errors this gives $L-q\le 2(2wq)$, hence $h\le L\le145q$.

### Counting and extracting C1

A rooted traversal of a doubled spanning tree on the connected edge set takes at most $2L$ edge transitions, each specified through an incident vertex and an incident edge. Including the initial choice gives at most $(5184w)^{2L}$ possibilities per anchor. Marking the error subset costs at most $2^L$. At most three mechanism labels belong to one location, so at least $k=\lceil L/435\rceil$ distinct faults are required. Local stochasticity bounds each marked event by $p^k$.

For each $k$ there are at most 435 lengths. The anchor count is at most $A2^{2h}$. Since $h\le435k$, summing gives at most
$$435 A\sum_{k\ge\lceil d/2175\rceil}(2^{870}B^{435}p)^k.$$
The ratio is below one half for $p<p_0$. Absorb twice the prefactor into the base since the first exponent is positive. Enlarging $2^{870}$ to $2^{1740}$ gives C1, matching the definitions in `S1Assembly.lean` and `TannerPeierls.lean`.

## 5. Limitations and Open Questions

The CNOT layers act trivially on the logical all-zero input. Only Z readouts are covered. A union bound for any failure costs a factor $m$. The tiny $p_0$ scales as $2^{-D}/(Dr+1)$, precluding a scalable threshold conclusion. The exponent exceeds one only for $d>2175$. Shared boundary vertices remain outside the theorem. The earlier proof narrative asserted their necessity without establishing it and cited some absent lemma names. The formal sources govern here.

The reduction from CSS quantum dynamics to the X frame for Z outcomes remains outside Lean. Probability has finite support. A comment questioning the ordering in Figure S1 was not independently checked. The comparison covers the equations only. It does not transfer the earlier single-block graph theorem. The method extends that proof's charging and Peierls techniques. Some background literature was screened only by abstract or metadata, limiting priority conclusions.

Internal review of the transfer had limited independence. Both reviewers, the priority checker and the earlier library author shared a model family under an authorized reviewer substitution. One reviewer also performed the priority check. Confidence rests primarily on kernel verification.

## 6. Provenance, Verification Summary, and References

The package combines the encoded circuit proof and a separately defined S1 circuit with a formal transfer. Internal kernel checks used Lean 4.37.1 and standard axioms. `PaperS1.nonvacuity` checks satisfiability and `nonvacuity_witness` supplies a rational example at $D=r=1,m=2,d=3$. See [verification instructions](verification/README.md) for replay and the manual constant check.

### References

[1] Satoshi Yoshida, Ethan Lake and Hayata Yamasaki, [Proof of a finite threshold for the union-find decoder](https://arxiv.org/pdf/2602.20238), arXiv:2602.20238, Discussion and Supplement S1, equations (S2)–(S12).
