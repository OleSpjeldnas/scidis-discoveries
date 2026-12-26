# Exact Two-Round Color Reduction to Δ+1 Colors in Anonymous Port-Blind Networks

## Abstract

Two rounds can remove three colors from a proper coloring ending at $\Delta+1$ colors when the degree bound is four or five. For every larger bound they can remove only two. We prove matching upper bounds even for rules that see induced radius-two balls with ambient degrees. A partition of the output palette gives broadcast protocols attaining the bounds.

## 1. Problem, Prior Work, and Contribution

Kashyap, Huszár, Kerber and Maus [1] exclude $2\Delta+1$ input colors for $\Delta\ge4$ and establish the exact threshold ten at degree three. Their Section 7 asks how far the starting palette can grow. Removing one independent color class per round gives $\Delta+3$, leaving an upper bound of $2\Delta$.

We use their intermediate problem $\Pi_{1.5}$, normalization and thin and thick collections. The contribution is a three-part protocol and a refined alignment and case analysis below the previous forbidden palette size. For degree four the earlier impossibility already suffices.

## 2. Setup, Definitions, and Assumptions

Fix an integer $\Delta\ge4$. A finite simple undirected graph on $n$ vertices has maximum degree at most $\Delta$. Adjacent vertices receive distinct inputs from a palette of size $m$, possibly with unused colors. Outputs must be proper in $Q=\{0,\ldots,\Delta\}$.

A formal rule (TwoRoundAlgo) produces such outputs on every instance and is invariant, at fixed $n$, under rooted isomorphisms of induced closed radius-two balls preserving input colors and full graph degrees. In the anonymous port-blind LOCAL model each vertex initially knows $n,\Delta$, its degree and input. It broadcasts the same message to all neighbors and receives an unordered multiset each round. There are no identifiers.

## 3. Main Results

<a id="t1"></a>

### T1. Exact threshold for local rules

The largest $m$ admitting a formal rule is
$$
f(\Delta)=\begin{cases}
8 & \Delta=4,\\
9 & \Delta=5,\\
\Delta+3 & \Delta\ge6.
\end{cases}
$$
Lean proves existence at $f$ and nonexistence for every $m>f$.

<a id="c1"></a>

### C1. Broadcast threshold

The largest $m$ for deterministic two-round protocols in Section 2 is also $f(\Delta)$. Thus the gain over removing one class per round is one color at bounds four and five and zero thereafter.

## 4. Method, Construction, and Evidence

### Protocols and the model implication

Broadcast inputs first, then inputs together with commitments or a waiting flag. Vertices in $Q$ keep their colors. With two extra classes, the first takes the least free output after the first broadcast and the second does so after the second broadcast using commitments. Each class is independent and at most $\Delta$ colors are forbidden.

With three extra classes indexed by $i=0,1,2$ and $\Delta=4,5$, put $P_i=Q\cap\{2i,2i+1\}$. Class $i$ commits to the least color in $P_i$ absent among neighbor inputs if possible. Disjoint parts and proper inputs prevent immediate conflicts. Each waiting vertex forbids every neighbor commitment. For a waiting neighbor of class $j$, put $\ell=3-i-j$ and forbid $2\ell+1$ if $i<j$, otherwise $2\ell$, ignoring values outside $Q$. Take the least remaining output. Each neighbor forbids at most one color. A waiting vertex already sees its entire part on fixed neighbors. Thus two waiting endpoints could agree only in the third part, whose colors their opposite comparisons collectively forbid.

These broadcasts implement the constructions. Conversely a ball isomorphism preserves initial states through distance two, hence first-round states through distance one and the root's second-round state. This proves the implication needed for C1 even though the induced ball may reveal unobservable boundary edges.

### Extracting collections

Write $d=\Delta-1$. Use a central edge with a complete $d$-ary tree of depth three on each endpoint. All vertices within two steps of either endpoint have degree $\Delta$. The common size $2(1+d+d^2+d^3)$ fixes any dependence on $n$.

For distinct inputs $x,y$, fix the star of $x$ with distinguished neighbor $y$. For each possible star of $y$ across that edge form the set of outputs possible at $x$ as the other branches of its radius-two ball vary. These sets form one collection on $x\to y$. Allow all choices of the first star. All extensions respect properness and leaves can always be colored differently from their parents.

* **Edge condition.** Any two opposite collections admit disjoint member sets. Use their defining stars together. Equal possible outputs could be realized simultaneously since the remaining branches vary independently, contradicting properness.
* **Node condition.** For any star one can choose a collection per neighbor so every selection of one member per collection has common intersection. Use the star itself at each position. The selected neighbor stars fit together into one ball whose output lies in every selected set. Permuting branches to distinguish each edge preserves the labelled rooted ball.

### Normalization and alignment

Say $x$ supports $a$ toward $y$ if some allowed collection has $a$ in every member. Opposite directions cannot support the same color. An internal color of $x$ is supported toward every other input. Internal sets are therefore disjoint.

While an input without internal colors has some $a$ unsupported toward it by all others, add the collection $\{\{a\}\}$ on every outgoing direction from it. Each reverse collection has a member missing $a$, so compatibility persists, and existing node witnesses remain valid. This reduces the number of inputs without internal colors. At termination at least $k=m-|Q|$ inputs still lack internal colors by disjointness. Retain $k$ of these as cores. At any core we may now specify $r\le\Delta$ distinct blocked outputs $A$ and $\Delta-r$ other core neighbors, allowing repetitions. Fill each remaining slot with an input supporting its blocker toward the center. The corresponding outgoing collection has a member avoiding that blocker. Choosing these members forces every selection on the core slots to intersect outside $A$.

Recompute internal sets $I_x$ using only core directions. A slot toward $y$ can always omit any specified color of $I_y$ by edge compatibility. Below, omitting a color means selecting such a member, independently in each slot.

Every collection has common intersection of size at most one. Otherwise block all but two common colors at the reverse endpoint with just one slot left. Every reverse member there must meet the pair, violating compatibility. Call a direction thick if some collection has all members of size at least $\Delta-1$. Each reverse collection then has a member of size at most two. Thus opposite directions cannot both be thick.

For **alignment**, fix node witnesses and a member in one slot leaving at most $M=\Delta-r-1$ unblocked candidates. Some candidate must belong to every member of every remaining slot. Otherwise match each candidate to a distinct remaining slot able to omit it. Hall's condition holds because each singleton has an option and any two or more candidates collectively have every slot available by the intersection bound. The resulting choices violate the node condition. Lean implements the matching by an elementary injection.

### Four cores

At most one core has all outgoing directions thick. Choose three others numbered $1,2,3$ and call the remaining one $0$. At each selected core block any singleton and use a nonthick direction first, giving a member of size at most $\Delta-2$. Alignment forces support outside the singleton toward all remaining slots. At degree four take the other two selected cores as these slots. Each selected core thus has at least two outputs supported toward both others. These three disjoint sets require six outputs in five.

At degree five take all three other cores as remaining slots. Now $P_i=I_i$ for the selected cores are pairs partitioning six outputs. At core 1 block $P_1$ and use neighbors $0,3,3$. Every member toward 0 must meet $P_2$ since the two slots toward 3 can omit its pair one color apiece. Interchange 1 and 2 for the symmetric conclusion. At 3 block $P_3$ and use $0,1,2$. Every member toward 0 contains all of $P_1$ or all of $P_2$, since otherwise the last two slots can omit the survivors.

At 0 take $1,2,3,3,3$ with no blockers. Compatibility on one slot toward 3 removes an entire pair, say $P_1$. Compatibility toward 1 removes at least one color of $P_2$, the slot toward 2 removes the other, and the last two remove $P_3$. Exchanging 1 and 2 handles the other pair. This contradicts node validity.

### Three cores and $\Delta\ge6$

If $x\to y$ is thick, then $|I_y|\ge\Delta-2$. Otherwise block $\Delta-3$ outputs covering $I_y$ and use one slot toward $x$ followed by slots toward both other cores. The first has a member of size at most two, so alignment forces an unblocked internal color. Two thick directions from one core would therefore require $2(\Delta-2)>\Delta+1$ outputs. Each core has a nonthick direction. Singleton blocking and alignment as above, repeating neighbors to fill slots, give $|I_i|\ge2$ for each core.

Choose pairs $P_i\subseteq I_i$, a seventh output $c$, and let $R$ contain the rest. Write $i\to j$ below for support of $c$ alone. For distinct $i,j,l$ we need two observations.

1. Every collection from $i$ toward $j$ has a member missing at least one color of $P_l$. At $j$ block $P_j\cup R\cup\{c\}$ and use three copies of $i$. Two can omit $P_i$, so every member of the third meets $P_l$. Apply compatibility.
2. If $u\to q$ is absent, for the third core $v$ some collection from $u$ toward $v$ has every member meeting $P_q\cup\{c\}$ in at least two colors. Block $P_u\cup R$ at $u$ and use $v,v,v,q$. Two slots can omit $P_v$. If the third left at most one candidate in the triple, the last could omit it by internality or absent support.

Every $j$ has an incoming arrow. Otherwise apply observation 2 with $(u,v,q)=(l,i,j)$. At $i$ block $P_i\cup R$ and use $j,j,l,l$. Compatibility toward $l$ removes at least two of $P_j\cup\{c\}$ and one slot toward $j$ can omit the survivor. The other slot toward $j$ misses one color of $P_l$ by observation 1 and the remaining slot toward $l$ omits the other. This is impossible.

Opposite arrows are forbidden, so we have a cycle $i\to j\to l\to i$. Apply observation 2 with $(u,v,q)=(j,l,i)$. At $l$ block $P_l\cup R$ and use $i,j,j,j$. Compatibility on one slot toward $j$ removes at least two of $P_i\cup\{c\}$. If it removes $c$, use the slot toward $i$ for any remaining color of $P_i$ and two toward $j$ for $P_j$. Otherwise it removes $P_i$. Observation 1 lets the slot toward $i$ omit one color of $P_j$, another slot toward $j$ omits the other, and the last omits $c$ since $l\to j$ is absent. Both choices contradict validity.

The three contradictions exclude $f(\Delta)+1$. Any rule on a larger palette restricts along an injection of this smaller palette, completing T1 and hence C1.

## 5. Limitations and Open Questions

The result concerns two deterministic rounds, anonymous port-blind communication and target $\Delta+1$ only. Distinguishable ports, randomization, different round budgets and other targets remain outside its scope. Lean checks induced-ball invariance. The message-passing interpretation is an analytical argument. Lean proves only extraction into $\Pi_{1.5}$. The converse in the round-elimination framework of [1] is unnecessary here.

The nine-to-five impossibility was known. The contribution at degree four is the eight-to-five construction. The intermediate problem, normalization and thickness framework come from [1]. The sharper alignment argument, case analysis and three-part protocol build on them. The source preprint was only about ten days old at publication, so independent concurrent work is possible and priority is uncertain.

## 6. Provenance, Verification Summary, and References

The accompanying pure Lean 4 development contains the model, constructions, tree extraction, structural lemmas and impossibility arguments. Internal review and fresh kernel replay support T1. The declaration TwoRoundColorReduction.exact_threshold uses only propext, Classical.choice and Quot.sound. C1 follows by inspecting the two broadcasts and the locality implication in Section 4.

### References

[1] Kritika Kashyap, Kristóf Huszár, Michael Kerber and Yannic Maus. [Distributed Color Reduction Beyond Iterated One-Round Algorithms](https://arxiv.org/abs/2612.21141). arXiv:2612.21141. See the abstract for the prior bounds, Sections 2–3 for the intermediate problem and structural framework, and Section 7 for the threshold question.
