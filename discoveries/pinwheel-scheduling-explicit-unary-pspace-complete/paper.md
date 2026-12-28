# Pinwheel Scheduling with an Explicit Unary List Is PSPACE-Complete

## Abstract

Can a single processor meet every recurring deadline when each agent needs a slot of its own? We prove PSPACE-completeness with every deadline written separately in unary. The reduction uses a common multiple to count occupied slots while keeping the deadlines themselves polynomially bounded. Lean verifies the decider and the reduction in explicit computational models. Two simulations in Section 4 establish their Turing-machine interpretation.

## 1. Problem, Prior Work, and Contribution

A binary deadline can be exponentially larger than its representation. Replacing its digits by a unary run can therefore destroy a polynomial-time reduction. Fotakis et al. [1, Table 1] distinguish general explicit binary pinwheel scheduling from the general explicit unary problem. For the latter they report PSPACE membership and strong NP-hardness. We establish the matching PSPACE lower bound for this unary problem.

We follow the daily scheduling approach of [1]. The difficulty is to preserve the identity and order of hours through a transformation that ultimately specifies only deadlines. Local tests with private primes enforce agreement between hours. Their joint period enters the soundness proof alone.

## 2. Setup, Definitions, and Assumptions

An input is a binary word. A valid word has the form $1^{a_1}0\cdots 1^{a_m}0$ with $m\ge 1$ and all $a_i\ge 1$. Its length is $n=\sum_i(a_i+1)$. Positions in the list are distinct agents even for equal values. Invalid words are rejected. The language $PW$ consists of valid words admitting a function $S:\mathbb Z\to\{1,\ldots,m\}$ such that

$$
\forall i\ \forall t\in\mathbb Z\ \exists u\in\mathbb Z,\qquad
t\le u<t+a_i\quad\text{and}\quad S(u)=i.
$$

Lean indexes positions from zero. There is no restriction on $\sum_i 1/a_i$. A many-one reduction must preserve both answers on every input.

In the formal space model a deterministic finite controller operates three ordinary stacks and one unary stack. Space counts stored symbols. In the reduction model two fixed bounded-loop expressions compute the length and the bit at a given index. Work adds their charges over the length query and all emitted positions.

## 3. Main Results

<a id="t1"></a>
### T1. Formal membership and reduction

The expanded theorem is `Loop.explicit_unary_pinwheel` in `UExplicit.lean`. Its first conjunct gives a deterministic polynomial-space decider. For each language L decidable in polynomial space, the second conjunct gives one transducer T and two fixed exponents d, e. On **every** word v of length n it establishes all of the following.

* T has total charged work at most $(n + 2)^d$ and output length at most $(n + 2)^e$.
* Its output decodes to a nonempty list a of positive integers. Encoding a again gives the identical word. Each entry b is b ones followed by one zero.
* Membership of v in L is equivalent to the existence of a function S from the integers to the positions of a. For each index i and each integer t, some integer u satisfies $t\le u<t+a_i$ and S(u) = i.

`PinwheelEncoding.lean` rejects malformed words. Zero-based indices just relabel the agents. Empty lists and nonpositive deadlines, if admitted as input syntax, are immediate negative cases. The construction always outputs a valid positive list. `UFinish.lean` derives the compact statement `Loop.unaryPinwheel_complete`. Neither theorem takes an assumption about implementing the reduction.

<a id="c1"></a>
### C1. Turing-machine classification

Explicit unary pinwheel feasibility is PSPACE-complete under deterministic polynomial-time many-one reductions. This follows from T1 by the space and time simulations below.

## 4. Method, Construction, and Evidence

### Membership

Record for each job the number of slots since its most recent visit, with age zero immediately after a visit. A transition resets the selected job and increments every other age. Ages must stay strictly below their deadlines. A bilateral schedule gives arbitrarily long paths. Conversely a repeated vertex yields a cycle whose repetition serves every job in time. The product of the deadlines is at most $2^n$, so a path of exactly $2^n$ edges suffices. Its endpoints need not coincide.

`Paths.lean` cuts this path search into two equal halves at each level and enumerates possible midpoint words. At depth zero the parser checks the exact edge relation. A depth-first traversal reuses space for successive trials. `Decider.lean` bounds the simultaneous stored symbols by $3(n+1)^2$. `Model.lean` embeds the decider in the same finite-control model used for the hardness direction.

Indeed, a job omitted on the repeated cycle would have strictly increasing age on every traversal. Between successive visits the age bound permits at most $a_i-1$ skipped slots. For the graph size bound multiply $a_i\le 2^{a_i}$ over the entries. A path with as many edges as this upper bound has more vertex occurrences than possible states.

### From acceptance to recurring obligations

1. **A cycle must reset.** Encode the bounded stacks, control state and a binary clock. A guarded choice of observation and clock pivot produces clauses for a transition. Every edge except an accepting reset strictly increases the clock even on malformed data. Rejecting observations have no successor. A cycle therefore visits a reset, which fixes the entire successor to the true initial state on v. From there the deterministic run is faithfully simulated. Conversely the configurations through the first acceptance are distinct, so the chosen clock fits that run. See `Transition.lean`, `Cycles.lean` and `Accept.lean`.
2. **Test a clause without losing the assignment.** In the intermediate calendar, daily jobs occupy prescribed hours with upper bounds on how far each may move up. Literal pairs store the bits. A test moves an auxiliary job through a position freed by a true literal. The segment boundaries restore the stored assignment. Update segments allow the next assignment. The soundness proof recovers the tests from a periodic calendar schedule and rules out spurious rearrangements. See `CalendarGadget.lean` and `CalendarSoundness.lean`.
3. **Enforce the calendar.** A daily job now selects a residue modulo its period b and runs once on each matching day. Its hour may increase by at most $\delta$ between visits. Blockers on auxiliary days use private prime residues to link permitted positions. Overlapping windows constrain the order to a straight or reflected order. `PolyOrder.lean` handles both. The next step removes even these named positions.
4. **Recover the positions from capacity.** Two common prime coordinates label classes of days. Each column has a further private coordinate. At a day when a column is clear, the two anchor families occupy complementary parts of a rectangle of residues. This forces a unique pair of common coordinates for its clear days. Count the visits demanded by blocker copies over a common multiple and compare with the capacity left for applications. Saturation forces equality. Clearing denominators for a link and reducing modulo its private prime prevents a proper split of the linked endpoints between classes. The resulting common pair lets us read the original daily schedule along one arithmetic progression. This argument is in `PolyRectangle.lean`, `PolyCapacity.lean`, `PolyBalance.lean`, `PolyCut.lean` and `PolyCommon.lean`. `PolyReverse.lean` proves the converse and the equivalence with a Boolean cycle.
5. **Remove days and phases.** For w hours and stretch T = $w\cdot 2^k$, a job becomes an ordinary pinwheel agent with deadline $Tb+\delta$. At each h from 1 to k append w separate jobs with deadline $w\cdot 2^h$. In every T slots the clocks consume at least $T-w$ slots. Saturation and the choice of T force enough intervals with exact occupancy to recover consistent day phases and ascent bounds. In the forward direction the powers of two give a periodic clock arrangement around the daily payload. `ShortClockRigidity.lean` proves both directions for arbitrary integer time. `DailyToPinwheelWord.lean` emits the explicit list.

### Why the prime test forces agreement

Consider a link with $k$ endpoints and fresh prime $q>k$. One endpoint contributes $k-1$ blockers and each other endpoint contributes $q-1$. For a fixed class of the common coordinates, capacity equality gives an integral number of columns' worth of visits. Multiply by a common period $N=mqP$, where the link jobs have period $mq$ and $P$ is the product of all outside periods. The total count in that class is divisible by $q$. Every outside job contributes a multiple of $q$, since its period divides $P$. Each link blocker contributes $P$, which is coprime to $q$. Thus $q$ divides the number of link blockers assigned to the class.

If a nonempty proper subset of endpoints lies in this class, its count modulo $q$ is either $-s$ for $1\le s\le k-1$ ordinary endpoints alone, or $k-1-s$ for the distinguished endpoint and $0\le s\le k-2$ others. Neither vanishes. Hence all endpoints agree. Overlap propagates the equality along the windows. The factor $P$ need never appear in an output entry.

### Clock parameters and recovery

Write $D$ for the maximum ascent and $B=1+\sum_i(b_i-1)$. Choose the least $r\ge1$ with $2^r>D$, then the least $k\ge r$ with $2^{k-r}>1+BwD$. These choices satisfy the stretch inequalities and keep $T$ polynomial in the daily parameters. Clock demand on a length-$T$ interval sums to $\sum_{h=1}^k w2^{k-h}=T-w$. Any extra clock visit leaves fewer than $w$ payload slots. The finite saturation argument in `ShortClockRigidity.lean` forces the short clocks through level $r$ to repeat at their deadlines and gives a cut whose translates by every integer multiple of $T$ have full payload and exact visit counts in the corresponding period windows. Subtracting counts in adjacent windows recovers each job's day residue. Ordering the payload visits by rank gives its hour and the ascent bound. Conversely, place level $h$ clocks in blocks of $w$ slots with block index congruent to $2^{h-1}-1$ modulo $2^h$. This leaves the last block of every stretched day for the daily schedule. Consecutive visits there differ by at most $Tb_i+\delta_i$.

### Uniform computation of the word

`Reduction.lean` and `Executable.lean` prove correctness and polynomial size. A short output would still allow long computation. The time proof constructs fixed finite expressions for the length and each indexed bit, with no call to a schedule, assignment or machine trajectory.

`UContext.lean` expresses each query by a term that works for every valid environment. The domain and list operations count valid keys below a bound, select by rank and locate an element of a concatenation by prefix sums. These operations implement the actual ordering of the compiler. `UFinish.lean` proves calendar access by emitting the rules for each finite observation. `UJobs.lean` derives a bound on the codes of jobs, a validity test, the width and the period and ascent for every valid code. This uses bounded prime search and local residue tests. `RankSelect.lean` enumerates those jobs. The threshold calculations, clocks and per-bit encoding then give precisely the compiler output. In particular, the five queries required by `Loop.CodeTime` have been constructed.

### Proof of C1

The Lean statements use the two models below. These elementary simulations explaining their conventional interpretation are mathematical arguments outside the Lean development.

**Space.** The deterministic program in `Model.lean` has fixed finite control, three finite-alphabet stacks and one unary stack. Only the tops and the control affect an instruction. An ordinary machine can store the stacks on separate tracks with top markers and simulate an instruction by scans. Space is linear in the number of stored symbols plus input length and constant bookkeeping. Conversely, encode a single tape by the cells left of the head, nearest first, and the current and following cells, current first. An empty side supplies a blank. Pop the current cell. For a right move push the written symbol on the left. For a stay push it back on the right. For a left move first push the written symbol on the right and then transfer the left top, or a blank, onto the right. Each operation needs finitely many control states. The initial right stack contains the input. Space is linear in the visited interval plus input length. A fixed number of tapes can be stored as tracks with head markers. Thus every ordinary polynomial-space decider is among the source machines up to this simulation.

**Time.** `Loop.lean` has only literals, registers, length, bit access, elementary arithmetic, tests and bounded iteration with a clipped accumulator. `Work.lean` bounds work by structural induction. Every visited node costs at least one plus its result in unary. Both alternatives and every loop iteration are charged. `Transducer.lean` sums the length computation and every output bit computation. For total charge W, the input, indices, registers and intermediate values fit in O(n + W + 1) unary cells per value. Syntax depth is fixed. A tape machine can keep just the current index and accumulator at each loop level. It implements multiplication by repeated addition, quotient and remainder by repeated subtraction with a zero-divisor case, and input lookup by scanning. Each operation costs at most a polynomial in n + W + 1. There are at most W charged nodes and at most W output bits. This gives deterministic polynomial time even with sequential access. Finite choices made in proving that the two terms exist are fixed once for L. They supply no input-dependent advice.

The first simulation transports the decider to ordinary polynomial space and supplies a formal source machine for any ordinary PSPACE language. Apply T1 to that machine and the second simulation to its transducer. The output equivalence in T1 then gives the required many-one reduction.

## 5. Limitations and Open Questions

Both simulations connecting the formal models to standard Turing machines are prose proofs. Two blinded internal AI referees accepted these arguments and reported no blocking defects. Both came from the same model family, and one also conducted the priority challenge. The literature search found no earlier resolution but left six sources unread in full. Priority therefore remains uncertain. The theorem concerns unrestricted feasibility and leaves the complexity of further restricted families to separate analysis.

## 6. Provenance, Verification Summary, and References

The study recorded a successful independent Lean kernel replay including `Machine.membership`, `Machine.compiler_spec`, `PolyBridge.Free.cycle_iff_word`, `Loop.codeTime`, `Loop.unaryPinwheel_complete` and `Loop.explicit_unary_pinwheel`. The [public declaration](verification/lean/UnaryPinwheelScheduling.lean) restates the last theorem. Supporting modules reside under [the library directory](verification/lean/UnaryPinwheelScheduling/). The [verification guide](verification/README.md) explains how to replay T1 and inspect the boundary with C1.

### References

[1] Dimitris Fotakis, Sotiris Kanellopoulos, Giorgos Mitropoulos, Aris Pagourtzis, Christos Papadimitriou, Christos Pergaminelis and Thanos Tolias. [Pinwheel Scheduling is PSPACE-Complete](https://arxiv.org/pdf/2611.34869#page=5). arXiv:2611.34869, Table 1, p. 5.
