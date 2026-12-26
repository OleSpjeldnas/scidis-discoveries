# A Square-Root Lower Bound for Eliminating Migration under Restricted Assignment

## Abstract

On $k^2+1$ unit-speed machines we construct jobs with two eligible machines each. A migratory schedule uses one copy per machine and two pieces per job. A schedule that fixes each job to one physical copy needs uniform multiplicity exactly $k$, even with measurable preemption. The construction forces a sequence of mutually incompatible jobs onto a shared set of $k$ originals. This excludes a logarithmic guarantee independent of the number of jobs.

## 1. Problem, Prior Work, and Contribution

Suppose migration lets an offline scheduler finish all jobs by their deadlines. How much replication preserves feasibility when migration is forbidden? Under restricted assignment, Megow and Zondervan [1, Proposition 19] show that even with at most two choices per job, the total number of copies can be $\Omega(m\log m)$, implying $\Omega(\log m)$ uniform multiplicity. Section 5.3 asks whether $O(\log m)$ copies of each machine suffice. Karakostas and Kolliopoulos [2, Corollary B.1] give a restricted-assignment upper bound of $\min\{2m-1,O(\log^2 n)\}$ for $n$ jobs.

We answer the uniform question negatively. The key is to reuse the same pool of alternative machines at every depth while making each selected job incompatible with all subsequent selections. A separate machine at each depth keeps the migratory schedule feasible.

## 2. Setup, Definitions, and Assumptions

There are $m$ original machines and $n$ jobs, both finite. Job $j$ has window $I_j=[r_j,d_j)$, work $p_j$ and a set of eligible originals. Each eligible machine processes the job at unit speed. Jobs cannot execute in parallel with themselves. One physical machine can process at most one job at a time.

A migratory witness consists of finitely many disjoint time intervals per job on eligible machines, inside its window, of total length $p_j$. Pieces sharing a machine are disjoint. Uniform multiplicity $c$ gives each original $c$ physical copies including the original. A nonmigratory job chooses one eligible physical copy, called its lane, and a measurable subset of its window of Lebesgue measure $p_j$. Running sets on the same lane must be disjoint. Define slack $s_j=|I_j|-p_j$.

## 3. Main Results

<a id="t1"></a>
### T1. Exact family

For every integer $k\ge2$ there is a finite nonempty instance on $m=k^2+1$ machines with nonnegative integral releases, integral deadlines, positive integral work and exactly two distinct eligible originals per job. Two pieces per job suffice with migration at multiplicity one. Every nonmigratory schedule needs $c\ge k$, and $c=k$ permits one contiguous run from release for each job.

<a id="t2"></a>
### T2. Logarithmic impossibility

No real constant $C$ guarantees $c\le C(1+\log m)$ for every integral two-choice instance on $m>0$ originals admitting a finite migratory witness at multiplicity one, with job count unrestricted. Here $\log$ is natural.

<a id="c1"></a>
### C1. Intermediate machine counts

For each integer $m\ge5$ the worst-case uniform requirement is at least $\lfloor\sqrt{m-1}\rfloor$, hence $\Omega(\sqrt m)$.

## 4. Method, Construction, and Evidence

### Conflicts from window lengths

If distinct jobs $i,j$ share a lane, their disjoint running sets give
$$
p_i+p_j\le |I_i\cup I_j|=|I_i|+|I_j|-|I_i\cap I_j|.
$$
Thus any interval common to their windows has length at most $s_i+s_j$. This uses only measure and remains valid for arbitrarily fragmented running sets.

### Building the instance before choosing a schedule

Set $H=k(k-1)+1$. Use $k$ originals $A_1,\ldots,A_k$ and $H$ originals $B_1,\ldots,B_H$, totaling $k^2+1$. A subtree of height $h$ takes an integer parameter $D\ge1$. At height zero reserve a time interval of positive length $D$ with no jobs. At positive height place $k$ subtrees of height $h-1$ consecutively in index order. Determine their widths from right to left. If the children already placed to the right have total width $W_i$, construct child $i$ with parameter $D+2W_i$. Once all children have total width $W$, append a block of length $T=D+2W$.

Each width is finite and integral by induction, independent of the starting point. Place the height-$H$ tree with $D=1$ at time zero. At each positive-height node, write $[r_i,x_i)$ for child $i$ and $[y,d)$ for the appended block. Introduce job $i$ with
$$
I_i=[r_i,d),\qquad p_i=x_i-r_i+T,\qquad
s_i=y-x_i=W_i.
$$
Its choices are $A_i$ and $B_h$. These data meet the integrality and positivity conditions. The root alone supplies $k$ jobs.

### Two schedules

Run each job on $B_h$ throughout its child interval and on $A_i$ throughout the appended block. Siblings use disjoint child intervals and distinct A machines. Nodes at equal height occupy disjoint spans, and descendants finish before their ancestor's appended block. Different heights use different B machines. These facts exclude every collision.

Alternatively, run job $i$ on copy $i$ of $B_h$ for $p_i$ time units starting at $r_i$. Nonnegative slack ensures completion by $d$. Siblings now use distinct copies, and disjoint spans separate other nodes at the same height.

### Forcing distinct lanes

Assume a fixed-copy schedule with $c<k$. We prove by induction that in each subtree of height $h$ and parameter $D$ there are $h$ jobs on distinct A lanes whose windows contain a common interval within the subtree of length $L\ge D$, with $2s_j<L$ for each selected job. At height zero use the entire reserved interval and select no jobs.

The appended block has length $T>2W$, and every node job has slack at most $W$. The conflict inequality forbids any pair from sharing a lane. Only $c$ lanes of $B_h$ exist, so some job $i$ uses $A_i$. Apply induction inside its child. The returned interval lies inside job $i$'s window and has length
$$
L\ge D+2W_i>2s_i.
$$
For each selected descendant $j$, both slacks are strictly below $L/2$. Consequently $i$ cannot use any of their lanes. Adding it preserves the interval and completes the induction.

At the root this requires $H\le kc\le k(k-1)$, a contradiction. Together with the schedules this proves T1.

### Growth and padding

For T2 take an integer $t>\max\{2,6\max(C,0)\}$ and set $k=t^2$. Since $t^4+1\le t^5$ and $\log t\le t$, the proposed bound is at most $6\max(C,0)t<t^2$, contradicting T1.

For C1 choose $k=\lfloor\sqrt{m-1}\rfloor\ge2$. Add $m-k^2-1$ originals to which no job is eligible. The old schedules still work and deleting the idle originals from any new schedule preserves every assignment. Finally $\lfloor x\rfloor\ge x/2$ for $x\ge2$. This last argument is analytical.

## 5. Limitations and Open Questions

The exact optimum $k$ in T1 concerns the constructed family at $m=k^2+1$. Padding is outside the formal proof. The gap between the square-root lower bound and $2m-1$ remains open. Counting jobs gives $n=k\sum_{a=0}^{H-1}k^a=\Theta(k^H)$, so $\log n=\Theta(k^2\log k)$. This gives no improved lower bound in $n$ and does not establish tightness of $O(\log^2 n)$.

The result concerns uniform copies only. It does not establish a total-copy bound for unequal budgets, a speed augmentation result or a throughput ratio.

The question was about six weeks old at the time of the study. The short construction makes concurrent discovery plausible. The literature search covered one related-machines speed augmentation paper only through its abstract. One automated reviewer also conducted the priority search, so those assessments are dependent on novelty. Priority remains uncertain.

## 6. Provenance, Verification Summary, and References

The argument and Lean formalization were AI-generated. Two internal automated reviews reported no blocking defects. The study replayed the original proof with Lean 4.36.0 and Mathlib, including a fresh kernel check and an audit of fourteen declarations using only the standard axioms of propositional extensionality, classical choice and quotient soundness. The public module changes the namespace to MigrationTreeCopies. Its exact_family and no_log_bound_two_choice declarations correspond to T1 and T2. The five-machine specialization is nonvacuity_witness. C1 requires the separate reasoning above.

### References

1. Nicole Megow and Bart Zondervan. [The Power of Migration on Identical Machines is Two](https://arxiv.org/pdf/2611.12034). arXiv:2611.12034, Section 5.3, Proposition 19 and the question following its proof.
2. George Karakostas and Stavros G. Kolliopoulos. [The Benefit of Migration in Throughput Maximization on Unrelated Machines and under Restricted Assignment](https://arxiv.org/pdf/2611.27918). arXiv:2611.27918, Appendix B, Corollary B.1.
