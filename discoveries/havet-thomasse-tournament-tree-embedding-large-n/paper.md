# The Havet–Thomassé Tree Embedding Bound for All Sufficiently Large Orders

## Abstract

An oriented tree with $n$ vertices and $k$ leaves embeds in every tournament on $n+k-1$ vertices once $n$ exceeds an absolute threshold, assuming four results of Liu and Gao. Their linear threshold theorem leaves a range in which $k$ is comparable to $n$. We show that in this range a missing tree with a large core would force nearly all leaves of each substantial orientation onto one parent and force corresponding nearly regular blocks in the tournament. A degree count then gives enough room to embed a pruned tree and restore the deleted parts.

## 1. Problem, Prior Work, and Contribution

The Havet–Thomassé conjecture asks whether $k-1$ extra vertices always suffice [LG, introduction]. Benford and Montgomery [BM] obtained a linear bound on the extra vertices. Liu and Gao [LG, Theorem 1.1] obtain $n+k-2$ for $n\ge Ck$. Their Theorem 1.3 also handles large leaf counts when a fixed positive fraction of the leaves avoid high-degree parents.

The remaining difficulty is concentration. A single parent may require almost all available neighbours of one sign. We treat small cores separately and show how a failed embedding in the other cases constrains both the host and the tree. The final count retains the additive constant even when the number of leaves grows linearly.

## 2. Setup, Definitions, and Assumptions

A tournament orients each edge of a complete graph exactly once. An oriented tree $T$ orients each edge of a tree. A copy is an injection preserving arcs. Leaves have undirected degree one. Delete the $k$ leaves once to form the core $K$ of order $m=n-k$. Write $p$ for the number of distinct parents of leaves. An arc from a parent to a leaf gives an out-leaf, and the reverse gives an in-leaf. Their totals are $A,B$, respectively. An ancestor reaches its descendant by a directed path.

Write $u(F)$ for the least tournament order guaranteeing a copy of $F$. We assume [LG, Theorem 1.1], the first inequality of Theorem 1.3, Corollary 1.5 and Lemma 6.1. The latter two give a bound of $|U|+0.92p$ for sufficiently many leaves with distinct parents and a reserve of prescribed size $t$ in an $N$-vertex tournament. For either chosen sign, every outside vertex has at least
$t/2-K_1\sqrt{t\log(2N/t)}$ neighbours of that sign in the reserve.

We use [BM, Theorems 1.1, 2.6 and 2.8], [BM2, Theorem 1.2] and [DH, Theorem 12]. For a forest $F$, join components successively at vertices of degree at most one. This preserves $\sum_v\max(d(v)-2,0)$, the excess. The resulting nontrivial tree has excess plus two leaves, giving the forest bound in [LG, Section 2] by [BM]. A singleton is immediate. Reversing all arcs gives the inward version of the arborescence bound. Whenever a spanning directed path is needed, insert each new vertex before the first path vertex it beats, or append it if there is none.

## 3. Main Results

<a id="t1"></a>
### T1. Uniform large-order guarantee

Subject to the stated inputs, there exists $n_0$ such that for every $n\ge n_0$ and $k\ge2$, every tournament of order $n+k-1$ contains every oriented tree of order $n$ with $k$ leaves.

## 4. Method, Construction, and Evidence

The five linked plain-text appendices are part of this proof. They give the intermediate lemmas, parameter choices and embedding constructions in full.

### Reduction

Suppose $G$ misses $T$. At most $2r-1$ vertices have out-degree below a positive integer $r$, by counting arcs within this set. The same holds for in-degree. For a star, exclude vertices failing either of its two leaf demands, ignoring zero demands. Fewer than $2k$ vertices are excluded, so the star embeds.

Now $u(T)>n+k-1$ forces $n<Ck$ by [LG]. Fix $0<\varepsilon<1$ and apply Theorem 1.3 with error $\varepsilon/10$, obtaining $\delta,k_0$. Require
$$
n\ge C\max\{k_0,\lceil4/\delta\rceil\}.
$$
Thus $k\ge k_0$, a necessary hypothesis. If $L_\delta$ counts leaves at parents of degree greater than $\delta k$, then
$$
n+k-2 < u(T)\le n+k-2-0.1(k-L_\delta)+\varepsilon k/10.
$$
Hence fewer than $\varepsilon k$ leaves lie elsewhere. Each such high-degree parent contributes more than $\delta k/2$ to the excess $k-2$, so there are at most $2/\delta$ of them.

Keep one leaf per parent. The saving of $0.08p$ from Corollary 1.5 offsets the reserve errors of order $\sqrt n$ if $p$ is sufficiently large. Reserving separately for each sign then restores every removed leaf greedily. Consequently $p\le K_0\sqrt n$. [Reduction, Lemmas 1–2](verification/reduction.txt) gives the constants and replaces segments with changes of direction by shorter trees. Thomason's endpoint theorem restores each segment using two possible images at either end. Failure of the shortened tree to embed bounds the total shortening, leaving at most $24p+W$ uncovered non-leaves on deleting at most $8p$ disjoint directed paths, where $W=O(\sqrt n)$.

### Splitting by core size

[Theorem S](verification/regime_s.txt) supplies an absolute $\beta>0$. For $m\le\beta k$, Proposition 5 treats a parent carrying almost all leaves of one sign relative to $k$. Otherwise the neighbourhood estimates in Sections 3–4 either embed the tree or isolate the two competing parent demands. Section 5 subtracts the two low-degree sets. When both demands are substantial, at least $m+1$ vertices remain, enough for the directed path between the parents. The remaining branches fit in the appropriate neighbourhoods. With only one substantial demand, counting arcs leaving the low-degree set rules out failure.

Thus $m>\beta k$. Fix $C,K_0,\beta$ and choose the tolerance $\theta$ required by Theorem E **before** applying Theorem D. The [common conditions](verification/regime_l_plan.txt) specify the errors in units of $k$.

[Theorem D](verification/dichotomy.txt) orders blocks of the tournament with few backward arcs between blocks. The directed paths permit placement across consecutive blocks. Lemmas 5 and 6 treat distinct and coincident end blocks. If every placement fails, Proposition 7 forces nearly regular end sets $X,Y$ of sizes within $\theta k$ of $2A,2B$, with most arcs going from $Y$ through the middle towards $X$. A side below $\theta k$ is empty and exempt from its size bound. Moving a subset closed under successors into $X$, and applying the reversed argument at $Y$, forces all but $\theta k$ out-leaves onto one parent $x$ and all but $\theta k$ in-leaves onto one parent $y$ whenever the respective side is substantial. Almost all core vertices then reach $x$ and are reachable from $y$ for the applicable sides.

### Exact count

[Theorem E](verification/endgame.txt) separates the two scales of leaf demand. In the two-sided case $y$ reaches $x$ because the two reachability sets intersect in at least two vertices. Let $a,b$ count the concentrated leaves at $x,y$, and let $c^+,c^-$ count the outgoing core branches at $x$ and incoming ones at $y$. In the one-sided case reverse arcs if needed and set $b=c^-=0$. Put $c=c^++c^-$ and $\ell=k-a-b$. The branches are disjoint and each contains a remaining leaf, so $\ell\ge c$.

Delete these branches and concentrated leaves to obtain $T^\circ$. It has at most $m+\ell-2c$ vertices and at most $\ell-c+2$ leaves, one fewer in the one-sided case. Its order is at least $\beta k/2$ and $\ell$ is sufficiently small relative to $\beta k$ for [LG, Theorem 1.1].

Exclude the vertices with out-degree below $a+c^+$ and, when applicable, in-degree below $b+c^-$. Let $g_1,g_2$ be the deficits from the respective bounds $2(a+c^+)-1,2(b+c^-)-1$. The excluded sets are disjoint by the degree sum. The remainder $Q$ satisfies, with both sides present,
$$
|Q|=m+1+2(\ell-c)+g_1+g_2>u(T^\circ).
$$
With one side, $|Q|=m+2(\ell-c)+g_1$ and $u(T^\circ)\le m+2(\ell-c)-1$.

Lemmas 2–5 of E either embed directly by placing a parent at a vertex with many wrongly directed arcs or restrict such vertices to the one-sided case. There each unsuitable vertex receives arcs from over half the low-out-degree set $X_1$. Summing degrees in $X_1$ and subtracting its internal arcs leaves at most $|X_1|g_1/2$ outgoing arcs. Thus at most $g_1$ vertices need discarding. In either case embed $T^\circ$ in the remaining set and use the unused end neighbourhoods for branches first and leaves last, as in Lemma 1 of E. This contradicts failure.

Take the maximum of the thresholds for the reduction, S, E and D, including the concentration thresholds required by D. Their dependencies were fixed in that order independently of $k$.

## 5. Limitations and Open Questions

The written proof depends on four results of an unrefereed preprint. Separate internal audits of those results used the same model family and did not reprove the older inputs. Two internal automated referees accepted the argument within stated limits. One shared the author's model family. These checks provide neither human peer review nor a complete Lean proof. The replay checks finite examples and constants only. The threshold is unspecified and the all-orders question below it remains open.

## 6. Provenance, Verification Summary, and References

The appendices reproduce the proof components used in the assembly, omitting an unused lower bound on $p$. The reduction incorporates the correction making $k\ge k_0$ explicit. The [verification guide](verification/README.md) maps the auxiliary tests to the proof. The forest estimate uses the derivation in [LG] and the constant reported after [BM, Theorem 1.1].

### References

- [LG] Gengtao Liu and Yunshu Gao, [A linear threshold for embedding trees with few leaves in tournaments](https://arxiv.org/abs/2612.28847v1), introduction, Theorems 1.1 and 1.3, Corollary 1.5, Section 2 and Lemma 6.1.
- [BM] Alistair Benford and Richard Montgomery, [Trees with few leaves in tournaments](https://arxiv.org/abs/2103.06229v3), Theorem 1.1 and discussion of the constant, Theorem 2.6 (El Sahili) and Theorem 2.8 (Thomason).
- [BM2] Alistair Benford and Richard Montgomery, [Trees with many leaves in tournaments](https://arxiv.org/abs/2207.06384v2), Theorem 1.2.
- [DH] François Dross and Frédéric Havet, [On the unavoidability of oriented trees](https://arxiv.org/abs/1812.05167v1), Theorem 12.

