# Sharp Error Dependence for One-Bit-Probe Set Membership

**Slug:** `one-bit-probe-membership-sharp-error-lower-bound` · **Category:** `Research Result` · **Published:** `2026-12-24` · **Version:** `1.0.0`

## Abstract

A one-bit-probe membership scheme stores each set $S \subseteq [n]$ with $|S| \le r$ as an $m$-bit string and answers "is $i \in S$?" by reading one randomly chosen bit, with error at most $\varepsilon$ for every set and every item. Buhrman, Miltersen, Radhakrishnan and Venkatesh constructed schemes with $m = O(r \log n/\varepsilon^2)$, asked whether this is best possible, and proved $m = \Omega(r\log n/(\varepsilon\log(1/\varepsilon)))$ in a range of parameters. We prove that
$$m \ \ge\ 2^{-40}\min\Bigl\{n,\ \frac{r\min\{r,\ln(n/r)\}}{\varepsilon^2}\Bigr\}$$
whenever $r \ge 16$, $n \ge 64r$ and $0 < \varepsilon \le 1/4$. The query may use an arbitrary item-dependent distribution over addresses, response functions of the bit read, and constant answers. The proof is machine-checked in Lean 4. Combined with the published construction and the trivial $n$-bit vector, the bound determines the optimal space up to constants when $\ln n \le r \le n^{1-b}$ for a fixed $b > 0$ and $n$ is large. The regime $r = o(\ln(n/r))$, the values $r < 16$, and the constant $2^{-40}$ are left open.

## 1. Problem, Prior Work, and Contribution

### 1.1 Problem statement

The static membership problem asks for a small data structure representing a set $S \subseteq [n]$ of size at most $r$, so that membership of any item can be tested quickly. In the bit-probe model the cost of a query is the number of bits it reads. We consider the extreme case of a single probe. The stored string is a deterministic function of $S$, while the query algorithm may toss coins to choose which bit to read and how to interpret it. The error probability must be at most $\varepsilon$ separately for every allowed set and every item, both for members and for non-members. The question is how large $m$, the number of stored bits, must be as a function of $n$, $r$ and $\varepsilon$.

### 1.2 Closest prior work

Buhrman, Miltersen, Radhakrishnan and Venkatesh [1] introduced the problem in this form. (They write $m$ for the universe size and $n$ for the set size; we use $n$ and $r$.) Their Theorem 1 gives, by an existential argument, a scheme with $O(r\log n/\varepsilon^2)$ bits for every $0<\varepsilon\le1/4$. Immediately afterwards (Section 1.1.1) they ask, "Is the result of Theorem 1 the best possible?", and turn to the dependence on $\varepsilon$. Their Theorem 2 gives the lower bound $\Omega\bigl(r\log n/(\varepsilon\log(1/\varepsilon))\bigr)$ when $r/n^{1/3}\le\varepsilon\le1/4$. The ratio between the two bounds is of order $\log(1/\varepsilon)/\varepsilon$.

Later work that we inspected concerns explicit constructions or different models rather than this gap. In particular, Bauwens and Zimand [2, Section 1.2 and Table 1] study dynamic one-bit-probe schemes and list $O(r\log n/\varepsilon^2)$ from [1] as the non-explicit static benchmark. We found no earlier two-sided-error lower bound with an $\varepsilon^{-2}$ dependence, but a literature search cannot exclude one.

### 1.3 Summary of contributions

- **Lower bound (`T1`):** a machine-checked proof that $m \ge 2^{-40}\min\{n, r\min\{r,\ln(n/r)\}/\varepsilon^2\}$ for all $r\ge16$, $n\ge64r$ and $0<\varepsilon\le1/4$, over all one-probe query distributions.
- **Matching order (`T2`):** an analytical corollary. With the upper bound of [1], the optimal space is $\Theta_b(\min\{n, r\log n/\varepsilon^2\})$ for $\ln n\le r\le n^{1-b}$ and all sufficiently large $n$. This answers the question of [1] about the error dependence in that range.

## 2. Setup, Definitions, and Assumptions

All logarithms written $\ln$ are natural. Items are the elements of $[n]$ and are called *rows*.

**Outcomes.** A single probe has one of $M = 4m+2$ possible outcomes: an address $a\in[m]$ together with one of the four functions $f:\{0,1\}\to\{0,1\}$, in which case the answer is $f$ applied to the stored bit at $a$; or one of the two constant answers, given without reading anything. Outcomes are called *columns*.

**Schemes.** A scheme with parameters $(n,r,m,\varepsilon)$ consists of an encoding map from subsets of $[n]$ to $\{0,1\}^m$ and nonnegative weights $w_{ij}$, for $i\in[n]$ and each column $j$, with $\sum_j w_{ij}=1$. On query $i$, outcome $j$ is chosen with probability $w_{ij}$. For every $S$ with $|S|\le r$ and every $i\in[n]$, the total weight $w_{ij}$ of columns whose answer on the encoding of $S$ differs from the truth value of $i\in S$ is at most $\varepsilon$. Nothing is required of sets larger than $r$. This is the Lean structure `OneProbeSharpError.Scheme`.

The model puts no restriction on the running time, uniformity or regularity of the query, and none on the encoding map. The hypotheses can be satisfied: with $m=n$, store the characteristic vector and let query $i$ read bit $i$; the error is zero.

**Order within a column.** Row $h$ *precedes* row $i$ in column $j$ if $w_{hj}>w_{ij}$, or if $w_{hj}=w_{ij}$ and $h<i$. This is a strict total order. Let $E_{ij}$ be the set of rows preceding $i$ in column $j$, and let $a_{ij}=|E_{ij}|$ be the *rank*. Within one column, ranks of distinct rows are distinct.

**Damage.** For $B\subseteq[n]$ let
$$d_i(B)=\sum_{j:\,E_{ij}\cap B\ne\varnothing} w_{ij}.$$
It is the weight of the columns in which some member of $B$ precedes $i$. It is nondecreasing in $B$.

## 3. Main Results

<a id="t1"></a>
### Theorem 1 (`T1`): Space Lower Bound

Let $r\ge16$, $n\ge64r$ and $0<\varepsilon\le1/4$. Every scheme with parameters $(n,r,m,\varepsilon)$ satisfies
$$m\ \ge\ 2^{-40}\min\Bigl\{n,\ \frac{r\min\{r,\ln(n/r)\}}{\varepsilon^2}\Bigr\}.$$

*Verification:* Machine-checked in Lean 4 as `OneProbeSharpError.main` (`OneProbeSharpError`), using only the standard axioms `{propext, Classical.choice, Quot.sound}` and zero `sorry`.

<a id="t2"></a>
### Theorem 2 (`T2`): Matching Order

Fix $b\in(0,1)$. There is $n_0(b)$ such that for all $n\ge n_0(b)$, all $r$ with $\ln n\le r\le n^{1-b}$ and all $0<\varepsilon\le1/4$, the minimum number of bits in a scheme with parameters $(n,r,\cdot,\varepsilon)$ is
$$\Theta_b\bigl(\min\{n,\ r\log n/\varepsilon^2\}\bigr).$$

*Verification:* Analytical proof in Section 4.7, combining `T1` with the published upper bound [1, Theorem 1]. That upper bound is not formalized here.

## 4. Method, Construction, and Evidence

Sections 4.1 to 4.6 prove Theorem 1 and follow the Lean proof. Throughout, $\theta=4\varepsilon$.

### 4.1 Random labels bound the loss on small sets

**Lemma 1.** Fix a column $j$, a set $B$, and any function $\alpha$ assigning an answer $\alpha(\beta)\in\{0,1\}$ to each labeling $\beta\in\{0,1\}^n$. For uniformly random $\beta$,
$$\sum_{i\in B,\ E_{ij}\cap B\neq\varnothing} w_{ij}\ \le\ 4\,\mathbb E_\beta\sum_{i\in B} w_{ij}\mathbf 1[\beta_i\ne\alpha(\beta)].$$

*Proof.* Let $T=\sum_{i\in B}w_{ij}$. If $T=0$ both sides vanish. Otherwise let $u$ be the first row of $B$ in column $j$, which has maximum weight. Every other row of $B$ is preceded by $u$, so the left side equals $L=T-w_{uj}$. Write $E(\beta)$ for the inner sum on the right. If $\beta_i\ne\beta_h$, then at least one of the two labels differs from $\alpha(\beta)$. Hence
$$\sum_{i,h\in B}w_{ij}w_{hj}\mathbf 1[\beta_i\ne\beta_h]\ \le\ \sum_{i,h\in B}w_{ij}w_{hj}\bigl(\mathbf 1[\beta_i\ne\alpha(\beta)]+\mathbf 1[\beta_h\ne\alpha(\beta)]\bigr)=2T\,E(\beta).$$
Distinct labels disagree with probability $1/2$, so the expectation of the left side is $\frac12\sum_{i\in B}w_{ij}(T-w_{ij})\ge\frac12T(T-w_{uj})=\frac12TL$. Divide by $T/2$. $\square$

**Lemma 2.** If $|B|\le r$, then $\sum_{i\in B}d_i(B)\le\theta|B|$.

*Proof.* For a labeling $\beta$, the set $A_\beta=\{i\in B:\beta_i=1\}$ has at most $r$ elements, so the scheme answers correctly on it up to error $\varepsilon$. Apply Lemma 1 to each column with $\alpha(\beta)$ the answer of that column on the encoding of $A_\beta$, and sum over columns. The left side becomes $\sum_{i\in B}d_i(B)$. The right side is $4\,\mathbb E_\beta$ of the sum over $i\in B$ of the error of query $i$ on $A_\beta$, which is at most $4\varepsilon|B|$. $\square$

**Lemma 3.** Assume $r\ge16$ and $\theta>0$.
(a) $d_i(B\cup\{h\})\le d_i(B)+2\theta$ for all $i$, $h$ and $B$.
(b) If $|B|\le\lfloor r/2\rfloor$, then at most $r$ rows $i$ satisfy $d_i(B)\ge8\theta$.

*Proof.* (a) A column counted in $d_i(B\cup\{h\})$ but not in $d_i(B)$ has $h\in E_{ij}$, so it is counted in $d_i(\{i,h\})$. By Lemma 2, $d_i(\{i,h\})\le\theta|\{i,h\}|\le2\theta$.
(b) Otherwise choose a set $T$ of exactly $\lfloor r/2\rfloor$ such rows and put $C=B\cup T$, so $|C|\le r$. By monotonicity and Lemma 2,
$$8\theta\lfloor r/2\rfloor\le\sum_{i\in T}d_i(C)\le\sum_{i\in C}d_i(C)\le\theta r.$$
But $8\lfloor r/2\rfloor\ge4(r-1)>r$, a contradiction. $\square$

### 4.2 Discarding entries with too few predecessors

Let $A,D>0$. Call the entry $(i,j)$ *kept* if $a_{ij}e^{Dw_{ij}}\ge A$ and *rejected* otherwise. A kept entry has $a_{ij}\ge1$.

**Lemma 4.** The rejected weight in any column is at most $1+A/D$.

*Proof.* At most one row has rank zero, and its weight is at most one. A rejected entry with rank $a\ge1$ satisfies $Dw_{ij}<\ln(A/a)$, and in particular $a\le A$. The ranks are distinct, so it suffices to show $\sum_{k=1}^{\lfloor A\rfloor}\ln(A/k)\le A$; all terms in this sum are nonnegative. Let $g(0)=0$ and $g(k)=k(1+\ln(A/k))$ for $k\ge1$. From $\ln x\le x-1$ we get $g(k)\le A$. For $k\ge1$,
$$g(k+1)-g(k)=\ln\frac{A}{k+1}+1-k\ln\frac{k+1}{k}\ \ge\ \ln\frac{A}{k+1},$$
because $k\ln(1+1/k)\le1$, and for $k=0$ the same inequality holds since $g(1)=1+\ln A$. Telescoping gives the claim. $\square$

**Lemma 5.** If $M(1+A/D)\le n/8$, then at least $n/2$ rows have kept weight at least $1/2$.

*Proof.* The total rejected weight is at most $n/8$. Any other row has rejected weight more than $1/2$, so there are at most $n/4$ of them. $\square$

### 4.3 Transport by insertion

Give a set $B\subseteq[n]$ the base weight $p^{|B|}$ with $p>0$, and let $Z=\sum_Bp^{|B|}=(1+p)^n$.

**Lemma 6.** Suppose $0<\theta\le1/64$ and $pA\ge512\theta$, and let row $i$ have kept weight at least $1/2$. Then
$$\sum_{B:\ d_i(B)\ge8\theta}p^{|B|}\ \ge\ \frac{Z}{2e^{10D\theta}}.$$

*Proof.* Define the tilted weight $V(B)=p^{|B|}\exp(D\min\{d_i(B),10\theta\})$. Call $B$ *light* if $d_i(B)<8\theta$.

*Sending.* For each light $B$, each column $j$ with $(i,j)$ kept and $E_{ij}\cap B=\varnothing$, and each $h\in E_{ij}$, send mass $V(B)w_{ij}/a_{ij}$ from $B$ to $B\cup\{h\}$. The kept weight of row $i$ is at least $1/2$, and the columns already hit by $B$ have total weight $d_i(B)<8\theta\le1/8$. Summing over $h$ and $j$, each light $B$ sends at least $\frac38V(B)$.

*Receiving.* Fix a column $j$ and a set $C$ that receives mass in this column, say $C=B\cup\{h\}$. Since $E_{ij}\cap B=\varnothing$ and $h\in E_{ij}$, we have $E_{ij}\cap C=\{h\}$. So $h$, and therefore $B=C\setminus\{h\}$, is determined by $C$ and $j$: there is at most one sender per column. By Lemma 3(a), $d_i(C)\le10\theta$. Column $j$ is hit by $C$ and not by $B$, so $d_i(C)-d_i(B)\ge w_{ij}$. The cap $10\theta$ is not active at $B$ or $C$, and hence
$$V(C)=V(B)\,p\,e^{D(d_i(C)-d_i(B))}\ \ge\ V(B)\,p\,e^{Dw_{ij}}\ \ge\ V(B)\,\frac{pA}{a_{ij}},$$
where the last step uses that $(i,j)$ is kept. The mass received in column $j$ is therefore at most $V(C)w_{ij}/(pA)$. Summing over the columns hit by $C$, the total received by $C$ is at most $V(C)d_i(C)/(pA)\le\frac{10\theta}{512\theta}V(C)\le\frac1{32}V(C)$.

*Conclusion.* Total mass sent equals total mass received, so $\frac38\sum_{B\text{ light}}V(B)\le\frac1{32}\sum_BV(B)$. Hence the sets that are not light carry at least half of $\sum_BV(B)$. Since $p^{|B|}\le V(B)\le e^{10D\theta}p^{|B|}$,
$$Z\le\sum_BV(B)\le2\sum_{B\text{ not light}}V(B)\le2e^{10D\theta}\sum_{B\text{ not light}}p^{|B|}.\qquad\square$$

### 4.4 Double counting

From now on let $p=r/(64n)$.

**Lemma 7.** $\displaystyle\sum_{|B|>\lfloor r/2\rfloor}p^{|B|}\le e^{-7r/32}$.

*Proof.* Such $B$ have $|B|\ge r/2$, so $e^{r/4}\le e^{|B|/2}\le2^{|B|}$. Hence $e^{r/4}\sum p^{|B|}\le\sum_B(2p)^{|B|}=(1+2p)^n\le e^{2pn}=e^{r/32}$. $\square$

**Lemma 8.** Assume $r\ge16$, $0<\theta\le1/64$, $pA\ge512\theta$ and $M(1+A/D)\le n/8$. With $X=10D\theta$,
$$\frac1{4e^X}\ \le\ \frac rn+e^{-7r/32}.$$

*Proof.* Let $K(B)$ be the number of rows with $d_i(B)\ge8\theta$. By Lemmas 5 and 6, $\sum_BK(B)p^{|B|}\ge\frac n2\cdot\frac Z{2e^X}$. By Lemma 3(b), $K(B)\le r$ when $|B|\le\lfloor r/2\rfloor$, and always $K(B)\le n$. By Lemma 7 and $Z\ge1$, $\sum_BK(B)p^{|B|}\le rZ+ne^{-7r/32}Z$. Divide by $nZ$. $\square$

**Lemma 9.** Let $r\ge16$, $n\ge64r$ and $v=\min\{r,\ln(n/r)\}$. The conclusion of Lemma 8 implies $v\le32X$.

*Proof.* Let $\ell=\ln(n/r)\ge\ln64\ge4$ and $q=\min\{\ell,\frac7{32}r\}$, so $q\ge\frac72$. The right side in Lemma 8 is at most $2e^{-q}$, so $e^{-X}\le8e^{-q}$ and $X\ge q-\ln8\ge q-3\ge q/7$. Finally $v\le\frac{32}7q$ in both cases of the minimum. $\square$

### 4.5 Small error: $\varepsilon\le1/256$

Here $\theta=4\varepsilon\le1/64$. A scheme with $m=0$ would give the same answers on $\varnothing$ and on a one-element set, which is impossible (see Section 4.6), so $m\ge1$ and $M=4m+2\le6m$.

If $M\ge n/16$, then $m\ge n/96$ and the theorem holds. Otherwise put
$$A=\frac{2^{15}\theta n}{r},\qquad D=\frac{16AM}{n}.$$
Then $pA=512\theta$, and $M(1+A/D)=M+n/16<n/8$. Lemmas 8 and 9 give $v\le32X$ with
$$X=10D\theta=\frac{10\cdot16\cdot2^{15}\,\theta^2M}{r}=\frac{83886080\,M\varepsilon^2}{r}.$$
Therefore $rv/\varepsilon^2\le2684354560\,M\le16106127360\,m<2^{34}m$, which is stronger than required.

### 4.6 Large error: $1/256<\varepsilon\le1/4$

Distinct sets $S,S'$ of size at most $r$ have distinct encodings. Suppose they had the same encoding, and take $i$ in exactly one of them. Query $i$ then has the same answer distribution on both, so its two error probabilities add up to one, while each is at most $1/4$. Hence $2^m\ge\binom nr\ge(n/r)^r$, and $m\ge m\ln2\ge r\ln(n/r)\ge rv$. Since $1/\varepsilon^2<2^{16}$, we get $rv/\varepsilon^2\le2^{16}m$. This completes the proof of Theorem 1. (The Lean proof uses a slightly weaker binomial estimate, which costs a factor of two here.) $\square$

### 4.7 Proof of Theorem 2

*Lower bound.* Let $\ln n\le r\le n^{1-b}$. Then $\ln(n/r)\ge b\ln n$ and $r\ge\ln n\ge b\ln n$, so $\min\{r,\ln(n/r)\}\ge b\ln n$. For $n$ large in terms of $b$ we also have $r\ge\ln n\ge16$ and $n/r\ge n^b\ge64$. Theorem 1 gives $m\ge2^{-40}\min\{n,b\,r\ln n/\varepsilon^2\}\ge2^{-40}b\min\{n,r\ln n/\varepsilon^2\}$.

*Upper bound.* The characteristic vector uses $n$ bits and has zero error. Theorem 1 of [1] gives a scheme with $O(r\log n/\varepsilon^2)$ bits for every $0<\varepsilon\le1/4$. Its query probes one bit chosen by the item and the random coins, so it is a scheme in the sense of Section 2. Take the smaller of the two. $\square$

### 4.8 Formalization

The Lean development is one module, `OneProbeSharpError`. Its correspondence with the text is as follows: `column_loss` and `scheme_expands` (Lemmas 1 and 2), `damage_insert` and `few_targets` (Lemma 3), `reject_column` (Lemma 4), `many_retained` (Lemma 5), `transport` (Lemma 6), `subset_tail` (Lemma 7), `combine_rows` (Lemma 8), `extract_exponent` (Lemma 9), `encode_inj` and `large_error_count` (Section 4.6), and `main` (Theorem 1). The intermediate lemmas are private to the module.

## 5. Limitations and Open Questions

1. **Very small sets.** When $r=o(\ln(n/r))$, Theorem 1 gives only $r^2/\varepsilon^2$, whereas the known upper bound has $r\log n/\varepsilon^2$. The correct order there is open, and $r<16$, including $r=1$, is not covered at all.
2. **Very large sets.** Tightness is claimed only for $r\le n^{1-b}$ with $b$ fixed, where $\ln(n/r)$ and $\ln n$ agree up to a constant.
3. **Constants.** The factor $2^{-40}$ is far from optimized, and the bound can be below one bit at moderate sizes. The result concerns growth rates.
4. **Model.** The encoding is deterministic and a query makes at most one probe. Randomized encodings with average-case guarantees and schemes with two or more probes are outside the theorem.
5. **What is formalized.** Lean checks the lower bound only. The upper bound in Theorem 2 is quoted from [1], and the Lean development contains no separate nonvacuity witness; the characteristic-vector example in Section 2 serves that purpose.

## 6. Provenance, Verification Summary, and References

### 6.1 Provenance and review

This discovery was developed through AI-assisted research and formalization (`review_status: internally-reviewed`). Claim `T1` is verified mechanically by Lean 4 (`v4.36.0` with Mathlib) with zero `sorry` and standard axioms only, and was reviewed through blinded internal refereeing and a literature priority screen. Two peripheral items in that screen were read only as metadata or abstracts. Claim `T2` rests on the short argument in Section 4.7 and on the cited upper bound. No external human peer review or third-party independent reproduction has been performed.

### 6.2 Verification summary

| Claim ID | Kind | Evidence method | Paper anchor |
| :--- | :--- | :--- | :--- |
| `T1` | `theorem` | `lean-formalized` | `#t1` |
| `T2` | `theorem` | `analytical-proof` | `#t2` |

### 6.3 References

1. H. Buhrman, P. B. Miltersen, J. Radhakrishnan, and S. Venkatesh, *Are Bitvectors Optimal?*, SIAM Journal on Computing 31(6):1723–1744, 2002, [doi:10.1137/S0097539702405292](https://doi.org/10.1137/S0097539702405292).
2. B. Bauwens and M. Zimand, *Online matching games in bipartite expanders: applications to bitprobes and dictionaries with non-adaptive probing*, 2026, [arXiv:2609.14559](https://arxiv.org/abs/2609.14559).
