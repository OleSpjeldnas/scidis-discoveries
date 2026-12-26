# How much can one edit increase the number of cyclic BWT runs?

## Abstract

Write $r$ for the number of runs in the cyclic Burrows–Wheeler transform of a word of length $n$. For $r\ge2$, a single edit leaves at most $12000r\log n/\log r$ runs. We count changes of letter across several insertion positions together whenever they belong to the same old run and length scale. The resulting bound excludes logarithmic multiplicative growth as $r$ tends to infinity.

## 1. Problem, Prior Work, and Contribution

Giuliani et al. [1, p. 29] ask whether one edit can multiply the run count by $\Omega(\log n)$ along a family with $r\to\infty$. They also ask whether the increase can exceed every fixed multiple of $r$ along such a family. These questions differ when $r$ grows slowly. Theorem T2 answers the first negatively. Corollary C1 restricts the second to subpolynomial growth of $r$.

The key estimate is Lemma 5. Counting long links separately at each insertion position would charge the number of length scales twice. Grouping by original run lets us pay for those scales only once.

## 2. Setup, Definitions, and Assumptions

Sort all $n$ cyclic rotations of $T$ lexicographically with multiplicity. Read their final letters in order without adding a sentinel. Count maximal constant blocks linearly, keeping the two ends separate. Equal rotations contribute identical letters. Both words use a common linearly ordered alphabet, which may vary between instances. Only finitely many letters occur in any pair.

**Conventions.** Strings are indexed from 0, and $x[i:j]$ is the factor at positions $i,\dots,j-1$. A string $x$ has *period* $p\ge1$ if
$x[i]=x[i+p]$ whenever both sides exist; so $|x|$ is a period of a finite $x$. A finite $x$ has a border (a proper prefix that is also a suffix) of
length $\ell$ iff it has period $|x|-\ell$. We use the Fine–Wilf theorem: a string of length at least $p+q$ with periods $p,q$ has period
$\gcd(p,q)$. The *cylinder* of a finite word $x$ is the set of infinite strings with prefix $x$. It is an interval in lexicographic
order: if $y\le z\le y'$ and $y,y'$ start with $x$, so does $z$.

For completeness, the stated periodicity fact follows by induction on $p+q$. Order the periods so $p\le q$. Equality is immediate. Otherwise the prefix obtained by dropping the last $p$ letters has periods $p$ and $q-p$, since positions $i$ and $i+q-p$ in that prefix both agree with $i+q$ in the word. Its length is at least $q$, so induction gives period $\gcd(p,q-p)$. The last $p$ letters copy the preceding $p$ letters, preserving this period since it divides $p$.

## 3. Main Results

<a id="t1"></a>
### T1. Uniform bound

**Theorem.** Let $T$ be a word of length $n\ge2$ over any linearly ordered alphabet with $r=r(T)\ge2$, and let $T'$ be obtained
from $T$ by one insertion, deletion or substitution of a letter. Then
$$
r(T')\;\le\;12000\; r(T)\,\frac{\log n}{\log r(T)} .
$$

<a id="t2"></a>
### T2. Growing run counts

For a sequence of single edits with $r\to\infty$, the quotient $r(T')/(r\log n)$ tends to zero. Both the edit and the alphabet may vary with the sequence index.

<a id="c1"></a>
### C1. Polynomial threshold

For $c>0$ and $n\ge2$, if $r\ge n^c$, then $r(T')/r\le12000/c$. Consequently $r(T')-r=\omega(r)$ requires $r=n^{o(1)}$.

## 4. Method, Construction, and Evidence

### 4.1. Reduction to inserted rows

**Set-up.** Rotating a word does not change $r$. So we may rotate and assume $T=Ua$, $T'=Ub$, where each of $a,b$ is empty or one letter. Let
$m=|U|\in\{n-1,n\}$, so $m\ge1$. We identify a rotation $x$ with its *key* $x^\infty$. For words of equal length the orders of $x$ and $x^\infty$ agree, and
equal keys mean equal rotations. The *color* of a rotation (row) is its last letter, i.e. the letter cyclically preceding its start. Rows of one word
with equal keys have equal colors, so the order among ties does not affect the last column. *Shifting* a row of $T$ (an *old row*) forward by
$t\ge0$ letters gives an old row; for $t\ge1$ its color is the $t$-th letter of the original key.

Let $V=(aU)^\infty$ and $X=(bU)^\infty$. Reversing the order of the alphabet reverses the order of distinct rows of both words, so it reverses both last
columns and preserves $r(T),r(T')$. Hence we may assume
$$X\le V .$$
For $1\le d<m$ let $s_d$ be the suffix of $U$ of length $d$ and $c_d$ the letter preceding it in $U$. The rotation of $T$ starting at this suffix has
key $s_dV$, the one of $T'$ has key $k_d:=s_dX\le s_dV$, and both have color $c_d$. Apart from the $k_d$, $T'$ has at most two rows (starting
at $U$ and, if $b$ is nonempty, at $b$). All lengths $d,e,\dots$ below lie in $[1,m)$, so they are $<n$.

**Slots.** List the old rows in sorted order and let $Y_l$ be the key of row $l$. The *slot* $l_d$ is the index of the first old row with key $\ge k_d$. It exists because
$s_dV\ge k_d$ is an old key. Slots are monotone: $k_d\le k_e$ implies $l_d\le l_e$, and equal keys have equal slots. Insert all $k_d$ into the old
list, each immediately before row $l_d$; insertions in a common slot are ordered by key, ties by increasing $d$. We call this order (key, then $d$) *the key order*.
Afterwards delete all old rows and insert the at most two missing rows of $T'$. The result is the sorted list of $T'$. Deleting rows does not increase the number of
runs, and each of the last two insertions increases it by at most 2.

All old rows from row $l_d$ up to the row $s_dV$ have keys in $[s_dX,s_dV]$, so they start with $s_d$. In particular

* (1.0) $s_d$ is a prefix of $Y_{l_d}$.

**Mismatches.** Call $d$ a *mismatch* if $c_d$ differs from the color of row $l_d$, and a *match* otherwise. *Runs* are the maximal color runs of the old
list; there are $r$ of them. For a run $R$ let $Z_R$ be the key of its last row. We say that $d$ *lies in* $R$ if row $l_d$ belongs to $R$; then
$k_d\le Y_{l_d}\le Z_R$. Let $d$ be a mismatch lying in $R$. The row $s_dV$ is not before row $l_d$ and has color $c_d$, which is not the color of $R$, so it
comes after all of $R$. Therefore

* (1a) every old row from $l_d$ to the end of $R$ starts with $s_d$; in particular $s_d$ is a prefix of $Z_R$;
* (1b) every old row with key in $[k_d,Z_R]$ has the color of $R$. (Such a row has index at least $l_d$, and it is in $R$ or has the same key as the last
  row of $R$, hence the same color.)

**Counting.** A slot is *active* if it receives a mismatch. Let $S$ be the number of active slots. A non-active slot receives only letters equal to the color of the row right after
it and adds no run. A *color link* is a pair of insertions that are consecutive in a common slot and have different colors; let $M$ be
their number. They occur only in active slots. An active slot with $t$ color links receives $t+1$ blocks of equal letters and adds at most $t+2$ runs. Hence
$$
r(T')\le r+2S+M+4. \tag{1}
$$
In each run $R$, choose the least mismatch of every active slot of $R$, order the chosen lengths increasingly, and call consecutive pairs *slot links*. A run with
$x\ge1$ active slots has $x-1$ slot links, so
$$
S\le r+\#\{\text{slot links}\}. \tag{1$'$}
$$
Each length lies in one slot and one run. So it is an endpoint of at most two color links and of at most two slot links.

**The basic equation.** Let $d<e$ be such that $s_d,s_e$ are prefixes of a common string. Then $s_d$ is a prefix and a suffix of $s_e$, and with the *shift* $h=e-d$
$$
s_e=s_d\,s_h . \tag{2}
$$
By (1.0) this applies to every color link, and by (1a) to any two mismatches lying in one run. For links we always write $d<e$ for the endpoints and $h=e-d$.

### 4.2. Uniqueness of shifts

A *move* is a pair $d<e$ of mismatches lying in the same run but in distinct slots. Every slot link is a move.

**Lemma 1.** For each $h\ge1$ there is at most one move of shift $h$ (over all runs together).

*Proof.* Let $(d,e)$ be a move of shift $h$ in a run $R$. By (2), $k_e=s_ds_hX$, so $k_d,k_e$ compare as $X,s_hX$. These differ since equal keys have equal slots. Which of the two
cases below holds depends only on $h$.

*Case $X<s_hX$.* Then $l_d<l_e$, so $k_d\le Y_{l_d}<k_e$. By (1.0), $Y_{l_d}=s_dY$ with $X\le Y<s_hX$.

*Case $X>s_hX$.* Then $l_e<l_d$, so $k_e\le Y_{l_e}<k_d$. By (1.0), $Y_{l_e}=s_eY=s_ds_hY$ with $X\le Y$ and $s_hY<X$.

Suppose there are two moves of shift $h$. They have different smaller endpoints; call them $(d,e)$ in $R$ and $(d',e')$ with $d<d'$, and let $t=d'-d\ge1$. In the first case apply
the above to $(d',e')$: there is an old row $s_{d'}Y$ with $X\le Y<s_hX$. Shifting it by $t$ gives an old row $s_dY$ whose color is the letter before the suffix $s_d$ of $s_{d'}$, i.e. $c_d$. Its
key satisfies $k_d\le s_dY<s_ds_hX=k_e\le Z_R$. By (1b) for the mismatch $d$ it has the color of $R$, but $c_d$ is not that color, a contradiction. In the second case there is an old row $s_{e'}Y$
with $X\le Y$, $s_hY<X$. Shifting by $t=e'-e$ gives an old row $s_eY$ of color $c_e$ with $k_e\le s_eY=s_ds_hY<s_dX=k_d\le Z_R$. This contradicts (1b) for the mismatch $e$. $\square$

**Lemma 2.** At most one color link has a given shift.

*Proof.* Suppose $(d,e)$ and $(d+t,e+t)$ with $t\ge1$ are color links of shift $h$. By (2), $s_{e+t}=s_{d+t}s_h$, so $s_{e+t}$ and $s_{d+t}$ have the same letter at index $t-1$. These letters are $c_e$ and
$c_d$. But $c_d\ne c_e$. $\square$

### 4.3. Short links

Fix an integer $B\ge4$ and put
$$
L=1+\lfloor\log_Bn\rfloor,\qquad G=8B^2(1+\lfloor\log_2n\rfloor).
$$
A link is *long* if $e\ge4Bd$ and *short* otherwise. Let $\pi(t)$ be the least period of $s_t$, so $1\le\pi(t)\le t$. It is nondecreasing: let $t<t'$; if $\pi(t')\le t$ then
$\pi(t')$ is a period of the suffix $s_t$ of $s_{t'}$, and otherwise $\pi(t)\le t<\pi(t')$.

Put short links of each kind (color, slot) into *groups* $(D,j)$, where $D$ is a power of two, $D\le d<2D$, and $jD/B\le h<(j+1)D/B$. Since $h<4Bd<8BD$ we have $0\le j<8B^2$, so there are at
most $G$ groups of each kind.

**Lemma 3.** A group contains at most five color links. A group contains at most two slot links with $\pi(e)\le(B/2)\pi(d)$.

*Proof.* We may assume that the group has at least two links. By Lemmas 1 and 2 their shifts are distinct. Place $U$ on the integer line so that it ends at coordinate $0$
(occupying $[-m,0)$).

*The local period.* By (2), for each link of the group a copy of $s_d$ ends at $-h$, and so does a copy of its suffix $s_D$. Two of these copies of $s_D$ are at a distance $q$ with $1\le q<D/B$, so $s_D$ has
period $q$. Hence $p:=\pi(D)<D/B\le D/4$.

*Common left end.* For each shift $h$ of the group, extend the copy of $s_D$ ending at $-h$ to the left inside $U$ as long as the period $p$ persists, and let $[-F_h,-h)$ be the resulting interval. If two intervals carry strings of
period $p$ and overlap in at least $p$ positions, their union has period $p$. Two of our copies of $s_D$ overlap in more than $D-D/B\ge\frac34D>p$ positions. So for shifts $h<h'$ of the group, $[-F_h,-h)\cup[-h'-D,-h')$ and
$[-F_{h'},-h')\cup[-h-D,-h)$ have period $p$. By maximality $F_h\ge F_{h'}$ and $F_{h'}\ge F_h$. So all $F_h$ equal one number $F$.

*Backward agreement.* Let $b_0$ be the largest length such that $s_{b_0}$ has period $p$; $b_0\ge D$. For a shift $h$ of the group let $g_h$ be the largest $g$ with $h+g\le m$ and
$U$ equal on $[-g,0)$ and $[-h-g,-h)$. The two $p$-periodic stretches ending at $0$ and at $-h$ have lengths $b_0$ and $F-h$, and their last $D\ge p$ letters agree, so they agree (aligned at the right ends) on the
length $\min(b_0,F-h)$. If $b_0\ne F-h$, then
$$g_h=\min(b_0,F-h).$$
Indeed, the shorter stretch cannot be continued to the left with period $p$: either it reaches the start of $U$, or the next letter breaks the period. The longer stretch does continue. In the first case the shorter stretch is the one ending at $-h$
(if it were the one ending at $0$, then $m=b_0<F-h\le m-h$, which is absurd), so $F=m$ and the agreement stops because $U$ ends. In the second case the next letters differ. The equality $b_0=F-h$ holds for at most one shift $h$, hence for at most one link of the group; call it *exceptional*. By (2),
$d\le g_h$. So for every nonexceptional link
$$
d\le b_0,\qquad e=d+h\le F. \tag{3.1}
$$

*Color links.* The letter before the copy of $s_d$ ending at $0$ is $c_d$. The letter before the copy ending at $-h$, which starts at $-e$, is $c_e\ne c_d$. So $g_h=d$, and a nonexceptional color link has $d=b_0$ or $e=F$. Each of the lengths $b_0,F$ is an endpoint of at
most two color links. Together with the exceptional link there are at most five.

*Slot links.* Let $(d,e)$ be a nonexceptional slot link with $\pi(e)\le(B/2)\pi(d)$. By (3.1) $s_d$ has period $p$, and $\pi(d)\ge\pi(D)=p$, so $\pi(d)=p$. Let $q=\pi(e)$. Then $q\le(B/2)p<D/2$. The word $s_D$ has periods $p$ and $q$ with $p+q\le D$. By
Fine–Wilf it has period $\gcd(p,q)$, and minimality of $p$ gives $p\mid q$. The word $s_e$ has period $q$, and its last $q$ letters lie in $s_D$, which has period $p\mid q$. So $s_e$ has period $p$. By (2) $s_e$ has the border
$s_d$, hence period $h$; as $|s_e|=d+h\ge p+h$, Fine–Wilf gives $s_e$, and thus $s_D$, the period $\gcd(p,h)$. By minimality $p\mid h$.

Let $P=s_e[d:d+p]$. For $0\le i\le h/p$ the suffix of $s_e$ of length $d+ip$ equals the prefix of $s_e$ of that length, since $p\mid e-(d+ip)$. So $s_{d+ip}=s_dP^i$ and $k_{d+ip}=s_dP^iX$. These keys are monotone in $i$, in the
direction given by comparing $X$ with $PX$. So the slots of the lengths $d+ip$ are monotone in $i$ and lie between $l_d$ and $l_e$. Hence all these lengths lie in the run $R$ of the link. For $0\le i<h/p$ the color $c_{d+ip}$ is the letter of $s_e$ at index $h-ip-1$. These
indices are congruent mod $p$, so all these colors equal $c_d$, which is not the color of $R$. So all lengths $d,d+p,\dots,e$ are mismatches lying in $R$. As $l_d\ne l_e$, two consecutive ones lie in distinct slots and form a move of shift $p$ with both endpoints in
$[d,e]$.

By Lemma 1 there is only one move of shift $p$, and $p=\pi(D)$ is the same for the whole group. This move determines $R$. The intervals $[d,e]$ of the slot links of $R$ have pairwise disjoint interiors, so only one of them contains both endpoints of the move. So there is at most one
nonexceptional slot link of the kind considered, and at most two in total. $\square$

**Consequences.** Along the slot links of one run the lengths increase. A long link multiplies the length by at least $4B$, so a run has at most $\log_{4B}n\le L$ long slot links. A link with
$\pi(e)>(B/2)\pi(d)$ multiplies the nondecreasing quantity $\pi\in[1,n]$ by more than $B/2\ge\sqrt B$, so a run has at most $\log_{B/2}n\le2\log_Bn\le2L$ such links. By Lemma 3 all other slot links number at most $2G$. With (1$'$),
$$
S\le r(1+3L)+2G,\qquad \#\{\text{short color links}\}\le5G. \tag{3}
$$

### 4.4. The separation property

**Lemma 4.** Let $\mathcal L\subset[1,m)$ be a set of lengths such that all $s_d$, $d\in\mathcal L$, are prefixes of one string $Y$. Let $H\ge1$ be an integer. Keep only the *small* lengths $d\le H$ and the *large* lengths
$d\ge4H$ of $\mathcal L$, and list them in key order. Then neighbours in this list belong to different classes at most eight times.

The lengths in $\mathcal L$ need not lie in one slot; only the common string $Y$ is used.

*Proof.* We may assume that both classes occur. Call a pair of neighbours of different classes a *change*. Let $t\ge4H$ be the least large length and $\sigma=s_t$. All large $s_e$ are prefixes of $Y$ of length at least $t$, so they start with $\sigma$, and all large keys
lie in the cylinder of $\sigma$. The list is therefore: small keys below the cylinder, keys in the cylinder, small keys above it. At most two changes occur at the two ends of the cylinder. Call a small length *inside* if its key is in the cylinder. If at most one is inside, there are at most two changes within the
cylinder. Otherwise let $a<a+p$ be the two least small lengths inside; $a+p\le H$.

*Preliminaries.* For every small $d$ inside, $k_d=s_dX$ starts with $\sigma$, so $\sigma[0:d]=s_d$ and $\sigma[d:t]=X[0:t-d]$. Taking $d=a$ and $d=a+p$ shows that $X[0:t-a]$ has period $p$. As $t-a\ge3H>p$, we get
$$X[0:t-a]=A[0:t-a],\qquad A:=(X[0:p])^\infty .$$
We say that a shift $x\ge0$ *preserves* $A$ if $A[i+x]=A[i]$ for all $i\ge0$. Because $A$ has period $p$, it suffices that $A[i_0+x:i_0+x+p]=A[i_0:i_0+p]$ for some $i_0\geq 0$.

* (4a) For small $d$ inside, the shift $d-a$ preserves $A$: $A[d-a:t-a]=\sigma[d:t]=X[0:t-d]=A[0:t-d]$ and $t-d\ge3H>p$.
* (4b) The last $p$ letters of $\sigma$ are $A[0:p]$: $\sigma=s_t$ ends with $s_{a+p}$, which is also a prefix of $\sigma$, and the last $p$ letters of $s_{a+p}$ are $\sigma[a:a+p]=X[0:p]$.

Let $\rho=s_aA$. It starts with $s_aX[0:t-a]=\sigma$. For small $d$ inside, $\rho$ starts with $s_d$ and continues with $A[d-a],A[d-a+1],\dots$, so by (4a) $\rho=s_dA$.

*If $X=A$*, all small keys inside equal $\rho$. By the tie rule large lengths with the same key come after all of them, so the small ones are consecutive, and there are at most two changes within the cylinder.

*If $X\ne A$*, let $u$ be the first index with $X[u]\ne A[u]$. For small $d$ inside, $k_d=s_dX$ first differs from $\rho=s_dA$ at index $d+u$, where it has the letter $X[u]$ instead of $A[u]$. So all small keys inside are on the same side of
$\rho$. Split the large lengths into two types.

*Type 1: $s_e$ is a prefix of $\rho$.* As $s_e$ ends with $\sigma$, (4b) gives $A[e-p-a:e-a]=A[0:p]$, where $e-p-a\ge0$. So the shift $e-p-a$, and hence $e-a$, preserves $A$, and $\rho=s_eA$. Thus $k_e$ first differs from $\rho$ at index
$e+u$, again with $X[u]$ instead of $A[u]$. So $k_e$ is on the same side of $\rho$ as the small keys inside. It differs from $\rho$ later than each of them, so it lies strictly between $\rho$ and each of them.

*Type 2: $s_e$ is not a prefix of $\rho$.* All these $s_e$ are prefixes of $Y$. So they first differ from $\rho$ at the same index $v$, the first index where $Y$ and $\rho$ differ, and with the same letter $Y[v]$. Let $d$ be small and inside. If $d+u<v$, the order of $k_d$ and $k_e$ is decided at index $d+u$
by $X[u]$ against $A[u]$. If $d+u>v$, it is decided at index $v$ by $\rho[v]$ against $Y[v]$. In both cases $k_d$ is below all type 2 keys or above all of them. The case $d+u=v$ occurs for at most one $d$.

So, apart from at most one exceptional small length, the small lengths inside split into those below all type 2 keys and those above all type 2 keys. All of them lie on the same side of all type 1 keys. Hence no large key lies between two members of the same part. So the small lengths inside form at most three
blocks (maximal sets of consecutive small entries), which cause at most six changes. In total there are at most $2+6=8$. $\square$

**Remark (filtering).** If two entries are neighbours in a list, they remain neighbours after other entries are removed. So if $d,e$ are neighbours in the key order of some set $\mathcal M$ of lengths, $\{d,e\}\subseteq\mathcal L\subseteq\mathcal M$, $\mathcal L$ satisfies the
hypothesis of Lemma 4, and $d\le H$, $e\ge4H$, then the pair is one of the at most eight changes for $(\mathcal L,H)$.

### 4.5. Long color links

**Lemma 5.** There are at most $16S+33rL$ long color links.

*Proof.* Let $(d,e)$, $d<e$, be a long color link, $l$ its slot, $R$ the run of row $l$, and $Z=Z_R$. Let $H$ be the least element of $\{1,B,B^2,\dots\}$ with $H\ge d$. Then
$$
d\le H\le Bd,\qquad 4H\le4Bd\le e<n .
$$
So $d$ is small and $e$ is large for $H$, and $H$ takes at most $L$ values. Let $\Lambda_l\in\{0,1,\dots,\infty\}$ be the length of the longest common prefix of $Y_l$ and $Z$. By (1.0) and (1a),
$$
\text{every mismatch in slot } l \text{ has length at most } \Lambda_l. \tag{5.1}
$$
Since $c_d\ne c_e$, at least one of $d,e$ is a mismatch.

**Case I: $\Lambda_l<4H$.** Then $e\ge4H>\Lambda_l$ is a match by (5.1), so $d$ is a mismatch and $1\le d\le\Lambda_l$. Hence $\Lambda_l/4<H\le Bd\le B\Lambda_l$. The interval $(\Lambda_l/4,B\Lambda_l]$ has end ratio $4B\le B^2$, so it contains at most two
powers of $B$. The interval depends only on the slot. For each of these $H$ apply Lemma 4 with $\mathcal L=\mathcal M$ the set of all lengths in slot $l$; all $s$-words are prefixes of $Y_l$ by (1.0). This gives at most eight links for each $H$. So Case I contributes at most $16$ links per
active slot, at most $16S$ in total.

**Case II: $\Lambda_l\ge4H$.** Fix a run $R$ and a value $H$. We show that at most $33$ links with these $R,H$ are in Case II. Let $Q=Z[0:4H]$, which depends only on $R,H$. In Case II also $Y_l[0:4H]=Q$. Since $s_e$ is a prefix of $Y_l$ with $e\ge4H$, the key $k_e$ is in the cylinder of $Q$.

Let $\mathcal K$ be the set of all lengths lying in $R$, in key order. As slots are monotone in the key, this list is the concatenation of the lists of the slots of $R$. So $d,e$ are neighbours in $\mathcal K$.

*II.1: $k_d$ is not in the cylinder of $Q$.* Every key of $\mathcal K$ is at most $Z$, and $Z$ is in the cylinder, which is an interval. So the keys of $\mathcal K$ in the cylinder form a final segment of $\mathcal K$. The pair $d,e$ crosses its boundary, and only one pair of neighbours does. This gives at most **1** link.

In the remaining cases $d$ belongs to
$$
\mathcal D=\{x\le H:\ x\text{ lies in }R\text{ and }k_x\text{ is in the cylinder of }Q\}.
$$
For $x\in\mathcal D$, $s_x$ and $Q$ are prefixes of $k_x$ and $x\le4H$. So $s_x$ is a prefix of $Q$, hence of $Z$, whether or not $x$ is a mismatch.

*II.2: $d\in\mathcal D$ and $e$ is a mismatch.* Apply Lemma 4 and the filtering remark with $\mathcal M=\mathcal K$ and
$\mathcal L=\mathcal D\cup\{x\ge4H:x\text{ a mismatch lying in }R\}$. All $s$-words of $\mathcal L$ are prefixes of $Z$: for $\mathcal D$ as just shown, for the others by (1a). This gives at most **8** links, over all slots of $R$ together.

*II.3: $d\in\mathcal D$ and $e$ is a match.* Then $d$ is a mismatch in $\mathcal D$. By the claim below, the mismatches in $\mathcal D$ occupy at most three slots. In each of these slots Lemma 4, for $H$ and the set of all lengths in the slot, gives at most eight links. This gives at most **24** links.

**Claim.** The mismatches in $\mathcal D$ occupy at most three slots.

*Proof of the claim.* Assume $|\mathcal D|\ge2$ and let $a<a+p$ be its two least elements; $a+p\le H$. For $x\in\mathcal D$, $k_x=s_xX$ starts with $Q$, so $Q[x:4H]=X[0:4H-x]$. As in Lemma 4 (with $Q,4H$ in place of $\sigma,t$), the choices $x=a,a+p$ show that $X[0:4H-a]$ has period
$p$, so it equals $A[0:4H-a]$ with $A=(X[0:p])^\infty$. For every $x\in\mathcal D$, $A[x-a:4H-a]=Q[x:4H]=X[0:4H-x]=A[0:4H-x]$ with $4H-x\ge3H>p$, so the shift $x-a$ preserves $A$. Let $q$ be the least period of the infinite string $A$. The shifts preserving $A$ are the
multiples of $q$. Hence $q\mid x-a$ for all $x\in\mathcal D$.

Let $g=\max\mathcal D=a+Nq$, $N\ge1$, and $P=A[0:q]$. As $g\le H$ and $Q$ starts with $s_g$ and with $s_aX[0:4H-a]$, we get $s_g=s_aA[0:g-a]=s_aP^N$. So $s_g$ has the prefix $s_a$. It also has the suffix $s_a$, so it has period $g-a=Nq$. Its last $Nq$ letters are
$P^N$. Hence $s_g$ is a suffix of a power of $P$, and in particular it has period $q$. Let $0\le i\le N$. The word $s_{a+iq}$ is a suffix of $s_g$, hence of a power of $P$. The word $s_aP^i$ is also a suffix of a power of $P$, because $s_a$ is. Both have length $a+iq$, so
$$
s_{a+iq}=s_aP^i,\qquad k_{a+iq}=s_aP^iX .
$$
These keys are monotone in $i$ (compare $X$ with $PX$). So the slots of the lengths $a+iq$ are monotone in $i$ and lie between $l_a$ and $l_g$. As $a,g$ lie in $R$, all $a+iq$ lie in $R$. For $0\le i<N$, $c_{a+iq}$ is the letter of $s_g$ at index
$(N-i)q-1$. As $s_g$ has period $q$, all these colors equal one letter $\gamma$.

Every element of $\mathcal D$ is one of the $a+iq$, $0\le i\le N$. If $\gamma$ is the color of $R$, all of them except possibly $g$ are matches, and the claim holds. Otherwise $a,a+q,\dots,a+(N-1)q$ are mismatches lying in $R$. Two consecutive ones in distinct slots form a move of shift $q$. By Lemma 1 there is at most one such pair. As the slots
are monotone in $i$, these $N$ lengths occupy at most two slots, and $g$ adds at most one. This proves the claim.

So Case II contributes at most $1+8+24=33$ links for each of the at most $rL$ pairs $(R,H)$. $\square$

### 4.6. Conclusion

By (3) and Lemma 5, $M\le5G+16S+33rL$. Inserting this and then $S\le r(1+3L)+2G$ in (1) gives, for every integer $B\ge4$,
$$
r(T')\le r+18S+33rL+5G+4\le19r+87rL+41G+4. \tag{4}
$$
Let $B=\max(4,\lceil r^{1/4}\rceil)$, so $r^{1/4}\le B\le4r^{1/4}$, and let $\lambda=\log n/\log r$. As $2\le r\le n$, $\lambda\ge1$. Then
$$
L\le1+\frac{\log n}{\log r^{1/4}}=1+4\lambda\le5\lambda .
$$
The function $\log_2x/\sqrt x$ on $x\ge1$ has its maximum $2/(e\ln2)<1.07$ at $x=e^2$. With $1+\log_2n\le2\log_2n$,
$$
G\le8\cdot16\sqrt r\,(1+\log_2n)\le256\sqrt r\,\log_2n=256\,\lambda\sqrt r\,\log_2r\le274\,\lambda r .
$$
Substituting in (4) and using $\lambda r\ge1$, $\lambda\ge1$,
$$
r(T')\le(19+87\cdot5+41\cdot274+4)\,\lambda r=11692\,\lambda r\le12000\;r\,\frac{\log n}{\log r}.
$$
No constant depends on the alphabet, the word or the edit. This proves the theorem. $\square$

**Proof of T2.** Write $n_k=|T_k|$ and $r_k=r(T_k)$. Since $n_k\ge r_k\to\infty$, both logarithms are eventually positive. By T1,
$$
0\le\frac{r(T'_k)}{r_k\log n_k}\le\frac{12000}{\log r_k}\longrightarrow0.
$$
This excludes any fixed positive lower bound on the normalized ratio.

**Proof of C1.** The threshold implies $r>1$ and $\log r\ge c\log n$. Substitute in T1. If the additive increase divided by $r$ tends to infinity, then so does $r(T')/r$. For each fixed $c>0$ the threshold can therefore hold only finitely often. Thus $0\le\log r/\log n\to0$.

## 5. Limitations and Open Questions

The bound is one-sided and the constant 12000 is unoptimized. Tightness for intermediate growing run counts remains unknown. In particular, a superlinear additive increase for unbounded subpolynomial run counts remains open here. The argument covers one edit and the sentinel-free cyclic transform. It gives no guarantee for index space under realistic updates.

Priority remains unverified. The study accepted a waiver for two inaccessible full texts (DOIs 10.4230/OASIcs.Manzini.1 and 10.3390/math13071070). It subsequently documented a direct reading of the first and a separate HTML reading of the second. The independent check remained incomplete for the second. No priority claim relies on either work.

Both internal reviewer families also contributed to the written argument. Their reviews offer limited independence. The primary correctness evidence for T1 and T2 is kernel verification.

## 6. Provenance, Verification Summary, and References

The proof develops an earlier polynomial-threshold argument by refining the long-link count. The accompanying Lean sources implement the stronger bound. The original clean replay checked both declarations and a Boolean witness with only the standard axioms listed in the verification guide. The polynomial and additive deductions in C1 are analytical. The public sources match the checked module digests. The repository verifier can rebuild them using the bundled Lake workspace.

### References

[1] Sara Giuliani, Shunsuke Inenaga, Zsuzsanna Lipták, Giuseppe Romana, Marinella Sciortino and Cristian Urbina. [Bit catastrophes for the Burrows-Wheeler Transform](https://arxiv.org/pdf/2404.10426v2#page=29), arXiv:2404.10426v2, Conclusion, p. 29.
