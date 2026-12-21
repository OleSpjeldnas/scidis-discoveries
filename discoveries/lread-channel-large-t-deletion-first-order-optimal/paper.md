# First-order deletion codes for the large-deletion read channel

## Abstract

We prove existence of codes with first-order redundancy coefficient equal to the number of adversarial read deletions when that number exceeds half the window length and is at most the window length minus two. The existential theorem is formalized in Lean. Efficient encoding and decoding remain open.

## 1. Problem, Prior Work, and Contribution

An overlapping-window reader reports consecutive length-$\ell$ strings. Deleting one report leaves information in the adjacent windows. When several reports disappear together, the remaining windows can admit different reconstructions. Xie and Chen (Theorem 9) establish a converse with leading coefficient $t$ for $t$ deletions. Ye and Ge characterize periodic losses and achieve the leading coefficient $t$ for $t\le\ell/2$. We address the complementary range below $\ell-1$.

## 2. Setup, Definitions, and Assumptions

Fix an alphabet of size $q$, boundary words $u,v$ of length $\ell$, and a message word $x$ of length $n$. The read vector consists of the $n+\ell+1$ length-$\ell$ windows of $uxv$ in their original order. A received vector is any ordered sublist of length $n+\ell+1-t$. Two words are confusable if their sets of received vectors intersect. A code is a duplicate-free list of length-$n$ words with no confusable pair.

## 3. Main Results

<a id="t1"></a>

**T1.** For $q\ge2$, $\ell\ge5$, and $\ell/2<t\le\ell-2$, every pair of fixed boundary words admits a single code family $C_n$ such that for each integer $k\ge1$ and all sufficiently large $n$,
$$q^{nk}\le |C_n|^k n^{tk+1}.$$
The threshold for $n$ may depend on $k$. Taking logarithms and dividing by $k$ bounds the redundancy above by $(t+1/k)\log_q n$, giving an upper bound of $t\log_q n+o(\log n)$.

## 4. Method, Construction, and Evidence

Put $K=\lfloor\log_2 n\rfloor+1$. The proof collapses maximal short-period runs to cores and records their lengths in order. The constraint $2\lceil t/2\rceil\le\ell-1$ provides the overlap used in the periodicity arguments. The aperiodicity restriction discards words with long periodic windows in the original or collapsed word. Counting by the start and the initial period of a window leaves a constant fraction of all words.

The proof colors the surviving words with two checks. One is a bounded-window integer checksum of the collapsed word. The other adds a collapse-dependent offset to a product of distinct primes raised to the corresponding recorded lengths and reduces modulo a chosen prime. In the collapse-preserving cases, common factors cancel. The remaining products each contain at most $t$ prime factors counted with multiplicity, so their magnitudes are below the modulus. Unique factorization then distinguishes unequal length profiles. The checksum handles the pairs for which a bounded change of the collapse is sufficient for separation.

For remaining confusable pairs, the localized bursts give a bound of order $n^t$ on the number of candidate neighbors per word. The equal-collapse and unequal-collapse cases are treated separately. For equal collapses, collision primes divide the difference of the two products. The proof bounds their number using the total length of the exponent vector and the lower bound on each prime. For unequal collapses, the offset values are assigned greedily to bound remaining collisions. The interval for the modulus starts at $p_{n+2\ell}^tK^4$, where $p_j$ is the $j$th prime, and ends at 64 times that value. The prime count in this interval and the collision bound together allow a choice with fewer residual edges than a fixed fraction of surviving words. Removing one endpoint per residual edge and taking a largest color class leaves at least a constant times $q^n/[n^t(1+\log n)^{t+4}]$ words. This is sufficient for the power inequality for each fixed $k$. The linked proof gives the case hypotheses and arithmetic bounds in the collapse, burst, prime-product and final assembly modules.

## 5. Limitations and Open Questions

The choice of modulus, offset and surviving class is existential. The code may depend on the known boundaries. The proof covers deletion only and leaves $t=\ell-1$ open. The converse is supplied by prior work. The priority search capped secondary citations and could not inspect five relevant works. No separate nonvacuity fixture was configured. For example, the theorem's hypotheses admit $q=2$, $\ell=5$, $t=3$.

## 6. Provenance, Verification Summary, and References

The project used AI to develop the construction and formal proof. The claim links to the Lean declaration and was internally reviewed by two model referees. The prose explains the construction and the asymptotic interpretation of the formal inequality.

### References

- Huiling Xie and Zitan Chen. *First-order optimal codes for an adversarial nanopore channel*. [arXiv:2601.21236v3](https://arxiv.org/abs/2601.21236v3).
- Zuo Ye and Gennian Ge. *Deletion-Correcting Codes for the ℓ-Symbol Read Channel*. [arXiv:2606.26434v1](https://arxiv.org/abs/2606.26434v1).
