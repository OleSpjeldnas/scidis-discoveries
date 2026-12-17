# α-LDCP, the binary locally dense code recognition problem, is Π₂ᵖ-complete for every rational α ∈ (1/2, 1)

**Slug:** `binary-locally-dense-code-pi2-complete` · **Category:** `Research Result` · **Published:** `2026-12-17` · **Version:** `1.0.0`

## Abstract

We prove that, for every fixed rational α ∈ (1/2, 1), the problem α-LDCP is Π₂ᵖ-complete. An instance is a binary linear code C with a centre vector s, a distance threshold ℓ, and a linear read-out T. It is accepted iff (1) every nonzero codeword has weight at least ℓ, and (2) for every value u of the read-out, some vector of the coset s + C of weight at most αℓ has read-out u. Membership in Π₂ᵖ is a direct ∀∀∃ formula. Hardness is a deterministic polynomial-time many-one reduction from McLoughlin's Π₂ᵖ-complete binary covering-radius problem. The reduction uses a *degree-t one-hot tensor gadget*. Its coset floor is exact, with every vector of the coset v₀ + C_gad of weight at least Rᵗ. Its minimum distance is at least 2(1 − θᵗ)Rᵗ with θ = 65/128, which is proved from Reed–Muller duality, alternating forms and a small-bias row multiset. Taking t = 2 recovers the known ratio of about 2/3, and t ≥ 4 reaches every ratio above 1/2. The proof is written by hand and is not machine-checked. A finite census, which uses idealized replicated rows in its end-to-end part, supports it as sanity evidence only.

## 1. Problem, Prior Work, and Contribution

### 1.1 Problem statement

A binary code is *locally dense* if it has large minimum distance, yet around a centre s outside the code the coset s + C contains vectors of weight only slightly more than the minimum distance, in every "direction" a linear read-out T can ask about. Deciding whether a given code has such a centre is a natural certification problem for coding-theoretic constructions. Its complexity sits at the second level of the polynomial hierarchy, because it combines a "for all codewords" distance condition with a "for all read-out values, there exists a short coset vector" covering condition.

### 1.2 Closest prior work

- **Covering radius.** McLoughlin (IEEE Trans. Inf. Theory 30(6), 1984) proved that deciding whether the covering radius of a binary linear code is at most r is Π₂ᵖ-complete. Guruswami–Micciancio–Regev (Comput. Complexity 14, 2005) restate it as Π₂ᵖ-hardness of the exact covering-radius problem. It is the only external result our proof uses, and it is used as a black box.
- **Lattice analogue.** Hirahara and Ogitsuka (arXiv:2608.14975, §1.4) proved the lattice analogue of the locally-dense recognition problem and, as we understand their text, left the code version open.
- **Degree 2.** For t = 2 our gadget is equivalent to Micciancio's construction (CCC 2014, Theorem 2), with codewords of the shape [Y, Y + uyᵀ, Y + yuᵀ, Y + uyᵀ + yuᵀ] and centre [0, 0, 0, uuᵀ]. It yields a radius-to-distance ratio of about 2/3. Our proof does not use that paper.
- **What is new.** The ingredients (McLoughlin's theorem, small-bias sets, Reed–Muller duality) are known. The new content is the degree-t generalization with an *exact* coset floor, together with a distance bound that gives the ratio 1/(2(1 − θᵗ)), which tends to 1/2 as t grows.

### 1.3 Summary of contributions

- `T1`: α-LDCP is Π₂ᵖ-complete for every rational α ∈ (1/2, 1) (this paper, §4).
- `C1`: a finite exhaustive census of the gadget, the distance constants and the reduction on small instances (idealized rows in the end-to-end part). It is sanity evidence only. See §4.8.

## 2. Setup, Definitions, and Assumptions

**Notation.** F = F₂. For z ∈ Fᵈ, |z| = wt(z) is the Hamming weight. For functions φ, ψ : Fᵈ → F, |φ| = #{z : φ(z) = 1} and ⟨φ, ψ⟩ = Σ_z φ(z)ψ(z) mod 2. For vectors, ⟨y, z⟩ = Σ y_k z_k mod 2. The vectors δ₁, …, δ_K are the unit vectors of F^K. For S ⊆ [d], z^S = Π_{k∈S} z_k, with z^∅ = 1. A function f : F^K → F is *even* (resp. *odd*) if |f| is even (resp. odd).

**α-LDCP** (α = a/b rational, 1/2 < α < 1, a constant). *Input:* G ∈ F^{m×n}, s ∈ F^m, a positive integer ℓ, and T ∈ F^{k×m}. Let C = {Gx : x ∈ Fⁿ}. *Accept* iff

1. every nonzero c ∈ C has wt(c) ≥ ℓ, and
2. for every u ∈ Fᵏ there is v ∈ s + C with b·wt(v) ≤ a·ℓ (that is, wt(v) ≤ αℓ) and Tv = u.

**Covering radius.** For a binary linear code D ⊆ F^m, cr(D) = max_{y∈F^m} min_{d∈D} |y + d|.

**Source problem (McLoughlin 1984).** COVRAD = {(D, r) : D ⊆ F^m a binary linear code, r ∈ Z, cr(D) ≤ r} is Π₂ᵖ-complete under polynomial-time many-one reductions. The complementary question "cr(D) ≥ r + 1" is Σ₂ᵖ-complete, which is the same theorem. The normalization below accepts D given by a generator matrix or a parity-check matrix, with r in unary or binary, so the exact input convention of the 1984 paper does not matter.

**Assumptions.** The only unproved assumption of the whole paper is this cited theorem.

## 3. Main Results

<a id="t1"></a>
### Theorem 1 (`T1`): α-LDCP is Π₂ᵖ-complete

For every constant rational α ∈ (1/2, 1), α-LDCP is Π₂ᵖ-hard under deterministic polynomial-time many-one reductions, and α-LDCP ∈ Π₂ᵖ. Hence α-LDCP is Π₂ᵖ-complete. The reduction is not randomized, the problem is not a promise problem, the codes are binary, and every rational α in the open interval is covered. The proof is analytical (§4), is hand-written, and is not machine-checked.

<a id="c1"></a>
### Finite census (`C1`): the gadget and the reduction pass exhaustive small-case checks

A deterministic stdlib-only script (`verification/census.py`) checks, in exact arithmetic or by exhaustion: the Lemma B constants for 4 ≤ t ≤ 40 and the choice t(α) on a grid of 24 values of α; the idealized gadget for (K, t) ∈ {(2,2), (3,2), (3,3), (2,4), (3,4)}; AGHP-based gadgets at small field sizes (Q ∈ {8, 16}); and the end-to-end reduction on 470 small covering-radius instances at each of α = 3/4 (with t = 2) and α = 3/5 (with t = 4), with the output decided by brute force. All checks pass. This is sanity evidence for the proof of `T1`, not a proof of it. See §4.8 for exactly what it does and does not cover.

## 4. Method, Construction, and Evidence

**Proof outline.** (§4.1) Normalize the source problem to a parity-check form CRP\*. (§4.2–§4.5) Build a binary *locally dense gadget*: a linear code C_gad with minimum distance at least 2(1 − θᵗ)Rᵗ, a coset v₀ + C_gad whose weights are all at least Rᵗ, a vector v_x of weight exactly Rᵗ in that coset for every x ∈ F^K, and a linear read-out T_L with T_L v_x = x. (§4.6) Append the read-out to each codeword, so that the coset vector for x has weight Rᵗ + |x|. The covering-radius question then becomes condition (2), and condition (1) holds automatically. (§4.7) Membership in Π₂ᵖ.

### 4.1 Normalized source problem

**Lemma 2.2 (syndrome form).** Let H ∈ F^{k×m} have full row rank. Then cr(ker H) ≤ ρ iff for every u ∈ Fᵏ there is e ∈ F^m with He = u and |e| ≤ ρ.

*Proof.* For y ∈ F^m, the set {y + d : d ∈ ker H} equals {e : He = Hy}. Hence min_{d∈ker H} |y + d| = min{|e| : He = Hy}. Full row rank makes y ↦ Hy onto Fᵏ, so taking the maximum over y is the same as taking it over all u ∈ Fᵏ. ∎

Without full row rank the right-hand side fails for any u outside the column space of H, while cr(ker H) can still be small, so row reduction is genuinely needed.

**Definition (CRP\*).** An instance is (H, ρ) with k ≥ 1, H ∈ F^{k×K} of full row rank, and an integer 0 ≤ ρ ≤ K. It is a YES instance iff every u ∈ Fᵏ is He for some e with |e| ≤ ρ.

**Proposition 2.4.** COVRAD reduces to CRP\* by a deterministic polynomial-time map ν that always outputs a well-formed CRP\* instance.

*Proof.* Let N₀ := ((1), 0) and Y₀ := ((1), 1), with H = (1) ∈ F^{1×1}. N₀ is NO, since u = 1 needs |e| = 1 > 0. Y₀ is YES, using e = 0 for u = 0 and e = 1 for u = 1. On input (D, r), ν does the following.

1. If the input is malformed or r < 0, output N₀. Both are NO instances of COVRAD, since cr ≥ 0.
2. Compute a full-row-rank H with ker H = D. If D is given by a generator matrix Γ, take a basis of D^⊥ = {h : Γh = 0}, noting (D^⊥)^⊥ = D. If D is given by a parity-check matrix H₀, take a basis of its row space. Both are Gaussian elimination.
3. If H has k = 0 rows, then D = F^m and cr(D) = 0 ≤ r, so output Y₀.
4. Otherwise output (H, min(r, m)). For r < m nothing changes. For r ≥ m, (D, r) is YES because cr(D) ≤ m, and (H, m) is YES because H is onto and every preimage has weight at most m.

Correctness of step 4 then follows from Lemma 2.2. Every step is polynomial-time. ∎

### 4.2 Biased row multisets

A multiset 𝒞 = (c₁, …, c_R) of vectors in F^K has **bias** bias(𝒞) = max_{w≠0} |(1/R) Σ_j (−1)^{⟨w, c_j⟩}|. Write r ~ 𝒞 for a uniformly random member.

**Lemma 3.1 (subspace bound).** If V ⊆ F^K is a linear subspace of codimension d and bias(𝒞) ≤ ε, then Pr_{r~𝒞}[r ∈ V] ≤ 2^{−d} + ε.

*Proof.* 1_V(r) = 2^{−d} Σ_{w∈V^⊥} (−1)^{⟨w,r⟩} and |V^⊥| = 2^d. Taking expectations, the w = 0 term contributes 2^{−d} and each of the other 2^d − 1 terms is at most 2^{−d}ε in absolute value. ∎

**Lemma 3.2 (deterministic field).** For μ ≥ 1, an irreducible polynomial of degree μ over F, and hence F_Q with Q = 2^μ, can be found deterministically in time poly(Q).

*Proof.* Try the 2^μ monic polynomials of degree μ in a fixed order. Test each by trial division by every polynomial of degree 1, …, ⌊μ/2⌋. A polynomial is irreducible iff it has no factor of degree at most μ/2, and an irreducible one exists for every μ. The total cost is O(2^{1.5μ} poly(μ)) = poly(Q). ∎

**Lemma 3.3 (AGHP powering multiset).** Identify F_Q with F^μ through the basis 1, z, …, z^{μ−1}, and let ⟨·,·⟩ be the coordinate dot product, which is F-bilinear on F_Q. Let 𝒜_{Q,K} be the multiset of the Q² vectors r_{x,y} ∈ F^K (x, y ∈ F_Q) with i-th bit ⟨xⁱ, y⟩ (i = 1..K). Then bias(𝒜_{Q,K}) ≤ K/Q.

*Proof.* Fix w ≠ 0. By bilinearity Σ_i w_i⟨xⁱ, y⟩ = ⟨p_w(x), y⟩ with p_w(X) = Σ_{i=1}^K w_i Xⁱ, a nonzero polynomial of degree at most K. For fixed x, E_y(−1)^{⟨p_w(x), y⟩} is 1 if p_w(x) = 0 and 0 otherwise, since a nonzero linear functional is balanced. So the bias for w equals Pr_x[p_w(x) = 0] ≤ K/Q, because p_w has at most K roots. ∎

**Construction 3.4 (row multiset).** 𝒞_{Q,K} := 𝒜_{Q,K} ⊎ (δ₁, …, δ_K), so R = Q² + K. Then bias(𝒞_{Q,K}) ≤ 2K/Q. Indeed, for w ≠ 0 the signed sum has absolute value at most QK + K, and (QK + K)Q ≤ 2K(Q² + K).

### 4.3 The degree-t one-hot tensor code

**Data.** K ≥ 1, t ≥ 1, and a multiset 𝒞 = (c₁, …, c_R) ⊆ F^K. Let l_j(x) = ⟨c_j, x⟩.

- A *position* is π = (j₁, …, j_t) ∈ [R]ᵗ, with order and repetitions allowed, so there are Rᵗ positions.
- τ_π : F^K → Fᵗ is the linear map τ_π(x) = (l_{j₁}(x), …, l_{j_t}(x)).
- Coordinates are pairs (π, a) with a ∈ Fᵗ, so the length is N₀ = Rᵗ2ᵗ = (2R)ᵗ. The *block* of π is {(π, a) : a ∈ Fᵗ}.
- **One-hot vectors:** v_x(π, a) = [τ_π(x) = a] for x ∈ F^K.
- **Pushforward:** for f : F^K → F, M(f) := Σ_x f(x) v_x. On the block of π, M(f)(π, a) = Σ_{x : τ_π x = a} f(x) = (τ_π)_* f (a), the mod-2 pushforward. Therefore

  wt(M(f)) = Σ_{π∈[R]ᵗ} |(τ_π)_* f|.  (3.1)

  The pushforward satisfies the adjunction ⟨(τ_π)_* f, g⟩ = ⟨f, g∘τ_π⟩ for every g : Fᵗ → F.  (3.2)

- **Code and centre:** C_gad := span{v_x + v₀ : x ∈ F^K}, with centre s_gad := v₀.

**Lemma 3.5.** C_gad = {M(f) : f even} and v₀ + C_gad = {M(f) : f odd}.

*Proof.* Σ_{x∈B}(v_x + v₀) = Σ_{x∈B} v_x + |B|v₀. If |B| is even this is M(1_B) with 1_B even. If |B| is odd it is M(1_B + 1_{0}), and 1_B + 1_{0} is even. Conversely, for f even, M(f) = Σ_{x∈supp f}(v_x + v₀). Finally v₀ + M(f) = M(f + 1_{0}), and f ↦ f + 1_{0} swaps even and odd. ∎

**Fact 3.6 (multilinear degree).** Every φ : F^d → F has a unique multilinear expansion φ = Σ_S λ_S z^S (Möbius inversion), and deg φ := max{|S| : λ_S ≠ 0}. RM(r, d) := {φ : deg φ ≤ r} has dimension Σ_{j≤r} C(d, j). A product of j affine functions of z has degree at most j (expand and use z_k² = z_k). Hence deg(g∘τ) ≤ deg g for linear τ. Every function on Fᵗ lies in RM(t, t).

**Lemma 3.7 (polynomially many generators).** C_gad = span{v_x + v₀ : 1 ≤ |x| ≤ t}, which is P = Σ_{j=1}^{min(t,K)} C(K, j) ≤ (K+1)ᵗ generators, each computable in time O(N₀ · t · K).

*Proof.*

1. v_x(π, a) = Π_{s=1}^t (l_{j_s}(x) + a_s + 1) is a product of t affine functions of x, so by Fact 3.6 v_x(π, a) = Σ_{|S|≤t} λ_{π,a,S} x^S. Hence M(f)(π, a) = Σ_{|S|≤t} λ_{π,a,S} m_S(f), where m_S(f) := ⟨f, x^S⟩.
2. For f even, m_∅(f) = |f| mod 2 = 0. So M(f) = Φ(m(f)) for a linear map Φ, where m(f) := (m_S(f))_{1≤|S|≤t} ∈ F^P.
3. For f_x := 1_{x} + 1_{0} with 1 ≤ |x| ≤ t, m_S(f_x) = [S ⊆ supp x]. The matrix [S ⊆ T] is unitriangular in any linear extension of ⊆, hence invertible, so {m(f_x)} is a basis of F^P.
4. For any even f write m(f) = Σ_x λ_x m(f_x). Then M(f) = Σ_x λ_x M(f_x) lies in the span of the P generators. The reverse inclusion is trivial. ∎

### 4.4 Lemma A: the exact coset floor

**Lemma A.** Every v ∈ v₀ + C_gad has wt(v) ≥ Rᵗ. For every x ∈ F^K, v_x ∈ v₀ + C_gad and wt(v_x) = Rᵗ.

*Proof.* By Lemma 3.5, v = M(f) with f odd. On the block of π, Σ_a (τ_π)_* f(a) = Σ_x f(x) = 1 mod 2, so every block of v is nonzero and (3.1) gives wt(v) ≥ Rᵗ. Also v_x = M(1_{x}) with 1_{x} odd, so v_x lies in the coset, and it has exactly one 1 in each block. ∎

This needs no assumption on 𝒞.

### 4.5 Lemma B: the minimum distance

**F1 (Reed–Muller duality).** For 0 ≤ r ≤ d − 1, RM(r, d)^⊥ = RM(d − r − 1, d).

*Proof.* For monomials z^A, z^B with |A| ≤ r and |B| ≤ d − r − 1, the product is z^{A∪B} with |A∪B| ≤ d − 1, and Σ_z z^S = 2^{d−|S|} ≡ 0 mod 2 for |S| < d. So the two codes are orthogonal. Their dimensions add to Σ_{j≤r} C(d,j) + Σ_{j≥r+1} C(d,j) = 2^d, so they are a dual pair. ∎

**F2 (RM minimum weight).** A nonzero φ : F^d → F with deg φ ≤ r has |φ| ≥ 2^{d−r}.

*Proof.* Induction on d. Write φ = φ₀(z′) + z_d φ₁(z′), with restrictions φ(·,0) = φ₀ and φ(·,1) = φ₀ + φ₁, both of degree at most r. If both are nonzero, each has at least 2^{d−1−r} ones. If one is 0, the other equals φ₁ ≠ 0, which has degree at most r − 1 and so at least 2^{d−r} ones. ∎

Together: if F ⊥ RM(e−1, t) with 1 ≤ e ≤ t, then F ∈ RM(t−e, t), so F ≠ 0 implies |F| ≥ 2ᵉ.

**F3 (alternating forms).** Let Ψ : (F^K)^m → F be m-linear, symmetric and alternating (Ψ = 0 whenever two arguments are equal). If Ψ ≠ 0, its radical Rad Ψ := {r : Ψ(r, y₂, …, y_m) = 0 for all y_i} is a linear subspace of codimension at least m. For any r, Ψ(r, ·, …, ·) is again symmetric and alternating, and it is nonzero iff r ∉ Rad Ψ.

*Proof.* Pick y₁, …, y_m with Ψ(y₁, …, y_m) = 1. Suppose z = Σ λ_s y_s ∈ Rad Ψ with some λ_k = 1. Then 0 = Ψ(z, y₁, …, ŷ_k, …, y_m) = Σ_s λ_s Ψ(y_s, y₁, …, ŷ_k, …, y_m) = Ψ(y₁, …, y_m) = 1, because every s ≠ k gives a repeated argument. This contradiction shows that the y_s are linearly independent and span{y_s} ∩ Rad Ψ = {0}. So dim Rad Ψ ≤ K − m. ∎

**Constants.** For 0 ≤ ε ≤ 1/2 and 1 ≤ e ≤ t let P_e(ε) := Π_{i=1}^e (1 − 2^{−i} − ε), B₁(ε, t) := 2(1 − ((1+ε)/2)ᵗ), and B_e(ε, t) := 2ᵉ(1 − (1 − P_e(ε))^{⌊t/e⌋}) for e ≥ 2.

**Lemma B.** Let bias(𝒞) ≤ ε ≤ 1/2, let c ∈ C_gad be nonzero, and let f be any even function with M(f) = c. Let e = e(f) := min{|S| : ⟨f, x^S⟩ = 1}. Then 1 ≤ e ≤ t and wt(c) ≥ Rᵗ · B_e(ε, t). In particular wt(c) ≥ Rᵗ · min_{1≤e≤t} B_e(ε, t).

*Proof.* Write F_π := (τ_π)_* f.

*Step 0 (1 ≤ e ≤ t).* e ≥ 1 because ⟨f, 1⟩ = |f| mod 2 = 0. Since c ≠ 0, some block has F_π(u) = 1 for some u. By (3.2), ⟨f, 1_u∘τ_π⟩ = ⟨F_π, 1_u⟩ = 1, and deg(1_u∘τ_π) ≤ t by Fact 3.6. So e ≤ t.

*Step 1 (nonzero blocks are heavy).* For g ∈ RM(e−1, t), g∘τ_π ∈ RM(e−1, K), so ⟨F_π, g⟩ = ⟨f, g∘τ_π⟩ = 0 by (3.2) and the choice of e. Hence F_π ⊥ RM(e−1, t), and by F1–F2, F_π ≠ 0 implies |F_π| ≥ 2ᵉ, for every position π.

*Step 2 (the form Ψ).* Define Ψ(r₁, …, r_e) := Σ_x f(x) Π_{s=1}^e ⟨r_s, x⟩ mod 2. It is e-linear and symmetric. It is alternating for e ≥ 2: if r₁ = r₂ then ⟨r₁,x⟩² = ⟨r₁,x⟩, so the summand is f times a product of e − 1 linear forms, a function of degree at most e − 1, which is orthogonal to f. It is nonzero, since some S = {s₁, …, s_e} has ⟨f, x^S⟩ = 1 and Ψ(δ_{s₁}, …, δ_{s_e}) = ⟨f, x^S⟩. For an e-subset S = {s₁ < … < s_e} ⊆ [t], (u^S∘τ_π)(x) = Π_{s∈S} l_{j_s}(x), so by (3.2) ⟨F_π, u^S⟩ = Ψ(c_{j_{s₁}}, …, c_{j_{s_e}}). Hence F_π ≠ 0 whenever Ψ is nonzero on (c_{j_s})_{s∈S} for some e-subset S.

*Step 3 (a uniform position).* For π uniform in [R]ᵗ, the r_s := c_{j_s} are i.i.d. ~ 𝒞.

- *Case e = 1.* Ψ(r) = ⟨r, w⟩ with w = Σ_x f(x)x ≠ 0. For each s, Pr[⟨r_s, w⟩ = 0] = (1 + E(−1)^{⟨w,r⟩})/2 ≤ (1+ε)/2. By independence Pr[F_π ≠ 0] ≥ 1 − ((1+ε)/2)ᵗ, and |F_π| ≥ 2 when F_π ≠ 0. So E_π|F_π| ≥ B₁(ε, t).
- *Case e ≥ 2.* For one e-subset, set Ψ₁ := Ψ and Ψ_{s+1} := Ψ_s(r_s, ·, …, ·). Each Ψ_s is symmetric and alternating of arity e − s + 1, and Ψ_{s+1} ≠ 0 iff r_s ∉ Rad Ψ_s (F3). Conditioned on r₁, …, r_{s−1} with Ψ_s ≠ 0, r_s is still ~ 𝒞, so by F3 and Lemma 3.1 Pr[r_s ∉ Rad Ψ_s] ≥ 1 − 2^{−(e−s+1)} − ε. Multiplying, Pr[Ψ(r₁, …, r_e) ≠ 0] ≥ Π_{i=1}^e (1 − 2^{−i} − ε) = P_e(ε). Take q = ⌊t/e⌋ pairwise disjoint e-subsets of [t]. The corresponding events depend on disjoint sets of independent variables, so they are independent, each failing with probability at most 1 − P_e(ε). So Pr[F_π ≠ 0] ≥ 1 − (1 − P_e(ε))^q, and with Step 1, E_π|F_π| ≥ B_e(ε, t).

*Step 4 (averaging).* By (3.1), wt(c) = Σ_π |F_π| = Rᵗ · E_π|F_π| ≥ Rᵗ · B_e(ε, t). ∎

**Corollary B′.** Let θ := 65/128 = (1 + 1/64)/2. If bias(𝒞) ≤ 1/64 and t ≥ 4, every nonzero c ∈ C_gad has wt(c) ≥ D₀ := 2(1 − θᵗ)Rᵗ.

*Proof.*

1. *Monotonicity in ε.* Each B_e(ε, t) is non-increasing in ε ∈ [0, 1/2], since P_e is a product of nonnegative non-increasing factors. So Lemma B gives wt(c) ≥ Rᵗ min_e B_e(1/64, t) for any bias at most 1/64.
2. *The e ≥ 2 terms are at least 2.* For e = 2, P₂ = (31/64)(47/64) = 1457/4096 and ⌊t/2⌋ ≥ 2 for t ≥ 4, so B₂ ≥ 4(1 − (2639/4096)²) = 9812895/4194304 ≈ 2.3396. For 3 ≤ e ≤ t, ⌊t/e⌋ ≥ 1 gives B_e ≥ 2ᵉP_e, and the ratio 2^{e+1}P_{e+1}/(2ᵉP_e) = 2(1 − 2^{−(e+1)} − 1/64) exceeds 1, so 2ᵉP_e ≥ 8P₃ = 80135/32768 ≈ 2.4455.
3. *The e = 1 term is the minimum.* B₁(1/64, t) = 2(1 − θᵗ) < 2 ≤ B_e for every e ≥ 2, so the minimum is B₁(1/64, t), and Rᵗ·B₁ = D₀. ∎

**Remark (t ≥ 4 is needed by this argument).** For t ∈ {2, 3} only one e = 2 block exists. Then B₂(1/64, t) = 4P₂ ≈ 1.4229, which is below B₁(1/64, 3) ≈ 1.7381 and B₁(1/64, 2) ≈ 1.4843. So t ≥ 4 is necessary for this proof technique, not just a convenience.

### 4.6 Read-out and the reduction

**Read-out.** Assume 𝒞 contains the unit vectors, as rows c_{j(k)} = δ_k. Let π_k := (j(k), …, j(k)) and define T_L : F^{N₀} → F^K by (T_L v)_k := v(π_k, (1, …, 1)). It is linear, being a coordinate projection. Since v_x(π_k, 1ᵗ) = [(x_k, …, x_k) = 1ᵗ] = x_k, we get **T_L v_x = x** for all x, and T_L v₀ = 0.

**Constants fixed by α = a/b.** ε₀ = 1/64 and θ = 65/128. t = t(α) := max(4, min{t′ ≥ 1 : θ^{t′} < (2a − b)/(2a)}), which exists because 0 < θ < 1 and (2a − b)/(2a) > 0. Put B\* := 2(1 − θᵗ), β := 1/B\*, and γ := αB\* − 1. The inequality θᵗ < (2a−b)/(2a) is equivalent to 2a(1 − θᵗ) > b, that is αB\* > 1. Hence **β < α and γ > 0**.

**The map Φ on a CRP\* instance (H, ρ)**, with H ∈ F^{k×K}, k ≥ 1, 0 ≤ ρ ≤ K:

1. Let μ be minimal with Q := 2^μ ≥ max(128K, (K+1)/γ). Construct F_Q (Lemma 3.2) and 𝒞 = 𝒞_{Q,K} (Construction 3.4). Then R = Q² + K and bias(𝒞) ≤ 2K/Q ≤ 1/64.
2. Build v_x for |x| ≤ t, the generators g_x := v_x + v₀ for 1 ≤ |x| ≤ t (Lemma 3.7), and T_L.
3. Output the α-LDCP instance (G, s, ℓ, T), where the ambient length is N₀ + K, with vectors written (v₁, p), v₁ ∈ F^{N₀}, p ∈ F^K:
   - **G** has columns (g_x, T_L g_x) for 1 ≤ |x| ≤ t. So C := col(G) = {(c, T_L c) : c ∈ C_gad} by Lemma 3.7.
   - **s** := (v₀, 0).
   - **T** := [0_{k×N₀} | H], so T(v₁, p) = Hp.
   - **W** := Rᵗ + ρ and **ℓ** := ⌈b(W+1)/a⌉ − 1.

Since T_L v₀ = 0, the coset is

  s + C = {(v₀ + c, T_L c)} = {(v₁, T_L v₁) : v₁ ∈ v₀ + C_gad}.  (7.1)

**Lemma 7.1 (threshold).** ℓ is the largest integer with aℓ < b(W+1). Consequently (i) bW < aℓ; (ii) aℓ < b(W+1); (iii) 1 ≤ ℓ < D₀ := B\*Rᵗ.

*Proof.* (ii) is the definition of ℓ. Maximality gives a(ℓ+1) ≥ b(W+1), so aℓ ≥ bW + (b − a) > bW because b > a. This is (i). From (i), ℓ > bW/a > W ≥ Rᵗ ≥ 1. For the upper bound, R ≥ Q² ≥ Q, so γRᵗ ≥ γQ ≥ K + 1 ≥ ρ + 1. Hence W + 1 = Rᵗ + ρ + 1 ≤ (1 + γ)Rᵗ = αB\*Rᵗ = αD₀, and ℓ < (W+1)/α ≤ D₀. ∎

**Theorem 7.2.** For every CRP\* instance, Φ(H, ρ) satisfies condition (1). Moreover Φ(H, ρ) ∈ α-LDCP ⟺ (H, ρ) ∈ CRP\*.

*Proof.*

*Condition (1), always.* A nonzero codeword is (c, T_L c) with c ∈ C_gad, and c ≠ 0 because c = 0 forces T_L c = 0. By Corollary B′ and Lemma 7.1(iii), wt((c, T_L c)) ≥ wt(c) ≥ D₀ > ℓ.

*YES ⇒ condition (2).* Let u ∈ Fᵏ and pick e ∈ F^K with He = u and |e| ≤ ρ. By (7.1) and Lemma A, v := (v_e, T_L v_e) = (v_e, e) lies in s + C, with Tv = He = u and wt(v) = Rᵗ + |e| ≤ W. Then b·wt(v) ≤ bW ≤ aℓ by Lemma 7.1(i).

*NO ⇒ condition (2) fails.* Let u\* ∈ Fᵏ be such that every e with He = u\* has |e| ≥ ρ + 1. Take any v ∈ s + C with Tv = u\*. By (7.1), v = (v₁, T_L v₁) with v₁ ∈ v₀ + C_gad. Put e := T_L v₁, so He = Tv = u\* and |e| ≥ ρ + 1. By Lemma A, wt(v₁) ≥ Rᵗ, so wt(v) ≥ Rᵗ + ρ + 1 = W + 1, and b·wt(v) ≥ b(W+1) > aℓ by Lemma 7.1(ii). So no admissible v exists for u\*. ∎

**Corollary 7.3 (hardness).** Φ∘ν is a deterministic many-one reduction from COVRAD to α-LDCP. It runs in polynomial time (§4.7), so α-LDCP is Π₂ᵖ-hard.

### 4.7 Parameters, running time and membership

**Choice of t(α).** t(α) is computed once from (a, b) by exact rational arithmetic and is a constant. Every a/b ∈ (1/2, 1) with b ≤ 12 gives t = 4 (β = 1/(2(1−θ⁴)) ≈ 0.5356). α = 51/100 gives t = 6 and α = 501/1000 gives t = 10. In general t(α) = max(4, ⌊log(2α/(2α−1))/log(128/65)⌋ + 1) = O(log(1/(2α−1))). As t → ∞, β → 1/2, so every α > 1/2 is reached.

**Sizes** (K is the length of the CRP\* instance; constants depend only on α).

| Quantity | Value | Size in K |
| :--- | :--- | :--- |
| Field size Q | < 2·max(128K, (K+1)/γ) | O_α(K), so μ = O(log K) |
| Rows | R = Q² + K | O_α(K²) |
| Gadget length | N₀ = (2R)ᵗ | O_α(K^{2t}) |
| Generators (columns of G) | P ≤ (K+1)ᵗ | (K+1)ᵗ |
| Instance length | N₀ + K | O_α(K^{2t}) |
| Threshold | ℓ ≤ b(W+1)/a | O_α(K^{2t}), so polynomial even in unary |

The output matrix has Θ(K^{2t}) rows and Θ(K^t) columns, so Θ(K^{3t}) bits. All steps are deterministic: F_Q in poly(Q); the AGHP rows in Q²·K bits with O(K) field multiplications each; each v_x in one pass over the Rᵗ positions with O(t) table look-ups; G, s, T in (N₀+K)(P+1) + k(N₀+K) bits; ℓ by O(1) arithmetic operations on O(log K)-bit numbers. For fixed α the total is poly(K) of degree O(t(α)), and ν is polynomial-time as well. The output code is over F₂. The field F_Q is used only internally, to compute the row multiset.

**Membership in Π₂ᵖ.** On input (G, s, ℓ, T) with ℓ in binary, the predicate

  ∀x ∈ Fⁿ ∀u ∈ Fᵏ ∃x′ ∈ Fⁿ : [Gx = 0 ∨ wt(Gx) ≥ ℓ] ∧ [b·wt(s + Gx′) ≤ a·ℓ ∧ T(s + Gx′) = u]

has quantified strings of polynomial length and a polynomial-time checkable matrix. It is equivalent to (1) ∧ (2), since the first bracket does not depend on x′ or u and the second does not depend on x. So α-LDCP ∈ Π₂ᵖ, and with Corollary 7.3 it is Π₂ᵖ-complete for every constant rational α ∈ (1/2, 1). This proves `T1`.

### 4.8 Finite census and domain coverage (`C1`)

`verification/census.py` (Python standard library only, well under a second) performs four groups of checks.

1. **Constants.** Exact `Fraction` checks that for 4 ≤ t ≤ 40 every Lemma B term with e ≥ 2 is at least 2 and the e = 1 term is below 2; the closed forms B₂ ≥ 9812895/4194304 and 8P₃ = 80135/32768; and, for 24 values of α in (1/2, 1) (all a/b with b ≤ 12 plus 51/100 and 501/1000), that the chosen t gives β < α.
2. **Idealized gadget.** Rows equal to all of F^K (bias 0), for (K, t) ∈ {(2,2), (3,2), (3,3), (2,4), (3,4)}. It checks coset minimum weight exactly Rᵗ, every v_x of weight Rᵗ, the equality of spans in Lemma 3.7, minimum distance exactly 2(1 − 2^{−t})Rᵗ, the per-codeword Lemma B bound, and T_L v_x = x.
3. **AGHP instances.** Q ∈ {8, 16}, K ∈ {2, 3}, t ∈ {2, 3}, including one with unit rows appended: the deterministic irreducible-polynomial search, the exact bias, exhaustive minimum distance against the general Lemma B bound at the actual bias, and the coset floor.
4. **End to end.** Every parity-check matrix with K ≤ 3 columns and at most 2 rows (any rank) and every 0 ≤ ρ ≤ K + 1, 470 instances. Each is normalized by ν, reduced by Φ, decided by a generic brute-force α-LDCP decider, and compared with the brute-force covering-radius answer. All 470 agree for α = 3/4 (with t = 2) and for α = 3/5 (with t = 4), and condition (1) holds on every output. Here the row multiset is idealized (all of F^K repeated λ times, bias 0) because real parameters (t ≥ 4, Q ≥ 128K) give instances far too large to brute-force.

**Domain-coverage argument.** The census does *not* establish `T1` and is not used by the proof. It is a finite sanity check. It covers only the listed small parameters. In the end-to-end part it replaces the AGHP rows by idealized zero-bias replicated rows, and its α = 3/4 run uses t = 2, below the production value t ≥ 4. The real AGHP multiset at bias 1/64 is never run end to end. Its bias and distance mechanics are exercised only at small Q (8 and 16). The general-α statement rests entirely on the written proofs of §4.1–§4.7.

## 5. Limitations and Open Questions

1. **Hand-written proof, no formal verification.** `T1` is established by the analytical proof above. It has been checked by two independent blind automated referee reviews, which reported no blocking defects, but it has not been formalized in a proof assistant and has not been peer reviewed.
2. **The census is idealized.** See the domain-coverage argument in §4.8. The end-to-end census uses idealized rows, with t = 2 for α = 3/4 and t = 4 for α = 3/5. The real small-bias construction at bias 1/64 is never run end to end.
3. **Minor script and notation issues.** The census script has two minor defects: a degenerate surrogate case and a non-strict assertion. The source notes also contain a transpose-notation slip. None affects the theorem or the proof as written here.
4. **Degree of the reduction.** The reduction is polynomial for each fixed α, with degree O(t(α)) = O(log(1/(2α − 1))) in the instance size. Optimality of t(α), or of this degree, is not claimed.
5. **Range of α.** Nothing is claimed for irrational α, for α ≤ 1/2, or for α ≥ 1.
6. **t ≥ 4 is needed by this technique.** For t ∈ {2, 3} the e = 2 estimate in Lemma B is too weak (§4.5 remark). Whether another argument reaches intermediate ratios with smaller t is not addressed.
7. **Novelty is incremental.** The ingredients are known. McLoughlin's and Micciancio's papers were consulted only at the level of their abstracts, and the forward-citation screen for related work was limited in depth. The question is months old, so a prior or concurrent proof of the same statement cannot be excluded.
8. **Open.** Whether the problem remains Π₂ᵖ-hard at α = 1/2 or below, and whether a non-uniform or promise-gap variant is easier, are not addressed here.

## 6. Provenance, Verification Summary, and References

### 6.1 Provenance and review

The result was produced inside an automated research workflow. The proof was written by an AI proof-authoring step and then audited line by line by a second AI reviewer, and two independent blind automated referee reviews found no blocking defects. The review status is therefore `internally-reviewed`. No human has reviewed the proof, and it has not been peer reviewed. `T1` relies on the analytical argument in §4 and on McLoughlin's cited theorem. `C1` relies on automated exact computation, and it supports `T1` only as sanity evidence.

### 6.2 Verification summary

| Claim ID | Kind | Evidence method | Paper anchor |
| :--- | :--- | :--- | :--- |
| `T1` | `theorem` | `analytical-proof` | `#t1` |
| `C1` | `construction` | `exact-computation` | `#c1` |

### 6.3 References

1. A. McLoughlin, "The complexity of computing the covering radius of a code", *IEEE Transactions on Information Theory* 30(6):800–804, 1984 (consulted at abstract level; the only external theorem used).
2. V. Guruswami, D. Micciancio, O. Regev, "The complexity of the covering radius problem", *Computational Complexity* 14, 2005.
3. D. Micciancio, "Locally dense codes", *IEEE Conference on Computational Complexity (CCC)*, 2014, Theorem 2.
4. N. Alon, O. Goldreich, J. Håstad, R. Peralta, "Simple constructions of almost k-wise independent random variables", *Random Structures & Algorithms* 3(3), 1992 (the powering construction behind Lemma 3.3, re-proved here).
5. Hirahara and Ogitsuka, arXiv:2608.14975, §1.4 (lattice analogue of the locally-dense recognition problem).
6. F. J. MacWilliams, N. J. A. Sloane, *The Theory of Error-Correcting Codes*, North-Holland, 1977 (Reed–Muller codes and their duality).
