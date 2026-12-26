# The Bolza surface uniquely maximizes the spectral gap in genus two

## Abstract

A lower bound on the first positive eigenvalue forces an upper bound on the Kawazumi–Zhang invariant. We use this implication to isolate the Bolza surface in period coordinates and then compare Rayleigh quotients throughout the resulting neighborhood. The proof combines analysis with rational and interval certificates and uses Pioline's theta lift as published.

## 1. Problem, Prior Work, and Contribution

Strohmaier and Uski conjectured maximality for smooth surfaces. Kravchuk, Mazáč and Pal discussed the orbifold extension in §4.5 and proved the bound $\lambda_1<3.8388976481$. Even that precision leaves room for a different maximizer. We use the crossing equations to constrain the geometry of any competitor and obtain the equality case as well.

## 2. Setup, Definitions, and Assumptions

Take a closed connected orientable hyperbolic orbifold of curvature $-1$ whose underlying surface has genus two. Write $X_B$ for the smooth completion of $y^2=x^5-x$ with its hyperbolic metric. The spectral gap is the first positive eigenvalue of the nonnegative Laplacian. We assume the quoted analytical results and the arithmetic conditions in Section 5.

## 3. Main Results

<a id="t1"></a>
### T1. Sharp bound and equality

For every such $X$,
$$
\lambda_1(X)\leq\lambda_1(X_B)\in[3.83888725,3.83888727].
$$
Equality holds precisely for surfaces isometric to $X_B$.

<a id="c1"></a>
### C1. Computational certificate

The five numerical scripts and the interval cover pass, with 1,134,778 evaluations of the box test and zero unresolved boxes. The two threshold controls give opposite signs and the dual certificate fails at gap 3.8 as intended.

## 4. Method, Construction, and Evidence

### Domain-Coverage Argument

Proof parts 1–7 below use independent internal numbering. Part 1 handles every nonempty cone list. The dual inequalities cover an entire half-line by root counting. Part 4 reduces the period domain, controls the unbounded end analytically and bounds the omitted Fourier terms uniformly. The finite cover begins with $4\times4\times2\times8^3=16384$ boxes. The first coordinate $\operatorname{Re}\rho$ varies fastest in the grid index $i$ starting at zero. The four replay commands select $i\bmod 4=0,1,2,3$ respectively. Each starts with 4,096 boxes and retains all their descendants. They share only boundary faces and together exhaust the grid. Each split replaces one box by two closed halves. Of the evaluations, 500,490 certify the invariant bound and 634,288 require subdivision. Another 146,245 boxes fail reduction and 3,937 lie in the local ball before evaluation. Thus the leaf count equals the initial count plus the number of splits. Part 5 treats the entire ball, including deformations where a first-order test alone would be inconclusive.

Here `λ₁` is the first positive eigenvalue of `−Δ` for the metric of curvature −1. The proof is computer
assisted: every numerical statement below that is marked **[C: script]** is proved by the named script in
`verification/`, in rational, ball (python-flint/Arb) or outward-rounded interval arithmetic. All other steps
are proved here or quoted from the literature listed in proof part 7.

**Notation.** `λ*` is the first Dirichlet eigenvalue of the regular right-angled hyperbolic octagon `O`.
`‖·‖_X` is the L² norm on `X`; surfaces without cone points have area 4π.

**Plan.** Section 1 removes cone points. Section 2 shows `λ₁(X_B)=λ*` and encloses it. Now suppose a smooth `X`
has `λ₁(X) > λ*`. Section 3 (spectral identities and a dual certificate) gives an upper bound for the
Kawazumi–Zhang invariant, `φ(X) < 0.519866`. Section 4 shows that this forces a period matrix of `X`, or of its
mirror image, into an explicit small ball around that of `X_B`. Section 5 shows that every surface with a period
matrix in that ball has `λ₁ ≤ λ*`. This is a contradiction.

### Proof part 1. Orbifolds with cone points

Let `X` have `r ≥ 1` cone points of orders `m_i ≥ 2`. By Gauss–Bonnet
`Area(X) = 2π(2 + Σ(1−1/m_i)) ≥ 5π`. The underlying Riemann surface is hyperelliptic; let `π: X → S² ⊂ R³` be
the degree-2 quotient map. By Hersch's lemma we can compose with a conformal automorphism of `S²` so that
`∫_X π_i dA = 0`, `i=1,2,3`. The coordinates `π_i` are bounded, continuous, and of finite energy (energy is
conformally invariant, so the cone points do not matter), hence admissible in the Rayleigh quotient, and
`λ₁(X)·Area(X) = λ₁ ∫Σπ_i² ≤ Σ∫|∇π_i|² = 2·8π` (Yang–Yau). So `λ₁(X) ≤ 16π/5π = 3.2 < λ*`
(section 2). From now on `X` is a smooth closed hyperbolic surface of genus 2.

### Proof part 2. The spectrum of the Bolza surface

Write `S = X_B`, `J:(x,y)→(x,−y)`. The quotient `S/J` is the sphere with cone points of angle π at the vertices
`0,∞,±1,±i` of an octahedron; it is tiled by 8 triangles `T` with angles `(π/4,π/4,π/4)` and has the full
octahedral symmetry group, including the three commuting coordinate reflections `R_x,R_y,R_z` (`R_z: x→1/x̄`).
A hemisphere bounded by the mirror of one `R_i` consists of 4 triangles around a vertex; its lift to `S` is a
double cover branched at that vertex, namely the regular octagon `O` with all angles π/2. The two hemispheres
give `S = O ∪ O'`, `∫_S = 2∫_O` for symmetric integrands.

**Proposition 2.1.** `λ₁(S) = λ*`; the eigenspace `E₀` has dimension 3 and is spanned by `f_x,f_y,f_z`, where
`f_i` is `J`-even, odd under `R_i`, even under the other two reflections, and is on `O` the first Dirichlet
eigenfunction. `λ* ∈ [3.83888725, 3.83888727]`, and every other positive eigenvalue is ≥ 3.9 or, for functions
as in (a), larger than λ*.

*Proof.* Decompose under `J` and, for `J`-even functions, under `R_x,R_y,R_z`.

(a) *`J`-even and odd under some `R_i`.* The function vanishes on the mirror of `R_i`, so it restricts to a
Dirichlet function on `O`, and its eigenvalue is ≥ λ*, with equality only for multiples of the first Dirichlet
eigenfunction. That one is positive, hence invariant under the dihedral group `D₈` of `O`, hence descends to the
hemisphere and extends oddly to `f_i`. So λ* is an eigenvalue of `S`, with exactly this 3-dimensional
contribution.

(b) *`J`-even and even under all `R_i`.* The function is a Neumann function on `T`. Decompose under the symmetry
group `S₃` of `T`. For a nontrivial irreducible type the eigenspace contains a nonzero function odd under one
reflection of `T`; it solves the mixed problem A on the half triangle `(π/8,π/4,π/2)`: Dirichlet on the
altitude, Neumann on the other two sides. In `O`, with a side midpoint at angle 0, this is the wedge
`0 ≤ θ ≤ π/8` with Dirichlet condition on `θ=0`. For the trivial type we get a nonconstant Neumann function on
the triangle `(π/2,π/3,π/8)`. In the Klein (projective) model centred at the midpoint of the hypotenuse this is
a convex Euclidean triangle, with hypotenuse a diameter-like chord of half-length `R=tanh(c/2)`,
`cosh c = cot(π/3)cot(π/8)`, contained in the disc of radius `R` and of diameter `2R`. With the Klein metric
`g_K=(dr²/(1−r²)²+r²dθ²/(1−r²))` one has `√g g^{-1} ≥ √(1−R²)` and `√g ≤ (1−R²)^{-3/2}` there, so by
Payne–Weinberger (convex domains, Bebendorf) `μ₁ ≥ (1−R²)²π²/(4R²) > 10` **[C: verify_bolza_spectrum]**.

(The triangle lies in that disc: the disc has the hypotenuse as a diameter. In the hyperbolic plane a point on the
boundary circle sees the diameter under an angle `<π/2`, and points outside see it under a smaller angle still,
so the right-angle vertex lies inside.)

(c) *`J`-odd.* The reflection `R_z` lifts to `σ:(x,y)→(1/x̄, iȳ/x̄³)` and `σJ`, both involutions. At a point
`|x|=1`, `x=e^{iθ}`, `y² = 2i x³ sin 2θ`, so `σ` fixes the points over the arcs with `sin 2θ>0` and `σJ` those
over the arcs with `sin 2θ<0`. An eigenspace of `J`-odd functions splits under `σ=±1`; a rotation by π/4 of `O`
exchanges the two signs, so let `σu=u`. Then `σJu=−u`, i.e. on `O` the function satisfies Neumann and Dirichlet
conditions on alternate sides. On `O`, `J` is `z→−z`, so `u(−z)=−u(z)`. Put the sides at angles `kπ/4`, with `D`
on even `k` and `N` on odd `k`. The reflections `s,s'` in the lines `θ=0`, `θ=π/2` preserve the problem and
`ss'` is `z→−z`; hence the eigenspace contains a function even under one and odd under the other, and after
rotation by π/2 it is even across `θ=0` and odd across `θ=π/2`. So it solves the mixed problem C on the quarter
octagon `0≤θ≤π/2`: Neumann on `θ=0`, Dirichlet on `θ=π/2`, Dirichlet on the sides centred at `0,π/2`, Neumann on
the side centred at π/4.

*Mixed Barta inequality.* Let `w>0` be smooth on the closure of a piecewise smooth domain, `−Δw ≥ μw`, and
outward `∂_n w ≥ 0` on the Neumann part. For `u` vanishing on the Dirichlet part,
`∫|∇u|² = ∫w²|∇(u/w)|² + ∫(−Δw/w)u² + ∫_{boundary}(∂_n w/w)u² ≥ μ∫u²`. For problems A and C explicit `w` with `μ=3.9` are
verified on every box of a subdivision **[C: verify_bolza_spectrum with barta.py; the same check rejects
μ=8.6 and μ=5.6]**.

*Enclosure of λ\*.* Let `ω=∏_k` (the eight side-circle equations `1+|z|²−2·2^{1/4}|z|cos(θ−kπ/4)`) and
`f̂=ω·P`, `P` a polynomial invariant under `D₈`, so that `f̂` vanishes exactly on `∂O`. With `σ=4/(1−|z|²)²` the residual
`‖Δf̂+λ̂f̂‖/‖f̂‖` is `<5·10⁻⁹` **[C]**, so there is a Dirichlet eigenvalue of `D₈`-invariant type in
`[3.83888725,3.83888727]`. It is the first one: every other `D₈`-invariant Dirichlet eigenvalue exceeds 6.28. Indeed `O`
lies in the disc `|z|²≤ρ_v²=√2−1` through its vertices; there `σ ≤ 4/(1−ρ_v²)²`, so by domain monotonicity in
the class of functions with angular modes in 4Z, the second eigenvalue is at least
`min(j_{0,2},j_{4,1})²(1−ρ_v²)²/(4ρ_v²) > 6.28` **[C: `J₀` has exactly one zero and `J₄` none in (0,5.51]]**.

We record for later the stronger form just proved: *(2.2) among functions on `O` with angular modes in 4Z and Dirichlet
data, and hence also among functions on `T` with Dirichlet data on one side and Neumann data on two, λ\* is
simple and the next eigenvalue exceeds* `GAP=6.28`. For the second class, realise `T` as the wedge of angle π/4 in `O` with
its Dirichlet side on `∂O`. Even reflection across the two Neumann sides extends a function on `T` to `O` and multiplies all
quadratic forms by 8. The extension is invariant under rotation by π/2, so its modes lie in 4Z. This embeds the
second class in the first (it is not all of it), and the first eigenfunction, being `D₈`-invariant, lies in the image.

### Proof part 3. An upper bound for the Kawazumi–Zhang invariant

**3.1 Crossing equations.** Let `X=Γ\H` be smooth of genus 2, `μ` its area measure divided by 4π,
`ω_1,ω_2` a basis of holomorphic 1-forms with `(i/2)∫ω_a∧ω̄_b=δ_ab`, and `F_a` the corresponding vectors of
weight 1 in `L²(Γ\G)`. Then `|F_a|²dμ=(i/2)ω_a∧ω̄_a`. Let `u_k`, `k≥1`, be a real `μ`-orthonormal basis of the
nonconstant eigenfunctions, eigenvalues `λ_k`, and `c_k=(∫F_aF̄_b u_k dμ)_{ab}`, a Hermitian 2×2 matrix. Averaging
the four-point function of the `F_a` over the unitary changes of basis `U(2)` leaves two invariants per `k`:
`Q_k=¼(tr c_k)²` and `T_k=⅓‖c_k−½tr(c_k)‖²`, both ≥0. *(Contract the averaged tensor
`δ_{14}δ_{23}Q+(δ_{13}δ_{24}−½δ_{14}δ_{23})T` with `δ_{14}δ_{23}` and with `δ_{13}δ_{24}`:
`(tr c)²=4Q` and `tr c²=2Q+3T`.)*

Kravchuk–Mazáč–Pal, *Automorphic spectra and the conformal bootstrap*, equations (180), (181) with `n=1` and
`l_1=2` (the number of weight-1 holomorphic forms), state: with

    F_p(λ)=Σ_{a+b+c=p−2} (−1)^a (2+a)_c (1−p)_b² / (c! (2−2p)_b b! (a!)²)
        ∏_{k=0}^{a−1}(λ+k+k²),

    even p≥2:  F_p(0)+Σ_k(Q_k−½T_k)F_p(λ_k) =  Σ_k T_kF_p(λ_k) ≥ 0,                (3.1)
    odd  p≥3:  F_p(0)+Σ_k(Q_k−½T_k)F_p(λ_k) = −Σ_k T_kF_p(λ_k) ≥ 0.                (3.2)

The nonnegative quantity is a sum of squared projections of `F_aF_b`-type products (symmetric for even `p`,
antisymmetric with one extra derivative structure for odd `p`) onto holomorphic forms of weight `p`. All sums
converge absolutely because `c_k` decays faster than any power of `λ_k`.

**3.2 Proposition.** `φ(X) = 3 Σ_k T_k/λ_k`.

*Proof.* The Kawazumi–Zhang invariant is `φ(X)=Σ_{l}(2/λ'_l)Σ_{m,n}|∫φ_l ω_mω̄_n|²`, the sum over the nonconstant spectrum of the Arakelov
metric, `ω_m` orthonormal for `(i/2)∫ω∧ω̄` and Laplacian normalised as `(1/πi)∂∂̄`; equivalently
`φ = 2Σ_{m,n}∬ G(z,w) ν_{mn}(z) ν̄_{mn}(w)`, where `ω_mω̄_n` denotes the form `ν_{mn}:=(i/2)ω_m∧ω̄_n` (not the bare
wedge product, which would multiply the squares by 4) and `G=Σ_lφ_lφ̄_l/λ'_l` is the
Green function of that Laplacian (inverse of the positive operator on functions of mean 0). This is the bi-form representation of
D'Hoker–Green (arXiv:1308.4597, subsection "The Zhang–Kawazumi invariant"), whose footnote there resolves the normalisation of `ω_m`. The trace `ν_11+ν_22` is twice the Arakelov volume form, so it is orthogonal to nonconstant
eigenfunctions and only the traceless part `θ` of `ν` contributes. The components of `θ` have total integral 0, and
for such forms the energy `∬ G θ θ̄` depends only on the complex structure (changing the conformal metric
changes `G` by functions of one variable). Hence it may be computed with the hyperbolic metric. In terms of the
standard `−Δ`, `λ'=λ/2π`, so with area-normalised eigenfunctions `φ_k=u_k/√(4π)`,
`φ=Σ_k(4π/λ_k)Σ_{ab}|∫φ_kθ_ab|² = Σ_kλ_k^{-1}‖c_k−½tr c_k‖² = 3ΣT_k/λ_k`.

*Check of normalisation.* The factor is also fixed by the singularity `φ ~ −log|2πv|` at the separating divisor,
which is the same in both descriptions; and for the Bolza surface the spectral side and formula (4.1) agree with
`φ(X_B)=0.519860385…`.

**3.3 Proposition [C: verify_dual].** If every `λ_k ≥ g:=3.838887`, then `φ(X) < 0.519866`.

*Proof.* The file `dual_certificate.json` gives rationals `a_p`, `b_p≥0`, `2≤p≤15`. Put `s_p=1` for even `p`, `−1`
for odd `p`. It is verified with Sturm sequences that on `[g,∞)`

    −Σa_pF_p(λ) ≥ 0,     Σ_p (a_p(½+s_p) − b_ps_p)F_p(λ) ≥ 1/λ.

Take `Σa_p`·(equality in (3.1)/(3.2)): `Σa_pF_p(0) + Σ_kQ_kΣa_pF_p(λ_k) − Σ_kT_kΣa_p(½+s_p)F_p(λ_k)=0`; and
`Σ_kT_kΣ_pb_ps_pF_p(λ_k) ≥ 0`. Therefore
`Σa_pF_p(0) ≥ Σ_kT_kΣ_p(a_p(½+s_p)−b_ps_p)F_p(λ_k) ≥ ΣT_k/λ_k`, and `3Σa_pF_p(0)<0.519866`.

If `λ₁(X)>λ*`, then all `λ_k>λ*≥3.83888725>g`, so `φ(X)<0.519866`.

### Proof part 4. The minimum of φ on genus two period matrices

**4.1 The formula.** Write `Ω=[[ρ,v],[v,σ]]`, `Y=Im Ω`, `y₁=Im ρ`, `y₂=Im σ`, `y₃=Im v≥0`, `det=y₁y₂−y₃²`, and
`x=e^{2πi(kσ+lρ+bv)}`. Let `Σc̃(m)q^m=(θ₂(8τ)−θ₃(8τ))/η(4τ)⁶=−q^{−1}+2−8q³+12q⁴−39q⁷+…`,
`D₁₁(x)=−2log|1−x|`, `D₂₂(x)=−4F(x)`, `F(x)=Re[Li₃(x)−log|x|·Li₂(x)]`. Then

    φ(Ω) = (π/6)(y₁+y₂−y₃) − (5π/6)·y₃(y₁−y₃)(y₂−y₃)/det + 5ζ(3)/(4π²det)
    − (5/(16π²det)) Σ c̃(4kl−b²)D₂₂(x) + ½Σ (4kl−b²)c̃(4kl−b²)D₁₁(x),
        (4.1)

the sums over `{(k,l,b): k,l≥0, (k,l)≠0, b∈Z} ∪ {(0,0,b): b>0}`; only `|b|≤√(4kl+1)` contributes.

*Source and domain of validity.* Pioline, *A theta lift representation for the Kawazumi–Zhang and Faltings invariants of genus-two
Riemann surfaces* (J. Number Theory 163 (2016)), Theorem 1 and Corollary 2, prove that `φ` is the theta lift of a weak Jacobi form
and that (4.1) holds, with absolute convergence, in a neighbourhood of the cusp `Y→∞`. We need it on the larger set

    W = {Ω: 0<y₃<min(y₁,y₂), det Y>1/4}.

*W is convex in Y*, as `√det` is concave on positive matrices. *Convergence on W.* With `L₁=y₁−y₃`, `L₂=y₂−y₃`,

    ky₂+ly₁+by₃ = kL₂+lL₁+(k+l+b)y₃,   and |b|≤k+l,

because `|b|≤√(4kl+1)` gives `b²≤4kl ≤4k²` if `k=l` (parity), and `b²≤4kl+1≤(k+l)²` if `k≠l`. So `|x|<1` for every term.
For `m=4kl−b²>0`: `|c̃(m)|=O(m^A e^{π√m})` (the coefficients are bounded in absolute value by those of
`(θ₂(8τ)+θ₃(8τ))/η(4τ)⁶`, which are nonnegative; evaluate that series at `Im τ=1/(4√m)`). With `M=[[k,b/2],[b/2,l]]`, `m=4det M`, one has
`t:=ky₂+ly₁+by₃=tr(M'Y)≥2√(det M·det Y)=√(m·det Y)`, so `2πt−π√m ≥ 2πt(1−1/(2√det Y))`, and
`t≥min(L₁,L₂)(k+l)`. The sums therefore converge uniformly on compact subsets of `W`, also after complexifying `ρ,v,σ` and
their conjugates slightly, and also up to the part `y₃=0`, `v∉Z` of the boundary. So the right side of (4.1) is real analytic on `W`.

*Identity on W.* `φ` is real analytic on period matrices of smooth curves: there it satisfies the elliptic equation
`(Δ_{Sp(4)}−5)φ=0` (D'Hoker–Green–Pioline–Russo). The remaining matrices form a locally finite union of complex
hypersurfaces, the `Sp(4,Z)`-images of `v=0`, along which `φ→+∞`. The complement of such a set in the connected
set `W` is connected, so (4.1), true near the cusp, is true on that complement. As the right side is locally bounded on `W`, no such
hypersurface meets `W`. By continuity (4.1) holds on `y₃=0`, `v∉Z`, `det Y>1/4` as well.

*Independent check (not used in the proof).* Direct quadrature of the theta lift at three matrices reproduced (4.1) to
about 8 digits.

**4.2 Reduction.** Let `X` be smooth. Its period matrices form an `Sp(4,Z)`-orbit. Choose one with maximal `det Y`,
then Minkowski-reduce `Y` with `GL₂(Z)`, translate the real parts, and use `diag(1,−1)`: `0≤2y₃≤y₁≤y₂`,
`|Re ρ|,|Re v|,|Re σ|≤½`, and `|det(CΩ+D)|≥1` for all bottom rows `(C,D)`. The last condition includes
`|u^T Ωu+d|≥1` for primitive integral `u`, `d∈Z`, thus `|ρ|,|σ|≥1`, `|ρ+σ−2v+d|≥1`, and `|det(Ω+S)|≥1` for integral symmetric `S`. Hence

    y₁≥√3/2,   det Y ≥ y₁y₂−y₁²/4 ≥ ¾y₁y₂ ≥ 9/16,

so (4.1) applies. The mirror image of `X` has period matrix `−Ω̄`, which satisfies the same conditions, and has the same `λ_k` and `φ`. So we may
also assume `Re v≥0`.

**4.3 Proposition.** Let `‖ΔΩ‖_B²=tr(Y_B^{-1}ΔΩ Y_B^{-1}ΔΩ̄)`, with `Ω_B` as in 4.4. If `Ω` is reduced as in 4.2, `Re v≥0`, `v≠0`, and `φ(Ω)≤0.519866`, then
`‖Ω−Ω_B‖_B<0.022`.

*Proof.* (a) *Size of a term.* Put `Q=k+l−|b|/2≥(k+l)/2`. As `y₃≤y₁/2`, `|x|≤e^{−2πy₁Q}≤q:=e^{−a}`, `a=√3πQ`. By
`|F(x)|≤Σ_n q^n(1/n³+a/n²)≤(1+a)q/(1−q)` (for each `n`, `e^{−nt}(1/n³+t/n²)` with `t=−log|x|` has `t`-derivative `−(t/n)e^{−nt}≤0`) and `det Y≥9/16`, the `D₂₂`
and `D₁₁` terms of index `(k,l,b)` together are at most `|c̃(m)|·(20(1+a)/(9π²)+|m|)·q/(1−q)`.

(b) *Tail.* For `k+l=N>40`: `m≤N²−b²≤(4/3)Q²`, since `(4/3)Q²−N²+b²=(N−2|b|)²/3`. The majorant of the
q-series at `y=√3/(8Q)`, after the modular inversions of `θ` and `η`, gives
`|c̃(m)|≤½e^{2πmy+π/(8y)}≤e^{2πQ/√3}`, and the term is at most `2Q²e^{−πQ/√3}`. Summing over at most `(N+1)(2N+1)` indices, with exact values of
`c̃` for `N≤40`, all terms outside an explicit list of 282 have total size `<10⁻⁶`; all terms with `(k,l)≠0` have total size `T<0.7`
**[C: verify_tail]**.

(c) *Region `y₂≥10`.* With `s=y₃/y₁∈[0,½]`, `α=y₁/y₂≤1`:
$$\frac{y_3(y_1-y_3)(y_2-y_3)}{\det Y}=y_1s(1-s)\frac{1-\alpha s}{1-\alpha s^2}\le y_1s(1-s)$$, so the first line of (4.1) without `ζ(3)` is at least
`(π/6)(y₂+y₁(1−s)(1−5s)) ≥ (π/6)(y₂−¾y₁)` (on `[0,½]`, `(1−s)(1−5s)≥−¾`). The `ζ(3)` term plus the `D₂₂` term of `(0,0,1)` is
`(5/(4π²det))(ζ(3)−F(e^{2πiv}))≥0`, because `Σr^n(1/n³+a/n²)`, `r=e^{−a}`, decreases in `a` from `ζ(3)`; the `D₁₁` term of `(0,0,1)`
is `−log|1−e^{2πiv}|≥−log 2`. If `y₁≤5`: `φ≥(π/6)(10−15/4)−log2−T>0.52`. If `y₁≥5`, the main part is at least
`(π/6)·(10/4)`, and the other terms are smaller than in (a), where the exponent was `a=√3πQ`. *Terms with `k≥1`.* As `0≤y₃≤y₁/2`,
`ky₂+ly₁+by₃≥k(y₂−y₁)+y₁Q=ky₂+(Q−k)y₁`, which is linear in `y₁∈[5,y₂]`, so its minimum is at an endpoint. With `y₂≥10` and `Q≥½`: at `y₁=5` it is
at least `5k+5Q`, and `2π(5k+5Q)−√3πQ≥(15−√3/2)π>14π`; at `y₁=y₂` it is at least `10Q`, and `20πQ−√3πQ≥(10−√3/2)π>9π`.
So the exponent grows by some `x≥9π`, and the term shrinks by a factor of at most `(1+x)e^{−x}≤(1+9π)e^{−9π}<30e^{−9π}`. *Terms with
`k=0`* (then `|b|≤1`): `2π(ly₁+by₃)≥2πy₁Q≥10πQ` gives the factor `(1+πd)e^{−πd}`, `d=5−√3/2`. Again `φ>0.52` **[C: verify_tail]**.

(d) *Region `y₂≤10`* **[C: cover.cpp]**. The box `Re ρ,Re σ∈[−½,½]`, `Re v∈[0,½]`, `y₁,y₂∈[0.8125,10]`, `y₃∈[0,5]` contains
the rest. It is subdivided until every box is of one of three kinds: a reduction condition of 4.2 fails on all of it;
it is contained in `‖Ω−Ω_B‖_B<0.022`; or `h:=det·(φ_{282}−0.519866−10⁻⁶)>0` on it, `φ_{282}` being (4.1) with
the listed terms. The third is proved with outward-rounded intervals by a second-order Taylor expansion of `h` at the centre, Gershgorin's bound for
the quadratic part and an explicit bound for third derivatives over the box; terms that are below `10⁻⁸` (`10⁻⁶` on wide boxes) are bounded in absolute value instead. Near `v=0`, `|v|<0.12`,
the program uses `|1−e^{2πiv}|≤2π|v|` and the inequality `ζ(3)≥F(e^{2πiv})`. The polylogarithm series and their tail bounds need
an argument of modulus at most 1, so a box on which a listed term with `(k,l)≠0` is neither bounded in absolute value nor certainly
of modulus `<1` is subdivided; for `(0,0,1)` this holds because `y₃≥0` on every box. The run performs 1 134 778 evaluations of the bound on
boxes. Separately, 146 245 are excluded and 3 937 lie in the ball. There are 500 490 evaluations with `h>0` and no unresolved boxes. *Control*: the box of radius `10⁻⁵` around
`Ω_B` is accepted when `0.519866` is replaced by `0.51962<φ(X_B)`, and refused at `0.519866`, where only the ball covers it.

**4.4 The Bolza period matrix.** `Ω_B=[[−1/3+2√2i/3, 1/3+√2i/3],[1/3+√2i/3, −1/3+2√2i/3]]` is a period matrix of `X_B`.

*Proof.* There are an integral symplectic `M` and `L∈GL₂(C)` with `L(I,Ω_B)=(I,Ω_B)M`, `M⁴=−1`, `L²` not scalar **[C: verify_period, exact
arithmetic]**. So the principally polarised abelian surface `A` of `Ω_B` has an automorphism `m` of order 8. If `A` were a product `E₁×E₂` of polarised elliptic
curves, `m` would permute the two factors (the components of the theta divisor). If it fixes them it has order dividing 12; if it exchanges
them `L²` is scalar. Both are excluded, so `A` is the Jacobian of a smooth curve `C`. By Torelli's theorem, and since `C` is hyperelliptic, `Aut(C)=Aut(A)`,
and `m⁴=−1` is the hyperelliptic involution. So `m` acts on `P¹` with order 4 and permutes the six branch points: these are the two fixed points
and one free orbit. Hence `C: y²=x(x⁴−1)`.

### Proof part 5. The local theorem

**5.1 Theorem.** If `X` is a closed hyperbolic surface of genus 2 with a period matrix `Ω` satisfying `‖Ω−Ω_B‖_B<0.022`, then
`λ₁(X)≤λ*`, with equality only if `X=X_B`.

Write `S=X_B`, metric `σ|dz|²`, `Δ=(4/σ)∂∂̄`; norms and integrals without further label are over `S` with its hyperbolic area, and
`‖Φ‖²=∫_S|Φ|²/σ dxdy` for `Φ∈H⁰(S,K²)`, a real vector space of dimension 6. Put `q=|Φ|/σ`, `t=‖Φ‖`.

**5.2 Parametrisation.** (Wolf; Sampson, Schoen–Yau.) For every marked `X` there is a unique harmonic diffeomorphism `w:S→X` in the marking, and
`X↦Φ`, its Hopf differential, is a homeomorphism (indeed a diffeomorphism) of Teichmüller space onto `H⁰(S,K²)`; write `X=X_Φ`. Let `h=log H_map`, `H_map` the holomorphic
energy density. The pulled-back metric is `eσ|dz|²+2Re(Φdz²)`, `e=e^h+q²e^{−h}`, with area density `Jσ`, `J=e^h−q²e^{−h}`, and

    Δh=2e^h−2q²e^{−h}−2=2J−2.

Write `J=1+η`, so `η=Δh/2`, and `|μ|=qe^{−h}` for the Beltrami coefficient of `w`. The maximum principle gives `h≥0`, and
`(2−Δ)h=2q²e^{−h}−2(e^h−1−h)≤2q²` gives `0≤h≤ψ:=(2−Δ)^{-1}(2q²)≤sup q²≤Q`, where `Q:=S₀t²` is defined below. Also `e/J=1+2m`, `m=|μ|²/(1−|μ|²)≤q²/(1−Q)`.
In these coordinates, for a function `u` on `S`, the Dirichlet integral and the variance on `X_Φ` are

    D(u)=∫(1+2m)|∇u|² − 8Re∫Φu_z̄²/(σJ) dxdy,      M(u)=∫u²J−(∫uJ)²/4π.

Let `D₀,M₀` be these at `Φ=0`. **If some space of functions carries `N=D−λ*M` with a negative direction `u`, then `λ₁(X_Φ)<λ*`** (`M(u)>0`,
because `N(u)<0≤D(u)`).

*Bound for Q.* The systole of `S` is `2arccosh(1+√2)` (Jenni), so discs of radius `arccosh(1+√2)`, `|z|²<√2−1`, are embedded, and the mean
value property for `Φ` in such a disc gives `t²≥|Φ(0)|²(π/12)(1−(1−(√2−1))³)`, hence

    sup q² ≤ Q:=S₀t²,   S₀=3/(4π(1−(2−√2)³)).

**5.3 Symmetry.** `E₀` is the λ\*-eigenspace: `E₀=span(f_x,f_y,f_z)`, orthonormal, permuted up to sign by the lifted octahedral group (section 2). In the coordinate
`x` on `P¹`, `H⁰(K²)={p(x)dx²/(x(x⁴−1)): deg p≤2}`, and this splits under the antipodal map `x→−1/x̄`, which acts isometrically, as

    Q₊=span_R{ix,1+x²,i(1−x²)} (even),   Q₋=span_R{x,1−x²,i(1+x²)} (odd).

Write `Φ=Φ₊+Φ₋`, `t²=t₊²+t₋²`. The functions of `E₀` are antipodally odd. Octahedral symmetry acts irreducibly on `Q₊` and `Q₋`; `Σ_j|Φ_j|²`, over
an orthonormal basis, is the same function for `Q₊` and `Q₋` (multiply the basis by `i`), and all sums over an orthonormal basis of
`E₀` are octahedrally invariant.

For `Φ₋∈Q₋`, `f∈E₀` let `v=V(Φ₋,f)`, a bilinear equivariant map with values in antipodally even functions with `∫v=0`. It is an explicit
approximation of the minimiser of `v↦D₀(v)−λ*M₀(v)−16Re∫Φ₋f_z̄v_z̄/σ`; it is given on `O` for `f=f_z` by a polynomial with angular modes
`≡4 mod 8` (for `Φ=x`, Neumann type) and `f̂·`(polynomial with modes `≡2 mod 4`) (for `Φ=1−x²`, zero on `∂O`), coefficients in
`correctors.json`, and is extended by equivariance. The prescribed functions have the symmetries of the stabiliser, so the extension
is consistent and lies in `H¹`; the modes give `∫v=0`. No optimality is used.

**5.4 Regime A: `t₊≤κt`, `κ=0.15`.** Take `u_f=f+V(Φ₋,f)`, `f∈E₀`, and the trace `Tr N=Σ_iN(u_{f_i})` over an orthonormal basis. Since `f` is an eigenfunction and `D₀(f,v)−λ*M₀(f,v)=0`,
`N(u)=[D₀(v)−λ*M₀(v)]+T₁+…+T₅` with

    T₁=∫2m|∇u|²,  T₂=−8Re∫Φu_z̄²/σ,  T₃=8Re∫Φu_z̄²(1−1/J)/σ,  T₄=−λ*∫u²η,
        T₅=λ*(∫uη)²/4π.

*Leading part.* In `T₂` the `ff` term has trace 0 (trace over `E₀` of an equivariant linear map `H⁰(K²)→` symmetric forms, no invariant vector); the
`fv` term involves only `Φ₋` by parity. Together with `D₀(v)−λ*M₀(v)` it contributes `−G t₋²`; by Schur's lemma this may be computed with the single
function `f_z` and an orthonormal basis `Φ_j` of `Q₋`: `−G=Σ_j[D₀(v_j)−λ*M₀(v_j)−16Re∫Φ_j(f_z)_z̄(v_j)_z̄/σ]`, `v_j=V(Φ_j,f_z)`. The terms of order `q²f²` in `T₁` and `T₄` are
`Σ_i(2∫q²|∇f_i|²+λ*∫q²f_i²−λ*∫ψf_i²)`, using the leading part `η₁=ψ−q²` of `η` (see (iii) below), and `∫ψf²=2∫q²K_f` with `K_f=(2−Δ)^{-1}f²`. By parity and Schur they equal `Lt²`,

    L=C₂−2λ*K,  C₂=Σ_j(2∫q_j²|∇f_z|²+λ*∫q_j²f_z²),  K=Σ_j∫q_j²K_{f_z}   (Φ_j an
        orthonormal basis of Q₋ or Q₊).

Similarly put `V₁=Σ_j∫|∇v_j|²`, `V₀=Σ_j∫v_j²`; by Schur's lemma the sums of `∫|∇v|²` and `∫v²` over the basis of `E₀` are `V₁t₋²≤v₁:=V₁t²` and `V₀t₋²≤v₀:=V₀t²`;
and `F₀=Σ∫f_i²=3`, `F₁=Σ∫|∇f_i|²=3λ*`.

*Remainders.* Let `r=√S₀·t≥sup q`, `H=e^Q−1`, `k=κ(2+κ)`, `E₂=Q²+½Q²e^Q`. We use:
(i) `0≤m≤q²/(1−Q)=q²+q²Q/(1−Q)`; (ii) `|η|≤H`, as `−Q≤−q²≤J−1≤e^h−1`; (iii) with `η₁=ψ−q²`, `|η₁|≤Q`, `χ=ψ−h`:
`(2−Δ)χ=2q²(1−e^{−h})+2(e^h−1−h)∈[0,2Q²+Q²e^Q]`, so `0≤χ≤E₂`, and `η−η₁=½(2−Δ)χ−χ` gives `|η−η₁|≤E₂`; (iv)
`1−1/J=η−η²/(1+η)`; (v) replacing `Φ` by `Φ₋` in `q²` or `η₁` changes them by at most `kQ`, resp. `2kQ`, since
`||Φ|²−|Φ₋|²|/σ²≤(2κ+κ²)S₀t²`; (vi) with `m₋`, `h₋`, `q₋` denoting `m`, `h`, `q` for `Φ₋` in place of `Φ`,
`|m−m₋|≤kQ(1+2Q)/(1−Q)²`.

*Proof of (vi).* First, `|h−h₋|≤kQ`. Subtracting the two equations for `h` and `h₋`,

    Δ(h−h₋) = 2(e^h−e^{h₋}) − 2q²(e^{−h}−e^{−h₋}) − 2(q²−q₋²)e^{−h₋}.

At a maximum of `h−h₋` where it is positive, the left side is `≤0`, the first term on the right is `≥2(h−h₋)` (as `h₋≥0`), the second is `≥0`, and the third is `≥−2kQ` by (v). So
`h−h₋≤kQ` everywhere; exchanging `Φ` and `Φ₋` gives the other sign. Now `m=u/(1−u)` with `u=|μ|²=q²e^{−2h}∈[0,Q]`, likewise `u₋=q₋²e^{−2h₋}∈[0,Q]`, and
`|u−u₋|≤|q²−q₋²|e^{−2h}+q₋²|e^{−2h}−e^{−2h₋}|≤kQ+2Q|h−h₋|≤kQ(1+2Q)`. Finally `|m−m₋|=|u−u₋|/((1−u)(1−u₋))`.

The antipodal map is an isometry of `S` that preserves `q₋`, hence also `h₋` (uniqueness of the solution) and `m₋`. So in the `f`–`v` part `4∫m∇f·∇v` of `T₁`, whose
factor `∇f·∇v` is antipodally odd, `m` may be replaced by `m−m₋`. By parity, the `f`–`v` cross terms vanish when the coefficient is antipodally even, i.e. built from `|Φ₋|²` alone, and so do the
`ff` and `vv` parts of `T₂` and `T₃` with coefficient `Φ₋` or `Φ₋η₁(Φ₋)`. With Cauchy–Schwarz over the basis this gives

    T₁ − lead ≤ C₂t²Q/(1−Q) + 4Qk(1+2Q)√(F₁v₁)/(1−Q)² + 2Qv₁/(1−Q)
    T₂ − lead ≤ 2rκv₁
    T₃ ≤ 2F₁rQ(κ+2k) + 2rF₁(E₂+H²/(1−H)) + 2r(2√(F₁v₁)+v₁)H/(1−H)
    T₄ − lead ≤ λ*F₀E₂ + 2λ*√(F₀v₀)(2Qk+E₂) + λ*v₀H
    T₅ ≤ λ*(√F₀+√v₀)²H².

(In `T₅`, `(∫uη)²≤4π∫u²·H²`.) Hence `Tr N≤(L−G(1−κ²))t²+remainders`. Each remainder divided by `t²` increases with `t`, so it is enough to test
`t=δ:=0.043`. Rigorous values: `L<1.795`, `G>2.41`, `C₂<2.72`, `V₁<4.48`, `V₀<0.54`, and
`Tr N<0` for `0<t≤δ` **[C: verify_local]**.

**5.5 Regime B: `t₊≥κt`.** Take `u=f∈E₀`, a unit vector. The first-order form is `N₁(Φ)(f,f)=−8Re∫Φf_z̄²/σ`; it vanishes on `Q₋` by parity. By equivariance, for
`Φ₊=a₁Φ_x+a₂Φ_y+a₃Φ_z` in an orthonormal basis of `Q₊` permuted by the group, its matrix is `c₀` times the symmetric matrix with zero diagonal and off-diagonal
entries `±a₁,±a₂,±a₃` (each `Φ`, e.g. `ix`, is invariant up to sign under the diagonal sign changes and pairs only the two other functions). It is trace free with
`Σν_i²=2c₀²t₊²`, so its lowest eigenvalue is at most `−c₀t₊/√3`. (If the lowest eigenvalue is `−a`, the others are `≥−a` with sum `a`, so their squares sum to at most `(2a)²+a²`; hence
`2c₀²t₊²≤6a²`.) For the corresponding `f`, each integral over the single `f` being at most the corresponding sum over a basis,

    N(f) ≤ −c₀κt/√3 + C₂t²/(1−Q) + 2rλ*H/(1−H) + λ*E₂ + λ*H²

(the term `−λ*∫ψf²≤0` is dropped). Divided by `t` the right side increases with `t`, and it is negative at `t=δ` with `c₀>1.995` **[C: verify_local]**.

So `λ₁(X_Φ)<λ*` whenever `0<‖Φ‖≤δ`. *Negative control:* both estimates fail at `t=0.2`, as the program confirms.

**5.6 How the constants are computed.** All integrals over `S` are twice integrals over `O` of polynomials in `z,z̄`, or such polynomials times `σ`, and are evaluated in ball arithmetic by
exact radial reduction. The non-polynomial data and their errors are:

* `f_z`: `f̂` of section 2, normalised. With the residual `ε<5·10⁻⁹` and the gap (2.2), `‖f−f̂‖≤2ε/(GAP−λ*)` and similarly for gradients.
* The differentials. With `ζ⁸=τ`, `x=ζ²`, the developing map is `z=CζF₁/F₀`, `F₀=₂F₁(¼,⅛;⅞;τ)`, `F₁=₂F₁(⅜,¼;9/8;τ)`, with `C` fixed by the vertex
  (Gauss), and $$\frac{x^{m/2}dx^2}{x(x^4-1)}=-4C^{-2-m}z^m F_0^{4+m} F_1^{-m}dz^2$$, by the Wronskian identity. Seven terms of the series in `z⁸` are kept; the tail is bounded by Cauchy's
  inequality at `|z|=0.9` with `|Φ|≤√S₀ tσ`: `|Φ−Φ̂|≤e_t‖Φ‖` on `O` for the basis elements with one residue of powers mod 8. In `1−x²`
  the powers are spaced by 4; bounding the tails of its two summands, which are orthogonal and of equal norm, separately gives `(1+(ρ_v/0.9)⁴)/√2·e_t≤e_t`, `ρ_v` the vertex radius of `O`.
  As `∫_S1/σ dxdy≤π/4`, `|‖Φ‖−‖Φ̂‖|≤e_n‖Φ‖` with `e_n=(√π/2)e_t<1`, so the normalised `q_j`, `q̂_j` differ by at most `e_q=(e_t/4+√S₀e_n)/(1−e_n)`.
* `K_f`: a polynomial `k` with residual `ϱ=(2−Δ)k−f̂²` on `O` and normal derivative `∂_nk` on `∂O`. Split `Σ(q_j²K_f−q̂_j²k)=Σq̂_j²(K_f−k)+Σ(q_j²−q̂_j²)K_f`. The second part has integral at most `3(2√S₀e_q+e_q²)/2`, as `∫K_f=½`. By duality,
  `|∫Σq̂_j²(K_f−k)|≤sup P̂·(‖f²−f̂²‖₁+‖ϱ‖₁+‖∂_nk‖₁)`, where `P̂=(2−Δ)^{-1}Σq̂_j²`, `0≤P̂≤(3/2)(√S₀+e_q)²`, and `‖f²−f̂²‖₁≤e₀(2+e₀)` with `e₀=‖f−f̂‖`. The boundary norm is a rigorous complex integral.
* `f_x` on `O`: it has modes `≡2 mod 4` and Neumann data, and up to symmetry solves the same mixed problem (2.2). A Ritz polynomial with
  excess `x=D/M−λ*` satisfies `‖∇(f_x−f̂_x)‖≤√(x·GAP/(GAP−λ*))+x(√λ*+1)`; `f_y` is its rotation by π/2 in the sphere coordinate `x`, i.e. by π/4 on `O`.

**5.7 Period matrices.** Let `ω_i` be the basis of `H⁰(S,K)` with periods `(I,Ω_B)`, and `ω_i^μ` the corresponding forms of `X_Φ`, transported by `w`.
Then `ω^μ−ω=a+b`, `a` of type (1,0), `b=μ(ω+a)` of type (0,1), and `a+b` has zero `A`-periods, so `∫(a+b)∧\overline{(a+b)}=0`, i.e. `‖a‖=‖b‖≤k‖ω‖/(1−k)`, `k:=√S₀·t≥sup|μ|`. Moreover
`(Ω−Ω_B)_{ij}=∫ω_i∧ω_j^μ=∫ω_i∧μ(ω_j+a_j)` and `|μ−Φ̄/σ|=q(1−e^{−h})≤k³`. In an orthonormal basis `e₁,e₂` of `H⁰(S,K)`, which is what `‖·‖_B` measures,

    ‖Ω(Φ)−Ω_B‖_B ≥ 2√κ_B·t − 2√2(k²/(1−k)+k³),     κ_B t²=Σ_{ij}|⟨e_ie_j,Φ⟩|².

The last sum is a multiple of `‖Φ‖²` by Schur's lemma, since `H⁰(K²)=Sym²H⁰(K)` is an irreducible complex representation of dimension 3. Evaluated at `Φ_0=dx²/(x(x⁴−1))=(dx/y)²`:
`κ_B=‖Φ_0‖²/U²`, `U=∫_S|dx|²/|x(x⁴−1)|=(π/2)∏_{α=1/8,1/2,3/8}Γ(α)/Γ(1−α)` as area integral. So `‖Ω(Φ)−Ω_B‖_B>0.022` if `‖Φ‖=δ` **[C: verify_local]**.

**5.8 End of the proof of 5.1.** Let `U={Ω∈H₂:‖Ω−Ω_B‖_B<0.022}`, a convex, hence connected, set, and `W'={Φ:‖Φ‖<δ, Ω(Φ)∈U}`. The period map `Φ↦Ω(Φ)` from Teichmüller space to `H₂` is continuous, and
open: in genus 2 its differential `Sym²H⁰(K)→H⁰(K²)` (dual form) is an isomorphism at every point. By 5.7 the closure of `W'` in the closed ball `‖Φ‖≤δ` meets `‖Φ‖=δ` in no point with `Ω∈U`; so
`W'→U` is proper. Its image is nonempty, open and closed, thus equal to `U`. Let `X` have a period matrix `Ω∈U`. Then `Ω=Ω(Φ)` with `‖Φ‖<δ`, and by Torelli's theorem `X≅X_Φ`
(isometric for the hyperbolic metrics). If `Φ=0` then `X=X_B`; otherwise 5.4 and 5.5 give `λ₁(X)<λ*`.

### Proof part 6. Conclusion

Let `X` be a smooth closed hyperbolic surface of genus 2 with `λ₁(X)≥λ*`. All nonzero eigenvalues are at least `λ*>3.838887`, so `φ(X)<0.519866` by 3.3. Replace `X` by its mirror image if necessary and take the
reduced period matrix of 4.2; `v≠0` because `X` is smooth. By 4.3, `‖Ω−Ω_B‖_B<0.022`. By 5.1, `λ₁(X)≤λ*`, with equality only for `X=X_B` (`X_B` is its own
mirror image). Together with section 1 for orbifolds with cone points, and section 2, which gives `λ₁(X_B)=λ*`, this proves the theorem.

### Proof part 7. What is used, and what is computed

*Published results used as stated.* Yang–Yau (with Hersch's argument) for `λ₁·Area`; Payne–Weinberger/Bebendorf; the crossing equations of Kravchuk–Mazáč–Pal (arXiv:2111.12716); the spectral definition of the
Kawazumi–Zhang invariant (Kawazumi; Zhang; D'Hoker–Green) and its Laplace equation (D'Hoker–Green–Pioline–Russo); Pioline's theta lift and Fourier expansion near the cusp (arXiv:1504.04182);
Wolf's parametrisation of Teichmüller space; Torelli's theorem; Jenni's value of the systole of the Bolza surface.

*Caveats.* Pioline introduces the paper as aiming at a physicist's level of rigour in places. We use only its Theorem 1 and Corollary 2, near the cusp, and extend them
ourselves. The proof is computer assisted: the statements marked **[C]** are established by the programs in `verification/`, in ball arithmetic (Arb through python-flint), exact rational arithmetic, or
(cover.cpp) double-precision interval arithmetic with every operation rounded outward. Nothing here has been formalised in a proof assistant.

## 5. Limitations and Open Questions

The argument has no proof-assistant verification. The analytic reductions require mathematical review. The cover assumes IEEE binary64 with contraction disabled and no unsafe reassociation.

Pioline's Theorem 1 and Corollary 2 are external inputs. Section 3.2 of that work uses a physicist's standard of rigor, and §3.3 discards a boundary integral without detailing the gradient estimates. Independently justifying that step would strengthen the global argument. The continuation in proof part 4 assumes the cusp formula. Normalization matters because the dual bound $3B$ is about 0.5198652 against the Bolza value near 0.5198604. A relative error of order $10^{-5}$ could matter. The numerical comparison in part 3 is a cross-check.

The reviewed local program used $(1-e_q)^2$ in the lower bound for $\kappa_B$. The public replay uses $(1+e_n)^{-2}$ because the norm estimate in part 5.6 gives $\|\widehat\Phi\|\le(1+e_n)\|\Phi\|$. The change affects displacement by about $2\times10^{-9}$, leaving approximately 0.026395517 against 0.022.

Review independence was limited. Both automated audits and both blind readers came from the same model family. The first audit supplied derivations or code for four repairs involving the cross term, Neumann potential, differential tails and tail endpoint. Later readers judged these repairs under a study-specific waiver. Another family supplied only an informal early reading. The forward citation search was partial and seven items were unavailable for full review. We make no exhaustive priority claim.

The proof supplies no quantitative global stability estimate. The genus-three Klein quartic conjecture and higher genera remain outside its scope.

## 6. Provenance, Verification Summary, and References

The proof and programs were AI-authored and internally reviewed. An offline replay checked the original computational certificates. The public adaptation retains the three witness tables, checks the box counts explicitly and uses the conservative norm factor described above. Run `verification/replay.py` to reproduce C1. The final success marker covers the numerical tests only. T1 also requires the arguments in Section 4.

### References

- Alexander Strohmaier and Ville Uski, [An algorithm for the computation of eigenvalues, spectral zeta functions and zeta-determinants on hyperbolic surfaces](https://arxiv.org/abs/1110.2150), p. 26, conjecture for surfaces.
- Petr Kravchuk, Dalimil Mazáč and Sridip Pal, [Automorphic Spectra and the Conformal Bootstrap](https://arxiv.org/abs/2111.12716), Theorem 1.1, equations (180)–(181) and §4.5.
- Eric D’Hoker and Michael B. Green, [Zhang–Kawazumi Invariants and Superstring Amplitudes](https://arxiv.org/abs/1308.4597), p. 18, bi-form representation and footnote 8.
- Eric D’Hoker, Michael B. Green, Boris Pioline and Rodolfo Russo, [Matching the $D^6R^4$ interaction at two-loops](https://arxiv.org/abs/1405.6226), eigenvalue-five equation on the smooth locus.
- Boris Pioline, [A Theta lift representation for the Kawazumi-Zhang and Faltings invariants of genus-two Riemann surfaces](https://arxiv.org/abs/1504.04182), Theorem 1 and Corollary 2.
