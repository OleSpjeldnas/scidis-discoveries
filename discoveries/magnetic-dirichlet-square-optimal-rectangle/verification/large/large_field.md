# The magnetic Dirichlet eigenvalue of rectangles of area one: large field

## 0. Statement

For t ∈ ℝ let R_t = (−a/2, a/2) × (−b/2, b/2), a = e^t, b = e^{−t}; all R_t have area 1 and R_0 is the unit square. Let λ(B,t) be the lowest eigenvalue of the magnetic Laplacian (−i∇−A)², curl A = B, on R_t with Dirichlet boundary conditions. R_t is simply connected, so λ does not depend on the choice of A.

**Theorem.**
- (Tail) λ(B,t) ≥ λ(B,0) for B ≥ 350 and 0 ≤ t ≤ ln √2.
- (Bounded) λ(B,t) ≥ λ(B,0) for 140 ≤ B ≤ 350 and 0 ≤ t ≤ ln √2.

The same holds for −t (rotate by 90°) and for −B (complex conjugation). The proof is computer-assisted: finitely many explicit inequalities are verified by programs. Section 7 describes the programs, their boxes and margins; Appendix B proves the bound for rounding errors.

**Plan.** The lowest eigenvalue is written as λ = B + 1/N, where N(B,t) is the norm of an explicit compact operator, so the claim is N(B,t) ≤ N(B,0).
- *Away from the square* (Section 3) an upper bound for N(B,t) is compared with a lower bound for N(B,0).
- *Near the square* (Sections 4-6) we show ∂_t² ln N < 0. Since N is even in t, ∂_t ln N = 0 at t = 0, and N decreases for t > 0.

Both steps are done twice: on boxes [B₁,B₂] × [t₀,t₁] for B ≤ 350, with all constants recomputed on each box, and for all B ≥ 350 at once, with constants evaluated at B = 350 and a monotonicity argument in B.

## 1. Setting

### 1.1 Notation
Φ = Φ_t is the torsion function: −ΔΦ = 1 in R_t, Φ = 0 on ∂R_t. We put

m = m_t = Φ_t(0), M = M_t = 2Bm_t, X = 2BΦ, Γ = |∇Φ|², Z = ∫_{R_t} e^X.

z = x+iy is the complex coordinate, ∂ = ½(∂_x−i∂_y), ∂̄ = ½(∂_x+i∂_y). ‖·‖ is the norm of L²(R_t), ⟨f,g⟩ = ∫ f̄ g, and ‖·‖_S the norm over a subset S; |z| ≥ r in an index means z ∈ R_t, |z| ≥ r. Points are also written in *scaled coordinates* (X₁,Y₁) = (x/a, y/b) ∈ (−½,½)². (𝒞f)(z) = (1/π)∫_{R_t} f(ζ)/(z−ζ) is the Cauchy transform; ∂̄𝒞f = f.

A dot is the derivative at s = 0 with respect to a parameter s; "step" is the function s(x) = 10x³−15x⁴+6x⁵ on [0,1], for which 0 ≤ s' ≤ 1.875 and |s''| ≤ 10/√3 < 5.7736.

*Letters with more than one meaning; the section decides.*
- r: a radius; in 5.4 and 6.2 the quotient Φ̃̇/Φ, with r' for Φ̃̈/Φ. r₁, r₂: radii; r₁', r₂' (moduli 𝗋₁, 𝗋₂) are coefficients in the trial functions of 4.3.
- h: a trial function (2.3), the harmonic function of F4, a cell radius (3.1), a length on a normal segment (6.2); h_n, h_j: Laurent coefficients (4.3) and constants of Lemma 5.3.
- y: the coordinate; in 3.3 and Lemma 6.4 the integration variable λs². p: a function in F1, a bound in (3.1), the number √(EZ)/2π from (5.1) on; an integer in I(p,W). q: e^{−2πb/a} in 4.1, A.1 and A.3 (there also Re(a/2b)); a power of B in 6.5.
- W: a dual function (1.2, 4), a weight (3.3, 6.3, 6.5), W₀, W₁ ends of a strip (6.2). ρ: a splitting distance. θ: a bound for the ratio of the first two eigenvalues; in (3.3) the angle.

### 1.2 Factorisation and dual form
Choose A = B(∂_yΦ, −∂_xΦ). Then curl A = −BΔΦ = B, div A = 0, and direct computation gives (−i∇−A)² = D*D + B with

Du = e^{BΦ} 2∂̄(e^{−BΦ}u), D*W = −e^{−BΦ} 2∂(e^{BΦ}W),

D with domain H¹₀(R_t). If ‖Du‖ = 0 then e^{−BΦ}u is holomorphic with zero boundary values, so u = 0. Hence D*D > 0, the operator T = (D*D)^{−1} is compact and positive, and

λ(B,t) = B + 1/N(B,t), N(B,t) = ‖T‖ = largest eigenvalue of T. (1.1)

**So the Theorem says N(B,t) ≤ N(B,0).**

*Regularity.* Let D*Du = Eu, u ∈ H¹₀. Then −Δu is a combination of u and ∇u with continuous coefficients. Odd reflection in the sides turns the Dirichlet problem on R_t into one on a torus, with the right-hand side reflected oddly; by L^p theory on the torus and bootstrapping, u and Φ lie in W^{2,p}(R_t) for all p < ∞, corners included. So ∇Φ and ∇u are Hölder continuous on the closed rectangle.

*First-order system.* Write u = e^{BΦ}v, w = Du = e^{−BΦ}ω. Then

∂̄v = ½e^{−X}ω, −2∂ω = E e^X v, ‖w‖² = E‖u‖². (1.2)

v ∈ W^{2,p}, v = 0 on ∂R_t, ω ∈ W^{1,p}. All integrations by parts below are legitimate for such functions.

**Lemma 1.1 (dual form).** For f ∈ L²(R_t): ⟨f,Tf⟩ = min{‖W‖² : W ∈ L², D*W = f in the sense of distributions}, attained by W = DTf.
*Proof.* DTf is admissible and ‖DTf‖² = ⟨Tf,f⟩. If W is admissible, then ⟨W,Dφ⟩ = ⟨f,φ⟩ for φ ∈ C_c^∞, hence for φ ∈ H¹₀. With φ = Tf: ⟨W,DTf⟩ = ⟨f,Tf⟩ = ‖DTf‖², so ‖DTf‖ ≤ ‖W‖. ∎

**Lemma 1.2 (explicit solution).** Let f ∈ L² and let G be holomorphic near the closed rectangle. Define W by e^{BΦ}W̄ = −½[𝒞(e^{BΦ}f̄) − G·(1/π)∫e^{BΦ}f̄]. Then D*W = f. So ⟨f,Tf⟩ ≤ ‖W‖², and f̄ ↦ −W̄ has the kernel

K_G(z,ζ) = (1/2π) e^{−BΦ(z)+BΦ(ζ)} [1/(z−ζ) − G(z)]. (1.3)

If ∫e^{BΦ}f̄ = 0, then G may be any bounded measurable function.
*Proof.* ∂̄(e^{BΦ}W̄) = −½e^{BΦ}f̄; conjugate and use Lemma 1.1. ∎

### 1.3 Parity and reality
Φ is even in x and in y. So T commutes with f(z) ↦ f(−z) and with the antilinear map f^♯(z) = conj f(z̄) (note ∂̄(f^♯) = (∂̄f)^♯). Hence T preserves the spaces of even and of odd functions. Let N_e(B,t) and N_o(B,t) be the largest eigenvalues of T on them; N = max(N_e,N_o). In each sector there is a top eigenfunction with u^♯ = u.

**From now on E = 1/N_e(B,t), and u is an even eigenfunction for it with u^♯ = u, ‖u‖ = 1.** Then v is even with real Taylor coefficients at 0, ω is odd. No simplicity is assumed at this stage. That N_e > N_o and that N_e is a simple eigenvalue is *proved*, box by box, by the bounds θ < 1, θ_o < 1 of Lemma 5.1 (for B ≤ 350) and Lemma 6.6 (for B ≥ 350); only then is differentiability in t used (Section 4.2).

⟨·⟩_w denotes the integral against |w|²/E, and ⟨·⟩_u the integral against |u|²; both have total mass 1.

## 2. Elementary facts

**F1.** 0 ≤ −Φ_xx ≤ 1, 0 ≤ −Φ_yy ≤ 1. So Φ is concave in x and in y; it is even in each; it decreases in |x|, in |y| and along rays from 0.
*Proof.* p = −Φ_xx is harmonic and lies in all L^p. On the open horizontal sides p = 0, on the open vertical sides Φ_yy = 0, so p = 1. The difference of p and the harmonic measure of the vertical sides, reflected oddly, is a harmonic function on a torus minus the corner points, odd in reflections and in L²; an isolated singularity in L² can only be logarithmic, which oddness excludes. So the difference is harmonic on the torus and odd, i.e. 0. The same for −Φ_yy = 1−p. ∎

**F2.** Put φ_t(X₁,Y₁) = Φ_t(aX₁,bY₁). Then |∂_tφ_t| ≤ 2φ_t, so φ_t ≥ e^{−2|t−t'|}φ_{t'}.
*Proof.* With L = −e^{−2t}∂²_{X₁}−e^{2t}∂²_{Y₁}: Lφ = 1. Differentiating in t, L∂_tφ = −2e^{−2t}φ_{X₁X₁}+2e^{2t}φ_{Y₁Y₁} = 2p−2(1−p) ∈ [−2,2] = [L(−2φ), L(2φ)]. Use the maximum principle. ∎

**F3.** |∇Φ| ≤ γ_Φ := 0.3713·max(a,b). Moreover |Φ_x| ≤ (4b/π²)Σ_{j≥0}(−1)^j n^{−2}cos(nπy/b), n = 2j+1, and the same for Φ_y with a, x in place of b, y.
*Proof.* Let Φ^S be the torsion function of the half-strip {x < a/2, |y| < b/2}. Φ ≤ Φ^S and both vanish on x = a/2, so there −Φ_x ≤ −Φ^S_x = (4b/π²)Σ(−1)^jn^{−2}cos(nπy/b). By F1 −Φ_x increases in x, which gives the second claim. The series decreases in |y| (its derivative is −(4/π)·½artanh(sin(π|y|/b))), and at y = 0 it equals 4bG/π², G = 0.91597 (Catalan), 4G/π² < 0.3713. Finally |∇Φ|² is subharmonic (Δ|∇Φ|² = 2|D²Φ|²), so its maximum is on the boundary, where only the normal derivative is present. ∎

**F4.** h := Φ−m+|z|²/4 is harmonic, h(0) = 0. If b ≤ a, Z ≥ (2π/B)e^M(1−e^{−Bb²/8}).
*Proof.* By Jensen the mean of e^{2Bh} over circles is ≥ 1; integrate e^{M−Br²/2}e^{2Bh} over |z| < b/2. ∎

**F5.** √Φ is concave (L. G. Makar-Limanov, *Solution of Dirichlet's problem for the equation Δu = −1 in a convex region*, Math. Notes 9 (1971), 52-53). Consequences: (i) |z|²|∇Φ|² ≥ 4Φ(√m−√Φ)²; (ii) if n is the distance from the boundary point along a ray from 0, then n ∂_nX ≤ 2X.
*Proof.* (i) Along the ray f = √Φ is concave with f(0) = √m, so −f'(r) ≥ (f(0)−f(r))/r, and |∇Φ| ≥ 2f|f'|. (ii) √X is concave in n and 0 at n = 0, so n∂_n√X ≤ √X. ∎

**F6.** If g is holomorphic in R_t and ∫e^{−X}|g|² < ∞, then ∫e^{−X}ωg = 0.
*Proof.* D*(e^{−BΦ}ḡ) = 0, and w = Du with u ∈ H¹₀. ∎

**F7.** For ρ > 0 the operator with kernel (1/2π)e^{−BΦ(z)+BΦ(ζ)}(z−ζ)^{−1}1_{|z−ζ|<ρ} has norm at most 𝔫 := ρe^{γ_ΦBρ}.
*Proof.* Schur's test: |Φ(z)−Φ(ζ)| ≤ γ_Φ|z−ζ|, and ∫_{|ζ|<ρ}|ζ|^{−1}/2π = ρ. ∎

**F8.** Let S ⊂ ℝ² have area ≤ 1. Then ∫_{ζ∈S,|z−ζ|>ρ}|z−ζ|^{−2} ≤ 2π ln(1.5/ρ) for 0 < ρ < 1, and ∫_S|z−ζ|^{−1} ≤ 2√π.
*Proof.* Rearrangement: the worst set is an annulus, resp. a disc, around z; its outer radius is at most (1/π+ρ²)^{1/2} < 1.5, resp. π^{−1/2}. ∎

**Lemma 2.3 (trial functions).** Let h be holomorphic near the closed rectangle and u_h = e^{BΦ}h(1−e^{−X}). Then
‖Du_h‖² = A(h) := 2B∫|h|²(1−e^{−X}) + 4∫|h'|²(X−1+e^{−X}), ‖u_h‖² ≥ ∫e^X|h|²−2∫|h|²,
and N ≥ ‖u_h‖²/A(h). In particular (h = 1) N ≥ (Z−2)/(2B).
*Proof.* Du_h = e^{−BΦ}h·2B·2∂̄Φ, so ‖Du_h‖² = ∫|h|²4B²|∇Φ|²e^{−X}. For ψ = X−1+e^{−X} we have Δψ = 4B²|∇Φ|²e^{−X}−2B(1−e^{−X}), and ψ = 0, ∇ψ = 0 on ∂R_t. So ∫|h|²Δψ = ∫ψΔ|h|² = 4∫ψ|h'|². The second claim is (1−e^{−X})² ≥ 1−2e^{−X}. The third is the variational principle N = max‖u‖²/‖Du‖². ∎
If h is even, u_h is even, so the bound holds for N_e as well.

*At t = 0* we use h = 1+cz⁴, c real. ln|h|² is subharmonic and 0 at 0, so F4's argument gives ∫e^X|h|² ≥ (2π/B)e^{M_0}(1−e^{−B/8}) and
N(B,0) ≥ [(2π/B)e^{M_0}(1−e^{−B/8})−2∫|h|²]/A(h). (2.1)

## 3. Direct comparison away from the square

### 3.1 Integrals on cells
Grids live in scaled coordinates; a cell then has an area independent of t. A cell is a product of intervals in the quarter x,y ≥ 0; the other three images are obtained by symmetry. Let z_mid be its mid-point at the mid-time of the t-interval, and h a bound for |z−z_mid| for all points of the cell and all t.

**(3.1) Bounds for ∫_cell e^{−X}.** Let B ∈ [B₁,B₂].
- *Upper bound I⁺.* By F1, along one edge direction Φ is at least the linear interpolant of its two end values, and in the other direction it is smallest on the outer edge. So the mean of e^{−X} over the cell is at most ∫₀¹e^{−p−du}du, where p ≤ p+d are lower bounds of 2B₁Φ at the two outer corners. We take the smaller of the two directions. (If d < 10^{−7}, d is replaced by 10^{−7} and the result multiplied by 1+3·10^{−7} ≥ e^{10^{−7}}.)
- *Lower bound I⁻.* By Jensen and concavity in each variable the mean is ≥ exp(−2B₂Φ(mid-point)).
- I⁰ := area × (a lower bound of e^{−X} at the inner corner) ≤ area × min e^{−X}.

Φ is computed at the mid-time and moved to all t of the box by F2.

**(3.2) Products.** Let f = f(z_mid)+ℓ+q on the cell, where at each t ℓ is linear with mean 0, |f−f(z_mid)| ≤ L and |q| ≤ q̄ (the displacement of z_mid with t is part of q). Then
∫_cell e^{−X}f ≤ I⁺f(z_mid)⁺ − I⁻f(z_mid)⁻ + (I⁺−I⁰)L + I⁰q̄.
*Proof.* Let c = I⁰/area ≤ min e^{−X}. ∫e^{−X}(ℓ+q) = ∫(e^{−X}−c)(ℓ+q)+c∫q, since ∫ℓ = 0. The first integral is at most (∫e^{−X}−c·area)L. ∎
For f = Re F conj(P) with holomorphic F, P the bounds L, q̄ come from |F'|, |F''|, |P'|, |P''| on the cell (function `product_parts`). Cells cut by the circle |z| = r₀ that bounds the region of integration are estimated by absolute values.

**(3.3) Moments.** For j ≥ 1, on |ζ| = r we have e^X = e^{M−Br²/2}e^{2Bh}, and by symmetry
∫_{|ζ|=r}e^Xζ^{2j}dθ = 4r^{2j}e^{M−Br²/2}∫₀^{π/2}e^{2Bh}cos 2jθ dθ.
The program encloses e^{2Bh} on polar cells between e_l and e_u and bounds the angular integral by |Σ½(e_l+e_u)∫cos 2jθ|+Σ½(e_u−e_l)Δθ. So cancellation is kept. h is enclosed from its Taylor series at 0 (Appendix A.3).

**(3.4) Pair sums.** Double integrals ∬e^{−X(z)}e^{X(ζ)−M}|k(z,ζ)|² with |z−ζ| > ρ are bounded by sums over pairs of cells of a coarser grid. For a pair whose cells may come closer than ρ to each other (or z to −ζ) every factor 1/|z∓ζ| in k is bounded by 1/max(dist,ρ); otherwise k is bounded by |k(z_mid,ζ_mid)| plus a bound of its variation. k is averaged over ±ζ first where parity allows it, and the squares are averaged over ζ and ζ̄, which covers all images of the ζ-cell.

### 3.2 The upper bound for N(B,t) on boxes

Fix radii r₁ < r₀ with r₀−r₁ > ρ, and an odd polynomial G with real coefficients (found by least squares so that F̂ = 1/z−G is small in the weighted norm; any choice is admissible). Let f be even or odd, ‖f‖ = 1, and use Lemma 1.2 with this G if f is even, and with 0 if f is odd. Split K_G = near part (|z−ζ| < ρ, only of 1/(z−ζ)) + rest. The near part has norm ≤ 𝔫 (F7), the rest is bounded by its Hilbert-Schmidt norm on functions of the given parity, i.e. with the kernel averaged over ±ζ. This gives

N_e ≤ ((𝔉_e)^{1/2}/2π+𝔫)², N_o ≤ ((𝔉_o)^{1/2}/2π+𝔫)², 𝔉 = ∬e^{−X(z)+X(ζ)}|k|², k_e = z/(z²−ζ²)−G(z), k_o = ζ/(z²−ζ²), (3.5a)

(for pairs with |z∓ζ| > ρ; otherwise the corresponding half of the kernel is absent). For |z| ≥ r₀, |ζ| < r₁ there is no near part, and

k_e = F̂+ζ²z^{−3}+ζ⁴z^{−5}+ζ⁶z^{−5}(z²−ζ²)^{−1}.

Put P = ∫_{|z|≥r₀}e^{−X}|F̂|², J_k = ∫_{|z|≥r₀}e^{−X}|z|^{−k}, I_k = |∫_{|z|≥r₀}e^{−X}F̂ conj(z^{−k})|, Q_k^j = ∫_{|ζ|<r₁}e^X|ζ|^k(1−|ζ|²/r₀²)^{−j}, M_{2j} = |∫_{|ζ|<r₁}e^Xζ^{2j}|. Expanding the square, separating the variables in the cross terms of F̂ with ζ²z^{−3} and ζ⁴z^{−5}, and using Cauchy-Schwarz and Minkowski for the rest, the contribution of these pairs is at most

even: P Q₀⁰ + 2M₂I₃ + 2M₄I₅ + 2Q₆¹(P J₁₄)^{1/2} + ((Q₄⁰J₆)^{1/2}+(Q₈⁰J₁₀)^{1/2}+(Q₁₂²J₁₄)^{1/2})²; odd: Q₂²J₄. (3.5b)

All other pairs are estimated by (3.4).

**(3.5) The test.** Let e^{M_t}F_t be the resulting bound for max(N_e,N_o), and N(B,0) ≥ e^{M_0}F_0 the bound (2.1). Then N(B,t) < N(B,0) follows from

ℓ := ln(F_t/F_0) < 2B(m_0−m_t).

On a t-cell the program first verifies ∂_tm < 0 in ball arithmetic; so m_t ≤ m_{t₀} on [t₀,t₁], and 2B₁(m_0−m_{t₀}) is a lower bound of the right side.

**Theorem 3.2.** N(B,t) < N(B,0) (a) for 140 ≤ B ≤ 350, t ∈ [0.029, 0.0495]; (b) for 140 ≤ B ≤ 350, t ∈ [0.0495, 0.34658].
*Proof.* ℓ < 2B₁(m_0−m_{t₀}) is verified by `box_direct.py` on boxes that cover these sets (certificates `direct_high`, `direct_all`). G and ρ = 2/B_* are kept fixed on groups of consecutive B-boxes, which is admissible. ∎

### 3.3 All B ≥ 350

**Theorem 3.3.** N(B,t) < N(B,0) for B ≥ 350 and t ∈ [0.0535, 0.34658].
*Proof.* Parity is not needed here. Let G be an odd real polynomial, F̂ = 1/z−G, r₁ < r₀, ρ = 2/B, r₀−r₁ > ρ. For |z| ≥ r₀, |ζ| < r₁ write

1/(z−ζ)−G = F̂+ζ/z²+ζ²/(z²(z−ζ)). (3.6)

Since Φ(−ζ) = Φ(ζ), |k|² may be averaged over ±ζ. In the cross term with F̂ the average of the last two terms is ζ²/(z(z²−ζ²)); the square of their sum is |ζ|²|z|^{−4}|1−ζ/z|^{−2} ≤ |ζ|²|z|^{−4}(1−|ζ|/r₀)^{−2}. For |ζ| ≥ r₁ we have e^{X(ζ)} ≤ e^{M−Y}, Y = 2Bc r₁², where c is the smallest of the constants c_l defined next, by F1. For |z| < r₀, e^{−X} ≤ ε_b := e^{−2BΦ_b}, Φ_b ≤ min_{|z|=r₀}Φ. In these two regions |k|² ≤ 2|z−ζ|^{−2}+2|G|², |G|² ≤ 2|F̂|²+2r₀^{−2} for |z| ≥ r₀, and F8 applies.

*Sector constants.* Divide the quadrant into 16 sectors of angle π/32. From the Taylor series of h one obtains c_l with Φ ≤ m−c_l|z|² for |z| ≤ r₁ in the l-th sector. Let λ_l = 2Bc_l and let "mean" denote the average over the 16 values of l. Then ∫_{|ζ|<r₁}e^{X−M} ≤ mean(π/λ_l) =: Z_u, and

U_a = mean 2π∫₀^{r₁}e^{−λ_ls²}s³(1−s²/r₀²)^{−1}ds, U_b = mean 2π∫₀^{r₁}e^{−λ_ls²}s³(1−s/r₀)^{−2}ds

bound the ζ-integrals (the weights are replaced by nondecreasing step functions with 20 steps). With J_k as in 3.2, J_0 = ∫_{|z|≥r₀}e^{−X}, J¹ = J_0+πr₀²ε_b, Λ_ρ = 2π ln(1.5/ρ), G_* = Σ|G_j|r₀^{2j+1} ≥ sup_{|z|<r₀}|G|:

N(B,t) ≤ e^{M_t}(F^{1/2}+𝔫e^{−M_t/2})², (3.7)
4π²F = (Z_u+e^{−Y})P+2U_a(PJ₆)^{1/2}+U_bJ₄+e^{−Y}(2Λ_ρJ¹+4P+4J_0r₀^{−2})+ε_bπr₀²(2Λ_ρ+2G_*²).

With (2.1) for h = 1, A(1) ≤ 2B: N(B,0) ≥ e^{M_0}L, L = [(2π/B)(1−e^{−B/8})−2e^{−M_0}]/(2B). So the claim follows from

ℓ(B) := ln[(F^{1/2}+𝔫e^{−M_t/2})²/L] < 2B(m_0−m_{t₀}). (3.8)

*From B_k to larger B.* Fix G and let B ≥ B_k. Claim: **ℓ(B) ≤ ℓ(B_k)+ln(B/B_k)**, if Y > 2, 2BΦ_b > 3 at B_k. Indeed:
- P, J_k, J_0 decrease. Z_u ∝ 1/B. 
- B·U_a and B·U_b decrease: with y = λs² and a nondecreasing weight W, the derivative of B∫e^{−λs²}s³W ds with respect to ln B is a positive multiple of ∫₀^{Y}(1−y)ye^{−y}W dy ≤ W(at y = 1)·[e^{−Y}(Y²+Y+1)−1] < 0 for Y > 2.
- e^{−Y}Λ_ρ and ε_bΛ_ρ have logarithmic derivatives ≤ −2+1/ln(0.75B) < −1; e^{−Y}, ε_b decrease faster than 1/B.
- 𝔫² e^{−M} = 4B^{−2}e^{4γ_Φ}e^{−M} decreases faster than 1/B.
So (F^{1/2}+𝔫e^{−M/2})² has logarithmic derivative ≤ −1, while B²L = π(1−e^{−B/8})−Be^{−M_0} increases, so 1/L grows at most like B².

The program verifies ℓ(B_k)+ln 1.03 < 2B_k(m_0−m_{t₀}) for B_0 = 350 and B_{k+1} slightly below 1.03B_k (with all integrals and a new G computed at each B_k), until the right side is ≥ 1 at some B_K, where it verifies ℓ(B_K) < 2B_K(m_0−m_{t₀}). For B ≥ B_K the right side grows by at least B/B_K−1 ≥ ln(B/B_K). (`tail_direct.py`, certificate `tail_direct`.) ∎

## 4. Near the square: a sufficient condition for ∂_t² ln N < 0

In this section B is fixed, 0 ≤ t ≤ 0.0551, and radii 0 < r_a < r_b < r_c < b/2 and r₁ < r₂ < r_o ≤ r_a are fixed. Their values are

| | r_a | r_b | r_c | r₁ | r₂ | r_o |
|---|---|---|---|---|---|---|
| Section 5 (B ≤ 350) | 0.2945 | 0.38 | 0.3955 | 0.12 | 0.2085 | 0.213 |
| Section 6 (B ≥ 350) | 0.32 | 0.37 | 0.39 | 0.16 | 0.22 | 0.24 |

### 4.1 The field V and its flow
With q = e^{−2πb/a} let

V_t(z) = z + (1/a)cot(πz/a) + (4/a)Σ_{n≥1} qⁿ/(1−qⁿ) sin(2πnz/a). (4.1)

**Lemma 4.1.** V_t is odd, V_t(z̄) = conj V_t(z), and it is holomorphic near the closed rectangle R_t except for a simple pole at 0 with residue 1/π. Re V_t = a/2 on Re z = a/2 and Im V_t = −b/2 on Im z = b/2.
*Proof.* The sum of the last two terms is (1/a)(θ₁'/θ₁)(πz/a), θ₁ the Jacobi theta function with nome e^{−πb/a} (Whittaker-Watson, *A Course of Modern Analysis*, Ch. XXI; DLMF 20.5.10). θ₁ has simple zeros exactly at the lattice aℤ+ibℤ (after scaling), and θ₁(w+πτ) = −e^{−πiτ}e^{−2iw}θ₁(w), τ = ib/a. So V(z+a) = V(z)+a and V(z+ib) = V(z)+ib−2i/a = V(z)−ib, because 1/a = b. On Re z = a/2, −z̄ = z−a, so −conj V(z) = V(−z̄) = V(z)−a, i.e. Re V = a/2. On Im z = b/2, z̄ = z−ib, so conj V(z) = V(z)+ib, i.e. Im V = −b/2. ∎

Since a' = a and b' = −b in t, these are the normal velocities of the sides of R_t. V₁ denotes the coefficient in V = 1/(πz)+V₁z+O(z³). The pole part is independent of t, so ∂_tV is holomorphic in R_t.

**(4.2) Maximum principle.** Let c₀, c₁, c₂, c_t, c_{t1} be the maxima over ∂R_t of |V−1/(πz)|, |V'+1/(πz²)|, |V''−2/(πz³)|, |∂_tV|, |∂_tV'|. They bound these holomorphic functions in R_t. V−1/(πz) and ∂_tV are odd, so by Schwarz' lemma |V−1/(πz)| ≤ c₀|z|/(b/2) and |∂_tV| ≤ c_t|z|/(b/2) for |z| < b/2.

*Flows.* η is the cut-off η = 1 for |z| ≤ r_a, η = 0 for |z| ≥ r_b, η = 1−step((|z|−r_a)/(r_b−r_a)) between. ν := 1−η and Ṽ_t := νV_t, a C² vector field (0 near 0). For small |s| let χ_s be the flow of V: ∂_sχ_s = V_{t+s}(χ_s), χ_0 = id, defined off a neighbourhood of 0, holomorphic in z; and χ̃_s the flow of Ṽ_{t+s}. By Lemma 4.1 χ̃_s is a diffeomorphism R_t → R_{t+s}, and it fixes |z| ≤ r_a pointwise for small s. The accelerations at s = 0 are

A = ∂_tV+VV', Ã = ∂_tṼ+(Ṽ·∇)Ṽ. (4.3)

On |z| ≥ r_b the s-derivatives of χ_s and χ̃_s at s = 0 agree up to order 2, since V and Ṽ agree there with two derivatives. Only these are used. In particular the two flows differ by O(s³) on |z| = r_b. So the images of |z| ≥ r_b under χ_s and of |z| < r_b under χ̃_s cover R_{t+s} up to a set of area O(s³), and overlap in such a set; this does not affect second derivatives at s = 0.

For |z| ≥ r_b put Φ̃_s = Φ_{t+s}∘χ_s and for |z| < r_b Φ̃_s = Φ_{t+s}∘χ̃_s; Φ̃̇ and Φ̃̈ denote the first and second s-derivatives at s = 0. For |z| ≥ r_b, −ΔΦ̃_s = |χ_s'|², so

−ΔΦ̃̇ = 2Re V', −ΔΦ̃̈ = 2|V'|²+2Re A', Φ̃̇ = Φ̃̈ = 0 on ∂R_t. (4.4)

### 4.2 The block inequality
For s near 0 let u_s ∈ L²(R_{t+s}) be even, W_s ∈ L²(R_{t+s}), ζ_s ∈ H¹₀(R_{t+s}) even, with

D*W_s = u_s, u_0 = Eu, W_0 = w, ζ_0 = u,

twice (ζ_s and Dζ_s: once) differentiable at s = 0 as L²-functions after pull-back by χ̃_s. Let Q(s) = ‖W_s‖²/‖u_s‖². Let N₂ be the second eigenvalue of T on even functions, and suppose N₂ ≤ θN_e with θ < 1 and N_o < N_e.

**Lemma 4.2.** Then N = N_e is a simple eigenvalue, N is real-analytic in t near the given t, and
∂_t² ln N ≤ (ln Q)''(0) + (2/(1−θ))(√θ·𝗆+ξ)²,
𝗆 = ‖(W_s−Dζ_s)˙‖/√E, ξ = ‖(ζ_s−λ_su_s)˙‖ for any differentiable λ_s with λ_0 = 1/E.
*Proof.* N₂ < N_e and N_o < N_e give simplicity. In scaled coordinates, in the gauge A = (B/2)(−y,x), the quadratic form of the magnetic Laplacian is e^{−2t}‖(−i∂_{X₁}+BY₁/2)f‖²+e^{2t}‖(−i∂_{Y₁}−BX₁/2)f‖² on the fixed domain H¹₀((−½,½)²). It is an analytic family of type (B) in t (Kato, *Perturbation Theory for Linear Operators*, Ch. VII §4), with compact resolvent. So a simple eigenvalue is analytic in t, and T, N₂ and the eigenprojection depend continuously on t.

Let û_s = u_s/‖u_s‖ and decompose the even functions as ℂû_s ⊕ û_s^⊥. Let ν_s be the norm of T_{t+s} on û_s^⊥ and C_s the norm of the component of T_{t+s}û_s orthogonal to û_s. For s small, N(t+s) > ν_s and by the Schur complement

N(t+s) ≤ ⟨û_s,T_{t+s}û_s⟩+C_s²/(N(t+s)−ν_s) ≤ Q(s)+C_s²/(N(t+s)−ν_s),

by Lemma 1.1. At s = 0 there is equality (Q(0) = E/E² = N, C_0 = 0), and ν_0 = N₂. For f ⊥ û_s, ‖f‖ = 1,

⟨f,T_{t+s}u_s⟩ = ⟨DTf,W_s⟩ = ⟨DTf,W_s−Dζ_s⟩+⟨f,ζ_s−λ_su_s⟩,

because ⟨DTf,Dζ_s⟩ = ⟨f,ζ_s⟩ and ⟨f,u_s⟩ = 0. ‖DTf‖² = ⟨f,Tf⟩ ≤ ν_s. The functions W_s−Dζ_s and ζ_s−λ_su_s vanish at s = 0, so their norms are |s| times the norms of their derivatives plus o(s) (and these derivatives do not depend on the frame in which they are taken). So C_s ≤ |s|C'+o(s), E C' = √N₂·√E𝗆+ξ ≤ √θ𝗆+ξ. The function N(t+s)−Q(s)−C_s²/(N(t+s)−ν_s) is ≤ 0 near 0 for *both signs* of s and is 0 at s = 0. So N' = Q'(0) and N'' ≤ Q''(0)+2C'²/(N−N₂). Divide by N = Q(0) and subtract (N'/N)²; finally 1/(N(N−N₂)) ≤ E²/(1−θ). ∎

### 4.3 The trial W_s, u_s
By (1.2), ∂̄ω̄ = σ := −(E/2)e^Xv̄. σ is even, ω̄ odd. Put κ = (1/π)∫σ. Then ω̄ = 𝒞σ+H with H holomorphic in R_t, and

g := H+κ/z = κ(1/z+h₁z+h₃z³+…), e := 𝒞σ−κ/z, ω̄ = g+e. (4.5)

(κ ≠ 0 is shown in Sections 5, 6; κ, h_j are real.) Let

k = −(2/π)z^{−2}, k₂ = α₄z^{−4}+α₂z^{−2}, α₄ = 8/π², α₂ = 4V₁/π,
r₁' := −(2/π)h₁, r₂' := α₄h₃+α₂h₁, ϱ_s = 1+s r₁'+½s²r₂'.

We write 𝗋₁ = |r₁'|, 𝗋₂ = |r₂'|. Define σ_s as the density of ϱ_s × (push-forward of the measure σ dxdy by χ̃_s), κ_s = ϱ_sκ = (1/π)∫σ_s, and g_s, off a neighbourhood of 0, by

(g_s∘χ_s)χ_s' = g·(1+sk+½s²k₂). (4.6)

**Lemma 4.3.** The Laurent series of g_s in an annulus around 0 has negative part κ_s/z+O(s³).
*Proof.* Differentiating (4.6) at s = 0: ġ = kg−(Vg)', g̈ = k₂g−(∂_tV g)'−2(Vkg)'+(V(Vg)')'. Insert V = 1/(πz)+V₁z+…, g/κ = 1/z+h₁z+h₃z³+…. A derivative has no residue and ∂_tV g is holomorphic and even.
- ġ/κ: z^{−3}: −2/π+2/π = 0; z^{−1}: −(2/π)h₁ = r₁'.
- g̈/κ: z^{−5}: α₄−16/π²+8/π² = 0; z^{−3}: α₄h₁+α₂−(8/π)(h₁/π+V₁)+4V₁/π = α₂−4V₁/π = 0; z^{−1}: α₄h₃+α₂h₁ = r₂'. ∎

Let H_s be the nonnegative part of the Laurent series of g_s. It is holomorphic in R_{t+s}, and H_s = g_s−κ_s/z+O(s³). Set

ω̄_s = 𝒞σ_s+H_s, W_s = e^{−BΦ_{t+s}}ω_s, u_s = −2e^{−BΦ_{t+s}}σ̄_s.

Then ∂̄ω̄_s = σ_s, so D*W_s = u_s exactly, and u_0 = Eu, W_0 = w. All three are even/odd as required.

*Regularity in s.* D*Du = Eu has the form −Δu = α·∇u+βu with bounded α, β (F3), and u = 0 on ∂R_t, so u ∈ W^{2,p}(R_t) for all p < ∞ (odd reflection and the L^p-estimates); hence u, v, σ, ω are bounded and continuous on the closed rectangle, and so are 𝒞σ and H. We show that, after pull-back by χ̃_s, W_s and u_s are C² in s with values in L^∞.
- u_s∘χ̃_s = −2ϱ_se^{−BΦ̃_s}σ̄/det Dχ̃_s, and Φ̃_s is C² in s with values in C⁰ (Φ_{t+s} in scaled coordinates is analytic in s with values in W^{2,p} ⊂ C¹, and it is real-analytic in (s,z) away from ∂R_t; for |z| ≥ r_b, Φ̃_s is the solution of −ΔΦ̃_s = |χ_s'|² with zero boundary values, whose right side is analytic in s).
- (𝒞σ_s)∘χ̃_s(z) = ϱ_s(1/π)∫σ(ζ)(χ̃_s(z)−χ̃_s(ζ))^{−1}dζ. Since Ṽ is C² in z and smooth in s, χ̃_s and its first two s-derivatives are Lipschitz in z with a uniform constant, and |χ̃_s(z)−χ̃_s(ζ)| ≥ c|z−ζ|. So the integrand and its first two s-derivatives are ≤ C|z−ζ|^{−1} and continuous in s for ζ ≠ z, and one may differentiate under the integral.
- On |z| ≥ r_b, H_s∘χ_s = g(1+sk+½s²k₂)/χ_s'−(negative part of g_s)∘χ_s. The coefficients of the negative part are integrals of g_s over a fixed circle, so they are smooth in s. For |z| < r_b use Cauchy's formula for H_s over the circle |z| = r_c.
So S(s) and ‖u_s‖² are twice differentiable at s = 0, and the derivatives may be formed under the integrals, as is done in 4.4.

### 4.4 The second derivative of ln Q
*Notation.* For |z| ≥ r_b let ê_s = (𝒞σ_s/ϱ_s−κ/z)∘χ_s·χ_s', and let **n_j** be numbers with ‖e^{−BΦ}ê^{(j)}‖_{|z|≥r_b} ≤ n_j√E for j = 0,1,2 (ê^{(0)} = e). Put

D₁ := 𝗋₁n₀+‖e^{−BΦ}ke‖/√E+n₁, D₂ := 𝗋₂n₀+‖e^{−BΦ}k₂e‖/√E+2𝗋₁n₁+n₂ (norms over |z| ≥ r_b).

R := 2BΦ̃̇. For a function f on |z| ≥ r_b write [f] := (∫_{|z|≥r_b}|f|²|w|²/E)^{1/2}.

**Numerator.** S(s) := ‖W_s‖²/E. In the zone |z| ≥ r_b, pulled back by χ_s, it is ∫e^{−2BΦ̃_s}|F_s|²/E with F_s = (ω̄_s∘χ_s)χ_s' = ω̄(1+sk+½s²k₂)+sδ₁+½s²δ₂+O(s³), where by (4.5), (4.6)

δ₁ = r₁'e+ê˙−ke, δ₂ = r₂'e+2r₁'ê˙+ê¨−k₂e, ‖e^{−BΦ}δ_j‖ ≤ D_j√E.

As S(0) = 1, (ln S)'' = S''−S'² ≤ S''. Differentiating twice, S'' ≤ main+2∫_{|z|≥r_b}k₂|w|²/E+4([R]+[k])D₁+2D₁²+2D₂+In₂, where

main := ∫_{|z|≥r_b}(R²−2BΦ̃̈−4R Re k+2|k|²)|w|²/E

and In₂ is a bound for the second derivative of the part |z| < r_b (Sections 5.6, 6.4).

**The term with k₂.** Let v_o, v_i be the Cauchy transforms of ∂̄v restricted to |z| > r_c and to |z| < r_c. v extended by 0 is in W^{1,p}(ℂ), so v = v_o+v_i, and v_o = c₀+c₂z²+c₄z⁴+… in |z| < r_c. For ρ' ∈ (r_b,r_c) and F holomorphic for |z| > ρ', Stokes and v = 0 on ∂R_t give

∫_{|z|>ρ'}e^{−X}ωF = ∫_{|z|>ρ'}2∂̄(vF) = i∮_{|z|=ρ'}vF dz.

Define ε₀ by 1−ε₀ := −2πκc₀/E = ∫e^{BΦ}c₀·u (since κ = −(E/2π)∫e^Xv̄). With F = k₂g the residue of v_oF at 0 is κ[c₀r₂'+c₂(α₄h₁+α₂)+c₄α₄]. So

∫_{|z|≥r_b}k₂|w|²/E = (1−ε₀)(r₂'+ξ₂)+err₂, ξ₂ := α₄c₄/c₀+(α₄h₁+α₂)c₂/c₀,

and, averaging ρ' over (r_b,r_c), with 𝗄₂ := α₄r_b^{−4}+|α₂|r_b^{−2} ≥ sup|k₂|,

|err₂| ≤ (1/E)∫_{|z|≥r_b}|k₂||w||e^{−BΦ}e|+𝗄₂(S_aS_g+d_{va}S_g/(r_c−r_b)), (4.7)

where S_a√E, S_g√E, d_{va}√E bound the norms over the annulus r_b < |z| < r_c of w, e^{−BΦ}g, e^{BΦ}v_i.

**Denominator.** Pulling back by χ̃_s, ‖u_s‖² = E²ϱ_s²⟨e^{−Y_s}⟩_u, Y_s = 2B(Φ_{t+s}∘χ̃_s−Φ_t)+ln det Dχ̃_s. So

−(ln‖u_s‖²)'' = 2𝗋₁²−2r₂'+⟨Ÿ⟩_u−Var_u(Ẏ), Ẏ = 2BΦ̃̇+div Ṽ, Ÿ = 2BΦ̃̈+div ∂_tṼ+Ṽ·∇div Ṽ.

Let tt ≥ ⟨|Ÿ−2B∂_t²m|⟩_u. In (ln Q)'' ≤ S''−(ln‖u_s‖²)'' the terms 2r₂' cancel up to ε₀:

(ln Q)'' ≤ 2B∂_t²m+main+2𝗋₁²+2(1+|ε₀|)|ξ₂|+2|ε₀|𝗋₂+2|err₂|+4([R]+[k])D₁+2D₁²+2D₂+tt+In₂−Var_u(Ẏ). (4.8)

### 4.5 The trial ζ_s and the cross term
Let η₂ = 1−step((|z|−r₁)/(r₂−r₁)) between r₁ and r₂, 1 for |z| ≤ r₁, 0 for |z| ≥ r₂. Let v_O be the Cauchy transform of ∂̄v restricted to |z| > r_o, and v_I = v−v_O. v_O is even and holomorphic in |z| < r_o, so v_O'(0) = 0 and Vv_O' is regular at 0. Set

ζ_s = e^{BΦ_{t+s}}v_s, v_s = (1−η₂)v∘χ_s^{−1}+η₂(v−sVv_O').

ζ_s ∈ H¹₀(R_{t+s}), since χ_s maps sides to sides. ζ_s and Dζ_s are differentiable at s = 0 as Lemma 4.2 requires, because ζ_s∘χ̃_s is differentiable in s with values in H¹(R_t): for |z| ≥ r_b it is e^{BΦ̃_s}v with v = e^{−BΦ}u ∈ H¹ fixed, and s ↦ Φ̃_s is differentiable with values in C¹ of the closed rectangle (in scaled coordinates Φ_{t+s} is the solution of an elliptic equation on the fixed square, analytic in s with values in W^{2,p}, p > 2, and χ_s is smooth). For |z| ≤ r_b, a compact subset of R_t, v and v_O (in |z| ≤ r₂ < r_o) are smooth by elliptic regularity, Vv_O' is smooth, and all functions are C¹ in (s,z) with their z-derivatives. In a fixed frame v̇ = −[Vv_O'+(1−η₂)(V∂v_I+V̄∂̄v)].

**(4.9)** Applying D, using 2∂̄v = e^{−X}ω, 2∂̄v_I = e^{−X}ω for |z| < r_o, and passing to the frame moving with Ṽ:

(W_s−Dζ_s)˙ = −2B(Φ̃̇+(η−η₂)V·∇Φ)w+(1−η₂)V̄'w+e^{−BΦ}(ω_s∘χ̃_s)˙+(η−η₂)e^{−BΦ}V·∇ω−e^{BΦ}(2∂̄η₂)(V∂v_I+V̄∂̄v).

(Here V·∇f = V∂f+V̄∂̄f.) For |z| ≥ r_b this is e^{−BΦ}((k̄−R)ω+δ̄₁), because ω_s∘χ_s = conj(F_s)/conj(χ_s'). So

𝗆² ≤ ([k−R]+D₁)²+inm², (4.10)

with inm√E a bound for the norm of the right side of (4.9) over |z| < r_b.

**(4.11)** In the frame χ̃_s (with the square root of the Jacobian), the derivative of u_s/E is u(r₁'−BΦ̃̇−½div Ṽ) and that of ζ_s is u(BΦ̃̇+½div Ṽ)+e^{BΦ}(v_s∘χ̃_s)˙, with

(v_s∘χ̃_s)˙ = −ηVv_O'+(η₂−η)(V∂v_I+V̄∂̄v) = −ηVv_o'+(terms from the sources ∂̄v on |ζ| < r_c),

which is 0 for |z| ≥ r_b. So for a free real number μ (a choice of λ̇)

(ζ_s−λ_su_s)˙ = (Ẏ−μ)u+e^{BΦ}(v_s∘χ̃_s)˙.

Near 0, −Vv_o' = −2c₂/π+O(z²). Put ê = e^{BΦ}/√Z, γ = c₀√Z, d_v ≥ ‖u−γê‖. Then −(2c₂/π)e^{BΦ} = −(2c₂/πc₀)[u−(u−γê)]: a multiple of u, which μ absorbs, plus a term of norm ≤ (2/π)|c₂/c₀|d_v. Choosing μ so that the total coefficient of u is Ẏ−⟨Ẏ⟩_u we get ξ ≤ Var_u(Ẏ)^{1/2}+x_v, where

x_v := (2/π)|c₂/c₀|d_v+‖e^{BΦ}(ηVv_o'−2c₂/π)‖+(norm of the terms from |ζ| < r_c). (4.12)

For p ≥ 0 the function q ↦ (2/(1−θ))(p+q)²−q² increases on q ≥ 0. So with any number x ≥ Var_u(Ẏ)^{1/2}, e.g. any x² ≥ ⟨(Ẏ−2B∂_tm)²⟩_u,

(2/(1−θ))(√θ𝗆+ξ)²−Var_u(Ẏ) ≤ cross := (2/(1−θ))(√θ𝗆+x+x_v)²−x². (4.13)

**Proposition 4.4.** Suppose N₂ ≤ θN_e, θ < 1, N_o < N_e, and

LOSS := main+2𝗋₁²+2(1+|ε₀|)|ξ₂|+2|ε₀|𝗋₂+2|err₂|+4([R]+[k])D₁+2D₁²+2D₂+cross+tt+In₂ < −2B∂_t²m =: GAIN. (∗)

Then N is simple and analytic near t and ∂_t² ln N(B,t) < 0. *Proof.* Lemma 4.2, (4.8), (4.13). ∎

**Corollary 4.5.** If (∗) and its hypotheses hold for a fixed B and all t ∈ [0,t₂], then N(B,t) < N(B,0) for 0 < t ≤ t₂.
*Proof.* R_{−t} is R_t rotated, so N(B,·) is even. It is analytic near [0,t₂], so ∂_t ln N = 0 at t = 0, and ln N is strictly concave on [0,t₂]. ∎

## 5. Near the square on boxes, B ≤ 350

**Theorem 5.1.** For 140 ≤ B ≤ 350 and t ∈ [0, 0.0296]: N_o < N_e, N_e is simple, (∗) holds, and hence N(B,t) ≤ N(B,0).

The proof is the verification, by `box_near.py`, of the hypotheses of Proposition 4.4 on boxes [B₁,B₂]×[t₀,t₁] (certificates `near_high`, `near_low`) and Corollary 4.5. This section derives every bound that the program evaluates. All statements are for an arbitrary (B,t) in the box, u, E as in 1.3 (N_e is not known to be simple until Lemma 5.1 has been applied, and nothing before uses it). The program works with a number of radial bins on [0,r_c]; a function of |z| is represented by upper bounds on the bins. A further radius is r₅ = 0.3676.

### 5.1 Units
Sign of u: c₀ ≥ 0. Put

ê = e^{BΦ}/√Z, α = ⟨ê,u⟩, γ = c₀√Z, A_n = |c_n|√Z, p = √(EZ)/2π, κ̂ = E√Z/2π = √E p. (5.1)

From κ = −(E/2π)∫e^Xv̄: κ = −κ̂α, |α| ≤ 1; and 1−ε₀ = αγ.
- 1/Z ≤ BZ·e^{−M}, BZ = (B₂/2π)/(1−e^{−B₁b²/8}) (F4).
- EZ ≤ A(h)/(1−2|k₂°|μ₂−2|k₄°|μ₄−2Z^{−1}∫|h|²) for h = 1+k₂°z²+k₄°z⁴, by Lemma 2.3 and ∫e^X|h|² ≥ Z(1−2|k₂°|μ₂−2|k₄°|μ₄), μ_{2j} = |Z^{−1}∫e^Xz^{2j}| (bounded by (3.3)). The real numbers k₂°,k₄° are chosen in floating point. This bounds p. √E ≤ (EZ·BZ·e^{−M})^{1/2}.
- e^X-averages Z^{−1}∫_{|z|<r}e^Xf are computed on a polar grid with (3.3)'s enclosure of h.

**(5.2) Pair sums.** e^{−BΦ}𝒞σ/√E = −√E∫K_0(z,ζ)ū(ζ), K_0 = (1.3) with G = 0. Split at |z−ζ| = ρ. The near part contributes at most √E𝔫‖u‖ (√E is tiny). For the rest, z ∈ S, ζ ∈ S':

‖·‖_S ≤ HS(k;S,S')·‖u‖_{S'}, HS(k;S,S') := p(BZ∬_{S×S'}e^{−X(z)}e^{X(ζ)−M}|k|²)^{1/2},

k = 1/(z−ζ) averaged over ±ζ (u even). If |v|√Z ≤ 𝒱(ζ) on S', Cauchy-Schwarz in ζ is replaced by the direct bound

LinearBound(k;S,S',𝒱) := p·BZ·(∫_Se^{−X(z)}(∫_{S'}e^{X(ζ)−M}|k|𝒱dζ)²dz)^{1/2}.

By duality the same HS-bound holds for e^{BΦ}𝒞(½e^{−BΦ}w1_S) restricted to S', with ‖w‖_S/√E in place of ‖u‖_{S'}.

**Lemma 5.1 (second even level, odd sector).** Let τ = |ζ|²/r_b². With
√θ := p([Z-average, |ζ|<r_a, of |ζ|⁴(1−τ)^{−2}]·∫_{|z|≥r_b}e^{−X}|z|^{−6}+BZ·(pair sums))^{1/2}+√E𝔫,
√θ_o := the same with |ζ|²(1−τ)^{−2} and |z|^{−4},
where the pair sums run over (|z| ≥ r_b, |ζ| ≥ r_a) with kernel z/(z²−ζ²)−1/z, resp. ζ/(z²−ζ²), and over (|z| < r_b, all ζ) with z/(z²−ζ²), resp. ζ/(z²−ζ²): the second eigenvalue of T on even functions is ≤ θN_e and N_o ≤ θ_oN_e. (The Z-average contains the factor 1/Z.)
*Proof.* For even f ⊥ ê, ∫e^{BΦ}f̄ = 0, so Lemma 1.2 applies with G = z^{−1}1_{|z|≥r_b}. Averaged over ±ζ, 1/(z−ζ)−1/z becomes ζ²/(z(z²−ζ²)), of modulus ≤ |ζ|²|z|^{−3}(1−τ)^{−1}. So ⟨f,Tf⟩ ≤ (𝔉^{1/2}/2π+𝔫)²‖f‖², and E(…)² = θ since √E(Z)^{1/2}/2π = p. Min-max gives the first claim. For odd f take G = 0; the averaged kernel is ζ/(z²−ζ²). ∎
The program requires θ < 1 and θ_o < 1.

### 5.2 Coefficients and Cauchy estimates
Let G = g_0 be an odd real polynomial with F̂ = 1/z−G small in the weighted norm, and g_2,g_4,g_6 odd polynomials with z^{−n−1}−g_n small. Put

P_n = ∫_{|z|≥r_b}e^{−X}|z^{−n−1}−g_n|², P = P_0, I_n = |∫_{|z|≥r_b}e^{−X}conj(F̂)(z^{−n−1}−g_n)|,
δ = ‖e^{−BΦ}(ω̄−κF̂)‖_{|z|≥r_b}/√E, S_c = ‖w‖_{|z|<r_c}/√E, t_n² = ∫_{|z|<r_b}e^{−X}|g_n|²+∫_{r_b<|z|<r_c}e^{−X}|z|^{−2n−2}.

**Lemma 5.2.** A_n ≤ p²I_n+p(δ√P_n+S_ct_n) for n = 2,4,6. For |ζ| = r < r_c, with 𝒬(k,l) = ∫_{|z|≥r_c}e^{−X}|z|^{−k}(|z|²−r²)^{−l},

|v_o−c₀|√Z ≤ va(r) := A₂r²+A₄r⁴+A₆r⁶+p r⁸𝒬(14,2)^{1/2}, |v_o'−2c₂ζ−4c₄ζ³−6c₆ζ⁵|√Z ≤ 8p r⁷𝒬(10,4)^{1/2}.
*Proof.* v_o(ζ) = (1/2π)∫_{|z|>r_c}e^{−X}ω(z)/(ζ−z) = −(1/2π)Σ_iζ^i∫_{|z|>r_c}e^{−X}ωz^{−i−1}; only even i occur as ω is odd. So c_n = −(1/2π)∫_{|z|>r_c}e^{−X}ωz^{−n−1}. Since ∫e^{−X}ωg_n = 0 (F6),
−2πc_n = ∫_{|z|≥r_b}e^{−X}ω(z^{−n−1}−g_n)−∫_{r_b≤|z|<r_c}e^{−X}ωz^{−n−1}−∫_{|z|<r_b}e^{−X}ωg_n. (5.2a)
The last two terms are ≤ S_c√E t_n. In the first write ω = conj(κF̂)+conj(ω̄−κF̂) and use √Zκ̂/2π = p², √(ZE)/2π = p. For the remainders, Σ_{i≥8 even}ζ^iz^{−i−1} = ζ⁸z^{−7}/(z²−ζ²), and |Σ_{i≥8 even}iζ^{i−1}z^{−i−1}| ≤ 8r⁷|z|^{−9}Σ_j(1+j/4)(r²/|z|²)^j ≤ 8r⁷|z|^{−5}(|z|²−r²)^{−2}; then Cauchy-Schwarz with ‖w‖ = √E. ∎

**Lemma 5.3 (Cauchy on homothetic rectangles).** Let f be holomorphic in R_t, ‖e^{−BΦ}f‖_{|z|≥r_b} ≤ F, f = Σf_nz^n. Let Λ = Ba²/2 and 0 < d₁ = 0.02, (1−d₁)b/2 > r_c. Then |f^{(j)}(z)| ≤ h_jF for |z| ≤ r_b, j = 0,1,2, and |f_n| ≤ ĥ_nF, with
h_j = (j!/2π)(Λ per_j/(1−e^{−Λd₁}))^{1/2}, ĥ_n = (1/2π)(ΛI'_n/(1−(2n+1)/Λ−e^{−Λd_n}))^{1/2}, d_n = 1−2r_b/b,
per_j = c_j Σ_{L∈{a,b}}(L/2)^{−1}[((1−d₁)L/2−r_b)^{−2j−1}+((1−d₁)L/2)^{−2j−1}], (c_0,c_1,c_2) = (π,π/2,3π/8), I'_n = Σ_{sides}(L/2)^{−1}∫_{side}|ζ|^{−2n−2}|dζ|,
L/2 being the distance of the side from 0. For r_b < |z| ≤ r_c, |f(z)| ≤ h_0(|z|)F, h_0(r) being h_0 with r in place of r_b in per_0.
*Proof.* On Γ_d := (1−d)∂R_t, Φ is at most the torsion function of the strip: Φ ≤ (L²/8)(1−(1−d)²) ≤ L²d/4 ≤ a²d/4, so X ≤ Λd. Write Cauchy's formula for f^{(j)}(z) on Γ_d and average over d ∈ (0,d₁) with density Λe^{−Λd}/(1−e^{−Λd₁}). The area element between the Γ_d is (L/2)dd|dζ|. By Cauchy-Schwarz the average of ∮|f||ζ−z|^{−j−1}|dζ| is at most [Λ/(1−e^{−Λd₁})] (∬e^{−Λd}|f|²(L/2)|dζ|dd)^{1/2}(∬e^{−Λd}(L/2)^{−1}|ζ−z|^{−2j−2}|dζ|dd)^{1/2}. The first factor is ≤ F. In the second, ∫_ℝdx(x²+δ²)^{−j−1} = c_jδ^{−2j−1}; the sum of δ^{−2j−1} over two opposite sides is convex and even in z, so largest at |z| = r_b, and (1−d)L/2+r_b ≥ (1−d₁)L/2. For f_n use density proportional to e^{−Λd}(1−d)^{2n+1} on (0,d_n); |ζ|^{−2n−2}|dζ| scales by (1−d)^{−2n−1}, so |f_n| ≤ (F/2π)(I'_n/∫₀^{d_n}e^{−Λd}(1−d)^{2n+1}dd)^{1/2}, and the integral is ≥ (1/Λ)(1−e^{−Λd_n}−(2n+1)/Λ). ∎

*Use.* Let ĝ := g−κF̂ = H+κG, odd and holomorphic. For |z| ≥ r_b, ĝ = (ω̄−κF̂)−e, so ‖e^{−BΦ}ĝ‖_{|z|≥r_b} ≤ (δ+n₀)√E. Hence, G^{abs} being G with absolute coefficients,

|H^{(j)}| ≤ √E[p(G^{abs})^{(j)}(|z|)+(δ+n₀)h_j] (|z| ≤ r_b), |h_n| ≤ |G_n|+(δ+n₀)ĥ_n/(p|α|) (n = 1,3), (5.3a)

the second because κh_n = ĝ_n−κG_n. Finally 1/p ≤ (√P+S_ct₀)/γ, by (5.2a) for n = 0.

**(5.3) Fields on radial bins.** For |z| < b/2: |V| ≤ 1/(π|z|)+2c₀|z|/b, |V'| ≤ 1/(π|z|²)+c₁, |V''| ≤ 2/(π|z|³)+c₂, |∂_tV| ≤ 2c_t|z|/b, |∂_tV'| ≤ c_{t1} (4.2). For Ṽ = νV: |∂Ṽ| ≤ ν|V'|+½|ν'||V|, |∂̄Ṽ| = ½|ν'||V|, so |DṼ| ≤ ν|V'|+|ν'||V|, |D²Ṽ| ≤ 2ν|V''|+3|ν'||V'|+(|ν''|+|ν'|/|z|)|V|, |Ã| ≤ |∂_tṼ|+|Ṽ||DṼ|, |DÃ| ≤ ν|∂_tV'|+|ν'||∂_tV|+|DṼ|²+|Ṽ||D²Ṽ|. Maxima over R_t give Lipschitz constants L of Ṽ and L₂ of Ã on the convex set R_t. Moreover |div Ṽ| ≤ 2ν|V'|+|ν'||V|, and |div ∂_tṼ+Ṽ·∇div Ṽ| ≤ 2ν|∂_tV'|+|ν'||∂_tV|+|Ṽ||D²Ṽ| =: dd.

**Lemma 5.4 (n_j).** *Core sources |ζ| < r_a:* they contribute at most p(m₂J(φ_j)+m₄^{(j)}J(ψ_j)) to n_j, where J(f) = (∫_{|z|≥r_b}e^{−X}f²)^{1/2},
m₂ = |∫_{|ζ|<r_a}êu ζ²| ≤ γμ₂+‖ζ²ê‖_{|ζ|<r_a}‖u−γê‖_{|ζ|<r_a}, m₄^{(j)} = ∫_{|ζ|<r_a}ê|u||ζ|⁴(1−τ)^{−1−j} (estimated likewise),
φ_0 = |z|^{−3}, φ_1 = (|V'|+3|V|/|z|)|z|^{−3}, φ_2 = (|A'|+6|VV'|/|z|+3|A|/|z|+12|V|²/|z|²)|z|^{−3},
ψ_0 = |z|^{−5}, ψ_1 = (|V'|+5|V|/|z|)|z|^{−5}, ψ_2 = (|A'|+10|VV'|/|z|+5|A|/|z|+30|V|²/|z|²)|z|^{−5}.
*Other sources:* pair sums with the kernels (5.7) below, plus the near part, of norm ≤ q_j√E𝔫‖u‖_{|ζ|>r_a}, q_0 = 1, q_1 = |V'|_∞+L, q_2 = |A'|_∞+2|V'|_∞L+2L²+L₂ (sup over |z| ≥ r_b).
*Proof.* ê_s(z) = (1/π)∫σ(ζ)χ_s'(z)[1/(χ_s(z)−χ̃_s(ζ))−1/χ_s(z)]dζ, and σ is even, χ̃_s odd. For |ζ| < r_a, χ̃_s(ζ) = ζ and the average over ±ζ is χ'ζ²/(χ(χ²−ζ²)) = χ'Σ_{i≥0}ζ^{2i+2}χ^{−3−2i}. At s = 0 the first and second derivatives of χ'χ^{−n} have moduli at most (|V'|+n|V|/|z|)|z|^{−n} and (|A'|+2n|VV'|/|z|+n|A|/|z|+n(n+1)|V|²/|z|²)|z|^{−n}. n = 3 gives φ_j. For n = 5+2i these are at most (i+1)|z|^{−2i}ψ_1 and ½(i+1)(i+2)|z|^{−2i}ψ_2, since 1+2i/5 ≤ i+1 and (5+2i)(6+2i)/30 ≤ ½(i+1)(i+2); summing τ^i gives (1−τ)^{−1−j}. Insert |σ| = (E/2)e^{BΦ}|u|. The bound for the near part: the first two derivatives of χ'/(χ−χ̃) are V'/(z−ζ)−ΔV/(z−ζ)² and A'/(z−ζ)−(2V'ΔV+ΔA)/(z−ζ)²+2ΔV²/(z−ζ)³ with ΔV = V(z)−Ṽ(ζ), |ΔV| ≤ L|z−ζ|, ΔA = A(z)−Ã(ζ), |ΔA| ≤ L₂|z−ζ|; use F7. (r_b−r_a > ρ, so near sources satisfy |ζ| > r_a.) ∎

**(5.7) Kernels for |z| ≥ r_b, |ζ| ≥ r_a.** The s-derivatives of order 1, 2 of ½Σ_±χ'/(χ∓χ̃)−χ'/χ, with ΔV_± = V(z)∓Ṽ(ζ), ΔA_± = A(z)∓Ã(ζ), d_± = |z∓ζ|:
k_1 ≤ |V'|k_0^{abs}+½Σ|ΔV_±|d_±^{−2}+|V|/|z|²+|V'|/|z|,
k_2 ≤ |A'|k_0^{abs}+|V'|Σ|ΔV_±|d_±^{−2}+½Σ|ΔA_±|d_±^{−2}+Σ|ΔV_±|²d_±^{−3}+|A'|/|z|+|A|/|z|²+2|V'V|/|z|²+2|V|²/|z|³,
k_0^{abs} = |z/(z²−ζ²)|. |ΔV_±| is bounded by the smaller of |V(z_mid)∓Ṽ(ζ_mid)|+(variation) and Ld_±, |ΔA_±| by the smaller of |A|+|Ã| and L₂d_±.
**(5.8) Kernels for |z| < r_b** (derivatives of ½Σ1/(χ̃(z)∓χ̃(ζ))): ½Σ|ΔṼ_±|d_±^{−2}, and ½Σ|ΔÃ_±|d_±^{−2}+Σ|ΔṼ_±|²d_±^{−3}. Near parts: L√E𝔫, (2L²+L₂)√E𝔫.

### 5.3 Localisation of the ground state
Let 𝗎(r) ≥ ‖u‖_{|z|>r}, 𝗌(r)² ≥ Z^{−1}∫_{|z|>r}e^X, d_v ≥ ‖u−γê‖, d₂ ≥ ‖e^{BΦ}v_i‖, ε₁ ≥ |α−γ|.

**Lemma 5.5.**
(a) δ² ≤ d_v²+(p²P−1)₊+2ε₁+2pS_ct₀.
(b) 𝗎(r) = HS(1/(z−ζ)−G(z); all z, |ζ| > r)+√E𝔫 is admissible.
(c) d₂ = q_cS_c, q_c := HS(1/(z−ζ); |z| < r_c, all ζ)+√E𝔫.
(d) d_v² ≤ (‖va·ê‖_{|z|<r_a}+d₂)²+(D')², D' = ‖va·ê‖_{r_a<|z|<r₅}+d₂+𝗎(r₅)+(1+d_v)𝗌(r₅).
(e) ε₁ = A₂μ₂+A₄μ₄+A₆μ₆+⟨rem⟩+d₂+⟨va⟩'+(Z^{−1}∫_{r_a<|z|<r₅}e^X)^{1/2}d₂+𝗌(r₅)(𝗎(r₅)+(1+d_v)𝗌(r₅)), with μ_{2j} over |z| < r_a, ⟨rem⟩ the ê²-integral over |z| < r_a of the last term of va, and ⟨va⟩' that of va over r_a < |z| < r₅.
(f) S_c ≤ q_c+p‖e^{−BΦ}G‖_{|z|<r_c}+(δ+n₀)‖h_0(|z|)e^{−BΦ}‖_{|z|<r_c}.
*Proof.* (a) By (5.2a) with n = 0, ∫_{|z|≥r_b}e^{−X}ωF̂ = −2πc₀+r, |r| ≤ S_c√Et₀. With κ = −κ̂α,
Eδ² = ∫_{|z|≥r_b}e^{−X}(|ω|²−2κ ω F̂+κ²|F̂|²) ≤ E−2Eαγ+2κ̂|α|S_c√Et₀+Eα²p²P,
as 4πκc₀ = −2Eαγ. And 1−2αγ+α²p²P = (1−α²)+2α(α−γ)+α²(p²P−1), where 1−α² is the squared distance of u from ℂê, hence ≤ d_v².
(b) u(ζ) = (1/2π)∫e^{BΦ(ζ)−BΦ(z)}w(z)/(ζ−z)dz, G(z) may be inserted by F6; duality in (5.2).
(c) duality in (5.2).
(d) For |z| < r_c, u−γê = e^{BΦ}((v_o−c₀)+v_i); γ = ‖γê‖ ≤ 1+d_v.
(e) α−γ = ⟨ê,u−γê⟩. Over |z| < r_a the terms c_nz^n give moments; the other terms are estimated by absolute values and Cauchy-Schwarz.
(f) For |z| < r_c, ω̄ = 𝒞σ+ĝ−κG; (5.2) and Lemma 5.3 for ĝ. ∎

**Bootstrap.** Valid initial bounds are: S_c ≤ 1; δ ≤ 1+p√P; n₀ ≤ HS(z/(z²−ζ²)−1/z; |z| ≥ r_b, all ζ)+√E𝔫; and (d) solved for d_v: d_v ≤ [((‖va ê‖+d₂)²+(‖va ê‖'+d₂+𝗎(r₅))²)^{1/2}+𝗌(r₅)]/(1−𝗌(r₅)), 𝗌(r₅) < 0.9 being tested. The program runs through (f), Lemma 5.2, (c), (d), (e), (a), Lemma 5.4 (j = 0) twelve times, each time inserting valid bounds and keeping the smaller of the old and the new bound. All formulas are nondecreasing in the inserted bounds. So after each pass all bounds are valid. No smallness is assumed.

*Signs.* γ ≥ 0, so α ≥ −ε₁. The program tests d_v < 0.99 and √(1−d_v²)−ε₁ > 0.1. As |α| ≥ √(1−d_v²) > ε₁, α < 0 is impossible, so α ≥ √(1−d_v²) =: α_low, γ ≥ α_low−ε₁ > 0.1, κ ≠ 0, and |ε₀| = |1−αγ| = |(1−α²)+α(α−γ)| ≤ d_v²+ε₁. This is where it is shown that c₀ and κ do not vanish.

Then 𝗋₁, 𝗋₂, ξ₂ follow from (5.3a) and |c_n/c₀| = A_n/γ. D₁, D₂ follow from Lemma 5.4, where ‖e^{−BΦ}ke‖, ‖e^{−BΦ}k₂e‖ are estimated like n₀ with the additional weight |k|, |k₂|.

### 5.4 Averages over |w|², |z| ≥ r_b
For real Ψ on |z| ≥ r_b, writing ω̄ = κF̂+ρ̂:

∫_{|z|≥r_b}Ψ|w|²/E ≤ α²p²∫e^{−X}Ψ|F̂|²+2δp(∫e^{−X}Ψ²|F̂|²)^{1/2}+rem(Ψ⁺), (5.9)
rem(f) := min_{r_s∈{r_b,r_b+0.01}}[(sup_{|z|<r_s}f^{1/2}·n₀+(δ+n₀)‖f^{1/2}h_0(|z|)e^{−BΦ}‖_{r_b<|z|<r_s})²+δ²sup_{|z|≥r_s}f]. (5.10)

*Proof.* The term ∫e^{−X}f|ρ̂|²/E is ≤ δ²sup f on |z| ≥ r_s; on |z| < r_s use ρ̂ = ĝ+e, Lemma 5.3 and n₀. ∎ In the first integral the positive part of Ψ is multiplied by p² (α² ≤ 1) and the negative part by the lower bound (α_low·γ_low/(√P+S_ct₀))² of α²p². (5.9) is used for Ψ = R²−2BΦ̃̈−4R Re k+2|k|² (main), and, with Minkowski's inequality in place of expansion, for R, k−R and k: [f] ≤ p(∫e^{−X}|f|²|F̂|²)^{1/2}+rem(|f|²)^{1/2}.

*Enclosures of Φ̃̇, Φ̃̈ on a cell* (Appendix A.2): value at the mid-point, enclosed for all t of the box by subdividing it into slices of length ≤ 2.6·10^{−4}; plus a linear part bounded by the mid-values of the gradient; plus a rest bounded by the radii of the gradient enclosures. The integrals are formed by (3.2) with e^{−X}|F̂|² in place of e^{−X} (c = lower bound of e^{−X}|F̂|² on the cell).

*Corner square.* In the square of scaled size ε ≤ 0.05 at the corner, |Φ̃̇| ≤ rΦ and |Φ̃̈| ≤ r'Φ, where r is the larger of max|2Re V'| on the square and max|∂_τΦ̃̇/∂_τΦ| on its two inner edges, ∂_τ being the derivative along the edge; similarly r' with 2|V'|²+2Re A' and Φ̃̈. *Proof.* On an inner edge Φ̃̇ and Φ vanish at the end on ∂R_t, so by Cauchy's mean value theorem Φ̃̇/Φ at a point of the edge is a value of ∂_τΦ̃̇/∂_τΦ. So Φ̃̇−rΦ ≤ 0 on the boundary of the square and −Δ(Φ̃̇−rΦ) = 2Re V'−r ≤ 0; similarly −Φ̃̇−rΦ. ∎

*Dependence on B.* All Ψ used are convex quadratic polynomials in B at a fixed point, with B²-coefficient 4(Φ̃̇)². On [B₁,B₂] such a function is at most the chord of its end values, which has the form (mid)+(linear)+(rest) with coefficients between those at the ends; and |Ψ| ≤ max of the end values of |Ψ| plus (B₂−B₁)²(Φ̃̇)².

### 5.5 The contour term
S_a, S_g, d_{va} in (4.7): S_g ≤ ‖e^{−BΦ}(p/|z|+pG^{abs}+(δ+n₀)h_0(|z|))‖ over the annulus, by (5.3a) with |κ| ≤ √Ep; S_a = min(S_c, pair sum for 𝒞σ + the same norm without p/|z|); d_{va} ≤ S_c·(HS-norm of e^{BΦ}𝒞(½e^{−BΦ}·1_{|z|<r_c}) into the annulus). The first term of (4.7) is ≤ ‖e^{−BΦ}k₂e‖/√E.

### 5.6 The inner zone |z| < r_b
The part |z| < r_b of S(s), pulled back by χ̃_s, is ∫|ω_s∘χ̃_s|²e^{−X}e^{−ψ_s'}/E with ψ_s' = 2B(Φ̃_s−Φ)−ln det Dχ̃_s. Its second derivative at s = 0 is at most

In₂ = ‖(|ψ₂|+ψ₁²)^{1/2}w‖²/E+4(‖ψ₁w‖/√E)S₁+2S₁²+2S₀S₂, (5.11)

ψ₁ = −2BΦ̃̇+div Ṽ, |ψ₂| ≤ 2B|Φ̃̈|+dd, S_j√E ≥ ‖e^{−BΦ}(ω_s∘χ̃_s)^{(j)}‖_{|z|<r_b}. Here Φ̃̇ = ∂_tΦ+Ṽ·∇Φ is evaluated from the Taylor series; |Φ̃̈−∂_t²m| ≤ |∂_t²(Φ−m)|+2|Ṽ||∇∂_tΦ|+|Ṽ|²|D²Φ|+|Ã||∇Φ|, bounded on radial bins by the Taylor coefficients. Weighted norms ‖mw‖ are bounded by a pair sum for 𝒞σ plus the bound (5.3a) for H.

S₁, S₂: ω̄_s∘χ̃_s = (𝒞σ_s)∘χ̃_s+H_s∘χ̃_s. The first part is ϱ_s(1/π)∫σ(ζ)/(χ̃_s(z)−χ̃_s(ζ)), with derivatives bounded by 𝗋₁S₀+N₁ and 𝗋₂S₀+2𝗋₁N₁+N₂, N_j the pair sums of (5.8). For the second, (H_s∘χ̃_s)˙ = Ḣ+ṼH', (H_s∘χ̃_s)¨ = Ḧ+2ṼḢ'+Ṽ²H''+ÃH', and by Lemma 4.3 Ḣ = ġ−κr₁'/z, Ḧ = g̈−κr₂'/z are holomorphic. On |z| = r_b, expanding ġ and g̈,

|Ḣ| ≤ |V'||g|+|V||g'|+|k||g|+|κ|𝗋₁/r_b, (5.12)
|Ḧ| ≤ (|V'|²+|VV''|+|∂_tV'|)|g|+(3|VV'|+|∂_tV|)|g'|+|V|²|g''|+2(|V'||k||g|+|V|(|k'||g|+|k||g'|))+|k₂||g|+|κ|𝗋₂/r_b,
|Ḣ'| ≤ |k'||g|+|k||g'|+|V''||g|+2|V'||g'|+|V||g''|+|κ|𝗋₁/r_b²,

with |g^{(j)}| ≤ j!|κ|/r_b^{j+1}+|H^{(j)}|. By the maximum principle these bounds hold in |z| < r_b.

### 5.7 The part |z| < r_b of (4.9), and x_v
**inm.** The terms of (4.9) are bounded in this order.
1. |2B(Φ̃̇+(η−η₂)V·∇Φ)|+(1−η₂)|V'| as a multiplier of w; the terms with V are present only for |z| > r₁.
2. S₁.
3. (η−η₂)e^{−BΦ}V̄∂̄ω: |∂̄ω| = |∂ω̄|, ∂ω̄ = ∂𝒞σ+H'. ∂𝒞σ is the principal value integral −(1/π)∫σ(ζ)(z−ζ)^{−2}; σ is even, so off the diagonal the kernel is ½[(z−ζ)^{−2}+(z+ζ)^{−2}], estimated by pair sums; near part below.
4. (η−η₂)e^{−BΦ}V∂ω: |∂ω| = (E/2)e^X|v|, so its norm is ≤ sup_{|z|>r₁}|V|·(E/2)‖u‖_{|z|>r₁}.
5. The commutator: |2∂̄η₂| ≤ 1.875/(r₂−r₁), |V| ≤ 1/(πr₁)+c₀, |e^{BΦ}∂̄v| = ½|w|, and e^{BΦ}∂v_I has sources |ζ| < r_o; w is odd, so the kernel is ½[(z−ζ)^{−2}−(z+ζ)^{−2}].

*Near part of the Beurling kernel.* Let 𝒯 be the operator with kernel (1/2π)e^{±B(Φ(z)−Φ(ζ))}(z−ζ)^{−2}1_{|z−ζ|<ρ} (principal value). **‖𝒯‖ ≤ 0.57+γ_ΦB𝔫.** *Proof.* f ↦ −(1/π)p.v.∫f(ζ)(z−ζ)^{−2} is the Beurling transform, a Fourier multiplier of modulus 1. The part |z−ζ| > ρ of it has the multiplier 2∫_{ρ|ξ|}^∞J₂(x)x^{−1}dx = 2J₁(ρ|ξ|)/(ρ|ξ|) ∈ [−0.14,1] (below) times a function of modulus 1; so the part |z−ζ| < ρ has multiplier of modulus ≤ 1.14, and half of it norm ≤ 0.57. The rest has the kernel (1/2π)|e^{…}−1||z−ζ|^{−2} ≤ (1/2π)γ_ΦBe^{γ_ΦBρ}|z−ζ|^{−1}; Schur gives γ_ΦBρe^{γ_ΦBρ} = γ_ΦB𝔫.
Range of 2J₁(x)/x, x > 0: y = J₁(x)/x satisfies y' = −J₂(x)/x and y''+3y'/x+y = 0, so y²+y'² is nonincreasing (its derivative is −6y'²/x). Let x₁ be the first positive zero of J₂; 5.135 < x₁ < 5.136. On (0,x₁) y decreases from ½ to y(x₁). For x ≥ x₁, |y(x)| ≤ (y(x₁)²+y'(x₁)²)^{1/2} = |y(x₁)|. So 2y ∈ [2y(x₁),1], and 2y(x₁) = −0.1322… > −0.14. ∎ The program uses 𝔫_B := 1+γ_ΦB𝔫.

**x_v**, (4.12). With F = ηVv_o'−2c₂/π and Vv_o'−2c₂/π = 2c₂z(V−1/(πz))+V(v_o'−2c₂z), Lemma 5.2 and |V−1/(πz)| ≤ 2c₀|z|/b bound |F|√Z on the bins of |z| < r_b; for |z| ≥ r_b, F = −2c₂/π. This gives ‖e^{BΦ}F‖ ≤ ‖ê·|F|√Z‖_{|z|<r_b}+(2A₂/π)𝗌(r_b).

*Terms from the sources |ζ| < r_c.* Let v_{<}, v_{>} be the parts of v_i from |ζ| < r_o and r_o < |ζ| < r_c. In |z| < r_b the terms are, up to sign, V[ηT_>+(η−η₂)T_<]+(η−η₂)V̄∂̄v, T = ∂v_<, ∂v_>.
- |z| < r₁: η = η₂ = 1, only VT_> remains. Its kernel, averaged by oddness of w, is (1/2π)V·2zζ/(ζ²−z²)², and |V||z| ≤ 1/π+(2c₀/b)|z|², |2zζ/(ζ²−z²)²| ≤ 2|z||ζ|^{−3}(1−|z|²/r_o²)^{−2}: bounded at 0. Cauchy-Schwarz.
- r₁ < |z| < r_a: η = 1 and the bracket is (1−η₂)(T_<+T_>)+η₂T_>; for |z| ≥ r_a it is η(T_<+T_>). Off the diagonal both are bounded by the pair sum of |kernel| over all |ζ| < r_c. For the near part, the pointwise inequality |(1−η₂)f₁+η₂f₂|² ≤ |f₁|²+|f₂|² shows that the pure Beurling part has norm ≤ √2·0.57 < 0.81, and the exponential part is multiplied by numbers in [0,1]; the sum is < 𝔫_B.
- |e^{BΦ}V̄∂̄v| = ½|V||w|.
So this contribution is at most sup_{|z|>r₁}|V|·√E(𝔫_B+½)S_c+(pair sum)·S_c.

### 5.8 Averages over |u|²: x² and tt
Let f ≥ 0 be |Ẏ−2B∂_tm| or |Ÿ−2B∂_t²m|^{1/2}. For |z| < r₅, u = γê+(u−γê), so ‖fu‖_{|z|<r₅} ≤ γ‖fê‖+‖f va ê‖+sup f·d₂ on a polar grid; γ ≤ 1+min(d_v,ε₁). For |z| ≥ r₅ let r₅ = ϑ₀ < ϑ₁ < … be fixed radii and F_l ≥ sup f² on ϑ_l < |z| < ϑ_{l+1}; then ∫_{|z|≥r₅}f²|u|² ≤ F₀𝗎(ϑ₀)²+Σ_{l≥1}(F_l−max_{i<l}F_i)₊𝗎(ϑ_l)² (summation by parts). On |z| < r_c, f is computed from the Taylor series and (5.3), with 2BΦ̃̇ and div Ṽ added with their signs, where |·| is convex in B, so the ends of the B-interval suffice; on |z| ≥ r_b from the cell enclosures of 5.4. x² := the bound of ∫f²|u|² for the first f, tt that for the second.

All terms of (∗) are now bounded by explicit quantities. GAIN ≥ −2B₁max_{[t₀,t₁]}∂_t²m. This completes the description of the test LOSS < GAIN and the proof of Theorem 5.1, given the certificates of Section 7. ∎

## 6. Near the square for all B ≥ 350

**Theorem 6.1.** For B ≥ 350 and t ∈ [0, 0.054]: N is a simple eigenvalue, (∗) holds, and hence N(B,t) ≤ N(B,0).

The scheme is that of Section 5 with cruder estimates, made such that every term of LOSS, divided by B, does not increase in B. The programs evaluate all bounds at B_0 = 350 in ball arithmetic (`tail_averages.py`, `tail_near.py`); 6.5 extends them to B ≥ 350. The localisation of 5.3 is replaced by pointwise inequalities (Proposition 6.2) and the moment inequality of Lemma 6.3. Notation: p = √(EZ)/2π, ê, α, γ = c₀√Z ≥ 0, d_v, 𝔫, as in 5.1, 5.3; ρ = 2/B, so 𝔫 = (2/B)e^{2γ_Φ}; Φ_b ≤ min_{|z|≤r_b}Φ, Φ_c ≤ min_{|z|≤r_c}Φ, from the Taylor series; M = 2Bm.

### 6.1 Units
*Size of M and Z.* On the centred square of side b, which lies in R_t, the function b²(¼−x²/b²)(¼−y²/b²) vanishes on the boundary and has −Δ ≤ 1, so it is ≤ Φ and m_t ≥ b²/16. For t ≤ 0.054, B ≥ 350 this gives M ≥ 700e^{−0.108}/16 > 39. By F4, Z ≥ (2π/B)e^M(1−e^{−Bb²/8}) > 2·10^{15}; for fixed t the right side, with 2Bb²/16 for M, increases in B. (At B = 350 the true value of M is at least 51.)
By Lemma 2.3 with h = 1, EZ ≤ 2BZ/(Z−2) ≤ 2B(1+10^{−9}), as Z ≥ 2·10⁹+2. By F4, 1/Z ≤ BZe^{−M}, BZ = (B/2π)/(1−e^{−Bb²/8}). Put 𝖾 = (EZ·BZ)^{1/2}; then √E ≤ 𝖾e^{−M/2} and √E e^{M/2} ≤ 𝖾. Set ε_b = e^{−2BΦ_b}, ε_c = e^{−2BΦ_c}, and E*(r) = e^{2B(max_{|z|≥r}Φ−m)} (the maximum is attained on |z| = r, by F1).

### 6.2 The averages over |w|²
**Lemma 6.3 (moment inequality).** ⟨|z|²Γ(6−X³)⟩_w ≥ −ε_M, where Γ = |∇Φ|² and
ε_M = 4.5·Ee^M⟨|z|²⟩_u/B²+0.51(M³+3M²+6M)γ_Φ√E/B.
*Proof.* Let q(0) = 0, q'(X) = (X³+3X²+6X)e^{−X}. Then q'' = (6−X³)e^{−X} and 0 ≤ q ≤ 18. Let ψ = q(X), F = zω̄; so ∂̄F = zσ. ψ and ∇ψ vanish on ∂R_t (q = O(X²)). Two integrations by parts give
∫|F|²Δψ = 4∫ψ|∂F|²−4∫ψ|zσ|²−8Re∫∂ψ·F̄·zσ.
On the other hand Δψ = 4B²Γ(6−X³)e^{−X}−2Bq'(X). So
4B²∫|z|²Γ(6−X³)|w|² = 2B∫|F|²q'+4∫ψ|∂F|²−4∫ψ|zσ|²−8Re∫∂ψF̄zσ ≥ −72∫|zσ|²−8∫|∂ψ||F||zσ|.
Insert |σ| = (E/2)e^{BΦ}|u|, |∂ψ| ≤ Bγ_Φq', |F| = |z|e^{BΦ}|w|, q'e^X ≤ M³+3M²+6M, |z|² ≤ (a²+b²)/4 ≤ 0.51, Cauchy-Schwarz with ‖u‖ = 1, ‖w‖ = √E, and divide by 4B²E. ∎

**Proposition 6.2.** Let t ∈ [0,0.054], z ∈ R_t, |z| ≥ 0.37, B = 350β, β ≥ 1. Then |Φ̃̇| ≤ 3.6Φ, |Φ̃̈| ≤ 36Φ and Ψ+βΛ|z|²Γ(6−X³) ≤ βC for

| Ψ | R²−2BΦ̃̈−4R Re k+2\|k\|² | R² | \|k−R\|² | \|k\|² | \|k₂\|² |
|---|---|---|---|---|---|
| Λ | 52 | 125 | 50 | 2.4 | 150 |
| C | 38 | 36 | 21 | 10.5 | 312 |

*Proof (computer-assisted, `tail_averages.py`).* Write Φ̃̇ = rΦ, Φ̃̈ = r'Φ, X = βX₀, X₀ = 700Φ, so R = rX, 2BΦ̃̈ = r'X. Each Ψ has the form Q₂X²+Q₁X+Q₀ with coefficients independent of B and Q₂,Q₀ ≥ 0. Divide the claim by β ≥ 1 and put u' = βX₀ ≥ X₀. The left side becomes Q₂X₀u'+Q₁X₀+Q₀/β+Λ|z|²Γ(6−u'³), and Q₀/β ≤ Q₀. So the claim is implied by
sup_{u'≥X₀}(Q₂X₀u'−Λ|z|²Γ u'³)+Q₁X₀+Q₀+6Λ|z|²Γ ≤ C. (6.4)
The supremum of A u'−D u'³ over u' ≥ X₀ is AX₀−DX₀³ if A ≤ 3DX₀², and at most (2/3)A(A/3D)^{1/2} otherwise. It remains to enclose r, r', Φ, y on cells covering |z| ≥ 0.37 in the quarter rectangle.
1. *Strips.* The points whose scaled distance to the vertical side is at most that to the horizontal side are covered by strips W₀ ≤ y/b ≤ W₁ normal to the vertical side, cut into cells from the side inwards; the others symmetrically. On a normal segment Φ, Φ̃̇, Φ̃̈ are minus the integrals of their normal derivatives. Let S_j (j = 0,1,2) be the enclosures of these integrals up to the current cell, h its length and G_j the enclosures of the derivatives in it. A point of the cell at distance h' ≤ h into it has Φ̃̇/Φ ∈ (S₁+h'G₁)/(S₀+h'G₀), which lies in the convex hull of S₁/S₀ and (S₁+hG₁)/(S₀+hG₀), because for fixed representatives the quotient is monotone in h'. Likewise r'. |z|²Γ is bounded below by the enclosure of ∇Φ and by F5(i) in the form 4Φ₋(√m₋−√Φ₊)², where Φ₋ ≤ Φ ≤ Φ₊ on the cell and m₋ ≤ m; the program tests Φ₊ < m₋. Strips for which (6.4) fails are bisected.
2. *Corner square* of scaled size 0.03: r, r' as in 5.4 (as intervals; the lower bounds by the same argument with reversed signs); |z|²Γ ≥ 4Φ(√m−√Φ)² by F5, so with D = 4Λ(√m−√Φ)²X₀/700 the second form of the supremum is (2/3)Q₂X₀(700Q₂/(12Λ(√m−√Φ)²))^{1/2}; |z|²Γ from above by F3. The range of Φ is cut into 40 pieces; again Φ₊ < m₋ is tested. ∎

*Consequence.* ∫_{|z|<r_b}|z|²Γ(6−X³)|w|²/E ≤ 6r_b²γ_Φ²ε_bS₀² ≤ ε_bS₀² if S₀√E ≥ ‖ω‖_{|z|<r_c}. So for each Ψ of the table
∫_{|z|≥r_b}Ψ|w|²/E ≤ βC+βΛ·eps, eps := ε_M+ε_bS₀². (6.5)
With these: main ≤ β(38+52eps), [R]² ≤ β(36+125eps), [k−R]² ≤ β(21+50eps), [k]² ≤ β(10.5+2.4eps), [k₂]² ≤ β(312+150eps).

### 6.3 Constants of the ground state
**(6.6) Outer integrals.** For the weights listed below, J[f] denotes an upper bound of ∫_{|z|≥r_b}e^{−X}f, by (3.1) (upper bound only) and sup f on cells. J_n := J[|z|^{−n}]. 𝒬(ς) := J[|z|^{−2}(|z|²−ς²)^{−2}]; J[|z^{−n−1}−g_n|²] for n = 0,2,4 with odd real polynomials g_n; J[K_1²], J[K_2²] with K_1 = |V'||z|^{−3}+3|V||z|^{−4}, K_2 = (|V'|²+|VV''|+|∂_tV'|)|z|^{−3}+3(3|VV'|+|∂_tV|)|z|^{−4}+12|V|²|z|^{−5}.

**Radial integrals.** With the sector constants c_l of 3.3 for |z| ≤ r_a, λ_l = 2Bc_l, and a nondecreasing step function W ≥ 0 with 10 steps on [0,r_a], put
I(p,W) = mean_l∫₀^{r_a}e^{−λ_ls²}s^{2p+1}W(s)ds. Then Z^{−1}∫_{|ζ|<r_a}e^X|ζ|^{2p}W(|ζ|) ≤ 2πBZ·I(p,W). (6.7)

**Lemma 6.4.** Let y₀ = 2B min_lc_l r_a². If y₀ > p+1 and W(r_a)y₀^{p+1}e^{−y₀} < 0.2p·p!·W(0), p ∈ {1,2,3,4}, for B = B_0, then for B ≥ B_0 (W fixed) d ln(B·I(p,W))/d ln B ≤ −0.63p.
*Proof.* Fix l and substitute y = λ_ls² (λ_l is proportional to B). Then B∫₀^{r_a}e^{−λ_ls²}s^{2p+1}W ds = CI' with C > 0, I' = ∫₀^{Y}e^{−y}y^pW dy, Y = λ_lr_a² ≥ y₀. Differentiating under the integral sign before the substitution, the derivative of the left side with respect to ln B is C∫₀^Y(1−y)e^{−y}y^pW dy, and
∫₀^Y(1−y)e^{−y}y^pW dy = −pI'+∫₀^YW d(e^{−y}y^{p+1}) ≤ −pI'+W(r_a)Y^{p+1}e^{−Y},
as W is nonnegative and nondecreasing. y^{p+1}e^{−y} decreases for y > p+1, so the last term is < 0.2p·p!W(0). And I' ≥ W(0)∫₀^{p+1}e^{−y}y^pdy ≥ 0.55p!W(0) (the values for p = 1,…,4 are 0.594, 0.577, 0.567, 0.559 times p!). So the derivative is ≤ −(1−0.2/0.55)pI' ≤ −0.63pI'. ∎
The hypothesis is tested in each evaluation. Weights W containing 𝒬(s) depend on B, but decrease, and may be frozen at B_0.

**Rings of |ζ| ≥ r_a.** Divide by the radii 0.32, 0.34, 0.35, 0.36, 0.39, 0.42 into six rings r ≤ |ζ| < r' (the last unbounded). ω_i := BZ·E*(r)·π(r'²−r²), last BZ·E*(0.42), bounds Z^{−1}∫_{ring}e^X. For ζ with |ζ| ≤ s and a radius R₁ > s,
∫_{|z−ζ|>ρ}e^{−X(z)}|z−ζ|^{−2}dz ≤ J[(|z|−s)^{−2}1_{|z|≥R₁}]+2πln(1/ρ)max_{|z|<R₁}e^{−X} =: QP(s),
used with (s,R₁) = (0.36,0.40), (0.39,0.43), (0.42,0.45): for |z| < R₁ we have ρ < |z−ζ| < s+R₁ ≤ 0.87 < 1, and ∫_{ρ<|z−ζ|<1}|z−ζ|^{−2}dz = 2πln(1/ρ). Below, Λ_ρ := 2πln(1.5/ρ) denotes the bound of F8 for all of R_t; for |ζ| ≥ 0.42 the bound is QP = J¹/ρ², J¹ = J_0+πr_b²ε_b ≥ ∫e^{−X}. TQ := Σω_iQP_i.

**Constants, given d_v ≤ 0.2, n₀ ≤ 0.2** (justified in Lemma 6.5).
- (H_j) For |z| ≤ r_c: |H^{(j)}| ≤ √E·H_j, H_j = (1+n₀)h_j, h_j as in Lemma 5.3 with r_c in place of r_b in per_j. *Proof:* Lemma 5.3's proof applied to g, ‖e^{−BΦ}g‖_{|z|≥r_b} ≤ (1+n₀)√E; the term κ/ζ of g contributes ∮ζ^{−1}(ζ−z)^{−j−1}dζ = 0.
- (CS) ‖𝒞σ‖ ≤ CS·√E, CS = 0.03𝖾+p(2πln(1.5/0.03))^{1/2}: split at distance 0.03; the near part by Schur, norm 2·0.03, ‖σ‖ ≤ (E/2)e^{M/2}; the far part is ≤ (‖σ‖_{L¹}/π)·(F8)^{1/2} and ‖σ‖_{L¹} ≤ (E/2)√Z. The same bound times c holds for kernels ≤ c/|z−ζ|. S₀ := CS+H_0√πr_c ≥ ‖ω‖_{|z|<r_c}/√E.
- (d₂) ‖e^{BΦ}v_i‖ ≤ d₂ := 2r_cε_cS₀𝖾: the kernel 1/(π|z−ζ|) from |ζ| < r_c to R_t has norm ≤ (2r_c·2/√π)^{1/2} ≤ 4r_c by Schur and F8.
- For |ζ| < r_b: |v_o−c₀|√Z ≤ p|ζ|²𝒬(|ζ|)^{1/2} and |v_o'−2c₂ζ|√Z ≤ 4p|ζ|³𝒬(|ζ|)^{1/2}/(r_c²−|ζ|²), as in Lemma 5.2 (series from ζ², resp. ζ³, with Σ(4+2j)τ^j ≤ 4(1−τ)^{−2}).
- (𝗎) ‖u‖_{|z|≥r_a} ≤ 𝗎 := (1+d_v)(ω₁+ω₂+ω₃)^{1/2}+p(Σ_{i≤3}ω_ir_i'⁴𝒬(r_i'))^{1/2}+d₂+p(Σ_{i≥4}ω_iQP_i)^{1/2}+𝔫√E. (For |ζ| < 0.36, u = e^{BΦ}(c₀+(v_o−c₀)+v_i); beyond, u = (1/2π)∫e^{BΦ(ζ)−BΦ(z)}w(z)/(ζ−z)dz.)
- (d_v) d_v ≤ (d₁+d₂+𝗎+𝗌)/(1−𝗌), 𝗌² = Σω_i, d₁ = p(2πBZ·I(2,𝒬))^{1/2}, from ‖u−γê‖ ≤ d₁+d₂+𝗎+(1+d_v)𝗌.
- (c_n) By F6, −2πc_n = ∫_{|z|>r_c}e^{−X}ω(z^{−n−1}−g_n)−∫_{|z|<r_c}e^{−X}ωg_n, so |c_n|/√E ≤ (J[|z^{−n−1}−g_n|²]^{1/2}+sup_{|z|<r_c}|g_n|·√πr_cε_cS₀)/2π. For n = 0 call the right side w₀; as c₀√Z = γ ≥ 1−d_v, 1/√(EZ) ≤ w₀/(1−d_v). a_n := |c_n/c₀| ≤ √(EZ)·(right side)/(1−d_v), n = 2,4.
- Moments: μ₂ ≥ ∫_{|ζ|<r_a}|u|²|ζ|², 𝖬 ≥ ∫_{|ζ|<r_a}ê|u||ζ|²(1−|ζ|²/r_b²)^{−3}, μ₄ ≥ ∫_{|ζ|<r_a}|u|²w(ζ)²|ζ|⁴ by Minkowski from u = e^{BΦ}(c₀+(v_o−c₀)+v_i) and (6.7); w(ζ) are 16 sector constants with |∂_t(Φ−m)| ≤ w|ζ|².
- (6.9) n_j := p𝖬·J[K_j²]^{1/2}+k_j(√E𝔫𝗎+(EZ·TQ)^{1/2}𝗎/2π), K_0 = |z|^{−3}, k_0 = 2, k_1 = 2v₁+L+z₁, k_2 = 2A₁+2v₁(L+z₁)+L₂+2.24·acc/r_b+2L²+4.48v₀²/r_b², z₁ = 2.24v₀/r_b, where v₀,v₁,A₁,acc bound |V|,|V'|,|A'|,|A| on |z| ≥ r_b, and L, L₂ are the Lipschitz constants of Ṽ, Ã.
 *Proof.* Core |ζ| < r_a: as in Lemma 5.4 without splitting off the first term: (3+2i)/3 ≤ i+1, (3+2i)(4+2i)/12 ≤ ½(i+1)(i+2), so the derivatives of the kernel are ≤ |ζ|²(1−|ζ|²/|z|²)^{−3}K_j. Other sources: |ζ| ≥ r_a, and |ζ| ≤ 2|z| (half the diagonal is ≤ 2r_b, tested). Then |1/(z∓ζ)−1/z| = |ζ|/(|z||z∓ζ|) ≤ 2/|z∓ζ|, and 1/|z| ≤ √5(|z|²+|ζ|²)^{−1/2} ≤ 2.24·½Σ1/|z∓ζ| (convexity of s^{−1/2}). Since σ is even, the kernels may be averaged over ±ζ first; the bound for 1/|z| is used only for this average. Inserting these in the derivatives of χ'/(χ−χ̃)−χ'/χ listed in Lemma 5.4 and (5.7) gives kernels ≤ k_j·½Σ1/|z∓ζ|. Then F7 near the diagonal and TQ away from it. ∎
- (h_n) |h_n| ≤ (1+n₀)ĥ_n/(pα), n = 1,3, by Lemma 5.3 for g; 1/p ≤ 2πw₀/(1−d_v), α ≥ (1−d_v²)^{1/2}.
- ε₀: |ε₀| = |⟨u,γê−u⟩| ≤ d_v. So αγ > 0, hence α > 0, κ ≠ 0.

**Lemma 6.5.** If the bounds for (d_v, n₀) computed by these formulas from the inserted values (0.2, 0.2) are < 0.2, then the true values are < 0.2.
*Proof.* Let x* = (d*,n*) be the true (finite) values. The formulas give d* ≤ F₁(d*,n*), n* ≤ F₂(d*,n*), where F₁, F₂ are affine with nonnegative coefficients (d_v enters through 1+d_v, n₀ through H_0 → S₀ → d₂). The program checks f₁ := F₁(0.2,0.2) < 0.2 and F₂ < 0.2 where some of the d_v in F₂ are replaced by f₁. Let ϑ = max(d*,n*)/0.2 and suppose ϑ ≥ 1. Then d* ≤ F₁(0.2ϑ,0.2ϑ) ≤ ϑf₁ < 0.2ϑ, and with this n* ≤ ϑF₂ < 0.2ϑ: contradiction. ∎

**Lemma 6.6.** N₂ ≤ θN for the second eigenvalue N₂ of T (on all of L²), with θ = EZ(√𝖿+𝔫BZ^{1/2}e^{−M/2})²,
4π²𝖿 = J_4·2πBZ·I(1,(1+τ)(1−τ)^{−2})+BZE*(r_a)J¹(2Λ_ρ+2/r_b²)+ε_bπr_b²·BZ·Λ_ρ, τ = |ζ|²/r_b².
*Proof.* For f ⊥ ê use Lemma 1.2 with G = z^{−1}1_{|z|≥r_b}. For |z| ≥ r_b, |ζ| < r_a, |1/(z−ζ)−1/z|² = |ζ|²|z|^{−4}|1−ζ/z|^{−2}, and with q = ζ/z the mean of |1∓q|^{−2} is (1+|q|²)/|1−q²|² ≤ (1+τ)(1−τ)^{−2}. For |ζ| ≥ r_a use |·|² ≤ 2|z−ζ|^{−2}+2|z|^{−2} and F8. So ⟨f,Tf⟩ ≤ ((Z𝖿)^{1/2}+𝔫)²‖f‖². By Lemma 2.3, 1/N ≤ 2B/(Z−2), and 2B/(Z−2) ≤ (EZ)⁺/Z, where (EZ)⁺ = 2B(1+10^{−9}) is the bound for EZ of 6.1; so ⟨f,Tf⟩/N ≤ (EZ)⁺(𝖿^{1/2}+𝔫Z^{−1/2})²‖f‖² ≤ θ‖f‖². (In θ and everywhere in Section 6, EZ stands for this bound.) Min-max. ∎
If θ < 1 (tested), N is simple; its eigenfunction is not orthogonal to ê, so it is even: N = N_e > N_o.

### 6.4 The terms of (∗)
All fields are bounded on |z| ≥ r_a by v₀,v₁,v₂,v_t,v_{t1} ≥ |V|,|V'|,|V''|,|∂_tV|,|∂_tV'|, and L, L₂ by the formulas of (5.3), with |D²Ṽ| ≤ ν|V''|+2|ν'||V'|+(|ν''|+|ν'|/|z|)|V| (the factors 2 and 3 in (5.3) are needed only for ∇div Ṽ; here 2|D²Ṽ| bounds it).
- D₁ = 𝗋₁n₀+(p𝖬(2/π)J_{10}^{1/2}+2𝗄_1ϖ)+n₁, D₂ = 𝗋₂n₀+(p𝖬(α₄J_{14}^{1/2}+α₂J_{10}^{1/2})+2𝗄₂ϖ)+2𝗋₁n₁+n₂, with ϖ the bracket of (6.9), 𝗄_1 = (2/π)r_b^{−2}, 𝗄₂ = sup|k₂|.
- l₁, l₂: l₁ := 2BF₁+2v₁+sup|ν'|v₀, l₂ := 2BF₂+2v_{t1}+sup|ν'|v_t+2v₀sup|D²Ṽ|, where, with suprema over |z| ≤ r_b,
 F₁ is the larger of 3.6m and |∂_tm|+sup|∂_t(Φ−m)|+v₀sup|∇Φ|,
 F₂ is the larger of 36m and |∂_t²m|+sup|∂_t²(Φ−m)|+2v₀sup|∇∂_tΦ|+(v_t+Lv₀)sup|∇Φ|+v₀²sup|D²Φ|.
 Then |Φ̃̇| ≤ F₁, |Φ̃̈| ≤ F₂ on all of R_t: for |z| ≥ r_b by Proposition 6.2 and Φ ≤ m, for |z| < r_b as in 5.6. Hence |ψ₁|, |Ẏ| ≤ l₁ and |ψ₂|, |Ÿ| ≤ l₂ on R_t.
- err₂ ≤ [k₂]n₀+𝗄₂(e^{−BΦ_c}G_*√πr_c+2r_cε_cS₀G_*√πr_c/(r_c−r_b)), G_* = p/r_b+H_0 ≥ |g|/√E on the annulus.
- In₂ ≤ ε_b((l₂+l₁²)T₀²+4l₁T₀T₁+2T₁²+2T₀T₂), with T_j√E ≥ ‖(ω_s∘χ̃_s)^{(j)}‖_{|z|<r_b}: T₀ = CS+H_0√πr_b; T₁, T₂ from (CS) with the factors L+𝗋₁, 2L²+L₂+2𝗋₁L+𝗋₂, and Ḣ, Ḧ bounded on |z| = r_c by (5.12), |Ḣ'| on |z| < r_b by Cauchy's estimate with distance r_c−r_b.
- x² = (2B)²μ₄+(l₁+2B|∂_tm|)²𝗎², because Ẏ−2B∂_tm = 2B∂_t(Φ−m) for |z| < r_a. tt = 2Bw'μ₂+(l₂+2B|∂_t²m|)𝗎², |∂_t²(Φ−m)| ≤ w'|z|² on |z| < r_a.
- inm = e^{−BΦ_b}[(l₁+2Bγ_ΦV_*+V_*')T₀+T₁+V_*(𝖾+√πr_bH_1)]+cut, where V_* ≥ |V|, V_*' ≥ |V'| on 0.16 ≤ |z| ≤ r_b. The terms are those of 5.7; here ‖∂𝒞σ‖ ≤ ‖σ‖ (the Beurling transform is an isometry of L²(ℂ)) and |∂ω| = |σ|, ‖σ‖ ≤ ½√E𝖾. The commutator lives on 0.16 ≤ |z| ≤ 0.22 with sources |ζ| < 0.24: cut = (1.875/0.06)V_*S₀e^{B(Φ^*−2Φ_{24})}, Φ^* ≥ max_{|z|≥0.16}Φ, Φ_{24} ≤ min_{|z|≤0.24}Φ.
- x_v = (2a₂/π)(d_v+(1+d_v)𝗌)+𝖿_z+small. First term: (4.12) and −2c₂/π on |z| ≥ r_a. 𝖿_z bounds ‖e^{BΦ}(ηVv_o'−2c₂/π·1_{|z|<r_a})‖: for |z| < r_a from Vv_o'−2c₂/π = V(v_o'−2c₂z)+2c₂z(V−1/(πz)), |V−1/(πz)| ≤ c_V|z| (Schwarz), and (6.7); on four rings of r_a < |z| < r_b by |V||v_o'| and ω_i. *small* bounds the sources |ζ| < r_c, i.e. −V[ηT_>+(η−η₂)T_<]−(η−η₂)V̄∂̄v in the notation of 5.7 (r_o = 0.24):
 (i) VT_> on |z| < 0.22. The kernel is (1/2π)V·2zζ/(z²−ζ²)², |V||z| ≤ 1/π+c_V; one of |z∓ζ| is ≥ |ζ|, the other ≥ d := |ζ|−0.22, so it is ≤ (1/2π)(1/π+c_V)·2d^{−3}. d ≥ 0.02 for |ζ| ≥ 0.24, d ≥ 0.1 for |ζ| ≥ 0.32. With ∫_{|ζ|<r_c}|ω| ≤ √πr_cS₀√E, the area of |z| < 0.22 and (1/2π)·2·√πr_c·√π·0.22 < 0.09, the norm is ≤ 0.09(1/π+c_V)𝖾S₀(50³e^{−2BΦ_{32}}+10³ε_c), Φ_{32} ≤ min_{|z|≤0.32}Φ.
 (ii) The rest lives on 0.16 < |z| < r_b: T_< on |z| < 0.22 (sources |ζ| < 0.24), T_<+T_> on |z| > 0.22, V̄∂̄v. As ‖T‖ ≤ ½‖e^{−X}ω‖ on the sources (isometry), its norm is ≤ V_*𝖾S₀(½e^{−2BΦ_{24}}+½ε_c+½ε_c).
 The program uses small = (1/π+c_V)𝖾S₀(10³ε_c+50³e^{−2BΦ_{32}})+V_*𝖾S₀ε_c, which dominates (i)+(ii), because Φ_{24} > Φ_{32} (tested) and ½V_* < 0.9·50³/π. (By (4.1), |V| ≤ 2.5 on ∂R_t, and |1/(πz)| ≤ 0.7 there, so c_Vr_b ≤ 3.2 and V_* = 1/(0.16π)+c_Vr_b < 6.)

### 6.5 From B_0 = 350 to B ≥ 350
Let B = βB_0. GAIN(B) = β·GAIN(B_0). *Claim: every bound used for a term of LOSS at B is ≤ β times the bound computed at B_0.* The polynomials g_n and the frozen weights are those of B_0. We say that a quantity is of order B^q if the *bound* used for it at B may be taken to be at most β^q times the number computed for it at B_0.

1. *Decreasing factors.* e^{−2BΦ_b}, e^{−2BΦ_c}, E*(r), e^{−M/2}, … have the form e^{−κ_0B}. Multiplied by B^q such a factor decreases for B ≥ B_0 if κ_0B_0 > q. The program tests at B_0
 2BΦ_b > 8, 2BΦ_c > 8, BΦ_b > 6, BΦ_c > 5, B(2Φ_{24}−Φ^*) > 4, 2BΦ_{32} > 6, −ln E*(r_a) > 6, −ln E*(0.42) > 8, M/2 > 8.
2. *Orders without exponentials.* EZ, BZ, 𝖾, 2B, l₁, l₂, Λ, M: order 1. p, H_j: order ½. CS, S₀, T₀: order 1; T₁, T₂: order 3/2. Λ_ρ: order 1. The outer integrals J[·] decrease. 𝔫: order −1.
3. *Products with exponentials* (all decrease): d₂ (B²ε_c); ε_bS₀² (B²); In₂ (B⁴ε_b); 𝔫√E (e^{−M/2}); second part of ε_M (B³e^{−M/2}); ω_i, i ≤ 5 (B·E*(r_a)); 𝗎², l₁²𝗎²/B, EZ·TQ·𝗎² from rings below 0.42 (at most B⁴ ln B·E*(r_a), after division by B in LOSS/B), and from the last ring, where QP is of order 2 (at most B⁵E*(0.42), and B⁷E*(0.42)² in EZ·TQ·𝗎², where the last ring occurs twice; −ln E*(0.42) > 8 suffices for both, as 2·8 > 7); small² and B·small (B³ε_c etc.); inm (B²e^{−BΦ_b}), cut (B e^{…}); err₂'s second part (B^{3/2}); the inner parts of c_n (Bε_c).
4. *Radial integrals.* By Lemma 6.4, 2πBZ·I(p,W) is of order −0.63p. So d₁ (½−0.63), 𝖬, μ₂ (−0.63; its part with p²I(3,·): 1−1.89), p𝖬 (½−0.63), μ₄ (−1.26; its part with p²I(4,·): 1−2.52) decrease. Hence d_v, 𝗌, 𝗎, w₀, n_j decrease, a₂, a₄, h₁, h₃, 𝗋₁, 𝗋₂ are of order ½ (one factor √(EZ) or √Λ each), h₁a₂ and ξ₂ of order 1, D₁, D₂ of order ½.
5. *θ decreases.* Its main part is EZ·J_4·2πBZI(1,·). **J_4 has logarithmic derivative ≤ −0.49.** Proof. On a ray from 0 let n be the distance from the boundary point, 0 ≤ n ≤ ℓ_0, where ℓ_0 corresponds to |z| = r_b, and W = r^{−3} (r^{−4} times the Jacobian r), increasing in n. By F5(ii), n∂_nX ≤ 2X, so ∂_n(ne^{−X}W) ≥ e^{−X}W(1−2X). Integrate over n: ∫2Xe^{−X}W ≥ ∫e^{−X}W−ℓ_0W(ℓ_0)e^{−X(ℓ_0)}. Integrate over the angle: −dJ_4/d ln B = ∫Xe^{−X}|z|^{−4} ≥ ½(J_4−2π·0.34·r_b^{−3}e^{−2BΦ_b}). Lower bound: |z|² ≤ 0.503, and on the four strips of width 0.1 along the sides (without the corner squares; they lie in |z| ≥ 0.37) Φ ≤ γ_Φdist, γ_Φ ≤ 0.392, so J_4 ≥ 0.503^{−2}·3.2·(1−e^{−0.2γ_ΦB})/(2Bγ_Φ) ≥ 15/B. For the exponent: R_t contains the square of side b, whose torsion function is ≥ b²(¼−x²/b²)(¼−y²/b²) (it has −Δ ≤ 1 and zero boundary values), so for |z| ≤ r_b, Φ ≥ b²/16−r_b²/4 ≥ 0.0218, 2BΦ ≥ 15.2 (any such lower bound may be used for Φ_b here). The relative error is ≤ 2.9Be^{−2BΦ_b} < 3·10^{−4} at B_0 and decreases. ∎ (J_4 here is the integral itself. The program's bound for it at B_0 is larger; the bound at B is taken to be this number times J_4(B)/J_4(B_0).) So the main part is of order 1−0.49−0.63 < 0. The other parts are of order at most B²ln B·E*(r_a), B²ln B·ε_b, and EZ·𝔫²BZe^{−M}: decreasing.
6. *Collect.* eps decreases: Ee^M/B² ≤ EZ·BZ/B² is of order 0 and ⟨|z|²⟩_u ≤ μ₂+0.51𝗎² decreases. So main, [R]², [k−R]², [k]², [k₂]² are of order 1. 𝗋₁², ξ₂, d_v𝗋₂, [k₂]n₀, ([R]+[k])D₁, D₁², D₂, tt (2Bμ₂: 1−0.63) are of order ≤ 1. x² is of order ≤ 1: (2B)²μ₄: 2−1.26, 3−2.52. 𝗆 is of order ½ by (4.10), x_v of order ½ (its parts: a₂d_v, p(2πBZI(2,·))^{1/2}: ½−0.63, a₂(2πBZI(2,·))^{1/2}, rings, small). Finally cross = (2/(1−θ))(√θ𝗆+x_v+x)²−x² is increasing in each of θ, 𝗆, x_v, x separately; replacing them by θ(B_0), √β𝗆(B_0), √βx_v(B_0), √βx(B_0) gives cross(B) ≤ β cross(B_0).

So LOSS(B) ≤ βLOSS(B_0) < βGAIN(B_0) = GAIN(B). Lemma 6.5 applies for every B ≥ B_0, as the tested quantities decrease. With Corollary 4.5 this proves Theorem 6.1, given the certificates `tail_averages` and `tail_near`. ∎

## 7. Certificates and end of the proof

### 7.1 Programs
All files are in the directory of this text.

| file | content |
|---|---|
| `geom.py` | ball arithmetic: V and its derivatives, jets of Φ̃_s, Taylor data of Φ at 0 (Appendix A); outward rounding |
| `err.py` | double precision with a running error bound (Appendix B) |
| `grids.py` | grids, cell integrals (3.1), (3.2), moments (3.3), polar enclosures |
| `box_direct.py` | Theorem 3.2 |
| `box_near.py` | Theorem 5.1 |
| `tail_direct.py` | Theorem 3.3 |
| `tail_averages.py` | Proposition 6.2 |
| `tail_near.py` | Theorem 6.1 |
| `run_large.py` | the plan of boxes, one process per t-cell, coverage check, output |

Requirements: Python 3, numpy, python-flint (Arb). Command:

  python3 run_large.py --jobs N --out DIR

The exit status is 0 only if every box of the plan has been accepted by its program and the coverage check has succeeded. Every program stops with an exception, hence a nonzero status, if an inequality or side condition fails, if an enclosure or a number entering a decision is not finite, or if a result file is missing, contains no finite margin in (0,1), or was made by other program files or for another box. An old `large_field.json` in DIR is deleted at the start; a new one is written only after everything has succeeded. With `--max-seconds S` the driver stops starting new tasks after S seconds (status 3), and `--resume` continues. Result files found by `--resume` are trusted if they pass these tests; they could have been written by hand, and the digest does not record the versions of Python, numpy and python-flint. So the evidence is the exit status of a run from an empty directory, not the existence of a result file.

### 7.2 Boxes and margins
The boxes are fixed in `plan()` of `run_large.py` by integer arithmetic: t-values are multiples of 10^{−5}, B-values multiples of 10^{−3}, each replaced by the nearest double. "Ratio" is LOSS/GAIN for (∗), ℓ/(2B₁(m_0−m_{t₀})) for (3.5), (ℓ(B_k)+ln 1.03)/(2B_k(m_0−m_{t₀})) for (3.8), and (left side)/C for (6.4). A box is accepted if the ratio is < 1.

| certificate | t-range | B-range | t-cells | boxes | largest ratio | at t | at B | CPU s |
|---|---|---|---|---|---|---|---|---|
| tail_averages | [0, 0.054] | ≥ 350 | 27 | – | 0.99996 | [0.01, 0.012] | 350 | 417 |
| tail_near | [0, 0.054] | ≥ 350 | 27 | – | 0.97278 | [0.052, 0.054] | 350 | 25 |
| tail_direct | [0.0535, 0.34658] | ≥ 350 | 70 | – | 0.88902 | [0.0535, 0.0553] | grid of B | 59 |
| near_high | [0, 0.0296] | [155, 350.5] | 15 | 750 | 0.90216 | [0.026, 0.028] | [155.486, 157.041] | 1312 |
| near_low | [0, 0.0296] | [140, 155] | 40 | 1540 | 0.94496 | [0.019, 0.02] | [140.266, 140.828] | 2154 |
| direct_high | [0.029, 0.0495] | [140, 350.5] | 27 | 8693 | 0.94082 | [0.029, 0.0294] | [140.008, 140.121] | 1009 |
| direct_all | [0.0495, 0.34658] | [140, 350.5] | 73 | 8791 | 0.57917 | [0.0495, 0.0505] | [140.64, 141.344] | 1274 |

In `tail_averages` the bounds found are |Φ̃̇| ≤ 2.90Φ and |Φ̃̈| ≤ 19.5Φ; the proof uses 3.6 and 36.

The ratio of `tail_averages` is close to 1 by construction: a strip is bisected until (6.4) holds with the fixed constants C. All comparisons there are made in ball arithmetic, so any ratio below 1 is a proof. In the box certificates the ratio is formed with an upper bound of the numerator and a lower bound of the denominator that include all rounding errors (Appendix B).

Total CPU time 6249 s in 279 processes, with 4 at a time. The tasks of `near_low` with t ≥ 0.02 need about 1.35 GB each, all others at most 1 GB. Machine: Apple arm64, Python 3.14.4, numpy 2.5.5, python-flint 0.9.0.

`DIR/large_field.json` lists the certificates, their boxes (end-points as shortest decimal representations of the doubles, which determine them exactly) and the statement of coverage. It contains no times or margins and is reproducible byte for byte. `DIR/margins.txt` contains the margins and times.

### 7.3 Coverage and conclusion
The function `coverage` works with the exact rational values of the doubles. It checks that for each certificate the t-cells cover the stated t-interval without gap and, where B-boxes occur, that for every t-cell the B-boxes cover the stated B-interval without gap; also e^{2·0.34658} > 2 by a partial sum of the exponential series, so that 0.34658 > ln √2.

| certificate | t | B |
|---|---|---|
| tail_averages, tail_near | [0, 0.054] | ≥ 350 |
| tail_direct | [0.0535, 0.34658] | ≥ 350 |
| near_high | [0, 0.0296] | [155, 350] |
| near_low | [0, 0.0296] | [140, 155] |
| direct_high | [0.029, 0.0495] | [140, 350] |
| direct_all | [0.0495, 0.34658] | [140, 350] |

*Proof of the Theorem.* (Tail): Theorem 6.1 on [0,0.054], Theorem 3.3 on [0.0535, ln √2]. (Bounded): Theorem 5.1 on [0,0.0296], Theorem 3.2(a) on [0.029,0.0495], (b) on [0.0495, ln √2]. In each case N(B,t) ≤ N(B,0), which is λ(B,t) ≥ λ(B,0) by (1.1). ∎

## Appendix A. Enclosures in ball arithmetic

All computations of this appendix use the balls of python-flint/Arb (F. Johansson, *Arb: efficient arbitrary-precision midpoint-radius interval arithmetic*, IEEE Trans. Comput. 66 (2017), 1281-1292) with 80 bits. A ball operation returns a ball containing all exact results; a comparison of balls is true only if it holds for all their points. That these operations are implemented correctly is assumed.

### A.1 The field V
(4.1) and its derivatives are summed for n ≤ 14, with q^n sin(2πnz/a), q^n cos(2πnz/a) formed from exponentials of nonpositive real part. With w = πz/a, r = 4πb/a (= ∂_t ln q), and S₀ = Σqⁿ(1−qⁿ)^{−1}sin 2nw, S₁ = Σn qⁿ(1−qⁿ)^{−1}cos 2nw, S₂ = Σn²qⁿ(1−qⁿ)^{−1}sin 2nw, T₀ = Σn r qⁿ(1−qⁿ)^{−2}sin 2nw, T₁ = Σn²r qⁿ(1−qⁿ)^{−2}cos 2nw the program evaluates
V' = 1+(π/a²)(8S₁−csc²w), V'' = (2π²/a³)(csc²w cot w−8S₂),
∂_tV = (1/a)(w csc²w−cot w−4S₀+4T₀−8wS₁), ∂_tV' = (π/a²)(2csc²w−2w csc²w cot w−16S₁+8T₁+16wS₂).
(∂_t is taken at fixed z, so ∂_ta = a, ∂_tw = −w.)
*Tail.* For |Im z| ≤ b/2 and t ≤ 0.0551, |q^n sin|, |q^n cos| ≤ q^{n/2} ≤ e^{−2.81n}. The terms of the five series (for V, V', V'', ∂_tV, ∂_tV') are at most 4πn³q^{n/2}(1−q)^{−2}. The sum over n ≥ 15 is < 10^{−13} < 10^{−11}, the radius added by the program, which refuses t > 0.0551.

### A.2 Jets of Φ̃_s
Separation of variables gives, with n odd, j = (n−1)/2,

Φ_t(x,y) = ½(a²/4−x²)−Σ_n(−1)^j 4a²(nπ)^{−3}cos(nπx/a)cosh(nπy/a)/cosh(nπb/2a), (A.1)

and the same with (x,a) and (y,b) exchanged. The program uses the direction for which the scaled distance d to the side on which cosh/cosh does not decay ((½−Y₁)e^{−2t}, resp. (½−X₁)e^{2t}) is larger. Φ_{t+s}(z+sV+½s²A), its x- and y-derivatives and the chain-rule factors are expanded to order s² with truncated power series, which gives Φ̃̇, Φ̃̈ and their gradients.

*Tail.* The s^k-coefficient of an omitted term is bounded by Cauchy's estimate on |s| = s₀ = d/8, s complex. The exponent of the n-th term, including the growth of cos for complex argument, is at s = 0 equal to −nπd. Its change is at most nπ times R(e₂/2+Y₁e₁+P₂(1+e₁))+X₁e₁+P₁(1+e₁), where R = e^{−2t}, e₁ = s₀e^{s₀} ≥ |e^{±s}−1|, e₂ = 2s₀e^{2s₀}, and P₁, P₂ bound the displacement of the scaled point. The program checks in each call that this is ≤ 0.47d; so each term is ≤ 2.1·4(nπ)^{−3}|a²|·1.1·e^{−0.53nπd}, with |a²| ≤ 3 (in fact ≤ 1.3) for |s| ≤ s₀ (2 for the two exponentials of cosh, 0.1 and 1.1 for the denominators). Summing the geometric series over odd n > N and dividing by s₀^k gives the added radius; for the gradient the factor is (nπ)^{−2} and a constant 1.6 is added. d ≥ 0.01 is required. s₀, e₁, e₂ and the radius are computed in balls.

### A.3 Taylor data at 0
Since cos(αy)cosh(αx) = Re cosh(αz), (A.1) with x,y exchanged gives Φ = m−|z|²/4+Σ_{k≥1}H_{2k}Re z^{2k},
m = b²/8−Σ_nC_n, H_{2k} = ¼δ_{k1}−Σ_nC_n(nπ/b)^{2k}/(2k)!, C_n = (−1)^j4b²(nπ)^{−3}/cosh(nπa/2b).

*Terms n > N.* The program computes jets in t; the radius of the j-th Taylor coefficient is obtained from a bound for complex t' with |t'−t| ≤ 0.02, times 50^j. Let q₀ = 0.499e^{2t−0.04} ≤ Re(a/2b). Since q₀ ≥ 0.4794, e^{−2πq₀} ≤ 0.0493. With x = π(N+2): |C_{N+2}| ≤ 8|b|²x^{−3}e^{−xq₀}/(1−0.0493). The moduli of consecutive terms have ratio ≤ ((n+2)/n)^{2K}e^{−2πq₀} ≤ e^{1.4}·0.0493 < 0.2 if 4K ≤ 1.4(N+2) (required), so the tail is ≤ 1.25 times its first term (N is odd). As 8·1.25/(1−0.0493) < 10.53, the program's bound 10.7|b|²x^{−3}e^{−xq₀}(x/|b|)^{2k}/(2k)! is valid.

**Lemma A.3.** For t ∈ [−10^{−9},0.35], |t'−t| ≤ 0.02, k ≥ 40: |H_{2k}(t')| ≤ 0.5·0.46^{−2k}. Hence for j = 1,2 the j-th t-derivative is ≤ 0.5·0.46^{−2k}·(50, 5000)_j.
*Proof.* Let β = |b|, q = Re(a/2b) = ½Re e^{2t'} ≥ ½e^{2Re t'}cos 0.04. As q ≥ 0.479, |C_n| ≤ 8.42β²(nπ)^{−3}e^{−nπq}. So |H_{2k}| ≤ 8.42β^{2−2k}/(2k)!·Σ_{n odd}f(nπ), f(x) = x^{2k−3}e^{−qx}. f increases to its maximum and then decreases, so the sum over points at distance 2π is ≤ (1/2π)∫₀^∞f+max f = (2k−3)!q^{2−2k}/2π+((2k−3)/(eq))^{2k−3} ≤ (2k−3)!q^{2−2k}[1/2π+q(2π(2k−3))^{−1/2}] by Stirling's inequality. Hence |H_{2k}| ≤ 8.42β²q²(βq)^{−2k}·[…]·(2k−3)!/(2k)!. Here βq ≥ ½e^{Re t'}cos 0.04 ≥ 0.489 > 0.46, βq ≤ ½e^{0.37} < 0.73, […] ≤ 0.23, and (2k−3)!/(2k)! ≤ (2k−2)^{−3} ≤ 78^{−3}. The product is < 10^{−5}·0.46^{−2k}. The derivatives by Cauchy's estimate. ∎

Tails of the sums Σ_{k>K}(2k)^{p}(2k−1)^{p'}|H_{2k}|r^{2k−p−p'}, p+p' ≤ 2, x = (r/0.46)²: they are ≤ 0.5(2K+4)^{p+p'}r^{−p−p'}x^{K+1}(1−x)^{−3}, because (2K+2+2i)/(2K+2) ≤ 1+i/2 for K ≥ 1 and Σ(1+i)(1+i/2)x^i = (1−x)^{−3}.

## Appendix B. Rounding

### B.1 Programs in ball arithmetic
In `geom.py`, `tail_averages.py`, `tail_near.py`, `tail_direct.py` every inequality that is used is a comparison of balls. Doubles enter in three ways. (i) As exact numbers: end-points and mid-times of cells, constants. Differences of end-points are formed as balls. A program constant such as 0.37 is a ball if it stands for a decimal number of the text. (ii) As free parameters: polynomial coefficients found by least squares, the number N of terms in A.2. (iii) As radii: a bound that has been computed as a ball x is added as the ball of radius `ball(uu(x))`, where uu(x) ≥ x (below) and `ball` multiplies by 1+10^{−7} to cover its own rounding.

*Conversion.* dn(x), uu(x): the lower (upper) end-point of the ball x is converted to a double (error at most one unit in the last place) and then moved outwards by two units. So dn(x) ≤ x ≤ uu(x) for all points of the ball, for either sign.

### B.2 Double precision with a running error bound
`box_near.py`, `box_direct.py`, `grids.py` evaluate the formulas of Sections 3 and 5 in double precision. Their inputs are exact doubles that bound ball enclosures on the safe side: Φ at nodes and mid-points, mid-points and radii of the Taylor coefficients, c₀,…,c_{t1}, Φ̃̇, Φ̃̈ on cells, m and its derivatives. Every number computed from them is an object of the class `Fl` of `err.py`: a pair (v,e) of a double v (or an array of real or complex numbers) and a double e ≥ 0, or "exact", which means e = 0. We say that (v,e) *represents* x if |x−v| ≤ e.

*Arithmetic model.* u = 2^{−53}. (M1) +,−,×,/ and square root of IEEE doubles are correctly rounded, so the error is at most u times the modulus of the computed value; complex sums, products and products with real numbers are formed from real operations by the usual formulas, with or without fused multiply-add. (M2) exp, expm1, log of a real number and the modulus of a complex number (used only in error bounds) have relative error ≤ 2^{−50} = 8u, sin and cos absolute error ≤ 2^{−50} for arguments of modulus ≤ 10³. (M3) Sums and scalar products may be evaluated in any order. An underflow changes a result by less than 10^{−300}; overflow, division by zero and invalid operations raise an exception (`np.seterr`), and results of matrix products are tested to be finite.

**Lemma B.1.** Assume (M1)-(M3). If the arguments of an operation of `err.py` represent x, y, …, then its result represents the exact value of the operation at x, y, …
*Proof.* Let x, y be represented by (p,q), (r,t), and let v be the computed value. Each bound below is a sum of nonnegative terms, formed with fewer than 25 operations, each with relative error ≤ 8u. It is multiplied by K = 1+2^{−44} > (1−200u)^{−2}, which covers the rounding in e itself, and 10^{−280} is added for the at most 25 underflows in v and e, each of which changes a number by less than 10^{−300} (where such a number is afterwards divided by a small one, this is treated below).
- x±y: |x±y−v| ≤ q+t+u|v|.
- xy: xy−pr = p(y−r)+r(x−p)+(x−p)(y−r), so the error is ≤ |p|t+|r|q+qt+c|v|, c = u, or 3u if both factors are complex: the error of a complex product is ≤ √5u|p||r| (N. J. Higham, *Accuracy and Stability of Numerical Algorithms*, 2nd ed., Section 3.6). A product with a mask (0 or 1) is exact.
- x/y: tested is |r| > 2t. As x/y−p/r = ((x−p)−(p/r)(y−r))/y and |y| ≥ |r|−t, the error is ≤ (q+|p/r|t)/(|r|−t)+c|v|, c = u for real r, c = 7u for complex r, where the program computes p·r̄/|r|² and tests |r|² > 10^{−90} (√5u for the product, 2u for |r|², u for the quotients). Underflow in p·r̄ changes the quotient by less than 2·10^{−300}·10^{90}, so for complex r 10^{−200} is added in place of 10^{−280}. The term |p/r|t/(|r|−t) is computed as |p/r|·(t/(|r|−t)+10^{−290}), which covers underflow in t/(|r|−t).
- xⁿ is computed by repeated multiplication, and one division for n < 0.
- |x|: | |x|−|p| | ≤ q; for complex p the modulus is computed as (p₁²+p₂²)^{1/2}, relative error < 3u. (10^{−140} is added for underflow of the squares.)
- √x, for x ≥ 0: p ≥ −q is tested, p is replaced by max(p,0) (which does not increase |x−p|), and |√x−√p| = |x−p|/(√x+√p) ≤ min(q/√p, √q). In q/√p the program replaces √p by max(√p,10^{−140}); this matters only if √p < 10^{−140}, and then min(q/10^{−140},√q) = √q for q ≥ 10^{−280} and √q < 10^{−140} otherwise. So 10^{−140} is added.
- e^x: q ≤ 10^{−3} is tested; |e^x−e^p| ≤ e^{Re p}(e^q−1) ≤ e^{Re p}q(1+q). For real p, (M2) adds 2^{−50}e^p. For complex p the value is e^{p₁}cos p₂+ie^{p₁}sin p₂ with an error ≤ e^{p₁}(2^{−50}+√2(2^{−50}+u)) < 3·2^{−50}e^{p₁}.
- e^x−1: likewise, with e^p ≤ (v+1)(1+2^{−47})+4·2^{−50}.
- ln x: p > 2q is tested; |ln x−ln p| ≤ q/(p−q).
- sin x, cos x: |sin x−sin p| ≤ q.
- max, min (of two numbers, or of all entries of an array): the function is 1-Lipschitz in the maximum norm, so the error is at most the largest error of an argument. Selection by a mask, indexing, transposition, conjugation, real part: no new error.
- Sums of n < 10⁷ entries: in any order the rounding error is ≤ γ_{n−1}Σ|v_i|, γ_k = ku/(1−ku) (Higham, Section 4.2), to which Σe_i is added. The factor 1+4nu covers γ_{n−1} ≤ nu(1+2nu) and the rounding in the sums of |v_i| and of e_i. For complex entries use this for both parts.
- Products of a matrix with a vector are formed only for exact nonnegative entries; the error is ≤ γ_n/(1−γ_n) ≤ (n+2)u times the computed value for n < 10⁷ columns.
- ub(x) is the double after p+q (computed), hence ≥ x; lb(x) = −ub(−x); less(x,y) is true only if ub(x) < lb(y), hence only if x < y. ∎

numpy functions and Python's `float`, `max`, `min`, `if` do not accept inexact `Fl` objects (they raise an exception), and comparisons of inexact numbers are refused. So an error bound cannot be lost by omission.

### B.3 Use
1. *Exact numbers.* The nodes of the grids are multiples of 2^{−40}, so mid-points and differences of nodes are exact. The following are rounded to exact doubles on the safe side by ub, lb and used as such in all formulas: Φ at nodes and mid-points for the whole t-cell, the half-length of the t-cell, the cell radii h, the shifts of the mid-points, the smallest and largest |z| on a cell, polar enclosures of h and of the t-derivatives of Φ−m, the kernel matrices, and the weights that are multiplied with them. Since all masks (|z| ≥ r_b, …) compare exact numbers, the case distinctions of the programs are those of exact arithmetic. The bins of |z| are found by exact comparison with the radii of the bins. Angles of polar cells are the exact multiples of π/(2n_θ), represented with an error bound for π.
2. *Mid-points.* For a cell, z denotes an exact complex double at distance < 10^{−12} from the mid-point at the mid-time (tested); the radius h and the shift contain an additional 10^{−10}. V, V', ∂_tV at z are computed from the series of A.1, n ≤ 14. Their remainders, < 10^{−11} for each part, are added to e.
3. *Free parameters.* The values v without their errors are used only where any number is admissible: the coefficients of G, g_n, h, c, the points z, the choice of ρ, and thresholds (radii at which a program changes from one valid estimate to another).
4. *Constants.* A decimal constant in these programs denotes the double nearest to it. The radii r_a, … of Section 5 are these doubles. Constants that stand for a proved bound are rounded to the safe side: 0.3713 > 4G/π² (F3), 5.7736 > 10/√3 (maximum of |step''|), 0.4599 < 0.46 (Lemma A.3), 1.01 ≥ (e^x−1)/x, 1.0000003 > e^{10^{−7}} (`Eup` replaces the difference d of the two exponents by max(d,10^{−7}), which divides the mean value by at most e^{10^{−7}}), 0.5 and 50 (exact).
5. *Decision.* A box is accepted only if less(LOSS, GAIN), resp. less(ℓ, 2B₁(m_0−m_{t₀})), and all side conditions hold in the same sense. By Lemma B.1 the inequalities then hold for the values of the formulas of Sections 3 and 5 in exact arithmetic, which are bounds for the quantities of the proof.

In the boxes looked at (first and last box of ten t-cells) the error bounds e of LOSS were below 1.3·10^{−7}, those of ℓ below 1.6·10^{−11}; this remark is not used. The ratios in 7.2 are ub(LOSS)/lb(GAIN), resp. ub(ℓ)/lb(…), so they include them.

(M1)-(M3) and the correctness of numpy, python-flint and the Python interpreter are assumptions about the machine. `verification/check_error_arithmetic.py` in the directory of the study tests all operations of `err.py` on random arguments against 200-bit ball arithmetic. It is a test and not part of the proof.
