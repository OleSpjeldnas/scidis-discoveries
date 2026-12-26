# Addendum: conditions that the texts and programs use without stating them

This addendum belongs to `theorem.md`, `moderate/moderate_field.md` and `large/large_field.md`. It states and proves hypotheses that the programs use but neither test nor mention. It changes no program, constant, box or conclusion. L denotes `large/large_field.md`, M denotes `moderate/moderate_field.md`. The fixed plan of the large part is `plan()` in `large/run_large.py`.

## 1. Width of the t-cells (large part)

`grids.py` and `box_near.py` replace e^{s} − 1 by 1.01·s and e^{s} by 1 + 1.01·s for 0 ≤ s ≤ w, where w is the half-width of the t-cell. This is correct for 0 ≤ w ≤ 0.0198, because (e^{w} − 1)/w ≤ 1 + w/2 + w²/5 < 1.01 there.

In the plan, the cells of `box_near` have length at most 0.002, so w ≤ 0.00101. The cells of `box_direct` have length at most (100 + (34658 − 4950)/30)·10^{−5} < 0.0110 from t = 0.0495 on, and less than 0.0015 before, so w ≤ 0.0055. (The slack also covers the rounding of w.)

## 2. Grid cells that meet |z| ≥ r (large part, (3.2), 5.4 and the pair sums)

The functions `Fk` and `product_parts` in `grids.py`, and `block` and 5.4 in `box_near.py`, bound derivatives of F(z) = z^{−k−1} − g(z) (and of powers of 1/z) on a grid cell that meets |z| ≥ r. In the powers of 1/|z| they insert max(r_lo, 0.9 r), where r_lo is a lower bound of |z| on the cell. This needs:

**Lemma.** Let G be a grid used in the plan with one of these functions, and r the radius used with it. If r_hi ≥ r for a cell of G, then r_lo ≥ 0.9 r.

*Proof.* Let n be the parameter of the grid and δ = 1/(2n). By construction every step of the scaled nodes is at most δ, up to the rounding 2^{−40}. Let a = e^{t_mid}, b = e^{−t_mid}. Write R for |z| at the mid-point of the cell. The program sets r_lo = max(R − h, 0) and r_hi = R + h, with

h = ½ ((a δ₁)² + (b δ₂)²)^{1/2} (1 + 1.01 w) + 1.01 w R + 10^{−10} ≤ g + 1.01 w R, where g = ½ δ (a² + b²)^{1/2} (1 + 1.01 w) + 2·10^{−10};

here δ₁, δ₂ ≤ δ are the steps of the cell, and the second 10^{−10} covers all roundings. With x = 1.01 w, r_hi ≥ r gives R ≥ (r − g)/(1 + x). Hence, using (1 − x)/(1 + x) ≥ 1 − 2x,

r_lo ≥ (1 − x) R − g ≥ (r − g)(1 − x)/(1 + x) − g ≥ (1 − 2x) r − 2g.   (∗)

- *`box_near`*: r = r_B = 0.38, 0 ≤ t ≤ 0.0296, w ≤ 0.00101 and n ≥ 44 for all three grids (n = 200, 220 or 260; 44 or 50; 80, 90 or 110). Here a² + b² = 2 cosh 2t_mid ≤ 2.0036. So 2g ≤ (1/88)·1.4155·1.0011 + 4·10^{−10} < 0.0162 and 2x r < 0.0008. By (∗) r_lo ≥ 0.38 − 0.0170 = 0.363 > 0.342 = 0.9 r.
- *`box_direct`*: r = r₀ is 0.40, 0.38 or 0.35, 0 < t ≤ 0.34658, w ≤ 0.0055 and n ≥ 160. Here a² + b² ≤ 2 + 1/2 + 0.0001 < 2.5002. So 2g ≤ (1/320)·1.5813·1.0056 + 4·10^{−10} < 0.0050 and 2x ≤ 0.0112. By (∗) r_lo ≥ 0.9888 r − 0.0050 ≥ (0.9888 − 0.0050/0.35) r > 0.97 r. ∎

*Use.* For every t of the t-cell and every point z(t) of the grid cell, |z(t) − z_mid| ≤ h, where z_mid is the mid-point at the mid-time. So the whole segment from z_mid to z(t) lies in the disc |z − z_mid| ≤ h, hence in r_lo ≤ |z| ≤ r_hi. There |z|^{−j} ≤ max(r_lo, 0.9 r)^{−j}, because by the lemma the maximum is r_lo. This is what the mean value and Taylor bounds behind (3.2) need. The pole z = 0 is outside the disc.

*Numerical confirmation (not part of the proof).* The ratio r_lo/r was evaluated in double precision for every cell of the plan. Its smallest value is 0.9557 for `box_near` and 0.9755 for `box_direct` (rounded down), in agreement with (∗).

## 3. The truncation min((r₁/r_B)², 0.999) in Lemmas 5.1 and 5.4 of the large part

`box_near.py` computes τ = min((r₁/r_B)², 0.999), where r₁ is the outer radius of a polar cell. Truncation would make 1/(1 − τ) too small. The formulas with 1 − τ are used only for polar cells with inner radius below r_A = 0.2945. The radial width of a polar cell is 0.3955/252 < 0.0016, up to rounding, so (r₁/r_B)² < (0.2961/0.38)² < 0.61 and nothing is truncated.

## 4. `err.dot`

The error bound of `dot(m, x)` holds for a matrix m of finite nonnegative doubles with fewer than 10^7 columns and for exact x ≥ 0. The function tests x but not m. It is called four times, in three functions (twice in `S` of `box_direct.py`, once each in `PS` and `LinearBound` of `box_near.py`). In each of them m is a table of upper bounds (`ub`) of nonnegative quantities. It has at most a few thousand columns.

## 5. Trial functions of the moderate part

M says that the computation of the trial coefficients in double precision is not part of the proof. This is true for their values: any coefficients are admissible. Two exact properties of the coefficient matrices C are used, however.

- *Parity.* C_ij = 0 if i + j has the wrong parity, so that the function lies in the sector. The class `Trial` in `scalar.py` creates these entries as exact zeros and never changes them.
- *Class A or B⁻ (written B_ in M, item 6.1; needed only in Lemma 6.7, where g_c = 0 and the sector is even).* For the coefficient of h^i' g^j' this is C_ij = (−1)^{j'} (−1)^i C_ji. The sign (−1)^i comes from the factor i that the basis functions with odd first index carry. `Series` tests this identity by exact comparison and stops if it fails.

## 6. Other lower cut-offs in `box_near.py`

The program replaces some radii by a small positive number to avoid a division by zero. The result is an upper bound only where the radius is at least that number.

(a) *`maximum(1-(r/RO)**2, 1e-3)` in 5.7 (line 417).* Here r is the outer radius of a radial bin and r_o = 0.213. The value is used for polar cells with inner radius below r₁ = 0.12. A polar cell lies in its bin, and the bins have width 0.3955/84 < 0.0048. So r < 0.1248 and 1 − (r/r_o)² > 1 − 0.3434 > 0.65.

(b) *`maximum(s.rl, 1e-3)` (lines 104 and 416).* These are the cells of the coarse grid g. The bounds `eV`, `eW`, `absV` and the last factor of `ac` computed with it are used in three places only: in `block` for the rows with r_hi ≥ r_B (factor `out`), in `cells` for r_hi > r_B, and in `V2c` for r_hi > 0.12 (factor `beyond(R1)`). For r_hi ≥ r_B section 2 gives r_lo > 0.36. For r_hi > 0.12 the inequality (∗) with r = 0.12 gives r_lo ≥ 0.12 − 2·1.01·0.00101·0.12 − 0.0162 > 0.1035. Both exceed 10^{−3}. (The derivation of (∗) holds for every r > 0.) The values on the remaining cells are computed but multiplied by 0. The same holds for the cut-off 10^{−6} of `rl` in `block`: r_lo enters there only through max(r_lo, 0.9 r_B).

(c) *`r0s = maximum(r0, 1e-9)` in `radial`.* It changes only the first bin, where r₀ = 0. The quantities formed with it (`VV`, `W1`, `W2`, `e / r0s`) are used only on bins with r₁ > r_A (through `f`, or multiplied by η' = 0 otherwise) and, in 5.7, on bins with outer radius > 0.12 (`ringo`). These have r₀ > 0.115.

## 7. Other conditions in the large part

(a) *`abs2_parts` in `box_direct.py`* takes the grid point z as the exact mid-point of the cell and has no term for its displacement. It is called only by `LowerN0`, with `Grid(0., 0., 260)`. There t = 0 for the whole cell, a = b = 1, and the numbers ½ − mid are multiples of 2^{−41}, hence exact doubles. So z is the exact mid-point and the displacement is 0.

(b) *The strips in `tail_averages.py`.* The list `nod` of scaled coordinates ends at 0.196, and the loop does not test that the strip was followed far enough. It must end by one of its two `break`s: x₁ < W₀ (the rest is covered from the other side) or |z| < r_b = 0.37 on the whole cell. This is so. The strips have width at most (0.5 − 0.03)/94 = 0.005. In the last cell x₁ = 0.202. If W₀ > 0.202, the first `break` applies there at the latest. Otherwise both scaled coordinates are at most 0.207 in the last cell, and |z|² ≤ 0.207²(a² + b²) ≤ 0.0429·2.012 < 0.087 < 0.37² for 0 ≤ t ≤ 0.054, so the second `break` applies there at the latest.

(c) *Λ in `tail_near.py`.* The constants h_j and ĥ_n of Lemma 5.3 are evaluated with an upper bound Λ⁺ of Λ = Ba²/2 at B = 350. This is an upper bound because both functions of Λ increase. For Λ/(1 − e^{−Λd₁}) the sign of the derivative is that of 1 − (1 + Λd₁)e^{−Λd₁} > 0. For Λ/(1 − c/Λ − e^{−Λd}) with c = 2n + 1 ≤ 7 and a positive denominator it is that of 1 − 2c/Λ − (1 + Λd)e^{−Λd}. Here Λ ≥ 175, so 2c/Λ ≤ 0.08; d = 1 − 2r_b/b ≥ 1 − 0.74·e^{0.054} > 0.21, so Λd > 36 and the last term is < 10^{−13}. Hence the derivative is positive. (`box_near.py` uses the upper bound of Λ in the numerator and the lower bound in the denominator, which needs no monotonicity.)

(d) *Ranges of the input.* Some functions state or presuppose a range that they do not test. All calls respect it:
- `field` in `geom.py` and `fld` in `box_near.py` need |Im z| ≤ b/2 for the bound of the series remainder (A.1), and `fld`, `V1_coeff` need t ≤ 0.0551. They are called for points of the closed rectangle R_t (up to the radius of the balls, about 10^{−20}, which the factor 100 between the proved tail and the added radius covers) or with |z| ≤ 0.3955 < b/2. The largest t is 0.0296 in `box_near.py` and 0.054 in the tail programs.
- `Polar` uses Lemma A.3 for the terms k ≥ K + 1, which needs K ≥ 39, and radii below 0.4599. It is called with K = 80 and radius 0.3955, and with K = 40 and radius at most 0.36.
- In `layer` (5.8, `box_near.py`) the number `X(1.)` stands for the outer end of the last shell. It is only compared with r_B and with radii of bins, all below 1. The bound on |z| ≥ r_B is taken at the inner end of the shell. So nothing is assumed about the size of R_t.

(e) *The divisor 1 − 𝗌 in `tail_near.py` (line 168).* The bound d_v = (d₁ + d₂ + 𝗎 + 𝗌)/(1 − 𝗌), in the program `(d1v + d2 + uT + s) / (1 - s)`, holds for 𝗌 < 1. The program tests only d_v < 0.2, which a negative quotient would pass. In the plan 𝗌 < 1 holds: the ball arithmetic of the program itself gives 𝗌 ≤ 6.08·10^{−4} on each of the 27 t-cells (evaluated separately; `replay.py` does not print it). Independently of this, 𝗌 > 1 would not pass unnoticed in exact arithmetic: all terms of the numerator are ≥ 0, so the quotient would be ≤ −𝗌/(𝗌 − 1) < −1, and then 1 − d_v² < 0 has no real square root in ĥ_n (line 188), where the program stops with "non-finite ball".
