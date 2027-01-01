# Energy and compactness bounds for the homogeneous frontier de Sitter potential

## Abstract

For the reference M-theory potential of De Luca, Silverstein and Torroba (DST), the energy of any positive local minimum is strictly less than 1/111 of the magnitude of the four-dimensional Casimir term. Guleryuz proved an upper bound of 1/48. We combine the scaling ray with anisotropic length and shear variations, use directional derivatives of the full winding sum, and certify a cubic inequality by exact rational arithmetic. For the discrete labels of Guleryuz we also extend the finiteness result to all nonnegative stationary points, irrespective of Hessian index and including the homogeneous wall amplitude. These results concern the leading homogeneous potential only.

## 1. Scope and prior results

[DST, (4.14)–(4.16)](https://arxiv.org/pdf/2612.30255v1) eliminate the continuous exact flux and give the reference energy. We use [Guleryuz, (2.1)–(2.5), (3.1), §3.2](https://arxiv.org/pdf/2612.43543v1) for the variables, label families and tilt convention. His §3.6, (3.9) and Appendix A.4 establish the energy bound for minima. His census stays at or below 1/167, so even the improved bound leaves a gap. His §3.4 proves finiteness for positive minima. The [companion proof, Steps 1–5](https://github.com/GuleryuzOmer/frontier-ds-four-questions/blob/1e8c0fbe7a8d34552859b857851cda6bbb8c7751/docs/finiteness.md) covers positive stationary points at zero wall amplitude with nonnegative second variation along (2.5). It already supplies the ray identities, the winding estimate, flux elimination, compactness strategy, analyticity argument and the wall instability for positive minima. We specify where the proofs change below. In particular the new compactness assertion includes the opposite sign of the ray curvature.

Use eleven-dimensional Planck units, \(q=(2\pi)^3\), twist four, seven positive lengths \(X,Y,U,H,F,W,Z\) with \(H=L_v\), three real shears \((x,y,w)=(d_x,d_y,d_w)\), and a real wall amplitude \(b\). A length change that multiplies a shear acts on it by the indicated positive factor, including when the shear is zero. Put \(v\) equal to a fixed positive multiple of the product of lengths. For fixed \(\omega,\chi>0\) (both one in the reference theory), define
\[
 \ell={8q\over UHFZ},\quad Q=\ell^2/4,\quad r={4F\over XY\ell},\quad
 p={2\omega q\over3ZX^2U^2 Q},\quad
 t=P b^2,\quad P={32\omega q\over ZX^2Y^2 Q}.
\]
\[
 B_1={qn_1\over XHWZ\ell},\quad B_2={qn_2\over YUWZ\ell},\quad
 K={16q\over XYFZ\ell},\quad B_3={K\over16}(G+16b^2).
\]
\[
 u_1=B_1-wx,\quad u_2=B_2+wy,\quad c=B_3-xy,\quad
 S_1=x^2+u_1^2,\quad S_2=y^2+u_2^2 .
\]
For \(\tau=5/6\) or \(-1/6\), sum over all \(j\in(\mathbb Z+1/2)^5\). With \(f_j=F(j_t-\tau j_s),\ l_j=Wj_s\),
\[
 R_j^2=U^2j_u^2+H^2j_v^2+Z^2j_z^2+(f_j+w l_j)^2+l_j^2,\quad
 D={128\kappa_{11}^2\Gamma(11/2)\over\pi^{11/2}}\sum_j R_j^{-11},
 \qquad d={\chi D\over Q}.
\]
The potential and the **positive magnitude** of its Casimir contribution are
\[
 V={M_4^2 Q\over v}h,\qquad
 h=(1-r)^2+w^2+p+t+S_1+S_2+c^2-d,\qquad
 \mathcal D={M_4^2Q\over v}d.
\]
All normalization constants are fixed and positive. We treat both the restriction \(b=0\) and the full potential. At positive lengths all derivatives used below may be taken termwise. In a sufficiently small complex neighbourhood the real part of the continued squared length is bounded below by a positive constant times \(|j|^2\), by positive definiteness at the centre. The resulting locally normally convergent series is analytic.

No assertion here concerns the multiplicity of representatives of one label, additional flat fields, KK modes, matching at localized sources, or corrections to the potential.

## 2. First derivatives

Along the ray with parameter \(\lambda=e^\alpha\), multiply \(X,Y\) by \(\lambda^{-5/6}\), the other five lengths by \(\lambda^{-1/3}\), and \(x,y\) by \(\lambda^{1/2}\). Keep \(w,b\) fixed. Dividing by the initial \(M_4^2Q/v\) gives
\[
 e^{6\alpha}[A+e^\alpha(S_1+S_2+t-d)+e^{2\alpha}c^2],\qquad A=(1-r)^2+w^2+p .
\]
At a stationary point, the value and first derivative give
\[
 A=c^2+7h,\qquad d=S_1+S_2+t+2c^2+6h. \tag{1}
\]
The \(x,y\) equations are \(x=wu_1+yc,\ y=-wu_2+xc\). Thus \(B_i u_i+B_3c=S_i+c^2\). The logarithmic \(X,Y\) equations give
\[
 r(1-r)=p+t+S_1+c^2+h/2=t+S_2+c^2+h/2,\qquad p=S_2-S_1>0. \tag{2}
\]
For the full potential either \(b=0\) or \(P+2Kc=0\), hence \(c=-\omega r\) in the latter case. For a positive stationary point with positive semidefinite Hessian one must have \(b=0\). Indeed, as in the companion proof, when \(b\ne0\) choose the smooth branch with \(b(\lambda)^2=(c/K)/\lambda-(c/K-b^2)\), using initial values on the right. Then \(\lambda(c-Kb^2+Kb(\lambda)^2)\) is constant and \(\lambda b(\lambda)^2\) affine. Only powers six and seven remain, with second derivative \(-42h<0\) at stationarity.

## 3. Bounds for the homogeneous potential

<a id="c1"></a>

### C1. Energy of positive minima

**Theorem.** At every positive local minimum of either potential in §1,
\[
 \boxed{0<V/\mathcal D<1/111}.
\]
This bound needs no integrality. It also holds for a positive stationary point with positive semidefinite Hessian in the relevant fields.

### 3.1 Directional derivatives of the windings

Now \(b=0\). Use
\[
 N=d/h,\quad z=c^2/h,\quad s=(S_1+S_2)/h,\quad k=p/h,\quad
 T=(N+k-5)/2,\quad L=z+7-k .
\]
Here \(N\) denotes the energy ratio inverse, unrelated to the fixed twist. Equations (1),(2) give
\[
 N=6+2z+s,\quad s\ge k>0,\qquad Th=r(1-r),\qquad Lh=(1-r)^2+w^2.
 \tag{3}
\]
In particular \(0<r<1,\ L>0\). Let \(m_i=-\partial_{\log i}\log D\), and \(m_{FW}=m_F+m_W\). The identities we need are
\[
 Nm_U=2N+4+2k,\quad Nm_H=2N+4-2k,\quad Nm_{FW}=4N-6 .
\]
For the first two, vary \(U,X\) together or \(H,Y\) together. In either case \(Q/v\) has weight \(-4\), \(p\) has weight \(-2\) or \(2\), and \(d\) has logarithmic derivative \(2-m_i\). For the last vary \(F,W\) together at speed one, \(Y\) at speed two and multiply \(y\) at speed minus two. The respective weights of \(Q/v,p,S_2,c^2\) are \(-6,2,-4,-4\), and the derivative of \(\log d\) is \(2-m_{FW}\). Substitution gives the result, consistent with Guleryuz (2.8).

For each winding \(2|(f_j+w l_j)l_j|\le(f_j+w l_j)^2+l_j^2\). Thus \(|\partial_w d|\le d m_{FW}/2\). At stationarity \(w=xu_1-yu_2+\partial_w d/2\). For each \(\epsilon=\pm1\) we have
\[
 {sh\over2}+{d m_{FW}\over4}-\epsilon w
 = {(x-\epsilon u_1)^2+(y+\epsilon u_2)^2\over2}
   +{1\over2}\left({d m_{FW}\over2}-\epsilon\partial_w d\right)\ge0 .
\]
Since \(d m_{FW}/4=h(4N-6)/4=h(N-3/2)\), this gives
\[
 |w|\le h M,\quad M=N-3/2+s/2,\qquad
 {r^2\over h}\le{T^2+M^2\over L}. \tag{4}
\]
Indeed \(Lr^2/h=T^2+r^2 w^2/h^2\le T^2+M^2\) since \(0<r<1\).

### 3.2 A coupled Hessian

In addition to \(\alpha\), use log parameters \(i,j\). Their speeds are
\[
\begin{array}{c|rrrrrrrrr}
 &X&Y&U&H&F&W&Z&x&y\\\hline
 i&-33/100&13/100&-3/20&-1/20&0&0&0&9/50&-9/50\\
 j&-1/2&-1/2&0&0&0&0&0&1/2&1/2
\end{array}
\]
All transformations commute and preserve \(w\). The speeds were chosen by exploring the ensuing inequalities. Only their stated rational values enter the proof. Set
\[
 g=14/25,\quad m=9/25,\quad Y_0=(4+k)/5,\quad X_0=2N/5+Y_0 .
\]
Write \(d_i\) for \(d\) evaluated along \(i\) alone. Then \(d_0/h=N,\ d'_0/h=Y_0\) since \(D\) has log derivative \(X_0/N=(3m_U+m_H)/20\) and \(1/Q\) has weight \(-2/5\). The exact potential divided by its initial value is
\[
 e^{6\alpha+4i/5+j}\left[
 {(1-re^j)^2+w^2\over h}+k e^{gi+j}
 +{e^{\alpha+j}\over2}\big((s-k)e^{mi}+(s+k)e^{-mi}\big)
 +ze^{2\alpha+2j}-e^\alpha d_i/h\right]. \tag{5}
\]
Here \(i,j\) are real, and \(h\) in denominators is initial. To control \(d''_0\), average with probabilities proportional to \(R_j^{-11}\), now using \(j\) only as a winding index. Write \(a_j,b_j\) for the squared \(U,H\) components divided by \(R_j^2\) and \(A_j=(3a_j+b_j)/20,\ E_j=(9a_j+b_j)/400\). Direct differentiation gives \(D''/D=143\langle A_j^2\rangle-22\langle E_j\rangle\) along \(i\). Since \(11\langle A_j\rangle=X_0/N\), nonnegative variance yields
\[
 {d''_0\over h}\ \ge\
 {Y_0^2\over N}+{2 X_0^2\over11N}
 -2\left({4N+8\over80}+{k\over25}\right). \tag{6}
\]
The last bracket is \(11N\langle E_j\rangle\). The difference between the left and right sides of (6) is exactly \(143N\operatorname{Var}(A_j)\). No truncation of the loop sum is involved.

Let \(H_{ab}\) denote second derivatives of (5) at the origin. Differentiation using (3) gives
\[
\begin{array}{ll}
 H_{\alpha\alpha}=2z-42,&H_{\alpha i}=-gk-28/5,\\
 H_{ii}=g^2k+m^2s-d''_0/h-16/25,&H_{\alpha j}=N+2z-12,\\
 H_{ij}=(k-4)/5,&H_{jj}=2(r^2/h+z-1).
\end{array}
\]
Thus \(z\ge21\), the original ray test. In the direction \(\partial_\alpha+\partial_i\) the diagonal entry is at most
\[
 B=2z-42-2(gk+28/5)+g^2k+m^2s
 +2\left({4N+8\over80}+{k\over25}\right)
 -{2\over11}\left({9X_0\over10}-{81N\over400}\right)
 -\left({Y_0\over10}-{N\over400}\right)-{16\over25},
\]
by (6) and the tangents \(x^2/N\ge2a x-a^2N\) at \(a=9/20,1/20\) respectively. Its mixed entry with \(j\) is \(C=N+2z-12+(k-4)/5\). Positive semidefiniteness implies \(B\ge0\). The determinant condition and (4) require
\[
 \mathcal P=C^2L-2B\left(T^2+M^2+(z-1)L\right)\le0 . \tag{7}
\]

To see the signs explicitly, write \(H_*=H_{\alpha\alpha}+2H_{\alpha i}+H_{ii}\). Then
\[
 -\mathcal P=L(H_* H_{jj}-C^2)+L(B-H_*)H_{jj}
             +2B(T^2+M^2-Lr^2/h).
\]
The three terms are nonnegative by the restricted Hessian determinant, \(B\ge H_*\ge0,\ H_{jj}\ge0\), and (4), respectively.

### 3.3 An exact cubic certificate

If \(N\le111\), write \(a=2(z-21)/63,\ b_1=k/63,\ c_1=(s-k)/63,\ e=(111-N)/63\). These numbers are nonnegative and sum to one. In the checker the four variables are named a,b,c,e. Homogenize every affine form in (7) by replacing each constant with that constant times the sum of the four variables. Thus \(z=21(a+b_1+c_1+e)+63a/2\), for example. This gives a homogeneous cubic.

The following short certificate proves strict positivity. In each word below, ab means substitute \(a\leftarrow a+b_1\), holding the other variables fixed, and likewise for other ordered pairs. Apply substitutions to the polynomial from left to right. The substitutions ab and ba cover the two halves of the nonnegative orthant, since a larger variable is the smaller plus a nonnegative difference. Each internal vertex has both children. The leaves are

    ab ab ab ac          ab ab ab ca bc        ab ab ab ca cb
    ab ab ba ac          ab ab ba ca
    ab ba ab ab ab       ab ba ab ab ba        ab ba ab ba
    ab ba ba             ba

All twenty monomial coefficients are strictly positive at every leaf. For a reproducible arithmetic check, evaluate the homogenized cubic \(P_*\) after substitution at the sums of coordinate vectors. For each unordered triple \(x,y,z\) of basis vectors, with repetitions, evaluate
\[
 P_*(x+y+z)-P_*(x+y)-P_*(x+z)-P_*(y+z)+P_*(x)+P_*(y)+P_*(z).
\]
This equals the coefficient times the product of multiplicity factorials. The smallest of the 200 results is \(7292114421/55000\). The self-contained rational checker in verification/cubic.py computes all of them, updating basis columns under substitution. Nonzero inputs remain nonzero in the selected cone. Hence \(\mathcal P>0\), contradicting (7). This proves C1.

<a id="c2"></a>

### C2. Compactness without a curvature assumption

**Theorem.** Fix the constants in §1. For either potential take the union over \(n_i\in(2/3)\mathbb Z,\ G\in\mathbb Z,\ |G|\ge2\) and both tilts. All stationary points with \(V\ge0\) lie in a common compact region of the specified fields with positive lengths. Only finitely many labels and energies occur. In particular, if any positive critical value exists, the set of such values has a positive minimum.

This superset includes (3.1) of Guleryuz after reduction to effective labels. His odd class has \(G=2,6\bmod 8\), and the even class has \(G=4\bmod 8\). The gap in \(G\) is an explicit hypothesis here. The proof does not transfer the companion's exclusion of \(G=0\) for minima to arbitrary saddles with artificial labels.

**Replacing the curvature input.** Set \(R=r(1-r)\). By (1),(2), \(0<R\le1/4,\ h\le2R,\ c^2\le R\) and \(A=c^2+7h\le14R\). Thus \(1/15<r<1,\ w^2\le7/2\), \(0\le S_1<S_2\le1/4\), and \(d\le12R\) since \(d\le2S_2+t+2c^2+6h\). The estimates \(p\le S_2\le d\) and \(B_i^2\le(1+w^2)S_i\) for \(i=1,2\) suffice. If \(n_2=0\), then \((1+w^2)y=xc\), giving \(S_2=x^2c^2/(1+w^2)\le S_1/4\), impossible.

At nonzero \(b\), cancellation inside \(G+16b^2\) must be controlled. Since \(P=2\omega r K\), even without using the sign of \(c\) one has \(K b^2=t/(2\omega r)\) bounded. Hence
\[
 {qr|G|\over4F^2Z}=|c+xy-Kb^2|
\]
is bounded for both potentials. This uses neither a sign symmetry of \(G\) at nonzero \(b\) nor the minimum condition.

**Counting and fluxes.** In the following inequalities implicit constants depend only on fixed parameters. Put \(\rho=\max(U,H,F,W,Z)\), \(\mathcal M=UHFWZ\). Uniform boundedness of \(w\) gives
\((f_j+w l_j)^2+l_j^2\gtrsim f_j^2+l_j^2\) by the inverse shear. The change to \(6j_t-5j_s\) or \(6j_t+j_s\), retaining \(j_s\), is injective and the new coordinate is half-odd-integral. All five coordinates therefore have absolute value at least \(1/2\). There are no windings below a constant times \(\rho\), and at most \(O(B^5/\mathcal M)\) with \(R_j\le B\), by counting half-integers in intervals of radii proportional to \(B\) over each length. Summing dyadic shells gives \(\mathcal M D\lesssim\rho^{-6}\).

As in Step 3 of the companion proof, the definitions imply
\[
 |n_2|=\sqrt{3/(2\omega q^5)}\,{FU^2Z^{3/2}\over r}\mathcal M Q\sqrt p\,|B_2|,
 \qquad
 |n_1n_2|={2FUHWZ^2\over q^3 r}\mathcal M Q\,|B_1B_2|.
\]
Using \(\sqrt p\,|B_2|, |B_1B_2|\lesssim d\) and \(Qd=\chi D\) gives
\[
 2/3\le |n_2|\lesssim FU^2Z^{3/2}\rho^{-6}\lesssim\rho^{-3/2},
 \quad |n_1 n_2|\lesssim1,\quad 2\le|G|\lesssim F^2Z.
\]
Thus \(\rho\) is bounded on both sides. All labels are bounded and discrete, and \(F,Z,U\) have positive lower bounds.

**The shrinking directions.** The logarithmic \(H\) equation minus the cancellation supplied by (2) gives
\[
 m_H d=4h+2d-2p=4S_1+4c^2+16h+2t .
\]
Indeed \(Q/v\) has weight \(-3\), \(r,B_2,B_3\) weight one, \(p,t\) weight two and \(B_1\) weight zero. Since \(p\le c^2+7h\), (1) yields \(d\le2S_1+3c^2+13h+t\). Consequently \(m_H\ge16/13>1\) even at \(h=0\).

For each choice of the other windings put \(\beta^2=R_j^2-H^2j_v^2\). Then \(\beta\ge U/2\) uniformly. As \(H\to0\), the ratio of minus the derivative with respect to log H of this partial sum to the partial sum is the quotient of midpoint sums at mesh \(H/\beta\) for \(11z^2(1+z^2)^{-13/2}\) and \((1+z^2)^{-11/2}\) on the real line. The integrals agree by integrating the derivative of \(z(1+z^2)^{-11/2}\). Both functions have integrable first derivatives, so the errors after multiplying by the mesh are at most that mesh times their total variations. The ratios tend uniformly to one. Their positive weighted average \(m_H\) cannot do so. Hence \(H\) is bounded below.

Now \(Q\) and \(D=Qd/\chi\) are bounded above. If \(W\) tends to zero, take \(j_s=1/2+6k\) and respectively \(j_t=1/2+5k\) or \(1/2-k\), with the three other indices fixed at \(1/2\). Then \(f_j\) stays bounded. There are order \(1/W\) distinct such loops with \(|l_j|\le1\), all of bounded length. This contradicts the upper bound on \(D\). Thus \(W\) is bounded below. Finally
\[
 XY={UHF^2 Z\over2qr},\quad p={\omega H^2 F^2Z\over24q X^2},\quad B_2={n_2 HF\over8YW}.
\]
The second and third identities bound \(X,Y\) below, the first bounds them above. The shears were bounded above in absolute value, and \(K=4qr/(F^2Z)\) bounds \(b^2\) through \(K b^2\). This proves the common compact enclosure.

For each label the nonnegative stationary set is closed inside the compact enclosure. By the real analytic gradient inequality of Łojasiewicz (e.g. [Feehan, Theorem 1](https://arxiv.org/abs/1708.09775)), near each stationary point the gradient norm dominates a positive constant times a positive power of the absolute energy difference from that point. Thus all stationary points in that neighbourhood have the same energy. A finite subcover and finitely many labels give finitely many energies. This permits continua at a fixed energy and makes no claim to enumerate critical points.

## 4. Interpretation

C1 reduces the analytic ceiling by \(1-48/111=21/37\approx56.8\%\). It does not establish that any branch attains the new ceiling or improve an observed energy. C2 prevents escape at fixed coefficients even through unstable nonnegative critical points, within this particular truncation and label set. It gives no uniform control as the coefficients vary to zero or infinity. Neither result decides whether corrections preserve a de Sitter vacuum.
