# Four equal shells suffice for generic cryo-EM identifiability

## Abstract

Uniformly rotated projections mix angular degrees. We show that the first three population moments nevertheless identify a generic real volume up to a global orthogonal transformation with just four labelled radial shells shared by every degree. An explicit three-shell rank witness and a fourth-shell argument establish the result. The proof is nonconstructive.

## 1. Problem, Prior Work, and Contribution

Balanov et al. establish generic recovery in their spherical-shell model under the decay-by-three assumption (Theorem 3.2 and Assumption 3.1). Their equal-shell experiments and discussion in Sections 4 and 5 motivate asking whether this condition is necessary for identification. We prove a uniform sufficient shell count in the equal-shell setting.

## 2. Setup, Definitions, and Assumptions


Fix $L \ge 2$ and $K \ge 1$. Let $V_\ell(\mathbb{R}) := \mathbb{R}^{2\ell+1}$, $V_L(\mathbb{R}) := \bigoplus_{\ell=0}^{L} V_\ell(\mathbb{R})$, and
$$V_{L,K}(\mathbb{R}) := V_L(\mathbb{R})^{\oplus K} \cong \bigoplus_{\ell=0}^{L} \mathbb{R}^{(2\ell+1) \times K}.$$
Its complexification is $V_{L,K}(\mathbb{C}) = V_L(\mathbb{C})^{\oplus K} \cong \bigoplus_{\ell=0}^{L} \mathbb{C}^{(2\ell+1) \times K}$, where $V_L(\mathbb{C}) = \bigoplus_{\ell=0}^{L} V_\ell(\mathbb{C})$ and $V_\ell(\mathbb{C}) = \mathbb{C}^{2\ell+1}$. For $A = (A_0, \dots, A_L) \in V_{L,K}(\mathbb{C})$, let $A_\ell[s] \in \mathbb{C}^{2\ell+1}$ denote the $s$-th column of $A_\ell$ ($1 \le s \le K$).

Following Balanov et al. (eqs. 2.9–2.10), let $U_\ell \in \mathrm{U}(2\ell+1)$ be the fixed unitary change-of-basis matrix from the real-adapted spherical harmonics $\{H_{\ell,m}\}_{m=-\ell}^{\ell}$ to the standard complex spherical harmonics $\{Y_\ell^m\}_{m=-\ell}^{\ell}$, and define the complex harmonic coordinates
$$a_\ell[s] = (a_{\ell,-\ell,s}, \dots, a_{\ell,\ell,s})^\top := U_\ell A_\ell[s] \in \mathbb{C}^{2\ell+1}.$$
Explicitly, from Balanov et al., eq. (2.9):
$$a_{\ell,0,s} = i^\ell A_{\ell,0,s}, \qquad a_{\ell,m,s} = \frac{1}{\sqrt{2}}\big(A_{\ell,m,s} + i A_{\ell,-m,s}\big), \qquad a_{\ell,-m,s} = \frac{(-1)^{\ell+m}}{\sqrt{2}}\big(A_{\ell,m,s} - i A_{\ell,-m,s}\big) \quad (m > 0).$$
A direct calculation shows that for any two vectors $u, v \in \mathbb{C}^{2\ell+1}$, the $\mathrm{SO}(3, \mathbb{C})$-invariant symmetric non-degenerate bilinear form on $V_\ell(\mathbb{C})$ in complex coordinates,
$$\langle a, b \rangle_\ell := \sum_{m=-\ell}^{\ell} (-1)^m a_m b_{-m},$$
satisfies
$$\langle U_\ell u, U_\ell v \rangle_\ell = (-1)^\ell u^\top v \qquad \forall u, v \in \mathbb{C}^{2\ell+1}. \tag{1.1}$$
Indeed, for $m = 0$, $(-1)^0 (i^\ell u_0)(i^\ell v_0) = (-1)^\ell u_0 v_0$; for $m > 0$,
$$(-1)^m \frac{(-1)^{\ell+m}}{2}\big[(u_m + i u_{-m})(v_m - i v_{-m}) + (u_m - i u_{-m})(v_m + i v_{-m})\big] = (-1)^\ell (u_m v_m + u_{-m} v_{-m}).$$

### Action of $\mathrm{O}(3, \mathbb{C})$
The group $\mathrm{SO}(3)$ acts on $V_\ell(\mathbb{C})$ via the Wigner $D$-matrices $D^\ell(R)$, and on real coordinates via $\rho_\ell(R) = U_\ell^{-1} D^\ell(R) U_\ell \in \mathrm{SO}(2\ell+1, \mathbb{R})$. This algebraic representation extends holomorphically to $\mathrm{SO}(3, \mathbb{C})$. The central inversion $-I_3 \in \mathrm{O}(3, \mathbb{C})$ acts on $H_{\ell,m}(\omega)$ by $H_{\ell,m}(-\omega) = (-1)^\ell H_{\ell,m}(\omega)$, hence by $\rho_\ell(-I_3) = (-1)^\ell I_{2\ell+1}$ on $V_\ell(\mathbb{C})$. Since $\mathrm{O}(3, \mathbb{C}) = \mathrm{SO}(3, \mathbb{C}) \times \{\pm I_3\}$, this defines an algebraic representation $\rho = \bigoplus_{\ell=0}^{L} \rho_\ell$ of $\mathrm{O}(3, \mathbb{C})$ on $V_L(\mathbb{C})$ (acting diagonally on $V_L(\mathbb{C})^{\oplus K}$), whose restriction to $\ell = 1$ in real coordinates can be put in Cartesian coordinates by a fixed orthogonal change of basis, after which it is the standard faithful representation $\rho_1(g) = g$ ($g \in \mathrm{O}(3, \mathbb{C})$).

### Observable Projected Moments
For $\ell \ge |k|$ with $\ell \equiv k \pmod 2$, let $Y_{\mathrm{eq}}(\ell, k) := N_{\ell k} P_\ell^k(0)$, where $P_\ell^k$ is the associated Legendre function with Condon–Shortley phase. Explicitly, for $k \ge 0$ and $\ell - k = 2r \ge 0$,
$$Y_{\mathrm{eq}}(\ell, k) = (-1)^{(\ell+k)/2} \sqrt{\frac{2\ell+1}{4\pi}\, (\ell-k)!(\ell+k)!}\; \frac{1}{2^\ell \big(\frac{\ell-k}{2}\big)! \big(\frac{\ell+k}{2}\big)!} \neq 0, \tag{1.2}$$
and $Y_{\mathrm{eq}}(\ell, -k) = (-1)^k Y_{\mathrm{eq}}(\ell, k)$. By Balanov et al., Section 2.3 (equations (2.14) and (2.18)–(2.32)), the first three projected moments in the equal-shell model ($S_\ell = K$ for all $0 \le \ell \le L$) are polynomial maps on $V_{L,K}(\mathbb{C})$ completely determined by the tensors:

1. **First projected moment ($PM_1$):**
   $$\mathcal{P}_1(s) = Y_{\mathrm{eq}}(0, 0)\, a_{0,0,s} = \frac{1}{\sqrt{4\pi}}\, A_{0,0,s}, \qquad 1 \le s \le K. \tag{1.3}$$
2. **Second projected moment ($PM_2$):** For $|k| \le L$ and $1 \le s_1, s_2 \le K$,
   $$\mathcal{P}_2(k, s_1, -k, s_2) = \sum_{\substack{\ell \ge |k|,\; \ell \equiv k \pmod 2 \\ \ell \le L}} \frac{Y_{\mathrm{eq}}(\ell, k)^2}{2\ell+1} \langle a_\ell[s_1], a_\ell[s_2] \rangle_\ell. \tag{1.4}$$
   (Here $(-1)^k Y_{\mathrm{eq}}(\ell, k) Y_{\mathrm{eq}}(\ell, -k) = Y_{\mathrm{eq}}(\ell, k)^2$.)
3. **Third projected moment ($PM_3$):** For $k_1 + k_2 + k_3 = 0$, $|k_i| \le L$, and $1 \le s_1, s_2, s_3 \le K$,
   $$\mathcal{P}_3(k_1, s_1, k_2, s_2, k_3, s_3) = \sum_{\substack{\ell_i \ge |k_i|,\; \ell_i \equiv k_i \pmod 2 \\ \ell_i \le L,\; \Delta(\ell_1,\ell_2,\ell_3)}} c_{\ell_1,k_1,\ell_2,k_2,\ell_3,k_3}\, J_3(\ell_1, s_1, \ell_2, s_2, \ell_3, s_3), \tag{1.5}$$
   where $\Delta(\ell_1, \ell_2, \ell_3)$ denotes the triangle condition $|\ell_2 - \ell_3| \le \ell_1 \le \ell_2 + \ell_3$,
   $$c_{\ell_1,k_1,\ell_2,k_2,\ell_3,k_3} := \begin{pmatrix} \ell_1 & \ell_2 & \ell_3 \\ k_1 & k_2 & k_3 \end{pmatrix} Y_{\mathrm{eq}}(\ell_1, k_1)\, Y_{\mathrm{eq}}(\ell_2, k_2)\, Y_{\mathrm{eq}}(\ell_3, k_3), \tag{1.6}$$
   and
   $$J_3(\ell_1, s_1, \ell_2, s_2, \ell_3, s_3) := \sum_{\substack{m_1+m_2+m_3=0 \\ |m_i| \le \ell_i}} \begin{pmatrix} \ell_1 & \ell_2 & \ell_3 \\ m_1 & m_2 & m_3 \end{pmatrix} a_{\ell_1, m_1, s_1}\, a_{\ell_2, m_2, s_2}\, a_{\ell_3, m_3, s_3}. \tag{1.7}$$
   (Note that eqs. (1.5)–(1.7) match Balanov et al. equations (2.24)–(2.32) in equivalent coordinates via the standard relation $\begin{pmatrix} \ell_1 & \ell_2 & \ell_3 \\ m_1 & m_2 & m_3 \end{pmatrix} = \frac{(-1)^{\ell_2 - \ell_3 - m_1}}{\sqrt{2\ell_1+1}} \langle \ell_2 m_2\,\ell_3 m_3 \mid \ell_1(-m_1)\rangle$; the phase $(-1)^{\ell_2-\ell_3}$ squares to $+1$ in the product of the two $3j$ symbols.)

Let $\Phi_K : V_L(\mathbb{C})^{\oplus K} \to W_{L,K}(\mathbb{C})$ denote the polynomial map $A \mapsto (\mathcal{P}_1(A), \mathcal{P}_2(A), \mathcal{P}_3(A))$. Because $k_1 + k_2 + k_3 = 0$ forces $\ell_1 + \ell_2 + \ell_3 \equiv 0 \pmod 2$ for every term in (1.5), $\Phi_K$ is invariant under $\mathrm{O}(3, \mathbb{C})$ (including $-I_3$). Moreover, because the radial shell index $s \in \{1, \dots, K\}$ enters $\mathcal{P}_1, \mathcal{P}_2, \mathcal{P}_3$ purely multilinearly, $\Phi_K$ is **$\mathrm{GL}(K, \mathbb{C})$-equivariant** on the shell index: for any matrix $M \in \mathbb{C}^{K \times K'}$,
$$\Phi_{K'}(A \cdot M) = \big(\mathcal{P}_1(A) M,\; (M^\top \otimes M^\top)\mathcal{P}_2(A),\; (M^\top \otimes M^\top \otimes M^\top)\mathcal{P}_3(A)\big), \tag{1.8}$$
where $(A \cdot M)_\ell := A_\ell M$ for every $0 \le \ell \le L$. In particular, if $\Phi_K(A) = \Phi_K(\tilde{A})$, then $\Phi_{K'}(A \cdot M) = \Phi_{K'}(\tilde{A} \cdot M)$ for every $M \in \mathbb{C}^{K \times K'}$.

**Lemma 1 (Exact $PM_2$ Gram-matrix extraction over $\mathbb{C}$).**
For any $L \ge 0$, $K \ge 1$, and $A, \tilde{A} \in V_{L,K}(\mathbb{C})$, the equality $\mathcal{P}_2(A) = \mathcal{P}_2(\tilde{A})$ holds if and only if
$$A_\ell^\top A_\ell = \tilde{A}_\ell^\top \tilde{A}_\ell \qquad \text{for every } \ell = 0, 1, \dots, L.$$

*Proof.* For fixed $(s_1, s_2)$, consider the linear map from $\big(\langle a_\ell[s_1], a_\ell[s_2] \rangle_\ell\big)_{\ell=0}^{L}$ to $\big(\mathcal{P}_2(k, s_1, -k, s_2)\big)_{k=0}^{L}$ given by (1.4). This map is upper-triangular in $(\ell, k)$ with diagonal entries $\frac{Y_{\mathrm{eq}}(k, k)^2}{2k+1}$. By (1.2), $Y_{\mathrm{eq}}(k, k)^2 = \frac{(2k+1)(2k)!}{4\pi \cdot 4^k (k!)^2} > 0$ for every $k \ge 0$. Hence the linear map is invertible, so $\mathcal{P}_2(A) = \mathcal{P}_2(\tilde{A})$ holds if and only if $\langle a_\ell[s_1], a_\ell[s_2] \rangle_\ell = \langle \tilde{a}_\ell[s_1], \tilde{a}_\ell[s_2] \rangle_\ell$ for all $0 \le \ell \le L$ and $1 \le s_1, s_2 \le K$. By (1.1), this is equivalent to $A_\ell^\top A_\ell = \tilde{A}_\ell^\top \tilde{A}_\ell$ for all $0 \le \ell \le L$. $\square$

---


## 3. Main Results

<a id="t1"></a>

**Theorem 1.** For every harmonic bandlimit L ≥ 2 and every common radial shell count K ≥ 4, the first three projected population moments under uniform viewing rotations determine a real spherical-shell volume outside a proper real-algebraic subset up to a single global O(3) transformation, even among nongeneric competitors.

<a id="c1"></a>

**Finite certificate.** The explicit three-shell Jacobian has nullity three at each of two rational scaling parameters for bandlimits 2 through 5.

## 4. Method, Construction, and Evidence

### 2. Uniform Local Identifiability for $K_1 = 3$ Shells (All $L \ge 2$)

We first recall the elementary single-term Racah identity for maximal-degree Wigner $3j$ symbols.

**Lemma 2a (Strict non-vanishing of maximal-degree Wigner $3j$ symbols).**
For any integers $\ell_1, \ell_2 \ge 0$ and any integers $m_1, m_2$ with $|m_1| \le \ell_1$ and $|m_2| \le \ell_2$, set $\ell_3 := \ell_1 + \ell_2$ and $m_3 := -(m_1 + m_2)$. Then
$$\begin{pmatrix} \ell_1 & \ell_2 & \ell_1 + \ell_2 \\ m_1 & m_2 & -(m_1 + m_2) \end{pmatrix} = (-1)^{\ell_1 - \ell_2 + m_1 + m_2} \sqrt{\frac{(2\ell_1)!(2\ell_2)!}{(2\ell_1 + 2\ell_2 + 1)!} \cdot \frac{(\ell_1 + \ell_2 + m_1 + m_2)!(\ell_1 + \ell_2 - m_1 - m_2)!}{(\ell_1 + m_1)!(\ell_1 - m_1)!(\ell_2 + m_2)!(\ell_2 - m_2)!}} \neq 0.$$
Consequently, for all integers $\ell_1, \ell_2 \ge 0$ with $\ell_1 + \ell_2 \le L$, the extremal projection prefactor satisfies
$$c_{\ell_1, \ell_1, \ell_2, \ell_2, \ell_1 + \ell_2, -(\ell_1 + \ell_2)} \neq 0.$$

*Proof.* In the Racah formula for $\begin{pmatrix} \ell_1 & \ell_2 & \ell_3 \\ m_1 & m_2 & m_3 \end{pmatrix}$, the summation index $t$ ranges over $\max(0, \ell_2 - \ell_3 - m_1, \ell_1 - \ell_3 + m_2) \le t \le \min(\ell_1 + \ell_2 - \ell_3, \ell_1 - m_1, \ell_2 + m_2)$. When $\ell_3 = \ell_1 + \ell_2$, we have $\ell_1 + \ell_2 - \ell_3 = 0$, $\ell_2 - \ell_3 - m_1 = -(\ell_1 + m_1) \le 0$, $\ell_1 - \ell_3 + m_2 = -(\ell_2 - m_2) \le 0$, $\ell_1 - m_1 \ge 0$, and $\ell_2 + m_2 \ge 0$. Thus $t = 0$ is the unique term in the sum, yielding the stated closed-form ratio of strictly positive factorials. Taking $m_1 = \ell_1$ and $m_2 = \ell_2$ gives $\begin{pmatrix} \ell_1 & \ell_2 & \ell_1 + \ell_2 \\ \ell_1 & \ell_2 & -(\ell_1 + \ell_2) \end{pmatrix} \neq 0$, and (1.2) gives $Y_{\mathrm{eq}}(\ell_1, \ell_1), Y_{\mathrm{eq}}(\ell_2, \ell_2), Y_{\mathrm{eq}}(\ell_1+\ell_2, -(\ell_1+\ell_2)) \neq 0$, so $c_{\ell_1, \ell_1, \ell_2, \ell_2, \ell_1+\ell_2, -(\ell_1+\ell_2)} \neq 0$. $\square$

**Lemma 2 (Uniform local identifiability for $K_1 = 3$ shells).**
For every bandlimit $L \ge 2$, the complexified projected-moment map $\Phi_3 : V_L(\mathbb{C})^{\oplus 3} \to W_{L,3}(\mathbb{C})$ has generic Jacobian rank
$$\max_{X \in V_L(\mathbb{C})^{\oplus 3}} \mathrm{rank}\big(d\Phi_3|_X\big) = \dim V_L(\mathbb{C})^{\oplus 3} - 3.$$
Equivalently, the ramification locus
$$R_3 := \big\{ X \in V_L(\mathbb{C})^{\oplus 3} : \mathrm{rank}(d\Phi_3|_X) < \dim V_L(\mathbb{C})^{\oplus 3} - 3 \big\}$$
is a proper closed algebraic subset of $V_L(\mathbb{C})^{\oplus 3}$.

*Proof.* Work in complex spherical-harmonic coordinates $a = (a_{\ell, m, s})$ on $V_L(\mathbb{C})^{\oplus 3}$ (a fixed linear isomorphism $U = \bigoplus_\ell U_\ell$ from $A$). Define the explicit base point $B = (b_{\ell, m, s}) \in V_L(\mathbb{C})^{\oplus 3}$ by:
- $b_{0, 0, s} = 0$ for $s \in \{1, 2, 3\}$;
- For every $1 \le \ell \le L$:
  $$b_{\ell, m, 1} = \delta_{m, +\ell}, \qquad b_{\ell, m, 2} = \delta_{m, -\ell}, \qquad b_{\ell, m, 3} = \delta_{m, 0}. \tag{2.1}$$

For a scalar parameter $t \in \mathbb{C} \setminus \{0\}$, define the 1-parameter family $A^*(t) \in V_L(\mathbb{C})^{\oplus 3}$ by scaling degree $\ell$ by $t^\ell$:
$$A^*(t)_\ell := t^\ell B_\ell \qquad (0 \le \ell \le L). \tag{2.2}$$
Let $D(t)$ be the invertible diagonal endomorphism of $V_L(\mathbb{C})^{\oplus 3}$ acting as multiplication by $t^\ell$ on degree $\ell$. Since $D(t)$ is invertible for $t \neq 0$, $\mathrm{rank}(d\Phi_3|_{A^*(t)}) = \mathrm{rank}(d\Phi_3|_{A^*(t)} \cdot D(t))$.

Now form a row-rescaled submatrix $J(t)$ of $d\Phi_3|_{A^*(t)} \cdot D(t)$ consisting of the following rows (applied to a tangent vector $\delta B = (\delta b_{\ell, m, s}) \in V_L(\mathbb{C})^{\oplus 3}$, corresponding to $\delta A = D(t) \delta B$):
1. The $PM_1$ rows: $\delta b_{0, 0, s}$ ($s \in \{1, 2, 3\}$), independent of $t$.
2. The $PM_2$ Gram-matrix rows for $\ell = 1$ (extracted linearly from $\mathcal{P}_2$ by Lemma 1), divided by $t^2$:
   $$dG_1|_{B_1}(\delta B_1)_{s_1, s_2} = \langle \delta b_1[s_1], b_1[s_2] \rangle_1 + \langle b_1[s_1], \delta b_1[s_2] \rangle_1 \qquad (1 \le s_1 \le s_2 \le 3),$$
   which is independent of $t$.
3. For every pair of integers $(\ell_1, \ell_2)$ with $\ell_1 \ge 1$, $\ell_2 \ge 1$, $\ell_1 + \ell_2 \le L$, and every $(s_1, s_2, s_3) \in \{1, 2, 3\}^3$, take the $\mathcal{P}_3(k_1, s_1, k_2, s_2, k_3, s_3)$ row at $(k_1, k_2, k_3) = (\ell_1, \ell_2, -(\ell_1 + \ell_2))$, divided by $t^{2(\ell_1 + \ell_2)}$.

Consider any contributing degree triple $(\ell_1', \ell_2', \ell_3')$ in (1.5) for $(k_1, k_2, k_3) = (\ell_1, \ell_2, -(\ell_1 + \ell_2))$. We have $\ell_1' \ge \ell_1$, $\ell_2' \ge \ell_2$, and $\ell_3' \ge \ell_1 + \ell_2$, with matching parities. In $d\mathcal{P}_3|_{A^*(t)} \cdot D(t)$, the term corresponding to $(\ell_1', \ell_2', \ell_3')$ carries the exact power $t^{\ell_1' + \ell_2' + \ell_3'}$. Since
$$\ell_1' + \ell_2' + \ell_3' \ge \ell_1 + \ell_2 + (\ell_1 + \ell_2) = 2(\ell_1 + \ell_2),$$
with equality **if and only if** $(\ell_1', \ell_2', \ell_3') = (\ell_1, \ell_2, \ell_1 + \ell_2)$ (otherwise the exponent is at least $2(\ell_1 + \ell_2) + 2$), dividing this row by $t^{2(\ell_1 + \ell_2)}$ produces a polynomial in $t$ whose constant term at $t = 0$ is **precisely**:
$$c_{\ell_1, \ell_1, \ell_2, \ell_2, \ell_1 + \ell_2, -(\ell_1 + \ell_2)} \cdot dJ_3(\ell_1, s_1, \ell_2, s_2, \ell_1 + \ell_2, s_3)\big|_B(\delta B). \tag{2.3}$$

Let $J_0 := \lim_{t \to 0} J(t)$. We claim that $\dim \ker(J_0) \le 3$. Let $\delta B \in \ker(J_0)$:

- **Degree $\ell = 0$:** From the $PM_1$ rows, $\delta b_{0, 0, s} = 0$ for all $s \in \{1, 2, 3\}$.
- **Degree $\ell = 1$:** In complex coordinates, the bilinear form $\langle u, v \rangle_1 = u^\top M_1 v$ has symmetric invertible matrix $M_1$ with $(M_1)_{m, -m} = (-1)^m$. At $B_1$, the Gram matrix $G_1(B_1) = B_1^\top M_1 B_1$ is
  $$G_1(B_1) = \begin{pmatrix} 0 & -1 & 0 \\ -1 & 0 & 0 \\ 0 & 0 & 1 \end{pmatrix}, \qquad \det G_1(B_1) = -1 \neq 0.$$
  Hence $B_1 \in \mathrm{GL}(3, \mathbb{C})$. The $PM_2$ condition $B_1^\top M_1 \delta B_1 + (\delta B_1)^\top M_1 B_1 = 0$ is equivalent to $M_1 X + X^\top M_1 = 0$ for $X := (\delta B_1) B_1^{-1}$, i.e., $\delta B_1$ lies in the 3-dimensional Lie algebra orbit $\mathfrak{so}(V_1(\mathbb{C}), M_1) \cdot B_1$.
- **Nullity of the projection $\delta B \mapsto \delta B_1$ on $\ker(J_0)$:** Suppose $\delta B \in \ker(J_0)$ satisfies $\delta B_1 = 0$. We prove by strong induction on $\ell = 2, 3, \dots, L$ that $\delta B_\ell = 0$. Fix $\ell \in \{2, \dots, L\}$ and assume $\delta B_{\ell'} = 0$ for all $0 \le \ell' < \ell$. For any $\ell_1, \ell_2 \ge 1$ with $\ell_1 + \ell_2 = \ell$ and any $s_1, s_2, s_3 \in \{1, 2, 3\}$, since $\delta B_{\ell_1} = 0$, $\delta B_{\ell_2} = 0$, and $c_{\ell_1, \ell_1, \ell_2, \ell_2, \ell, -\ell} \neq 0$ (Lemma 2a), equation (2.3) reduces to
  $$\sum_{m_1 + m_2 + m_3 = 0} \begin{pmatrix} \ell_1 & \ell_2 & \ell \\ m_1 & m_2 & m_3 \end{pmatrix} b_{\ell_1, m_1, s_1}\, b_{\ell_2, m_2, s_2}\, \delta b_{\ell, m_3, s_3} = 0.$$
  Because each column $b_{\ell_i, \cdot, s_i}$ of (2.1) is supported on a **single** weight $m_i^*(\ell_i, s_i)$ (namely $+\ell_i$ for $s_i = 1$, $-\ell_i$ for $s_i = 2$, and $0$ for $s_i = 3$), this sum collapses to a **single term**:
  $$\begin{pmatrix} \ell_1 & \ell_2 & \ell \\ m_1^*(\ell_1, s_1) & m_2^*(\ell_2, s_2) & -m_1^*(\ell_1, s_1) - m_2^*(\ell_2, s_2) \end{pmatrix} \delta b_{\ell, -m_1^*(\ell_1, s_1) - m_2^*(\ell_2, s_2), s_3} = 0. \tag{2.4}$$
  By Lemma 2a, the Wigner $3j$ coefficient in (2.4) is strictly nonzero for every choice of $(\ell_1, \ell_2, s_1, s_2)$. We now cover every $m \in \{-\ell, \dots, +\ell\}$ and every $s_3 \in \{1, 2, 3\}$:
  - $m = -\ell$: take $(\ell_1, \ell_2) = (1, \ell-1)$ and $(s_1, s_2) = (1, 1)$, giving $m_1^* + m_2^* = +\ell$, hence $\delta b_{\ell, -\ell, s_3} = 0$.
  - $m = +\ell$: take $(\ell_1, \ell_2) = (1, \ell-1)$ and $(s_1, s_2) = (2, 2)$, giving $m_1^* + m_2^* = -\ell$, hence $\delta b_{\ell, +\ell, s_3} = 0$.
  - $m = -r$ ($1 \le r \le \ell - 1$): take $(\ell_1, \ell_2) = (r, \ell - r)$ and $(s_1, s_2) = (1, 3)$, giving $m_1^* + m_2^* = +r$, hence $\delta b_{\ell, -r, s_3} = 0$.
  - $m = +r$ ($1 \le r \le \ell - 1$): take $(\ell_1, \ell_2) = (r, \ell - r)$ and $(s_1, s_2) = (2, 3)$, giving $m_1^* + m_2^* = -r$, hence $\delta b_{\ell, +r, s_3} = 0$.
  - $m = 0$: take $(\ell_1, \ell_2) = (1, \ell - 1)$ and $(s_1, s_2) = (3, 3)$, giving $m_1^* + m_2^* = 0$, hence $\delta b_{\ell, 0, s_3} = 0$.

  Thus $\delta B_\ell = 0$, completing the induction.

By rank-nullity applied to the map $\delta B \mapsto \delta B_1$ from $\ker(J_0)$ into $\mathfrak{so}(V_1(\mathbb{C}), M_1) \cdot B_1$, we obtain $\dim \ker(J_0) \le 3$, so $\mathrm{rank}(J_0) \ge N - 3$ where $N := \dim V_L(\mathbb{C})^{\oplus 3}$. Hence $J_0$ has an $(N - 3) \times (N - 3)$ minor $\Delta_0 \neq 0$. The corresponding $(N - 3) \times (N - 3)$ minor of $J(t)$ is a polynomial in $t$ with constant term $\Delta_0 \neq 0$, hence is nonzero for all sufficiently small $t \neq 0$. On the other hand, for every $t \neq 0$, $\Phi_3$ is $\mathrm{O}(3, \mathbb{C})$-invariant and $A^*(t)_1 = t B_1$ is invertible, so the tangent space $T_{A^*(t)}(\mathrm{O}(3, \mathbb{C}) \cdot A^*(t)) \subseteq \ker(d\Phi_3|_{A^*(t)})$ has dimension $3$. Therefore $\mathrm{rank}(d\Phi_3|_{A^*(t)}) = N - 3$ for all sufficiently small $t \neq 0$, proving that $R_3$ is a proper closed algebraic subset of $V_L(\mathbb{C})^{\oplus 3}$. $\square$

---

### 3. Linear Automorphism Group of $(PM_1, PM_2, PM_3)$

**Lemma 3 (Linear symmetries of $\Phi_3$ are $\mathrm{O}(3, \mathbb{C})$).**
Let $L \ge 2$ and let $T \in \mathrm{End}(V_L(\mathbb{C}))$ be a linear map such that
$$\Phi_3(T x_1, T x_2, T x_3) = \Phi_3(x_1, x_2, x_3) \qquad \text{for all } (x_1, x_2, x_3) \in V_L(\mathbb{C})^{\oplus 3}.$$
Then there exists $g \in \mathrm{O}(3, \mathbb{C})$ such that $T = \bigoplus_{\ell=0}^{L} \rho_\ell(g)$.

*Proof.* Let $\Pi_\ell : V_L(\mathbb{C}) \to V_\ell(\mathbb{C})$ denote projection onto harmonic degree $\ell$, and write $b_\ell(u, v) := u^\top v$ for the standard non-degenerate symmetric bilinear form on $V_\ell(\mathbb{C})$ (in real-adapted coordinates $A_\ell$).

**Step 1 ($T$ is block-diagonal orthogonal).** By Lemma 1, $\mathcal{P}_2(T x_1, T x_2) = \mathcal{P}_2(x_1, x_2)$ implies
$$b_\ell(\Pi_\ell(T x_1), \Pi_\ell(T x_2)) = b_\ell(\Pi_\ell(x_1), \Pi_\ell(x_2)) \qquad \forall x_1, x_2 \in V_L(\mathbb{C}),\; 0 \le \ell \le L. \tag{3.1}$$
Restricting (3.1) to $x_1, x_2 \in V_\ell(\mathbb{C})$ shows that $O_\ell := \Pi_\ell \circ T|_{V_\ell(\mathbb{C})} \in \mathrm{End}(V_\ell(\mathbb{C}))$ preserves the non-degenerate bilinear form $b_\ell$, so $O_\ell \in \mathrm{O}(2\ell+1, \mathbb{C})$ is invertible (and surjective onto $V_\ell(\mathbb{C})$). Now fix $\ell' \neq \ell$, $x_1 \in V_{\ell'}(\mathbb{C})$, and arbitrary $x_2 \in V_\ell(\mathbb{C})$. Since $\Pi_\ell(x_1) = 0$, (3.1) gives $b_\ell(\Pi_\ell(T x_1), O_\ell x_2) = 0$ for all $x_2 \in V_\ell(\mathbb{C})$. Since $O_\ell$ is surjective and $b_\ell$ is non-degenerate, $\Pi_\ell(T x_1) = 0$. Therefore $T$ preserves each $V_\ell(\mathbb{C})$:
$$T = \bigoplus_{\ell=0}^{L} O_\ell, \qquad O_\ell \in \mathrm{O}(2\ell+1, \mathbb{C}).$$

**Step 2 (Degree $\ell = 0$ and $\ell = 1$ normalization).** From $\mathcal{P}_1(T x_1) = \mathcal{P}_1(x_1)$, we obtain $O_0 = 1$. Since $O_1 \in \mathrm{O}(3, \mathbb{C})$, define $g := O_1 \in \mathrm{O}(3, \mathbb{C})$ and replace $T$ by $\widetilde{T} := \rho(g)^{-1} T = \bigoplus_{\ell=0}^{L} \widetilde{O}_\ell$. Because $\rho(g)$ preserves $\Phi_3$ identically, $\widetilde{T}$ also satisfies $\Phi_3(\widetilde{T} x_1, \widetilde{T} x_2, \widetilde{T} x_3) = \Phi_3(x_1, x_2, x_3)$ for all $x_1, x_2, x_3 \in V_L(\mathbb{C})$, with $\widetilde{O}_0 = 1$ and $\widetilde{O}_1 = I_3$.

**Step 3 (Induction on $\ell = 2, \dots, L$).** Fix $\ell \in \{2, \dots, L\}$ and assume $\widetilde{O}_{\ell'} = I_{2\ell'+1}$ for all $0 \le \ell' < \ell$. Choose **pure-degree** vectors $x_1 \in V_1(\mathbb{C})$, $x_2 \in V_{\ell-1}(\mathbb{C})$, and $x_3 \in V_\ell(\mathbb{C})$. Because $\widetilde{T}$ is block-diagonal, $\widetilde{T} x_1 = x_1 \in V_1(\mathbb{C})$, $\widetilde{T} x_2 = x_2 \in V_{\ell-1}(\mathbb{C})$, and $\widetilde{T} x_3 = \widetilde{O}_\ell x_3 \in V_\ell(\mathbb{C})$. Evaluating $\mathcal{P}_3(1, x_1, \ell-1, x_2, -\ell, x_3)$ in (1.5), only the single degree triple $(1, \ell-1, \ell)$ is nonzero, so
$$c_{1, 1, \ell-1, \ell-1, \ell, -\ell}\, J_3(1, x_1, \ell-1, x_2, \ell, \widetilde{O}_\ell x_3) = c_{1, 1, \ell-1, \ell-1, \ell, -\ell}\, J_3(1, x_1, \ell-1, x_2, \ell, x_3).$$
By Lemma 2a, $c_{1, 1, \ell-1, \ell-1, \ell, -\ell} \neq 0$, hence for all $x_1 \in V_1(\mathbb{C})$, $x_2 \in V_{\ell-1}(\mathbb{C})$, and $x_3 \in V_\ell(\mathbb{C})$,
$$J_3\big(1, x_1,\; \ell-1, x_2,\; \ell, (\widetilde{O}_\ell - I_{2\ell+1}) x_3\big) = 0.$$
Working in complex spherical-harmonic coordinates $y := U_\ell (\widetilde{O}_\ell - I_{2\ell+1}) x_3 \in \mathbb{C}^{2\ell+1}$, for any $m \in \{-\ell, \dots, \ell\}$ choose $m_1 \in \{-1, 0, 1\}$ and $m_2 \in \{-(\ell-1), \dots, \ell-1\}$ such that $m_1 + m_2 = -m$ (explicitly: $m_1 = -1$ for $m = \ell$, $m_1 = +1$ for $m = -\ell$, and $m_1 = 0$ for $|m| \le \ell - 1$). Taking $x_1 = U_1^{-1} e_{m_1}$ and $x_2 = U_{\ell-1}^{-1} e_{m_2}$ gives
$$\begin{pmatrix} 1 & \ell - 1 & \ell \\ m_1 & m_2 & m \end{pmatrix} y_m = 0.$$
By Lemma 2a, the Wigner $3j$ coefficient is nonzero, so $y_m = 0$ for every $m \in \{-\ell, \dots, \ell\}$. Since $x_3 \in V_\ell(\mathbb{C})$ was arbitrary, $\widetilde{O}_\ell = I_{2\ell+1}$. By induction, $\widetilde{T} = I_{V_L(\mathbb{C})}$, so $T = \rho(g)$. $\square$

---

### 4. Local-to-Global Multi-Shell Amplification ($K_0 = 4$)

**Theorem 2 (Complex generic global identifiability for $K = 4$).**
For every bandlimit $L \ge 2$, there exists a proper closed algebraic subset $Z_{L,4} \subsetneq V_L(\mathbb{C})^{\oplus 4}$ (containing $\{P \in V_L(\mathbb{C})^{\oplus 4} : \det(A_1(P|_{[3]})^\top A_1(P|_{[3]})) = 0\}$) such that for any $P \in V_L(\mathbb{C})^{\oplus 4} \setminus Z_{L,4}$ and any $\tilde{P} \in V_L(\mathbb{C})^{\oplus 4}$,
$$\Phi_4(\tilde{P}) = \Phi_4(P) \implies \tilde{P} \in \mathrm{O}(3, \mathbb{C}) \cdot P.$$

*Proof.* Write elements of $V_L(\mathbb{C})^{\oplus 4}$ as $(X, y)$ with $X = (x_1, x_2, x_3) \in V_L(\mathbb{C})^{\oplus 3}$ and $y \in V_L(\mathbb{C})$. Define the non-empty Zariski-open subset
$$U_{\mathrm{rk}, 3} := \big\{ (X, y) \in V_L(\mathbb{C})^{\oplus 4} : \det(A_1(X)^\top A_1(X)) \neq 0 \big\}.$$

**Step 1 (Canonical $\mathrm{O}(3, \mathbb{C})$-gauge fixing).**
For any $(X, y) \in U_{\mathrm{rk}, 3}$ and any $(\tilde{X}, \tilde{y}) \in V_L(\mathbb{C})^{\oplus 4}$ with $\Phi_4(\tilde{X}, \tilde{y}) = \Phi_4(X, y)$, Lemma 1 yields $A_1(\tilde{X})^\top A_1(\tilde{X}) = A_1(X)^\top A_1(X)$ and $A_1(\tilde{X})^\top A_1(\tilde{y}) = A_1(X)^\top A_1(y)$. Because $\det(A_1(X)^\top A_1(X)) \neq 0$, both $3 \times 3$ matrices $A_1(X)$ and $A_1(\tilde{X})$ are invertible, and
$$g := A_1(X)\, A_1(\tilde{X})^{-1} \in \mathrm{O}(3, \mathbb{C})$$
satisfies $g^\top g = (A_1(\tilde{X})^{-1})^\top A_1(X)^\top A_1(X) A_1(\tilde{X})^{-1} = I_3$. Moreover, $g$ is the **unique** element of $\mathrm{O}(3, \mathbb{C})$ with $A_1(g \cdot \tilde{X}) = A_1(X)$, and automatically $A_1(g \cdot \tilde{y}) = A_1(y)$ since $A_1(X)^\top A_1(g \cdot \tilde{y}) = A_1(X)^\top A_1(y)$ and $A_1(X)^\top$ is invertible.

Hence $(\tilde{X}, \tilde{y}) \notin \mathrm{O}(3, \mathbb{C}) \cdot (X, y)$ if and only if $(g \cdot \tilde{X}, g \cdot \tilde{y}) \neq (X, y)$. Therefore, defining the gauge-fixed non-trivial collision locus
$$\mathcal{I}^{\mathrm{gf}} := \Big\{ \big((X, y), (\tilde{X}, \tilde{y})\big) \in U_{\mathrm{rk}, 3} \times V_L(\mathbb{C})^{\oplus 4} : \Phi_4(X, y) = \Phi_4(\tilde{X}, \tilde{y}),\; A_1(\tilde{X}) = A_1(X),\; (\tilde{X}, \tilde{y}) \neq (X, y) \Big\},$$
a point $(X, y) \in U_{\mathrm{rk}, 3}$ admits a non-$\mathrm{O}(3, \mathbb{C})$-equivalent collision in $V_L(\mathbb{C})^{\oplus 4}$ if and only if $(X, y) \in \pi_1(\mathcal{I}^{\mathrm{gf}})$, where $\pi_1$ is projection onto the first factor. Since $\mathcal{I}^{\mathrm{gf}}$ is locally closed in $V_L(\mathbb{C})^{\oplus 4} \times V_L(\mathbb{C})^{\oplus 4}$, its projection $\pi_1(\mathcal{I}^{\mathrm{gf}})$ is constructible by Chevalley's theorem. Set
$$Z_{L, 4} := \overline{\pi_1(\mathcal{I}^{\mathrm{gf}})} \cup \big(V_L(\mathbb{C})^{\oplus 4} \setminus U_{\mathrm{rk}, 3}\big).$$
We must prove that $Z_{L, 4} \subsetneq V_L(\mathbb{C})^{\oplus 4}$.

**Step 2 (Unramified locus of $\Phi_3$ via Generic Smoothness).**
By Lemma 2, the ramification locus $R_3 = \{X \in V_L(\mathbb{C})^{\oplus 3} : \mathrm{rank}(d\Phi_3|_X) < \dim V_L(\mathbb{C})^{\oplus 3} - 3\}$ is a proper closed algebraic subset of $V_L(\mathbb{C})^{\oplus 3}$. Let $Y_3 := \overline{\Phi_3(V_L(\mathbb{C})^{\oplus 3})} \subseteq W_{L,3}(\mathbb{C})$; then $\dim Y_3 = \dim V_L(\mathbb{C})^{\oplus 3} - 3$. For each irreducible component $R'$ of $R_3$, at any smooth point $p \in R'_{\mathrm{reg}}$, $\mathrm{rank}(d(\Phi_3|_{R'})|_p) \le \mathrm{rank}(d\Phi_3|_p) < \dim Y_3$. By Generic Smoothness in characteristic $0$ (Hartshorne, *Algebraic Geometry*, III.10.7), $\dim \overline{\Phi_3(R')} < \dim Y_3$. Hence $\overline{\Phi_3(R_3)} \subsetneq Y_3$ is a proper closed algebraic subset of $Y_3$, and
$$U_{\mathrm{good}} := \big\{ X \in V_L(\mathbb{C})^{\oplus 3} : \det(A_1(X)^\top A_1(X)) \neq 0 \text{ and } \Phi_3(X) \notin \overline{\Phi_3(R_3)} \big\}$$
is a **non-empty Zariski-open** subset of $V_L(\mathbb{C})^{\oplus 3}$.

Define the gauge-fixed 3-shell map $\widetilde{\Phi}_3 : V_L(\mathbb{C})^{\oplus 3} \to W_{L,3}(\mathbb{C}) \times \mathbb{C}^{3 \times 3}$ by $\widetilde{\Phi}_3(Z) := (\Phi_3(Z), A_1(Z))$. For **every** $X \in U_{\mathrm{good}}$ and **every** $\tilde{X} \in V_L(\mathbb{C})^{\oplus 3}$ satisfying $\widetilde{\Phi}_3(\tilde{X}) = \widetilde{\Phi}_3(X)$:
1. $\Phi_3(\tilde{X}) = \Phi_3(X) \notin \overline{\Phi_3(R_3)} \implies \tilde{X} \notin R_3$, so $\ker(d\Phi_3|_{\tilde{X}}) = T_{\tilde{X}}(\mathrm{O}(3, \mathbb{C}) \cdot \tilde{X})$.
2. Because $A_1(\tilde{X}) = A_1(X)$ is invertible, the infinitesimal $\mathfrak{so}(3, \mathbb{C})$ action on $A_1(\tilde{X})$ is injective, so
   $$\ker\big(d\widetilde{\Phi}_3|_{\tilde{X}}\big) = T_{\tilde{X}}(\mathrm{O}(3, \mathbb{C}) \cdot \tilde{X}) \cap \{\delta Z : \delta A_1(Z) = 0\} = \{0\}. \tag{4.1}$$
In particular, the fiber $\widetilde{\Phi}_3^{-1}(\widetilde{\Phi}_3(X))$ is finite and $d\widetilde{\Phi}_3|_{\tilde{X}}$ is injective at every point $\tilde{X}$ in this fiber.

**Step 3 (Finiteness of fibers of $\pi_1 : \mathcal{I}^{\mathrm{gf}} \to U_{\mathrm{good}} \times V_L(\mathbb{C})$).**
Suppose for contradiction that $\overline{\pi_1(\mathcal{I}^{\mathrm{gf}})} = V_L(\mathbb{C})^{\oplus 4}$. Then $\mathcal{I}^{\mathrm{gf}} \cap ((U_{\mathrm{good}} \times V_L(\mathbb{C})) \times V_L(\mathbb{C})^{\oplus 4})$ has an irreducible component $\mathcal{J}$ such that $\pi_1 : \mathcal{J} \to U_{\mathrm{good}} \times V_L(\mathbb{C})$ is dominant.

For any $((X, y), (\tilde{X}, \tilde{y})) \in \mathcal{J}$:
- $\tilde{X}$ lies in the finite set $\widetilde{\Phi}_3^{-1}(\widetilde{\Phi}_3(X))$.
- By $\mathrm{GL}(4, \mathbb{C})$-equivariance (1.8) applied to the column operation $(x_1, x_2, x_3, y) \mapsto (x_1 + t y, x_2, x_3)$ and the automatic identity $A_1(\tilde{y}) = A_1(y)$ from Step 1, we have
  $$\widetilde{\Phi}_3(x_1 + t y, x_2, x_3) = \widetilde{\Phi}_3(\tilde{x}_1 + t \tilde{y}, \tilde{x}_2, \tilde{x}_3) \qquad \forall t \in \mathbb{C}. \tag{4.2}$$
  Differentiating (4.2) at $t = 0$ gives $d\widetilde{\Phi}_3|_{\tilde{X}}(\tilde{y}, 0, 0) = d\widetilde{\Phi}_3|_X(y, 0, 0)$. Since $d\widetilde{\Phi}_3|_{\tilde{X}}$ is injective by (4.1), $\tilde{y}$ is uniquely determined by $(X, y, \tilde{X})$.

Hence every fiber of $\pi_1 : \mathcal{J} \to U_{\mathrm{good}} \times V_L(\mathbb{C})$ is **finite**, so $\dim \mathcal{J} = \dim(U_{\mathrm{good}} \times V_L(\mathbb{C}))$.

**Step 4 (Local holomorphic section and linearity via $\mathrm{GL}(4, \mathbb{C})$-equivariance).**
Since $\pi_1 : \mathcal{J} \to U_{\mathrm{good}} \times V_L(\mathbb{C})$ is a dominant finite-fibered morphism of irreducible varieties over $\mathbb{C}$, Generic Smoothness (Hartshorne III.10.7) yields a point $((X_0, y_0), (\tilde{X}_0, \tilde{y}_0)) \in \mathcal{J}$ at which $\mathcal{J}$ is smooth and $d\pi_1$ is an isomorphism. By the holomorphic Inverse Function Theorem:
- There exist connected Euclidean-open balls $U_1, U_2, U_3, U_y \subset V_L(\mathbb{C})$ with $X_0 \in U_X := U_1 \times U_2 \times U_3 \subseteq U_{\mathrm{good}}$ and $y_0 \in U_y$, and a holomorphic section $(X, y) \mapsto (\Psi(X, y), \eta(X, y))$ of $\pi_1$ into $\mathcal{J}$ with $(\Psi(X_0, y_0), \eta(X_0, y_0)) = (\tilde{X}_0, \tilde{y}_0)$.
- Since $d\widetilde{\Phi}_3|_{\tilde{X}_0}$ is injective by (4.1), there is an open neighborhood $U_{\tilde{X}} \subset V_L(\mathbb{C})^{\oplus 3}$ of $\tilde{X}_0$ on which $\widetilde{\Phi}_3$ is injective. Shrinking $U_1, U_2, U_3, U_y$, we may assume $\Psi(U_X \times U_y) \subseteq U_{\tilde{X}}$.

For any $X \in U_X$ and $y, y' \in U_y$, we have $\widetilde{\Phi}_3(\Psi(X, y)) = \widetilde{\Phi}_3(X) = \widetilde{\Phi}_3(\Psi(X, y'))$, so injectivity of $\widetilde{\Phi}_3$ on $U_{\tilde{X}}$ implies that $\Psi(X, y) = \Psi(X) = (\psi_1(X), \psi_2(X), \psi_3(X))$ is independent of $y$.

Now fix $(X, y) \in U_X \times U_y$ and any index $j \in \{1, 2, 3\}$. For all sufficiently small $t \in \mathbb{C}$, both
$$X_j(t) := (x_1, \dots, x_j + t y, \dots, x_3) \in U_X \quad \text{and} \quad \tilde{X}_j(t) := (\psi_1(X), \dots, \psi_j(X) + t \eta(X, y), \dots, \psi_3(X)) \in U_{\tilde{X}}.$$
By $\mathrm{GL}(4, \mathbb{C})$-equivariance (1.8) and $A_1(\eta(X, y)) = A_1(y)$, we have
$$\widetilde{\Phi}_3(\tilde{X}_j(t)) = \widetilde{\Phi}_3(X_j(t)) = \widetilde{\Phi}_3(\Psi(X_j(t))).$$
Since both $\tilde{X}_j(t)$ and $\Psi(X_j(t))$ lie in $U_{\tilde{X}}$, where $\widetilde{\Phi}_3$ is injective,
$$\Psi(x_1, \dots, x_j + t y, \dots, x_3) = \big(\psi_1(X), \dots, \psi_j(X) + t \eta(X, y), \dots, \psi_3(X)\big) \qquad \forall \text{ small } t \in \mathbb{C}. \tag{4.3}$$
Differentiating (4.3) with respect to $t$ at $t = 0$ yields, for every $(X, y) \in U_X \times U_y$ and every $j \in \{1, 2, 3\}$:
1. $D_{x_j} \psi_k(X)[y] = 0$ for all $k \neq j$. Since the non-empty open ball $U_y$ spans $V_L(\mathbb{C})$ and $U_X = U_1 \times U_2 \times U_3$ is a product of connected balls, $\psi_k(X) = \psi_k(x_k)$ depends only on $x_k$.
2. $D \psi_j(x_j)[y] = \eta(X, y)$ for all $j \in \{1, 2, 3\}$. Comparing $j = 1$ and $j = 2$ gives $D \psi_1(x_1)[y] = D \psi_2(x_2)[y]$ for all $(x_1, x_2, y) \in U_1 \times U_2 \times U_y$, so $D \psi_j(x_j)[y]$ is independent of $x_1, x_2, x_3$.

Hence there exists a constant linear map $T \in \mathrm{End}(V_L(\mathbb{C}))$ such that $D \psi_j(x_j)[y] = T y$ for all $j \in \{1, 2, 3\}$, $x_j \in U_j$, and $y \in U_y$ (and thus all $y \in V_L(\mathbb{C})$). Integrating on the connected balls $U_j$ yields
$$\psi_j(x_j) = T x_j + c_j \quad (j = 1, 2, 3), \qquad \eta(X, y) = T y, \tag{4.4}$$
for constant vectors $c_1, c_2, c_3 \in V_L(\mathbb{C})$.

**Step 5 (Vanishing of $c_j$ and contradiction via Lemma 3).**
Fix $j \in \{1, 2, 3\}$. For all $x_j \in U_j$, $\mathcal{P}_2(T x_j + c_j) = \mathcal{P}_2(x_j)$. Since both sides are polynomials in $x_j$ agreeing on the non-empty Euclidean-open set $U_j \subset V_L(\mathbb{C})$, they agree for **all** $x_j \in V_L(\mathbb{C})$. By Lemma 1, for every $0 \le \ell \le L$ and every $x \in V_L(\mathbb{C})$,
$$b_\ell(\Pi_\ell(T x + c_j), \Pi_\ell(T x + c_j)) = b_\ell(\Pi_\ell(x), \Pi_\ell(x)).$$
Replacing $x$ by $\lambda x$ ($\lambda \in \mathbb{C}$) and comparing coefficients of $\lambda^2$ and $\lambda^1$ gives, for all $x \in V_L(\mathbb{C})$ and $0 \le \ell \le L$:
$$b_\ell(\Pi_\ell(T x), \Pi_\ell(T x)) = b_\ell(\Pi_\ell(x), \Pi_\ell(x)), \qquad b_\ell(\Pi_\ell(T x), \Pi_\ell(c_j)) = 0.$$
By Step 1 of Lemma 3, the first identity (polarized) forces $T = \bigoplus_{\ell=0}^L O_\ell$ with each $O_\ell \in \mathrm{O}(2\ell+1, \mathbb{C})$ invertible; hence $\Pi_\ell(T x) = O_\ell \Pi_\ell(x)$ ranges over all of $V_\ell(\mathbb{C})$, and the second identity forces $\Pi_\ell(c_j) = 0$ for all $\ell$, i.e., $c_j = 0$.

Therefore $\Psi(X) = (T x_1, T x_2, T x_3)$ and $\eta(X, y) = T y$ on $U_X \times U_y$. In particular, the polynomial identity $\Phi_3(T x_1, T x_2, T x_3) = \Phi_3(x_1, x_2, x_3)$ holds on the non-empty open set $U_1 \times U_2 \times U_3$, hence for **all** $(x_1, x_2, x_3) \in V_L(\mathbb{C})^{\oplus 3}$. By Lemma 3, $T = \rho(g)$ for some $g \in \mathrm{O}(3, \mathbb{C})$. Finally, the gauge condition $A_1(T x_j) = A_1(x_j)$ for all $x_j \in U_j$ (whose $\ell=1$ projections span $\mathbb{C}^3$) forces $g = I_3$, so $T = I_{V_L(\mathbb{C})}$. Thus $(\tilde{X}_0, \tilde{y}_0) = (X_0, y_0)$, contradicting $((X_0, y_0), (\tilde{X}_0, \tilde{y}_0)) \in \mathcal{I}^{\mathrm{gf}}$.

Therefore $\overline{\pi_1(\mathcal{I}^{\mathrm{gf}})} \subsetneq V_L(\mathbb{C})^{\oplus 4}$, so $Z_{L, 4}$ is a proper closed algebraic subset of $V_L(\mathbb{C})^{\oplus 4}$. $\square$

---

### 5. Extension to All $K \ge 4$ and Descent to Real Volumes (Proof of Theorem 1)

*Proof of Theorem 1.* Fix $L \ge 2$ and $K \ge 4$. For each $s \in \{4, 5, \dots, K\}$, let $\pi_{\{1,2,3,s\}} : V_L(\mathbb{C})^{\oplus K} \to V_L(\mathbb{C})^{\oplus 4}$ denote projection onto the four shells $(1, 2, 3, s)$, and define
$$Z_{L, K}^{\mathbb{C}} := \bigcup_{s=4}^{K} \pi_{\{1,2,3,s\}}^{-1}(Z_{L, 4}) \subsetneq V_L(\mathbb{C})^{\oplus K},$$
where $Z_{L, 4} \subsetneq V_L(\mathbb{C})^{\oplus 4}$ is the proper closed algebraic subset from Theorem 2. Because each $\pi_{\{1,2,3,s\}}$ is a surjective linear map, each preimage $\pi_{\{1,2,3,s\}}^{-1}(Z_{L, 4})$ is a proper closed algebraic subset of the irreducible affine space $V_L(\mathbb{C})^{\oplus K}$, and therefore their finite union $Z_{L, K}^{\mathbb{C}}$ is a proper closed algebraic subset of $V_L(\mathbb{C})^{\oplus K}$.

Set $Z_{L, K} := Z_{L, K}^{\mathbb{C}} \cap V_{L, K}(\mathbb{R})$. Since $V_{L, K}(\mathbb{R})$ is Zariski-dense in $V_L(\mathbb{C})^{\oplus K}$, a polynomial vanishing on $Z_{L, K}^{\mathbb{C}}$ cannot vanish identically on $V_{L, K}(\mathbb{R})$, so $Z_{L, K}$ is a **proper real-algebraic subset** of $V_{L, K}(\mathbb{R})$.

Now let $f, \tilde{f} \in V_{L, K}(\mathbb{R})$ be any two real volumes with $f \notin Z_{L, K}$ and $\Phi_K(f) = \Phi_K(\tilde{f})$. Write $f = (f_1, \dots, f_K)$ and $\tilde{f} = (\tilde{f}_1, \dots, \tilde{f}_K)$. For each $s \in \{4, \dots, K\}$, we have $(f_1, f_2, f_3, f_s) \notin Z_{L, 4}$ and $\Phi_4(\tilde{f}_1, \tilde{f}_2, \tilde{f}_3, \tilde{f}_s) = \Phi_4(f_1, f_2, f_3, f_s)$. By Theorem 2, there exists $g_s \in \mathrm{O}(3, \mathbb{C})$ such that
$$(\tilde{f}_1, \tilde{f}_2, \tilde{f}_3, \tilde{f}_s) = g_s \cdot (f_1, f_2, f_3, f_s).$$
In particular, $A_1(\tilde{f}_1, \tilde{f}_2, \tilde{f}_3) = g_s A_1(f_1, f_2, f_3)$. Because $(f_1, f_2, f_3, f_4) \notin Z_{L, 4}$, the real $3 \times 3$ matrix $A_1(f_1, f_2, f_3) \in \mathbb{R}^{3 \times 3}$ is invertible. Consequently,
$$g_s = A_1(\tilde{f}_1, \tilde{f}_2, \tilde{f}_3)\, A_1(f_1, f_2, f_3)^{-1} \in \mathrm{O}(3, \mathbb{C}) \cap \mathrm{GL}(3, \mathbb{R}) = \mathrm{O}(3, \mathbb{R})$$
is **real** and **independent of $s$** ($g_4 = g_5 = \dots = g_K =: g \in \mathrm{O}(3, \mathbb{R})$). Therefore $\tilde{f}_s = g \cdot f_s$ for every $s \in \{1, \dots, K\}$, i.e., $\tilde{f} = g \cdot f$ with $g \in \mathrm{O}(3, \mathbb{R})$. $\square$

---


### Domain coverage for the finite certificate

The script iterates over the Cartesian product of bandlimits {2, 3, 4, 5} and scalings {1, 1/2}. In each case it builds the rationally rescaled rows for the three-shell moment Jacobian and uses exact elimination to check rank equal to dimension minus three. Each pair in the stated finite domain appears once. These calculations supplement the proof of the uniform statement.

## 5. Limitations and Open Questions

Two and three shells remain open as universal sufficient counts for global identification. The theorem gives neither a reconstruction algorithm nor stability or a finite-sample analysis. It assumes the idealized equal-shell representation and exact population moments. No assertion of priority over an exhaustive literature search is made.

## 6. Provenance, Verification Summary, and References

The analytical proof was internally reviewed by two AI referees. A deterministic exact-rational program verifies finite identities and ranks. The general amplification argument is checked by reading the proof.

### References

- Amnon Balanov, Tamir Bendory, Dan Edidin, Josh Katz, Shay Kreymer, and Nir Sharon. *Provable Method of Moments for Cryo-EM*. [arXiv:2610.17892v2](https://arxiv.org/html/2610.17892v2), especially Sections 2.3, 3, 4 and 5.
- Robin Hartshorne. *Algebraic Geometry*. Springer, 1977, III.10.7.
