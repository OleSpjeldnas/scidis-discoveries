# The moderate field: lambda(B,t) >= lambda(B,0) for 0 <= B <= 140.5

## 1. Statement

Let Q = (-1/2, 1/2)^2, V = H^1_0(Q) (complex valued), |u| the norm and <u,v> the inner product of L^2(Q), linear in the first argument. For B >= 0 put

  P_1 = -i d_x + B y/2,  P_2 = -i d_y - B x/2,
  h_t[u] = e^{-2t} |P_1 u|^2 + e^{2t} |P_2 u|^2 (u in V),  lambda(B,t) = min { h_t[u] : u in V, |u| = 1 }.

lambda(B,t) is the lowest eigenvalue of the magnetic Dirichlet Laplacian with constant field B on the rectangle with sides e^t and e^{-t} (transplanted to Q by (x,y) -> (e^t x, e^{-t} y)).

**Theorem 1.1.** lambda(B,t) >= lambda(B,0) for all 0 <= B <= 140.5 and all 0 <= t <= ln sqrt 2.

For negative B and negative t the statement follows by symmetry: complex conjugation gives lambda(-B,t) = lambda(B,t), and the quarter turn of 2.5 gives lambda(B,-t) = lambda(B,t).

The proof is computer-assisted. Sections 2 to 6 reduce the theorem to finitely many inequalities between explicitly defined numbers. The programs `gap.py`, `scalar.py`, `certificate.py`, `run_moderate.py` with the input table `tables.py` prove these inequalities with rigorous error bounds (section 7) and check that they cover the whole region (section 8). Section 9 gives the results. Nothing here has been formally verified in a proof assistant.

**Idea.** After division by cosh 2t the claim says that a certain form tau is >= 0 in each of two symmetry sectors. At t = 0 its lowest level is 0 in the sector that contains the ground state (numerically the even one), so there is no room for a direct numerical test near t = 0. But the second level is separated from 0. Lemma 4.1 turns this into a test with two ingredients: a crude positive lower bound kappa for tau on the orthogonal complement of one vector (section 5; double precision is ample), and two scalars tau[x] and |Tx|^2 for one good trial function x, which is a polynomial, so that both scalars can be computed exactly up to ball arithmetic (section 6).

## 2. Notation, symmetry, domains

**2.0 Letters with more than one meaning.** The section decides which one is meant.
- A, B_: the two classes of 2.5; A also a coefficient matrix (6.2); A_1, A_2, A_3 the three terms in the proof of 5.4. B is the field (except as the name of a mode set), B_0 the centre of a B-interval.
- E: the number with lambda_0 <= B + E (5.1, 6.3); (E) and (F) the two parts of Lemma 6.7; F also the finite set of modes (5.3).
- The mode sets in the table of section 8 and in `tables.py` are called A to F and H.
- Q: the square; the matrix of x^2 (5.2); Q_c a bound (6.6).
- w: the form |P_2 u|^2 - |P_1 u|^2 (2.2), always with a function in brackets; without brackets the deflation vector (4, 5); w1, w2, w3 weights (5.5).
- s: the form (2.2); in integrals x + 1/2 (5.2); a sign (s_m in 5.2, s in 6.2); s_ the upper bound of sigma.
- p: the function of 5.1; the degree of the Taylor polynomial in 6.4. e: a number in (0,1) (5.4); e_m sine functions; e_A, e_B numbers in Lemma 6.7.
- x: the coordinate; the trial function (4, 6). u: a function; in section 7 the rounding unit 2^-53.

**2.1 Parameters.** g = tanh 2t, sigma = sqrt(1-g^2) = 1/cosh 2t. When t runs from 0 to ln sqrt 2, g increases from 0 to tanh(ln 2) = (2 - 1/2)/(2 + 1/2) = 3/5. With r = (1-sigma)/2 we have sigma = 1-2r, g = 2 sqrt(r(1-r)).

**2.2 The form.** Since e^{-2t} = cosh 2t (1-g) and e^{2t} = cosh 2t (1+g),
  h_t = cosh 2t q_g,  q_g[u] = (1-g)|P_1 u|^2 + (1+g)|P_2 u|^2 = s[u] + g w[u],
where s[u] = |P_1 u|^2 + |P_2 u|^2 and w[u] = |P_2 u|^2 - |P_1 u|^2. We write S and W for the differential expressions P_1^2 + P_2^2 and P_2^2 - P_1^2. Let lambda_0 = lambda_0(B) = lambda(B,0) > 0. Then

  lambda(B,t) >= lambda(B,0)  if and only if  q_g[u] - sigma lambda_0 |u|^2 >= 0 for all u in V.     (2.1)

For g = 0 this is trivial. We prove it for 0 < g <= 77/128 (note 77/128 = 0.6015625 > 3/5) and 0 <= B <= 140.5.

**2.3 Expansion in B.** For u in V, |P_1 u|^2 = |d_x u|^2 + B Re<-i d_x u, y u> + (B^2/4)|y u|^2, and similarly for P_2. So with
  k_1[u] = |d_x u|^2, j_1[u] = <-i y d_x u, u>, r_1[u] = |y u|^2/4,
  k_2[u] = |d_y u|^2, j_2[u] = <i x d_y u, u>, r_2[u] = |x u|^2/4
(j_1 and j_2 are real, because y commutes with d_x and x with d_y) we have |P_i u|^2 = k_i + B j_i + B^2 r_i. For real beta, gamma define
  a(beta,gamma,g) = (1-g)(k_1 + beta j_1 + gamma r_1) + (1+g)(k_2 + beta j_2 + gamma r_2).     (2.2)
At field B, q_g = a(B,B^2,g).

**2.4 Sectors.** The inversion (Pi u)(x,y) = u(-x,-y) satisfies P_i Pi = -Pi P_i. So q_g has no cross terms between the even sector V_0 = {u in V : Pi u = u} and the odd sector V_1 = {u in V : Pi u = -u}, and V = V_0 + V_1 is an orthogonal sum. It is enough to prove (2.1) on V_0 and on V_1. The same holds for each term in (2.2). (lambda_0 is always the minimum over all of V.)

**2.5 Quarter turn.** Let (Ru)(x,y) = u(-y,x), a unitary map of L^2(Q) that preserves V, V_0 and V_1. From (Ru)_x(x,y) = u_y(-y,x) and (Ru)_y(x,y) = -u_x(-y,x) one gets P_1 R = R P_2 and P_2 R = -R P_1. Hence s[Ru] = s[u] and w[Ru] = -w[u]. On V_0 we have R^2 = Pi = 1, so V_0 = A + B_ with A = {Ru = u} and B_ = {Ru = -u}, an orthogonal sum. For the sesquilinear forms: s(a,b) = 0 and <a,b> = 0 for a in A, b in B_, and w(a,a') = 0 for a, a' in A, w(b,b') = 0 for b, b' in B_.

**2.6 Polynomials and the operator domain.** Let x be a complex polynomial that vanishes on the boundary of Q. Then x is in V, and for every f in V
  q_g(x,f) = <z,f>, z = (1-g) P_1^2 x + (1+g) P_2^2 x (computed classically, again a polynomial).     (2.3)
*Proof.* x is smooth on the closed square and vanishes on the boundary, so x is in H^1_0(Q). For f in C_c^infty(Q), integration by parts gives <P_i x, P_i f> = <P_i^2 x, f>; no boundary term arises, since f has compact support. Both sides of (2.3) are continuous in f in the H^1 norm, and C_c^infty(Q) is dense in V. QED
(In operator language: x lies in the domain of the self-adjoint operator of q_g, and the operator acts on x as the differential expression. Only (2.3) is used.)

## 3. What the certificates prove

Fix a sector V_j, a field B and g. Let Lam be a number with lambda_0(B) <= Lam and let s_ >= sigma > 0. Then sigma lambda_0 <= s_ Lam, and (2.1) on V_j follows from
  tau[u] := q_g[u] - s_ Lam |u|^2 >= 0 for all u in V_j.     (3.1)
Section 6 defines polynomial functions Lam and s_ of B and g, and the trial functions x. For B <= 60 the odd sector is treated without a trial function (Lemma 5.1 (b)).

## 4. The deflation lemma

**Lemma 4.1.** Let V_j be a subspace of V and tau a Hermitian form on V_j. Let w be in L^2(Q) and kappa > 0 such that
  tau[y] >= kappa |y|^2 for all y in V_j with <y,w> = 0.     (4.1)
Let x in V_j and z in L^2(Q) satisfy tau(x,f) = <z,f> for all f in V_j. If 0 < tau[x] < kappa |x|^2 and |z|^2 <= kappa tau[x], then tau[u] >= 0 for all u in V_j.

*Proof.* If <x,w> = 0, then (4.1) gives tau[x] >= kappa |x|^2, a contradiction. So <x,w> is not 0, and each u in V_j can be written u = c x + y with a complex number c and y in V_j, <y,w> = 0. Then
  tau[u] = |c|^2 tau[x] + 2 Re(c <z,y>) + tau[y] >= |c|^2 tau[x] - 2|c||z||y| + kappa |y|^2.
The right side is a quadratic form in (|c|,|y|) with nonnegative diagonal coefficients and discriminant |z|^2 - kappa tau[x] <= 0. So it is >= 0. QED

No quantitative relation between w and x is needed.

## 5. The gap: a lower bound on the complement of one vector

### 5.1 From grid nodes to rectangles

Let [Ba,Bb] be a B-interval and [g1,g2] a g-interval, 0 <= g1 < g2 < 1. Take a grid b_l = Ba + 2 eta l with last node Bb, and a grid g_k = g1 + Delta k with last node g2. Let p be the function on [g1,g2] that is linear between the nodes g_k and has the node values p(g_k) = p_k, where
  p_k >= sqrt(1-g_k^2) + eps_p,  eps_p = Delta^2 / (8 (1-g2^2)^{3/2}).
Then **p(g) >= sigma(g) on [g1,g2]**: sigma'' = -(1-g^2)^{-3/2}, so linear interpolation of sigma has an error of at most (Delta^2/8) max|sigma''| <= eps_p.

**Lemma 5.1.** Let E > 0, kappa >= 0, C_W >= 0, and let w be a vector of V_j. Suppose that for every node (b,g) = (b_l,g_k)
  N_{b,g}[u] := a(b, b^2-eta^2, g)[u] - (p(g)(b+E) + kappa)|u|^2 + C_W |<u,w>|^2 >= 0 for all u in V_j.     (5.1)
Then for every B in [Ba,Bb], g in [g1,g2]:
(a) q_g[y] - p(g)(B+E)|y|^2 >= kappa |y|^2 for all y in V_j with <y,w> = 0.
(b) If (5.1) holds with w = 0 and kappa = 0, and lambda_0(B) <= B+E, then (2.1) holds on V_j at (B,g).

*Proof.* Let B lie in [b_l,b_{l+1}], put B_0 = (b_l+b_{l+1})/2, B = B_0+h, |h| <= eta. The nodes are B_0 +- eta, and (B_0 +- eta)^2 - eta^2 = B_0^2 +- 2 B_0 eta. So linear interpolation of the pair (b, b^2-eta^2) between the two nodes gives, at B, the pair (B, B_0^2 + 2 B_0 h) = (B, B^2 - h^2). For fixed g the expression N is affine in (b, b^2-eta^2). For fixed (beta,gamma) it is affine in g between two neighbouring g-nodes, except for the product p(g)(b+E), which is affine in g as well for fixed b. So N, extended by bi-affine interpolation to the rectangle [b_l,b_{l+1}] x [g_k,g_{k+1}], is a convex combination of its values at the four corners and hence >= 0:
  a(B, B^2-h^2, g)[u] - (p(g)(B+E)+kappa)|u|^2 + C_W|<u,w>|^2 >= 0.
Finally q_g[u] = a(B,B^2,g)[u] = a(B,B^2-h^2,g)[u] + h^2((1-g) r_1[u] + (1+g) r_2[u]), and the last term is >= 0. For <y,w> = 0 this is (a). In (b) we get q_g[u] >= p(g)(B+E)|u|^2 >= sigma(g) lambda_0 |u|^2. QED

In (a), w may be any vector; a good choice is an approximate lowest eigenvector. A bad choice could only lead to rejection.

**The value of p near g = 0.** Lemma 6.7 needs p(g_0) >= 1 for a certain small g_0. Let g1 = 0 and 0 < g_0 <= Delta. The least admissible values p_0 = 1+eps_p, p_1 = sqrt(1-Delta^2)+eps_p give p(g_0) = 1 + eps_p - (g_0/Delta)(1 - sqrt(1-Delta^2)). So p(g_0) >= 1 if eps_p Delta >= g_0 (1 - sqrt(1-Delta^2)). Larger node values only increase p. The function `transition` tests this in ball arithmetic.

### 5.2 Matrix elements

For m >= 1 let e_m(x) = sqrt 2 sin(m pi (x+1/2)), the Dirichlet eigenfunctions of (-1/2,1/2); e_m(-x) = (-1)^{m+1} e_m(x). Put c_m = 1 for odd m, c_m = i for even m, and phi_{mn}(x,y) = c_m e_m(x) e_n(y). The phi_{mn} with m+n even form an orthonormal basis of the closure of V_0 in L^2, those with m+n odd one for V_1.

*1D integrals.* With s = x+1/2 on (0,1) and integers k: int_0^1 sin(k pi s) ds = (1-(-1)^k)/(k pi); for k != 0 integration by parts gives int_0^1 (s-1/2) cos(k pi s) ds = -(1-(-1)^k)/(k pi)^2 and int_0^1 (s-1/2)^2 cos(k pi s) ds = (1+(-1)^k)/(k pi)^2; and int_0^1 (s-1/2)^2 ds = 1/12.
- D_{mn} = int e_m e_n' dx = n pi int 2 sin(m pi s) cos(n pi s) ds = n pi int [sin((m+n) pi s) + sin((m-n) pi s)] ds. So D_{mn} = 2n[1/(m+n) + 1/(m-n)] = 4mn/(m^2-n^2) if m+n is odd, and 0 if m+n is even.
- X_{mn} = int x e_m e_n dx = int (s-1/2)[cos((m-n) pi s) - cos((m+n) pi s)] ds = -(2/pi^2)[1/(m-n)^2 - 1/(m+n)^2] = -8mn/(pi^2 (m^2-n^2)^2) if m+n is odd, 0 if m+n is even.
- Q_{mn} = int x^2 e_m e_n dx = (2/pi^2)[1/(m-n)^2 - 1/(m+n)^2] = 8mn/(pi^2 (m^2-n^2)^2) if m+n is even and m != n; 0 if m+n is odd; Q_{mm} = 1/12 - 1/(2 pi^2 m^2).

*2D elements.* Row (m,n), column (a,b) means the form applied to (phi_{ab}, phi_{mn}).
- k_1: pi^2 m^2 on the diagonal; k_2: pi^2 n^2 on the diagonal.
- j_1: -i conj(c_m) c_a D_{ma} X_{nb}. It is nonzero only for m+a odd. For m odd, a even: -i * i = 1. For m even, a odd: -i * (-i) = -1. So j_1: s_m D_{ma} X_{nb}, with s_m = 1 for odd m and s_m = -1 for even m.
- j_2: i conj(c_m) c_a X_{ma} D_{nb} = -s_m X_{ma} D_{nb}.
- r_1: delta_{ma} Q_{nb}/4; r_2: Q_{ma} delta_{nb}/4 (m+a even, so conj(c_m)c_a = 1).
All matrices are real and symmetric. (`table_1d`, `Gap.__init__`)

### 5.3 Modes and Schur complement

Let par = 0 for V_0 and par = 1 for V_1. F is the set of modes (m,n), m+n = par mod 2, in a given finite union of rectangles {m <= a, n <= b}; the **ring** is the set of all other modes of the sector with max(m,n) <= N2; the **outer** modes are those with max(m,n) > N2. All rectangles have a, b <= N2. nx is the largest index in F.

**Lemma 5.2.** Let N be the form (5.1) with w in span F. Suppose there are numbers c_{mn} > 0 for the modes outside F with
  N[v] >= sum_{(m,n) not in F} c_{mn} |v_{mn}|^2 for all v in V_j orthogonal to span F, v_{mn} = <v,phi_{mn}>.     (5.2)
Let N_F be the matrix of N on span F, and V_{mn,ab} the element of a(b,b^2-eta^2,g) between a mode (m,n) outside F and (a,b) in F. If the matrix
  N_F - sum_{(m,n) not in F} c_{mn}^{-1} V_{mn}^T V_{mn}  (V_{mn} = row vector)     (5.3)
is positive semidefinite, then N >= 0 on V_j. (All these matrices are real and symmetric, so real vectors suffice for the test.)

*Proof.* Let u in V_j, u = u_F + v with u_F in span F, v orthogonal to F. Then v is in V_j. The sine expansion of v converges in H^1_0(Q), because the phi_{mn} are the eigenfunctions of the Dirichlet Laplacian on Q. The form is continuous on H^1_0, and neither |u|^2 nor <u,w> couples u_F and v. So the cross term is 2 Re sum_{mn} conj(v_{mn}) V_{mn} u_F, which is at least - sum c_{mn}|v_{mn}|^2 - sum c_{mn}^{-1}|V_{mn} u_F|^2. Add N[u_F] and (5.2). QED

Subtracting an upper bound (in the order of symmetric matrices) of the sum in (5.3) is also sufficient. The ring part is summed directly; for the outer part 5.5 gives an upper bound.

### 5.4 The tail constants

**Lemma 5.3.** Let 0 < e < 1, let q_* >= p(g)(b+E) + kappa, and
  sig >= (1/e - 1) b^2/8 + eta^2/8 + q_*,  c_{mn} = (1-e) pi^2 ((1-g) m^2 + (1+g) n^2) - sig.
Then (5.2) holds with these c_{mn} (where they are positive).

*Proof.* w is in span F, so N[v] = a(b,b^2-eta^2,g)[v] - (p(b+E)+kappa)|v|^2. We have k_1 + b j_1 + (b^2-eta^2) r_1 = |(-i d_x + b y/2) v|^2 - (eta^2/4)|y v|^2, and |f_1+f_2|^2 >= (1-e)|f_1|^2 - (1/e-1)|f_2|^2 for vectors f_1, f_2. Use this for both directions:
  a[v] >= (1-e)((1-g)k_1[v] + (1+g)k_2[v]) - ((1/e-1) b^2/4 + eta^2/4) int ((1-g)y^2 + (1+g)x^2)|v|^2.
On Q the weight (1-g)y^2+(1+g)x^2 is at most 1/2. Insert the sine expansion of v into k_1 and k_2. QED

The program uses one value sig for a whole grid column (fixed g): it takes b = Bb, the largest node, and the largest shift. It checks for each ring mode that c_{mn} > 0.01 (c_{mn}+sig) > 0. For the outer modes positivity follows from q1, q2 > 0 in 5.5.

The elements V split as V = b V_J + gamma V_R, gamma = b^2-eta^2, with
  V_J = s_m [(1-g) D_{ma} X_{nb} - (1+g) X_{ma} D_{nb}],  V_R = [(1-g) delta_{ma} Q_{nb} + (1+g) Q_{ma} delta_{nb}]/4,
so the ring part of the sum in (5.3) is b^2 L_0 + b gamma L_1 + gamma^2 L_2 with L_0 = sum c^{-1} V_J^T V_J, L_1 = sum c^{-1}(V_J^T V_R + V_R^T V_J), L_2 = sum c^{-1} V_R^T V_R. These depend on g but not on b. (The kinetic part has no elements between F and its complement.)

### 5.5 The outer modes

Let kf = pi^2 (N2+1)^2, q1 = (1-e)(1-g) - sig/kf, q2 = (1-e)(1+g) - sig/kf, both > 0. For m > N2 we have sig <= (sig/kf) pi^2 m^2, so c_{mn} >= q1 pi^2 m^2. In the same way c_{mn} >= q2 pi^2 n^2 for n > N2.

Let T_D, T_X, T_Q be symmetric nx x nx matrices with
  T_D >= sum_{m>N2} D_{ma} D_{ma'} / (pi^2 m^2), and the same with X and Q     (5.4)
(order of symmetric matrices; 1 <= a, a' <= nx). Let K = diag(pi^2 a^2), I = identity, Q = (Q_{aa'}), all of size nx, and let w1, w2, w3 > 0 with 1/w1+1/w2+1/w3 <= 1. The program uses w1 = 9/8, w2 = w3 = 18: 8/9 + 1/18 + 1/18 = 1.

**Lemma 5.4.** The sum over the outer modes in (5.3) is at most b^2 Y_2 + gamma^2 Y_4, restricted to the index pairs of F, where
  Y_2 = w1 (1-g)^2/q1 T_D (x) Q + w2 (1+g)^2/q1 T_X (x) K + w1 (1+g)^2/q2 Q (x) T_D + w2 (1-g)^2/q2 K (x) T_X,
  Y_4 = w3 (1+g)^2/(16 q1) T_Q (x) I + w3 (1-g)^2/(16 q2) I (x) T_Q,
and (F (x) G)_{ab,a'b'} = F_{aa'} G_{bb'}.

*Proof.* Let u be a vector on F, extended by 0 to all pairs (a,b) with a, b <= nx.
(i) Outer modes with m > N2 and any n >= 1. Here delta_{ma} = 0, since a <= nx <= N2. So |V_{mn} u| = |A_1 + A_2 + A_3| with A_1 = b(1-g) sum D_{ma} X_{nb} u_{ab}, A_2 = -b(1+g) sum X_{ma} D_{nb} u_{ab}, A_3 = (up to the sign s_m) gamma (1+g)/4 sum_a Q_{ma} u_{an}. By the Cauchy inequality |A_1+A_2+A_3|^2 <= w1|A_1|^2 + w2|A_2|^2 + w3|A_3|^2. Divide by c_{mn} >= q1 pi^2 m^2 and sum over all n >= 1 and all m > N2. (For n of the wrong parity each of A_1, A_2, A_3 is zero, because D_{ma} X_{nb}, X_{ma} D_{nb} and Q_{ma} delta_{nb} vanish unless m+n = a+b mod 2. So the sums may run over all n >= 1.) Since the e_n are a complete orthonormal system,
  sum_n X_{nb} X_{nb'} = <x e_b, x e_{b'}> = Q_{bb'},  sum_n D_{nb} D_{nb'} = <e_b', e_{b'}'> = K_{bb'}  (derivatives),  sum_n delta_{nb} delta_{nb'} = I_{bb'}.
With (5.4), and because Kronecker products with positive semidefinite factors are monotone in each factor, this gives the first, second and fifth terms.
(ii) Outer modes with n > N2 and any m: exchange the roles. The dominant term is now (1+g) X_{ma} D_{nb} with weight w1, the small one (1-g) D_{ma} X_{nb} with weight w2, and delta_{nb} = 0. This gives the other three terms. Modes with m, n > N2 are counted twice, which is allowed for an upper bound. QED

*The matrices T.* By 5.2, D_{ma}/(pi m) = 4a/(pi(m^2-a^2)), |X_{ma}|/(pi m) = 8a/(pi^3 (m^2-a^2)^2), Q_{ma}/(pi m) = 8a/(pi^3(m^2-a^2)^2), each only for the right parity of m+a. The terms N2 < m <= N3 = 60 N2 are summed directly. For m > N3 and a <= nx, m^2-a^2 >= m^2/t with t = 1/(1-nx^2/N3^2). For any vector u, with S = 1+2+...+nx = nx(nx+1)/2,
  |sum_a D_{ma} u_a/(pi m)|^2 <= (16 t^2/(pi^2 m^4)) (sum_a a|u_a|)^2 <= (16 t^2/(pi^2 m^4)) S sum_a a |u_a|^2.
Because sum_{m>N3} m^{-4} <= 1/(3 N3^3), the remainder is at most (16/pi^2) S t^2/(3 N3^3) diag(a). In the same way, with sum_{m>N3} m^{-8} <= 1/(7 N3^7), the remainders for X and Q are at most (64/pi^6) S t^4/(7 N3^7) diag(a). The program adds these diagonal matrices, enlarged by the factor 1.001. (`far_tables`)

### 5.6 The finite test

**Proposition 5.5.** Fix a sector, a B-interval, a g-interval, eta, Delta, E, kappa, w in span F, C_W = 64. If for every node (b,g), with gamma = b^2-eta^2, the matrix on F
  M(b,g) = (1-g)(k_1 + b j_1 + gamma r_1) + (1+g)(k_2 + b j_2 + gamma r_2) - (p(g)(b+E)+kappa) + C_W w w^T
   - b^2 (L_0 + Y_2) - b gamma L_1 - gamma^2 (L_2 + Y_4)
is positive definite, then the conclusions of Lemma 5.1 hold on the whole rectangle.
*Proof.* Lemmas 5.4, 5.3, 5.2, 5.1. QED

The program works with d M d, where d is a diagonal matrix of powers of 2, so that the scaling introduces no rounding and does not change definiteness. `node` computes, for one g, the six coefficient matrices of 1, b, gamma, b^2, b gamma, gamma^2; `matrix` combines them for one b; `positive` decides definiteness with a rigorous bound (7.4).

## 6. The scalar part

### 6.1 Trial polynomials

Let P_n be the Legendre polynomials and l_n(x) = sqrt(2n+1) P_n(2x), an orthonormal basis of L^2(-1/2,1/2). For j >= 0 put psi_j = (l_{j+2}/sqrt(2j+5) - l_j/sqrt(2j+1)) / (2 sqrt(2j+3)), a multiple of P_{j+2}(2x) - P_j(2x). Since P_n(+-1) = (+-1)^n, psi_j vanishes at +-1/2. Its parity is (-1)^j. A real matrix C (M x M) with C_{ij} = 0 unless i+j = par mod 2 defines the polynomial
  x_C(x,y) = sum_{i even} C_{ij} psi_i(x) psi_j(y) + i sum_{i odd} C_{ij} psi_i(x) psi_j(y),
which vanishes on the boundary of Q and lies in V_0 (par = 0) or V_1 (par = 1).

*Classes (par = 0).* R x_C (section 2.5) has the terms C_{ij} psi_i(-y) psi_j(x) = (-1)^i C_{ij} psi_j(x) psi_i(y), and i, j have the same parity, so the factors 1 or i agree. Hence x_C is in A if C_{ji} = (-1)^i C_{ij} for all i, j, and in B_ if C_{ji} = -(-1)^i C_{ij}.

For given B_0, g_c the program computes, in double precision, matrices C_{ij} (i <= I, j <= J) such that x(h,k) = sum h^i k^j x_{ij} approximates the lowest eigenfunction of S+gW in the sector at B = B_0+h, g = g_c+k (Taylor coefficients from perturbation theory). **This computation is not part of the proof.** The doubles found are from then on exact numbers. Each x(h,k) is a polynomial that vanishes on the boundary, so 2.6 applies.

### 6.2 Exact action of the operators

Write a polynomial with factors 1 / i on even / odd rows as a coefficient matrix A in the basis l_m(x) l_n(y) (rows m, columns n). C is transformed by A = T C T^T, where T is the matrix of the psi_j. Let D be the matrix of d/dx and X the matrix of multiplication by x in the basis l_n:
  D_{kn} = 2 sqrt((2k+1)(2n+1)) for n > k, n-k odd, 0 otherwise;  X_{k,k+1} = X_{k+1,k} = (k+1)/(2 sqrt((2k+1)(2k+3))).
(From P_n' = sum (2k+1) P_k over k < n, n-k odd, with a factor 2 from the variable 2x; and from (2k+1) xi P_k = (k+1)P_{k+1} + k P_{k-1}, xi = 2x.) Let s be the sign +1 on even rows and -1 on odd rows, acting by row multiplication. Then
  -d_x^2: -D^2 A;  -i y d_x: s(D A X);  y^2/4: A X^2/4;  -d_y^2: -A (D^T)^2;  i x d_y: -s(X A D^T);  x^2/4: X^2 A/4.
*Signs.* d_x and multiplication by x change the parity of the row index. An even row (factor 1) goes to an odd row (factor i): -i * 1 = (-1) i and i * 1 = (+1) i. An odd row goes to an even row: -i * i = 1 and i * i = -1. X is symmetric, and y acts from the right.
A has degree at most M+1 in each variable, and X^2 raises the degree by 2. With tables of size L = M+4 nothing is cut off. The inner product of two such polynomials is the sum of the products of their coefficients, because the l_m l_n are orthonormal and the factors have modulus 1. All tables are computed in ball arithmetic. (`Ops`)

With P_1^2 = -d_x^2 + B(-i y d_x) + B^2 y^2/4, P_2^2 = -d_y^2 + B(i x d_y) + B^2 x^2/4 and B = B_0+h, S and W are polynomials of degree 2 in h with matrix coefficients.

### 6.3 The upper bound Lam(h) for lambda_0

Let xi(h) = sum_{i<=I} h^i x_{i0} be the even trial function for g_c = 0. Then num(h) = <S(B_0+h) xi, xi> and den(h) = |xi|^2 are polynomials in h. Let Lam_*(h) = sum_{i <= 2I+1} c_i h^i be the truncated power series of num/den with coefficients rounded to exact numbers, rem = num - Lam_* den, d_min = den_0 - sum_{i>=1}|den_i| eta^i, and delta = sum|rem_i| eta^i / d_min. If d_min > 0, then for |h| <= eta
  lambda_0(B_0+h) <= num/den = Lam_* + rem/den <= Lam_*(h) + delta =: Lam(h).
The program also checks, by the same bound for polynomials, Lam(h) > 0 and
  Lam(h) <= B_0 + h + E for |h| <= eta.     (6.1)
Here E is the same number as in section 5. Put Lam_sup = |c_0 + delta| + sum_{i>=1} |c_i| eta^i >= Lam(h). (`Lam`; the program stores c_0 + delta as the constant coefficient.)

### 6.4 A polynomial s_ >= sigma

*At g_c != 0.* Let f(k) = sqrt(1-(g_c+k)^2) and 0 < g_c < 1. f is holomorphic for |k| < 1-g_c and continuous on the closed disc, where |1-g_c-k| <= 2(1-g_c) and |1+g_c+k| <= 2, so |f| <= 2 sqrt(1-g_c). By Cauchy's estimate the j-th Taylor coefficient is at most 2 sqrt(1-g_c)(1-g_c)^{-j}. So for |k| <= delta_g < 1-g_c the Taylor polynomial f_p of degree p has error at most
  rho = 2 sqrt(1-g_c) theta^{p+1}/(1-theta), theta = delta_g/(1-g_c).
Put s_(k) = f_p(k) + rho. Then 0 <= s_ - sigma <= 2 rho. The coefficients come from f^2 = 1-(g_c+k)^2. (`sigma_taylor`)

*At g_c = 0.* sqrt(1-g^2) = 1 - g^2/2 - g^4/8 - g^6/16 - 5g^8/128 - 7g^10/256 - ..., where all further coefficients are negative and their absolute values decrease. So s_(g) = 1 - g^2/2 - g^4/8 - g^6/16 - 5g^8/128 satisfies 0 <= s_ - sigma <= (7/256) G^10/(1-G^2) =: 2 rho for 0 <= g <= G. (`centred_sigma`)

### 6.5 The polynomials tau[x] and z

For B = B_0+h, g = g_c+k let tau[u] = q_g[u] - s_(k) Lam(h)|u|^2 as in (3.1). By 2.6, tau(x(h,k), f) = <z(h,k), f> with
  z(h,k) = (S(B_0+h) + g_c W(B_0+h) + k W(B_0+h)) x(h,k) - s_(k) Lam(h) x(h,k) = sum h^i k^j z_{ij},
and tau[x(h,k)] = <z(h,k),x(h,k)> = sum h^i k^j q_{ij}. All products are formed without truncation (`Series`). For |h| <= eta, |k| <= delta_g let
  q_up = sum |q_{ij}| eta^i delta_g^j >= tau[x],  x_low = |x_00| - sum_{(i,j) != (0,0)} |x_{ij}| eta^i delta_g^j <= |x(h,k)|.

*The constant kappa'.* Let kappa be valid in Lemma 5.1 (a) for a rectangle that contains the present box, with the same E and with some w. (Lemma 4.1 is applied at one point (B,g) at a time, so w may depend on the rectangle.) Put kappa' = kappa - 2 rho Lam_sup. For y with <y,w> = 0,
  tau[y] >= (kappa + p(g)(B+E) - s_ Lam)|y|^2 >= (kappa + sigma(B+E) - sigma Lam - (s_-sigma)Lam)|y|^2 >= kappa' |y|^2     (6.2)
by p >= sigma, (6.1) and 0 < Lam <= Lam_sup.

### 6.6 Boxes away from (even sector, g = 0)

**Lemma 6.6.** Let the box be |B-B_0| <= eta, |g-g_c| <= delta_g, and let kappa' > 0 and x_low > 0. Cut [-delta_g,delta_g] into 8 equal cells with midpoints k_c and half width d_c. For each cell let q'_{il} = sum_{j>=l} binom(j,l) k_c^{j-l} q_{ij} be the coefficients of tau[x] in the powers h^i (k-k_c)^l, and
  q_c = q'_{00} - sum_{(i,l) != (0,0)} |q'_{il}| eta^i d_c^l,  Q_c = sum |q'_{il}| eta^i d_c^l,  Z_c = sum |z_{ij}| eta^i (|k_c|+d_c)^j.
If q_c > 0, Q_c < kappa' x_low^2 and Z_c^2 <= kappa' q_c for all cells, then (2.1) holds in the sector for all (B,g) of the box.
*Proof.* On the cell, 0 < q_c <= tau[x] <= Q_c < kappa'|x|^2 and |z|^2 <= Z_c^2 <= kappa' q_c <= kappa' tau[x]. With (6.2), Lemma 4.1 gives tau >= 0 on the sector, and (3.1) gives (2.1). QED (`box_away`)

### 6.7 The even sector near g = 0

At g = 0 the lowest level of tau is lambda_0 - Lam, which is <= 0 and very close to 0. So tau[x] is of order g^2 up to a tiny constant, and a constant error of the usual size cannot be tolerated down to g = 0. We divide by g^2 for g not too small, and for very small g we use the block structure of 2.5.

Take g_c = 0, k = g. The program makes x_{ij} exactly an element of A for even j and of B_ for odd j, and it tests this by exact comparison of the coefficient matrices (item 6.1).

**Lemma 6.7.** Let kappa be valid in Lemma 5.1 (a), with the same E, on a rectangle [Ba,Bb] x [0,g2] that contains the box; p is the function of that rectangle. Let 0 < r_0 < 1, 0 < G < 1, |h| <= eta, kappa' > 0, x_low > 0, q_up < kappa' x_low^2 (with delta_g = G).
(E) Let g_low = 2 sqrt(r_0)(1-r_0) and
  q_2 = q_{02} - sum_{(i,j) != (0,2)} |q_{ij}| eta^i m_j, m_j = G^{j-2} for j >= 2, m_j = g_low^{j-2} for j = 0, 1;
  Z = sum |z_{ij}| eta^i n_j, n_j = G^{j-1} for j >= 1, n_0 = 1/g_low.
If q_2 > 0 and Z^2 <= kappa' q_2, then (2.1) holds on V_0 for g_low <= g <= G.
(F) Let g_0 = 2 sqrt(r_0) <= G, let p(g_0) >= 1 (5.1), let q_2' be defined as q_2 but with m_j = g_0^{j-2} for all j, and put e_A = |1-2r_0-s_(g_0)|, e_B = |1-s_(g_0)|, n_A = sum_{j even}|x_{ij}| eta^i g_0^j, n_B = sum_{j odd}|x_{ij}| eta^i g_0^j,
  q_0 = g_0^2 q_2' - Lam_sup(e_A n_A^2 + e_B n_B^2),  Z_0 = sum|z_{ij}| eta^i g_0^j + Lam_sup(e_A n_A + e_B n_B).
If q_0 > 0 and Z_0^2 <= kappa' q_0, then (2.1) holds on V_0 for 0 < r <= r_0.

*Proof.* (E) For g_low <= g <= G we have tau[x] >= g^2 q_2 > 0 and |z| <= g Z, so |z|^2 <= g^2 Z^2 <= kappa' g^2 q_2 <= kappa' tau[x]. Also tau[x] <= q_up < kappa' |x|^2. Lemma 4.1 with (6.2) gives tau >= 0.

(F) Let 0 < r <= r_0, sigma = 1-2r, g = 2 sqrt(r(1-r)). Let u = a + b with a in A, b in B_. By 2.5, with w(a,b) the sesquilinear form of w,
  q_g[u] - sigma lambda_0|u|^2 = (s[a]-sigma lambda_0|a|^2) + (s[b]-sigma lambda_0|b|^2) + 2g Re w(a,b).
Substitute a = (r_0/r)^{1/2} a', a' in A. Since s[a'] - lambda_0|a'|^2 >= 0 and r_0/r >= 1,
  s[a]-sigma lambda_0|a|^2 = (r_0/r)(s[a']-lambda_0|a'|^2) + 2 r_0 lambda_0|a'|^2 >= s[a'] - (1-2r_0) lambda_0|a'|^2,
  s[b]-sigma lambda_0|b|^2 >= s[b] - lambda_0|b|^2,
  2g Re w(a,b) = 2 g' Re w(a',b), g' = g (r_0/r)^{1/2} = 2 sqrt(r_0(1-r)), 0 < g' <= g_0.
So it is enough that Phi_{g'}[a'+b] := s[a'] - (1-2r_0)lambda_0|a'|^2 + s[b] - lambda_0|b|^2 + 2g' Re w(a',b) >= 0 for all a', b. Phi_{g'} is affine in g', so for |g'| <= g_0 it is a convex combination of Phi_{g_0} and Phi_{-g_0}; and Phi_{-g_0}[a'+b] = Phi_{g_0}[a'-b]. So Phi_{g_0} >= 0 suffices. Replacing lambda_0 by Lam(h) >= lambda_0 makes the form smaller (1-2r_0 > 0, which follows from g_0 <= G < 1). Hence it is enough that
  tau_0[a'+b] = q_{g_0}[a'+b] - (1-2r_0)Lam|a'|^2 - Lam|b|^2 >= 0 on V_0.
We apply Lemma 4.1 to tau_0 with x = x(h,g_0) = x_A + x_B, where x_A = sum_{j even} h^i g_0^j x_{ij} is in A and x_B in B_, |x_A| <= n_A, |x_B| <= n_B. Compared with tau at g_0,
  tau_0[u] = tau[u] + (s_(g_0)-(1-2r_0))Lam|u_A|^2 + (s_(g_0)-1)Lam|u_B|^2.
*Lower bound.* The definition of q_2' gives tau[x] >= g_0^2 q_2' at g = g_0. So tau_0[x] >= g_0^2 q_2' - Lam_sup(e_A n_A^2+e_B n_B^2) = q_0 > 0.
*Upper bound.* By 6.4, s_(g_0) <= 1-g_0^2/2 = 1-2r_0 < 1. So both correction terms are <= 0, and tau_0[x] <= tau[x] <= q_up < kappa'|x|^2.
*Residual.* tau_0(x,f) = <z_0,f> for f in V_0 with z_0 = z(h,g_0) + (s_(g_0)-(1-2r_0))Lam x_A + (s_(g_0)-1)Lam x_B, because A and B_ are orthogonal. So |z_0| <= Z_0, and |z_0|^2 <= kappa' q_0 <= kappa' tau_0[x].
*Gap.* On the complement of w: tau_0[y] >= q_{g_0}[y] - Lam|y|^2 >= (kappa + p(g_0)(B+E) - Lam)|y|^2 >= kappa|y|^2 by Lemma 5.1 (a), p(g_0) >= 1 and (6.1). As kappa >= kappa', Lemma 4.1 gives tau_0 >= 0. QED (`box_zero`)

(E) and (F) together cover 0 < g <= G: for r = r_0 we have g = 2 sqrt(r_0(1-r_0)) >= g_low, so (F) covers every g with 0 < g <= g_low.

## 7. Rounding

### 7.1 Ball arithmetic
The scalar part, i.e. everything in section 6 after the trial coefficients are fixed, and the test `transition`, is done with the ball arithmetic of python-flint (Arb) at 200 bits. Every operation returns a ball that contains the exact result. A comparison of balls is true only if it holds for all points of the balls. A ball that contains NaN makes all comparisons false. Doubles (B_0, eta, g_c, delta_g, kappa, E and the trial coefficients) are converted exactly. E and kappa are the doubles nearest to the decimals in `tables.py`, the same doubles in both parts. The function `number` is used only for the log.

### 7.2 Model for the gap part
IEEE double precision, u = 2^-53, round to nearest. (i) +, -, *, / and sqrt have relative error at most u; there is no overflow, and no underflow that matters (all quantities are explicit rational expressions in integers below 10^4 and in b, g, pi; their nonzero values and the partial products lie between 1e-100 and 1e100). numpy is set to raise an exception for overflow, division by zero and invalid operations. (ii) The constant pi has relative error at most u, and the power function x**y at most 4u; 2.0**k is exact for integers |k| <= 60. (iii) A sum of n products, formed in any order, with or without fused multiply-add, has an error of at most gamma_n = 1.01 n u times the sum of the absolute values (n <= 10^7); this holds also for each entry of a matrix product computed by BLAS (classical componentwise bound: N. J. Higham, *Accuracy and Stability of Numerical Algorithms*, 2nd ed., sections 3.1 and 3.5; the matrix product is not of Strassen type). No accuracy is assumed for the eigenvalue routine or for the Cholesky routine.

### 7.3 Error of the entries of M(b,g)
All node values b are multiples of 1/8 and at most 140.5, eta is 1/2, 1/4, 1/8 or 1/16, g and Delta are multiples of 1/256. So 1-g, 1+g, b^2, eta^2, gamma = b^2-eta^2, b gamma and gamma^2 are exact in double precision. So is the scaling by d.

Each entry of the scaled matrix is a sum of terms: kinetic, b j, gamma r, the ring sums, the far sums, the shift and C_W w w^T. Let m_{ij} be the sum of the absolute values of all terms (for ring sums: of all products of absolute values, with |V_J| replaced by |(1-g)DX|+|(1+g)XD|). "Bound" is the proved bound of the relative error with respect to the absolute sum of the terms of the class.

| class | operations | bound | allowance |
|---|---|---|---|
| D, X, Q off the diagonal | integers exact below 2^53; pi^2, 2 products, 1 quotient | 12u | 2^17 u |
| Q_{mm} = 1/12 - 1/(2 pi^2 m^2) | absolute error <= 2u/12 + 12u/(2 pi^2), value >= 0.032 | 25u | 2^17 u |
| kinetic | pi^2, squares exact, 4 operations | 12u | 2^17 u |
| j, r with factors 1-g, 1+g | two table values, 4 operations | 60u | 2^17 u |
| c_{mn} = a - sig, a = (1-e) pi^2((1-g)m^2+(1+g)n^2) | a: 12u a; sig: 20u sig; the test c > 0.01(c+sig) gives a <= 100c and sig <= 99c | 3300u | - |
| rows c^{-1/2} V_J, c^{-1/2} V_R | 60u + half of the previous line + 5u | 1720u | - |
| ring sums L_0, L_1, L_2 | twice the previous line + sums of at most 512 products in at most 40 blocks | 4100u | 2^17 u |
| T_D, T_X, T_Q | entries 20u; at most 59 N2 <= 8260 products | 8500u | 2^17 u |
| far sums Y_2, Y_4 | previous line, table values, 10 operations | 8700u | 2^17 u |
| shift | p_k: 20u, sum, product | 30u | 2^17 u |
| C_W w w^T | 4 operations | 4u | 2^17 u |
| combination of the terms, symmetrisation | at most 12 operations | 12u | (included) |

So every entry of the computed scaled matrix has an error of at most 9000u m_{ij}, and the allowance is OMEGA = 2^-36 = 2^17 u = 131072 u times m_{ij}. A symmetric matrix with entries bounded by e_{ij} has 2-norm at most max_i sum_j e_{ij}. The program therefore puts eps = OMEGA max_i sum_j m_{ij}. The row sums of m are computed from row sums of the classes, without cancellation: with a_J, a_R the matrices of absolute values of the scaled ring rows, the row sums of a_J^T a_J, a_J^T a_R + a_R^T a_J, a_R^T a_R are a_J^T(a_J 1), etc. The relative error of these numbers is below 1e-9, and the factor 131072/9000 = 14 covers it.

*Quantities rounded to the safe side.* p_k is multiplied by 1+2^-45 (its relative error is below 20u = 2^-48.6). The whole shift is multiplied by 1+2^-45 again. sig is computed with the largest shift of the column and multiplied by 1+2^-40; this covers its error (below 20u) and the factor 1+2^-45 of the shift. q1 and q2 are multiplied by 1-2^-30: their absolute error is at most 40u, the test requires q1, q2 > 0.05, so the relative error is at most 800u < 2^-30. The remainder constants of T are multiplied by 1.001. So the inequalities in 5.1, 5.4 and 5.5 hold for the exact numbers that the computed ones represent. In the table, the row for c_{mn} bounds the error of c relative to its definition with the computed value sig.

### 7.4 Positive definiteness
Let H be the computed symmetric n x n matrix, |H - H_exact| <= eps (2-norm). Put delta = eps + 8(n+50)u, and let H' be the computed value of H - 3 delta I (its error is diagonal and at most u|H'_{ii}|). A Cholesky routine returns a lower triangular L. Nothing is assumed about L. The program computes E_ = L L^T - H' and
  res = 1.01 |E_|_Frobenius + 1.01(n+3)u max_i (|L||L|^T 1)_i + 4u max_i sum_j |H'_{ij}|.
By 7.2 (iii) the error of the computed product L L^T is at most gamma_n |L||L|^T entrywise, so its 2-norm is at most the second term. The third term covers the rounding in H', and the factor 1.01 the subtraction in E_ and the computation of the norm. So |L L^T - (H - 3 delta I)| <= res in the 2-norm, for the exact matrices L L^T and H - 3 delta I, and
  H_exact >= H - eps >= L L^T + 3 delta - res - eps >= 3 delta - res - eps.
The node is accepted only if eps + res < 3 delta. Then H_exact is positive definite. If the routine reports a failure, or if a number is not finite, the node is rejected.

### 7.5 Fail-closed organisation
Each certificate is one process. It writes its output file only after all its inequalities have been proved. Any exception, NaN, failed side condition or rejected node or box ends the process with a non-zero status. `run_moderate.py` removes old outputs first, checks every exit status, records the SHA-256 of all programs with every output, and refuses outputs made by other versions or whose records are not exactly those that the table of section 8 prescribes for the task (`records`). A certificate deletes an old output file of its own at the start. With `--part K/L` status 0 refers only to the certificates of that part. A result file alone is no evidence; the evidence is the exit status of a complete run from nothing. It writes `moderate_field.json` and returns status 0 only if all certificates are present and the coverage check succeeds.

The hashes belong to the files next to `run_moderate.py`. They are the files that are executed if Python imports from that directory first and finds no compiled copies there. So the run must be made without the variable PYTHONSAFEPATH and without a directory `__pycache__` next to the programs. The script `replay.py` of the full proof ensures both: it runs fresh copies of the programs and removes all variables PYTHON*.

## 8. Input table and coverage

`tables.py` contains all parameters: 18 pieces of the B-axis with end points
  0, 10, 20, 30, 40, 50, 60, 70, 80, 90, 100, 108, 116, 120, 124, 128, 132, 136, 140.5
and, for each piece, the numbers E and kappa, mode sets, step sizes, and the parameters of the scalar boxes. The g-axis is cut at 0, 13/128, 29/128, 45/128, 61/128, 77/128 into five ranges, numbered 0 to 4. e = 0.3 throughout.

| mode set | rectangles a x b | N2 | used for |
|---|---|---|---|
| A | 20x16 | 48 | B <= 30 |
| B | 28x22 | 64 | 30-60 |
| C | 36x28 | 96 | 60-90 |
| D / E | 38x34, 56x8, 8x50 / 52x28, 76x8, 20x38 | 120 | 90-116, ranges 0-2 / 3-4 |
| F / H | 40x36, 70x8, 8x60 / 64x32, 90x8, 24x44 | 140 | 116-140.5, ranges 0-2 / 3-4 |

The parameters of the 18 pieces. A single entry for eta or Delta holds for all five g-ranges. "Box" is the half width in B of the scalar boxes; M and J belong to 6.1 (J for Lemma 6.6), r_0 to Lemma 6.7.

| B | E | kappa, even sector, ranges 0 to 4 | kappa, odd sector, ranges 0 to 4 | eta | Delta | box | M | J | r_0 |
|---|---|---|---|---|---|---|---|---|---|
| 0-10 | 19.9 | 29 28 26 23 19 | none (w = 0) | 1/2 | 1/128 1/64 1/64 1/64 1/64 | 1/2 | 24 | 5 | 2e-7 |
| 10-20 | 11.4 | 21 20 19 18 16 | none (w = 0) | 1/2 | 1/128 1/64 1/64 1/64 1/64 | 1/2 | 24 | 5 | 2e-7 |
| 20-30 | 5.88 | 14 14 13 13 12 | none (w = 0) | 1/2 | 1/128 1/64 1/64 1/64 1/64 | 1/2 | 24 | 5 | 2e-7 |
| 30-40 | 2.70 | 8.9 8.9 8.9 8.9 8.9 | none (w = 0) | 1/2 | 1/128 1/64 1/64 1/64 1/64 | 1/2 | 24 | 5 | 2e-7 |
| 40-50 | 1.10 | 5.0 5.0 5.1 5.3 5.5 | none (w = 0) | 1/4 | 1/128 1/64 1/64 1/64 1/64 | 1/2 | 24 | 5 | 2e-7 |
| 50-60 | 0.408 | 2.5 2.5 2.6 2.8 3.1 | none (w = 0) | 1/4 | 1/128 1/64 1/64 1/64 1/64 | 1/2 | 24 | 5 | 2e-7 |
| 60-70 | 0.139 | 1.1 1.1 1.2 1.4 1.6 | 3.6 3.6 3.7 3.9 4.2 | 1/4 | 1/128 1/64 1/64 1/64 1/64 | 1/2 | 32 | 5 | 1e-7 |
| 70-80 | 0.0445 | 0.49 0.50 0.54 0.63 0.78 | 1.7 1.7 1.8 2.0 2.2 | 1/4 | 1/128 1/64 1/64 1/64 1/64 | 1/2 | 32 | 5 | 1e-7 |
| 80-90 | 0.0136 | 0.19 0.19 0.21 0.26 0.35 | 0.76 0.78 0.83 0.94 1.1 | 1/4 | 1/128 1/64 1/64 1/64 1/64 | 1/2 | 32 | 5 | 1e-7 |
| 90-100 | 3.99e-3 | 0.070 0.071 0.081 0.10 0.14 | 0.31 0.32 0.35 0.41 0.52 | 1/8 | 1/128 1/64 1/64 1/64 1/64 | 1/2 | 32 | 5 | 1e-7 |
| 100-108 | 1.14e-3 | 0.030 0.029 0.034 0.046 0.070 | 0.14 0.15 0.16 0.20 0.27 | 1/8 | 1/128 1/64 1/64 1/64 1/64 | 1/2 | 40 | 5 | 1e-7 |
| 108-116 | 4.13e-4 | 0.012 0.010 0.012 0.018 0.031 | 0.067 0.067 0.076 0.096 0.13 | 1/8 | 1/128 1/64 1/64 1/64 1/64 | 1/2 | 40 | 5 | 1e-7 |
| 116-120 | 1.48e-4 | 8.1e-3 7.9e-3 9.7e-3 0.013 0.023 | 0.045 0.046 0.053 0.068 0.099 | 1/8 | 1/256 1/128 1/128 1/128 1/128 | 1/4 | 40 | 5 | 1e-7 |
| 120-124 | 8.78e-5 | 5.0e-3 4.7e-3 5.9e-3 8.8e-3 0.015 | 0.029 0.030 0.035 0.046 0.069 | 1/8 | 1/256 1/128 1/128 1/128 1/128 | 1/4 | 40 | 5 | 1e-7 |
| 124-128 | 5.22e-5 | 3.2e-3 3.3e-3 4.1e-3 6.1e-3 0.011 | 0.019 0.020 0.023 0.031 0.049 | 1/16 1/16 1/8 1/8 1/8 | 1/256 | 1/4 | 40 | 5 | 1e-7 |
| 128-132 | 3.09e-5 | 1.9e-3 2.0e-3 2.5e-3 3.8e-3 7.3e-3 | 0.012 0.013 0.015 0.021 0.034 | 1/16 1/16 1/8 1/8 1/8 | 1/256 | 1/4 | 40 | 5 | 1e-7 |
| 132-136 | 1.83e-5 | 1.1e-3 1.2e-3 1.4e-3 2.3e-3 4.7e-3 | 8.1e-3 8.5e-3 0.010 0.014 0.023 | 1/16 1/16 1/8 1/8 1/8 | 1/256 | 1/4 | 48 | 6 | 1e-7 |
| 136-140.5 | 1.08e-5 | 5.6e-4 6.0e-4 7.2e-4 1.2e-3 2.8e-3 | 4.9e-3 5.1e-3 6.1e-3 8.8e-3 0.015 | 1/16 1/16 1/8 1/8 1/8 | 1/256 | 1/4 | 48 | 6 | 1e-7 |

There are 180 gap certificates (18 pieces, 5 g-ranges, 2 sectors), each proving (5.1) at all nodes, and 18 scalar certificates (one per piece). For B <= 60 the odd sector uses w = 0, kappa = 0 (Lemma 5.1 (b)). In all other cases kappa is taken from the table. A scalar certificate cuts its piece into boxes of half width eta = 1/2 (B <= 116) or 1/4 (B >= 116). For each box it proves (6.1), Lemma 6.7 for the even sector in range 0, and Lemma 6.6 for the even sector in ranges 1 to 4 and, if B >= 60, for the odd sector in all ranges. In ranges 1 to 4 the g-range is halved into two boxes. I = 3, J = 8 in Lemma 6.7, p = 8 in 6.4.

*Coverage* (`coverage` in `run_moderate.py`, exact rational arithmetic on the end points in the output files). For each sector let the good rectangles be
- the scalar boxes (Lemma 6.6 or 6.7) for which there is a gap certificate of the same sector whose rectangle contains the box, with kappa at least the value used, the same E and, for Lemma 6.7, g1 = 0 and the same Delta, and for which (6.1) was proved on the same B-interval with the same E;
- the gap certificates with w = 0, if the B-intervals on which (6.1) was proved with an E not larger than theirs cover their B-interval.
On each good rectangle, (2.1) holds in that sector (g > 0). The program checks that the good rectangles of each sector cover [0,140.5] x [0,3/5]: it cuts the region at all end points that occur and tests that each elementary closed cell lies in one good rectangle. The remaining hypotheses (the function `transition`, theta < 1, c_{mn} > 0, q1, q2 > 0, kappa' > 0) are tested inside each certificate before it writes its record.

**Proof of Theorem 1.1.** The run described in section 9 ended with status 0. So all hypotheses of Proposition 5.5 and of Lemmas 6.6 and 6.7 hold as listed, and the good rectangles cover the region in both sectors. By 2.4, (2.1) holds for 0 <= B <= 140.5, 0 < g <= 3/5, which by 2.1 and 2.2 is the claim for 0 < t <= ln sqrt 2. For t = 0 there is nothing to prove. QED

## 9. Results

Command: `python3 run_moderate.py --jobs 4 --out DIR`. All 198 certificates ended with status 0; no node and no box was rejected; the coverage check succeeded. Total CPU time of the certificates: 4417 s (longest certificate: 287 s; wall time 19 minutes with 4 processes; about 0.5 GB per process). Machine: Apple arm64, Python 3.14.4, numpy 2.5.5 with the Accelerate BLAS, scipy 1.18.1, python-flint 0.9.0. An earlier run of the same computation gave the same 2775 records.

`DIR/moderate_field.json` lists all 2775 records (180 gap rectangles, 2430 scalar boxes, 165 intervals for (6.1)) with exact end points and parameters. It contains no times and no computed margins. Margins are in `DIR/margins.log`; the following table is made from it. For each piece and sector:
- column "matrix": the smallest value of (smallest eigenvalue of the scaled matrix H) / eps, over the four corner nodes of each of the five rectangles, with its position (b,g). The eigenvalue is computed without error control and serves only as information; the proof for every node is 7.4.
- column "ratio": the largest Z^2/(kappa' q), i.e. max Z_c^2/(kappa' q_c) in Lemma 6.6, and max(Z^2/(kappa' q_2), Z_0^2/(kappa' q_0)) in Lemma 6.7. It must be <= 1. In brackets the g-range and B_0.
- column "q-ratio": the largest tau-value over kappa' x_low^2. It must be < 1.

| B | E | sector | nodes | matrix (information only, corner nodes only) | boxes | ratio | q-ratio |
|---|---|---|---|---|---|---|---|
| 0-10 | 19.9 | even | 550 | 7.7e+08 (10, 0.602) | 90 | 0.27 (4, 0.5) | 0.21 |
| 0-10 | 19.9 | odd | 550 | 2.0e+09 (10, 0.602) | 0 | - | - |
| 10-20 | 11.4 | even | 550 | 6.1e+08 (20, 0.602) | 90 | 0.30 (4, 10.5) | 0.24 |
| 10-20 | 11.4 | odd | 550 | 1.4e+09 (20, 0.602) | 0 | - | - |
| 20-30 | 5.88 | even | 550 | 1.1e+08 (30, 0.602) | 90 | 0.34 (4, 20.5) | 0.26 |
| 20-30 | 5.88 | odd | 550 | 7.4e+08 (30, 0.102) | 0 | - | - |
| 30-40 | 2.70 | even | 550 | 5.4e+07 (40, 0.602) | 90 | 0.35 (4, 30.5) | 0.26 |
| 30-40 | 2.70 | odd | 550 | 4.6e+08 (40, 0.102) | 0 | - | - |
| 40-50 | 1.10 | even | 1050 | 2.7e+07 (50, 0.352) | 90 | 0.37 (4, 40.5) | 0.27 |
| 40-50 | 1.10 | odd | 1050 | 1.8e+08 (50, 0.000) | 0 | - | - |
| 50-60 | 0.408 | even | 1050 | 2.1e+07 (60, 0.000) | 90 | 0.39 (4, 50.5) | 0.27 |
| 50-60 | 0.408 | odd | 1050 | 6.1e+07 (60, 0.000) | 0 | - | - |
| 60-70 | 0.139 | even | 1050 | 6.4e+06 (70, 0.000) | 90 | 0.41 (4, 60.5) | 0.27 |
| 60-70 | 0.139 | odd | 1050 | 3.8e+07 (70, 0.000) | 90 | 0.54 (4, 60.5) | 0.47 |
| 70-80 | 0.0445 | even | 1050 | 5.2e+06 (80, 0.000) | 90 | 0.42 (4, 70.5) | 0.26 |
| 70-80 | 0.0445 | odd | 1050 | 1.4e+07 (80, 0.000) | 90 | 0.56 (4, 70.5) | 0.46 |
| 80-90 | 0.0136 | even | 1050 | 1.8e+06 (90, 0.000) | 90 | 0.44 (4, 80.5) | 0.26 |
| 80-90 | 0.0136 | odd | 1050 | 6.4e+06 (90, 0.102) | 90 | 0.57 (4, 80.5) | 0.44 |
| 90-100 | 3.99e-3 | even | 2050 | 5.6e+05 (100, 0.102) | 90 | 0.49 (4, 90.5) | 0.28 |
| 90-100 | 3.99e-3 | odd | 2050 | 1.5e+06 (100, 0.102) | 90 | 0.58 (4, 90.5) | 0.42 |
| 100-108 | 1.14e-3 | even | 1650 | 2.0e+05 (108, 0.102) | 72 | 0.43 (4, 100.5) | 0.23 |
| 100-108 | 1.14e-3 | odd | 1650 | 7.7e+05 (108, 0.102) | 72 | 0.52 (4, 100.5) | 0.36 |
| 108-116 | 4.13e-4 | even | 1650 | 5.0e+04 (116, 0.102) | 72 | 0.48 (4, 108.5) | 0.24 |
| 108-116 | 4.13e-4 | odd | 1650 | 2.8e+05 (116, 0.102) | 72 | 0.58 (4, 108.5) | 0.37 |
| 116-120 | 1.48e-4 | even | 1615 | 3.4e+04 (120, 0.102) | 72 | 0.31 (4, 116.25) | 0.15 |
| 116-120 | 1.48e-4 | odd | 1615 | 1.5e+05 (120, 0.000) | 72 | 0.38 (4, 116.25) | 0.24 |
| 120-124 | 8.78e-5 | even | 1615 | 2.0e+04 (124, 0.102) | 72 | 0.33 (4, 120.25) | 0.16 |
| 120-124 | 8.78e-5 | odd | 1615 | 9.2e+04 (124, 0.102) | 72 | 0.39 (4, 120.25) | 0.24 |
| 124-128 | 5.22e-5 | even | 3663 | 1.0e+04 (128, 0.000) | 72 | 0.31 (4, 124.25) | 0.15 |
| 124-128 | 5.22e-5 | odd | 3663 | 6.2e+04 (128, 0.000) | 72 | 0.39 (4, 124.25) | 0.24 |
| 128-132 | 3.09e-5 | even | 3663 | 6.3e+03 (132, 0.000) | 72 | 0.33 (4, 128.25) | 0.15 |
| 128-132 | 3.09e-5 | odd | 3663 | 3.3e+04 (132, 0.102) | 72 | 0.40 (4, 128.25) | 0.24 |
| 132-136 | 1.83e-5 | even | 3663 | 3.4e+03 (136, 0.102) | 72 | 0.35 (4, 132.25) | 0.16 |
| 132-136 | 1.83e-5 | odd | 3663 | 2.1e+04 (136, 0.000) | 72 | 0.42 (4, 132.25) | 0.25 |
| 136-140.5 | 1.08e-5 | even | 4101 | 1.6e+03 (140.5, 0.000) | 81 | 0.41 (4, 136.25) | 0.18 |
| 136-140.5 | 1.08e-5 | odd | 4101 | 1.2e+04 (140.5, 0.000) | 81 | 0.46 (4, 136.25) | 0.26 |

Total: 62240 matrix nodes and 2430 scalar boxes. The largest ratio is 0.58, in the odd sector at g near 0.6 and B near 90 and 108. In Lemma 6.7 (165 boxes, the region near g = 0) the largest ratio is 0.141, at B_0 = 140.25. The smallest matrix margin is 1.6 * 10^3 times the allowance, at B = 140.5, g = 0, even sector.

## 10. External facts used

1. The functions e_m(x) e_n(y) are a complete orthonormal system of L^2(Q), they are the Dirichlet eigenfunctions of the Laplacian on Q, and the expansion of a function of H^1_0(Q) converges in H^1. C_c^infty(Q) is dense in H^1_0(Q).
2. Error of piecewise linear interpolation: at most (Delta^2/8) max|f''|.
3. Cauchy's estimate for Taylor coefficients.
4. The recurrence, the parity, the values at +-1, the orthogonality and the derivative formula of the Legendre polynomials.
5. If 0 <= A <= A' and 0 <= C <= C' (symmetric matrices), then A (x) C <= A' (x) C'.
6. Rounding: the model 7.2, including the classical componentwise bound for matrix products (Higham, cited there); correctness of the ball arithmetic of Arb (F. Johansson, *Arb: efficient arbitrary-precision midpoint-radius interval arithmetic*, IEEE Trans. Comput. 66 (2017), 1281-1292) as used through python-flint.

The SHA-256 of the programs of the run are in `moderate_field.json`.
