# The square minimises the magnetic Dirichlet ground state energy among rectangles of equal area

## 0. Statement and structure

For p, q > 0 let Omega_{p,q} = (-p/2, p/2) x (-q/2, q/2). For real B let A be a smooth vector potential on the closed rectangle with curl A = d_x A_2 - d_y A_1 = B. Let lambda_1^B(Omega) be the lowest eigenvalue of the self-adjoint operator (-i grad - A)^2 with Dirichlet conditions, defined by the closed form h[u] = int |(-i grad - A)u|^2 on H^1_0(Omega). It does not depend on the choice of A: two choices differ by a gradient grad f, and multiplication by e^{if} is a unitary map between the two forms.

**Theorem.** For every a > 0 and every real B,
  lambda_1^B(Omega_{a,1/a}) >= lambda_1^B(Omega_{1,1}).      (T)

This is Conjecture 1 of D. Krejcirik, *Is the optimal magnetic rectangle a square?* (arXiv:2508.16152). Equality for a != 1 is not discussed here.

**Structure of the proof.** Write a = e^t and lambda(B,t) = lambda_1^B(Omega_{e^t, e^{-t}}).
- Section 1: by symmetry it is enough to take B >= 0 and t >= 0.
- Section 2: (T) holds for t >= ln sqrt 2 and every B (short analytic proof).
- `moderate/moderate_field.md` proves
  - (M) lambda(B,t) >= lambda(B,0) for 0 <= B <= 140.5 and 0 <= t <= ln sqrt 2.
- `large/large_field.md` proves
  - (L) lambda(B,t) >= lambda(B,0) for B >= 140 and 0 <= t <= ln sqrt 2.
- Section 3: these regions cover everything.

(M) and (L) are computer-assisted. Each uses finitely many inequalities between explicitly given numbers, which programs verify with rigorous error bounds. The programs belong to the proof. They are in the directories `moderate/` and `large/`; `replay.py --out DIR` runs both computations from nothing and ends with status 0 only if every inequality and both coverage checks succeed. **No step of this proof has been verified in Lean.** The simplicity of lambda_1^B(Omega_{1,1}) is not assumed anywhere; where simplicity is used (in `large/large_field.md`), it is proved there.

## 1. Reductions

**Common operator.** Let Q = (-1/2, 1/2)^2 and use the symmetric gauge A = (B/2)(-y, x). Put P_1 = -i d_x + B y/2 and P_2 = -i d_y - B x/2 on Q. The map (Uu)(x,y) = u(e^t x, e^{-t} y) from L^2(Omega_{e^t,e^{-t}}) to L^2(Q) is unitary, because the Jacobian is 1. It maps H^1_0 onto H^1_0(Q). Since the product xy-scaling e^t e^{-t} = 1 leaves B unchanged, it turns the form into
  h_t[u] = e^{-2t} ||P_1 u||^2 + e^{2t} ||P_2 u||^2,  u in H^1_0(Q).      (1.1)
So lambda(B,t) = inf { h_t[u] : u in H^1_0(Q), ||u|| = 1 }. The infimum is attained, because H^1_0(Q) is compactly embedded in L^2(Q).

**B -> -B.** The map u -> conj(u) turns the form with field B into the form with field -B. So lambda(-B,t) = lambda(B,t).

**t -> -t.** Let (Ru)(x,y) = u(-y,x), a unitary map of L^2(Q) that preserves H^1_0(Q). A direct computation gives R P_1 = -P_2 R and R P_2 = P_1 R. Hence ||P_1 R u|| = ||P_2 u|| and ||P_2 R u|| = ||P_1 u||, so h_t[Ru] = h_{-t}[u] and lambda(B,-t) = lambda(B,t).

Therefore it suffices to prove (T) for B >= 0 and t >= 0. For t = 0 there is nothing to prove.

## 2. The case a >= sqrt 2, every B

For beta >= 0 let nu(beta) be the lowest eigenvalue of -d^2/dy^2 + beta^2 y^2 on (-1/2,1/2) with Dirichlet conditions. For an interval of length b centred at 0 the lowest eigenvalue of -d^2/dy^2 + B^2 y^2 is n(b) := b^{-2} nu(B b^2), by scaling. By domain monotonicity n(b) decreases when b increases.

**Lemma 2.1 (lower bound).** lambda_1^B(Omega_{a,1/a}) >= n(1/a).

*Proof.* Use the gauge A = (-By, 0) and put b = 1/a. Let u be in C_c^infty(Omega_{a,b}), extended by zero to R^2, and let u_k(y) be its unitary Fourier transform in x. Each u_k is smooth with support in (-b/2, b/2), and
  h[u] = int dk int dy ( |u_k'(y)|^2 + (By + k)^2 |u_k(y)|^2 ).
Fix k and let w(z) = |u_k(z - k/B)| for B > 0. Then w is Lipschitz, supported in an interval of length b, and the inner integral is at least int |w'|^2 + B^2 z^2 w^2 dz. Let w* be the symmetric decreasing rearrangement of w about z = 0. It is supported in [-b/2, b/2], int w*^2 = int w^2, int |w*'|^2 <= int |w'|^2 (Polya-Szego inequality), and int z^2 w*^2 <= int z^2 w^2, because z^2 is symmetric increasing. So the inner integral is at least n(b) int |u_k|^2 dy. Integrate over k. C_c^infty is dense in H^1_0. For B = 0 the claim is immediate, since then the inner integral is at least int |u_k'|^2 >= n(b) int |u_k|^2. QED

**Lemma 2.2 (upper bound).** lambda_1^B(Omega_{1,1}) <= n(1/sqrt 2).

*Proof.* Use the gauge A = (B/2)(-y,x). For real u the cross terms vanish and h[u] = int |grad u|^2 + (B^2/4)(x^2 + y^2) u^2. With u = f(x)f(y), f the normalised ground state for nu(B/2), this equals 2 nu(B/2) = n(1/sqrt 2), because b = 1/sqrt 2 has b^{-2} = 2 and B b^2 = B/2. QED

**Proposition 2.3.** (T) holds for every B >= 0 and every a >= sqrt 2.

*Proof.* 1/a <= 1/sqrt 2, so lambda_1^B(Omega_{a,1/a}) >= n(1/a) >= n(1/sqrt 2) >= lambda_1^B(Omega_{1,1}). QED

*Attribution.* Both bounds are in arXiv:2508.16152: Lemma 2.2 is its display (29) at a = 1, and Lemma 2.1 is in its Remark 2. Only the combination is added here.

## 3. The regions cover everything

Let B >= 0 and t >= 0.
1. t >= ln sqrt 2: Proposition 2.3.
2. 0 <= t <= ln sqrt 2 and 0 <= B <= 140.5: (M).
3. 0 <= t <= ln sqrt 2 and B >= 140: (L).

With Section 1 this proves (T) for all real B and all a > 0. QED
