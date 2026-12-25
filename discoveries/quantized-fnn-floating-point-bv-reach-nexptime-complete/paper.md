# Bit-Vector Reachability for Floating-Point Neural Networks Is NEXPTIME-Complete for Effective Arithmetic

**Slug:** `quantized-fnn-floating-point-bv-reach-nexptime-complete` · **Category:** `Research Result` · **Published:** `2026-12-25` · **Version:** `1.0.0`

## Abstract

Alsmann, Lange and Sälzer study $\mathrm{REACH}(\mathcal F,\mathrm{BV})$. The input is a feedforward ReLU network with rational parameters, a floating-point format whose mantissa width $p$ and exponent width $E$ are written in binary, and two bit-vector (BV) formulas $\varphi_1,\varphi_2$. The question is whether some input has a bit pattern satisfying $\varphi_1$ and an output, computed in the format, whose bit pattern satisfies $\varphi_2$. They prove membership in NEXPTIME, cite PSPACE-hardness from Henzinger, Lechner and Žikelić, and ask whether the alignment of mantissas in floating-point addition can be exploited for a matching NEXPTIME lower bound. We show that it can. A polynomial-time reduction from exponential square tiling produces one-layer networks with small integer weights. Adding an exact power of two to an input shifts the input's mantissa by a data-dependent amount, and BV constraints on the shifted words check the horizontal and vertical tiling constraints. The reduction is correct for every arithmetic that returns the exact result whenever it is representable, for every summation order, for both readings of the bit order of BV literals, for biased exponent encodings (the IEEE-754 bias and the minimum-exponent bias) and for every exponent encoding that writes nonnegative exponents in plain binary. The correctness of four reductions and their size bounds are machine-checked in Lean 4, with only the standard axioms. Together with the cited membership result this gives NEXPTIME-completeness for every fixed language whose arithmetic, parameter quantization and exponent codec are computable in polynomial time and whose per-neuron summation orders are computable in polynomial time from the instance. Completeness holds only for such effective arithmetic and codecs (and effective summation orders): for a non-effective exponent codec family the problem is undecidable. The polynomial running time, the hardness of the tiling problem and the membership result are not formalized.

## 1. Problem, Prior Work, and Contribution

### 1.1 Problem statement

A network with rational weights is evaluated in a floating-point arithmetic $\mathbb F_{p,E}$. Every addition and multiplication is rounded, and the format $(p,E)$ is part of the input, written in binary. Inputs and outputs are read as bit strings (sign, exponent field, mantissa). A BV formula is a Boolean combination of equalities between terms built from variables, literals and bitwise NOT, AND and OR. $\mathrm{REACH}(\mathcal F,\mathrm{BV})$ asks whether there is an input $x\in\mathbb F^d$ whose words satisfy $\varphi_1$ such that the words of the network output satisfy $\varphi_2$ [1]. Because the word length $1+E+p$ is exponential in the input size, a witness can have exponential length.

### 1.2 Closest prior work

Henzinger, Lechner and Žikelić [2] proved that verifying quantized networks against bit-vector specifications is PSPACE-hard (Theorem 1 of the technical report, by reduction from TQBF; the networks use fixed-point arithmetic whose bit width is given in binary). They remark that an upper bound for their problem is NEXP and that closing the gap is open.

Alsmann, Lange and Sälzer [1] define the problem family used here. In their Section 2 (rewritten in our notation, with $E$ the exponent width) a floating-point arithmetic is a set of values $(-1)^s(1+k/2^p)2^{e}$ with $-(2^{E-1}-2)\le e\le 2^{E-1}-1$ and $0\le k\le 2^p-1$, together with a rounding mode $r$, and operations are $x\circ_{\mathbb F}y=r(x\circ y)$. BV literals are interpreted as $\mathrm{enc}_\ell(c)$, "the $\ell$-bit binary representation of $c$". Their Theorem 9 shows that $\mathrm{REACH}(\mathcal F,\mathrm{BV})$ is PSPACE-complete for fixed-point arithmetic and for floating-point arithmetic with constant exponent width. Their Proposition 14 shows membership in NEXPTIME for general floating-point arithmetic, by guessing an exponentially long witness and checking it in polynomial time. In Section 5 they explain that floating-point addition must align mantissas, so a finite automaton reading the numbers bitwise "would need to buffer $O(\delta)$ bits", where $\delta$ is the exponent difference, which gives an automaton description of exponential size when the widths are written in binary; they leave open whether another route gives a PSPACE upper bound. Their Table 1 lists general floating point as "PSPACE-hard, $\in$ NEXPTIME", and their Section 6 states: "It remains open whether this need for alignment can be exploited to show a matching NEXPTIME lower bound for this case."

The source problem is a tiling problem. Van Emde Boas [3] surveys master reductions from Turing machine computations to tiling problems, including the NP-completeness of bounded square tiling, where the side of the square is proportional to the running time. Schwarzentruber [4, Theorem 3] lists the exponential analogue: tiling a $2^n\times2^n$ square with $n$ in unary, a given corner tile and white boundary colours is NEXPTIME-complete. Our source variant has a first-row prefix and no boundary constraints, and Section 4.6 sketches the adaptation.

### 1.3 Summary of contributions

- **Reduction correctness (`T1`–`T4`, machine-checked).** Four explicit reductions from exponential square tiling with a first-row prefix to $\mathrm{REACH}(\mathcal F,\mathrm{BV})$, one for each combination of literal bit order (least or most significant bit first) and exponent encoding (biased, or unsigned with an arbitrary extension to negative exponents). Each is correct for every arithmetic that is exact on representable results and for every summation order.
- **Size bounds (`T5`, machine-checked).** The produced instances have size $O((T+m+n)^3)$ and literals of $O(n)$ bits, or literals at most $3$ for most-significant-bit-first literals.
- **Hardness (`T6`, analytical).** For every fixed literal order, codec family, arithmetic family and summation convention covered by `T1`–`T4`, the problem is NEXPTIME-hard.
- **Completeness (`T7`, analytical with a cited upper bound).** For each such language whose arithmetic, quantization, codec and summation orders are effective, the problem is NEXPTIME-complete, and it is not in PSPACE unless PSPACE = NEXPTIME. This answers the question of [1, Section 6].
- **Limit of completeness (`N1`, analytical).** For a non-effective unsigned exponent codec family, the problem is undecidable, so completeness cannot be claimed for every codec family.

The idea of using alignment for a lower bound is the one suggested in [1]. The reductions are new.

## 2. Setup, Definitions, and Assumptions

**Floating-point values.** A format is a pair $(p,E)$ with $E\ge2$. Let $e_{\min}=-(2^{E-1}-2)$ and $e_{\max}=2^{E-1}-1$. The value set $\mathbb F_{p,E}$ consists of $0$ and the numbers $(-1)^s2^e(1+k/2^p)$ with $s\in\{0,1\}$, $e_{\min}\le e\le e_{\max}$ and $0\le k<2^p$. A nonzero value determines $(s,e,k)$. We write $m_j(x)$ for the mantissa bit of weight $2^{-j}$, that is, bit $p-j$ of $k$, for $1\le j\le p$. In Lean this type is `FZS`, with well-formedness predicate `FZS.wf`.

**Exponent codecs and words.** A codec of width $E$ is an injective map $\kappa:[e_{\min},e_{\max}]\to[0,2^E)$ (`ExpEnc`). The word of $x$ has length $\ell=1+E+p$. Position $0$ holds the sign. Position $i\in[1,E]$ holds bit $i-1$ of $\kappa(e)$, least significant first, as in the float word $s\,e_0\cdots e_{E-1}m_1\cdots m_p$ of [1, Section 5]. Position $E+j$ holds $m_j$. The value $0$ has the all-zero word. We use two classes of codecs.

- *Biased* codecs $\beta_c$ for $c\in\{1,2\}$ (`biasedEnc`): $\beta_c(e)=e+2^{E-1}-c$. For $c=1$ this is the IEEE-754 bias. For $c=2$ the smallest exponent $e_{\min}$ has code $0$.
- *Unsigned-extended* codecs (`UnsignedExtEnc`): $\kappa(e)=e$ for $0\le e<2^{E-1}$, and $\kappa(e)\ge2^{E-1}$ for $e<0$. This class contains two's complement, sign-magnitude and one's complement on the exponent field, and every other injective placement of the negative exponents in the upper half.

**BV formulas.** Terms are $x\mid c\mid{\sim}t\mid t\,\&\,t\mid t\,|\,t$, with variables $x$ and natural-number literals $c$. Formulas are $t_1=t_2$, $\neg\varphi$ and $\varphi\wedge\psi$. Terms are evaluated bitwise over positions $0,\dots,\ell-1$, and an equality holds when the two sides agree at every position. A literal is read in one of two ways. Under *LSB-first* literals, position $i$ carries bit $i$ of $c$ (`Term.ev`). Under *MSB-first* literals, position $i$ carries bit $\ell-1-i$ of $c$ (`Term.evMSB`). Reference [1] does not fix this order, and we treat both. We abbreviate $A\oplus B=(A\,\&\,{\sim}B)\,|\,({\sim}A\,\&\,B)$. For a term $L$, the formula $A\equiv_LB$ stands for $(A\,|\,L)=(B\,|\,L)$, which says that $A$ and $B$ agree at every position where $L$ is $0$.

**Admissible arithmetic.** An admissible arithmetic for $(p,E)$ (`SignedArith`) consists of three arbitrary functions $\mathrm{add}$, $\mathrm{mul}$ and $\mathrm{quant}$. The only requirements are these: $\mathrm{add}(x,y)=z$ whenever $x,y,z\in\mathbb F_{p,E}$ and $x+y=z$ exactly; $\mathrm{mul}(x,y)=z$ under the same condition with $x\cdot y=z$; and $\mathrm{quant}(c)=z$ whenever the integer $c$ equals $z\in\mathbb F_{p,E}$. On inexact operations the result is unconstrained, and it may be any value, including one with a negative sign or a negative exponent. Every map $x\circ_{\mathbb F}y=r(x\circ y)$ with a rounding mode $r$ that fixes representable values is admissible. For `T4` the arithmetic must also quantize the bias $1/2$ exactly (`SignedArithH`). This is automatic for a rounding mode that fixes representable values, because $1/2=2^{-1}\in\mathbb F_{p,E}$ when $E\ge3$.

**Networks and neurons.** All networks here have one layer. Output $v$ is a neuron with integer weights $w_1,\dots,w_d$, a bias $b$ (an integer, or $1/2$ for one neuron in `T4`) and a summation order $\pi_v$, which is a permutation of the $d$ inputs. It computes
$$a_0=\mathrm{quant}(0),\quad a_t=\mathrm{add}\bigl(a_{t-1},\mathrm{mul}(\mathrm{quant}(w_{\pi_v(t)}),x_{\pi_v(t)})\bigr),\quad y_v=\mathrm{relu}\bigl(\mathrm{add}(a_d,\mathrm{quant}(b))\bigr),$$
where $\mathrm{relu}$ maps values with sign $1$ to $0$ and leaves other values unchanged. Each neuron may use its own order. The bias is added last.

**Instances.** An instance is $(p,E,d,\varphi_1,\mathcal N,\varphi_2)$, with $p$ and $E$ in binary. Variable $v$ of $\varphi_1$ denotes the word of input $x_v$, and variable $v$ of $\varphi_2$ denotes the word of output $y_v$. Given a codec, a literal order, an admissible arithmetic and summation orders, the instance is *satisfiable* if some $x\in\mathbb F_{p,E}^d$ makes $\varphi_1$ true on the input words and $\varphi_2$ true on the output words. In Lean this is `Inst.SatSignedLSB` for LSB-first literals and `InstMSB.SatSignedMSB` or `InstGH.SatSignedMSB` for MSB-first literals.

**Tiling.** A tiling instance (`TilingInst`) is $I=(T,n,H,V,\mathit{init})$, with tile types $0,\dots,T-1$, relations $H,V\subseteq[T]^2$ and a prefix $\mathit{init}=(t_0,\dots,t_{m-1})$. Let $W=2^n$ and $N=W^2$. The instance is well formed (`I.wf`) if $m\le W$ and every $t_c<T$. It is solvable (`I.Solvable`) if there is $\tau:[W]\times[W]\to[T]$ with $\tau(0,c)=t_c$ for $c<m$, $(\tau(r,c),\tau(r,c+1))\in H$ whenever $c+1<W$, and $(\tau(r,c),\tau(r+1,c))\in V$ whenever $r+1<W$. For complexity statements the relations are given as explicit $T\times T$ tables and $n$ in unary, so the input length is at least $T^2+n+m$.

**Languages and effectiveness.** A *language* fixes a literal order, a codec for every width, an admissible arithmetic for every format, and a convention that assigns a summation order to every neuron of every instance. It is *effective* if the arithmetic operations on representable operands, the quantization of the instance parameters, and the codec and its inverse are computable in time polynomial in the word length $1+E+p$ and the parameter sizes, and if the summation order of every neuron is computable from the instance in polynomial time (for example, a fixed canonical order such as the order of the inputs). For example, round-to-nearest-even or round-toward-zero (with a fixed polynomial-time treatment of overflow), together with a biased codec, two's complement, sign-magnitude or one's complement, and summation in input order, gives an effective language. The condition on orders is needed because rounded addition is not associative: under round-to-nearest-even in the format $(1,E)$ with $E\ge3$, summing $1,\tfrac14,\tfrac14$ in this order gives $1$, and in the reverse order gives $\tfrac32$ (Section 4.8).

## 3. Main Results

All four reductions map a tiling instance $I$ to an instance with $W=2^n$, $N=4^n$ and $p_0=N+W$. Their formats are listed below.

| Reduction | Literal order | Codec | $p$ | $E$ |
| :--- | :--- | :--- | :--- | :--- |
| $\mathcal R^{\mathrm{L}}_c$ (`reduceZBiased c`) | LSB-first | $\beta_c$ | $4^n+2^n$ | $2n+3$ |
| $\mathcal R^{\mathrm{L}}$ (`reduceZ`) | LSB-first | unsigned-extended | $4^n+2^n$ | $2n+3$ |
| $\mathcal R^{\mathrm{M}}_c$ (`reduceMSBBiased c`) | MSB-first | $\beta_c$ | $8\cdot4^n-2$ | $2n+4$ |
| $\mathcal R^{\mathrm{M}}$ (`reduceMSBUext`) | MSB-first | unsigned-extended | $4\cdot4^n-2$ | $2n+3$ |

<a id="t1"></a>
### Theorem 1 (`T1`): LSB-first literals, biased codecs

Let $I$ be a well-formed tiling instance and $c\in\{1,2\}$. For every admissible arithmetic for the format $(4^n+2^n,\,2n+3)$ and every choice of per-neuron summation orders, $\mathcal R^{\mathrm L}_c(I)$ is satisfiable under the codec $\beta_c$ with LSB-first literals if and only if $I$ is solvable.

*Verification:* Machine-checked in Lean 4 as `QFnnReach.reduction_correct_lsb_signed_biased` (module `QFnnReachSigned`), standard axioms only.

<a id="t2"></a>
### Theorem 2 (`T2`): LSB-first literals, unsigned-extended codecs

Let $I$ be a well-formed tiling instance. For every unsigned-extended codec of width $2n+3$, every admissible arithmetic for the format $(4^n+2^n,\,2n+3)$ and every choice of summation orders, $\mathcal R^{\mathrm L}(I)$ is satisfiable under that codec with LSB-first literals if and only if $I$ is solvable.

*Verification:* Machine-checked in Lean 4 as `QFnnReach.reduction_correct_lsb_signed_uext` (module `QFnnReachSigned`), standard axioms only.

<a id="t3"></a>
### Theorem 3 (`T3`): MSB-first literals, biased codecs

Let $I$ be a well-formed tiling instance and $c\in\{1,2\}$. For every admissible arithmetic for the format $(8\cdot4^n-2,\,2n+4)$ and every choice of summation orders, $\mathcal R^{\mathrm M}_c(I)$ is satisfiable under $\beta_c$ with MSB-first literals if and only if $I$ is solvable. The input formula is $\mathit{true}$, the output formula uses only the literals $0$, $1$ and $3$, and the network has integer weights in $\{0,1,2,3\}$ and integer biases of absolute value at most $17\cdot2^c$.

*Verification:* Machine-checked in Lean 4 as `QFnnReach.reduction_correct_msb_signed_biased` (module `QFnnReachSignedBiased`), standard axioms only.

<a id="t4"></a>
### Theorem 4 (`T4`): MSB-first literals, unsigned-extended codecs

Let $I$ be a well-formed tiling instance. For every unsigned-extended codec of width $2n+3$, every admissible arithmetic for the format $(4\cdot4^n-2,\,2n+3)$ that quantizes $1/2$ exactly, and every choice of summation orders, $\mathcal R^{\mathrm M}(I)$ is satisfiable under that codec with MSB-first literals if and only if $I$ is solvable. The input formula is $\mathit{true}$ and the output formula uses only the literals $0$, $1$ and $3$. One neuron has bias $1/2$; all other parameters are integers in $\{0,\dots,5\}$.

*Verification:* Machine-checked in Lean 4 as `QFnnReach.reduction_correct_msb_signed_uext_uncond` (module `QFnnReachSignedUextUncond`), standard axioms only. The bounds on the integer parameters are read off the definition of the network and are not a separate Lean theorem.

<a id="t5"></a>
### Theorem 5 (`T5`): Size bounds

Let $S=T+m+n+1$. The size of an instance is $\mathrm{size}(\varphi_1)+\mathrm{size}(\varphi_2)+|\mathcal N|$, where the size of a formula counts $1$ for every operator node ($=$, $\neg$, $\wedge$, ${\sim}$, $\&$, $|$) and $\lfloor\log_2x\rfloor+2$ for every leaf, that is, for every literal or variable index $x$ (with $\lfloor\log_20\rfloor=0$). Weights and biases are not counted (see Section 4.6).

1. For well-formed $I$ and every $c$, $\mathcal R^{\mathrm L}_c(I)$ and $\mathcal R^{\mathrm L}(I)$ have size at most $12000\,S^3$, and every literal is less than $2^{E+1}$, so it touches only the sign and exponent positions.
2. For every $I$ and $c$, every literal of $\mathcal R^{\mathrm M}_c(I)$ is at most $3$, every weight has absolute value at most $3$, every bias has absolute value at most $17\cdot2^c$, $p=2^{E-1}-2$ and $\log_2p\le2n+3$. For well-formed $I$, the size is at most $200000\,S^3$ and $d\le12S$.
3. For every $I$, the largest literal of $\mathcal R^{\mathrm M}(I)$ is at most $3$ and $\log_2p\le2n+2$. For well-formed $I$, the size is at most $100000\,S^3$ and $d\le12S$.

*Verification:* Machine-checked in Lean 4 as `QFnnReach.reduceZBiased_size`, `QFnnReach.reduceZBiased_consts`, `QFnnReach.reduceZ_size`, `QFnnReach.reduceZ_consts`, `QFnnReach.reduceMSBBiased_size`, `QFnnReach.reduceMSBBiased_consts`, `QFnnReach.reduceMSBBiased_log2_p`, `QFnnReach.reduceMSBUext_size`, `QFnnReach.reduceMSBUext_consts` and `QFnnReach.reduceMSBUext_log2_p`, standard axioms only.

<a id="t6"></a>
### Theorem 6 (`T6`): NEXPTIME-hardness

Fix a literal order, a codec family (biased with a fixed $c\in\{1,2\}$, or any unsigned-extended family), an admissible arithmetic family (quantizing $1/2$ exactly) and a summation convention. Then $\mathrm{REACH}(\mathcal F,\mathrm{BV})$ for this language is NEXPTIME-hard under polynomial-time many-one reductions.

*Verification:* Analytical proof in Section 4.6. It combines `T1`–`T5` with the polynomial running time of the reductions and the NEXPTIME-hardness of exponential square tiling with a first-row prefix, neither of which is formalized. The latter is cited for a boundary-constrained variant [4] and adapted to our variant only by the sketch in Section 4.6.

<a id="t7"></a>
### Theorem 7 (`T7`): NEXPTIME-completeness for effective languages

Let a language as in `T6` be effective: its arithmetic operations, parameter quantization, and codec with its inverse are computable in polynomial time, and the summation order of every neuron is computable in polynomial time from the instance (for example, a fixed canonical order). Then $\mathrm{REACH}(\mathcal F,\mathrm{BV})$ for this language is NEXPTIME-complete. In particular, it is not in PSPACE unless PSPACE = NEXPTIME.

*Verification:* Analytical proof in Section 4.7. Membership is Proposition 14 of [1] applied to the fixed language; it is cited, not re-proved. **Completeness holds only for effective arithmetic and codecs**, and it also needs effective summation orders (Section 4.8).

<a id="n1"></a>
### Negative result 1 (`N1`): Non-effective codecs

There is a family of unsigned-extended codecs $(\kappa_E)_{E\ge3}$ such that, for every admissible arithmetic family that quantizes $1/2$ exactly (as every rounding that fixes representable values does), effective or not, $\mathrm{REACH}(\mathcal F,\mathrm{BV})$ with LSB-first literals over this family is undecidable. Hence `T7` cannot be extended to all unsigned-extended codec families, although `T2`, `T4` and `T6` hold for all of them.

*Verification:* Analytical proof in Section 4.8.

## 4. Method, Construction, and Evidence

### 4.1 Evaluation of the neurons used

Every neuron in the four reductions is of one of the following kinds: a copy $x_u$; a sum $x_u+x_v$; a multiple $wx_u$ with $w\in\{2,3\}$; $x_u+b$ with an integer bias $b$; a constant $b$; or the constant $1/2$. In each case at most two of the summands $w_jx_j$ and $b$ are nonzero.

**Lemma 1.** Let all inputs lie in $\mathbb F_{p,E}$, let the nonzero weights and the bias be exactly representable, and let $s=\sum_jw_jx_j+b$ be the exact sum. If $s\in\mathbb F_{p,E}$, the neuron outputs $\mathrm{relu}(s)$ for every summation order and every admissible arithmetic.

*Proof.* $\mathrm{quant}(0)=0$ and $\mathrm{quant}(w)=w$ are exact. For a zero weight, $\mathrm{mul}(0,x_j)=0$ is exact, and adding $0$ to a representable accumulator is exact. The nonzero products are $x_u$, $x_v$ or $wx_u$. In the last case $b=0$ and $wx_u=s$, so the product is exact. The accumulator therefore runs through $0$, one nonzero summand, and $s$, all of which are representable, so every step is exact. $\square$

If $s\notin\mathbb F_{p,E}$, the output is unconstrained. Every soundness argument below first derives $s\in\mathbb F_{p,E}$ from formula atoms that mention only outputs already known to be exact. The output of $\mathrm{relu}$ is $0$ or a value with sign $0$. Since the codec is injective, a positive value is determined by its word. In particular, any atom that forces the word of a copy $\mathrm{relu}(x_u)$ to be nonzero also forces $x_u>0$.

### 4.2 The core construction with LSB-first literals (`T1`, `T2`)

**Parameters.** $W=2^n$, $N=W^2$, $p=N+W$ and $E=2n+3$. Cell $(r,c)$ of the grid corresponds to mantissa position $j(r,c)=rW+c+1\in[1,N]$. The positions $(N,p]$ are padding. Every exponent used below lies in $[1,p+1]$, and $p+1\le2^{E-1}-1=e_{\max}$ because $2^n+2\le3\cdot4^n$, with equality for $n=0$. Let $o=2^{E-1}-c$ for $\beta_c$ and $o=0$ for an unsigned-extended codec. Then $\kappa(e)=e+o<2^E$ for all $e\in[1,p+1]$, and this is the only property of the codec that the proof uses.

**Inputs and input formula.** There are $d=7+3T+M$ inputs, where $M=m+4$:

- $J$;
- the free inputs $U_H,U_H',U_P,U_P',R,R'$, and $T_t,\,Th_t,\,Tv_t$ for each tile $t$;
- pinned powers $X_a$ for $a$ in the list $(1,W,N,p,1,2,\dots,m)$.

The formula $\varphi_1$ uses literals $2(e+o)$, whose only one-bits are at positions $1,\dots,E$, where they spell $\kappa(e)$. It says: the word of $J$ equals the literal $2(1+o)$; for each free input $u$, $(u\,\&\,\mathrm{LOW})=2(1+o)$ with $\mathrm{LOW}=2^{E+1}-1$, the literal with ones at positions $0,\dots,E$; and the word of $X_a$ equals $2(a+1+o)$. Since $\kappa$ is injective, these atoms hold exactly when $J=2$, each free input has the form $u=2(1+k_u/2^p)$ with an arbitrary $k_u$, and $X_a=2^{a+1}$. The zero word and negative signs are excluded because the sign position and the nonzero exponent field are pinned.

**Neurons.** All weights are $0$ or $1$ and all biases are $0$. There is a copy neuron $\mathrm{relu}(x_v)$ for every input, a marker $\mathrm{Mk}_a=\mathrm{relu}(X_a+J)$ for every entry $a$ of the list, and shift neurons
$$Z_{H}=X_1+U_H',\quad Z_{P}=X_1+U_P',\quad Z_R=X_W+R',\quad Z_{h,t}=X_1+Th_t,\quad Z_{v,t}=X_W+Tv_t.$$
In $\varphi_2$ an input name denotes its copy. All atoms of $\varphi_2$ have the form $A\equiv B$, short for $A\equiv_{\mathrm{LOW}}B$, so they compare mantissa positions $1,\dots,p$ only. For an output $A$ we write $A[j]$ for its mantissa bit $m_j$, and $\mathbf 1_S$ for the mantissa pattern that is $1$ exactly on $S\subseteq[1,p]$.

**Lemma 2 (markers).** For $1\le a\le p$, $X_a+J=2^{a+1}(1+2^{-a})\in\mathbb F_{p,E}$, so $\mathrm{Mk}_a$ is exact with mantissa $\mathbf 1_{\{a\}}$.

**Lemma 3 (shift).** Let $A'=2(1+k'/2^p)$ and $1\le d\le p$. Then $X_d+A'=2^{d+1}(1+2^{-d}+k'/2^{p+d})$. Since this value lies in $[2^{d+1},2^{d+2})$, it is in $\mathbb F_{p,E}$ if and only if $2^d$ divides $k'$, that is, $A'[i]=0$ for all $i>p-d$. In that case its mantissa has a $1$ at position $d$, zeros at positions below $d$, and $A'[i]$ at position $i+d$ for $1\le i\le p-d$.

**Lemma 4 (shift pair).** Let $\mathrm{SP}(A,A',Z,d,\mathit{HEAD},\mathit{TAIL})$ be the conjunction of $A'\,\&\,\mathit{TAIL}\equiv0$ and $Z\,\&\,{\sim}\mathit{HEAD}\equiv A\,\&\,{\sim}\mathit{HEAD}$, where $A,A'$ are free inputs and $Z=X_d+A'$. Suppose $\mathit{HEAD}$ has mantissa $\mathbf 1_{[1,d]}$ and $\mathit{TAIL}$ has mantissa $\mathbf 1_{(p-d,p]}$. Then $\mathrm{SP}$ holds if and only if $A'[i]=A[i+d]$ for $1\le i\le p-d$ and $A'[i]=0$ for $i>p-d$.

*Proof.* The first atom says $A'[i]=0$ for $i>p-d$. Given this, $Z$ is exact by Lemmas 1 and 3, and the second atom compares positions $j>d$, where it reads $A'[j-d]=A[j]$. Conversely, the stated equations give the first atom, hence exactness, hence the second atom. $\square$

**The output formula.** $\varphi_2$ is the conjunction of:

1. $\mathrm{SP}(U_H,U_H',Z_H,1,\mathrm{Mk}_1,\mathrm{Mk}_p)$ and $U_H\oplus U_H'\equiv\mathrm{Mk}_W$;
2. $\mathrm{SP}(U_P,U_P',Z_P,1,\mathrm{Mk}_1,\mathrm{Mk}_p)$ and $U_P\oplus U_P'\equiv\mathrm{Mk}_N\oplus\mathrm{Mk}_p$;
3. $\mathrm{SP}(R,R',Z_R,W,U_H,U_P)$, $R\equiv R'\,|\,\mathrm{Mk}_N$ and $R\,\&\,U_P\equiv0$;
4. $(T_0\,|\,T_1\,|\cdots|\,T_{T-1})\,|\,U_P\equiv{\sim}0$;
5. for each tile $t$: $T_t\,\&\,U_P\equiv0$, $\mathrm{SP}(T_t,Th_t,Z_{h,t},1,\mathrm{Mk}_1,\mathrm{Mk}_p)$ and $\mathrm{SP}(T_t,Tv_t,Z_{v,t},W,U_H,U_P)$;
6. for tiles $t\ne s$: $T_t\,\&\,T_s\equiv0$; for $(t,s)\notin H$: $T_t\,\&\,Th_s\,\&\,{\sim}R\equiv0$; for $(t,s)\notin V$: $T_t\,\&\,Tv_s\equiv0$;
7. for $c<m$: $T_{t_c}\,\&\,\mathrm{Mk}_{c+1}\equiv\mathrm{Mk}_{c+1}$.

**Lemma 5 (masks).** Under items 1–3, $U_H=\mathbf 1_{[1,W]}$, $U_P=\mathbf 1_{(N,p]}$ and $R=\mathbf 1_{\{W,2W,\dots,N\}}$.

*Proof.* $\mathrm{Mk}_1$ and $\mathrm{Mk}_p$ have the head and tail patterns needed by Lemma 4 for $d=1$. Item 1 therefore gives $U_H'[i]=U_H[i+1]$ for $i<p$ and $U_H'[p]=0$. The XOR atom then reads $U_H[p]=[p=W]=0$ and $U_H[i]\oplus U_H[i+1]=[i=W]$ for $i<p$. Backward induction from $p$ gives $U_H=\mathbf 1_{[1,W]}$. Item 2 gives in the same way $U_P[p]=[p=N]\oplus1=1$ and $U_P[i]\oplus U_P[i+1]=[i=N]$ for $i<p$, since $N<p$; hence $U_P=\mathbf 1_{(N,p]}=\mathbf 1_{(p-W,p]}$. Now $U_H$ and $U_P$ are the head and tail patterns for $d=W$, so item 3 gives $R'[i]=R[i+W]$ for $i\le N$ and $R'[i]=0$ for $i>N$. With the other two atoms of item 3, $R[i]=0$ for $i>N$, $R[N]=1$, and $R[i]=R[i+W]$ for $i<N$. So $R[i]=1$ exactly when $i\le N$ and $i\equiv N\equiv0\pmod W$. $\square$

**Soundness.** Assume the instance is satisfiable. By Lemma 5 and Lemma 4, items 5 give $Th_t[i]=T_t[i+1]$ for $i<p$, and $Tv_t[i]=T_t[i+W]$ for $i\le N$. By items 4, 5 and 6, every position $j\le N$ lies in exactly one $T_t$, and no $T_t$ meets the padding. Define $\tau(r,c)$ as the unique $t$ with $T_t[j(r,c)]=1$. If $c+1<W$, then $j=j(r,c)$ is not a multiple of $W$, so $R[j]=0$, and $j+1=j(r,c+1)$. The $H$-atom of item 6 thus forbids $(\tau(r,c),\tau(r,c+1))\notin H$. If $r+1<W$, then $j+W=j(r+1,c)\le N$, and the $V$-atom forbids $(\tau(r,c),\tau(r+1,c))\notin V$. Item 7 gives $T_{t_c}[c+1]=1$, so $\tau(0,c)=t_c$, using $c+1\le m\le W$. Hence $I$ is solvable.

**Completeness.** Given $\tau$, set $J=2$ and $X_a=2^{a+1}$. Let every free input have exponent $1$ and mantissa: $T_t=\mathbf 1_{\{j(r,c):\tau(r,c)=t\}}$; $U_H$, $U_P$ and $R$ as in Lemma 5; and each primed input equal to the shift of its partner given by Lemma 4, filled with zeros. Every marker is exact by Lemma 2, and every shift neuron is exact by Lemma 3, because the primed inputs end in the required zeros. The atoms of items 1–7 then hold by the computations above. For example, if $T_t[j]=Th_s[j]=1$ and $R[j]=0$, then $j=j(r,c)$ with $c+1<W$, $\tau(r,c)=t$ and $\tau(r,c+1)=s$, so $(t,s)\in H$. All inputs are positive, so the same witness works if inputs are required to be nonzero.

**The boundary case $n=0$.** Here $W=N=1$, $p=2$ and $E=3$, so $e_{\max}=3=p+1$ is reached by $X_p=2^3$. The markers $\mathrm{Mk}_1$ and $\mathrm{Mk}_W$ coincide in value, which the argument allows. An exponent width of $2n+2$ would not suffice: for $n=0$ the signed maximum would be $1$, while $X_p$ needs exponent $3$.

**Proof of `T1` and `T2`.** $\mathcal R^{\mathrm L}_c(I)$ is the construction above with $o=2^{E-1}-c$, and $\mathcal R^{\mathrm L}(I)$ is the construction with $o=0$. Both codecs satisfy $\kappa(e)=e+o$ on $[1,p+1]$ and are injective. The output formula reads only mantissa positions, so the codec's values elsewhere are irrelevant. $\square$

### 4.3 MSB-first literals and unsigned-extended codecs (`T4`)

Under MSB-first literals, the literal $1$ has its one-bit at position $\ell-1$ (mantissa bit $m_p$), and $3$ has one-bits at positions $\ell-2,\ell-1$. No literal of size polynomial in $n$ can reach the sign or exponent positions. The construction therefore manufactures every needed mask from neuron outputs, and it pins inputs inside $\varphi_2$ through their copies ($\varphi_1=\mathit{true}$).

**Parameters.** $E=2n+3$ and $P:=p=2^{E-1}-2=4\cdot4^n-2$, so $e_{\min}=-P$ and $e_{\max}=P+1$. The grid lives on the window of mantissa positions $1,\dots,p_0$ with $p_0=N+W$. Let $q=P-p_0$; then $0\le q\le P-2$.

**Inputs.** These are the core inputs of Section 4.2, an input $U$, inputs $Y_j$ for $2\le j\le2n+1$, and inputs $Z_j$ for $1\le j\le2n$, so $d=7+3T+M+1+4n$.

**Neurons.** These are the core neurons; constants $C_2=2$, $C_4=4$, $C_3=3$, $C_5=5$; a copy of $U$; $U_{\mathrm{sh}}=U+4$; the constant $\mathrm{Half}=\mathrm{relu}(1/2)$; and, for each step $s=0,\dots,2n-1$, six neurons: copies of $Y_{s+2}$ and $Z_{s+1}$, $2Y_{s+2}$, $3Y_{s+2}$, $Y_{s+2}+1$, and $Z'_{s+1}$, where $Z'_1=Z_1+4$ and $Z'_{s+1}=Y_{s+1}+Z_{s+1}$ for $s\ge1$. Write $Y_0=C_2=2^{2^0}$, $Y_1=C_4=2^{2^1}$ and $M_1=C_5=2^2+1$, and for $j\ge2$ let $Y_j$ also denote the copy of the input $Y_j$ and $M_j$ the output $Y_j+1$. For $0\le v<2^{E-1}$ the word of $2^v$ is: sign $0$, exponent field $v$, mantissa $0$, because $\kappa(v)=v$. In particular the word of $Y_k=2^{2^k}$ has a single one-bit, at exponent bit $k$, for $0\le k\le E-2$.

**Basis steps.** Step $s$ (with $D=2^{s+1}$) is the conjunction of six atoms about $Y:=Y_{s+2}$:

- (a) $\neg(Y=0)$;
- (b) $Y\,\&\,(Y_0\,|\,Y_1)=0$;
- (c) $Y\,\&\,3=0$;
- (d) $3Y\oplus2Y=C_3\oplus C_2$;
- (e) $Z_{s+1}=M_{s+1}\oplus Y_{s+1}$ (the copy of the input $Z_{s+1}$ on the left);
- (f) $(Y+1)\oplus Y=Z'_{s+1}\oplus M_{s+1}$.

**Lemma 6 (basis step).** Suppose $Y_{s+1}=2^D$ and $M_{s+1}=2^D+1$ as outputs, with $4\le 2D\le P-2$. Then step $s$ holds if and only if the inputs satisfy $Y_{s+2}=2^{2D}$ and $Z_{s+1}=1+2^{-D}$.

*Proof.* By (a), the input $y=Y_{s+2}$ is positive, say $y=2^e(1+k/2^P)$. Atom (b) says that bits $0$ and $1$ of $\kappa(e)$ vanish. If $e\ge0$, then $\kappa(e)=e$, so $4\mid e$; since $e\le P+1\equiv3$ and $P\equiv2\pmod 4$, this gives $e\le P-2$. If $e<0$, then $e\ge-P$. Atom (c) says $4\mid k$.

Atom (d). $2y=2^{e+1}(1+k/2^P)$ is representable, and so is $3y$: because $4\mid k$, it has exponent $e+1$ and mantissa integer $2^{P-1}+3k/2$ when $3k<2^P$, and exponent $e+2$ and mantissa integer $3(2^P+k)/4-2^P$ otherwise, with $e+2\le e_{\max}$ in both cases. By Lemma 1 both neurons are exact. The right side of (d) has exponent field $0$ and mantissa $\mathbf 1_{\{1\}}$. In the second case the exponent fields $\kappa(e+2)\ne\kappa(e+1)$ differ, which is a contradiction. In the first case $k<2^{P-1}$ and $3k/2<2^{P-1}$, so the mantissa XOR is $2^{P-1}+((3k/2)\oplus k)$, which equals $2^{P-1}$ only if $3k/2=k$. Hence $k=0$ and $y=2^e$.

Atom (e). The word $M_{s+1}\oplus Y_{s+1}$ has sign $0$, exponent field $0$ and mantissa $\mathbf 1_{\{D\}}$. So the input $Z_{s+1}$ is positive with $\kappa(e_Z)=0=\kappa(0)$, and $Z_{s+1}=1+2^{-D}$.

Atom (f). $Z'_{s+1}=2^D+1+2^{-D}=2^D(1+2^{-D}+2^{-2D})$ is representable because $2D\le P$. Its XOR with $M_{s+1}$ has exponent field $0$ and mantissa $\mathbf 1_{\{2D\}}$. If $e<0$, then $y+1=1+2^e$ is representable with exponent $0$, and the left side has exponent field $\kappa(0)\oplus\kappa(e)\ne0$. If $e=0$, then $y+1=2$ and the left side has exponent field $\kappa(1)\oplus\kappa(0)\ne0$. Both are contradictions, so $1\le e\le P-2$. Then $y+1=2^e(1+2^{-e})$ is exact and the left side is mantissa $\mathbf 1_{\{e\}}$, so $e=2D$.

Conversely, $y=2^{2D}$ and $z=1+2^{-D}$ satisfy (a)–(f), since $4\mid 2D$ and $2D\le P-2$. $\square$

The base case uses the constants $Y_1=4$ and $M_1=5$. Since $2^{s+2}\le2^{2n+1}\le P-2$ for $s<2n$ and $n\ge1$, induction over the $2n$ steps gives $Y_k=2^{2^k}$ for $0\le k\le E-2$. For $n=0$ there are no steps. Let $\mathrm{ex}(v)$ be the OR of the $Y_k$ over the one-bits $k$ of $v$. For $0\le v<2^{E-1}$ it is the word of $2^v$.

**Pinning and the window.** The remaining atoms are:

- (p1) $J=C_2$;
- (p2) $X_a=\mathrm{ex}(a+1)$ for each entry $a$, where $a+1\le p_0+1<2^{E-1}$;
- (p3) $U\,\&\,\mathrm{ex}(2^{E-1}-1)=C_2$;
- (p4) $U\,\&\,1=0$;
- (p5) $U\oplus U_{\mathrm{sh}}=(\mathrm{Mk}_{p_0}\oplus X_{p_0})\,|\,Y_0\,|\,Y_1$;
- (p6) $U\,\&\,(\mathrm{Half}\,\&\,{\sim}\mathrm{ex}(2^{E-1}-1))=0$;
- (p7) $u\,\&\,\mathit{Lt}=C_2$ for each free input $u$, where $\mathit{Lt}={\sim}(U_{\mathrm{sh}}\oplus Y_1)$.

**Lemma 7 (window).** Given the basis $Y_0,\dots,Y_{E-2}$, atoms (p1)–(p6) hold if and only if $J=2$, $X_a=2^{a+1}$ and $U=2(1+(2^P-2^{q+1})/2^P)$. In that case $U_{\mathrm{sh}}=4(1+\sum_{j=1}^{p_0}2^{-j})$, and $\mathit{Lt}$ is $1$ exactly at the positions other than mantissa positions $1,\dots,p_0$.

*Proof.* (p1) and (p2) pin $J$ and $X_a$ completely, because whole words are compared. $\mathrm{ex}(2^{E-1}-1)$ covers exponent bits $0,\dots,E-2$, so (p3) makes $U$ positive with those bits of $\kappa(e_U)$ equal to $1,0,\dots,0$. $\mathrm{Half}=1/2$ is exact since $-1\ge e_{\min}$. Its exponent field is $\kappa(-1)\in[2^{E-1},2^E)$, so $\mathrm{Half}\,\&\,{\sim}\mathrm{ex}(2^{E-1}-1)$ is exactly the top exponent bit, and (p6) clears that bit in $U$. Hence $\kappa(e_U)=1$, so $e_U=1$ and $U=2(1+k/2^P)$. By (p4), $k$ is even, so $U+4=2^2(1+2^{-1}+k/2^{P+1})$ is exact with mantissa integer $2^{P-1}+k/2$. In (p5), the term $\mathrm{Mk}_{p_0}\oplus X_{p_0}$ is mantissa $\mathbf 1_{\{p_0\}}$, and $Y_0\,|\,Y_1$ supplies exponent bits $0$ and $1$, which is $\kappa(1)\oplus\kappa(2)$. The mantissa condition is $k\oplus(2^{P-1}+k/2)=2^q$. Bit $P-1$ gives $k_{P-1}=1$, since $q\le P-2$, and bits $i<P-1$ give $k_i\oplus k_{i+1}=[i=q]$. Hence $k=2^P-2^{q+1}$, and conversely this $k$ satisfies the condition. The mantissa integer of $U_{\mathrm{sh}}$ is $2^P-2^q$, which is $\mathbf 1_{[1,p_0]}$. Since $U_{\mathrm{sh}}$ and $Y_1$ both have exponent $2$, their XOR is $\mathbf 1_{[1,p_0]}$. $\square$

Without (p6), a codec with $\kappa(e)=2^{E-1}+1$ for some negative $e$ lets $U$ escape. Sign-magnitude, for example, has $\kappa(-1)=2^{E-1}+1$, and then $U=1/2$ satisfies (p3), while $U+4$ is inexact and therefore unconstrained. For $n=0$ and $T=0$ this makes an unsolvable instance satisfiable. The neuron $\mathrm{Half}$ and atom (p6) remove this case. Biased codecs do not need them (Section 4.4).

By (p7), each free input $u$ is positive with exponent field exactly $\kappa(1)$ (all exponent positions, including the top bit, lie in $\mathit{Lt}$) and with $m_j(u)=0$ for $j>p_0$.

**Tiling formula on the window (Lemma 8).** The last part of $\varphi_2$ is the core formula of Section 4.2, built for precision $p_0$ (so the tail marker is $\mathrm{Mk}_{p_0}$) and with every nonzero literal replaced by the term $\mathit{Lt}$. Thus every atom $A\equiv B$ compares mantissa positions $1,\dots,p_0$ only, and ${\sim}0$ is unchanged. All free inputs have zero mantissa beyond $p_0$, and the markers $\mathrm{Mk}_a$ ($a\le p_0$) are exact with mantissa $\mathbf 1_{\{a\}}$. For a shift neuron $X_d+A'$, the first atom of its shift pair restricted to the window gives $A'[i]=0$ for $p_0-d<i\le p_0$. Together with $A'[i]=0$ for $i>p_0$, this gives $A'[i]=0$ for all $i>p_0-d$, in particular for all $i>P-d$, so Lemma 3 applies with precision $P$. Then the bits of $X_d+A'$ at positions $1,\dots,p_0$ are those that Lemma 3 gives at precision $p_0$. Hence the window part of every atom holds exactly when the corresponding atom of the core instance at precision $p_0$ holds for the truncated inputs, and Lemma 5 and the soundness argument of Section 4.2 apply with $p$ replaced by $p_0$. For completeness, extend the core witness by zero mantissa bits, and set $Y_j=2^{2^j}$, $Z_j=1+2^{-2^j}$ and $U$ as in Lemma 7.

**Proof of `T4`.** $\mathcal R^{\mathrm M}(I)$ is the conjunction of the $2n$ basis steps, (p1)–(p7) and the window tiling formula. By Lemmas 6, 7 and 8 it is satisfiable if and only if $I$ is solvable. $\square$

### 4.4 MSB-first literals and biased codecs (`T3`)

$\mathcal R^{\mathrm M}_c(I)$ uses $E=2n+4$ and $P=2^{E-1}-2=8\cdot4^n-2$, so again $e_{\min}=-P$ and $e_{\max}=P+1$. Every value of Section 4.3 is multiplied by $2^c$. Under $\beta_c$ the exponent $c+v$ has code $2^{E-1}+v$. So $C_0:=2^c$ has the top exponent bit as its only one-bit. With $Y_k=2^{c+2^k}$, let $\mathrm{ex}_c(v)$ be the OR of $C_0$ and of the terms $Y_k\oplus C_0$ over the one-bits $k$ of $v$; for $0\le v<2^{E-1}$ it is the word of $2^{c+v}$. The changes are:

- The constants are $2^c\cdot\{1,2,4,16,3,17\}$, namely $C_0$, $Y_0$, $Y_1$, $Y_2$, $C_3=3\cdot2^c$ and $M_2=Y_2+2^c$, together with $U_{\mathrm{sh}}=U+4\cdot2^c$. The steps $s=0,\dots,2n-1$ force $Y_{s+3}=2^{c+2^{s+3}}$ and $Z=2^c(1+2^{-2^{s+2}})$, using $Y+2^c$ and $Z+16\cdot2^c$ or $Y_{s+2}+Z$.
- Atom (a) becomes $Y\,\&\,C_0=C_0$. This makes $Y$ positive with $\kappa(e)\ge2^{E-1}$, that is, $e\ge c$. Atom (b) becomes $Y\,\&\,((Y_0\oplus C_0)\,|\,(Y_1\oplus C_0)\,|\,(Y_2\oplus C_0))=0$, so $e-c\equiv0\pmod8$. This keeps $e+2\le e_{\max}$ for both values of $c$. Atom (e) becomes $Z=(M\oplus Y)\oplus C_0$. Atom (c) is unchanged, (d) becomes $3Y\oplus2Y=C_3\oplus Y_0$, and (f) becomes $(Y+2^c)\oplus Y=Z'\oplus M$. The case $e=c$ is excluded by (f) as before. No negative-exponent case arises.
- Pinning uses $J=Y_0$ and $X_a=\mathrm{ex}_c(a+1)=2^{c+a+1}$, and the condition $U\,\&\,\mathrm{ex}_c(2^{E-1}-1)=Y_0$ fixes the whole exponent field of $U$ to $\kappa(c+1)$, because $C_0$ supplies the top bit. So the $\mathrm{Half}$ neuron is not needed. Atom (p5) uses $Y_0\oplus Y_1$ for exponent bits $0$ and $1$, and $\mathit{Lt}={\sim}(U_{\mathrm{sh}}\oplus Y_1)$.

With these substitutions, Lemmas 6–8 and their proofs carry over verbatim with every exponent shifted by $c$. The extra exponent bit gives the headroom $c+2^{E-2}+1\le e_{\max}$ needed by the largest step. The weights lie in $\{0,1,2,3\}$ and the biases in $2^c\cdot\{0,1,2,3,4,16,17\}$, which is consistent with `T5`. $\square$

### 4.5 Size bounds (`T5`)

The LSB-first reductions have $7+3T+M$ inputs, $7+3T+2M+3+2T$ neurons and $O(T^2+m)$ atoms, each of constant size apart from literals of $O(n)$ bits. The MSB-first reductions add $1+4n$ inputs, $7+12n$ neurons ($\mathcal R^{\mathrm M}$, including $\mathrm{Half}$) or $8+12n$ neurons ($\mathcal R^{\mathrm M}_c$), $6$ atoms per step, and terms $\mathrm{ex}(v)$ with $O(E)$ nodes in $O(m+T)$ pins. Variable indices are below $d+|\mathcal N|=O(S)$. The Lean theorems listed under `T5` bound the resulting sizes by $12000\,S^3$, $200000\,S^3$ and $100000\,S^3$, and bound the literals and widths as stated. Since $p$ and $E$ have $O(n)$ bits, every produced instance has size polynomial in the size of $I$.

### 4.6 Polynomial time and NEXPTIME-hardness (`T6`)

**The reductions run in polynomial time.** Each of the four maps writes $p$ and $E$ in binary, lists the inputs and neurons in a fixed pattern, writes one atom per tile, per pair of tiles (from the explicit tables) and per prefix entry, and writes the $2n$ steps and $O(m+T)$ pins. Every component is produced by a direct loop. By `T5` the formulas and the neuron count have total size $O(S^3)$. `T5` does not count weights and biases, but the network has $d=O(S)$ inputs and $|\mathcal N|=O(S)$ neurons (Section 4.5), and all weights and biases have constant size, so even a dense weight matrix adds only $O(S^2)$ entries and the whole output has size $O(S^3)$. Well-formedness of $I$ can be checked in polynomial time; inputs that are not well formed are mapped to a fixed unsatisfiable instance. This argument is not formalized.

**The source problem is NEXPTIME-hard.** Exponential square tiling with a first-row prefix (with $n$ in unary and explicit tables) is NEXPTIME-hard. For a $2^n\times2^n$ square with a corner tile and white boundary colours this is [4, Theorem 3], the exponential analogue of the master reduction for bounded tiling in [3]. Our variant has no boundary colours, so we sketch the adaptation, which is standard and not formalized. Let $L$ be accepted by a one-tape nondeterministic machine $M$ all of whose runs on inputs $w$ of length $\lambda$ halt within $t=2^{\lambda^k}$ steps. We use the standard normalisation that cell $0$ of the tape holds a left-end marker and that $M$ never moves left from the marker, never overwrites it and never writes it in another cell. As in [3], tiles encode cells of the time-space diagram, with time running downward: $H$ demands agreement of right and left colours, and $V$ demands agreement of bottom and top colours. Heads are conserved except at the two side columns, where the missing neighbour leaves a colour unconstrained. The modifications are:

- The prefix spells the initial configuration: the marker followed by $w$ (or by one blank cell if $w$ is empty), with the head in the start state on cell $1$. Initial tiles carry a top colour that no tile has at its bottom, so they occur only in row $0$. The last prefix tile is a dedicated tile type, a copy of the corresponding initial tile that is used nowhere else. It forces its right neighbour to be the blank initial tile (blank symbol, no head), whose only $H$-successor is itself. Every other initial tile accepts as its right neighbour any initial tile except the blank one, so a symbol that occurs repeatedly in $w$ causes no conflict. Hence row $0$ is exactly the initial configuration and carries no head besides the genuine one.
- The tile below a tile carrying the marker again carries it, so column $0$ consists of marker tiles. Because $M$ never moves left from the marker, no marker tile passes the head to its left neighbour, and no marker tile receives a head from the left. So the genuine head never leaves through the left edge, and no spurious head enters there.
- A tile in a rejecting halting state has no $V$-successor. Accepting halting tiles repeat downward.
- Choose $n=\lambda^k+3$, so $W=8t$. The genuine head starts in a column below $m\le\lambda+2$ and moves at most one column per row. A spurious head entering through the right edge also moves at most one column per row, so within $t$ rows it stays in columns of at least $W-1-t$, beyond the columns below $m+t$ that the genuine run can reach.

By the bullets above, the genuine head is never lost at the left edge and meets no spurious head within the first $t$ rows, so rows $0,\dots,t$ follow a run of $M$. If every run rejects, the genuine head reaches a rejecting tile at a row $r\le t\le W-2$, which has no successor in row $r+1$, so there is no tiling. If some run accepts, its configurations, repeated after acceptance, form a tiling. $T$ depends only on $M$, $m\le\lambda+2$, and $n$ is written in unary, so the map is polynomial-time, and its instances are well formed.

**Hardness.** Fix a language as in `T6`. The arithmetic it assigns to the format of $\mathcal R(I)$ is admissible, and the convention fixes some summation orders. So by the matching theorem among `T1`–`T4`, $I$ is solvable if and only if $\mathcal R(I)$ belongs to the language. Composing with the polynomial-time maps above gives NEXPTIME-hardness. $\square$

### 4.7 Completeness for effective languages (`T7`)

Proposition 14 of [1] places $\mathrm{REACH}(\mathcal F,\mathrm{BV})$ for general floating point in NEXPTIME: guess the input words, whose length is exponential in the binary encoding of $p$ and $E$, and check them "analogously to Theorem 7", that is, quantize the parameters, evaluate the network and model-check $\varphi_1$ and $\varphi_2$. The upper-bound proofs in [1] assume this evaluation is polynomial in the word length; they assume constant time for basic arithmetic operations (proof of Theorem 5) and polynomial-time quantization (proof of Theorem 6). Model-checking compares words with literals, so the checker must also compute the codec. To evaluate the network, the checker must also know the summation order of every neuron, so the language must determine these orders from the instance in polynomial time. For an effective language all of these steps run in time polynomial in the witness length, so the guess-and-check algorithm runs in nondeterministic exponential time. Our application of Proposition 14 to such languages is a reading of its proof, which we cite and do not re-prove. Together with `T6` this gives NEXPTIME-completeness. If the language were in PSPACE, every NEXPTIME problem would reduce to it, giving NEXPTIME $\subseteq$ PSPACE $\subseteq$ NEXPTIME. $\square$

### 4.8 A non-effective codec family (`N1`)

Fix a nonrecursive set $S\subseteq\mathbb N$. For $E\ge3$, let $\kappa_E(-1)=2^E-1$ if $E\in S$ and $\kappa_E(-1)=2^{E-1}$ otherwise. Let $\kappa_E(e)=e$ for $e\ge0$, and place the other $2^{E-1}-3$ negative exponents injectively among the remaining $2^{E-1}-1$ codes in $[2^{E-1},2^E)$. Each $\kappa_E$ is unsigned-extended. For $E\ge3$ consider the instance with format $(1,E)$, one input, $\varphi_1=\mathit{true}$, the single neuron $\mathrm{relu}(0\cdot x+1/2)$, and $\varphi_2:\ (y\,\&\,L_E)=L_E$ with the LSB-first literal $L_E=2(2^E-1)$, whose one-bits are the exponent positions. For every admissible arithmetic that quantizes $1/2$ exactly, the output is exactly $1/2$: the accumulator stays at $0$ because $\mathrm{quant}(0)=0$ and $\mathrm{mul}(0,x)=0$ are exact, and adding $1/2$ to $0$ is exact. Its exponent field is $\kappa_E(-1)$, so the instance is satisfiable if and only if $E\in S$. The map $E\mapsto$ instance is computable, so $S$ reduces to the language, which is therefore undecidable. Beyond these exact steps the arithmetic plays no role, so this holds for effective arithmetic too. Proposition 14 cannot apply, and completeness needs the codec to be effective. $\square$

A similar remark applies to arithmetic. The admissible-arithmetic interface constrains only exact cases, so a non-effective choice of results on inexact operations across formats could also encode a nonrecursive set. The same holds for summation orders. Take round-to-nearest-even, a biased codec and LSB-first literals, and for $E\ge3$ the instance with format $(1,E)$, three inputs pinned by $\varphi_1$ to $1,\tfrac14,\tfrac14$, one neuron with weights $1,1,1$ and bias $0$, and $\varphi_2$ requiring the output word of $\tfrac32$. With $p=1$, the sum $1+\tfrac14$ is the midpoint of $1$ and $\tfrac32$ and rounds to $1$, while $\tfrac14+\tfrac14=\tfrac12$ and $\tfrac12+1=\tfrac32$ are exact. If the convention sums in the order $1,\tfrac14,\tfrac14$ when $E\notin S$ and in the reverse order when $E\in S$, the output is $1$ or $\tfrac32$ respectively, and the language is undecidable. The universal quantifiers over arithmetic and summation orders strengthen the lower bounds; they are the reason that `T7` is restricted to effective languages.

### 4.9 Formalization

The Lean development uses Lean 4 `v4.36.0` and core Lean only, without Mathlib, in 14 modules under the namespace `QFnnReach`. The relevant definitions are:

- the float model `FZS`, `FZS.wf`, `FZS.scaledVal` and `FZS.word`;
- the codecs `ExpEnc`, `biasedEnc` and `UnsignedExtEnc`;
- the arithmetic interfaces `SignedArith` and `SignedArithH`, and the paper neuron `SignedArith.neuron`, which folds over a list `ord v` and adds the bias last;
- the literal semantics `Term.ev` and `Term.evMSB`;
- the tiling interface `TilingInst`, `TilingInst.wf` and `TilingInst.Solvable`;
- the four reductions.

Each correctness theorem is universally quantified over the arithmetic `R`, the orders `ord` (with `(ord v).Perm (List.range d)`), and, for `T2` and `T4`, the codec `enc`. The kernel check and an axiom audit were rerun for this publication: every declaration listed in Section 3 depends on no axioms beyond `propext`, `Classical.choice` and `Quot.sound`, with no `sorry` and no compiler-trust axioms. The source files were ported with comment-only edits.

The interfaces are inhabited. For example, let $\mathrm{add}(x,y)$ be the unique $z\in\mathbb F_{p,E}$ with $z=x+y$ if one exists and $0$ otherwise; it is unique because the scaled value is injective on well-formed values. Define $\mathrm{mul}$ and $\mathrm{quant}$ in the same way, and set $\mathrm{quant}(1/2)=1/2$. Hence the theorems are not vacuous. This witness is argued here and is not formalized.

## 5. Limitations and Open Questions

- **Completeness holds only for effective arithmetic and codecs.** The kernel-checked theorems are lower bounds for every admissible arithmetic, every summation order and every codec in the stated classes. NEXPTIME-completeness (`T7`) is claimed only for languages whose arithmetic, quantization and codec are effective and whose summation orders are computable in polynomial time from the instance. `N1` shows that this restriction is necessary for codecs, and Section 4.8 gives the analogous examples for arithmetic and summation orders.
- **Outside the kernel.** The polynomial running time of the reductions (Section 4.6), the NEXPTIME-hardness of our tiling variant (cited for a boundary-constrained variant [4]; for our variant only a sketch adapting the master reduction of [3] is given) and NEXPTIME membership (Proposition 14 of [1], cited) are not formalized. The size bounds of `T5` are formalized, but running time is not.
- **Binding to the source model.** The correspondence between the Lean definitions and the problem of [1] is a written argument:
  - *Literal order.* [1] does not fix the bit order of $\mathrm{enc}_\ell(c)$, so both readings are covered.
  - *Zero.* The printed value set of [1] omits $0$, while its proofs treat $0$ as exactly representable. We include $0$ with the all-zero word. Under unsigned-extended codecs the all-zero word is also the word of $1$ (as $\kappa(0)=0$), and under $\beta_2$ it is also the word of $2^{e_{\min}}$. This is harmless: the kernel-checked theorems use exactly this word map. The completeness witnesses use only positive inputs.
  - *Exponent range.* [1] writes $E,k\in\mathbb N$ next to a negative lower bound on the exponent, and we use the signed range. The Lean files also contain variants for the nonnegative range (`reduction_correct_sec2`, `reduction_correct_msb_sec2`), which are not claimed here.
  - *Word length.* [1] defines the problem with bit length $\ell=n_1+n_2$, which for floats would be $p+E$, while its Section 5 float word has length $1+E+p$. We use $1+E+p$.
  - *Neurons.* Our neurons add the bias after the weighted inputs, in any order of the inputs. Every neuron used has at most two nonzero summands, so placing the bias elsewhere in the order would not change the argument of Lemma 1; this remark is not formalized.
  - *Rounding.* We assume that rounding fixes representable values. This is true of all standard rounding modes, but [1] does not state it.
- **IEEE-754 special values** (subnormals, NaN, infinities) are outside the model of [1] and outside the proof.
- **Exponent width.** Hardness needs exponent width $E=2n+O(1)$, growing with the input. For constant exponent width the problem is PSPACE-complete [1, Theorem 9].
- **Source encoding.** The tiling relations are explicit $T\times T$ tables and $n$ is unary.
- **No kernel nonvacuity witness.** The admissible-arithmetic interfaces are inhabited (Section 4.9), but no instance is constructed in Lean.
- **Review coverage.** In the final internal review round, one of the two reviewers received only about 27% of the review packet because of an input-length limit. Its pass therefore does not cover the signed theorems `T1`–`T4`, the size bounds or the model binding. A supplemental audit by the same model, delivered in full, covered the definitions and theorem statements of the remaining modules (with the kernel-checked tactic proofs omitted) and found no blocking defect. The other reviewer's report is the only complete review of the signed modules.
- **Open questions.** Not addressed here: exponent widths that grow more slowly than linearly in the input size, the exact complexity of languages that are not effective, and formats with IEEE-754 special values.

## 6. Provenance, Verification Summary, and References

### 6.1 Provenance and review

This discovery was developed through AI-assisted research (`review_status: internally-reviewed`). An AI model designed the reduction and wrote the Lean formalization. The result received blinded internal proof review by AI models from two different model families, both distinct from the authoring model's family, over several rounds. Earlier rounds raised these objections, resolved as follows:

- *Bit order of literals.* [1] does not fix it, and under an MSB-first reading the pins and masks of the earlier construction fail. Resolved by the MSB-first constructions behind `T3` and `T4`.
- *Signed exponent encodings.* An earlier proof used unsigned words with a nonnegative exponent range. Resolved by the signed model and the codec classes of `T1`–`T4`.
- *A proof step read as false.* One reviewer read a power-of-two identity in the listed Lean source as false. The listing states the correct identity $2^{2^{s+1}}\cdot2^{P-2\cdot2^{s+1}}=2^{P-2^{s+1}}$, and it is unchanged in the kernel-checked source, so no change was needed.
- *Sign-magnitude counterexample.* An earlier MSB-first variant for unsigned-extended codecs needed an extra codec hypothesis that excludes sign-magnitude and one's complement, and failed without it. Resolved by the construction behind `T4`, which needs no such hypothesis.
- *Completeness needs effective rounding.* The arithmetic interface constrains only exact results, so a non-effective choice of results on inexact operations across formats (for example on the product $3(1+2^{-p})$) can make the language undecidable. This was resolved by narrowing the claim, not by a construction: the lower bounds remain universal over admissible arithmetic, and completeness is claimed only for effective languages (`T7`).

In the final round both reviewers returned a pass with scoped limits, subject to the coverage caveat in Section 5. One reviewer noted that completeness also needs an effective exponent codec, with a non-effective codec family as counterexample. This produced `N1` and the codec condition in `T7`. The summation-order condition in the definition of effectiveness was added while preparing this publication, after an internal pre-publication check found that non-effective summation orders can also make the language undecidable (Section 4.8); this narrows `T7` further and was not seen by the reviewers. An internal AI-assisted literature check found no earlier NEXPTIME lower bound for this problem. `T1`–`T5` are verified mechanically in Lean 4, and the kernel check and axiom audit were rerun for this publication. `T6`, `T7` and `N1` rest on the written arguments of Sections 4.6–4.8. No human or external peer review and no third-party reproduction has been performed.

### 6.2 Verification summary

| Claim ID | Kind | Evidence method | Paper anchor |
| :--- | :--- | :--- | :--- |
| `T1` | `theorem` | `lean-formalized` | `#t1` |
| `T2` | `theorem` | `lean-formalized` | `#t2` |
| `T3` | `theorem` | `lean-formalized` | `#t3` |
| `T4` | `theorem` | `lean-formalized` | `#t4` |
| `T5` | `theorem` | `lean-formalized` | `#t5` |
| `T6` | `theorem` | `analytical-proof` | `#t6` |
| `T7` | `theorem` | `analytical-proof` | `#t7` |
| `N1` | `negative` | `analytical-proof` | `#n1` |

### 6.3 References

1. E. Alsmann, M. Lange, and M. Sälzer, *The Complexity of Verifying Feedforward Neural Networks in Quantised Settings*, arXiv:2605.29537v1 [cs.CC], 28 May 2026, [arXiv:2605.29537](https://arxiv.org/abs/2605.29537). Section 2 (finite-width arithmetics, BV), Theorems 5–9, Lemmas 12–13, Proposition 14, Table 1, Section 6.
2. T. A. Henzinger, M. Lechner, and Đ. Žikelić, *Scalable Verification of Quantized Neural Networks*, Proceedings of the AAAI Conference on Artificial Intelligence 35(5):3787–3795, 2021; technical report [arXiv:2012.08185](https://arxiv.org/abs/2012.08185). Theorem 1 (PSPACE-hardness) and the remark on the NEXP upper bound.
3. P. van Emde Boas, *The convenience of tilings*, ILLC report CT-1996-01, University of Amsterdam, 1996; in A. Sorbi (ed.), *Complexity, Logic, and Recursion Theory*, Lecture Notes in Pure and Applied Mathematics 187, Marcel Dekker, 1997, pp. 331–363. Master reduction to bounded tiling (Theorem 1 and Section 3).
4. F. Schwarzentruber, *The Complexity of Tiling Problems*, 2019, [arXiv:1907.00102](https://arxiv.org/abs/1907.00102). Theorem 3 and Table 1 (tiling of $\exp_k(n)\times\exp_k(n)$ squares, $n$ in unary).
