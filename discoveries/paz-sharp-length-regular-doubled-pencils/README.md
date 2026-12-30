# Sharp Paz Length for Regular Doubled-Spectrum Matrix Pencils

## T1

For every integer $d\ge1$, every field $F$, and every subset $S\subseteq\mathrm{Mat}_{2d}(F)$ generating that matrix algebra as a unital $F$-algebra, put $n=2d$ and $V=F I+\mathrm{span}_F(S)$. If over an algebraic closure of $F$ a generic projective line in $V$ has every eigenspace of dimension at most two at every parameter, including infinity, then $\ell(S)\le4d-2=2n-2$.

Length is the least word degree spanning the full algebra, counting the identity at degree zero. The line means $sX+tY$ for independently generic $X,Y$ in $V$, tested at all geometric $[s:t]$. It need not generate on its own. There are no separability, reducedness, factor-count, transversality or reciprocity assumptions.

**Scope.** The full Paz conjecture (length at most 2n − 2 for all orders, fields and generating sets) remains OPEN. Neither Branch A (general proof) nor Branch B (counterexample) is claimed. T1 leaves open generic pencils with exceptional directions of eigenspace dimension ≥ 3 and the regime D < n/2 for n ≥ 45, where D is the maximum minimal-polynomial degree in V after scalar extension. It does not settle every order through 44.

The evidence is an analytical hand proof with finite exact regression checks. There is no Lean formalization of T1.

## Verification

Run `python3 verification/verify.py` from this directory with Python 3.8 or later and assertions enabled. Only the standard library is used. The script checks selected polynomial minors, the degree budget and six finite-field examples. The proof in [paper.md](paper.md#t1) explains why the examples generate and how their all-parameter condition follows. The computations alone cannot establish the theorem.
