# The sharp Hornich-Hlawka exponent in real finite-dimensional sequence spaces

Take three vectors, add their lengths, and add the length of their total sum. Can the three pairwise sums have a greater total length? The answer depends on how we measure length. For the real $\ell_p$ norm in dimension at least three, the dividing line is

$$
p_0=\frac{\log 3}{\log(3/2)}\approx 2.709511.
$$

The inequality holds at the dividing line in every finite dimension. To see why even a small increase matters, take the three permutations of $(-1,1,1)$. The four lengths on the left are all $3^{1/p}$, while the three on the right are all two. The two totals agree at the threshold. Increasing the exponent decreases only the left side.

Marinescu and Niculescu proposed that the inequality fails in dimension three for every exponent above two. The endpoint gives a counterexample to that proposal and proves Lee's Conjecture 4.9. Lee's reduction then gives the intervening exponents as well.

## Claims and evidence

| Claim | Result | Evidence |
| --- | --- | --- |
| [T1](paper.md#t1) | Endpoint in all finite real dimensions | Duality, minimax, analytic estimates and a directed-rounding interval calculation |
| [C1](paper.md#c1) | Sharp range for dimensions at least three | Explicit triple, known lower range and Lee's Theorem 1.1 |

The computation has the same size whatever the original dimension. The proof turns the vector problem into a scalar bound for each coordinate. Three ratios describe the weights and two free coordinates describe a normalized direction. Near equality, direct interval bounds can straddle zero even on small boxes. There the proof uses curvature estimates and identities that preserve cancellation.

## Scope and Limitations

**The endpoint is computer-assisted.** Checking it requires reading the analytic argument and trusting the compiler and binary64 rounding behavior. No proof assistant checks these steps. An internal audit found an invalid intermediate derivative enclosure. The product lemma in Section 4 explains why the final enclosure used for pruning remains valid. The intermediate exponent range depends on a separate preprint. The result supplies neither a classification of all equality cases nor a stability bound.

## Verification

From the repository root run

```sh
python3 tools/verify.py hornich-hlawka-lp-sharp-exponent-classification
```

This checks the package and the negative control only. For the full calculation run `python3 verification/check.py` from this directory. Allow several minutes. The reference run covered 6,840 tasks and 38,891,628 boxes with none unresolved. See [verification instructions](verification/README.md) for the checks that still require reading the proof.

## Citation

```bibtex
@misc{HornichHlawkaEndpoint2026,
  title = {The sharp Hornich-Hlawka exponent in real finite-dimensional sequence spaces},
  date = {2026-12-29},
  year = {2026},
  version = {1.0.0}
}
```
