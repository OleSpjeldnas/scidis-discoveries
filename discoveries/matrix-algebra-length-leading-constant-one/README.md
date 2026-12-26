# A Leading Constant of One for Matrix Algebra Length

Start with a collection of square matrices and the identity. Multiply the matrices in every possible order, allowing repetitions. How long must the products be before every longer product can be written as a linear combination of the ones already available?

For matrices of size $n\ge 2$ over any field, the following number of factors suffices, rounded down.

$$n\log_2 n-2n\log_2\log_2 n+\frac{41}{8}n$$

The estimate applies even when the matrices generate only a proper subalgebra. It halves the leading coefficient in the bounds of Shitov and Sprung and retains Sprung's logarithmic correction. For complex matrices it also shortens a sufficient list of trace tests for deciding whether two matrices are unitarily similar.

## Scope and limitations

**Paz's conjectured linear bound remains open in general.** The value twelve in size seven was already established by Shitov. The alternative proof here concerns sets generating the full algebra. The cubic pencil hypothesis ranges over the algebraic closure, which can be essential when interpreting a condition on linear combinations over a finite field.

The arguments received internal review. Both blind assessments used the same model version after substitutions. The program checks selected algebraic identities and evaluates numerical inequalities in floating point. The general results require reading the written proofs.

## How the estimate works

A matrix whose square vanishes can serve as a starting point for finding a matrix of smaller rank. Each reduction costs extra factors. The proof tracks that cost by counting dimensions in successive spaces reached by short products. A restriction on minimal polynomial degree forces some layers to use extra dimensions. This limits how long the process can take. When the rank reaches one, the same count applies separately to the column and the row. Their outer products span the full algebra.

## Claims and evidence

| Claim | Result | Written evidence in [the paper](paper.md) |
|---|---|---|
| T1 | General length estimate | Theorem 6'' and the rank descent |
| C1 | Trace cutoff of twice the bound plus one | Corollary 7'' |
| T2 | Two generators spanning a cubic pencil require size at most three | Theorem 13 |
| T3 | Linear bound under degree-five invariant factor conditions | Theorem 15 |
| T4 | Rank one by length four in the cubic case of size seven | Theorem 16 |
| T5 | Maximum generating length twelve in size seven | Theorem 17 and a matching pair |

## Verification

From the repository root run

```sh
python3 tools/verify.py matrix-algebra-length-leading-constant-one
```

The [verification guide](verification/README.md) explains how to inspect each calculation and where the manual arguments enter.

## Citation

```bibtex
@misc{matrixLengthOne2026,
  title = {A Leading Constant of One for Matrix Algebra Length},
  year = {2026},
  date = {2026-12-26},
  note = {Discovery package version 1.0.0}
}
```
