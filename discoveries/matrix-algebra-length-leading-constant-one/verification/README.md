# Verification guide

## Run

From the repository root run `python3 tools/verify.py matrix-algebra-length-leading-constant-one`. From the package directory run `python3 verification/check.py` for detailed output.

## Requirements

Python 3 with assertions enabled. The auxiliary script uses only the standard library.

## What is checked

The script expands the two polynomial commutators, checks a rewriting identity and reduces integral relations through degree seven. It computes the binary span dimensions of the shift and return matrix. It also checks small sizes, the convexity endpoint comparisons and the numerical estimates for the sixteen bounded intervals and the tail.

## How to inspect the evidence

Compare the unit pivots and dimensions in `verify_cubic_pencil_theorem` with Theorem 13. In `witness`, each bit represents one entry in row order. Right multiplication shifts columns or moves the last column to the first. Only new independent vectors need expansion by linearity. The dimension first reaches 49 at length twelve. Compare `verify_theorem_6pp` with the knots and endpoint formulas of Theorem 6''. The smallest regional estimate should be about 0.65745736.

## Scope and limitations

All six claims require manual review. The binary example covers one field. The functional in Theorem 17 gives the general lower bound. Floating-point comparisons give no interval certificate. Review the descent and orbit arguments for T1, the trace inequality for C1, the singular-pencil exclusion for T2 and the case splits for T3 through T5 separately.
