# Verification

Run `python3 verification/check.py` from this discovery directory. The standard-library program checks the cleared gap identity on a tensor grid of size 3 by 4 by 3. The component degree bounds (2, 3, 2) give universal polynomial coverage by successive univariate interpolation. It also exhausts all binary prefix, erased-block and suffix functions on four equiprobable atoms and all Boolean targets of prefix and suffix. Its bounded index and boundary cases are supporting checks. Read Section 4 of the [paper](../paper.md) to verify the theorem itself.
