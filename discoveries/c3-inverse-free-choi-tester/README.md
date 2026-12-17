# Forward-only testing for the third qubit Clifford-hierarchy level

A tester can decide whether a black-box qubit unitary belongs to the third level of the Clifford hierarchy using only forward calls. For every positive number of qubits and each distance threshold $0<\varepsilon\le 1/2$, it accepts members with probability one and rejects unitaries at distance at least $\varepsilon$ from every member with probability at least two thirds. The query bound is $12\lceil256L\ln(3)/\varepsilon\rceil$, with a universal constant $L>1$ from [Bao et al.](https://arxiv.org/abs/2605.26983).

## Scope and limitations

Lean proves the matrix results and the bounds on the fourth- and sixth-moment expressions. Its main testing theorems take three explicit hypotheses. The circuit interpretation and the connections to the cited mathematics are analytical arguments in the manuscript. The original proofs underwent automated kernel replay and internal blind AI-assisted technical review. The guarantee is for qubits and the distance $1-2^{-n}|\operatorname{Tr}(V^\dagger U)|$. It covers exact members versus far inputs. The package leaves $L$ symbolic and supplies no in-Lean witness discharging the three hypotheses together.

## Why the construction works

Applying the unknown unitary to both halves of an entangled state prepares the Choi state of $UP_xU^T$ using two queries, where $P_x$ is a known Pauli. For members of the third level, every such matrix is Clifford. This follows from a diagonal phase-square theorem for monomial members and a Clifford transpose identity. Each trial draws a uniform Pauli and applies a six-copy stabilizer test to the resulting Choi state. Soundness uses pairwise products of these matrices to cancel the transpose and recover information about the conjugations $UP_yU^\dagger$. The average over the anchor Pauli preserves the linear dependence on the distance threshold.

## Evidence

| Claim | Result | Evidence |
| --- | --- | --- |
| T1 | Affine differences force a Boolean function to be quadratic | Lean |
| T2 | Coupled phase differences force the first phase bit to be affine | Lean |
| T3 | The diagonal factor of a monomial member squares into the diagonal Clifford class | Lean |
| T4 | A Clifford times its transpose is Pauli up to phase | Lean |
| T5 | Every random-Pauli transpose product is Clifford under the decomposition hypothesis | Lean |
| T6 | Fourth-moment proxy bounds under the three hypotheses | Lean |
| T7 | Sixth-moment acceptance bounds under the three hypotheses | Lean |
| A1 | Forward-only circuit and query guarantee | Analytical proof |
| N1 | Counterexample to always choosing the identity Pauli | Analytical proof |

## Verify

From the repository root, run:

```sh
python3 tools/verify.py c3-inverse-free-choi-tester
```

See the [manuscript](paper.md) and the [verification guide](verification/README.md) for the statements, proof dependencies, and theorem map.

## Citation

```bibtex
@misc{exoweight2026c3choitester,
  author = {{Exoweight}},
  title = {Forward-only testing for the third qubit Clifford-hierarchy level},
  year = {2026},
  month = dec,
  note = {Discovery c3-inverse-free-choi-tester, version 1.0.0}
}
```
