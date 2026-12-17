# The binary locally dense code recognition problem is Π₂ᵖ-complete for every rational α in (1/2, 1)

**Main caveat:** the proof is written by hand and is **not machine-checked**. The accompanying finite census is sanity evidence on small cases and on idealized rows only. Two independent blind automated referee reviews found no blocking defects, but no human or peer review has taken place.

## Why this matters

Many coding-theoretic certificates are of the form "this code has large minimum distance, yet around some centre every read-out value is reached by a short coset vector". Deciding such a statement sits at the second level of the polynomial hierarchy. We pin down its exact complexity for every approximation ratio between 1/2 and 1: it is Π₂ᵖ-complete, so no NP-style certificate or co-NP-style refutation can be expected unless the hierarchy collapses. This closes the code version of a problem whose lattice analogue was recently settled.

## Main results

| Claim ID | Statement | Evidence | Verification |
| :--- | :--- | :--- | :--- |
| `T1` | α-LDCP is Π₂ᵖ-complete for every rational α ∈ (1/2, 1), under deterministic polynomial-time many-one reductions | Analytical proof (hand-written) | Manual review of `paper.md` §4 |
| `C1` | Exhaustive small-case census of the gadget, constants and reduction (sanity evidence only) | Exact computation | `python3 tools/verify.py binary-locally-dense-code-pi2-complete` |

## How it works

An α-LDCP instance gives a binary code C, a centre s, a threshold ℓ and a linear read-out T. It is accepted iff all nonzero codewords have weight at least ℓ and every read-out value is attained by a vector of s + C of weight at most αℓ. Membership in Π₂ᵖ is immediate. For hardness we reduce from McLoughlin's covering-radius problem. The key gadget is a degree-t one-hot tensor code: its coset floor is exactly Rᵗ (every coset vector has one set bit per block), while its minimum distance is at least 2(1 − (65/128)ᵗ)Rᵗ, proved with Reed–Muller duality, alternating forms and a small-bias multiset. Appending the read-out turns "covering radius at most ρ" into "every read-out is reached at weight at most Rᵗ + ρ". Degree t = 2 recovers the known ratio of about 2/3; t ≥ 4 reaches every ratio above 1/2.

## Scope and limitations

- The proof is hand-written, not machine-checked. There is no formal verification.
- The census runs the end-to-end reduction only with idealized replicated rows (α = 3/4 with t = 2, α = 3/5 with t = 4); the real small-bias construction at bias 1/64 is never run end to end.
- The reduction has polynomial degree O(log(1/(2α − 1))); its optimality is not claimed. Nothing is claimed for irrational α or α ≤ 1/2.
- The ingredients are known; the novelty is the degree-t gadget with an exact coset floor. The related literature was screened only to limited depth, so concurrent or prior work cannot be excluded.

## Verify this result

```bash
python3 tools/verify.py binary-locally-dense-code-pi2-complete
```

This runs the census (`C1`) and reports the analytical claim (`T1`) as requiring manual review.

## Read further

- [`paper.md`](paper.md): full statement, proof, census description and references.
- [`verification/README.md`](verification/README.md): check inventory.

## Citation, provenance, and history

```bibtex
@misc{exoweight_binary_locally_dense_code_pi2_complete_2026,
  title={The binary locally dense code recognition problem is $\Pi_2^p$-complete for every rational $\alpha \in (1/2,1)$},
  author={{Exoweight Discoveries}},
  year={2026},
  month={12},
  note={Exoweight Discoveries, version 1.0.0, published 2026-12-17}
}
```

Review status: internally reviewed (automated, blind). Not peer reviewed.
