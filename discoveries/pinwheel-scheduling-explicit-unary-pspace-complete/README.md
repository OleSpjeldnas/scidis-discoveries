# Pinwheel Scheduling with an Explicit Unary List Is PSPACE-Complete

A processor serves one agent per integer time slot. If Alice has deadline three, every three consecutive slots must include Alice. If Bob also has deadline three, he needs his own visit in every such window. Can the processor meet all obligations indefinitely in both directions?

The answer for a particular list can depend on the order in which visits fit together. The decision problem is PSPACE-complete even when writing a deadline costs one symbol per unit of time and every agent must appear separately in the input.

## Scope and Limitations

**Lean verifies the result in explicit machine and cost models. Two simulations in the paper connect these models to ordinary Turing machines in prose.** The classification concerns unrestricted feasibility. It makes no hardness claim for the special case of density one. The internal literature search left six sources unread in full, so priority remains uncertain.

## Why the encoding matters

The list with two entries equal to three is written as `11101110`. An algorithm producing a deadline of a million has to write a million ones for that entry alone. A construction that depends on printing the product of many distinct primes could easily exceed its time budget.

The reduction uses private primes to test local constraints. Counting visits over a long common multiple lets the proof infer that separate parts of the schedule agree. The compiler only writes the deadlines needed for individual tests. Its time bound includes computing the output length and every bit, even when the source machine rejects.

## Claims and evidence

| Claim | Result | Evidence |
| --- | --- | --- |
| [T1](paper.md#t1) | Polynomial space membership and a uniform reduction in the specified models | [Lean theorem](verification/lean/UnaryPinwheelScheduling.lean) |
| [C1](paper.md#c1) | PSPACE-completeness under deterministic polynomial-time many-one reductions | T1 and the two simulations in Section 4 |

## Verification

From the repository root run

```sh
python3 tools/verify.py pinwheel-scheduling-explicit-unary-pspace-complete
```

The [verification guide](verification/README.md) identifies the definitions to inspect alongside the theorem. For a quick check of the quantifiers, look for the choice of a single transducer before the universal quantifier over input words. The same program and polynomial bounds must work for every input of the source language.

## Citation

```bibtex
@misc{scidis2026unarypinwheel,
  author = {{Scidis}},
  title = {Pinwheel Scheduling with an Explicit Unary List Is {PSPACE}-Complete},
  year = {2026},
  date = {2026-12-28},
  note = {Discovery package, version 1.0.0}
}
```
