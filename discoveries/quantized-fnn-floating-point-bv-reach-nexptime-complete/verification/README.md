# Verification

## Run

From the repository root:

```bash
python3 tools/verify.py quantized-fnn-floating-point-bv-reach-nexptime-complete --publish
```

The Lean package is a local workspace. To build it directly:

```bash
cd discoveries/quantized-fnn-floating-point-bv-reach-nexptime-complete/verification/lean
lake build
```

A full build takes a few minutes and needs no downloads beyond the pinned toolchain.

## Requirements

- Python 3 for `tools/verify.py`.
- elan and Lake with the toolchain pinned in `verification/lean/lean-toolchain` (`leanprover/lean4:v4.36.0`).
- No Mathlib or other dependencies: the package uses core Lean only.

## What is checked

The verifier builds each target module and audits every listed declaration with `#print axioms`. The allowed axioms are `propext`, `Classical.choice` and `Quot.sound`; `sorryAx` and compiler-trust axioms are rejected.

| Claim | Declaration | Module | Evidence |
| --- | --- | --- | --- |
| T1 | `QFnnReach.reduction_correct_lsb_signed_biased` | `QFnnReachSigned` | Compilation and axiom audit |
| T2 | `QFnnReach.reduction_correct_lsb_signed_uext` | `QFnnReachSigned` | Compilation and axiom audit |
| T3 | `QFnnReach.reduction_correct_msb_signed_biased` | `QFnnReachSignedBiased` | Compilation and axiom audit |
| T4 | `QFnnReach.reduction_correct_msb_signed_uext_uncond` | `QFnnReachSignedUextUncond` | Compilation and axiom audit |
| T5 | `QFnnReach.reduceZBiased_size`, `QFnnReach.reduceZBiased_consts` | `QFnnReachSigned` | Compilation and axiom audit |
| T5 | `QFnnReach.reduceZ_size`, `QFnnReach.reduceZ_consts` | `QFnnReachZero` | Compilation and axiom audit |
| T5 | `QFnnReach.reduceMSBBiased_size`, `QFnnReach.reduceMSBBiased_consts`, `QFnnReach.reduceMSBBiased_log2_p` | `QFnnReachSignedBiased` | Compilation and axiom audit |
| T5 | `QFnnReach.reduceMSBUext_size`, `QFnnReach.reduceMSBUext_consts`, `QFnnReach.reduceMSBUext_log2_p` | `QFnnReachSignedUextUncond` | Compilation and axiom audit |
| T6, T7, N1 | none | none | Manual review of the written proofs |

## How to inspect the evidence

- `QFnnReachDefs.lean`: the word layout `bit`, BV syntax with `Term.ev` (LSB-first literals) and `Fml.holds`, the tiling interface `TilingInst`, `TilingInst.wf` and `TilingInst.Solvable`, and the core construction (`phi1F`, `netL`, `phi2F`, `spF`, `eqM`, `LOW`, `mkExp`).
- `QFnnReachSigned.lean`: the signed float model `FZS`, `FZS.wf`, `FZS.scaledVal` and `FZS.word`; the codecs `ExpEnc`, `UnsignedExtEnc` and `biasedEnc`; the arithmetic interface `SignedArith` and the neuron `SignedArith.neuron` (fold over the summation order, bias last); `Inst.SatSignedLSB`; `reduceZBiased`; Theorems 1 and 2; the MSB-first satisfiability predicate `InstMSB.SatSignedMSB`; and the biased MSB-first construction `reduceMSBBiased`.
- `QFnnReachZero.lean`: `reduceZ` and its size and literal bounds.
- `QFnnReachMSB.lean`: `Term.evMSB` (MSB-first literals), the neuron kinds `NeuronG`, the basis-step formula `stepFml`, the window gadget (`pinFml`, `Lt`, `expT`) and `reduceMSB`.
- `QFnnReachSignedBiased.lean` and `QFnnReachSignedUextUncond.lean`: Theorems 3 and 4. The second file defines `SignedArithH` (exact quantization of $1/2$), the constant neuron `constHalf` and `reduceMSBUext`.
- Each correctness theorem quantifies over every arithmetic `R`, every summation-order family `ord` with `(ord v).Perm (List.range d)`, and, for T2 and T4, every codec `enc`.
- Several source files end with `#print axioms` commands, so a plain `lake build` also prints axiom lists.

## Scope and limitations

The automated check covers only the Lean statements listed above. It does not check:

- the polynomial running time of the reductions;
- the NEXPTIME-hardness of exponential square tiling with a first-row prefix (cited for a boundary-constrained variant; the adaptation is a sketch);
- NEXPTIME membership (Proposition 14 of Alsmann, Lange and Sälzer, cited) and hence the completeness claim `T7`, which holds only for effective arithmetic and codecs and summation orders computable in polynomial time from the instance;
- the non-effective codec construction of `N1`;
- the correspondence between the Lean definitions and the published problem (literal bit order, zero, signed exponent range, word length, bias position);
- the parameter bounds of `T4`, which are read off the definition of `reduceMSBUext`;
- that the arithmetic interfaces are inhabited (argued in the paper, Section 4.9).

IEEE-754 special values are outside the model.
