# Full-degree and orientation dimensions can separate in robust learning

Two combinatorial dimensions used to study robust binary learning can diverge on a finite class. The construction has reflexive perturbations that are asymmetric and do not come from a metric. The result concerns these dimensions under the example-counting convention for degree.

## What was discovered

For each k ≥ 1, the constructed finite binary class with reflexive perturbations has full-degree dimension exactly k and orientation dimension between 1 and 3, both attained maxima. For all natural B and k with 3B < k, B times the orientation dimension of the construction is less than k. In particular, the ratio of full-degree dimension to orientation dimension grows without bound as k grows.

The vertices represent samples of robustly labeled examples. A swap changes an example while preserving the remainder of the sample. Full degree records how many distinct examples can participate in a swap. Orientation degree records how many distinct examples can participate in swaps sent out of a vertex after assigning directions to edges.

## Why it matters

Both dimensions use the same graph of possible swaps. The construction isolates what changes when one can choose directions. Every sample in the full-degree witness allows all its examples to be exchanged. Yet at every sample the outgoing swaps can be concentrated on a single example by marking its latest tag. The order comes from comparisons among tags at distinct coordinates.

This exhibits a structural difference between seeing a swap at every coordinate and having to direct many distinct swaps out of the same vertex. A uniform bound on full-degree dimension by a constant times orientation dimension would have to survive this finite example at every k, and the computed dimensions show that it cannot.

## Evidence

| Claim | Statement | Evidence |
| --- | --- | --- |
| T1 | Exact full-degree dimension and bounded orientation dimension for the finite family. | Lean 4 proof and axiom audit |

## Scope and Limitations

The perturbation relation is reflexive and asymmetric. It does not arise from metric balls, so the construction leaves metric perturbation models open. Degree counts distinct examples, rather than edges. The reverse dimension comparison remains open. The machine-checked claim is the dimension separation. It does not include the separate learner bound or the exact orientation value for k ≥ 2.

## Verify

From the repository root, run the following command. The verifier compiles the local Lean target and checks the declaration's axiom dependencies.

```sh
python3 tools/verify.py robust-pac-full-degree-dimension-separation
```

## Citation

```bibtex
@misc{scidis-robust-pac-dimensions-2026,
  author = {{scidis}},
  title = {Full-degree and orientation dimensions can separate in robust learning},
  year = {2026},
  url = {https://scidis.org/d/robust-pac-full-degree-dimension-separation/}
}
```
