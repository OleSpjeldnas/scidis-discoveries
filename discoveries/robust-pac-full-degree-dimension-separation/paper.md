# Full-degree and orientation dimensions can separate in robust learning

## Abstract

A finite family of robust one-inclusion graphs has full-degree dimension k and orientation dimension at most three. A Lean proof checks the construction and dimension bounds for every positive k. The perturbations need only be reflexive.

## 1. Problem, Prior Work, and Contribution

Montasser, Hanneke and Srebro use orientations of a robust one-inclusion graph to relate combinatorial structure to realizable robust learning. This construction separates their example-counting full-degree and orientation dimensions. Hanneke and Shaeiri give subsequent context for the characterization question.

## 2. Setup, Definitions, and Assumptions

The binary concepts and point domain are finite. The relation U lists permitted perturbations. A hypothesis labels a robust example uniformly across those perturbations. Full and orientation dimensions are those encoded by the predicates `Full` and `Hard` in the supplied source. The counted degree is the number of distinct examples that can be exchanged.

## 3. Main Results

<a id="t1"></a>

**T1.** For each k ≥ 1, the constructed finite binary class with reflexive perturbations has full-degree dimension exactly k and orientation dimension between 1 and 3, both attained maxima. For all natural B and k with 3B < k, B times the orientation dimension of the construction is less than k.

## 4. Method, Construction, and Evidence

A tag carries a coordinate, Boolean predictions and trits for its comparisons. At distinct coordinates the trits define a cyclic asymmetric comparison. A valid facet has one tag per coordinate, a total order under the induced comparison, and agreement with each later tag's prediction of every earlier tag's label.

Each coordinate has a shared perturbation point. A tag can perturb to itself or its shared point, while a shared point can perturb everywhere. Two anchors impose fixed labels. The binary hypothesis assigned to a facet makes precisely its selected tags robust. Deleting one tag permits opposite-label replacements, giving full degree k. The upper bound follows from the number of robust tags per hypothesis.

For each valid sample orient swaps using its most recent tag. The two exchanged tags have the same coordinate and are compared only with the common tags at other coordinates. At least one exchanged tag must be the marked latest tag of its endpoint. Choose an eligible endpoint as tail. All outgoing exchanges there then involve the marked example. The Lean proof turns this orientation bound into the upper bound on `D`; a singleton swap supplies the lower bound.

The complete construction, maximum witnesses and quantified bounds are in [RobustPacSeparation.lean](verification/lean/RobustPacSeparation.lean), ending in `RobustPacSeparation.main_theorem`.

## 5. Limitations and Open Questions

The perturbation relation is reflexive and asymmetric. It does not arise from metric balls, so the construction leaves metric perturbation models open. Degree counts distinct examples, rather than edges. The reverse dimension comparison remains open. The machine-checked claim is the dimension separation. It does not include the separate learner bound or the exact orientation value for k ≥ 2.

## 6. Provenance, Verification Summary, and References

The construction received documented internal review. The Lean proof checks the encoded definitions and theorem. Correspondence of those definitions to the literature is assessed by reading the definitions and the cited equations.

### References

- Montasser, Hanneke and Srebro. [Robust one-inclusion framework](https://arxiv.org/abs/2209.07369), equations (7)–(12).
- Hanneke and Shaeiri. [Subsequent context on the characterization question](https://arxiv.org/abs/2609.24260v2), §1.5.
