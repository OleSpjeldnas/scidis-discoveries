# Four equal shells suffice for generic cryo-EM identifiability

A single cryo-electron microscopy projection collapses a three-dimensional object along an unknown viewing direction. If the viewing rotations are uniform, the population moments of many such images encode rotation-invariant information about the object. Projection mixes contributions from several angular degrees, so it is unclear whether a small number of radial shells retains enough information to distinguish different objects.

## Result

For every harmonic bandlimit L ≥ 2 and every common radial shell count K ≥ 4, the first three projected population moments under uniform viewing rotations determine a real spherical-shell volume outside a proper real-algebraic subset up to a single global O(3) transformation, even among nongeneric competitors.

Here the bandlimit is the largest spherical harmonic degree retained. Every degree uses the same set of labelled radial shells, so the data cannot isolate an angular component merely by looking for a shell on which higher components are absent. An orthogonal transformation includes both rotations and reflections, the unavoidable ambiguity in this projection model.

## Proof and evidence

The second moment gives the Gram matrix of each angular degree by triangular elimination. This gives a gauge in degree one and supplies a way to compare volumes in common coordinates. At three shells, scaling each degree by a different power of a parameter makes selected third-moment rows tend to single couplings between degrees. These couplings recover each direction of the linearized map one degree at a time, up to the orbit tangent directions. This local rank statement alone leaves the possibility of distant collisions.

The fourth shell lets the proof rule out such collisions generically. Mixing it into each of the first three shells makes any persistent alternative solution respond through the same linear map. The degree-wise Gram matrices force that map to be orthogonal on each degree, and the cubic couplings force all those actions to come from one spatial orthogonal transformation. Overlapping quadruples with the same first three shells then cover any larger shell count.

The [paper](paper.md) contains the proof. The [verification guide](verification/README.md) describes exact arithmetic checks of finite cases and the extent of the internal AI review.

## Scope and Limitations

Four shells are sufficient. The proof leaves universal recovery with two or three shells open. It gives a population identifiability guarantee in the stated spherical-shell model, without an efficient algorithm, stability bound, or finite-sample guarantee. The finite rank checks cover low bandlimits. The uniform theorem relies on the written proof.

## Citation (BibTeX)

```bibtex
@misc{cryoem-equal-shell-projected-third-moment-generic-identifiability,
  author = {scidis},
  title = {Four equal shells suffice for generic cryo-EM identifiability},
  year = {2026},
  howpublished = {scidis research result, version 1.0.0}
}
```
