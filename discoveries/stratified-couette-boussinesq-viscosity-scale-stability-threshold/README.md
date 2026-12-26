# Viscosity-scale stability of perpendicularly stratified Couette flow

How large a disturbance can a stratified shear flow tolerate as viscosity falls? In plane Couette flow, the background velocity increases linearly with the cross-stream coordinate. Here the background density varies in a perpendicular direction. This geometry couples waves to the shear and makes the energy of a disturbance harder to control.

The written proof gives a sufficient initial size of $c\nu$ for viscosity $\nu$ between zero and one. For fixed positive stratification, the earlier sufficient scale in Yao's Theorem 1.6 was $\nu^{1+\sqrt{2}/3}$. The difference matters most at low viscosity. Removing the extra power admits a larger range of perturbations as viscosity decreases.

## Scope and Limitations

**The sufficient radius has no proof of optimality. The analytical argument needs independent expert scrutiny.** Internal review left parts of the frequency estimates, initial energy comparison and weighted spatial estimate incompletely checked. The paper states the precise norm used here. Full agreement with every convention of Yao's norm remains unconfirmed.

The system has no rotation. Viscosity and thermal diffusivity must coincide. The streamwise and vertical directions are periodic and the cross-stream coordinate ranges over the real line. At each vertical level the initial cross-stream velocity and buoyancy must each integrate to zero over the other two coordinates.

## Claims and evidence

| Claim | Evidence |
| --- | --- |
| [T1](paper.md#t1) Global strong solution, damping and enhanced dissipation with uniform bounds on the streamwise mean | Written proof in Section 4 and auxiliary rational arithmetic checks |

The proof separates disturbances by vertical frequency. At lower frequencies, shifting the potential vorticity variable cancels a forcing term that would otherwise be expensive to estimate. At higher frequencies, vertical diffusion is strong enough to control growth. The streamwise mean needs its own argument because the background shear does not mix it. An explicit integral formula accounts for the oscillation of the waves driving that mean.

## Verification

From the repository root run

```sh
python3 tools/verify.py stratified-couette-boussinesq-viscosity-scale-stability-threshold
```

See [verification instructions](verification/README.md) for the direct arithmetic check. The calculation tests sample identities and combines the exponents supplied by the proof. It cannot establish bounds over all frequencies or prove global existence. Section 5 explains why the original floating-point diagnostics are excluded.

## Citation

```bibtex
@misc{stratifiedCouette2026,
  author = {{Scidis}},
  title = {Viscosity-scale stability of perpendicularly stratified Couette flow},
  date = {2026-12-26},
  year = {2026},
  version = {1.0.0}
}
```
