# QMBL open problems · ten priorities after the pilot

**Start with the two 36-site Hubbard problems together.** One optimization can yield two independently testable states. Honeycomb 98 is the closest transfer from a winning model. Square 256 is the largest first-state opportunity on this list.

The 2026-12-18 catalog snapshot listed 1,483 open instances among 1,868. Of 789 advertised as supported, 785 passed local parameter checks. Removing the five pilots left 780 candidates. The original audit ran `info`, Hamiltonian construction and both sampler constructors under verifier v1.14 for all ten below. Those checks establish that the verifier can build each problem. Refresh the instance, references and verifier before training.

## Ranked shortlist

Rank weighs scientific value, likely improvement, transfer from the pilot and scoring cost. Confidence is qualitative. **A** screens determinant sectors, fits correlations and evaluates one or two Lanczos steps (LS) with compiled rank updates. **B** trains a symmetry-equivariant neural state with a sign or phase control. A paired label gives the starting method first. The [workbook](QMBL_WORKBOOK.md) covers the pilot implementations and gates.

| Rank | Instance | Method | Win confidence | Total A100 h | Two scores only | Ceiling µs/eval |
|---:|---|:---:|---|---:|---:|---:|
| **1** | [`J1J2/honeycomb-7x7_98_P_0.2`](https://qmbl.org/i/J1J2/honeycomb-7x7_98_P_0.2/) | B | High | 2–5 | 0.5–2 h | 16.22 |
| **2** | [`J1J2/square_256_P_0.52`](https://qmbl.org/i/J1J2/square_256_P_0.52/) | B | Very high, first state | 4–10 | 1.5–5 h | 6.22 |
| **3** | [`Hubbard/square_36_P_12_4`](https://qmbl.org/i/Hubbard/square_36_P_12_4/) | A | Medium–high | 0.5–2 | 0.15–0.6 h | 1,547 |
| **4** | [`Hubbard/square_36_P_24_4`](https://qmbl.org/i/Hubbard/square_36_P_24_4/) | A | Very high, first state | 0.3–1.5 incremental | 0.25–1 h | 923 |
| **5** | [`J1J2/triangular_100_P_0.125`](https://qmbl.org/i/J1J2/triangular_100_P_0.125/) | A | Medium–high, speed dependent | 4–10 | 3–8 h | 15.81 |
| **6** | [`Hubbard/square_64_P_28_4`](https://qmbl.org/i/Hubbard/square_64_P_28_4/) | A | Medium | 1–4 | 0.3–1.5 h | 720 |
| **7** | [`Heisenberg/pyrochlore-2x2x3_48_P`](https://qmbl.org/i/Heisenberg/pyrochlore-2x2x3_48_P/) | A | Medium | 3–8 | 1.5–5 h | 33.29 |
| **8** | [`J1J2/square_64_P_0.5`](https://qmbl.org/i/J1J2/square_64_P_0.5/) | A+B | Medium–low | 4–12 | 2–7 h | 24.88 |
| **9** | [`Hubbard/square_64_P_28_8`](https://qmbl.org/i/Hubbard/square_64_P_28_8/) | A | Medium–low | 3–10 | 0.5–3 h | 720 |
| **10** | [`Heisenberg/kagome-6x6_108_P`](https://qmbl.org/i/Heisenberg/kagome-6x6_108_P/) | B+A | Stretch | 8–24 | 2–8 h | 14.85 |

Estimates assume one promising state family, successful compilation and two full scores. Total hours include optimization and exclude substantial implementation work. The ceiling divides eight hours by the larger seed workload before overhead. Reserve time for compilation, cross-checks, sampling and I/O. A warm kernel near the ceiling needs further optimization.

## What to beat

Energies and one-sigma uncertainties are per site. P denotes a projected reference and X an extrapolation. The last column gives 1,000 times the difference between the variational and reference central values. None of these references is an exact energy. A missing uncertainty remains unknown.

| Rank | Variational incumbent | Best P/X estimate | Apparent gap, milli-units |
|---:|---:|---:|---:|
| 1 | -0.4538 ± 0.0004 | None | Unknown |
| 2 | **No state** | X -0.4920 ± 0.0001 | Undefined |
| 3 | -1.1834 ± 0.0001 | P -1.18525 ± 0.00004 | **1.850** |
| 4 | **No state** | P +0.14809 ± 0.00004 | Undefined |
| 5 | -0.510721 ± 0.000005 | X -0.51195 ± 0.00008 | **1.229** |
| 6 | -1.01391 ± 0.00008 | P -1.01923 ± 0.00006 | **5.320** |
| 7 | -0.5028 ± 0.0002 | None | Unknown |
| 8 | -0.4989634765625 ± 0.000001875 | X -0.4992 ± 0.0001 | **0.2365234375** |
| 9 | -0.7532, σ unreported | P -0.7616 ± 0.0001 | **8.400** |
| 10 | -0.436788 ± 0.000004 | X -0.43947 ± 0.00043 | **2.682** |

## Execution plan

The energy goals below guide development. Compute the actual record threshold with the uncertainty of the frozen state.

### Wave 1 · #3 → #4 → #1 → #2 · about 7–19 A100-hours

**3 · Hubbard 36, 12+12 electrons.** Challenge Levy et al.'s four-layer variational auxiliary-field quantum Monte Carlo (VAFQMC) at $U/t=4$. Three of four orbitals in the final shell are occupied per spin. Enumerate symmetry-adapted fillings and singlet combinations. Compare with number-projected $d$-wave pairing. Optimize Gutzwiller and density factors before 1-LS and 2-LS. Aim below **-1.1840**.

**4 · Hubbard 36, 24+24 electrons.** Apply the bipartite particle–hole transform to the entire optimized state from #3, including occupation-order signs. For the unshifted interaction, $e_{24,24}=e_{12,12}+4(1-24/36)=e_{12,12}+4/3$. Check the identity on a small cluster and compare the two projections from Shi and Zhang. A #3 energy of -1.1840 predicts +0.1493333333. Score #4 independently for first-state candidacy. Both entries share one physical solution.

**1 · Honeycomb 98.** Reuse T2's two-site cells and retrain or restore its final checkpoint. Increase $J_2/J_1$ through 0.10, 0.15 and 0.20. Retain translation and spin inversion while comparing fixed Marshall signs with a learned residual phase. Same-sublattice exchange can invalidate the sign rule. Fu et al.'s LCN uncertainty alone requires an energy below **-0.45460**.

**2 · Square 256.** Seek a first variational entry. Wang et al.'s tensor-product estimate supplies a comparison. Train a compact group-equivariant convolutional network or LatticeViT on 64 or 144 sites, transfer shared weights and fine-tune the phase on 256. Test zero momentum, spin-even parity and the $A_1$ sector. Benchmark before scaling up. The first seed alone costs about 4.631 billion evaluations.

### Wave 2 · #6 → #5 → #7 · about 8–22 A100-hours

**6 · Hubbard 64, 28+28 electrons, $U/t=4$.** Beat Levy et al.'s VAFQMC with a development goal below **-1.0145**. Three of 14 zero-energy orbitals are occupied per spin. Compare symmetry-adapted multideterminants, uniform $d$-wave pairing, antiferromagnetism and stripes. Test doublon–holon and density factors before 2-LS. Keep several bases for #9.

**5 · Triangular 100.** Extend T3's lattice builder to $L=10$. Recheck fluxes, all four boundary twists, shell occupations, rotated states and irreducible representations. Include $(2,-1,-1)$ as a control. Iqbal et al. already used 2-LS. Improve the sector and symmetric Jastrow first, then refit both coefficients. Aim for **-0.5111 or lower**. Qualify throughput before optimization.

**7 · Pyrochlore 48.** Build four-site primitive cells on the periodic $2\times2\times3$ lattice. Challenge Astrakhantsev et al.'s mVMC pair product with uniform and alternating tetrahedron amplitudes, dimer patterns and different fluxes. Compare broken and restored translation symmetry before 1-LS and 2-LS. Aim below **-0.5034**.

### Wave 3 · #8 → #9 → #10 · about 15–46 A100-hours

**8 · Square 64.** Match Nomura's zero-momentum, spin-even $A_1$ projection. Screen fluxes and longer-range pairing and hopping around a projected $d$-wave base. Compare a symmetric restricted Boltzmann machine with a Jastrow correction. A prior 2-LS attempt reached -0.498860. Require a resolved gain on held-out samples before paying for full projection inside 2-LS. Aim below **-0.49905**.

**9 · Hubbard 64, 28+28 electrons, $U/t=8$.** Challenge Gu et al.'s MARCH transformer backflow. Reoptimize #6's candidates with period-four charge and compatible spin stripes against uniform pairing. Add low-rank backflow and doublon–holon terms. Compare matched bases through 2-LS. Aim below **-0.7540**. Check how the current verifier treats the missing incumbent uncertainty.

**10 · Kagome 108.** Compare a three-sublattice equivariant network with a projected $[0,\pi]$ Dirac spin liquid and paired $\mathbb Z_2$ states. Screen boundary sectors and symmetry, then test the best determinant signs as neural features. Existing DSL + 2-LS sits at -0.435787, already 1.001 milli-units above Raikos et al.'s projected ViT. Aim below **-0.43690**.

## Release criteria

For the audited version plan at least 65,536 samples per spin seed and 131,072 per Hubbard seed. Recheck both workloads on the actual verifier. Spin parallel tempering with 4,096 burn-in sweeps can dominate the cost. Freeze the state after independent evaluation. Run `first` and `--second` with distinct seeds, require qualification and agreement within 2.5 joint standard errors, and combine with inverse-variance weights. A new record needs a gain above two joint standard errors. Beating any eligible projected or extrapolated row triggers the second-sampler requirement. Inspect `claim_ready` and `problems`. Report first-state candidates pending leaderboard priority.
