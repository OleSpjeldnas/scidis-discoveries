# QMBL reference manual & agent workbook

Use this manual to choose a state, test the physics cheaply and decide whether two official scores are worth buying. [The scoreboard](README.md#verified-scoreboard) links the five final receipts. [The roadmap](ROADMAP_TOP10.md) applies the same decisions to ten new instances.

## 1. Quick-start decision tree

Start with the exact `instance_id`. Read the JSON and run `op_verify.py info --instance-file "$inst"`. Write down the boundary conditions, cell and site order, $N$, couplings, spin populations, filling, shell degeneracy and best **variational** method including projection and Lanczos order. Build the Hamiltonian and both samplers before allocating a GPU. An API listing alone does not test geometry.

| Question | First experiment | Switch or stop when… |
|---|---|---|
| Is this a chain in a Gaussian orbital basis with manageable entanglement and supported sampled scoring? | **C · DMRG → JAX MPS**. Reproduce a short chain by full summation, then increase bond dimension. | The verifier requires a different representation or connected configurations exceed the scoring budget. |
| Is the spin graph bipartite with unfrustrated antiferromagnetic exchange and a known sign? | **B · Equivariant LatticeViT + Marshall sign**. Learn a positive amplitude and test spin inversion. | Frustrating bonds invalidate the sign argument. Compare a residual phase head and A on the actual lattice. |
| Is the incumbent a projected spin liquid, paired determinant or Lanczos-corrected state? | **A · Projective symmetry group (PSG) and flux-sector screen → compiled Sherman–Morrison Lanczos `log_psi`**. Match the incumbent order with a stronger base. | No sector wins on fresh chains, or a warm throughput test fails. Revisit the base or try B before raising the order. |
| Are there holes or itinerant fermions? | **A**. Compute $n=(N_\uparrow+N_\downarrow)/N$ and hole fraction $1-n$. For t–J forbid doubles. For Hubbard test the Fermi gap at the exact filling. | An open shell needs symmetry-adapted occupations, paired and stripe controls. A closed shell justifies a Fermi-sea control. |
| Is there no variational row? | Use the cheapest credible branch above. Compare with any projected or extrapolated references and run both variants. | Report `first_state_candidate` until priority is established. |

For a large $N$ spin target, test the actual number of replicas, sweeps and padded connections early. If the incumbent already uses 2-LS, adding 2-LS to the same base is a control. For a neural incumbent with a known sign, first try B with an exact sign and a matched-compute control.

## 2. Technique reference

### Five measured outcomes

These are per-site combined estimates. The last column adds the two score wall times in minutes, excluding training. Positive gains mean lower energy. T1 compares with a projected estimate. T2–T5 compare with the prior variational record.

| Target and state | Combined energy/site | σ/site | Gain/site, rounded | Stored scalars | Warm A100 ms/eval at batch 256 | Two scores, min |
|---|---:|---:|---:|---:|---:|---:|
| T1 MPS | -0.4819791642785564 | 1.134188295909452e-07 | 1.164279 µHa | 327,680 | Unreported | 113.96 |
| T2 LatticeViT | -0.5460126295575988 | 8.805477197157627e-07 | 3.912630 milli-J₁ | 60,792 | Unreported | 27.53 |
| T3 Signed DSL 2-LS | -0.512511856662462 | 2.3529305915605084e-05 | 0.561857 milli-J₁ | 2 | Unreported | 11.20 |
| T4 t–J 2-LS | -0.6633667426662222 | 5.6002760316643924e-05 | 20.706743 milli-t | 96 | 0.007210816406200138 | 45.09 |
| T5 Hubbard v4 3-LS | -0.9149610752426722 | 4.897163482944322e-05 | 0.132950 milli-t | 132 | 0.3532161484400831 | 518.61 |

Counts come from the model shapes, including fixed fields in the parameter tree. T1 counts dense tensor slots with padding. T4 has 92 base entries, two polynomial coefficients, a shift and an unused zero extension coefficient. T5 has 101 base entries, a shift, nine coefficients, six outer weights and 15 frozen quadratic/tilt/centering entries. These counts exceed the number of independent directions when symmetry, gauge or fixed values constrain a state.

Only T4 and T5 have archived warm A100 microbenchmarks. T3's **0.157 ms/eval** at batch 256 was measured on CPU. Dividing a score by its sample count includes burn-in, proposals, connected states, compilation and checks. It cannot recover kernel latency.

### Exact seed ledger

The first variant uses seed 1 and the second uses seed 2. Agreement measures the distance between seeds in units of their joint error. It is different from significance against a record.

| Target | First energy/site | First wall s | Second energy/site | Second wall s | Agreement σ |
|---|---:|---:|---:|---:|---:|
| T1 | -0.48197917360989395 | 5174.446955711 | -0.481977610505707 | 1662.9649648100021 | 1.0616480120584924 |
| T2 | -0.5460125651830231 | 1189.132368016999 | -0.5460126620830584 | 462.58466481899995 | 0.051965608161221234 |
| T3 | -0.5124998541985657 | 344.7574010979988 | -0.5125169559941971 | 327.00776251400384 | 0.3324931640513338 |
| T4 | -0.6634563669459248 | 995.8994282399999 | -0.663277025825723 | 1709.6113783420003 | 1.6011808641371863 |
| T5 | -0.9148529445337756 | 17544.541352823002 | -0.9150660300695661 | 13572.330677853002 | 2.1753599622941238 |

The [JSON ledger](results.json) retains each seed's uncertainty, sample count, state hash and verifier version. The comparisons below distinguish these official measurements from training diagnostics, CPU screens and earlier pilot runs. Energies use Ha/atom for H chains, $J_1$ for spins and $t$ for t–J and Hubbard. The pilot shorthand “mHa” on lattice runs refers numerically to thousandths in $t=1$ units.

### C · T1 · Compress the chain before scoring

**Use for** open H chains with localized correlations. At spacing 3.6 in STO-6G, the 20-atom winner scored **-0.481979164** Ha/atom rounded, a signed difference of **-1.16 µHa/atom** from FCIQMC. The comparison uses the projected central value. There was no variational incumbent.

1. Generate integrals with the verifier's chemistry routines. Run [block2 SZ-DMRG](code/target1_hchain/run_dmrg_hchain.py) at bond dimensions 16 → 32 → 64, ending with noise-free sweeps. Export `A[N,4,χ,χ]` with the two boundary indices at zero. The pilot exporter recorded 25.544 s for its DMRG and export stage. Budget scoring separately.
2. [Contract in JAX](code/target1_hchain/mps_jax.py). The verifier supplies all down occupations then all up. Gather local index $n_\uparrow+2n_\downarrow$ and restore permutation parity $(-1)^{\sum_j n_{j\downarrow}\sum_{i\le j} n_{i\uparrow}}$. Check a doubly occupied site explicitly.
3. Multiply all four local matrices in one batched product, gather the observed occupation and rescale at each site. Carry the log norm and phase separately. The pilot floors log magnitudes at -150 and caps concrete internal batches at 16,384. Test the direct symbolic branch too.
4. The [H4 exact gate](pilot_receipts/target1_hchain20/ed_gate_h4.json) found a total-energy difference of 1.1306511282782594e-12 and a relative difference of 5.868689618785519e-13. Stop on a parity error even when log magnitudes agree.

A general two-electron operator can generate $O(N^4)$ connections per configuration. A Lanczos amplitude would have to sum those connections again inside every verifier call, including calls on connected configurations. Here the MPS already reaches the reference scale. Spend the next hour on batching and independent scoring.

### B · T2 · Learn the honeycomb amplitude

**Use for** the periodic 7×7 two-site honeycomb with nearest-neighbour antiferromagnetic exchange. The [LatticeViT](code/spin_nqs/models.py) scored **-0.546012630** rounded, **-3.91 milli-$J_1$** relative to Fu et al. (2024).

- Tokenize each pair of A/B spins in verifier cell order. On 49 tokens, use four width-48 blocks with six heads. Index attention weights by periodic relative cell displacement. A shared readout and a sum over cells give translation invariance. This implementation does not impose every point-group operation.
- Evaluate $x$ and $-x$ together and average the **amplitudes** by log-sum-exp. Multiply by $(-1)^{N_{B,\downarrow}}$ with odd-index sites in B. Because B has 49 sites, the sign carries odd spin-flip parity and the learned factor is even. Verify translation, parity and the sign of a nearest-neighbour exchange numerically.
- Train with spin-conserving exchange and stochastic reconfiguration (SR). Compare against `build_control` with the same sampling budget. The winner was `state_last.msgpack`. The training minimum and its checksum are insufficient to identify that file.
- For frustrating $J_2$, measure a fixed-sign control and a complex residual phase on fresh chains. Check the head shapes before transferring weights. The unfrustrated guarantee ends when same-sublattice antiferromagnetic bonds appear.

### A · T3 · Screen sectors at the target size

A Dirac spin liquid (DSL) starts with a flux pattern for auxiliary fermions. Boundary twists can give different projected states on one physical torus. A point-group irreducible representation (irrep) selects how those states combine. Confirm the flux products, translation and rotation actions in a common gauge before adding amplitudes.

For the 8×8 triangular $J_2/J_1=1/8$ pilot, enumerate periodic (P) and antiperiodic (AP) twists. P/P hits four zero modes. AP/P, P/AP and AP/AP are closed shells cycled by a 120° rotation. In [the implemented order](code/spin_nqs/models_dsl.py), form $D=2D_{\rm AP/P}-D_{\rm P/AP}-D_{\rm AP/AP}$. This real zero-sum direction competes with the equal sum. A positive multiplicative Jastrow cannot change a wrong sign or fill an exact node.

| Bare sector | 16 sites, exact enumeration | 64 sites, diagnostic Monte Carlo |
|---|---:|---:|
| AP/P | -0.511423 | -0.502389 |
| Equal sum (1,1,1) | **-0.530271** | -0.490765 |
| Zero sum (2,-1,-1) | -0.501015 | **-0.504070** |

**The preference reversed.** Never use 4×4 exact diagonalization (ED) alone to choose a 64-site irrep or a doped basin. Use ED for implementation tests. Recompute shells, compatible momenta, sector overlaps and signs at the final size.

| Diagnostic | Gain in milli-$J_1$/site | Comparator |
|---|---:|---|
| Bare | +1.730 ± 0.031 | Paired screen against rotation-averaged single sector |
| 1-LS | +0.930 ± 0.031 | Paired screen against single-sector 1-LS |
| 2-LS | +0.636 ± 0.103 | CPU holdout -0.512586 against Iqbal's -0.511950 |

The often-quoted +0.64 at 2-LS came from the CPU screen. The final gain was **+0.561857** milli-$J_1$/site. The [combined score](pilot_receipts/target3_triangular64/combined.json) rounds to **-0.512512** after **11.20 minutes** of scoring. Including Iqbal's 0.000004 error gives **23.54σ** from full precision. The pilot shorthand 23.6σ uses rounded inputs. This is a nominal comparison. The [first seed](pilot_receipts/target3_triangular64/score_1.json) has a Hill tail index of 1.89 and the verifier warns that its sigma is unreliable.

### A · Compiled 1-LS and 2-LS for T3 and T4

A Lanczos step (LS) adds a Hamiltonian power to a variational basis. Define $K=H-E_0$ in **total Hamiltonian units** and $B_p(x)=(K^p\Psi_0)(x)$. The exported function evaluates

$$
\Psi(x)=B_0(x)+\alpha_1 B_1(x)+\alpha_2 B_2(x),\qquad
\log\Psi=\log|\Psi|+i\pi\,\mathbf{1}_{\Psi<0}.
$$

1. For each sector factor the occupied matrix $M$ once. Replacing row $i$ by $r$ has determinant ratio $(rM^{-1})_i$. Use LU solves for all candidate rows. For multiple replacements take the corresponding small minors. This is the determinant-lemma form of Sherman–Morrison and its low-rank extension.
2. Include diagonal contributions at each intermediate configuration. [T3](code/spin_nqs/models_dsl_lanczos_v2.py) separates reversal, shared-site and disjoint exchanges. Contract the disjoint minors without materializing a tensor of every exchange pair. Combine sectors **after** evaluating their powers. The winner uses $K=H_{\rm Pauli}+128.61696$ and $(\alpha_1,\alpha_2)=(-0.15,0.004)$.
3. At a node, $B_0$ can vanish while $B_1$ or $B_2$ survives. Return amplitudes directly. Flag ill-conditioned factorizations, repair exceptional configurations using the SVD and interpolation paths in the code, and test singular cases separately. Avoid dividing by an intermediate determinant or clipping away its neighbours.
4. On new problems fit coefficients by minimizing the Rayleigh quotient in the small basis, solving $H_B c=E S_B c$ with the overlap matrix $S_B$. Inspect its conditioning and reject unstable directions. Compare orders on independent samples. Stochastic edges can estimate fit moments. The submitted `log_psi` must sum the required paths deterministically.

**T4 · eight holes, 28+28 electrons, $J/t=0.4$.** Start with a projected singlet pair determinant and density/spin shell Jastrows. In [the t–J kernel](code/fermion_nqs/models_tj_lanczos_v2.py), keep particle labels across hops, enforce no double occupancy and include the extra minus sign on exchange. Brute-force both hopping and exchange parities. The trainer uses $K=H+41$.

| t–J stage | Development energy/site | Warm A100 ms/eval, batch 256 |
|---|---:|---:|
| Base | -0.6431954668419615 | 0.0010401289065598007 |
| 1-LS | -0.6590080707342627 | 0.0023066953125372436 |
| 2-LS | -0.6632751899504818 | 0.007210816406200138 |
| Extended 2j | -0.6543224556545126 | Unreported |

The [development samples](pilot_receipts/target4_tj64/energy.json) favour 2-LS over 2j. The [benchmark](pilot_receipts/target4_tj64/benchmark.json) measures model cost. Official 2-LS scored **-0.663367** rounded, a signed change of **-20.71** milli-$t$/site from Sorella et al. (2002) and **-14.11** from the prior v1 backflow run (-0.6492545422632227).

### A · T5 · When to pay for cubic Lanczos

**Use when** the optimized base has stable signs and the quadratic state still misses a strong incumbent. The 8×8 $U/t=8$ run has **25 per spin**, or 14 holes. Do not reuse its closed-shell assumption at 28 per spin.

1. **Establish the base.** [Stage A](code/fermion_nqs/models_v2.py) fills a closed shell with gap about $0.586t$. Form the translational pair kernel from occupied momenta, average opposite displacements and retain 64 entries. Add 14 density and 14 spin shell weights, one Gutzwiller penalty and eight doublon–holon (DH) weights. Count neighbouring holons around a doublon and vice versa, with count four as the zero reference. This gives 101 physical entries.
2. **Try quadratic first.** [v3](code/fermion_nqs/models_hubbard_lanczos_v3.py) adds two fitted coefficients, giving 103 entries plus the stored shift. The earlier two-seed score was -0.91167184858185, still about 3.156 milli-$t$/site above mVMC. The earlier A100 80 GB benchmark measured 0.01072648203148674 ms/eval at batch 256. The two scores took 551.2175953130063 and 649.9727523490001 s.
3. **Guard joint 1-LS SR.** Start from the 600-step base. Differentiate the one-step energy with respect to physical parameters. On 8,192 fresh guard samples require both base and corrected paired changes to satisfy $\Delta E+1\,{\rm SE}\le0$ and overlap ESS fraction above 0.5. Retest an accepted sequence on twice as many samples. The [v4 history](pilot_receipts/target5_hubbard64/summary.json) shows **0 of 40 accepted**. The guard preserved the original base.
4. **Separate hopping and interaction.** Write $H=T+V$, $V=UD$, $K=H+56.6$, $b=D-4$ for doublon count $D$. Use the seven operators $\{1,K,K^2,b,b^2,bK,[K,b]\}$ on the base. For $[K,b]$, weight each signed hop $x\to y$ by $b(y)-b(x)$. Reuse single-hop sums. This recovers independent kinetic and potential coefficients without another hop depth.
5. **Group the cubic paths.** Only $T^3$ requires three actual hops. The pilot CPU count went from 3,089,052 ordered paths to 695,151 after grouping disjoint triples and keeping overlaps, a **4.44× path-count reduction**. This factor does not predict wall speedup. The [v4 evaluator](code/fermion_nqs/models_hubbard_lanczos_v4.py) uses multiplicities 6 for isolated triples, 3 for a dependent pair plus spectator, 2 for a bridge joining two independent first edges, and 1 for fully ordered cases. Track spin orbitals and repeated particle labels. Compare against explicit ordered sums, including nodes.
6. **Add the outer factor.** The six features $F$ are centered doublon count, isolated doublons, isolated holons, nearest-neighbour spin and charge correlations, and next-nearest spin correlation. Freeze a quadratic $P_2$ and its fitted tilt $u$ and center $\mu$. Append $K^3\Psi_0$ and $(e^{(F-\mu)\cdot u}-1)P_2(K)\Psi_0$ to the seven columns. Fit the nine coefficients and a final multiplier $e^{F\cdot\theta}$. Keep that last multiplier outside the polynomial.
7. **Budget the fit and the score separately.** [The trainer](code/fermion_nqs/train_hubbard_lanczos_v4.py) resumed `stage_a.msgpack`, used 65,536 fit samples, 262,144 holdout samples, four sampled edges and cubic chunk 16. Its elapsed time was 2643.800903617 s. The official cubic score took another 8.64 hours across both seeds.

| CPU mechanism screen | Paired gain, milli-$t$/site | Decision |
|---|---:|---|
| Full $C_{4v}$ projection at 2-LS | 0.129 ± 0.045 | Small return for up to four orientations |
| Seven-term basis | 0.317 ± 0.110 | Reuse hop sums |
| Six-feature outer factor | 0.597 ± 0.163 | Keep the cheaper feature set |
| Joint 1-LS update transferred to 2-LS | 0.587 ± 0.724 | Test with guards |
| Cubic alone | 2.491 ± 0.726 | Benchmark throughput |
| Cubic plus generalization and outer factor | 2.983 ± 0.980 | Evaluate the whole state |

These exploratory gains used a separate 160-step CPU base and overlap substantially. Never sum them. The final [3-LS measurement](pilot_receipts/target5_hubbard64/ls3_v4_combined.json) rounds to **-0.914961**, about **3.289 milli-$t$/site** lower than v3. It beat mVMC (-0.914828125) by **2.58σ** including the incumbent error, and also fell below FN-GFMC (-0.913753125). The projected CP-AFQMC reference remains lower.

### When to stop adding neural capacity

| Problem | Earlier pilot comparison, rounded per site | What changed the decision |
|---|---|---|
| T3 | ViT -0.504168 → 25,843-parameter DSL backflow -0.506366 → two-coefficient 2-LS -0.512512 | The incumbent's DSL already gained 7.660 then 1.880 milli-$J_1$ from Lanczos. Match its order and improve the sector. |
| T4 | v1 neural backflow -0.6493 → v2 2-LS -0.6634 | The simpler base alone was worse. Test the corrected state before discarding the base. |
| T5 | v2 backflow, 17,909 parameters, -0.8952 → v3 2-LS -0.9117 → v4 cubic -0.9150 | The closed shell offered little sector gain. Spend on explicit kinetic paths after optimizing the correlations. |

These comparisons include earlier experiments outside the 28-file winner archive. They compare complete runs with different budgets. They do not isolate the causal effect of parameter count. Keep a neural control when signs are known, or when a learned phase wins on held-out target-size samples. If rolling energy plateaus outside the incumbent margin and tails worsen, revisit support and symmetry before lengthening SR.

## 3. Mandatory verification and engineering checklist

### Before a full GPU run

- [ ] **Check geometry and normalization.** Compare bonds, twists, signs, particle numbers and diagonal terms with the verifier. Divide spin Pauli totals by $4N$ and these fermion totals by $N$. Apply the same divisor to errors. Keep $K$ in total units.
- [ ] **Test exact actions.** On a small cluster compare every implemented $K^p\Psi_0$ with independent brute-force action. Require relative norm error below $10^{-12}$, testing absolute residuals at zeros. Include singular and near-singular matrices, exchange, reversal, overlapping hops and exact cancellation. Use H4 full summation for C. For B test parity, translations and amplitudes against a direct implementation.
- [ ] **Run `op_verify.py logpsi-check`.** Aim for 0.0 for both maximum log-magnitude and phase differences. Inspect configuration count, finite outputs and the actual `pass` flag. T1–T4 achieved zeros. The [T5 quadratic check](pilot_receipts/target5_hubbard64/ls2_v4_check.json) did too. The [winning cubic check](pilot_receipts/target5_hubbard64/ls3_v4_check.json) passed with `max_abs_dlog_abs = 1.0857093002414331e-11` and `max_abs_dphase = 0.0`. Investigate discrepancies before accepting roundoff.
- [ ] **Test symbolic export.** Enable x64. Compare `jax.export` against direct application on odd and regular batches and the intended score sizes. Keep batch dimensions symbolic, avoid Python branching on traced values, and verify the all-ones dummy initialization. The configuration generator filters nonfinite logs, so also test nodes separately.
- [ ] **Warm the GPU before booking both scores.** Compile first, synchronize with `block_until_ready()`, then take a median over timed batches. Separate proposal and connected-state batch sizes. Estimate hours as $\sum_b n_b\,{\rm ms/eval}_b / 3{,}600{,}000$ per seed. Add compilation, sampler, kernel-check and I/O time. Stop and optimize if either approaches the **8 h per-seed cap**.

### Runtime and numerical traps

| A100-SXM4-40GB warm ms/eval | Batch 64 | Batch 128 | Batch 256 |
|---|---:|---:|---:|
| T4 2-LS | 0.013827187499870774 | 0.009680164062331187 | 0.007210816406200138 |
| T5 v4 quadratic | 0.014704515621133396 | 0.010610679687772517 | 0.009136472655768557 |
| T5 v4 cubic | 0.6564395156232194 | 0.47352756249807726 | 0.3532161484400831 |

T5's cubic projection counted 35,913,728 and 44,048,384 model evaluations. The two pre-overhead ceilings were 0.8019217609489051 and 0.6538264831690533 ms/eval. Its planned 6.55 and 4.67 model-hours differ from the measured 4.87 and 3.77 wall-hours. Keep forecasts and actuals separate.

- [ ] **Set chunks independently.** `first` counts samples in the generic local-energy evaluation. `--second` counts connected **configurations** per compiled `own_local_energy_fn` call, default `OWN_CHUNK=8192`. Copying 16 from seed 1 to seed 2 caused a reported **24× slowdown** on H20. Use 16 and 8192 there. The stalled attempt is outside the final receipts. Smaller explicit second chunks suit memory-heavy cubic kernels.
- [ ] **Keep forward-mode differentiation available.** NetKet `VMC_SR(on_the_fly=True)` uses Jacobian-vector products. A `jax.custom_vjp` alone blocks forward mode. See [`safe_slogdet`](code/spin_nqs/models_dsl.py) for `jax.custom_jvp`. Use $d\log|\det A|=\mathrm{tr}(A^{-1}dA)$, zero sign tangent, and a primal-only singularity mask so the tangent remains linear. Test both JVP and reverse gradients. Log how often the -60 cutoff fires.
- [ ] **Preserve the determinant at initialization.** Never add `virt_reg > 0` when claiming a pure Hartree–Fock or Fermi-sea determinant. Mixing virtual orbitals changes the occupied state. T5 v1's reported step-zero penalty was 91 milli-$t$/site. Compare against the product of the two occupied Slater determinants before enabling correlations. The copied v1 helper contains the historical regularized branch. Use `models_v2.build_stage_a` for the closed-shell Hubbard start.
- [ ] **Rescreen doping and size.** Verify shell gaps, symmetry eigenvalues and overlaps at the target filling. A small-cluster winner can be in the wrong basin. Never infer a sign sector from lattice shape alone.

### Selection, qualification and custody

- [ ] **Separate training, selection and measurement.** Save the last state and several snapshots chosen by rolling statistics. Rank on fresh chains, freeze a single state and reserve independent holdout and verifier seeds. T3 v1's step-573 training estimate of -0.508272 became about -0.506366 on verification. Even a minimum of $E+2\sigma$ over many steps is biased.
- [ ] **Inspect weight concentration.** With importance weights $w$, compute $\mathrm{ESS}=(\sum w)^2/\sum w^2$ and jackknife by chain. T5's cubic holdout had ESS 23944.92709482978 out of 262144. Its reweighted energy was -0.9159340616256931 with chain error 0.0008284499329849117. Rounded, **-0.91593 ± 0.00083** became **-0.91496 ± 0.00005** in direct verifier MCMC. Use reweighting for screening and direct samples for the claim.
- [ ] **Read each gate.** Check split $\hat R$, bulk and tail ESS, modes, thermalization, tail warnings, imaginary residuals and kernel cross-checks. All ten winning seed cards say `warn` and `qualified: true`. Keep the warnings. If sampling is suspect, diagnose and rerun independently.
- [ ] **Combine once.** Require matching state hashes, distinct seeds, qualified cards, `first` and `second`. For positive errors use $w_i=1/\sigma_i^2$, $\bar e=\sum w_i e_i/\sum w_i$, $\bar\sigma=1/\sqrt{\sum w_i}$. Require $|e_1-e_2|/\sqrt{\sigma_1^2+\sigma_2^2}\le2.5$. A record requires $e_{\rm prior}-\bar e>2\sqrt{\bar\sigma^2+\sigma_{\rm prior}^2}$. Beating any eligible projected or extrapolated row requires the second sampler for claim readiness. Inspect `verified`, `claim_ready`, `problems` and the record or candidate flag.
- [ ] **Persist outside the runtime.** In a browser notebook mount durable storage, verify writes and save after each gate. For headless runs check that storage is actually attached and that a new session can read a test artifact. Copy checkpoints, hashes, source, instance, environment, logs and each score as they finish. Never assume a shell background process, notebook output or ephemeral disk survives a disconnect.
- [ ] **Disclose custody.** Pilot Colab lacked namespace support. `QMBL_CHILD_SANDBOX=0` kept the export child without namespaces. Use only trusted code in that mode. Keep the normal sandbox when available and record the actual isolation and version for each seed. Hash the exact file scored, especially after switching from best to last.

### Run sheet

Copy this into the experiment log before launching. Keep failed gates alongside successes.

```text
Instance / snapshot / verifier revision / divisor
Boundary / filling / shell gap / symmetry candidates
Prior method / LS order / energy ± sigma / projected references
Control and candidate / paired gain ± error / overlap ESS
Small action residuals / node checks / logpsi errors / export batches
Device / warm ms per configuration by batch / estimated hours per seed
Frozen checkpoint / SHA-256 / state spec / training and selection seeds
First and second chunks / samples / wall seconds / warnings / state hashes
Agreement / combined energy ± sigma / margin / flags / custody / archive
Decision and next falsifiable experiment
```

## Reproduction recipes

Run from `qmbl/` in Bash with `VERIFIER_DIR` pointing to the [verifier](https://github.com/quantum-many-body-leaderboard/verifier). Use the matching verifier requirements (JAX 0.8.3, NetKet 3.22.4, Flax 0.12.6 for the reconstruction), matching GPU plugin and, for T1, the chemistry requirements plus `block2` providing `pyblock2`. Use fresh output directories and retain them. Choose one target block after setup. These are training recipes based on the pilot launchers. Retraining can change the state and its hash. T3 can also be rebuilt byte-for-byte using the [short recipe](README.md#rebuild-and-score-the-triangular-winner).

```bash
set -euo pipefail
export JAX_ENABLE_X64=1
v="$VERIFIER_DIR/op_verify.py"
i=code/instances
o=$(mktemp -d)
echo "$o"
```

**T1** · Build both chains. Check the small state before full scoring.

```bash
for n in 4 20; do
  python3 code/target1_hchain/run_dmrg_hchain.py --verifier-dir "$VERIFIER_DIR" \
    --instance-file "$i/Hchain/chain_${n}_O_R3.6_sto6g.json" --bond-dims 16,32,64 \
    --out-npz "$o/h$n.npz" --out-meta "$o/h$n.json"
done
python3 "$v" ed-gate --small Hchain/chain_4_O_R3.6_sto6g \
  --instance-file "$i/Hchain/chain_4_O_R3.6_sto6g.json" --seed 1 \
  --state "jax:$PWD/code/target1_hchain/mps_jax.py:build" --params "$o/h4.npz"
```

**T2** · Use the final checkpoint.

```bash
python3 code/spin_nqs/train_spin.py --verifier-dir "$VERIFIER_DIR" \
  --instance-file "$i/Heisenberg/honeycomb-7x7_98_P.json" --out-dir "$o" \
  --arch vit --n-steps 1200 --n-samples 4096 --n-chains 64 --chunk-size 512 \
  --lr-start 0.03 --lr-end 0.003 --diag-shift-start 1e-2 --diag-shift-end 1e-4 \
  --momentum 0.8 --seed 42
```

**T3** · Keep the two fixed coefficients for reproduction. Raise the step count only for a new optimization experiment.

```bash
python3 code/spin_nqs/train_dsl_lanczos_v2.py --verifier-dir "$VERIFIER_DIR" \
  --instance-file "$i/J1J2/triangular_64_P_0.125.json" --out-dir "$o" \
  --arch two --n-steps 0 --check-ed --benchmark
```

**T4** · Check the enumerated nine-site case, then train and fit the polynomial.

```bash
tj=(python3 code/fermion_nqs/train_tj_lanczos_v2.py --verifier-dir "$VERIFIER_DIR"
    --instance-file "$i/tJ/square_64_P_h8_J0.4.json" --out "$o")
"${tj[@]}" --check-small
"${tj[@]}" --steps 400 --samples 2048 --chains 64 --fit 32768 --holdout 65536
```

**T5** · Rebuild the v3 base, then resume it as the v4 run did. Remove `--train-only` to measure the intermediate v3 polynomial too.

```bash
hub=(--verifier-dir "$VERIFIER_DIR" --instance-file "$i/Hubbard/square_64_P_25_8.json")
v3=(python3 code/fermion_nqs/train_hubbard_lanczos_v3.py "${hub[@]}" --out "$o/v3")
v4=(python3 code/fermion_nqs/train_hubbard_lanczos_v4.py "${hub[@]}" --out "$o")
"${v3[@]}" --check-small
"${v4[@]}" --check-small
"${v3[@]}" --steps 600 --samples 2048 --chains 64 --chunk 128 --burn 128 \
  --fit 32768 --holdout 65536 --edges 2 --train-only
"${v4[@]}" --resume-base "$o/v3/stage_a.msgpack" --order 3 --joint-steps 40 \
  --guard-samples 8192 --fit 65536 --holdout 262144 --edges 4 --cubic-chunk 16
```

### Official score settings

Use the [README scoring sequence](README.md#rebuild-and-score-the-triangular-winner) from `common=(...)` onward, with `inst` and `state` from `instance_file` and `state_spec` in [results.json](results.json). Set `params` to the file below and `out="$o"`. Use absolute model paths if invoking from another directory. Replace the chunk and minimum-sample flags in **both** calls. These are reproduction settings based on the launchers and the final sample counts. For T1, use the corrected second chunk even if an earlier launcher still specifies 16.

| Pilot | File relative to `$o` | First / second `--chunk-size` | First / second `--min-samples` |
|---|---|---:|---:|
| T1 | `h20.npz` | 16 / 8192 | 131072 / 131072 |
| T2 | `state_last.msgpack` | 1024 / 1024 | 131072 / 262144 |
| T3 | `state_best.msgpack` | 256 / 256 | 65536 / 65536 |
| T4 | `ls2.msgpack` | 128 / 256 | 131072 / 131072 |
| T5 | `ls3_v4.msgpack` | 64 / 256 | 131072 / 131072 |

Record a fresh digest for every generated checkpoint. Use `python3 verify_results.py` to audit the published archive independently of any new experiment.
