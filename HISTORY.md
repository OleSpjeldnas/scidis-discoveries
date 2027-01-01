# History

All repository releases, newly published discoveries, corrections, retractions, and verification tooling changes are logged here.

## 2027-01-01

- Published `coflow-deadline-conversion-proof-gap-and-repair` (question / none). The deadline conversion repairs the proof for LP D and yields constructive bounds of 58/21 without releases and 1821/575 with integer releases. Cherniavskii et al. obtained the same factors against OPT. Priority remains provisional. The rounding runtime relies on the written proof. For T2 include weight bit lengths in the input size. Fukunaga’s Theorem 8 also gives sound bounds of 4 and 5.

- Published `pesplib-certified-lower-bounds-v2` (question / none). Certified lower bounds improve on the December 2026 baseline by 7.92–15.65% across all 22 instances. All companion schedules trail listed incumbents. The [certificate archive](https://github.com/OleSpjeldnas/scidis-discoveries/releases/download/pesplib-certificates-v2/certificates.tar.gz) described as planned in the frozen manuscript is now available and verified by online replay.

- Published `fifo-buffer-management-five-thirds` (question / none). A deterministic FIFO buffer algorithm improves the competitive ratio from √3 to 5/3. The best single-threshold Preemptive Greedy ratio, taking the supremum over buffer sizes, is 1 + 1/√2. This settles the conjecture stated in [Englert’s dissertation](https://publications.rwth-aachen.de/record/50173/files/Englert_Matthias.pdf). Historical correction to C2 and the literature note — Theorem 8 sends a full buffer of low-value packets followed by half a buffer of high-value packets. The ratio is unchanged. Earlier related approaches include credit-based preemption by Al-Bawani et al. and the loss analysis of Kesselman and Mansour.

- Published `robust-two-machine-flowshop-minimizer-separation` (question / none). Dual-threshold Johnson has tight worst-case ratio 3/2 with independent unit budgets, including all tie choices. This resolves the unit-budget case of the question in [Goldberg et al., §4.3](https://arxiv.org/abs/2602.22110v5). The general-budget case remains open. For earlier examples of suboptimal Johnson schedules see [Juvin et al.](https://laas.hal.science/hal-03963365v1/document).

- Published `clamped-plate-3d-positive-regimes-and-p3-failure` (question / none). In three dimensions the ball minimizes the clamped-plate quotient at q = 2 for every finite p ≥ 2. Related prior work includes [Suragan](https://arxiv.org/abs/2611.11250) on the classical case in dimensions four and five and [Leylekian](https://arxiv.org/abs/2610.37433) on the planar p = q case.

- Published `planar-quadratic-lyapunov-subexponential-degree` (question / none). The worst-case degree of regional polynomial Lyapunov certificates for planar quadratic systems grows subexponentially in the condition budget.

- Published `figure-eight-unique-minimizer-homogeneous-potentials` (question / none). The equal-mass figure-eight action minimizer is unique up to symmetry in the order-12 symmetry class for every positive homogeneous potential exponent.

- Published `weak-forbidden-poset-convergence` (question / none). A Lean proof establishes convergence of the normalized maximum family size for every fixed nonempty finite weakly forbidden poset.

- Published `berger-wang-extreme-rays-cones` (question / none). The Berger–Wang formula holds for every bounded equicontinuous family of order-preserving homogeneous maps on a finite-dimensional closed pointed cone exactly when the cone has at most countably many extreme rays.
- Published `parallel-sampling-sqrt-n-round-lower-bound` (question / none). Worst-case approximate sampling requires Ω(√n / log³ n) rounds with polynomially many exact counting queries per round.
- Published `deterministic-spanning-forest-sketching-below-half-n` (question / none). A deterministic protocol uses at most 0.489n bits per vertex for n ≥ 12,700.

## 2026-12-30

- **2026-12-31:** Published `fk-random-cluster-slab-threshold-equality` (`question` / `none`, `card.json` + 50,650-line Lean 4.37.1 proof in `verification/lean/` for `T1` and finite-box `C1`; `verify_finite_lemmas.py` + Sonnet 5.6 + `jev-1.14.0` `0.99`).
- Published `metric-sp-msa-factor-2-eth-hardness-and-barriers`, proving ETH (2 - delta)-inapproximability of unweighted metric SP-MSA with exact pairwise regularity and fixed-arity local path consistency, unconditional sharp pairwise-bound (2 - 2/k and sup 2) and bounded-arity path-relaxation barriers, and four deterministic below-2 approximations for structured metric regimes.
- Placed `exact-global-edit-distance-arm64-neon` on `hold` and removed it from the published catalog due to unresolved cross-assessor disagreement (claims M1 and N1 marked `open` with tier `prototype` in the Astra assessment, pending claim narrowing or additional evidence and re-challenge).

## 2026-12-29

- Published `exact-global-edit-distance-arm64-neon`, a single-threaded C++20 ARM64 NEON score-only global edit-distance solver achieving 1.975x vs. 11 fixed external configurations and 1.247-1.272x vs. a tuned BiWFA/A*PA2 hybrid dispatcher on 640 held-out genomic pairs on Apple M3 Pro (with clustered-edit and short-chimp losing regimes disclosed).
- Published `online-unit-interval-coloring-omega4`, establishing that 7 colors are necessary and sufficient for deterministic online coloring of exact unit intervals with clique number at most 4 (27-arrival computer-assisted forcing tree).
- Published `discrete-reduce-max-bamboo-trimming-thresholds`, establishing the exact minimum garden size 8 for exceeding backlog 2S under discrete Reduce-Max and a fixed 11-bamboo garden forcing periodic violations under every tie rule.
- Published `heterogeneous-online-bin-stretching-frontier`, a Lean 4 formalization establishing the uniform heterogeneous online bin stretching bounds 1.415918 <= R_m <= 77/40 = 1.925 for m >= 3 and (a, 1, 1) <= sqrt(2) for all positive a.
- Published `hornich-hlawka-lp-sharp-exponent-classification`, a computer-assisted proof of the sharp Hornich-Hlawka endpoint in real finite-dimensional sequence spaces.

## 2026-12-28

- Published `scalar-input-three-state-linear-mpc-gas-undecidable`, a Lean-verified undecidability theorem for three-state scalar-input horizon-one linear MPC with a fixed constraint count.
- Published `pinwheel-scheduling-explicit-unary-pspace-complete`, establishing PSPACE-completeness for explicit unary pinwheel scheduling.

- Published `symmetric-matrix-polynomial-separation-degree-n52`, proving quadratic separating degree for real symmetric matrices under simultaneous row and column permutations.

## 2026-12-27

- Published `coded-diffraction-uniform-phaselift-log-masks`, a Lean-verified uniform calibrated PhaseLift recovery theorem using logarithmically many coded diffraction masks.

## 2026-12-26

- Published `normwrank-polynomial-radius-linear-sos-degree`, a tight radius–degree tradeoff for norm-constrained weak rank at half rank.
- Published `stratified-couette-boussinesq-viscosity-scale-stability-threshold`, a viscosity-scale sufficient stability radius for non-rotating stratified Couette flow.
- Published `hypergraph-uf-transversal-cnot-linear-effective-distance`, proving linear effective distance for exact-validity hypergraph Union-Find across fixed-depth non-local transversal CNOT layers.
- Published `union-find-surface-code-linear-effective-distance`, a Lean-verified linear effective-distance bound for synchronous Union-Find on an encoded rotated surface code Z-memory circuit.

- Published `wcoj-near-total-projection-fan-in-lower-bound`, a near-total projection fan-in lower bound for adaptive explicit joins under local degree caps.

- Published `sublinear-qgt-polynomial-time-information-threshold`, polynomial-time exact recovery at the sublinear quantitative group testing information threshold up to arbitrary fixed relative slack.
- Published `two-round-color-reduction-delta-plus-one-exact-threshold`, establishing exact two-round color-reduction thresholds of 8, 9 and Δ+3 for degree bounds 4, 5 and at least 6, respectively.
- Published `bwt-runs-single-edit-polynomial-r-constant-sensitivity`, a Lean-verified upper bound on cyclic BWT run growth after one edit.
- Published `input-queued-switch-near-linear-queue-scaling-all-rates`, a Lean-verified near-linear stationary backlog bound for arbitrary admissible Bernoulli traffic.

- Published `parini-reverse-cheeger-square-convex-quadrilaterals`, a computer-assisted proof that the square uniquely minimizes the reverse Cheeger ratio among convex quadrilaterals.
- Published `migration-elimination-restricted-assignment-sqrt-m-copies`, proving that eliminating migration under restricted assignment can require Ω(√m) uniform copies.
- Published `memory-reallocation-tiny-objects-whp-log-overhead`, a Lean-verified logarithmic high-probability overhead bound for tiny-object memory reallocation.
- Published `nisan-ronen-two-machine-universal-vs-tie-separation`, proving scale-free optimality and a 1.576 universal lower bound for two-machine scheduling.

- Published `stembridge-monomial-character-interval-products`, a written proof of monomial character nonnegativity on all interval products and coefficientwise positivity of factorized monomial immanants.
- Published `havet-thomasse-tournament-tree-embedding-large-n`, a written proof of the Havet–Thomassé bound for all sufficiently large orders, conditional on Liu–Gao’s results.
- Published `matrix-algebra-length-leading-constant-one`, a leading-coefficient-one upper bound for matrix algebra length over every field.
- Published `rank2-vector-borell-maxcut-correlation`, a disk-valued Gaussian stability inequality yielding sharp rank-two MAX-CUT hardness under Unique Games.

- Published `magnetic-dirichlet-square-optimal-rectangle`, a computer-assisted proof of square optimality among equal-area rectangles for every constant magnetic field.
- Published `bolza-surface-maximizes-lambda1-genus-two-orbifolds`, a computer-assisted proof of the unique genus-two spectral gap maximum.

## 2026-12-25

- Published `cryoem-heterogeneous-projected-cubic-capacity-sharp-threshold`, the sharp asymptotic capacity $\rho_L R^2(1+o(1))$ of projected second and third cryo-EM moments for heterogeneous mixtures on $R$ shells, proving the leading term and the linear dimension counts of Conjecture B.1 of Bandeira et al. (analytical proof + exact census).
- Published `heterogeneous-cyclic-dihedral-mra-sharp-capacity`, the sharp leading-order capacity $p/(6b)$ of heterogeneous cyclic ($b=1$) and dihedral ($b=2$) multireference alignment from second and third moments, with a matching known-weight dimension converse (analytical proof + exact determinant certificates).
- Published `randomized-k-component-dynamization-k-over-log-k`, a randomized online algorithm for $k$-Component Dynamization with expected competitive ratio $(1+o(1))k/\ln k$ against an oblivious adversary, answering the randomized $o(k)$ question of Mathieu et al. (analytical proof).
- Published `quantized-fnn-floating-point-bv-reach-nexptime-complete`, a Lean 4 formalization (`workspace: local`, Lean `v4.36.0`, core Lean only) of reductions from exponential square tiling showing that floating-point bit-vector reachability for quantized ReLU networks is NEXPTIME-hard, and NEXPTIME-complete for effective languages (polynomial-time arithmetic, codecs and summation orders), answering the open question of Alsmann, Lange and Sälzer.

## 2026-12-24

- Revised `wsept-fixed-machines-exact-variance-exponent` to 1.0.2 to state that the cited $O(\sqrt\Delta)$ guarantee formula holds for $\Delta\ge1$.
- Revised `one-bit-probe-membership-sharp-error-lower-bound` to 1.0.1 for portable preprint glyphs.
- Revised `mr-grid-h1-sphere-labeling-field-size-m-minus-5-2` to 1.0.1 for portable preprint glyphs.
- Revised `wsept-fixed-machines-exact-variance-exponent` to 1.0.1 for portable preprint glyphs.
- Published `one-bit-probe-membership-sharp-error-lower-bound`, a Lean-verified lower bound with the sharp $\varepsilon^{-2}$ error dependence for one-bit-probe set membership.
- Published `mr-grid-h1-sphere-labeling-field-size-m-minus-5-2`, a field-size bound $n^{m-5/2+o(1)}$ for maximally recoverable grid codes with one global parity.
- Published `wsept-fixed-machines-exact-variance-exponent`, a Lean-verified $\Theta_m(\Delta^{(m-1)/(2m)})$ bound on the WSEPT ratio for a fixed number of machines.
- Published `randomized-nonclairvoyant-scheduling-cube-root-tradeoff`, $\Theta(\varepsilon^{-1/3})$ bounds on randomized robustness at consistency $1+\varepsilon$ for non-clairvoyant scheduling with predictions, Lean-verified apart from a written embedding step.

## 2026-12-22

- Revised `pac-verification-2d-rectangles-sqrtk-verifier` to 1.0.2 to render disjoint unions in the preprint.

- Revised `pac-verification-2d-rectangles-sqrtk-verifier` to 1.0.1 for portable preprint glyphs.

- Published `pac-verification-2d-rectangles-sqrtk-verifier`, a distribution-free sample bound for planar rectangle verification.

## 2026-12-21

- Published `lread-channel-large-t-deletion-first-order-optimal`, a Lean-verified existence theorem for overlapping-window deletion codes.

## 2026-12-20

- Published `noisy-network-gme-clique-chain-polylog-degree-agme`: explicit clique-chain AGME isotropic quantum networks at degree $O((\log N)^{\log_2 5})$ (Lean 4) and $O(\log N)$ via the published hashing bound.
- Published `pure-unlearning-smooth-sc-sco-condition-number-lower-bound`: polynomial $\kappa^{d/(d+2)}$ ($\kappa^{1/3}$ at $d = 1$) lower bound for pure $\varepsilon$-unlearning in smooth strongly convex SCO under Assumption 1 and Definitions 1–2 of arXiv:2606.01527.
- Published `relu-2layer-multioutput-surjectivity-pi2p-complete`: $\Pi_2^p$-completeness of multi-output two-layer ReLU surjectivity (variable $m$) and $m = 2$ counterexample to bias removal.
- Published `unit-disk-min-sum-mrmp-fptas-fixed-k`: deterministic unicriteria FPTAS for fixed-$k$ unit-disk Min-Sum motion planning under exact contact in the Real-RAM model.
- Published `cryoem-equal-shell-projected-third-moment-generic-identifiability`, a four-shell identifiability theorem for projected population moments.
- Revised `balla-odd-reciprocal-counterexample` to 1.0.1. Corrected the Balla–Bucić reference and clarified how existing bounds apply.
- Revised `mr-grid-h2-single-exponential` to 1.0.1. The lower bound uses the square root of the one-parity field size. The exponential threshold is unchanged.
- Revised `box-simplex-two-sided-matvec-deterministic-inverse-eps-lower-bound` to 1.0.1. Added the oracle comparison, full resisting-oracle argument and review provenance.

## 2026-12-19

- Published `equal-burst-relay-nonadaptive-strict-converse`, a strict rate ceiling for equal-burst zero-error non-adaptive relaying. Counts toward the missed 2026-12-17 batch (1 of 4).
- Published `broadcast-completion-time-coding-gap-unbounded`. Counts toward the missed 2026-12-17 batch (2 of 4).
- Published `undirected-length-constrained-spanning-tree-sh-cost-stretch-hardness`. Counts toward the missed 2026-12-17 batch (3 of 4).
- Published `robust-pac-full-degree-dimension-separation`. Counts toward the missed 2026-12-17 batch (4 of 4).
- Published `five-agent-one-out-of-six-ordinal-mms-existence`, a complete one-out-of-six fair allocation for five agents. Counts toward the missed 2026-12-18 batch (1 of 4).
- Published `box-simplex-two-sided-matvec-deterministic-inverse-eps-lower-bound`, a deterministic lower bound for two-sided matrix-vector queries. Counts toward the missed 2026-12-18 batch (2 of 4).
- Published `rpq-resilience-nonbipartite-chain-language-np-hard`, a uniform reduction from Vertex Cover to chain-query resilience. Counts toward the missed 2026-12-18 batch (3 of 4).
- Published `deterministic-nonclairvoyant-vector-bin-packing-linear-ratio`, an additive deterministic competitive bound for nonclairvoyant vector packing. Counts toward the missed 2026-12-18 batch (4 of 4).

## [0.1.0] - 2026-12-17

- Initial public repository scaffold.
- Added shared Lean 4 (`v4.36.0`) and Mathlib workspace configuration.
- Added canonical discovery templates (`templates/README.md`, `templates/paper.md`, `templates/discovery.yaml`, `templates/verification.md`).
- Added uniform verification CLI (`tools/verify.py`), catalog generator (`tools/generate_catalog.py`), and automated tool tests (`tests/test_tools.py`).
- Published `authenticated-ba-predictions-optimal-resilience`: deterministic authenticated Byzantine Agreement with predictions at optimal resilience $t = \lfloor (n-1)/2 \rfloor$ with no $\varepsilon$ gap, deciding in $O(\min\{f, B/n\} + 1)$ rounds (analytical proof + exact finite census).
- Published `balla-odd-reciprocal-counterexample`: Lean 4 infinite counterexample family refuting Balla's odd-reciprocal equiangular lines conjecture (Ge–Liu Conjecture 5.1) for $k = 2^{m+1}$ ($m \ge 2$) via symplectic generalized quadrangles $W(2^{2m+1})$, with analytical $4/3$ ratio corollary.
- Published `binary-locally-dense-code-pi2-complete`: $\Pi_2^p$-completeness of recognizing binary locally dense codes ($\alpha$-LDCP) for every constant rational $\alpha \in (1/2, 1)$ (analytical proof + exact census).
- Published `boolean-quantum-query-lower-bound`: Lean 4 proof that for every $n \ge 10$, some total $n$-bit Boolean function requires at least $n/2 + \sqrt{n}/4$ bounded-error quantum bit queries at error $\le 1/12000$.
- Published `c3-inverse-free-choi-tester`: Lean 4 formalization of an inverse-free, one-sided-error $O(1/\varepsilon)$ tester for the third level of the qubit Clifford hierarchy via random-Pauli Choi states.
- Published `kautz-singleton-dd-threshold`: Lean 4 formalization of the Definite Defectives achievability threshold for explicit Kautz–Singleton group-testing designs, settling the Tran–Scarlett open question.
- Published `mr-grid-h2-single-exponential`: Lean 4 formalization of the single-exponential field-size upper bound $q(n, n, 1, 1, 2) \le 2^{32n}$ for square maximally recoverable grid codes with two global parities.
- Published `putinar-transversal-corner-lower-bound`: Lean 4 formalization (`workspace: local`, Lean `v4.35.0`) of an $\Omega(\varepsilon^{-1/4})$ Putinar Positivstellensatz degree lower bound for $g_1 g_2 + \varepsilon$ at transversal corners, with an analytical $\Theta(\varepsilon^{-1/4})$ corollary.
- Published `single-head-attention-circuit-lower-bound`: Lean 4 formalization proving an $N^{\omega_{\mathbb{R}}(1, a, 1) - \varepsilon}$ gate lower bound for exact everywhere-defined $\{+, -, \times, /, \exp, \ln\}$ circuits computing single-head rectangular attention.
- Published `switched-debruijn-lmi-necessity`: proof of asymptotic necessity of De Bruijn-graph LMIs (13) for mode-independent robust feedback stabilization (Conjecture 1 of Della Rossa et al., *Automatica* 2024), with exact rational certificate verification.
- Published `paz-sharp-length-regular-doubled-pencils`: sharp Paz length bound $\ell(S) \le 2n - 2$ for every generating set $S \subset \mathrm{Mat}_{2d}(F)$ over any field $F$ whose generic projective line over $\bar{F}$ has all eigenspaces of dimension at most $2$ (analytical proof + exact finite regression checks).
- Published `dst-casimir-stationary-bounds`: tighter analytic de Sitter energy ceiling $0 < V/\mathcal{D} < 1/111$ (a 56.8% reduction from Guleryuz's $1/48$) and compactness/finiteness of all nonnegative stationary points (including saddles, $V=0$, and nonzero wall amplitude $b$) for the homogeneous De Luca–Silverstein–Torroba Casimir reference potential, verified by exact rational 10-cone cubic certificate.
