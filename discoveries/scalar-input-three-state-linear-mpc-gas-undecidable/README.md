# Undecidability of global asymptotic stability for three-state scalar-input horizon-one linear MPC

Can a controller that chooses just one real number at each step have dynamics too complicated for a universal stability test? Even when every optimization problem has a unique solution and every state admits a feasible control, the answer is yes.

Consider a linear plant with three real state coordinates and rational coefficients. Its controller looks one step ahead and minimizes the sum of the squared current state norm, squared control and squared next state norm. The question is whether every trajectory approaches zero and whether trajectories starting sufficiently close to zero stay close for all time.

**No algorithm answers this question correctly on every promised instance.** The actuator can be fixed to the third coordinate. Each constraint simply requires the control to exceed or equal a linear function of the state. Even the number of such lower bounds can be fixed before choosing the algorithm.

## Why one input suffices

Löfberg’s earlier construction used six controls to realize differences of maxima. Here the controller shifts two coordinates and writes a single maximum into the third. Three consecutive updates allow that maximum to simulate a planar computation with a condition for continuing.

The difficult direction is proving convergence when the program halts. An arbitrary real starting point might encode a tape with spurious data or start halfway through an update. The proof shows that any failure of convergence would yield an infinite computation passing every guard. Repeated initialization and bounds on the gaps between tape markers rule this out when the program halts.

## Claims and evidence

| Claim | Result | Lean declaration in ScalarMpc.Register |
|---|---|---|
| [T1](paper.md#t1) | Every proposed decider fails on a promised instance | `scalar_mpc` |
| [T2](paper.md#t2) | A primitive recursive map encodes halting on zero as stability | `halting_to_bits` |

## Scope and Limitations

**The fixed row count is existential.** The proof gives no numerical value. Mixed state and control inequalities remain essential to this construction. Pure input boxes, predicted-state boxes and smaller state dimensions remain open here. The result concerns exact rational descriptions and leaves room for sufficient stability certificates for individual controllers. It gives no robustness or approximation guarantee.

## Verification

From the repository root run

```sh
python3 tools/verify.py scalar-input-three-state-linear-mpc-gas-undecidable
```

The [verification guide](verification/README.md) maps the claims to the proof files.

## Citation

```bibtex
@misc{scalarMpc2026,
  author = {{Scidis}},
  title = {Undecidability of global asymptotic stability for three-state scalar-input horizon-one linear {MPC}},
  year = {2026},
  date = {2026-12-28},
  version = {1.0.0}
}
```
