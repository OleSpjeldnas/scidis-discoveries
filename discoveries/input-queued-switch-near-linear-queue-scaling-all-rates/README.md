# Near-linear queue scaling for input-queued switches at arbitrary admissible rates

How many packets must wait in a switch as the number of ports grows and the busiest port approaches capacity? Each input can send one packet per slot and each output can receive one. Even if every port has spare capacity on average, two inputs may need the same output at the same time.

Let n count the inputs and also the outputs. Let rho be the largest row or column sum of the matrix of arrival rates. For independent Bernoulli arrivals and any matrix with load strictly between zero and one, a stationary scheduling rule exists whose mean total backlog is at most

$$
C\frac{n(1+\ln(2n))^3}{1-\rho}.
$$

The same constant works for every matrix. For example, when spare capacity is 1/n, the bound grows quadratically up to logarithms. A bound of n squared divided by spare capacity would grow cubically in this regime.

## Why arbitrary rates matter

Uniform traffic gives each pair of ports the same chance of exchanging a packet. With unequal rates, a cut separating two groups of ports may carry very little traffic. A scheduling plan that needs even a few packets across that cut can fail.

The proof repeatedly splits groups along sparse cuts. It handles the traffic within each group at a scale determined by the minimum cut and passes traffic between groups to the next round. This gives a way to control fluctuations across every cut needed to select a batch. A common schedule then fits the batches together while reserving service for leftover packets.

## Claims and evidence

| Claim | Result | Evidence |
|---|---|---|
| [T1](paper.md#t1) | Cubic logarithmic overhead | Lean theorem `Switch.Qstar_le_polylog` |
| [T2](paper.md#t2) | Every exponent above one suffices | Lean theorem `Switch.optimal_scaling` |
| [C1](paper.md#c1) | The infimum exponent is one | T2 and the published lower bound for uniform traffic |

## Scope and limitations

**The logarithmic gap remains open.** The stationary policy depends on the rates and comes from a limiting argument. The proof gives no implementation cost or MaxWeight guarantee. The constant is of order a trillion, which limits the value of the estimate for practical switch sizes. The original proof and both internal reviews came from the same model family.

## Verification

Run this command from the repository root.

```sh
python3 tools/verify.py input-queued-switch-near-linear-queue-scaling-all-rates
```

The [verification guide](verification/README.md) maps the claims to their definitions and proofs.

## Citation

```bibtex
@misc{scidis2026switch,
  author = {{Scidis}},
  title = {Near-linear queue scaling for input-queued switches at arbitrary admissible rates},
  year = {2026},
  date = {2026-12-26},
  version = {1.0.0}
}
```
