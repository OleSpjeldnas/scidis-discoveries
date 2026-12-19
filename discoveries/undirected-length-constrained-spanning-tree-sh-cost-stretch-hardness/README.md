# Cost, time and length slack for undirected spanning trees

The result gives a conditional limit on how much a deterministic algorithm can save on the cost of a spanning tree while meeting a relaxed distance budget. The hypothesis concerns the running time of deterministic satisfiability algorithms. Graphs are undirected and edge lengths are all one, so the distance bound measures the maximum number of edges from a specified root.

## What was discovered

Under the Satisfiability Hypothesis, for fixed β, γ, τ ≥ 0 with β + 2γ + τ < 1, no deterministic algorithm with time 2^{O((log n)^{1+τ})} always achieves cost ratio 2^{O((log n)^β)} and root-radius stretch O((log n)^γ) on feasible unit-length undirected spanning-tree instances with positive integer costs at most n²+1.

The cost comparison uses the cheapest spanning tree that meets the original radius budget. The algorithm receives that budget and may exceed it by the stated stretch factor. Feasible instances always have at least one spanning tree within the original budget.

## Why it matters

Even allowing an arbitrary fixed constant factor of extra radius, polynomial-time deterministic algorithms cannot guarantee cost ratio $2^{O((\log n)^{1-arepsilon})}$ under the stated hypothesis for any fixed $0<arepsilon<1$. The theorem also rules out polylogarithmic cost when allowed stretch grows as a power of the logarithm with exponent strictly below one half.

Undirected edges complicate the reduction because a route may go backwards through a gadget or switch histories. The construction records a bounded window of past choices and uses a last-visit argument to charge bypassed choices to long excursions. Separate copies keep compatible histories available. A potential then certifies that reaching a target with many missed choices requires a long walk, including walks that cross between copies.

## Evidence

| Claim | Statement | Evidence |
| --- | --- | --- |
| T1 | Conditional cost, stretch and time hardness region. | [Analytical reduction](paper.md#t1) |

The argument was internally reviewed. The asymptotic bounds follow from the reduction and the cited prerequisite results. Small finite checks used in development provide regression evidence for the walk and projection arguments.

## Scope and Limitations

The theorem is conditional on the Satisfiability Hypothesis and imports a near-linear gap reduction and a local image encoding. It covers deterministic algorithms on general undirected graphs. The boundary β+τ=1 and the region between β+2γ=1 and β+γ=1 for polynomial time remain open. The proof does not establish randomized hardness. A cited randomized upper bound lies outside the excluded region. Length and cost are separate edge attributes and the conclusion depends on the model's prescribed root and feasible input radius.

## Verify

```sh
python3 tools/verify.py undirected-length-constrained-spanning-tree-sh-cost-stretch-hardness
```

## Citation

```bibtex
@misc{scidis-undirected-spanning-tree-2026,
  author = {{scidis}},
  title = {Cost, time and length slack for undirected spanning trees},
  year = {2026},
  url = {https://scidis.org/d/undirected-length-constrained-spanning-tree-sh-cost-stretch-hardness/}
}
```
