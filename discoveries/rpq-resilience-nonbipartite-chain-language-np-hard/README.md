# Vertex-cover reductions for nonbipartite chain-query resilience

For a class of regular path queries, a nonbipartite endpoint graph gives a uniform reduction from Vertex Cover to the problem of deleting as few facts as possible to make the query false. The formal result is the threshold equivalence, uniqueness and size of the encoded database.

## What was discovered

For any language over a finite alphabet satisfying the encoded infix-free and chain conditions and having a nonbipartite endpoint graph, there exist a finite gadget Γ and a natural c such that each loopless n-vertex edge list E encodes to a duplicate-free database of size n+|E|·|Γ.D| with a vertex cover of size at most r exactly when the database has set resilience at most r+c|E|, for every natural r.

A Boolean regular path query asks whether some labeled walk spells a word in a fixed language. Set resilience is the minimum number of distinct facts that must be deleted to remove all such walks. An infix-free language has no word properly contained as a contiguous substring of another word. The Lean source gives the precise chain and endpoint-graph predicates.

## Why it matters

This yields NP-hardness in data complexity for the stated language class. Once the query language is fixed, the finite gadget is fixed, and copying it per input edge and adjusting the threshold takes polynomial time. Vertex Cover hardness and the ordinary encoding-time argument are external to the Lean declaration.

Choose a shortest odd cycle of the endpoint graph and normalize the directions used to read it. The construction gives each input vertex a shared fact and each input edge a fresh copy of a gadget, identifying its boundary facts with the endpoint vertex facts. The proof classifies possible matches and shows how alternating internal deletions meet all gadget obligations when at least one endpoint is deleted. Conversely, an edge with no chosen endpoint incurs an additional deletion, which can pay for adding an endpoint to a vertex cover.

## Evidence

| Claim | Statement | Evidence |
| --- | --- | --- |
| T1 | [Precise statement and verification scope](paper.md#t1) | Lean 4 compilation and axiom audit |

The mathematical development received documented internal review. The shipped declaration is the scope of the machine-checked claim. The verifier builds that target and checks the axiom dependencies of the named declaration.

## Scope and Limitations

The formal result is the threshold equivalence, uniqueness and size of the encoded database. It covers set semantics under the encoded definitions. The proof does not classify arbitrary regular path languages. The checked finite examples are separate from the uniform gadget theorem.

## Verify

From the repository root:

```sh
python3 tools/verify.py rpq-resilience-nonbipartite-chain-language-np-hard
```

## Citation

```bibtex
@misc{scidis-rpq-resilience-nonbipartite-chain-language-np-hard-2026,
  author = {{scidis}},
  title = {Vertex-cover reductions for nonbipartite chain-query resilience},
  year = {2026},
  url = {https://scidis.org/d/rpq-resilience-nonbipartite-chain-language-np-hard/}
}
```
