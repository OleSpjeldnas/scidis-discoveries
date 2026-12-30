# Online unit-interval coloring at clique number ω ≤ 4: seven colors are necessary and sufficient

**Main caveats:** This is a **finite, computer-assisted proof** and is **not formalized in a proof assistant**. It resolves only the fixed clique bound **ω ≤ 4** against deterministic online algorithms (equivalently, an adaptive adversary observing replies). It establishes **no asymptotic improvement** and makes **no claim of minimal forcing horizon** (only that at most 27 arrivals suffice). As of 29 December 2026, to our knowledge based on a targeted literature search, no prior proof resolves the exact-unit case at ω ≤ 4; priority remains provisional and unconfirmed pending broader review.

## Abstract

We show that for every deterministic online coloring algorithm that receives exact closed unit intervals $[x, x+1]$ one by one, observes their real coordinates, and immediately assigns each interval an irrevocable color distinct from all earlier intersecting intervals, **seven colors are necessary and sufficient** whenever the input has clique number $\omega \le 4$. An adaptive forcing strategy presents at most 27 intervals of the form $[m/1000, (m+1000)/1000]$ with integer $0 \le m \le 13040$ and pairwise distinct endpoints on every play (so open and half-open unit intervals agree), forcing a seventh color or a proper-coloring violation against every deterministic algorithm. First-Fit achieves the matching 7-color upper bound, and offline greedy coloring in increasing start order uses at most 4 colors, establishing a strict competitive-ratio lower bound of $7/4$ at $\omega = 4$. The proof is finite and computer-assisted (not formalized in a proof assistant), backed by both a 3,539-rule symbolic difference-constraint DAG (`verification/proof.dag`) and a directly checkable integer preorder tree (`verification/starts.txt.gz`, 1,846,628 canonical nodes, 814,505 canonical leaves). It establishes no improved asymptotic bound and no claim of minimal forcing horizon.

## Why this matters

Online unit-interval coloring asks how many permanent colors an algorithm needs when equal-length intervals arrive one by one with their coordinates revealed. Proper interval graphs and unit interval graphs coincide offline, but their online representation games differ: two disjoint unit intervals with starts more than $2$ apart can never acquire a common unit neighbor, whereas in a proper (variable-length) representation they can. Prior lower bounds for **exact unit intervals** yielded $6$ colors at $\omega = 4$ (Epstein–Levy 2005; Biró–Curbelo 2023; and Curbelo, arXiv:2612.41520v1, 24 December 2026), while Curbelo and Malko (DMTCS 2025) proved $7$ colors under a **proper** (variable-length) representation. This result closes the gap between $6$ and $7$ at $\omega = 4$ for exact unit intervals, showing that disclosing exact unit coordinates cannot save a color at clique number four.

## Main results

| Claim ID | Statement | Evidence | Verification |
| :--- | :--- | :--- | :--- |
| `T1` | For deterministic online coloring of exact unit intervals with $\omega \le 4$, 7 colors are necessary and sufficient (at most 27 arrivals, integer starts $m/1000$ in $[0, 13.040]$, no coincident endpoints, strict ratio $7/4$ at $\omega = 4$; finite computer-assisted proof, not formalized in a proof assistant, no asymptotic or minimal-horizon claim) | Analytical proof + exact computation | `python3 -I verification/verify_tree.py` and manual review of `paper.md` §4 |
| `C1` | Symbolic 3,539-rule difference-constraint DAG (`verification/proof.dag`, height 27) passes projection verification and expands/quantizes byte-for-byte to `verification/starts.txt.gz` (1,846,628 canonical nodes, 814,505 leaves, depths 10–27) | Exact computation | `python3 -I verification/check_dag.py verification/proof.dag` (plus optional `./verification/replay.sh`) |

## Verify this result

With Python 3 (standard library only):

```bash
python3 -I verification/verify_tree.py
python3 -I verification/check_dag.py verification/proof.dag
```

With a C++20 compiler (`clang++` or `g++`) as well, run the full cross-check that rebuilds `starts.txt.gz` from `proof.dag` byte for byte and counts all 1,328,288,419 labeled positions and 586,443,600 leaves by weighted canonical-branch enumeration (summing exact permutation weights across the 1,846,628 canonical nodes / 814,505 canonical leaves) (~16 s):

```bash
./verification/replay.sh
```

See [`verification/README.md`](verification/README.md) for expected outputs, SHA-256 digests, and negative controls.

## Scope and limitations

- **Computer-assisted, not formalized:** Verification relies on standalone Python/C++ checkers (and an independent blind audit), not a proof assistant such as Lean or Coq.
- **Fixed clique size:** Applies only to $\omega \le 4$; no improved asymptotic bound for general $\omega$ is proved.
- **Horizon not claimed minimal:** The strategy finishes in at most 27 arrivals; no claim is made that 27 is the minimum forcing horizon.
- **Deterministic / adaptive model:** Every realized path defeats any deterministic algorithm (and any randomized algorithm against an adaptive adversary observing replies). It does not bound the expected color count against an oblivious adversary.
- **Provisional priority:** As of 29 December 2026, to our knowledge based on a targeted literature search, no prior proof resolves the exact-unit case at $\omega \le 4$. Because of the recency of Curbelo (arXiv:2612.41520v1, 24 December 2026) and possible unindexed work, priority remains provisional.

## Read further

- [`paper.md`](paper.md): full problem statement, prior work, proof of `T1`, certificate specification (`C1`), and references.
- [`verification/README.md`](verification/README.md): check inventory, checksums, and reproduction instructions.
- [`card.json`](card.json): structured explainer card metadata.

## Citation, provenance, and review status

```bibtex
@misc{scidis_online_unit_interval_coloring_omega4_2026,
  title={Online unit-interval coloring at clique number $\omega \le 4$: seven colors are necessary and sufficient},
  author={{scidis Discoveries}},
  year={2026},
  month={12},
  note={scidis Discoveries, version 1.0.0, published 2026-12-29}
}
```

Review status: internally reviewed (automated, independent blind audit). Not externally peer reviewed. Text CC-BY-4.0, verification code MIT.
