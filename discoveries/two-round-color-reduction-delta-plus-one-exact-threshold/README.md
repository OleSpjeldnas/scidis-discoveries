# Exact Two-Round Color Reduction to Δ+1 Colors in Anonymous Port-Blind Networks

How many colors can a network discard in two exchanges of messages? Each vertex starts with a color different from those of its neighbors. The vertices must keep that guarantee while switching to a common palette of just Δ+1 colors, where Δ bounds the number of neighbors of any vertex.

**The largest starting palette is eight colors at degree bound four, nine at five, and Δ+3 at every bound of six or more.** In particular, increasing the bound from five to six gives the network another output color but leaves the maximum input palette unchanged.

A simple strategy removes one color per round. Vertices with that color form an independent set, so each can safely take a color that its neighbors do not use. The question is whether coordinating the two rounds lets vertices remove a third color. At bounds four and five, the answer depends on how little two neighbors need to agree on.

Divide the output palette into three parts of at most two colors each. Assign one part to each extra input color. A vertex that cannot commit in its assigned part already sees every color of that part on neighbors who will keep it. If two neighboring vertices both have to wait, only the third part could cause a collision. Their original colors tell them how to divide it. Each neighbor then rules out at most one choice.

## Scope and limitations

**Vertices have neither identifiers nor distinguishable ports.** They know the graph size, degree bound, own degree and own input color. The result covers deterministic protocols on finite simple graphs with exactly this output palette and a budget of two rounds. The impossibility of reducing nine colors to five at degree bound four was known. The matching eight-color construction completes that case.

## Claims and evidence

| Claim | Evidence |
| --- | --- |
| [T1](paper.md#t1) Exact threshold for rules on induced radius-two balls with degree labels | Lean checks constructions and impossibility for every larger palette. |
| [C1](paper.md#c1) Exact threshold for two broadcasts | The paper explains what each vertex sends and why every protocol satisfies the formal locality condition. |

## Verification

From the repository root run

```sh
python3 tools/verify.py two-round-color-reduction-delta-plus-one-exact-threshold
```

See the [verification guide](verification/README.md) for the local toolchain and a map of the proof.

## Citation

```bibtex
@misc{twoRoundThreshold2026,
  title = {Exact Two-Round Color Reduction to {$\Delta+1$} Colors in Anonymous Port-Blind Networks},
  year = {2026},
  date = {2026-12-26},
  version = {1.0.0}
}
```
