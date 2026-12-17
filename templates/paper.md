# [Discovery Title]

**Slug:** `<slug>` · **Category:** `[Research Result | Technical Note]` · **Published:** `2026-12-17` · **Version:** `1.0.0`

## Abstract

<!-- Summarize the problem, main contributions, proof/verification methods, and primary limitations in one tight paragraph. -->

[Write a self-contained technical abstract.]

## 1. Problem, Prior Work, and Contribution

<!-- Obligation: Provide a direct, honest comparison to the closest prior work, stating exact hypotheses, parameter regimes, and where prior results stop. -->

### 1.1 Problem statement

[Define the problem precisely and state why it is non-trivial.]

### 1.2 Closest prior work

[Compare directly against the strongest known prior theorems, algorithms, or empirical baselines.]

### 1.3 Summary of contributions

[List the specific claims established in this paper, cross-referencing `T1`, `C1`, etc.]

## 2. Setup, Definitions, and Assumptions

<!-- Obligation: Define all notation, data structures, models, and hypotheses explicitly before stating results. If formalized in Lean, note how informal definitions map to formal types. -->

[Introduce notation, standing assumptions, and formal definitions.]

## 3. Main Results

<!-- Obligation: Maintain a 1-to-1 mapping between claims in discovery.yaml and anchors here. Include an explicit anchor `<a id="t1"></a>` (or matching heading anchor) for every claim's `paper_anchor`. -->

<a id="t1"></a>
### Theorem 1 (`T1`): [Short Title]

[State `T1` precisely, matching the statement in `discovery.yaml`.]

<a id="c1"></a>
### Construction / Algorithm 1 (`C1`): [Short Title]

[State `C1` precisely, if applicable.]

## 4. Method, Construction, and Evidence

<!-- Obligation: Provide complete proofs for analytical claims, formalization notes for Lean-verified claims, and a mathematical coverage argument explaining why any finite or exhaustive computation establishes the general claim. -->

### 4.1 Proof / construction details

[Present the full derivation, algorithm description, or proof architecture.]

### 4.2 Formalization and computational verification

[Explain how the formal Lean targets or exact/empirical scripts correspond to the mathematical statements above, including any finite-coverage reduction arguments.]

## 5. Limitations and Open Questions

<!-- Obligation: Explicitly state unproved assumptions, scope restrictions, negative observations, and open problems/conjectures. -->

[Detail what remains open, unformalized, or constrained by regime.]

## 6. Provenance, Verification Summary, and References

### 6.1 Provenance and review

[Document the research, verification, and review provenance for this result accurately: state which claims rely on automated formal/computational verification vs. analytical argument, record internal review (`review_status`), and report external reproduction or peer review only if actually performed.]

### 6.2 Verification summary

| Claim ID | Kind | Evidence method | Paper anchor |
| :--- | :--- | :--- | :--- |
| `T1` | `theorem` | `lean-formalized` | `#t1` |
| `C1` | `construction` | `exact-computation` | `#c1` |

### 6.3 References

1. [Author(s), *Title*, Venue/Preprint, Year.]

## Appendices

<!-- Optional: include extended technical lemmas, tables, or proof walkthroughs. Remove this section if unused. -->
