<!-- LIVE-LINKS-START -->
**Checked by two separate proof checkers: Lean 4 and nanoda. Statements compared with Comparator.**

Every theorem of the paper is proved in Lean given three cited results of the same author, which are explicit hypotheses and are not proved here: Proposition 4.1 of *A Hausdorff dimension bound for points on null affine sections*, Theorem 7.1 of *The n-k+1 Dimension Bound for Singleton k-Plane Sections Holds for Every Compact Set of Packing Dimension at Most n-k+2*, and Lemma 2.1 of *Affine sections of small lower box dimension and covers at sparse scales*. Theorem 1.1 assumes only the first. Proposition 2.1, the induction step, and the example which shows that the bound m+j is sharp assume none.

| Check | What it tells the reader | Result |
| --- | --- | --- |
| Lean 4 | the proofs build with Lean's own kernel | passed |
| nanoda | an independent proof checker, run alongside Comparator | passed |
| Comparator | the eleven compared theorems match their statements in `RegistryChallenge.lean` | passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_null_affine_sections_dimension_bounds/
<!-- LIVE-LINKS-END -->

# Dimension bounds for null affine sections by induction on the plane dimension

Theorem numbers in this subproject follow the standalone Appendix E numbering (Appendix E of version 1 of the paper).

The paper's link is on the [front page of this repository](../../README.md).

Let K be a compact set in Euclidean space of dimension m+k, with integers m >= 1 and k >= 2. For a k-plane V and an integer j the set S^j_V consists of the points x of K for which the section of K by x+V has zero j-dimensional Hausdorff measure. The upper bounds below are for the Hausdorff dimension of S^j_V, for 1 <= j < k. They hold for almost every V in the invariant probability on the Grassmannian, and the exceptional planes may depend on K. Three rows are of another kind: the sharpness row gives one compact set, Proposition 2.1 bounds the exponent H of a family of measures from below, and the statement on singleton sections holds for every K and every V.

| Statement | Conclusion in Lean | Cited results it assumes |
| --- | --- | --- |
| Theorem 1.1 (`theorem_1_1`) | For j = 1 at most min(m + αk + 2/3, φm + 8φ/3 - 3), for 2 <= j < k at most m + max(j, αk + j/2), with α = (3-√5)/2 and φ = (1+√5)/2. | 1 |
| Theorem 1.2 (`theorem_1_2`) | At most m + max(j, tk + 0.7) for 0.39 <= a <= 0.55, t = (1+a²/2)/(3-a+a²) and J₀ = 1+2a-4t, if j <= J₀k or J₀ >= t. | 1, 2, 3 |
| Abstract (`all_orders_bound`) | At most m + max(j, 0.417k + 0.7). | 1, 2, 3 |
| Abstract (`sharp_range`) | At most m + j if j >= min(k/2, 0.417k + 0.7). | 1, 2, 3 |
| Sharpness (`sharp_example`) | For all m >= 1 and 1 <= j < k there is a compact K of dimension m + j with S^j_V = K for almost every V. | none |
| Proposition 2.1 (`proposition_2_1`) | H >= min(s, m + b) + 2(s - U) for a family of measures as in Section 2 with the lower bound (2.1): for every η > 0 and all small dyadic r, the projection keeps mass at least r^(H+η) within a multiple of r of the sample. Here s = m + d, k >= 3, 1 <= j <= d and 1 <= b < k. The number U >= s bounds the dimension of the points on null sections of order max(1, j-1) by almost every (k-1)-plane, for the compact set of this family alone. | none |
| Corollary 6.1 (`corollary_6_1`) | At most m + j if 583j >= 417m + 700, and at most (m + 0.7)/0.583 + 0.204 otherwise. | 1, 2, 3 |
| Singleton sections (`singleton_sections`) | A point of K whose section is the point alone belongs to S^1_V. | none |
| After Theorem 1.2 (`half_parameter`) | At most m + max(j, 9k/22 + 0.7) if j <= 4k/11. | 1, 2, 3 |
| After Theorem 1.2 (`low_parameter`) | At most m + max(j, 0.390k + 0.7) if j <= 0.22k. | 1, 2, 3 |
| After Theorem 1.2 (`example_nineteen`) | At most m + 9 for k = 19 and j = 9. | 1, 2, 3 |

Lemma 3.1 (`cap_lower`) and equation (3.2) (`whole_lower`) are proved without a cited result, for the masses of dyadic cells around the projected point in place of balls. Lemma 3.2 (`tube_step`) is proved from the first cited result. These three are in the library and not in the comparison.

## What is assumed

Three results of earlier papers by the same author enter as hypotheses of the theorems. Lean does not prove them here. Each is stated in [Definitions.lean](NullSections/Definitions.lean).

1. `ComparisonInput`: Proposition 4.1 of D. Goel, *A Hausdorff dimension bound for points on null affine sections*. It compares the projected masses of a measurable family of problems. Its proof uses Corollary 9.1 of OpenAI, *Local smoothing for the Euclidean wave equation*.
2. `LineInput`: Theorem 7.1 of D. Goel, *The n-k+1 Dimension Bound for Singleton k-Plane Sections Holds for Every Compact Set of Packing Dimension at Most n-k+2*, version 2, doi:10.5281/zenodo.25714198. It gives a lower bound for the local exponent of an average of measures after the projection along a line, for at least three free columns.
3. `CutoffPrinted`: Lemma 2.1 of D. Goel, *Affine sections of small lower box dimension and covers at sparse scales*, for one fixed chart with a compact set, Lebesgue measure on a matrix box and the same two exponents m+g and m-h of the ball bounds at all radii at most 1, where 0 <= h < g <= b. The existence of the trace is part of this assumption. It is Lemma 3.1 of D. Goel, *Affine sections of small Hausdorff or packing dimension*, which that paper cites.

No step of the paper's own argument is assumed. No axiom is declared, and Lean reports only its three standard axioms. No computer calculation outside Lean is used.

The paper also compares its bounds with earlier ones and names an open question of Yuming He. These remarks are not part of the Lean files.

- [Definitions and the three cited results](NullSections/Definitions.lean)
- [The theorems](NullSections/Paper/Statements.lean)
- [Statements for the comparison](RegistryChallenge.lean)
- [Guide to the proof](WHAT_TO_READ.md)
- [Claim map](CLAIM_MAP.tsv)

## How to verify

Install Lean with [elan](https://github.com/leanprover/elan), Python 3 and Bash. The files here fix Lean and Mathlib at version 4.37.1. In this folder run

```sh
bash scripts/check.sh
lake env lean PrintAxioms.lean
lake --no-cache comparator
```

The first command compares the checksums of the statement files, looks for forbidden words in all Lean files, builds the library and checks the axioms of every theorem in the claim map. It ends with `PASS Build, source scan and mapped declaration audit.` The second prints each theorem with its axioms. The third compares the eleven proved theorems with the statements in [RegistryChallenge.lean](RegistryChallenge.lean), whose proofs are left open on purpose, and ends with `Your solution is okay!`

Copyright (C) Dave Goel 2026–now. All rights reserved. See [LICENSE](../../LICENSE) and [NOTICE](../../NOTICE).
