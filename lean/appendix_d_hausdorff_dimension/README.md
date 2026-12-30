<!-- LIVE-LINKS-START -->
**Lean 4 checked the proof library. NanoDa checked the exported proofs and Comparator matched the twelve selected statements.**

All five main results are proved given the translated maximal estimate in OpenAI's Corollary 9.1. The codimension-two alternative instead assumes the shading estimate of Guth, Wang and Zahl.

4 of 12 checked statements are proved unconditionally, and 8 are proved given cited results passed as explicit theorem hypotheses. These external inputs are not proved here. There are no custom axioms.

| Check | What it establishes | Result |
| --- | --- | --- |
| Lean 4 | Lean's kernel checked the proofs. | Passed |
| nanoda | An independent kernel checked the exported proofs of the compared theorems. | Passed |
| Comparator | The proved statements match the Lean statements in the comparison file. | Passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_null_affine_sections_dimension_bounds/
<!-- LIVE-LINKS-END -->

Theorem numbers in this subproject follow the standalone Appendix D numbering (Appendix D of version 1 of the paper).

# A Hausdorff dimension bound for points on null affine sections
<!-- version 1.10 - Results and assumptions for the dimension bounds and both ratio estimates. -->

Dave Goel · The paper's link is on the [front page of this repository](../../README.md).

For a compact subset K of Euclidean space of dimension m+k, put H equal to the Hausdorff dimension of K. For a linear k-plane V and an integer j with 1 ≤ j < k, consider the points x of K at which the section of K by x+V has zero j-dimensional Hausdorff measure. Throughout, m ≥ 1.

## General results

The five statements here and the two consequences immediately below take `Tube.WaveKakeya (m+1)` as a hypothesis. This is the translated maximal estimate for unit tubes in dimension m+1 from OpenAI, *Local smoothing for the Euclidean wave equation*, Corollary 9.1. The proof includes the slicing estimate needed for exceptional directions.

| Paper | Lean name in NullSections | Conclusion |
| --- | --- | --- |
| Theorem 1.1 | null_sections | For almost every V the dimension of the point set is at most max(m+j, (m+H)/2). |
| Theorem 1.2 | exceptional_directions | For m+j ≤ b < H, the directions where the dimension exceeds b have dimension at most mk − max(0, min(2b−m−H, b−m−1)). |
| Proposition 2.1 | mass_product | In a valid chart with bounded matrix density, the lower limit of log(q_t p_t) / log(t) as t decreases through dyadic sides is at least 2s almost surely under the joint measure and under each fixed measurable joint restriction, with both masses recomputed. |
| Proposition 4.1 | moving_measurable | Under the family bounds below, for fixed D ≥ 1 and sufficiently small dyadic r, the failure mass depends measurably on the index and one weighted exceptional set covers all dyadic r^D ≤ T ≤ 1. Outside it, q_T p_T / f_T ≤ r^(−ε) T^s. |
| Corollary 4.2 | label_ratio | For each admissible labeling at sufficiently small dyadic r, the ratio is at most r^(−ε) H_L^(k−2) r^s outside an exceptional set. Here H_L is the product of the label widths. Only the two numerators are restricted to the label. |

For the last three results, m+j < s < m+k. Fix positive bounds B and M. A valid chart has compact K, a finite matrix law in the B-box and a uniformly finite spatial kernel. Almost every individual measure is supported on K with mass and s-ball constant at most M. Almost every sample lies on a null j-section. [Objects](NullSections/Objects.lean) gives the precise chart, family and labeling hypotheses.

The ratios use matrix Lebesgue volume on a measurable region of the box. Fix C ≥ 1 and ε > 0. Each comparison bounds the exceptional mass by r^c for some c > 0 and counts a nonpositive denominator as a failure.

- In Proposition 4.1 the joint law is measurable in the index, and the kernel is jointly measurable in the index and matrix. Each spatial radius and the total indexing mass are at most r^(−C). The total weighted sample mass is at most M.
- In Corollary 4.2 the spatial set lies in the B-ball. A measurable partition has at most r^(−C) labels. Each label has an orthogonal frame, a center matrix and row widths in [r^C,1]. The transformed matrices lie in the B-box almost surely. The exception can depend on the partition.

For k ≥ 2 and H ≤ m+2, `zero_length` and `singleton_sections` bound the dimension by m+1 for almost every V, first for points on sections of zero length and then for points on singleton sections. They require no assumption on packing dimension. The unrestricted singleton question remains open.

## Alternative proof and direct results

The alternative `null_sections_shading` gives Theorem 1.1 for m=2 assuming only the direction-separated set estimate `Shading.SeparatedTubes` from Guth, Wang and Zahl, Theorem 1.1 and Remark 1.2. The proof uses it for the first moment.

All twelve proofs use only Lean's three standard axioms. The following four statements assume no outside estimate. They retain the geometric and measure hypotheses described above. In particular, all five results in codimension one hold without a cited estimate.

| Lean name | Range |
| --- | --- |
| null_sections_direct | The bound in Theorem 1.1 is at least 2m. This includes j ≥ m or H ≥ 3m. |
| exceptional_exact_range | Theorem 1.2 when m=1 or H ≥ b+m. |
| mass_product_direct | Proposition 2.1 when s > m+j and s > 2m, without an upper restriction on s. |
| ratios_direct | Proposition 4.1 and Corollary 4.2 in the same range. |

The library also proves that a compact set in dimension five can have Hausdorff dimension four and packing dimension five. The proof uses Baire category. For such a set the zero-length point bound is three for almost every 3-plane given either of the cited estimates.

[The guide](WHAT_TO_READ.md) explains the proofs and the two outside inputs. [The claim map](CLAIM_MAP.tsv) connects the statements to the paper and [the audit](AUDIT.md) records the kernel dependencies. We thank Yuming He for the singleton question and for sharing earlier estimates and sharpness examples.

## How to verify

Install [Lean through elan](https://lean-lang.org/install/). From this directory run

```sh
scripts/check.sh
```

The project pins Lean and Mathlib 4.37.1. The script checks the source files, builds the solution and audits the mapped declarations. Its last line on success is `PASS Build, source scan and mapped declaration audit.` To inspect the comparison targets and run a separate comparison, use

```sh
lake env lean PrintAxioms.lean
lake --no-cache comparator --config=comparator.json
```

The comparison file leaves one proof slot open for each statement. [RegistrySolution.lean](RegistrySolution.lean) imports the separate proofs. A successful comparison ends with `Your solution is okay!`

Copyright (C) Dave Goel 2026–now. All rights reserved for the new Lean files and documentation. Third-party files retain their terms. See [LICENSE](../../LICENSE), [NOTICE](../../NOTICE) and [source credits](THIRD_PARTY.md).
