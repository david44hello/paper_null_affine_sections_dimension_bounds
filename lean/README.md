<!-- LIVE-LINKS-START -->
**Checked by two separate proof checkers: Lean 4 and nanoda. Statements compared with Comparator.**

**Partial formalization of version 1 of the paper.** This folder assembles three independently verified Lean 4 subprojects (`appendix_c_sparse_covers/`, `appendix_d_hausdorff_dimension/`, and `appendix_e_plane_induction/`) covering **Appendices C, D, and E** of version 1 of the paper (30 compared declarations in total: 7 unconditional and 23 conditional on explicit typed hypotheses), with no custom axioms and no external computer checks. **Missing results:** **Appendices A, B, and F–Y of version 1 of the paper (22 of the 25 appendices, including Theorems 1.1, 1.2, 1.3, 1.4(2)–(3), 1.5(2), and the packing-dimension and controlled-cover branches of Theorem 1.5(1)) are not formalized in Lean.** Within `appendix_c_sparse_covers/` (all 7 declarations conditional), the explicit typed hypothesis structures assume **steps of this paper's own proof** (four multi-step Appendix C derivations and five shorter Appendix C arguments) alongside cited companion results. Within `appendix_d_hausdorff_dimension/` (4 unconditional, 8 conditional; establishing Theorem 1.4(1)) and `appendix_e_plane_induction/` (3 unconditional, 8 conditional), no proof step of those appendices is assumed, while cited literature results and companion-appendix inputs (OpenAI's translated tube maximal estimate Corollary 9.1, Guth–Wang–Zahl Theorem 1.1 and Remark 1.2, and cross-appendix/companion hypotheses `ComparisonInput`, `LineInput`, and `CutoffPrinted`) are passed as explicit typed hypotheses and are not proved here.

| Check | What it tells the reader | Result |
| --- | --- | --- |
| Lean 4 | Lean's kernel checked all three subprojects' proofs (v4.37.1). | Passed (all 3 subprojects) |
| nanoda | An independent proof checker verified the exported proofs of all three subprojects. | Passed (all 3 subprojects) |
| Comparator | The proved theorems in each subproject match its independent challenge statements (30 declarations total). | Passed (all 3 subprojects) |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_null_affine_sections_dimension_bounds/
<!-- LIVE-LINKS-END -->

# Points on Null Affine Sections in Almost Every Direction Obey the Sharp Dimension Bound from Log-Squared Order Unconditionally and Logarithmic Order under a Wave Estimate

Theorem numbers as in version 1 of the paper.

Copyright (C) Dave Goel 2026--now. All rights reserved.

Third-party vendored and adapted files under `appendix_c_sparse_covers/third_party/`, `appendix_d_hausdorff_dimension/third_party/`, `appendix_d_hausdorff_dimension/NullSections/External/`, `appendix_e_plane_induction/third_party/`, and `appendix_e_plane_induction/NullSections/External/` retain their own upstream licenses. See [LICENSE](../LICENSE) and [NOTICE](../NOTICE) for authors, sources, and modifications.

The paper's link and release details are on the [front page of this repository](../README.md).

## What Is Formalized and What Is Not

Version 1 of the paper consists of Sections 1–2 (Introduction and main results; Idea of the proof) and twenty-five appendices, Appendices A–Y. This folder provides verified Lean 4 proofs for **Appendices C, D, and E** via three standalone subprojects, totaling 30 Comparator-compared declarations (7 unconditional, 23 conditional; no custom axioms, no computer checks):

- **Formalized — Appendix C (`appendix_c_sparse_covers/`, 7 compared declarations: 0 unconditional, 7 conditional; assumes steps of this paper's own proof):** Affine sections of small lower box dimension and covers at sparse scales. Covers Corollary C.1.1 (supporting the lower-box branch of Theorem 1.5(1)), Lemma C.2.1, Theorem C.3.1, and Theorem C.4.1 (`SparseCovers.lemma_2_1`, `theorem_3_1_ae`, `theorem_3_1_exceptional`, `corollary_1_1_ae`, `corollary_1_1_exceptional`, `theorem_4_1_ae`, `theorem_4_1_exceptional`). All seven declarations are conditional on explicit typed hypothesis structures (`RadialDyadicPartition`, `HigherBandInputs`, `FractionalTraceInputs`, `FractionalSelectionInputs`, and `StoppingProjectionInputs`) that assume four multi-step derivations from Appendix C's own proof (`(C.2.2)` and its companion versions, the analytic part of `(C.2.6)`, `(C.3.3)`, and `even_mollifier_pairing`) plus five shorter Appendix C arguments alongside cited companion results from Appendices A–B and Hong–Liang–Shen (`arXiv:2612.38571v1`). Not formalized in Appendix C: the binary-digit example comparing lower box dimension and partial-cover hypotheses, the single-range diameter consequences after Theorem C.3.1, the packing-dimension remark after Theorem C.4.1, and the sharpness remark for `m + tau`.
- **Formalized — Appendix D (`appendix_d_hausdorff_dimension/`, 12 compared declarations: 4 unconditional, 8 conditional; no own-appendix proof steps assumed):** Hausdorff dimension bounds for points on null affine sections, establishing **Theorem 1.4(1)**. Covers Theorem D.1.1 (`NullSections.null_sections`), Theorem D.1.2 (`NullSections.exceptional_directions`), Proposition D.2.1 (`NullSections.mass_product`), Proposition D.4.1 (`NullSections.moving_measurable`), Corollary D.4.2 (`NullSections.label_ratio`), the `j = 1` consequences (`zero_length`, `singleton_sections`), and the `m = 2` alternative (`null_sections_shading`), conditional on `Tube.WaveKakeya (m+1)` (OpenAI, *Local smoothing for the Euclidean wave equation*, Corollary 9.1) or `Shading.SeparatedTubes` (Guth–Wang–Zahl, `arXiv:2601.14411v1`, Theorem 1.1 and Remark 1.2), plus 4 unconditional direct-range declarations (`null_sections_direct`, `exceptional_exact_range`, `mass_product_direct`, `ratios_direct`, showing in particular that all five results hold unconditionally for `m = 1`).
- **Formalized — Appendix E (`appendix_e_plane_induction/`, 11 compared declarations: 3 unconditional, 8 conditional; no own-appendix proof steps assumed):** Induction on the plane dimension for null affine sections. Covers Proposition E.2.1 (`NullSections.proposition_2_1`), sharpness of `m + j` (`NullSections.sharp_example`), and singleton-section inclusion (`NullSections.singleton_sections`) unconditionally, together with Theorem E.1.1 (`theorem_1_1`), Theorem E.1.2 (`theorem_1_2`), Corollary E.6.1 (`corollary_6_1`), and five stated consequences (`all_orders_bound`, `sharp_range`, `half_parameter`, `low_parameter`, `example_nineteen`) conditional on three explicit typed companion inputs (`ComparisonInput` = Proposition D.4.1, `LineInput` = Theorem 7.1 of the earlier packing-dimension paper `doi:10.5281/zenodo.25714198`, and `CutoffPrinted` = Lemma C.2.1 / Lemma B.3.1). Library helper lemmas (Lemma E.3.1, equation `(E.3.2)`, Lemma E.3.2) are also proved in the library outside the 11-declaration Comparator list.
- **Not formalized in Lean — Appendices A, B, and F–Y (22 of 25 appendices):** Packing-dimension and fractional-dimension foundations (Appendices A–B), conditional projections and all-order linear bounds (Appendix F), determinant moments, local graph estimates, product-cell restoration, and quotient averaging (Appendices G–K), fixed measures on original cubes, geometric decay, scale transfer, single-coordinate projection, cell averaging, and oblique projections yielding Theorems 1.1 and 1.2(2) (Appendices L–Q), and two intermediate projections, one-column comparison, common vanishing traces, low packing-dimension tables, nested planes, and single-scale pair counting yielding Theorems 1.2(1), 1.3, and 1.4(3) (Appendices R–Y) are **not formalized in Lean**.

## Statement Map (Version 1 Appendix Numbering)

| Version 1 appendix & results | Subdirectory | Compared declarations (`T = U + C`) | Notes |
| --- | --- | --- | --- |
| **Appendix C** (supports lower-box branch of Theorem 1.5(1)): Corollary C.1.1, Lemma C.2.1, Theorem C.3.1, Theorem C.4.1 | [`appendix_c_sparse_covers/`](appendix_c_sparse_covers/README.md) | `7 = 0 + 7` | All 7 conditional; assumes **steps of this paper's own proof** (4 multi-step derivations + 5 shorter arguments in Appendix C) plus cited companion inputs. |
| **Appendix D** (establishes **Theorem 1.4(1)**): Theorem D.1.1, Theorem D.1.2, Proposition D.2.1, Proposition D.4.1, Corollary D.4.2, plus `j = 1` / `m = 2` / direct-range theorems | [`appendix_d_hausdorff_dimension/`](appendix_d_hausdorff_dimension/README.md) | `12 = 4 + 8` | 4 unconditional direct-range theorems; 8 conditional on OpenAI Cor. 9.1 (`Tube.WaveKakeya`) or Guth–Wang–Zahl (`Shading.SeparatedTubes`). No own-appendix steps assumed. |
| **Appendix E:** Theorem E.1.1, Theorem E.1.2, Proposition E.2.1, Corollary E.6.1, plus sharpness, singleton, and parameter consequences | [`appendix_e_plane_induction/`](appendix_e_plane_induction/README.md) | `11 = 3 + 8` | 3 unconditional (`proposition_2_1`, `sharp_example`, `singleton_sections`); 8 conditional on `ComparisonInput`, `LineInput`, and `CutoffPrinted`. No own-appendix steps assumed. |

Note on inner subproject labels: inside each subdirectory, the preserved Lean declaration names and inner documentation use standalone local numbering (`Corollary 1.1`, `Theorem 1.1`..`Theorem 4.1`, `Proposition 2.1`, `Proposition 4.1`, `Corollary 4.2`, `Corollary 6.1`), mapped directly to version 1's Appendices C, D, and E in the summary and table above.

## How to Verify Each Subproject

Install Lean with [elan](https://github.com/leanprover/elan), Python 3, and Bash. Every subproject pins Lean `v4.37.1` and Mathlib via its own `lean-toolchain` and `lake-manifest.json`.

- From `appendix_c_sparse_covers/`:

```sh
lake exe cache get
lake build SparseCovers RegistrySolution
lake env lean PrintAxioms.lean
lake --no-cache comparator
```

- From `appendix_d_hausdorff_dimension/` or `appendix_e_plane_induction/`:

```sh
bash scripts/check.sh
lake --no-cache comparator
```

Each subproject's `RegistryChallenge.lean` contains intentional proof placeholders (`sorry`) for the comparison targets only (`7`, `12`, and `11` respectively); the proof libraries and `RegistrySolution.lean` modules contain none and declare no custom axioms.
