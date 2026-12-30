# Points on Null Affine Sections in Almost Every Direction Obey the Sharp Dimension Bound from Log-Squared Order Unconditionally and Logarithmic Order under a Wave Estimate

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v1` (2026-12-30)  
**Permanent record:** https://mathpreprints.org/GHFTB.HHGTC  
**Preprint (Zenodo, v1):** https://doi.org/10.5281/zenodo.25775478  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25775477

## Abstract

Let m, k ≥ 2 be integers and let K in R^(m+k) be a fixed compact set. For a linear k-plane V and an integer j with 1 ≤ j ≤ k - 1, let S^j_V(K) be the set of points x in K whose parallel section K intersect (x + V) has zero j-dimensional Hausdorff measure; at j = 1 this includes all singleton section points where K intersect (x + V) = {x}. We establish two complementary families of almost-every-V upper bounds on dim_H S^j_V(K): unconditional bounds, and conditional bounds assuming the translated tube maximal estimate of OpenAI's preprint Local smoothing for the Euclidean wave equation (Corollary 9.1). Unconditionally, the sharp dimension bound m + j holds simultaneously over all 1 ≤ j ≤ k - 1 whenever j ≥ J + 8 + (J + 5) ln((m + j + 2)/j) with J = floor(log_2(m + j - 1)), with explicit geometric decay for j ≥ J + 7; for zero-length sections (j = 1) we prove dim_H S^1_V(K) ≤ m + min{log_2(m + 1) + 4, log_2(m + 16) + 9/4} uniformly in k, and we establish packing-dimension, fractional-dimension, lower-box, and sparse-cover bounds together with exceptional direction estimates. Assuming that translated tube maximal estimate in the dimensions of the induction, the sharp bound m + j holds from the logarithmic order j ≥ 6 + 4 ln((m + j + 2)/j) (with geometric decay for j ≥ 5); for zero-length sections we obtain the bound dim_H S^1_V(K) ≤ m + 5/2 - 1/(r - 1 + 7/r) (strictly below m + 5/2 for every m, k ≥ 2, where r = sqrt(8m + 9) for m ≤ 5 and r = sqrt(8m + 1) for m ≥ 6), the low-plane-dimension bounds m + 13/10, m + 1.600, m + 1.805, and m + 1.974 for k = 3, 4, 5, 6 respectively, the ambient Hausdorff-dimension bound max{m + j, (m + dim_H K)/2} (which yields m + 1 for zero-length sections whenever dim_H K ≤ m + 2), and refined bounds under low packing dimension such as m + 2 whenever dim_P K ≤ m + 4.804. Yuming He's general m + 1 conjecture for singleton sections remains open.

## Lean 4 verification

- **Lean 4 source:** https://github.com/david44hello/paper_null_affine_sections_dimension_bounds/tree/main/lean
- **Scope (partial formalization of version 1):** Three standalone verified Lean 4 subprojects (`appendix_c_sparse_covers/`, `appendix_d_hausdorff_dimension/`, and `appendix_e_plane_induction/`) formalize **Appendices C, D, and E** of version 1 of the paper (30 compared declarations in total: 7 unconditional and 23 conditional on explicit typed hypotheses), checked by Lean 4 (`v4.37.1`), `nanoda`, and `lake comparator` with no custom axioms and no external computer checks.
- **Missing results and assumed proof steps:** **Appendices A, B, and F–Y of version 1 of the paper (22 of the 25 appendices, including Theorems 1.1, 1.2, 1.3, 1.4(2)–(3), 1.5(2), and the packing-dimension and controlled-cover branches of Theorem 1.5(1)) are not formalized in Lean.** Within `appendix_c_sparse_covers/` (all 7 declarations conditional), the explicit typed hypothesis structures assume **steps of this paper's own proof** (four multi-step Appendix C derivations and five shorter Appendix C arguments) alongside cited companion results. Within `appendix_d_hausdorff_dimension/` (4 unconditional, 8 conditional; establishing Theorem 1.4(1)) and `appendix_e_plane_induction/` (3 unconditional, 8 conditional), no proof step of those appendices is assumed, while cited literature results and companion-appendix inputs (OpenAI Corollary 9.1, Guth–Wang–Zahl Theorem 1.1 and Remark 1.2, and cross-appendix/companion inputs `ComparisonInput`, `LineInput`, and `CutoffPrinted`) are passed as explicit typed hypotheses and are not proved here.
- **Guide and statement map:** See [`lean/README.md`](lean/README.md) for the appendix-by-appendix statement map and verification commands, and [the Lean proof page](https://mathpreprints.org/u/davegoel/lean/repo/paper_null_affine_sections_dimension_bounds/) for proof news.

## Contents

- `paper/null_affine_sections_dimension_bounds_v1.pdf`: the paper (v1, 292 pages).
- `paper/null_affine_sections_dimension_bounds_v1.tex`: its LaTeX source.
- `lean/`: partial Lean 4 formalization covering Appendices C, D, and E of version 1 (three standalone subprojects).
- `LICENSE`, `NOTICE`, and `licenses/Apache-2.0.txt`: terms, attribution, and upstream Apache License 2.0 text for vendored/adapted third-party Lean files.
- `SHA256SUMS`: checksums of the files.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- New Lean 4 formalization files (`lean/`) and documentation: Copyright (C) Dave Goel 2026–now. All rights reserved. Third-party vendored and adapted Lean files under `lean/appendix_c_sparse_covers/third_party/`, `lean/appendix_d_hausdorff_dimension/third_party/`, `lean/appendix_d_hausdorff_dimension/NullSections/External/`, `lean/appendix_e_plane_induction/third_party/`, and `lean/appendix_e_plane_induction/NullSections/External/` remain under their upstream Apache License 2.0 terms. See [`LICENSE`](LICENSE), [`NOTICE`](NOTICE), and [`licenses/Apache-2.0.txt`](licenses/Apache-2.0.txt).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_null_affine_sections_dimension_bounds/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_null_affine_sections_dimension_bounds/blob/main/timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-30 03:53:42 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982254** (`2026-12-30 04:01:31 UTC`)
- **`lean_v1`** — [`timestamps/lean_v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_null_affine_sections_dimension_bounds/blob/main/timestamps/lean_v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/lean_v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_null_affine_sections_dimension_bounds/blob/main/timestamps/lean_v1/SHA256SUMS.txt) (505 files under `lean/`) | RFC 3161 (DigiCert): `2026-12-30 04:11:08 UTC` (verified) | Bitcoin (OpenTimestamps): Pending Bitcoin confirmation (submitted `2026-12-30 04:11 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
