# Points on Null Affine Sections in Almost Every Direction Obey the Sharp Dimension Bound from Log-Squared Order Unconditionally and Logarithmic Order under a Wave Estimate

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v1` (2026-12-30)  
**Permanent record:** https://mathpreprints.org/GHFTB.HHGTC  
**Preprint (Zenodo, v1):** https://doi.org/10.5281/zenodo.25775478  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25775477

## Abstract

Let m, k ≥ 2 be integers and let K in R^(m+k) be a fixed compact set. For a linear k-plane V and an integer j with 1 ≤ j ≤ k - 1, let S^j_V(K) be the set of points x in K whose parallel section K intersect (x + V) has zero j-dimensional Hausdorff measure; at j = 1 this includes all singleton section points where K intersect (x + V) = {x}. We establish two complementary families of almost-every-V upper bounds on dim_H S^j_V(K): unconditional bounds, and conditional bounds assuming the translated tube maximal estimate of OpenAI's preprint Local smoothing for the Euclidean wave equation (Corollary 9.1). Unconditionally, the sharp dimension bound m + j holds simultaneously over all 1 ≤ j ≤ k - 1 whenever j ≥ J + 8 + (J + 5) ln((m + j + 2)/j) with J = floor(log_2(m + j - 1)), with explicit geometric decay for j ≥ J + 7; for zero-length sections (j = 1) we prove dim_H S^1_V(K) ≤ m + min{log_2(m + 1) + 4, log_2(m + 16) + 9/4} uniformly in k, and we establish packing-dimension, fractional-dimension, lower-box, and sparse-cover bounds together with exceptional direction estimates. Assuming that translated tube maximal estimate in the dimensions of the induction, the sharp bound m + j holds from the logarithmic order j ≥ 6 + 4 ln((m + j + 2)/j) (with geometric decay for j ≥ 5); for zero-length sections we obtain the bound dim_H S^1_V(K) ≤ m + 5/2 - 1/(r - 1 + 7/r) (strictly below m + 5/2 for every m, k ≥ 2, where r = sqrt(8m + 9) for m ≤ 5 and r = sqrt(8m + 1) for m ≥ 6), the low-plane-dimension bounds m + 13/10, m + 1.600, m + 1.805, and m + 1.974 for k = 3, 4, 5, 6 respectively, the ambient Hausdorff-dimension bound max{m + j, (m + dim_H K)/2} (which yields m + 1 for zero-length sections whenever dim_H K ≤ m + 2), and refined bounds under low packing dimension such as m + 2 whenever dim_P K ≤ m + 4.804. Yuming He's general m + 1 conjecture for singleton sections remains open.

## Contents

- `paper/null_affine_sections_dimension_bounds_v1.pdf`: the paper (v1, 292 pages).
- `paper/null_affine_sections_dimension_bounds_v1.tex`: its LaTeX source.
- `SHA256SUMS`: checksums of the files.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-30 03:53:42 UTC` (verified) | Bitcoin (OpenTimestamps): Pending Bitcoin confirmation (submitted `2026-12-30 03:53 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
