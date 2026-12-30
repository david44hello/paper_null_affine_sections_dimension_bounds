<!-- LIVE-LINKS-START -->
**Checked by two separate proof checkers: Lean 4 and nanoda. Statements compared with Comparator.**

All seven Lean declarations are conditional. They assume four multi-step derivations of this paper's own proof—the single-scale band estimate (2.2) (with its disjoint-cube and mollified versions), the analytic part of (2.6), (3.3), and the Section 4 two-mass Fourier pairing estimate—plus five shorter Section 2–4 arguments and cited companion inputs listed below. No custom Lean axioms are used.

| Check | What it tells the reader | Result |
| --- | --- | --- |
| Lean 4 | The kernel checked the proofs of Corollary 1.1, Lemma 2.1, Theorem 3.1, and Theorem 4.1 given the stated hypotheses. | Passed |
| nanoda | An independent checker accepted the exported proofs. | Passed |
| Comparator | The seven proved declarations match the separate Lean statements. | Passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_null_affine_sections_dimension_bounds/
<!-- LIVE-LINKS-END -->

# Affine sections of small lower box dimension and covers at sparse scales

Theorem numbers in this subproject follow the standalone Appendix C numbering (Appendix C of version 1 of the paper).

[Paper](https://doi.org/10.5281/zenodo.25775478) · [Repository](../../README.md)

Dave Goel

This folder formalizes Corollary 1.1, Lemma 2.1, Theorem 3.1, and Theorem 4.1 (seven Lean declarations in total, splitting each section theorem into its almost-every-direction and exceptional-direction conclusions) in Lean 4 (`v4.37.1`) using Mathlib and vendored Apache-2.0 packing-dimension, lower-box-dimension, and Frostman-lemma modules under `third_party/`. All seven declarations are proved given explicit typed hypothesis structures from among four structures (`HigherBandInputs`, `FractionalTraceInputs`, `FractionalSelectionInputs`, and `StoppingProjectionInputs`), none of which is proved in this repository (no custom Lean axioms): Lemma 2.1 takes only `HigherBandInputs` and `FractionalTraceInputs` (neither selection nor stopping), Corollary 1.1 and Theorem 3.1 add `FractionalSelectionInputs`, and only the two Theorem 4.1 declarations also take `StoppingProjectionInputs`. In addition to cited results from two companion manuscripts by the same author and Hong–Liang–Shen, `HigherBandInputs` and `FractionalTraceInputs` assume four multi-step derivations argued in this paper's own proof—`(2.2)` (`band_sup_sq`, together with its disjoint-cube and mollified versions), the analytic volume-and-supremum part of `(2.6)` (`sheared_box_sq`), `(3.3)` (`cube_square_bound`), and the Section 4 two-mass even-mollifier Fourier pairing (`even_mollifier_pairing`)—and the four structures also assume five shorter Section 2–4 arguments (weighted-trace domination, trace monotonicity under restrictions, path-measure prefix bounds, compact-piece selection reduction, and endpoint stopping adaptations).

## Main results

| Result | Lean declaration | Comparator | Summary |
| --- | --- | --- | --- |
| Lemma 2.1 | `SparseCovers.lemma_2_1` | Yes (`RegistryChallenge.lean`) | Finite-scale mollification estimate `(2.1)` for varying measures on a fixed bounded graph chart, where `xi_q` has ball exponent `m * k - theta` (`0 <= theta < k`), all-scale exponents `(D_0, B_0)` satisfy `alpha_0 = (D_0 + B_0 - theta)/2 - m > 0`, finite-scale dyadic exponents `(D, B_out)` down to `ell_q^a` satisfy `alpha = (D + B_out - theta)/2 - m > 0`, masses and ball constants are `ell_q^{-o(1)}`, and mean trace is `O(ell_q^delta)` (`delta > 0`): for every smooth compactly supported probability density `psi` and `0 < beta < alpha`, there exists `0 < a' < a` with `integral [psi_r * (P_A)_# mu_q] dLambda_q <= ell_q^{-o(1)} r^beta` simultaneously for all dyadic `ell_q^{a'} <= r <= 1`. Given `RadialDyadicPartition`, `HigherBandInputs`, and `FractionalTraceInputs`. |
| Theorem 3.1 (a.e.) | `SparseCovers.theorem_3_1_ae` | Yes (`RegistryChallenge.lean`) | For compact `K` in `R^{m+k}` (`m, k >= 1`), `0 <= tau < k`, and for each rational `sigma > tau` and integer `i >= 1`, any countable collection of prescriptions (each giving at most `2^{N/i}` lists satisfying `(3.1)` at every large `N`), for almost every `k`-plane `V` in `G(m+k, k)` under invariant Haar probability, `dim_H X_V(tau) <= max(m + tau, (m + dim_P K) / 2)`. Given `RadialDyadicPartition`, `HigherBandInputs`, `FractionalTraceInputs`, and `FractionalSelectionInputs`. |
| Theorem 3.1 (exceptional) | `SparseCovers.theorem_3_1_exceptional` | Yes (`RegistryChallenge.lean`) | Under the same hypotheses, for `m + tau <= b < dim_P K`, the set of directions `V` in `G(m+k, k)` where `dim_H X_V(tau) > b` has Hausdorff dimension at most `m * k - max(0, 2 * b - m - dim_P K)`. Given `RadialDyadicPartition`, `HigherBandInputs`, `FractionalTraceInputs`, and `FractionalSelectionInputs`. |
| Corollary 1.1 (a.e.) | `SparseCovers.corollary_1_1_ae` | Yes (`RegistryChallenge.lean`) | For compact `K` in `R^{m+k}` (`m, k >= 1`) and `0 <= tau < k`, for almost every `V` in `G(m+k, k)`, the set `S_V` of points `x` in `K` whose affine section `K cap (x + V)` has lower box dimension at most `tau` satisfies `dim_H S_V <= max(m + tau, (m + dim_P K) / 2)`. Deduced directly from Theorem 3.1 via singleton depth-interval prescriptions. Given `RadialDyadicPartition`, `HigherBandInputs`, `FractionalTraceInputs`, and `FractionalSelectionInputs`. |
| Corollary 1.1 (exceptional) | `SparseCovers.corollary_1_1_exceptional` | Yes (`RegistryChallenge.lean`) | Under the same hypotheses, for `m + tau <= b < dim_P K`, the directions `V` where `dim_H S_V > b` have Hausdorff dimension at most `m * k - max(0, 2 * b - m - dim_P K)`. Deduced directly from Theorem 3.1. Given `RadialDyadicPartition`, `HigherBandInputs`, `FractionalTraceInputs`, and `FractionalSelectionInputs`. |
| Theorem 4.1 (a.e.) | `SparseCovers.theorem_4_1_ae` | Yes (`RegistryChallenge.lean`) | For compact `K` in `R^{m+k}` (`m, k >= 1`), `0 <= tau < k`, and any countable family of sequences of finitely supported probabilities `lambda_d` on the positive integers with `lambda_d([1, L]) -> 0` for every fixed `L`, for almost every `V` in `G(m+k, k)`, the probability-partial-cover set `Y_V(tau)` defined by `(4.1)` satisfies `dim_H Y_V(tau) <= max(m + tau, (m + dim_P K) / 2)`. Given `RadialDyadicPartition`, `HigherBandInputs`, `FractionalTraceInputs`, `FractionalSelectionInputs`, and `StoppingProjectionInputs`. |
| Theorem 4.1 (exceptional) | `SparseCovers.theorem_4_1_exceptional` | Yes (`RegistryChallenge.lean`) | Under the same hypotheses, for `m + tau <= b < dim_P K`, the directions `V` where `dim_H Y_V(tau) > b` have Hausdorff dimension at most `m * k - max(0, 2 * b - m - dim_P K)`. Given `RadialDyadicPartition`, `HigherBandInputs`, `FractionalTraceInputs`, `FractionalSelectionInputs`, and `StoppingProjectionInputs`. |

All seven compared declarations are conditional on explicit hypotheses that are not proved in this repository (marked `PROVED GIVEN` in [CLAIM_MAP.tsv](CLAIM_MAP.tsv)); none is unconditional, and the four hypothesis structures include four multi-step paper-level derivations (`(2.2)` with its companion versions, the analytic part of `(2.6)`, `(3.3)`, and `even_mollifier_pairing`) plus five shorter Section 2–4 arguments alongside cited companion results. Not formalized: the Section 1 binary-digit example comparing lower box dimension and partial-cover hypotheses, the consequences stated after Theorem 3.1 for single diameter ranges `[2^{-CN}, 2^{-N}]` and `[2^{-2^{\eta N}}, 2^{-N}]`, the packing-dimension remark after Theorem 4.1, and the Section 1 sharpness remark for `m + tau`.

## External and adapted hypotheses

All seven declarations take `part : RadialDyadicPartition m`—a family of smooth real kernels on `R^m` with dyadic Schwartz decay, integral `1` at level `0` and `0` at later levels, that sums to the identity on smooth probability mollifiers (radial symmetry and annular frequency support are not required by the structure, and the band hypotheses are assumed for the chosen family)—together with the applicable hypotheses from the following four structures (not proved in this repository):

- **`HigherBandInputs`** (used by all seven statements): single-scale squared supremum Fourier band estimate (`band_sup_sq`, `(2.2)` — an own-paper derivation in Section 2 adapting `(5.2)`, `(5.7)` of *Packing dimension and affine sections of zero Hausdorff measure* and `(4.3)` of *Affine sections of small Hausdorff or packing dimension*), disjoint-cube sum-of-squares and mollification band versions (`band_disjoint_cubes_sq`, `band_mollify`), sheared volume-and-supremum box `L^2` (analytic part of `(2.6)`, also argued in Section 2, citing Lemma 5.2 and `(5.7)`), and the two-mass even-mollifier Fourier pairing (`even_mollifier_pairing` — an own-paper derivation in Section 4 adapting `(6.1)` and Section 2 of the companion manuscripts).
- **`FractionalTraceInputs`** (used by all seven statements): nonnegative trace `T_0`, cube trace `T_Q`, `L^2` and weighted band convergence (including weighted-trace domination used in Section 2), trace monotonicity under restrictions (also argued in Section 3), finite additivity/scaling, path-measure prefix inequalities on fibers (also argued in Sections 3–4), two-range cube-trace square bound (`(3.3)`, also argued in Section 3), and zero-trace contradiction, citing D. Goel, *Affine sections of small Hausdorff or packing dimension* (manuscript 0.40, Lemma 3.1, Lemma 3.2, `(4.3)`, `(5.3)`).
- **`FractionalSelectionInputs`** (used by Corollary 1.1, Theorem 3.1, and Theorem 4.1): reduction from a section-dimension violation to a compact piece of box count `d_0` on a bounded graph chart (also argued in Section 3) and Borel-superset selection of a measure family with unsigned cell-product comparison, citing *Affine sections of small Hausdorff or packing dimension* (Section 2, Lemma 2.1, Sections 6–7).
- **`StoppingProjectionInputs`** (used by Theorem 4.1): high-dimension and projection zero-trace stopping criteria (including the endpoint adaptations argued at the end of Section 4), citing D. Goel, *Packing dimension and affine sections of zero Hausdorff measure* (manuscript 0.50, Lemma 3.1, Section 6) and *Affine sections of small Hausdorff or packing dimension* (Section 8, Proposition 4.1), resting on G.-D. Hong, C.-W. Liang, and C.-Y. Shen, *The Peres–Schlag projection problem and Kakeya maximal estimates* (`arXiv:2612.38571v1`, `(3.7)`).

Detailed field-by-field citations and exact conventions are documented in [WHAT_TO_READ.md](WHAT_TO_READ.md) and [CLAIM_MAP.tsv](CLAIM_MAP.tsv).

## Verification

Prerequisites: `elan` with Lean `v4.37.1` (selected automatically by `lean-toolchain`) and `lake`. From inside this `lean/` directory:

```bash
lake exe cache get
lake build SparseCovers RegistrySolution
lake env lean PrintAxioms.lean
lake --no-cache comparator
```

Expected output:

- `lake build SparseCovers RegistrySolution` finishes with exit code `0` and zero errors.
- `lake env lean PrintAxioms.lean` prints the types of all seven declarations and confirms that each depends only on Lean's three standard axioms.
- `lake --no-cache comparator` finishes with `Your solution is okay!` and exit code `0`.

## Rights and third-party attribution

Copyright (C) Dave Goel 2026–now. All rights reserved for the new Lean files under `SparseCovers/`, `SparseCovers.lean`, `RegistryChallenge.lean`, `RegistrySolution.lean`, `PrintAxioms.lean`, and documentation. See [../../LICENSE](../../LICENSE).

Vendored foundational modules under `third_party/` carry their upstream Apache License 2.0 terms; see [../../NOTICE](../../NOTICE) and [../../licenses/Apache-2.0.txt](../../licenses/Apache-2.0.txt).
