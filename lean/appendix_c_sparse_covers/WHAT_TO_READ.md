# Guide to the Lean 4 Formalization

This guide describes the Lean 4 (`v4.37.1`) formalization of *Affine sections of small lower box dimension and covers at sparse scales* (Appendix C of version 1 of the paper).

The Lean theorem statements below the comments name all hypotheses. Comments in the library, including those above the compared theorems and at the head of a file, are short descriptions and do not always repeat every hypothesis. What is proved is the Lean statement below each comment.

## Scope and assumptions

All four numbered main results of the paper — Corollary 1.1, Lemma 2.1, Theorem 3.1, and Theorem 4.1 — are formalized as seven Lean declarations in `SparseCovers/Statements.lean` and compared against the standalone Mathlib-only specification `RegistryChallenge.lean`:

1. **Lemma 2.1** (`SparseCovers.lemma_2_1`): finite-scale mollification estimate `(2.1)` for varying measures on a fixed bounded graph chart, given `part : RadialDyadicPartition m`, `HigherBandInputs`, and `FractionalTraceInputs` (using truncated derivatives internally in the proof).
2. **Theorem 3.1** (`SparseCovers.theorem_3_1_ae`, `SparseCovers.theorem_3_1_exceptional`): almost-every-direction and exceptional-direction Hausdorff dimension bounds for recurring-list cover sections `X_V(tau)`, given `part`, `HigherBandInputs`, `FractionalTraceInputs`, and `FractionalSelectionInputs`.
3. **Corollary 1.1** (`SparseCovers.corollary_1_1_ae`, `SparseCovers.corollary_1_1_exceptional`): almost-every-direction and exceptional-direction bounds for affine sections of lower box dimension at most `tau`, proved from Theorem 3.1 via singleton depth-interval prescriptions.
4. **Theorem 4.1** (`SparseCovers.theorem_4_1_ae`, `SparseCovers.theorem_4_1_exceptional`): almost-every-direction and exceptional-direction bounds for probability-partial-cover sections `Y_V(tau)` defined by `(4.1)`, given `part`, `HigherBandInputs`, `FractionalTraceInputs`, `FractionalSelectionInputs`, and `StoppingProjectionInputs`.

The proofs use no custom Lean axioms and no computer checks. The seven declarations use hypotheses drawn from four structures (`HigherBandInputs`, `FractionalTraceInputs`, `FractionalSelectionInputs`, and `StoppingProjectionInputs`), none of which is proved in this repository. In addition to cited results from two companion manuscripts by the same author and Hong–Liang–Shen, `HigherBandInputs` and `FractionalTraceInputs` assume four multi-step derivations from this paper's own proof—`(2.2)` (`band_sup_sq`, together with its disjoint-cube and mollified versions), the analytic volume-and-supremum part of `(2.6)` (`sheared_box_sq`), `(3.3)` (`cube_square_bound`), and the Section 4 two-mass even-mollifier Fourier pairing (`even_mollifier_pairing`)—and the four structures also assume five shorter Section 2–4 arguments (weighted-trace domination, trace monotonicity under restrictions, path-measure prefix bounds, compact-piece selection reduction, and endpoint stopping adaptations). Not formalized: the Section 1 binary-digit example comparing lower box dimension and partial-cover hypotheses, the consequences stated after Theorem 3.1 for single diameter ranges `[2^{-CN}, 2^{-N}]` and `[2^{-2^{\eta N}}, 2^{-N}]`, the packing-dimension remark after Theorem 4.1, and the Section 1 sharpness remark for `m + tau`.

## External and adapted hypotheses

All external and adapted inputs are passed as explicit typed parameters rather than axioms (none is proved in this repository):

- **`RadialDyadicPartition m`**: a family of smooth real kernels on `R^m` (`kernel j` at scale `2^{-j}`) with integral `1` at level `0` and `0` at later levels, partition-of-unity reproduction for smooth probability densities, and dyadic Schwartz derivative decay (as in *Affine sections of small Hausdorff or packing dimension*, Section 3). Radial symmetry and annular frequency support are not encoded in the structure itself; the band hypotheses below are assumed for the chosen family.
- **`HigherBandInputs k m part`**: five fields citing D. Goel, *Packing dimension and affine sections of zero Hausdorff measure* (manuscript 0.50) and D. Goel, *Affine sections of small Hausdorff or packing dimension* (manuscript 0.40), also recalled or adapted in this paper:
  - `band_sup_sq`: local supremum `L^2(Lambda)` finite-scale dyadic band estimate `(2.2)` (citing `(5.2)`, `(5.7)` and `(4.3)`; also argued in Section 2).
  - `band_disjoint_cubes_sq`: sum-of-squares version over disjoint horizontal cubes (citing `(5.7)` and `(4.3)`; also argued in Section 2).
  - `band_mollify`: mollified-band `L^2` bound and almost-everywhere band series identity (citing Section 3 and `(4.3)`; also argued in Section 2).
  - `sheared_box_sq`: analytic volume-and-supremum passage from sheared box masses to the square estimate in `(2.6)` (citing Lemma 5.2 and `(5.7)`; also argued in Section 2, while the geometric box-mass bound is proved in `Sec2Moments.lean`).
  - `even_mollifier_pairing`: unsigned and trace-subtracted even-mollifier Fourier pairing bounds (citing `(6.1)` and Section 2; also argued in Section 4).
- **`FractionalTraceInputs k m part`**: positive trace `trace` (`T_0`) and cube trace `cubeTrace` (`T_Q`) with nonnegativity, measurability, `trace_l2_and_weighted` (`L^2` bound, weighted-trace domination also argued in Section 2, and dyadic band series convergence for `trace` and `cubeTrace`), `trace_mono` (domination under further restrictions, also argued in Section 3), `trace_sum_smul`, `path_measure_on_fiber` (fiber path measure and prefix-coverage inequalities, also argued in Sections 3–4), `cube_square_bound` (two-range cube-trace square estimate `(3.3)`, also argued in Section 3), and `zero_trace_contradiction`, citing *Affine sections of small Hausdorff or packing dimension* (Lemma 3.1, Lemma 3.2, `(4.3)`, `(5.3)`).
- **`FractionalSelectionInputs k m`**: `select_on_borel_superset`, reducing a dimension violation strictly above `s` (for either `theta = 0` almost-everywhere or `theta > 0` exceptional directions) to a compact piece of box count `d_0` on a bounded graph chart (also argued in Section 3) on which every Borel superset admits a selected family `(xi, sigma)` with all-scale ball bounds, finite `xi`-energy when `theta > 0`, and the unsigned cell-product comparison, citing *Affine sections of small Hausdorff or packing dimension* (Section 2, Lemma 2.1, Sections 6–7).
- **`StoppingProjectionInputs k m part hTr`**: `zero_trace_high_dim` (`D' - m > q`, citing *Packing dimension and affine sections of zero Hausdorff measure*, Lemma 3.1 and Section 6, including the `D' = n` endpoint reduction argued in Section 4) and `zero_trace_projection` (`theta <= c_0 < d <= q` and `(q - theta)(d - tau) > (q - tau)(c_0 - theta)`, citing *Affine sections of small Hausdorff or packing dimension*, Section 8 and Proposition 4.1, resting on G.-D. Hong, C.-W. Liang, and C.-Y. Shen, *The Peres–Schlag projection problem and Kakeya maximal estimates*, `arXiv:2612.38571v1`, `(3.7)`, including the `q = k`, `c_0 = theta`, and cutoff-removal adaptations argued in Section 4).

## Definitions, conventions, and non-vacuity checks

- **Grassmannian `G(n, k)`:** `Gr n k` is the subtype of `k`-dimensional linear subspaces of `E n = EuclideanSpace R (Fin n)`, equipped with the operator-norm metric `dist V W = ||P_V - P_W||` and the rotation-invariant Haar probability measure `grassmannian n k hk` pushed forward from the compact orthogonal group `O(n)`. `SparseCovers/Grassmannian.lean` proves that `grassmannian` is an `O(n)`-invariant probability measure, and `SparseCovers/Witnesses.lean` verifies `gr_nontrivial_dist` (orthogonal lines in `R^2` are at distance `1`).
- **Packing dimension and lower box dimension:** `packingDim` is defined directly in `SparseCovers/Defs.lean` via closed-ball packings and packing measure, and `SparseCovers/Witnesses.lean` (`packingDim_eq_metric`) proves it agrees identically with `Metric.packingDim` from the vendored `PaperLib` packing-measure module. `lowerBoxDim` matches the paper's open-ball covering formula `liminf_{r -> 0+} log N(F, r) / log(1 / r)`.
- **Averaging sequences:** `SparseCovers/Witnesses.lean` constructs `uniformAvgSeq`, verifying that uniform probabilities on `{1, ..., d + 1}` satisfy every field of `AvgSeq` (the paper's primary example in Section 1), including `lambda_d([1, L]) -> 0` for every fixed `L`.
- **Graph coordinates and kernels:** `Z k m = E k x E m` with `PA A (y, z) = z - A y` and `glueMK m k : Z k m ≃L[R] E (m + k)`. Joint measures `jointSpatialMeasure` and `jointOutputMeasure` are formed by `Measure.bind`. Note that in `HigherBandInputs.even_mollifier_pairing` and `HigherBandInputs.sheared_box_sq`, non-integrable trace functions or non-s-finite output kernels are not excluded inside the universal quantifier; all applications in the proofs supply finite s-finite kernels and square-integrable traces protected by `trace_l2_and_weighted`.

## Module map

### Core definitions and standalone comparison
- `SparseCovers/Defs.lean`: pure-Mathlib definitions of `E`, `sectionAt`, `packingDim`, `lowerBoxDim`, `lowerBoxSectionSet`, `Gr`, `grassmannian`, `ValidDepthList`, `Prescription`, `recurrenceSectionSet`, `AvgSeq`, `missedProb`, `freqSectionSet`, `PA`, `matBox`, `glueMK`, `graphSubspace`, `pushPAKernel`, dyadic cells, ball bounds, `SmoothProbDensity`, `mollifyProj`, `RadialDyadicPartition`, `dyadicBand`, `truncSum`, and the four cited/adapted input structures.
- `RegistryChallenge.lean`: standalone Mathlib-only comparison file repeating `SparseCovers/Defs.lean` and the seven theorem statements with open proof bodies.
- `RegistrySolution.lean`: public entry point for Comparator (`public import SparseCovers.Statements`).
- `comparator.json`: Comparator configuration checking all seven statements with only standard axioms permitted.
- `PrintAxioms.lean`: checks types and prints axiom dependencies for all seven statements.

### Section 1 and foundations
- `SparseCovers/Grassmannian.lean`: `O(n)`-invariance and probability-measure instance for `grassmannian`.
- `SparseCovers/Sec1Cor.lean`: The helpers `corollary_1_1_ae_of_theorem_3_1` and `corollary_1_1_exceptional_of_theorem_3_1` use singleton depth-interval prescriptions. `SparseCovers/Statements.lean` applies them to Theorem 3.1 to prove the two conclusions of Corollary 1.1.
- `SparseCovers/Witnesses.lean`: equivalence `packingDim_eq_metric`, nontriviality `gr_nontrivial_dist`, and the concrete averaging sequence `uniformAvgSeq`.
- `SparseCovers/Common.lean`: shared measure-theoretic, dyadic-cell, smooth even bump, and positive cell comparison lemmas.

### Section 2 (Lemma 2.1)
- `SparseCovers/Sec2Setup.lean`: bundled `Sec2Data` context, `bandJ`, and base case `CutoffGain ctx 0` (via `band_sup_sq`).
- `SparseCovers/Sec2Minor.lean`: maximal minor selection (`sec2_extract_maximal_minor`).
- `SparseCovers/Sec2Inverse.lean`: local approximate inverse `(2.4)` and rank bound `(2.5)`.
- `SparseCovers/Sec2Moments.lean`: sheared box-mass estimate `(2.6)`, affine-slice moment identities `(2.7)`–`(2.8)`, and induction step for `(2.3)` (`cutoffGain_all`).
- `SparseCovers/Sec2Mollify.lean`: Taylor expansion of mollified projections and proof of `lemma_2_1_of_data`.

### Section 3 (Theorem 3.1)
- `SparseCovers/Sec3Recurrence.lean`: Borel measurability of the chart incidence relation (`measurableSet_recurrence_chart`) and extraction of a trace-small recurring-list sequence (`sec3_extract_trace_sequence`).
- `SparseCovers/Sec3Iterate.lean`: finite-scale iteration of Lemma 2.1, cell comparisons, counting contradiction, and proofs of `theorem_3_1_ae_proved` and `theorem_3_1_exceptional_proved`.

### Section 4 (Theorem 4.1)
- `SparseCovers/Sec4Setup.lean`: uniform tolerance, `dimH_le_tau_of_freq`, parameter choice, unsigned comparison, and Borel measurability of fiber-dimension and source-test events.
- `SparseCovers/Sec4CommonScale.lean`: `Sec4ChartCtx`, `FamilyWithBound`, common `r`-cell bin classification, and common late-scale ordered trace bound `(4.4)`.
- `SparseCovers/Sec4Iterate.lean`: restricted-family pairing iteration `(4.5)`–`(4.6)`, single return to original masses, and proof of the universal comparison `(4.3)`.
- `SparseCovers/Sec4Stop.lean`: intersection over `(M, r)`, ball-exponent improvement, stopping by high-dimension and projection zero-trace criteria, and proofs of `theorem_4_1_ae_proved` and `theorem_4_1_exceptional_proved`.

### Interface and third-party foundations
- `SparseCovers/Statements.lean` and `SparseCovers.lean`: public theorem interface and root module.
- `third_party/`: vendored Apache-2.0 packing-measure, lower-box-dimension, and Frostman-lemma modules (see `../../NOTICE` and `../../licenses/Apache-2.0.txt`).

## Checks

The verification suite checks:
- **Lean 4 kernel (`v4.37.1`):** full build of `SparseCovers` and `RegistrySolution`, plus `PrintAxioms.lean` confirming only Lean's three standard axioms on all seven statements.
- **Comparator:** checks that all seven proved declarations in `RegistrySolution` match the separate Mathlib-only declarations in `RegistryChallenge` with only standard axioms permitted.
- **Independent checker:** checked with `nanoda` on the exported proofs.
