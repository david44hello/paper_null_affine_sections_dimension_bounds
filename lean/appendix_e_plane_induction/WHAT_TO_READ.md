# Reading the formalization

Theorem and equation numbers refer to version 1 of *Dimension bounds for null affine sections by induction on the plane dimension*.

Start with [the theorems](NullSections/Paper/Statements.lean) and [the definitions](NullSections/Definitions.lean). The file [RegistryChallenge.lean](RegistryChallenge.lean) repeats these definitions and states the eleven theorems with open proofs (`sorry`), so that Comparator can compare them with the proved ones in [RegistrySolution.lean](RegistrySolution.lean).

The comments above the compared theorems name the hypotheses in words. All other comments of the library, also those at the head of a file, are short descriptions. They do not always repeat each hypothesis. What is proved is the Lean statement below the comment, and it decides in every case.

## The objects

- `E n` is Euclidean space, `Gr n k` the set of its linear k-planes with the distance of the orthogonal projections, and `grassmannian n k` the image of Haar probability on the orthogonal group, which is the invariant probability.
- `sectionAt K V x` is the section of K by the plane through x parallel to V. `nullSet K j V` is the set S^j_V of the paper.
- `Bound m k j s` says: for every compact K in dimension m+k and almost every k-plane V, `nullSet K j V` has Hausdorff dimension at most s. The exceptional planes may depend on K.
- `dimH` and `Measure.hausdorffMeasure` are those of Mathlib. The bounds are real numbers written as extended nonnegative numbers with `ENNReal.ofReal`. They are positive in every case of the theorems, so nothing is cut off at zero.
- `alpha`, `phi`, `tval a` and `J0 a` are the numbers α, φ, t and J₀. The denominator 3-a+a² of t is positive for every a.

The integrals in the definitions are finite. `SmoothProbDensity` integrates a continuous function of compact support, `mollifyProj` integrates a bounded continuous function against a finite measure, and all other integrals are lower integrals of nonnegative functions. Real powers have positive bases throughout.

The proof works in graph coordinates. A k-plane is the graph of a matrix A from ℝᵏ to ℝᵐ, `PA A` is the projection (y, z) ↦ z - Ay along it, and `matrixLaw k m B` is Lebesgue measure on the matrices with all entries at most B in absolute value. A `Chart` has a finite measure on the matrices and for each A a finite measure `σ A` on points. `Chart.Valid` says that K is compact and carries these measures, that they have a common ball bound, and that almost every sampled point lies on a section of K of zero j-dimensional measure.

For Proposition 2.1 there are four more. `SourceFamily P j d` is the family of measures of Section 2 with s = m+d, `Tube P hb H` is equation (2.1), a lower bound r^(H+η) for the mass near the sample after the projection, `proj` is the projection T in it, and `Previous P j U` says that U bounds the null sections by (k-1)-planes for the compact set of P. The frame of the paper has q = k-b vectors, here it is a whole orthogonal matrix whose last q columns play that part.

## The three cited results

These are hypotheses of the theorems, written as definitions of type `Prop`.

| Name | Source | Form in Lean |
| --- | --- | --- |
| `ComparisonInput` | *A Hausdorff dimension bound for points on null affine sections*, Proposition 4.1 | For all m >= 1, 1 <= j < k and m+j < s < m+k, uniform over measurable weighted families. The bound O(r^c) of the source is r^c with a smaller c. The denominator of the quotient is moved to the other side. |
| `LineInput` | *The n-k+1 Dimension Bound for Singleton k-Plane Sections Holds for Every Compact Set of Packing Dimension at Most n-k+2*, Theorem 7.1 | For l >= 3 and 0 < s <= D, with the orthogonal projection off the line. The exponent is min(m+l-1, s+(l-2)(D-s)/l). |
| `CutoffPrinted` | *Affine sections of small lower box dimension and covers at sparse scales*, Lemma 2.1, with the trace of Lemma 3.1 of *Affine sections of small Hausdorff or packing dimension* | The case of one fixed chart, Lebesgue measure on the matrices and the same exponents D = m+g and B = m-h of the ball bounds at all radii at most 1, with 0 <= h < g <= b. |

The forms that the proof uses are derived from these in Lean:

- the estimate for a single chart, the product exponent 2s and the bound max(m+j, (m+dim K)/2) of the first source, from `ComparisonInput` (`TubeStep.lean` and `ProductExponent.lean`),
- the exponent in quotient coordinates, from `LineInput` (`line_projection` in `LinePrinted.lean`),
- the decay of the mollified pairing at every power below (g-h)/2, once it decays at some positive power, from `CutoffPrinted` (`cutoff_input` in `CutoffPrinted.lean`).

**Can the conditions hold together?** Each of the three is an implication for all charts and a printed result of its source. Lean does not prove that they are consistent with each other. What it proves is that the conditions of the last two can be met together: `premises_example` in [Witness.lean](NullSections/Witness.lean) constructs, for m = 1, k = 4 and j = 2, one chart of positive mass whose sampled points lie on null sections and which satisfies the conditions that `LineInput` (with s = D = 5/2) and `CutoffPrinted` (with g = 3/2 and h = 1) place on a chart. For Proposition 2.1 the paper takes j <= d < k/2. In Lean j <= d is assumed, and the positive mass of a family forces d <= k/2, which the library does not prove. The library gives no example of such a family. No such example is given for `ComparisonInput` either: it speaks of measures of exponent s > m+j on null sections, and whether these exist with positive mass is the question that the paper bounds.

## The proof

| Part of the paper | Files |
| --- | --- |
| Section 2, a family of measures from a bound that fails | `SelectFamily.lean`, `Universal.lean`, `NullGraph.lean`, `AnalyticEvent.lean` |
| Section 2, Proposition 2.1 | `Recurrent.lean` (equation (2.2)), `GoodScales.lean` (the choice of the two tests), `PairLower.lean` and `PairCost.lean` (the two counts of pairs), `TransverseStep.lean` |
| Section 3, Lemma 3.1 and equation (3.2) | `SphereCap.lean`, `CapLower.lean` (`cap_lower`, `whole_lower`) |
| Section 3, Lemma 3.2 | `TubeUpper.lean`, `TubeStep.lean` (`tube_step`) |
| Section 4, the numerical induction | `GoldenSteps.lean` |
| Section 5, the averages over free columns | `HigherAverage.lean`, `LinePrinted.lean` |
| Section 5, the zero trace | `QuotientSquare.lean`, `TruncateSquare.lean`, `ShearAverage.lean`, `FlagDensity.lean`, `FlagSourceProof.lean` (`flag_source`), `HigherTube.lean`, `CutoffPrinted.lean` |
| Section 5, the choice of dimensions | `HigherOrders.lean` |
| Section 6, the uniform bounds | `Project.lean`, `UniformBounds.lean` |
| Section 1, sharpness | `Sharp.lean` |
| The theorems | `Assembly.lean`, `Paper/Statements.lean` |

Five places need a word beside the text of the paper.

- The paper cites the example for sharpness. Here it is proved, with a compact set of length zero and dimension one in one coordinate.
- For the zero trace in Section 5 the paper refers to the proof of a lemma in an earlier paper. Here the square estimates for the truncated densities are proved in the form that is needed (`flag_source`).
- The selection in Section 2 gives an individual exponent strictly above s (`Family`). Proposition 2.1 is stated with the exponent s itself, as printed (`SourceFamily`).
- `cap_lower` (Lemma 3.1) and `whole_lower` (equation (3.2)) speak of the mass of the dyadic cell around the projected point, where the paper has balls. A bound for balls gives the one for cells, and the proof uses cells.
- `transverse` states Proposition 2.1 with a bound for every compact set, because the inductions supply it in that form. `proposition_2_1` assumes the bound only for the set at hand, as in the paper.

## Files of others

`third_party/PaperLib` has three files of Google DeepMind's formal-papers with Frostman's lemma. Two are unchanged, and `FrostmanLemma.lean` has one changed import. `NullSections/External` has three files of KT. Wu with the uniformization theorem of Jankov and von Neumann. Both are under the Apache License 2.0, see [NOTICE](../../NOTICE).

## Verification

- `bash scripts/check.sh` compares the checksums of the statement files, scans all Lean files for forbidden words (`sorry` is allowed only in `RegistryChallenge.lean`), builds the library and compares the axioms of the declarations in `CLAIM_MAP.tsv` with [AUDIT.md](AUDIT.md).
- `lake env lean PrintAxioms.lean` prints the theorems and their axioms.
- `lake --no-cache comparator` checks with Lean's kernel that the eleven theorems of `RegistrySolution` have the statements of `RegistryChallenge` and use only the three standard axioms. The settings are in [comparator.json](comparator.json).
- nanoda is a separate proof checker that comes with the Lean toolchain. To run it in the same command, add the entry `"enable_nanoda": true` to `comparator.json` and put the folder `$(lean --print-prefix)/bin` on the `PATH`.
