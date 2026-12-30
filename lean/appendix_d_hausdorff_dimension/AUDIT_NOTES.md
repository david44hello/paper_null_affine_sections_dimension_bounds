# How to interpret the audit
<!-- version 1.00 - Distinguish kernel axioms from assumptions in the statements. -->

The [audit](AUDIT.md) lists kernel dependencies for the declarations in the [claim map](CLAIM_MAP.tsv). The list alone does not show hypotheses in the theorem types. In particular, `WaveKakeya` and `SeparatedTubes` are separate hypotheses. The [guide](WHAT_TO_READ.md) names their sources and the cases in which neither is needed.

The [wave preprint](https://github.com/openai/math/blob/42907c9e999cc00d6abe7a50bfc1023250edd1b9/preprints/Local-smoothing-for-the-Euclidean-wave-equation-October-25-2026/paper.pdf) gives the translated estimate on page 27. The alternative uses a consequence of the [separated-tube estimate](https://arxiv.org/abs/2601.14411v1) on page 2. See the guide for the specializations.

The comparison file intentionally leaves the proof of each target open. The solution imports the library with the proofs, independently of the comparison file. The source scan allows one open body per target in the comparison file only. The compared statements may be inspected with [PrintAxioms.lean](PrintAxioms.lean).
