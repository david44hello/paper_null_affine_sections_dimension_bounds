# Third-party sources
<!-- version 1.00 - Attribution for selection and ball growth lemmas. -->

The four files in `third_party/PaperLib` are unchanged excerpts from Google DeepMind's [Formal Papers](https://github.com/google-deepmind/formal-papers/tree/a83cc06f548cf3e81555fba2de928e8d66fbe8e5/PaperLib) at commit `a83cc06f548cf3e81555fba2de928e8d66fbe8e5`. They supply Frostman's lemma and its dyadic and pointwise estimates. They retain the [Apache License 2.0](third_party/LICENSE-PaperLib).

The three files in `NullSections/External` are by KT. Wu, from [Lean Pool](https://github.com/LeanPool/lean-pool/tree/ede55b0455a05c132cc423ba48e64d36c0958b00/LeanPool/BicausalOT/BicausalOT/DescriptiveSetTheory) at commit `ede55b0455a05c132cc423ba48e64d36c0958b00`. They supply the Jankov–von Neumann selection theorem and the associated descriptive set theory. The relative imports in `AnalyticSigmaAlgebra.lean` and `Tree.lean` refer to the local module names. The files retain the [Apache License 2.0](third_party/LICENSE-LeanPool).

Lake fetches [Mathlib](https://github.com/leanprover-community/mathlib4/tree/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf) separately on its own terms. The [Lake manifest](lake-manifest.json) pins the revisions.
