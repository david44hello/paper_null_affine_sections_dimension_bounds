# Kernel axiom audit

Lean reported dependencies for 27 distinct declarations in 25 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 0.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `NullSections.BoundedDensity.of_invariant` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `NullSections.Chart.cell_masses_pos_ae` | 16 | `Classical.choice`, `Quot.sound`, `propext` |
| `NullSections.Chart.extend_box` | 24 | `Classical.choice`, `Quot.sound`, `propext` |
| `NullSections.Example.exists_mixed_dimensions` | 26 | `Classical.choice`, `Quot.sound`, `propext` |
| `NullSections.Example.packingDim_eq` | 25 | `Classical.choice`, `Quot.sound`, `propext` |
| `NullSections.FlatSlice.energy_slices` | 19 | `Classical.choice`, `Quot.sound`, `propext` |
| `NullSections.TraceInduction.derivativeStep` | 18 | `Classical.choice`, `Quot.sound`, `propext` |
| `NullSections.exceptional_direct` | 23 | `Classical.choice`, `Quot.sound`, `propext` |
| `NullSections.exceptional_directions` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `NullSections.exceptional_exact_range` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `NullSections.instIsProbabilityMeasureGrassmannian` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `NullSections.invariant_selection` | 17 | `Classical.choice`, `Quot.sound`, `propext` |
| `NullSections.label_ratio` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `NullSections.map_rotate_grassmannian` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `NullSections.mass_product` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `NullSections.mass_product_direct` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `NullSections.moving_measurable` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `NullSections.null_sections` | 2 | `Classical.choice`, `Quot.sound`, `propext` |
| `NullSections.null_sections_direct` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `NullSections.null_sections_large_dim` | 22 | `Classical.choice`, `Quot.sound`, `propext` |
| `NullSections.null_sections_large_j` | 21 | `Classical.choice`, `Quot.sound`, `propext` |
| `NullSections.null_sections_shading` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `NullSections.ratios_direct` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `NullSections.singleton_sections` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `NullSections.singular_selection` | 17 | `Classical.choice`, `Quot.sound`, `propext` |
| `NullSections.zero_length` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `NullSections.zero_length_five` | 20 | `Classical.choice`, `Quot.sound`, `propext` |
