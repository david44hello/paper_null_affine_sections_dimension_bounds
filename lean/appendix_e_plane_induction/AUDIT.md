# Kernel axiom audit

Lean reported dependencies for 11 distinct declarations in 11 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 0.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `NullSections.all_orders_bound` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `NullSections.corollary_6_1` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `NullSections.example_nineteen` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `NullSections.half_parameter` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `NullSections.low_parameter` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `NullSections.proposition_2_1` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `NullSections.sharp_example` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `NullSections.sharp_range` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `NullSections.singleton_sections` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `NullSections.theorem_1_1` | 2 | `Classical.choice`, `Quot.sound`, `propext` |
| `NullSections.theorem_1_2` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
