# Kernel axiom audit

Lean reported dependencies for 27 distinct declarations in 27 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 3.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `ConeMultiplier.ballMultiplierTheorem` | 24 | `Classical.choice`, `Quot.sound`, `propext` |
| `ConeMultiplier.canonicalFamily_measurable` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `ConeMultiplier.conjecture_1_boundedness_false` | 16 | `Classical.choice`, `Quot.sound`, `propext` |
| `ConeMultiplier.conjecture_1_convergence_false` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `ConeMultiplier.existsUnique_slabProjection` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `ConeMultiplier.finite_block` | 27 | `Classical.choice`, `Quot.sound`, `propext` |
| `ConeMultiplier.maxOp_measurable` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `ConeMultiplier.planar_estimate` | 26 | `Classical.choice`, `Quot.sound`, `propext` |
| `ConeMultiplier.proposition_5_2` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `ConeMultiplier.proposition_5_2_local` | 18 | `Classical.choice`, `Quot.sound`, `propext` |
| `ConeMultiplier.proposition_A_1` | 19 | `Classical.choice`, `Quot.sound`, `propext` |
| `ConeMultiplier.proposition_A_1_slab` | 20 | `Classical.choice`, `Quot.sound`, `propext` |
| `ConeMultiplier.proposition_A_2` | 21 | `Classical.choice`, `Quot.sound`, `propext` |
| `ConeMultiplier.proposition_A_2_weak` | 22 | `Classical.choice`, `Quot.sound`, `propext` |
| `ConeMultiplier.shell_lp` | 28 | `Classical.choice`, `Quot.sound`, `propext` |
| `ConeMultiplier.temporal_max` | 23 | `Classical.choice`, `Quot.sound`, `propext` |
| `ConeMultiplier.theorem_1_1_necessity` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `ConeMultiplier.theorem_1_1_sufficiency` | 2 | `Classical.choice`, `Quot.sound`, `propext` |
| `ConeMultiplier.theorem_1_2_bounded_iff` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `ConeMultiplier.theorem_1_2_extension` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `ConeMultiplier.theorem_1_2_law` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `ConeMultiplier.theorem_1_2_sharp` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `ConeMultiplier.theorem_1_3_bound` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `ConeMultiplier.theorem_1_3_convergence` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `ConeMultiplier.theorem_1_4` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `ConeMultiplier.theorem_6_1` | 17 | `Classical.choice`, `Quot.sound`, `propext` |
| `OAI.Analysis.Fourier.LocalSmoothing.euclidean_local_smoothing` | 25 | `Classical.choice`, `Quot.sound`, `propext` |
