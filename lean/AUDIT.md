# Kernel axiom audit

Lean reported dependencies for 14 distinct declarations in 14 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 29.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `CarlssonChow.pdiv_sharp` | 37 | `Classical.choice`, `Quot.sound`, `propext` |
| `CarlssonChow.proj_span` | 32 | `Classical.choice`, `Quot.sound`, `propext` |
| `CarlssonChow.serre_height_formula` | 31 | `Classical.choice`, `Quot.sound`, `propext` |
| `CarlssonChow.sing_codim` | 33 | `Classical.choice`, `Quot.sound`, `propext` |
| `CarlssonChow.sing_codim_baseChange` | 34 | `Classical.choice`, `Quot.sound`, `propext` |
| `CarlssonChow.sing_codim_subspace` | 35 | `Classical.choice`, `Quot.sound`, `propext` |
| `CarlssonChow.sing_codim_universalPolyQ` | 36 | `Classical.choice`, `Quot.sound`, `propext` |
| `CarlssonChow.univ_fact_P_irreducible` | 17 | `Classical.choice`, `Quot.sound`, `propext` |
| `CarlssonChow.univ_fact_Q_irreducible` | 16 | `Classical.choice`, `Quot.sound`, `propext` |
| `CarlssonChow.univ_fact_graded_ufd_and_ci` | 19 | `Classical.choice`, `Quot.sound`, `propext` |
| `CarlssonChow.univ_fact_regular_codim` | 18 | `Classical.choice`, `Quot.sound`, `propext` |
| `CarlssonChow.univ_fact_schmidt_rank` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `CarlssonChow.zero_inter` | 26 | `Classical.choice`, `Quot.sound`, `propext` |
| `CarlssonChow.zero_inter_coords` | 25 | `Classical.choice`, `Quot.sound`, `propext` |
