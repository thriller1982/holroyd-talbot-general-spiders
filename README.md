# The Holroyd–Talbot star bound for spiders of arbitrary arm lengths

The comparator verifies the non-strict bound for the actual graph with arbitrary positive integral arm lengths, the complete Holroyd–Talbot rank interval (including its critical rank), and a leaf on a shortest odd arm or longest even arm when all arms are even. No claim is made about strict uniqueness or larger ranks.

- **Author:** thriller1982 ([ORCID 0009-0005-9968-512X](https://orcid.org/0009-0005-9968-512X))
- **Comparator theorem:** `General.Palomar.graph_holroydTalbot`
- **Toolchain:** Lean 4.35.0-rc2 with Init only
- **License:** MIT for every file in this proof-only snapshot; see LICENSE.
- **Companion mathematical proof and frozen release:** [Zenodo 10.5281/zenodo.24993414](https://doi.org/10.5281/zenodo.24993414)

Challenge.lean is a standalone comparator statement. Its plain lists are proved in Solution.lean to agree exactly with the released vertex and vertex-set enumerations, all family cardinalities and leaf stars, and the rank predicate. Solution invokes the audited theorem on the actual graph. The solution and its imported proofs contain no placeholders.
