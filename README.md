# The Holroyd–Talbot bound for spiders of arbitrary arm lengths

**Author:** thriller1982 · [ORCID 0009-0005-9968-512X](https://orcid.org/0009-0005-9968-512X)

## Statement

Let \(T\) be a finite spider formed by at least one path of positive integral edge length from a common centre. Write \(\mu(T)\) for the *minimum cardinality of a maximal independent set*. For every \(1\le r\le\lfloor\mu(T)/2\rfloor\), every intersecting family of independent \(r\)-sets has size at most the star at a shortest odd arm's leaf, or at a longest arm's leaf when all arms are even. Ties are allowed. The indicated leaf star is itself an intersecting rank family attaining the bound.

Main Lean statements: [General.graph_holroydTalbot](General/Theorem.lean), its existential formulation, and the attainment theorem. [General.minimumRank_exact](General/Rank.lean) connects the rank test to the exact minimum for the real graph. The proof uses finite listings without repeated vertices or sets, integer incidence bounds, and exact endpoint fibre weights combining the two centre states.

This is the **non-strict** Holroyd–Talbot property for all spiders. It does not characterize all maximizers, cover general trees with multiple split vertices, or claim ranks above the Holroyd–Talbot range. The preferred-leaf order was established by [Hurlbert and Kamat](https://doi.org/10.1016/j.dam.2022.06.028); the new assertion compares *arbitrary intersecting families* with that leaf's star. See [the literature audit](LITERATURE-AUDIT.md) for precise overlap and limits of the search.

## Reproduce

On Windows with PowerShell 7 and Lean 4.14.0, use the project verifier with the Lean toolchain on PATH (or pass the bootstrap path). It rebuilds from an empty project cache using `--trust=0 -j1 -M256`, audits the proof dependencies, and runs an independent Python 3 standard-library check. The finite enumeration is a check, not an assumption of the Lean proof.

```powershell
.\verify.ps1
```

[English paper](paper/paper-en.pdf) · [中文论文](paper/paper-zh.pdf) · [原始证明](PROOF.md) · [验收](BUILD-RESULTS.md)

## 中文说明

对任意正臂长的有限蜘蛛树，在完整非严格秩区间 \(1\le r\le\lfloor\mu(T)/2\rfloor\) 内，任意两两相交的独立 \(r\) 元集族都不超过指定叶星。若有奇数臂，取最短奇臂的叶；若全偶，取最长臂的叶。最优叶的排序归功于前人，本文证明的是任意相交族的上界。本项目不主张严格唯一性、一般树或超界秩的结论。

Code: MIT. Paper and documentation: CC BY 4.0. AI-assisted exploration, formalization, and editing are disclosed in the manuscripts.

## Citation

thriller1982 (2026), version 1.0.0. [Zenodo DOI 10.5281/zenodo.24993414](https://doi.org/10.5281/zenodo.24993414) · [Frozen GitHub release](https://github.com/thriller1982/holroyd-talbot-general-spiders/releases/tag/v1.0.0)
