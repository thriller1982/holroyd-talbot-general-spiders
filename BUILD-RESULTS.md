# Windows clean verification

- Date: 2026-12-09.
- Entry point: `verify.ps1` in PowerShell 7; verifier created an empty, isolated project output directory for this run and cleaned it on exit.
- Lean 4.14.0, upstream commit `410fab728470`. Only Init and project-local modules. All modules compiled with `--trust=0 -j1 -M256`, serially, inside a 448 MiB Windows Job limit. Available memory at start: 1458 MiB.
- Result: 35 clean Lean modules, 73 axiom reports; every listed dependency belongs to `propext`, `Classical.choice`, `Quot.sound`. The source and audit guards passed, including their negative tests. Main theorem, attaining leaf star and exact rank formula were all checked.
- Peak recorded Lean working set 135 MiB; peak independent Python working set 21 MiB; elapsed 33 seconds including both enumeration modes.
- Default independent checks: 372 arm-length multiset shapes, 626 legal rank cases (173 critical), 4,639 addable-capacity checks, 132,082 endpoint-deletion comparisons and 23,065 leaf exchanges. Exact small-family searches were not capped.
- Four targeted higher-rank mixed cases, including all-multiple-of-three boundary cases, passed 3,672 endpoint-deletion and 19 leaf-exchange comparisons. These larger fixtures are checks of capacities and weights, not exact optima.
- Bilingual PDFs: 8 English pages, 6 Chinese pages. All 14 pages rendered and visually inspected. Separate preprint manuscript uses author/contact placeholders.
