# Licensing overview

| Component | License |
|---|---|
| Paper (`papers/`) | CC BY 4.0 |
| Original research code: `*.py`, `verification/tools/`, `lean/*.lean` | MIT (`LICENSE`) |
| Original research data and certificates: `certificates/`, `data/`, `verification/logs/`, the large fam49 proof | CC BY 4.0 (`LICENSE-DATA.md`) |

## Third-party components

This package does not redistribute any third-party code. Third-party tools keep their own licenses:
- Lean 4 and Mathlib: Apache-2.0;
- `leanchecker`, `nanoda_lib`, `Comparator`, `lean4export`: see their repositories;
- VeriPB, RoundingSat, SoPlex, CaDiCaL and OR-Tools CP-SAT: see their repositories.

`lean/lake-manifest.json` records the versions of the dependencies. It only references them; it does not relicense them.
