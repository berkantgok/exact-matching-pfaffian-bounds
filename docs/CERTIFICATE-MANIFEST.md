# Certificate Manifest

Paths in this file are relative to the repository root.

## 1. Large proof files (not in this repository; archived on Zenodo, [doi:10.5281/zenodo.24652630](https://doi.org/10.5281/zenodo.24652630))

| File | Availability | Bytes | SHA-256 |
|---|---|---|---|
| `fam49.pbp` (raw cutting-planes proof) | derivable from the `.gz` | 26,709,742,812 | `14449ae56bd42c0254918f5c9eee500b6de4d3a7dd9ae1f8ad760dfa2ed51950` |
| `fam49.pbp.gz` (gzip of the above) | Zenodo record [24652630](https://zenodo.org/records/24652630), as 17 byte-level parts `fam49.pbp.gz.part000` … `part016` | 8,648,819,049 | `c312d249a196700dad7eb336887c25a9f8f3d99de5fc220fd4970349f4222d17` |

The raw hash was recorded when the proof was generated (28 Nov 2026) and re-checked during the Codex audit. The `.gz` hash was computed for the first time on 29 Nov 2026. This repository carries only the hashes. The Zenodo record also holds `JOIN-INSTRUCTIONS.md`, `SHA256SUMS-parts.txt` and `parts-sizes.tsv` for rejoining and verifying the parts; see also [`REPRODUCE.md`](../REPRODUCE.md), section 3.

## 2. Small certificates (in `certificates/`)

| File | Purpose | SHA-256 |
|---|---|---|
| `fam49.opb` | Exact 0–1 PB model: 476 variables, 1,549 constraints | `ac80f2853e1fbfe9076969bb77bcc611a7338c9b0ca6683c33a41dd4c26952d5` |
| `variable-map.json` | Meaning of the 476 OPB variables | `614f9c12c443dfce002cb0c828baeb6279fa7abdc6b5c21436d952a3d3e2fd50` |
| `fam49.json` | The 49 vertex orderings | `08b822128c4f7ddf5fc5c2835406f3f5f2a11bff0594e73cf3c189531becec08` |
| `fam53_position_to_vertex.txt` | 53-order positive-weight certificate | `b17778095f40b13a02c57332dfedc56eaeea19c2951cc3c50c62ed8ec9ef92b3` |
| `fam54_pruned.txt` | Original 54-order certificate | `a4885deb5c21f2005026bd251dc60331ee9e4ee02a3970d5b5ee1649c2161821` |
| `pool-732-supports.json` | 732 validated witness supports | `50ccc452ff96f8fae8f4b673882b171dc72a8f1fd3c0350dc07fd8e2e5260443` |
| `pool-732-realizations.json` | A colored graph for each support | `48abad875939e44347e848dae9714ae1620f78f49e2334ad36a30fbf7e7cdcf2` |
| `cand012-parity-witness.json` | 20-matching refutation of `cand-012` | `e05ec2a71706dd1c72c9745e4eb937e7d81c98a255ff56b12186cb6bf58951eb` |
| `round7b-verified-witnesses-731-732.json` | Witnesses #731 and #732 | `39057f145e2dba3c2cd910d6b3e54bad16cee783a2003677573a44080184987b` |

## 3. Verification logs (local paths redacted; in `verification/logs/`)

| Log | Result | SHA-256 (redacted copy) |
|---|---|---|
| `fam49-veripb-run1.log` | VeriPB 3.0.2: `s VERIFIED UNSATISFIABLE`, 360.7 s | `61e1b45088823f1dda1f29747e359f2c7b605b9bce1906c10397183980a8e50b` |
| `fam49-veripb-run2-codex.log` | Independent replay: `s VERIFIED UNSATISFIABLE`, 781.1 s, exit 0 | `30b1f66ecc739dc507b4865c675917dd3a9b1d6ebcba1e61ccab6b27bbdc61c4` |
| `fam49-veripb-neg-control.log` | One RUP step flipped: rejected, exit 1 | `141b9f8cc757a1eb3a5ca003b122c418244571eb02d141594645fc38694aa634` |
| `lean_kernel_audit.log`, `lean_kernel_audit_results.json` | 24 modules, 0 `sorry`; `leanchecker` + `nanoda` on target closures | — |
| `sandbox-plus2-Solution.log`, `sandbox-r6f-Solution.log` | WSL2 Landlock `Comparator`: PASS | — |

Hashes refer to the redacted public copies. The unredacted originals are preserved byte for byte in the private research archive (frozen revision r15; its file hashes are in `data/r15-manifest.json`).

## 4. How to re-verify T₂ ≤ 49

Requirements: VeriPB 3.0.2, about 27 GB of free disk, and roughly 6–15 minutes on a recent workstation.

```
sha256sum fam49.pbp.gz                     # expect c312d249…
gunzip -k fam49.pbp.gz
sha256sum fam49.pbp                        # expect 14449ae5…
sha256sum certificates/fam49.opb           # expect ac80f285…
veripb certificates/fam49.opb fam49.pbp    # expect "s VERIFIED UNSATISFIABLE", exit 0
python -B verify_all.py                    # (repository root) check 3 regenerates fam49.opb byte for byte
```

**What this proves:** no 2-colored graph on 8 vertices with an accepted matching makes all 49 orderings vanish, provided the OPB encoding is faithful. The encoding was audited in writing, and every local coloring was checked exhaustively.

**Original solver:** RoundingSat with SoPlex 7.1.6 produced the proof in 17,143 s. Regenerating it is not needed and was not repeated.
