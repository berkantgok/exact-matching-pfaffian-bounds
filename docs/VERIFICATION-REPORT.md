# Verification Report

**Manuscript:** *A Binomial Lower Bound for Input-Oblivious Vertex-Ordering Pfaffian Tests for Exact Matching*. Author: Ali Berkant Gök.
**Base research revision:** frozen `r15` (manifest SHA-256 `aa6677629aa82aea957c0c8e5455c055a630e71ea359b41d7a8f62ad00d1dd19`, 54/54 files re-hashed and matching on 29 Nov 2026).
**Date:** 29 November 2026.

This report separates three things: what was **machine-checked**, what rests on **written proofs audited by AI models**, and what has **not** been done. No human has refereed these proofs, and the author did not re-derive them line by line.

## 1. Results and their verification tier

| Result | Statement | Tier | Evidence |
|---|---|---|---|
| Binomial lower bound | Every universal list of k orderings on 4m vertices satisfies C(4m,2m) ≤ 2k, so T_m ≥ ½·C(4m,2m) and T_m ≥ 3^m | Lean 4.29.1 + Mathlib, 0 `sorry`; kernel re-check in `leanchecker` and `nanoda`; WSL2 `Comparator` | `verification/logs/lean_kernel_audit*`, `verification/logs/sandbox-*-Solution.log` |
| Universal existence | Every yes-instance is hit by some vertex ordering | Same as above | Same |
| +2 theorem | For m ≥ 2, pf_ord(K₄ₘ) ≥ ½·C(4m,2m) + 2 | Same as above | Same |
| Rank upper bound | T_m ≤ pf_ord(K₄ₘ) ≤ (4m−1)!! | Sign-row ⇒ universal step in Lean; the (4m−1)!! bound is a written proof | Cross-model audit |
| T₁ = pf_ord(K₄) = 3 | — | Exact arithmetic replay | `verify_all.py` check 1 |
| T₂ ≤ 53 | Positive integer weights; holds for every nonempty matching subset | Exact integer certificate, recomputed independently by permutation inversions | `verify_all.py` check 2; `verification/tools/check.py` |
| **T₂ ≤ 49** | Graph-realizable universality of a 49-order family | Exact OPB model + 26.7 GB cutting-planes proof, checked twice by VeriPB 3.0.2 (`s VERIFIED UNSATISFIABLE`, 360.7 s and 781.1 s); a corrupted proof was rejected (exit 1) | `CERTIFICATE-MANIFEST.md` |
| T₂ ≥ 35 | Binomial lower bound at m = 2 | Lean (general theorem) | — |
| Sign factorization, rank, edge-parity criterion | General written proofs + K₆/K₈ scripts | Cross-model audit | `verify_all.py` check 5 |
| Star-gauge 2-adic expansion; ≥13 syzygies on 35-order K₈ candidates | Written proof + finite checks | Cross-model audit; separate exact finite SNF computation | `verify_all.py` check 6 |
| Four-inequality bijective PB encoding | Written all-m proof; finite truth-table check | Cross-model audit; 29,520-row replay, plus 24,496 (R,B) count pairs for m ≤ 32 | `verify_all.py` check 7 |

**Lean scope.** All 24 modules are free of `sorry`, `admit` and custom axioms, and `#print axioms` lists only `propext`, `Classical.choice` and `Quot.sound`. The archived kernel replay rebuilt 4 modules, reused 20 unchanged compiled modules, and checked 3 target-module closures in `leanchecker` and `nanoda`. It was **not** a fresh compile of all 24 modules in a single run. The 49-family universality and the newer algebraic theorems are **not** formalized in Lean.

**Trust boundary for T₂ ≤ 49.** This result depends on (i) the correctness of the OPB encoding, which was audited in writing and parsed and exhausted independently on all 81 local colorings, and (ii) the soundness of VeriPB 3.0.2. Lean does not prove it.

## 2. Final replay in this session (29 Nov 2026, Claude Code)

| Check | Result |
|---|---|
| r15 manifest: 54 files re-hashed | all match |
| `verify_all.py` (small finite checks) | 8/8 PASS, 1.70 s |
| `verify_pool.py` (colored-graph realizations of all 732 supports) | PASS, exit 0 |
| S₈-orbit recount of the 732 supports (`verification/tools/orbit_audit.py`, 26 s) | see §3 |

No Lean build, VeriPB replay, or solver run was performed in this session.

## 3. Correction: the 732 witness supports

Earlier texts called the pool "732 orbit-canonical witness supports / orbit representatives". **That label is wrong.** A recount in this session found:

- 732 support **records**, all validated as graph-realizable and all with circular hit count ≥ 72;
- **714** distinct labelled supports (18 records are exact duplicates);
- **78** distinct S₈-orbits;
- **998,550** = the number of labelled supports in the union of those 78 orbits. The number is correct; only its description was wrong.

The manuscript now says "732 validated graph-realizable witness supports" and gives these numbers. It makes no claim of uniqueness or complete orbit coverage. The recount was done by a single agent (Claude). It used a straightforward S₈ canonicalization and reproduced the previously recorded 998,550 exactly.

## 4. Reviews performed (all by AI systems)

| Review | Reviewer | Decision |
|---|---|---|
| r15 full mathematical audit | OpenAI Codex (proof referee and counterexample roles in **one** agent) | APPROVE_WITH_CHANGES (5 wording findings, F-MATH-01…05) |
| Publication derivative `6e611e68…` | Same Codex agent | APPROVE (findings resolved) |
| Lean evidence | Codex `lean_verifier` | APPROVE (historical evidence; narrowed replay wording) |
| Reproducibility | Codex `reproducibility_engineer` | APPROVE_WITH_CHANGES |
| Pool realizability replay | Codex | APPROVE |
| Earlier rounds (r13/r14) | Gemini isolated referees; Claude same-family reviews | recorded in the project history |

The changes after `6e611e68…` (Claude, this session) are editorial only: author line, the 732-wording correction, the AI-use statement, and novelty wording. They are logged in the private research archive. No mathematical statement or proof was changed. **These edits have not been re-reviewed by a model other than Claude.**

## 5. Not done

- Human peer review.
- A fresh full Lean/Mathlib build of all 24 modules in one run.
- A third full VeriPB replay of the 26.7 GB proof.
- Determination of the exact value of T₂ (open in [35, 49]; the search is paused).
- Any result about general deterministic Exact Matching.
