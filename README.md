# Exact Matching — Pfaffian Bounds

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24652630.svg)](https://doi.org/10.5281/zenodo.24652630)

Formal proofs and computational bounds for input-oblivious Pfaffian tests for Exact Matching.

**Main results.** For deterministic tests that fix a list of vertex orderings in advance and check one Pfaffian coefficient per ordering:
- **Lower bound:** any list that is correct on all 4m-vertex instances needs at least ½ · C(4m, 2m) = Θ(2ⁿ/√n) orderings, so at least 3ᵐ. This is formalized in Lean 4.
- **Upper bound:** every yes-instance is detected by some ordering. A universal list of size pf_ord(K₄ₘ) ≤ (4m−1)!! therefore exists.
- **Threshold refinement:** for m ≥ 2, exact representation needs pf_ord(K₄ₘ) ≥ ½ · C(4m, 2m) + 2. This is formalized in Lean 4.
- **Eight vertices:** 35 ≤ T₂ ≤ 49. The upper bound is backed by a pseudo-Boolean unsatisfiability proof checked twice with VeriPB 3.0.2. The exact value of T₂ is open.

> **A Binomial Lower Bound for Input-Oblivious Vertex-Ordering Pfaffian Tests for Exact Matching**
> Ali Berkant Gök, Independent Researcher, Türkiye (2026). Preprint, not peer reviewed.
> [`papers/binomial-lower-bound-pfaffian-tests.pdf`](papers/binomial-lower-bound-pfaffian-tests.pdf) (15 pages)
> Zenodo: [doi:10.5281/zenodo.24652630](https://doi.org/10.5281/zenodo.24652630) (paper, full VeriPB proof certificate and reproducibility package)

This repository contains the paper source, the Lean 4 formalization, the finite certificates, and the scripts needed to re-check the results. The research was carried out with substantial assistance from AI systems; see [How the work was done](#how-the-work-was-done).

## The problem

In *Exact Matching*, the input is a graph with red and blue edges, and the question is whether it has a perfect matching with exactly a prescribed number of red edges. Exact Matching is in randomized polynomial time (Mulmuley–Vazirani–Vazirani). Whether it has a deterministic polynomial-time algorithm on general graphs is open.

This paper studies one restricted family of deterministic algebraic tests:
- Before seeing the input, fix a list of vertex orderings.
- Each ordering defines a skew-symmetric matrix over ℤ[X] (blue edges 1, red edges X).
- The test accepts if, for at least one ordering, the coefficient of Xᵐ in its Pfaffian is nonzero.

On 4m labelled vertices with red target m, **Tₘ** is the minimum length of a list that accepts every yes-instance.

## Results

| Result | Statement | Verification |
|---|---|---|
| Binomial lower bound | **Tₘ ≥ ½ · C(4m, 2m)**, hence Tₘ ≥ 3ᵐ | Lean 4 + Mathlib, kernel-checked |
| Upper bound | Every yes-instance is hit by some ordering; Tₘ ≤ pf_ord(K₄ₘ) ≤ (4m−1)!! | Partly Lean; partly a written proof |
| Order-restricted Pfaffian +2 theorem | For m ≥ 2: **pf_ord(K₄ₘ) ≥ ½ · C(4m, 2m) + 2** | Lean 4 + Mathlib, kernel-checked |
| Eight vertices | **35 ≤ T₂ ≤ 49** (also T₁ = 3) | Lower bound: the general theorem. Upper bound: exact pseudo-Boolean model and a 26.7 GB proof certificate checked twice with VeriPB 3.0.2 |

pf_ord(K₄ₘ) is Norine's Pfaffian number restricted to orientations induced by vertex orderings. The +2 theorem is a statement about pf_ord, not a stronger lower bound on Tₘ.

The paper also proves several supporting results: a sign factorization for matching-sign matrices, an edge-parity criterion, a star-gauge 2-adic expansion, and a four-inequality bijective pseudo-Boolean encoding of matching acceptance.

**Limitations**

- The exact value of T₂ is **open**. The search for it is paused.
- The results concern this restricted class of tests only. They say nothing about the deterministic complexity of Exact Matching itself.
- The work has **not been peer reviewed**. The AI cross-checks described below are not peer review.
- Novelty was assessed by a documented literature search ([`docs/NOVELTY-REPORT.md`](docs/NOVELTY-REPORT.md)), but priority is not guaranteed.

## How the work was done

The research ran in a human-directed laboratory workflow, with AI systems used as tools: **OpenAI Codex, Anthropic Claude Code and Google Gemini**. The lab's configuration defines **40 specialist agent roles** and **47 research skills**. Those definitions are not part of this repository.

| Measured item | Value |
|---|---|
| Calendar span, first artifact to final revision | 61.19 h |
| Lean 4 modules | 24 (no `sorry`, `admit` or custom axioms) |
| Validated witness-support records | 732 |
| Distinct labelled supports among them | 714 |
| Distinct S₈ symmetry orbits | 78 |
| VeriPB proof certificate for T₂ ≤ 49 | 26.7 GB (26,709,742,812 bytes) |
| Paper | 15 pages, English |

Tokens and monetary cost were not measured. Details and sources are in [`docs/RESEARCH-STATISTICS.md`](docs/RESEARCH-STATISTICS.md).

The AI systems are not authors. They produced substantial parts of the proofs, code, formalization and text. The author directed the work and takes responsibility for the content, but did not re-derive every proof by hand. The correctness evidence is the machine checking described in [`docs/VERIFICATION-REPORT.md`](docs/VERIFICATION-REPORT.md).

## Reproducing

Quick check: Python 3.10+, standard library only, a few seconds.

```bash
python -B verify_all.py      # 8 finite checks, including certificates and the OPB model
python -B verify_pool.py     # colored-graph realizations of all 732 witness supports
```

[`REPRODUCE.md`](REPRODUCE.md) covers the Lean build, the independent cross-check, and how to verify the large VeriPB proof. The proof itself (17 parts, 8.65 GB) is archived on Zenodo: https://doi.org/10.5281/zenodo.24652630.

## Repository layout

```
papers/          paper (PDF) and LaTeX source
lean/            24 Lean 4 modules, toolchain and lake manifest
certificates/    orderings, weight certificates, OPB model, variable map, witness supports
verification/    replay tools and verification logs (VeriPB, Lean kernel, sandbox)
data/            orbit recount, hash manifest of the frozen research revision
docs/            verification, novelty, certificate and statistics reports
verify_all.py    main finite verifier (must sit next to certificates/ and lean/)
verify_pool.py   witness realization verifier
```

## Citation

See [`CITATION.cff`](CITATION.cff).

> Ali Berkant Gök (2026). *A Binomial Lower Bound for Input-Oblivious Vertex-Ordering Pfaffian Tests for Exact Matching*. Preprint, Zenodo. https://doi.org/10.5281/zenodo.24652630

No arXiv identifier exists yet.

## License

| Component | License |
|---|---|
| Original code (`*.py`, `lean/*.lean`, `verification/tools/`) | MIT ([`LICENSE`](LICENSE)) |
| Paper | CC BY 4.0 |
| Original data and certificates | CC BY 4.0 ([`LICENSE-DATA.md`](LICENSE-DATA.md)) |

Third-party tools (Lean, Mathlib, VeriPB, RoundingSat, SoPlex and others) keep their own licenses and are not redistributed here. See [`LICENSING.md`](LICENSING.md).
