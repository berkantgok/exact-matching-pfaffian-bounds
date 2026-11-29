# Novelty Report

**Status:** `candidate-new`, priority uncertain. No human domain expert has reviewed novelty.
**Search completed:** 29 November 2026 (Claude Code novelty-referee subagent, with a separate context from the manuscript editor). It builds on earlier Codex and Gemini novelty audits.
**Scope note:** this report concerns **novelty**, not correctness. Correctness is covered in `VERIFICATION-REPORT.md`.

## Summary verdicts

| Question | Verdict |
|---|---|
| Is there an equivalent definition in the literature? | **pf_ord**: yes, in effect. It is Norine's Pfaffian number pf(K₄ₘ) restricted to orientations induced by vertex orderings, and the manuscript presents it that way. **T_m**: no equivalent found. |
| Is the binomial lower bound T_m ≥ ½·C(4m,2m) known? | Not found, and not implied by known results. Known pf(K₂ₙ) lower bounds (Ω(n log n); about (8/3)^{n/3}) transfer to pf_ord but are exponentially weaker, and they do not transfer to T_m. |
| Is the +2 theorem a direct consequence of a known theorem? | No such theorem found. |
| Have the same or stronger 8-vertex bounds been published? | No published value or bound for T₂, pf_ord(K₈) or pf(K₈) was found. |
| How do the proof methods differ? | The balanced-cut sign-reversing involution, the fiber-sum integrality argument, and certified PB/VeriPB computation were not found in the literature read. The literature uses rank and conformal-subgraph methods (JML26), gadgets (Pant–Singh), the Lovász theta function (BV17), and communication complexity (Vya21). The underlying adjacent-transposition sign flip is classical (Knuth, Fulmek, Norine) and is cited as such. |

**Babenko–Vyalyi 2017 and Vyalyi 2021**, previously PENDING, were read in full (Russian originals, mathnet.ru). They bound the size of sign-classifying labelings, not the number of orientations. They are not equivalent to the manuscript's model and do not imply its bounds.

**Not searched exhaustively:** the literature on hitting sets for polynomial identity testing. The original Galluccio–Loebl and Tesler papers, Norine 2008 and Miranda–Lucchesi 2011 were not accessed in full text.

**"To the best of our knowledge"** is used once in the manuscript. It is tied to this dated search and paired with an explicit disclaimer of priority.

**Editorial decision (manuscript editor):** the referee suggested "4 ≤ pf(K₈) ≤ 16", combining published results. It was **not** adopted, because the source papers were not read in full and no published statement exists.

---

# Referee report (verbatim)

# Independent novelty referee report: binomial lower bound for vertex-ordering Pfaffian tests

Date: 2026-11-29. Scope: a bounded, dated search (see search-log.json) that builds on the Codex audit
(an earlier Codex novelty audit (private lab archive)). This report does not certify correctness or priority.
Its main new contribution is to close the PENDING item: the full texts of Babenko–Vyalyi 2017 and Vyalyi 2021 were read
(Russian originals from mathnet.ru, extracted to text).

## 1. Does an equivalent parameter already exist?
**Verdict: no equivalent was found. pf_ord is a restriction of a known parameter, and T_m appears to be new.**
- Norine's k-Pfaffian / pf(G) (Nor09; JML26 Thm 2; read in JML26 full HTML, Norine via the Codex audit): orientations are arbitrary,
  coefficients are real, and the target is the all-ones vector over M(G). pf_ord(K_4m) is exactly pf(K_4m) restricted to the (4m)!
  transitive-tournament orientations. The real-versus-rational difference is immaterial. So pf_ord is a *restricted variant of a
  known parameter*, not a new concept. It should be presented that way, and the manuscript already does so.
- JML26 (full text): no restriction to transitive or vertex-order orientations. Its tools are the rank/Khatri–Rao bound,
  conformal subgraphs and tight cuts.
- JLM26 symbolic Pfaffian (abstract only; the Codex audit read sections 1.2 and 2): GF(2) labels and pf <= 2^spf. No ordering restriction.
- **Babenko–Vyalyi 2017 (full text read):** The model is the *bipartite/permanent* (determinant) setting. Entries of X are multiplied by
  t^{a_ij} in R[t] or in R[t_1..t_d]/(t_k^2-1). The quantity is the linear classification of even versus odd permutation matrices.
  Results:
  - Over F_2, a lower bound l*(C_n) >= (n/3) log2 3 on the dimension d, proved through the Lovász theta function and the
    independence number of a "difference graph" built from K_{2,3} gadgets. Corollary: d >= 0.19n for symbolic determinants.
  - Over Z, a coefficient-magnitude bound of roughly (3/2)^{n/3}/poly(n).

  There are no Pfaffians of K_n, no vertex orderings, no hitting lists, no exact-matching coefficient and no binomial bound.
  The method (theta function / independence number) differs from the manuscript's.
- **Vyalyi 2021 (full text read):** The model is a symbolic Pfaffian with monomial "generalized signs" in R[t_0..t_{h-1}].
  Its cost is linked to the complexity of the matching-sign function in generalized decision trees (linear over Z, or XOR).
  - Thm 2: D_Z(sign_{K_2n}) and D_xor(sign_{K_2n}) are Omega(n log n), which is tight. The proof uses the XOR communication
    complexity and the bound log2(|M(G)|/D(G)), where D(G) = max over orientations of |Pf|.
  - Thm 3: Omega(n) for cubic graphs.

  There are no vertex-ordering orientations, no universal hitting list and no coefficient extraction. Its bounds measure the
  number/size of sign labels, not a count of orientations, so it is not equivalent to T_m.
- Galluccio–Loebl / Tesler (4^g; via JML26 Thm 1) and Loebl–Masbaum: upper-bound and optimality results for arbitrary orientations
  tied to embeddings. These are not equivalent.
- MVV87, PY82, GKMT17: randomized isolation, problem definition, and the complete/bipartite EM equivalence. None defines an
  input-oblivious list of orderings (abstracts and the Codex audit only).
- Yuster 2020 (abstract): sequence covering arrays on permutations. The combinatorial flavor is similar, but there is no
  Pfaffian sign condition.

**Residual risk.** Equivalent notions could exist under other names, for example hitting sets for Pfaffians/determinants in
polynomial identity testing, or "tournament Pfaffians". That literature was not exhaustively searched.

## 2. Is the binomial lower bound already known or implied?
**Verdict: not found, and not implied by known results.**
- Known lower bounds on unrestricted pf(K_2n):
  - JML26 Cor 14: Omega(n log n).
  - Pant–Singh arXiv:2605.21077v3 Thms 1.3–1.4: ceil((8/3)^{floor(n/3)}).
  - For K_4m (n = 2m) these give about (8/3)^{2m/3}, roughly 1.92^m.
- Since pf <= pf_ord, these transfer to pf_ord, but they are far weaker than C(4m,2m)/2, which is Theta(16^m/sqrt m).
- They do NOT transfer to T_m (only T_m <= pf_ord is available).
- The upper bound pf(K_2n) = 2^{O(n log n)} (JLM26) does not conflict with the result: pf can be far below pf_ord.
- The manuscript's statement that pf and T_m are incomparable (pf(K_4) = 1 < 3 = T_1) is correct.

## 3. Is the +2 theorem a direct consequence of a known theorem?
**Verdict: no.**
- No known theorem found yields it. The JML26 tools (Cor 20 subadditivity-type bound, Khatri–Rao rank bound) and the Pant–Singh
  gadgets give only small bounds for complete graphs over arbitrary orientations.
- The fiber-sum integrality argument depends on the ordering restriction.
- The proof itself was not verified by this referee.

## 4. Eight-vertex case
**Verdict: no published bound on T_2 or pf_ord(K_8) was found.**
- No source states pf(K_8). My own derivation from published theorems (not stated in any source) gives 4 <= pf(K_8) <= 16:
  - Lower bound 4: JML26 Cor 21, since K_{4,4} is a conformal subgraph and pf(K_{4,4}) = 4.
  - Upper bound 16: genus(K_8) = 2 and the 4^g theorem.
  - The Pant–Singh formula gives only 3 here.
- Similarly derived (not stated in any source): pf(K_6) = 4, from genus 1 (<= 4) and the spanning conformal K_{3,3} (>= 4).
- pf(K_4) = 1 (planar).
- Known exact pf values for other graphs: pf(K_{3,3}) = 4 and pf(K_{4,4}) = 4 (JML26), a graph with pf = 6 (Miranda–Lucchesi),
  and pf(K_{3,3} disjoint-union K_{3,3}) = 13 (Pant–Singh 2609.22928).
- Nothing published reaches pf_ord(K_8) >= 37 or 35 <= T_2 <= 49. These are consistent with the known values.

## 5. How the methods differ
- **Balanced-cut sign-reversing involution:** an adjacent same-side transposition kills Pf(B_sigma(S)), so each ordering serves at
  most 2 balanced cuts. This was not found in the literature. The literature instead uses:
  - JML26: rank, Khatri–Rao, conformal subgraphs and tight cuts;
  - Pant–Singh: exponential gadget constructions;
  - Babenko–Vyalyi: Lovász theta function / independence number;
  - Vyalyi: XOR communication complexity and decision trees.
  The ingredient that adjacent transpositions change crossing signs is classical (Knuth 1996, Fulmek 2010, Norine 2008), and the
  manuscript should keep attributing it.
- **Fiber-sum integrality argument:** not seen in the sources read.
- **PB/VeriPB certified UNSAT:** no certified-solver computation of a Pfaffian-number-type quantity was found. The prior
  literature is purely proof-based.

## Sources accessed
- **Full text:**
  - Babenko–Vyalyi 2017 (Russian PDF; Cyrillic extraction partial, formulas and structure readable)
  - Vyalyi 2021 (Russian PDF; UTF-8 extraction readable)
  - JML26 arXiv HTML v1 (via a fetch summarizer, not line-by-line)
- **Abstract or metadata only:**
  - JLM26 (2611.00468)
  - Pant–Singh 2605.21077, 2609.22928, 2610.29817 (the Codex audit read the v3 theorem statements and the 2609.22928 introduction)
  - Yuster, Du, Sato–Yamaguchi, Sebő, ESW22, JSY23, Fulmek, Loebl–Masbaum, Knuth (arXiv metadata)
  - Norine 2009 (introduction read by the Codex audit), GKMT17 (author PDF abstract and introduction, per the Codex audit)
- **Not accessed:**
  - Galluccio–Loebl and Tesler original papers
  - Norine 2008
  - Miranda–Lucchesi 2011
  - Costa Moço–Miranda–Nunes da Silva
  - Abbe–Alon–Bandeira
  - publisher pages for MVV87, PY82, Lov87, Edm65, Thr42, ABCLLS13
  - polynomial-identity-testing hitting-set literature

## Bibliography verification table
| Key | Status |
|---|---|
| BV17 | Verified (mathnet). The English version has pp. 362–371 and is correct as cited. Suggest adding DOI 10.1134/S0965542517020038. |
| Vya21 | Verified: PIT 57(2) 143–160, DOI correct. |
| JML26 | Title, authors, arXiv id verified; LIPIcs 376 WG 2026 art. 28 per the Codex audit (Dagstuhl record). The page range was not checked. |
| JLM26 | Verified. Note that the arXiv title spells "Gallucio"; the manuscript's "Galluccio" is the correct name spelling, which is acceptable. |
| PS26exp / PS26odd / PS26rec | Verified (ids, titles, authors Priyanshu Pant, Ranveer Singh). |
| Du26, SY25, Seb26, ESW22, JSY23 (arXiv id), Ful10 (arXiv id), LM11 (arXiv id) | Verified: arXiv ids, titles, authors. |
| Yus20, Knu96 | Verified, including journal_ref. |
| Nor08, Nor09, ML11, MVV87, PY82, Lov87, Edm65, Thr42, GKMT17, ABCLLS13; journal data of Ful10, LM11, JSY23 | Not verified online in this pass. They agree with standard citations as far as the referee knows (unverified). |
No wrong reference was detected.

## Is "to the best of our knowledge" supportable?
Yes, but only if it is tied to the documented, dated search scope and paired with an explicit disclaimer of priority.

## Recommended manuscript wording
"The Pfaffian number pf(G) of Norine [Nor09] allows arbitrary orientations; pf_ord(K_{4m}) is its restriction to the (4m)!
orientations induced by vertex orderings, so pf(K_{4m}) <= pf_ord(K_{4m}), and known lower bounds on pf(K_{2n})
(Omega(n log n) [JML26]; of order (8/3)^{n/3} [PS26exp]) transfer to pf_ord but are much weaker than ours; they do not
transfer to T_m. Lower bounds for generalized Kasteleyn and symbolic Pfaffian methods [BV17, Vya21] concern the size of
sign-classifying labelings rather than the number of orientations, and do not address input-oblivious ordering lists.
In a literature search documented in our supplementary search log (completed 29 November 2026), we did not find the parameter
T_m, the bound T_m >= C(4m,2m)/2, the bound pf_ord(K_{4m}) >= C(4m,2m)/2 + 2, or the eight-vertex bounds; to the best of our
knowledge these results are new, but we claim no priority beyond this documented search."


## Search log

```json
{"date":"2026-11-29","reviewer":"Claude (independent novelty referee subagent)","note":"Builds on an earlier Codex search log (private lab archive) (not repeated). Only mathematical terms were searched.",
"entries":[
{"type":"fetch","url":"https://www.mathnet.ru/eng/zvmmf10527","access":"abstract+metadata"},
{"type":"fetch","url":"https://www.mathnet.ru/php/getFT.phtml?jrnid=zvmmf&paperid=10527&what=fullt&option_lang=eng","access":"full text PDF (Russian); text-extracted, Cyrillic partly lost but formulas, theorem structure, gadgets and bounds readable"},
{"type":"fetch","url":"https://www.mathnet.ru/php/archive.phtml?jrnid=ppi&option_lang=eng&paperid=2341&wshow=paper","access":"abstract+metadata"},
{"type":"fetch","url":"https://www.mathnet.ru/php/getFT.phtml?jrnid=ppi&paperid=2341&what=fullt&option_lang=eng","access":"full text PDF (Russian), text-extracted with UTF-8; key statements (Thm 2, Thm 3, Lemmas 1,2,5,6) read"},
{"type":"fetch","url":"https://arxiv.org/abs/2611.00468","access":"abstract"},
{"type":"fetch","url":"https://arxiv.org/abs/2603.00334","access":"abstract"},
{"type":"fetch","url":"https://arxiv.org/html/2603.00334v1","access":"full text (HTML), summarized via fetch tool"},
{"type":"search","query":"Pfaffian number of K_8 complete graph \"k-Pfaffian\" exact value","access":"results list; no source states pf(K_8)"},
{"type":"fetch","url":"https://export.arxiv.org/api/query?id_list=2508.04081,2602.03966,2207.09797,2604.01571,2002.08914,0906.4236,0908.2925,2211.09106,2605.21077,2609.22928,2610.29817,math/9503234","access":"arXiv metadata for 12 ids"}
]}

```
