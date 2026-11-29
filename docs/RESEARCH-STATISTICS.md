# Research Statistics (measured only)

The paths in the "Source" columns refer to logs in the private research archive. They are listed for provenance; they are not included in this repository.

Every number below has a source in the project logs. A number that was not measured is marked **not measured**, not estimated.

## Timeline

| Item | Value | Source |
|---|---|---|
| Earliest DISC-005-U artifact | 2026-11-26 20:59 UTC | `r15/.../verification/metrics.json` |
| Frozen r15 | 2026-11-29 | `results/DISC-005-U/r15/manifest.json` |
| Wall-clock span, first artifact → r15 | 61.19 h | metrics.json |
| Of which, the multi-provider V6.1 phase | 39.91 h | metrics.json |

These are calendar spans, not hours of active computation or human work.

## AI systems and checkpoints

| Provider (tool) | Models recorded | Published checkpoints before r15 |
|---|---|---|
| Anthropic Claude Code | claude-opus-5-5 | 24 |
| OpenAI Codex | gpt-6.2-sol, gpt-6 | 3 |
| Google (Antigravity / Gemini) | Gemini 4 Carbon | 3 |

Further checkpoints were added after r15 (Codex publication work; this Claude session).

## Logged solver and checker time

| Job | Seconds | Source |
|---|---|---|
| CEGIS SAT master (CaDiCaL), all rounds | 6,024.3 | 16 `run.jsonl` logs (hashes in `metrics-audit.json`) |
| CEGIS CP-SAT separator, all rounds | 39,448.5 | same |
| fam49 RoundingSat+SoPlex proof generation | 17,143 | `r12-upper/fam49/RESULT.md` |
| fam49 VeriPB check #1 | 360.7 | `fam49.veripb.out` |
| fam49 VeriPB check #2 | 781.1 | `codex-audit/fam49-replay.log` |
| fam48 screening (RoundingSat, reported CPU) | 64,316.0 | `fam48/*.rs.out` (10 logs) |
| Final finite replay (`verify_all.py`) | 1.7 | this session |

The r15 metrics file gives a "primary logged compute" subtotal of 110,868 s (30.8 h) for selected jobs. An earlier STATUS entry gives 108,210 s. The Codex metrics audit found both subtotals incomplete: the fam48 logs contain more measured solve time. **Total CPU hours across all research: not measured.**

## Results counts

| Item | Value |
|---|---|
| Lean modules | 24 (0 `sorry`/`admit`) |
| T₂ interval | [35, 49] |
| Validated witness-support records | 732 (714 distinct labelled; 78 S₈-orbits; 998,550 labelled supports in their union) |
| fam49 OPB model | 476 variables, 1,549 constraints |
| fam49 raw proof | 26,709,742,812 bytes |
| fam49 compressed proof | 8,648,819,049 bytes |

## Tokens and cost

| Item | Value |
|---|---|
| Tokens (any provider) | **not measured**; the harnesses did not export them |
| External per-token paid API calls | none recorded |
| Subscription costs | **not measured**; the work ran on fixed-rate personal subscriptions |
| Cloud compute | none (local Windows + WSL2 workstation) |
