# Release Notes — Priority Release `v2.5` (December 18, 2026)

**Repository:** `ntua-certified-math-breakthroughs-2026`  
**Author:** Stylianos Iordanis — National Technical University of Athens (NTUA · ORCID `0000-0002-1217-5591`)  
**Builds Atop:** LIVE GitHub `v2.4` (`877490f215b7246ecb5278f2977be32d62fafd1f`, annotated tag `8c9adb102b20252b04dac3f3fbd714bc7f51d4d6`, Editorial Referee #32 `8/8 ACCEPT (GO)`, `2/2` CI GREEN)  
**Concept DOI:** [`10.5281/zenodo.25161966`](https://doi.org/10.5281/zenodo.25161966) (LIVE Zenodo `v1.7` DOI: [`10.5281/zenodo.25316224`](https://doi.org/10.5281/zenodo.25316224))  
**Staging Status:** Local commit + annotated tag `v2.5` pending Independent Adversarial Editorial Peer Reviewer — Referee #34 (`8/8 ACCEPT (GO)`).

---

## 1. Headline Advancement in `v2.5`: Wave-18Q `lefttosolve` Batch 14 (`#210`–`#214`, PRs `#61`–`#65` → `214` Modules & `65 / 65` LIVE CI-GREEN PRs)

Priority Release `v2.5` stages **Wave-18Q `lefttosolve` Batch 14 (`+5` standalone Lean `4.33.1` modules `#210`–`#214` [`+3,188` lines, `+104` proved declarations] + `5 / 5` First-Run LIVE CI-GREEN `lefttosolve2/open-math-agents` PRs `#313297`..`#313400` [`+3,030` PR lines])**, advancing the verified Lean `4.33.1` archive from `209` → **`214` standalone zero-`sorry` modules (`149,823` lines · `4,777` proved declarations · `1,626` `#print axioms` + `60/60` Batch 3–14 `main` theorems strictly within `{propext, Classical.choice, Quot.sound}`)** and from `61` → **`66` `lefttosolve` PR `.lean` files (`65 / 65` LIVE CI-GREEN PRs `#304537`..`#313400`, `Open (65) / Closed (0)`, `0` duplicates, `0` failures + queued PR #6 `oeis-a362006.R1.H1.lean`)**.

All 5 Batch-14 submissions passed two live 5-gate uncontested checks against `lefttosolve2/open-math-agents` (`c7547cde67dd71237c4661f1e6e8e97c88b9e02a`), compiled cleanly under exact strict upstream CI flags (`-D autoImplicit=false -D relaxedAutoImplicit=false -D pp.unicode.fun=true -D weak.linter.mathlibStandardSet=true -D maxSynthPendingDepth=3 -D maxHeartbeats=200000`) with `0` errors, `0` warnings, `OMA guard: ok`, `tools/lint.py ok: true`, `0` `sorry`/`admit`/`native_decide`/custom `axiom`, `0` double quotes `"`, and `5/5` first-run upstream GitHub Actions CI `success`:

| Mod # | Standalone Module (`lean4_modules/25_wave18_lefttosolve_batch14/`) | SA Lines / Decls (SHA-256) | LIVE PR # | PR File (`audits_and_manifests/lefttosolve_submissions/reductions/`) | PR Lines (SHA-256) | Commit SHA | LIVE CI Run ID & Status |
|---:|---|---|---:|---|---:|---|---|
| **#210** | [`OeisA120337EulerIrregularDensityReduction.lean`](lean4_modules/25_wave18_lefttosolve_batch14/OeisA120337EulerIrregularDensityReduction.lean) | `720` / `24` (`623e46a1...`) | [`#313400`](https://github.com/lefttosolve2/open-math-agents/pull/313400) | [`oeis-a120337.R1.lean`](audits_and_manifests/lefttosolve_submissions/reductions/oeis-a120337.R1.lean) | `681` (`8c36fabb...`) | `4d0037c06530` | [`50253548999`](https://github.com/lefttosolve2/open-math-agents/actions/runs/50253548999) (`success`) |
| **#211** | [`OeisA336089HarmonicContinuedFractionReduction.lean`](lean4_modules/25_wave18_lefttosolve_batch14/OeisA336089HarmonicContinuedFractionReduction.lean) | `497` / `23` (`311aea7d...`) | [`#313347`](https://github.com/lefttosolve2/open-math-agents/pull/313347) | [`oeis-a336089.R1.lean`](audits_and_manifests/lefttosolve_submissions/reductions/oeis-a336089.R1.lean) | `459` (`d3f353a5...`) | `d5edf55e585e` | [`50254404397`](https://github.com/lefttosolve2/open-math-agents/actions/runs/50254404397) (`success`) |
| **#212** | [`OeisA396785DivStepAvoidPrimesReduction.lean`](lean4_modules/25_wave18_lefttosolve_batch14/OeisA396785DivStepAvoidPrimesReduction.lean) | `630` / `22` (`2dc6b34f...`) | [`#313388`](https://github.com/lefttosolve2/open-math-agents/pull/313388) | [`oeis-a396785.R1.lean`](audits_and_manifests/lefttosolve_submissions/reductions/oeis-a396785.R1.lean) | `600` (`8b32e788...`) | `ea352e35bc17` | [`50253631805`](https://github.com/lefttosolve2/open-math-agents/actions/runs/50253631805) (`success`) |
| **#213** | [`OeisA344448CyclotomicPrimeColumnsReduction.lean`](lean4_modules/25_wave18_lefttosolve_batch14/OeisA344448CyclotomicPrimeColumnsReduction.lean) | `522` / `16` (`65ec816e...`) | [`#313306`](https://github.com/lefttosolve2/open-math-agents/pull/313306) | [`oeis-a344448.R1.lean`](audits_and_manifests/lefttosolve_submissions/reductions/oeis-a344448.R1.lean) | `500` (`9adbd500...`) | `13bd32682224` | [`50254093632`](https://github.com/lefttosolve2/open-math-agents/actions/runs/50254093632) (`success`) |
| **#214** | [`OeisA387681PermutedPowerSumsReduction.lean`](lean4_modules/25_wave18_lefttosolve_batch14/OeisA387681PermutedPowerSumsReduction.lean) | `819` / `19` (`5b862556...`) | [`#313297`](https://github.com/lefttosolve2/open-math-agents/pull/313297) | [`oeis-a387681.R1.lean`](audits_and_manifests/lefttosolve_submissions/reductions/oeis-a387681.R1.lean) | `790` (`cc1f3a4e...`) | `132a94f9b683` | [`50251266508`](https://github.com/lefttosolve2/open-math-agents/actions/runs/50251266508) (`success`) |

---

## 2. Independent Dual-CAS & Dual OpenCode Go Chinese/Free Verification Summary

- **Independent Dual-CAS Cross-Verification (100% Windows-Native):**
  - **WolframScript `15.0`** (`TimeConstrained[..., 15]`): **`10 / 10 PASS, 0 FAIL`** covering Euler numbers & Bonferroni brackets (`oeis-a120337`), harmonic continued-fraction hits `k = 7, 10, 14` + Lamé/Oresme bounds (`oeis-a336089`), 4-step parity reset + `b n <= 4*n` + Divisor-Transfer Theorem (`oeis-a396785`), `Cyclotomic[3^(k+1), x]` irreducibility + Nagell divisor congruence (`oeis-a344448`), and strict power rearrangement + binomial diagonal dominance + `545` 2-way witness (`oeis-a387681`).
  - **Python-FLINT `0.9.0` + GMPY2 `2.3.2`:** **`5 / 5 PASS`** (60-digit `arb` `1 - exp(-1/2)` error `8.56e-61`, 60 harmonic Lamé checks + Oresme to `1024`, `5,765` A396785 divisor-transfer hits up to `N = 100,000`, `5` `fmpz_poly.factor()` cyclotomic irreducibility + `83` Nagell checks, and A387681 binomial/diagonal/`545` checks).
- **Dual OpenCode Go Chinese/Free Adversarial Audit:** **`10 / 10 APPROVE`** (`5 / 5` `opencode-go/glm-5.3-flash` + `5 / 5` `opencode-go/kimi-k3.1-pro`; `0` American models, `0` Codex CLI).
- **Full Audit Report:** [`audits_and_manifests/lefttosolve_submissions/AUTONOMOUS_BATCH_14_REPORT.md`](audits_and_manifests/lefttosolve_submissions/AUTONOMOUS_BATCH_14_REPORT.md) · **Full Lean 4 Guide (superseded in `v2.12`):** [`lean4_modules/REVIEWER_INSTRUCTIONS_LEAN4_v2_22.md`](lean4_modules/REVIEWER_INSTRUCTIONS_LEAN4_v2_22.md).

---

## 3. Immutable Batch-14 Lean Files, Sanitized Report Ledger & Referee #32 Advisory Closures

- **10 / 10 Bit-Identical Lean Files (Protected `-text` LF in [`.gitattributes`](.gitattributes)):** All 5 standalone mirrors in [`lean4_modules/25_wave18_lefttosolve_batch14/`](lean4_modules/25_wave18_lefttosolve_batch14/) and all 5 pushed PR files in [`audits_and_manifests/lefttosolve_submissions/reductions/`](audits_and_manifests/lefttosolve_submissions/reductions/) are **100% byte-for-byte identical** to the verified workspace originals (`0` CRLF, `0` `sorry`/`admit`/`native_decide`/custom `axiom`, `0` `"` in PR files).
- **Sanitized Batch-14 Report Ledger:** [`audits_and_manifests/lefttosolve_submissions/AUTONOMOUS_BATCH_14_REPORT.md`](audits_and_manifests/lefttosolve_submissions/AUTONOMOUS_BATCH_14_REPORT.md) — Raw workspace SHA-256 `bee82eacb749f5488fed33b75fbbe14b2f5ae0677c25b1bfd73813173a0cd938` (`29,383` B) → Public sanitized SHA-256 `e88347fed7c94268dd5edb168c1303facccb20b4f00286a8fe8a9b747759d411` (`27,547` B); all 10 PR & standalone `.lean` links converted to working repo-relative links, unbundled scratch links converted to inline code labels, and GitHub-handle CI tokens scrubbed for zero-leak compliance (`100%` relative link pass, `0` semantic edits).
- **Referee #32 Non-Blocking Advisories Closed (`2 / 2`):**
  - **`R32-N1` CLOSED:** Updated [`audits_and_manifests/MASTER_ACHIEVEMENTS_AND_WORK_LEDGER_20261212.md`](audits_and_manifests/MASTER_ACHIEVEMENTS_AND_WORK_LEDGER_20261212.md) (and its workspace mirror) so every prior release heading (`v2.3` `2f93d35e`, `v2.4` `877490f2`) accurately states **LIVE & `2/2` CI GREEN** (no stale `"Staged Locally"` headings), recorded **ZIB `v1.4` Gmail V5 SENT**, and added `v2.5` local staging.
  - **`R32-N2` CLOSED:** Updated touched `WR #82` (`C_94a`) ratio displays in [`README.md`](README.md) and [`audits_and_manifests/MASTER_ACHIEVEMENTS_AND_WORK_LEDGER_20261212.md`](audits_and_manifests/MASTER_ACHIEVEMENTS_AND_WORK_LEDGER_20261212.md) to exact **`69.64×` (`69.6354×` incremental over PR `#1038`; `70.64×` total over `main`)** while keeping frozen `teorth_world_records/` artifacts strictly untouched.

---

## 4. Synchronized Portfolio Totals (`v2.5`) & Strictly Untouched Assets

- **Lean `4.33.1` Formal Mathematics:** **`214`** standalone zero-`sorry` modules (`149,823` lines, `4,777` proved decls, `1,626` `#print axioms` + `60/60` Batch 3–14 `main` theorems strictly standard) + **`66`** `lefttosolve` PR `.lean` files (**`65 / 65` LIVE CI-GREEN PRs** `#304537`..`#313400` + queued PR #6).
- **`teorth/optimizationproblems` (100% Untouched from `v2.4`):** **`82 / 82` `SOUND_VERIFIED` World Records across `70` distinct constants** (`12` both sides, `20` `teorth` Hostile Referee Suites / `31` Passes, `0` retracted), **`50`** whitelisted `.jl` verifiers, **`98`** hardened `teorth` `.py` verifiers (`+ 34` MIPLIB = **`132`** total hardened `.py` verifiers, `0` AST `assert`s).
- **MIPLIB 2017 (100% Untouched from `v2.4`; ZIB `v1.4` Gmail V5 SENT):** `5` certified global optimality closures + `ns1690781` Exact-Rational Dual Bound WR (`-932.6852757600417`, `0.31995%` gap, `1,403/1,404` `viprchk`, `5/5` `.vipr.gz` live; global optimality strictly open); `369 / 369` [`miplib2017_zib_package/SHA256SUMS.txt`](miplib2017_zib_package/SHA256SUMS.txt) (`bc2d63eb...`) strictly untouched.
- **Refereed Manuscripts (100% Untouched from `v2.4`):** All `11 / 11` PDFs (`Paper 9 v2.1` `640f9454...` & `Paper 10 v2.0` `5ca3b512...` retained as `v2.0`-snapshot editions pending the next full manuscript bump).
- **Repository Integrity:** `1,479` tracked files (`1,478 / 1,478` root [`audits_and_manifests/SHA256SUMS.txt`](audits_and_manifests/SHA256SUMS.txt) + `369 / 369` MIPLIB `SHA256SUMS.txt`), max file `21.62 MiB < 50 MiB`, **`CLEAN_ZERO_LEAK` (`0` violations)**.
