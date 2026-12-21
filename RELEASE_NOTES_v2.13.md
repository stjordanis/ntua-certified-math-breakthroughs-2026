# Release Notes — Priority Release `v2.13` (December 21, 2026)

**Repository:** `ntua-certified-math-breakthroughs-2026`  
**Author:** Stylianos Iordanis — National Technical University of Athens (NTUA · [`stjordanis@mail.ntua.gr`](mailto:stjordanis@mail.ntua.gr) · ORCID `0000-0002-1217-5591`)  
**Builds Atop:** LIVE GitHub `v2.12` (`3b8560bf7002e4f0532e3119ed9e95f3d8d8f683`, annotated tag `7c38b8b86bd18dca00168befff4572d41edb158e`, Editorial Referee #42 `8/8 ACCEPT (GO)`, CI Run [`50357023908`](https://github.com/stjordanis/ntua-certified-math-breakthroughs-2026/actions/runs/50357023908) `completed/success`)  
**Concept DOI:** [`10.5281/zenodo.25161966`](https://doi.org/10.5281/zenodo.25161966) (LIVE Zenodo `v1.7` DOI: [`10.5281/zenodo.25316224`](https://doi.org/10.5281/zenodo.25316224))  
**Release Status:** **LIVE GitHub `v2.13`** (`5050fb3c847795d0c41cfc21397ebf913421994b`, annotated tag `b599f5bcf3b7eb80705704a8f73f258fa65fe35a`, Independent Adversarial Editorial Peer Reviewer — Referee #43 **`8/8 ACCEPT (GO)`**, live GitHub Actions CI Run [`50730332893`](https://github.com/stjordanis/ntua-certified-math-breakthroughs-2026/actions/runs/50730332893) `completed/success`). *(Superseded by `v2.14`.)*

---

## 1. Hunter Nu Pass-2 (`WR #87`–`#90` → `90 / 90` Dual-Certified `teorth` WRs Across `78` Constants)

Priority Release `v2.13` bundles all `15 / 15` bit-identical Referee #40 Pass-2 deliverables under [`teorth_world_records/wave18_hunter_nu_pass2_wrs87_90/`](teorth_world_records/wave18_hunter_nu_pass2_wrs87_90/) (`manifest.json` SHA-256 `ded1490672177bdabacf04d6eb323fa0292448eb3b3e08702ce3dd3de6ca5cca`), advancing the verified archive from `86 / 86` across `74` constants to **`90 / 90` `SOUND_VERIFIED` `teorth/optimizationproblems` World Records across `78` distinct constants (`12` held on BOTH sides, `0` retracted across `22` `teorth` Hostile Referee Suites / `36` Passes; `23` total Suites / `37` Passes including MIPLIB Referee #26)**.

**Honest Live Timestamping (`2026-12-21` vs `teorth/optimizationproblems` `main` `17acb035c4fe21598e2c83649810c93ddb005643`):**
- **`WR #87` (`C_36a` $\Delta_4 \le 126626373/200000000 = 0.633131865$, 100% Unconditional Tier 1): STILL STRICTLY AHEAD OF LIVE `main` `17acb035` (`0.633156740353*`, `0` open PRs)** by `-24875353/10^{12}` (`-0.000024875353`)!
- **`WR #88` (`C_95a`), `WR #89` (`C_22b`), `WR #90` (`C_90a`):** Mathematically valid, machine-checked Dec-18 WRs (strictly beating Dec-18 `main` `49382f8b` and all `101` open PRs on Dec 18) with Pass-2 hardened verifiers cleared `SOUND_VERIFIED`, honestly flagged as superseded on Dec 20 (`17acb035`).

| WR | Constant | Certified Bound (Scope) | Live `17acb035` Status (`2026-12-21`) | Built-In NCs | 3-Way Stdout SHA-256 |
|---|---|---|---|---:|---|
| **#87** | **$C_{36a}$** ($\Delta_4$ Sphere Packing) | `126626373/200000000` (`0.633131865`, `unconditional: true`) | **STILL LIVE WR** (`< 0.633156740353`, `0` open PRs) | `23 / 23` | `c1d8c0cb50a65bec6abc7e64da3a4c8f242b955e73c4ad9291b3ba2c6ae7afea` |
| **#88** | **$C_{95a}$** (Ring Loading) | `24855/19964` (`Q = 4991/100`, `unconditional: false`, Apache-2.0+MIT) | Valid Dec-18 WR (`< 24895/19996`), superseded Dec 20 | `26 / 26` | `5c0bb9b583371e61b5a21c4ce8302d9f910f47c2101448e8d2fa54033e102ca5` |
| **#89** | **$C_{22b}$** (Tight Alternating Knot) | `35327/5000` (`7.0654`, `unconditional: true`) | Valid Dec-18 WR (`< 7.06712445`), superseded Dec 20 | `24 / 24` | `4c6e2f1540b36c5356a7592addfaa26d7b592ecc514f941e2c57e867ea68225c` |
| **#90** | **$C_{90a}$** (Erdős Covering) | `<= 13080` (`unconditional: false`, MIT+Apache-2.0) | Valid Dec-18 WR (`< 13098`, `< PR #1143`), superseded Dec 20 | `24 / 24` | `f63b83bc098a8866311f7f31e37c70eff5e7c69718129eba54acf6d38269634b` |

- **Independent Hostile Soundness Referee #40 Pass 2:** `4 / 4 SOUND_VERIFIED`, `6/6` Pass-1 defects (`R40-B1`–`R40-B6`) closed, `80/80` NIST FIPS 180-4 SHA-256 vectors, `194/194` built-in NCs, `158/158` hostile PoC & deep-JSON regressions REJECTED (`rc = 1`, `0 B` stderr), `4/4` 3-way cross-OS bit-identical, peak WSL RSS `813.5 MiB <= 2,048 MiB`. Sanitized verdict: [`teorth_world_records/wave18_hunter_nu_pass2_wrs87_90/REFEREE40_PASS2_VERDICT.md`](teorth_world_records/wave18_hunter_nu_pass2_wrs87_90/REFEREE40_PASS2_VERDICT.md) (also mirrored in [`audits_and_manifests/referee_40_hunter_nu/REFEREE40_PASS2_VERDICT.md`](audits_and_manifests/referee_40_hunter_nu/REFEREE40_PASS2_VERDICT.md)).
- **Verifier Counts Updated:** `106` hardened `teorth` Python `-O` verifiers in [`teorth_world_records/00_hardened_verifiers_v2_17_python_O_ready/`](teorth_world_records/00_hardened_verifiers_v2_17_python_O_ready/) *(upgraded to `109` in `v2.15`)* (`+ 34` MIPLIB = **`140`** total at `v2.13`, `0` AST `assert`s) + **`58`** whitelisted `.jl` verifiers. Full `teorth` guide *(upgraded to `93/93` in `v2.15`)*: [`teorth_world_records/REVIEWER_INSTRUCTIONS_TEORTH_100_WORLD_RECORDS_v2_17.md`](teorth_world_records/REVIEWER_INSTRUCTIONS_TEORTH_100_WORLD_RECORDS_v2_17.md).

---

## 2. Tier-1 Breakthrough Closures (`3` Modules `#250`–`#252`) + Batch 21 (`5` Modules `#245`–`#249`) → `252` Lean `4.33.1` Modules & `100` LIVE CI-GREEN `lefttosolve` PRs (`88` MERGED)

Priority Release `v2.13` adds **`+8` standalone zero-`sorry` Lean `4.33.1` modules (`+7,579` lines, `+197` proved declarations)** and **`+6` `lefttosolve` PR `.lean` files (`+6,415` lines, `342,233` B)**, advancing the formal archive to **`252` standalone modules (`171,260` lines · `5,589` proved declarations)** and **`102` PR `.lean` files (`101` live submitted PRs `#304537`..`#329437` [`88` MERGED into upstream `main`, `13` Open, `0` Rejected; `100` LIVE CI-GREEN + `#329433` locally verified awaiting upstream rerun] + queued PR #6)**:

| Mod # | Standalone Module | SA Lines / Decls (SHA-256) | LIVE PR # | PR File (`audits_and_manifests/lefttosolve_submissions/`) | PR Lines (SHA-256) | Live CI Run & Verified Status (`2026-12-21`) |
|---:|---|---|---:|---|---:|---|
| **#245** | [`32_wave18_lefttosolve_batch21/Mo67057UniformThueEquationsReduction.lean`](lean4_modules/32_wave18_lefttosolve_batch21/Mo67057UniformThueEquationsReduction.lean) | `361` / `11` (`6c6f4f60...`) | [`#329428`](https://github.com/lefttosolve2/open-math-agents/pull/329428) | [`reductions/mo-67057.R1.lean`](audits_and_manifests/lefttosolve_submissions/reductions/mo-67057.R1.lean) | `329` (`db7c7993...`) | [`50691601913`](https://github.com/lefttosolve2/open-math-agents/actions/runs/50691601913) (`completed/success`, `4m 17s`) |
| **#246** | [`32_wave18_lefttosolve_batch21/Mo271702SecondStagePrimeGapDensityReduction.lean`](lean4_modules/32_wave18_lefttosolve_batch21/Mo271702SecondStagePrimeGapDensityReduction.lean) | `460` / `13` (`f7de6269...`) | [`#329429`](https://github.com/lefttosolve2/open-math-agents/pull/329429) | [`reductions/mo-271702.R1.lean`](audits_and_manifests/lefttosolve_submissions/reductions/mo-271702.R1.lean) | `426` (`16c2b8d7...`) | [`50691936213`](https://github.com/lefttosolve2/open-math-agents/actions/runs/50691936213) (`completed/success`, `2m 13s`) |
| **#247** | [`32_wave18_lefttosolve_batch21/OeisA216063AdjacentDigitFreePowersReduction.lean`](lean4_modules/32_wave18_lefttosolve_batch21/OeisA216063AdjacentDigitFreePowersReduction.lean) | `343` / `8` (`d49e27e1...`) | [`#329430`](https://github.com/lefttosolve2/open-math-agents/pull/329430) | [`reductions/oeis-a216063.R1.lean`](audits_and_manifests/lefttosolve_submissions/reductions/oeis-a216063.R1.lean) | `312` (`cb18c792...`) | [`50691591845`](https://github.com/lefttosolve2/open-math-agents/actions/runs/50691591845) (`completed/success`, `5m 35s`) |
| **#248** | [`32_wave18_lefttosolve_batch21/OeisA329415LexSevenWindowPrimeSumsReduction.lean`](lean4_modules/32_wave18_lefttosolve_batch21/OeisA329415LexSevenWindowPrimeSumsReduction.lean) | `513` / `10` (`38e7e57f...`) | [`#329431`](https://github.com/lefttosolve2/open-math-agents/pull/329431) | [`reductions/oeis-a329415.R1.lean`](audits_and_manifests/lefttosolve_submissions/reductions/oeis-a329415.R1.lean) | `469` (`06627ac0...`) | [`50691795367`](https://github.com/lefttosolve2/open-math-agents/actions/runs/50691795367) (`completed/success`, `3m 23s`) |
| **#249** | [`32_wave18_lefttosolve_batch21/OeisA217016SmoothGapGoldbachBroadhurstReduction.lean`](lean4_modules/32_wave18_lefttosolve_batch21/OeisA217016SmoothGapGoldbachBroadhurstReduction.lean) | `507` / `12` (`ae186aed...`) | [`#329433`](https://github.com/lefttosolve2/open-math-agents/pull/329433) | [`reductions/oeis-a217016.R1.lean`](audits_and_manifests/lefttosolve_submissions/reductions/oeis-a217016.R1.lean) | `465` (`5ac5a3b7...`) | [`50691630816`](https://github.com/lefttosolve2/open-math-agents/actions/runs/50691630816) (`startup_failure` on GH Actions infra; locally Lean `4.33.1` + `#oma_guard` + `lint.py` PASS) |
| **#250** | [`33_wave18_tier1_closer/Mo389948AbelianPushforward.lean`](lean4_modules/33_wave18_tier1_closer/Mo389948AbelianPushforward.lean) | `4,459` / `91` (`e88d85fd...`) | [`#329437`](https://github.com/lefttosolve2/open-math-agents/pull/329437) | [`proofs/mo-389948.lean`](audits_and_manifests/lefttosolve_submissions/proofs/mo-389948.lean) | `4,414` (`ddab11c1...`) | [`50725437832`](https://github.com/lefttosolve2/open-math-agents/actions/runs/50725437832) (`completed/success`, `3m 48s`, `"verdict": "accepted"`, `"OMA guard: ok"`, `[propext, Classical.choice, Quot.sound]`) |
| **#251** | [`33_wave18_tier1_closer/HesseGroupLawKernelCore.lean`](lean4_modules/33_wave18_tier1_closer/HesseGroupLawKernelCore.lean) | `260` / `12` (`4319b2d2...`) | *(Dual-kernel core)* | — | — | Lean `4.33.1` PASS + Rust `nanoda_bin v0.4.33` PASS (`2,482` decls, `98.4 MB` RSS) |
| **#252** | [`33_wave18_tier1_closer/TeorthC103aHeilbronnWR.lean`](lean4_modules/33_wave18_tier1_closer/TeorthC103aHeilbronnWR.lean) | `676` / `40` (`8929a599...`) | *(Pure-kernel WR)* | — | — | Lean `4.33.1` PASS + Rust `nanoda_bin v0.4.33` PASS (`1,946` decls, `29.5 MB` RSS, $C_{103a} \ge 1/5558$) |

All `6 / 6` live PR files match their live GitHub PR blobs byte-for-byte (`6 / 6` SHA-256 verified), have `0` `sorry`/`admit`/`native_decide`/custom `axiom`, `0` `"`, `0` `set_option maxHeartbeats`, and `max_col <= 100`. Full `252`-module guide *(updated in `v2.15`)*: [`lean4_modules/REVIEWER_INSTRUCTIONS_LEAN4_v2_17.md`](lean4_modules/REVIEWER_INSTRUCTIONS_LEAN4_v2_17.md).

---

## 3. Paper 11 (`Frontier Certified Math Software Stack`, `26` pp.) & Companion Public Repositories

- Bundled under [`papers/paper11_frontier_certified_math_stack/`](papers/paper11_frontier_certified_math_stack/):
  - [`paper11_frontier_certified_math_stack.pdf`](papers/paper11_frontier_certified_math_stack/paper11_frontier_certified_math_stack.pdf) (`26` pp., `751,264` B, SHA-256 `909ba9c1b1c4eb769ad63e895c6e5e2d6a4fe906be317aa90030f21ec91941a2`, `0` `??`, `0` leaks via `pdftotext`)
  - [`paper11_frontier_certified_math_stack.tex`](papers/paper11_frontier_certified_math_stack/paper11_frontier_certified_math_stack.tex) (`79,093` B, LF, SHA-256 `4a6272c5d19c004be8650eebb1bcb746f48b61aa75c8bb5c5fc041d18014455d`)
  - [`references.bib`](papers/paper11_frontier_certified_math_stack/references.bib) (`26,456` B, LF, SHA-256 `baddd116ba899a38d6db504f9829bf475c98dcbec39f4fd483dd58b602b6891f`)
- Linked all three companion NTUA public repositories in [`README.md`](README.md): [`black-hole-math-graph-universe`](https://github.com/stjordanis/black-hole-math-graph-universe), [`certified-math-stack`](https://github.com/stjordanis/certified-math-stack), and [`hesse-elliptic-abelian-variety-lean4`](https://github.com/stjordanis/hesse-elliptic-abelian-variety-lean4).

---

## 4. Sanitized Report Ledger & Strictly Untouched Assets

- **Sanitized Audit Reports (LF, `0` local paths, `0` semantic/numeric edits):**
  - [`teorth_world_records/wave18_hunter_nu_pass2_wrs87_90/REFEREE40_PASS2_VERDICT.md`](teorth_world_records/wave18_hunter_nu_pass2_wrs87_90/REFEREE40_PASS2_VERDICT.md): raw `14,472` B (`8e7c7afe...`) → public `13,595` B (`7876fbac...`); mirrors in `audits_and_manifests/referee_40_hunter_nu/` (`13,675` B, `32f9d590...`) and `teorth_world_records/00_independent_soundness_referee_audits_suites1_to_22/` (`13,630` B, `418733af...`).
  - [`audits_and_manifests/lefttosolve_submissions/AUTONOMOUS_BATCH_21_REPORT.md`](audits_and_manifests/lefttosolve_submissions/AUTONOMOUS_BATCH_21_REPORT.md): raw `32,950` B (`e15a9c3c...`) → public `31,114` B (`5180ee46...`).
  - [`audits_and_manifests/lefttosolve_submissions/TIER1_CLOSER_REPORT.md`](audits_and_manifests/lefttosolve_submissions/TIER1_CLOSER_REPORT.md): raw `25,811` B (`76bea081...`) → public `25,507` B (`83fd8e58...`).
- **Strictly Untouched Assets:** All prior `86` `teorth` WR bundles, all prior `244` standalone Lean modules + `96` PR `.lean` files, `miplib2017_zib_package/` (`369/369` `SHA256SUMS.txt` `bc2d63eb...`), `srg85_receipts/`, and all `11/11` prior PDFs remain `100%` untouched.
- **Repository Integrity:** `1,619` tracked files (`1,618 / 1,618` root [`audits_and_manifests/SHA256SUMS.txt`](audits_and_manifests/SHA256SUMS.txt) + `369 / 369` MIPLIB `SHA256SUMS.txt`), `12` PDFs, `58` whitelisted `.jl`, `140` hardened `.py` (`106` `teorth` + `34` MIPLIB), max file `21.62 MiB < 50 MiB`, **`CLEAN_ZERO_LEAK` (`0` violations)**.
