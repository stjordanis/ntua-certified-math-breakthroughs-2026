# Release Notes — Priority Release `v2.4` (December 18, 2026)

**Repository:** `ntua-certified-math-breakthroughs-2026`  
**Author:** Stylianos Iordanis — National Technical University of Athens (NTUA · ORCID `0000-0002-1217-5591`)  
**Builds Atop:** LIVE GitHub `v2.3` (`2f93d35e8a75593cbce5b4bffe43309a59a42e7f`, annotated tag `23a24582c7e5e0d43a7f2489643817db953358b2`, Editorial Referee #31 `8/8 ACCEPT (GO)`, `2/2` CI GREEN)  
**Concept DOI:** [`10.5281/zenodo.25161966`](https://doi.org/10.5281/zenodo.25161966) (LIVE Zenodo `v1.7` DOI: [`10.5281/zenodo.25316224`](https://doi.org/10.5281/zenodo.25316224))  
**Staging Status:** Local commit + annotated tag `v2.4` pending Independent Adversarial Editorial Peer Reviewer Referee #32 (`8/8 ACCEPT (GO)`).

---

## 1. Headline Advancement in `v2.4`: Wave-18P Hunter Lambda (`WR #79` – `WR #82`)

Priority Release `v2.4` stages **Wave-18P Hunter Lambda (`WR #79` – `WR #82`)**, certified **`4 / 4 SOUND_VERIFIED`** by **Independent Hostile Soundness Referee #30 Pass 2**, advancing the verified public archive from `78 / 78` across `66` constants to **`82 / 82` `SOUND_VERIFIED` `teorth/optimizationproblems` World Records across `70` distinct constants (`12` held on BOTH sides, `0` retracted across `20` `teorth` Hostile Referee Suites / `31` Passes; `21` total Suites / `32` Passes including MIPLIB Referee #26)**.

All 4 new records strictly beat BOTH live `teorth/optimizationproblems` `main` (`965c866653906f1a4bf5373ff30e21528bca0b3c`) AND all `96` live open PRs (with `0` collisions against the `66` previously held constants):

| WR | Constant | Side | Unconditional | Live `main` SOTA & Strongest Open PR | **New Certified Record (`v2.4`)** | Exact Gain & Provenance / License Scope | 3-Way Stdout SHA-256 |
|---|---|---|---|---|---|---|---|
| **#79** | **$C_{84b}$** (Real Sum–Product) | UB | `false` | `1898969/10^6` (`[SDP2026c]`); PR `#1060`: `1.89896269283`; PR `#1105`: `1.898963` | **`37979247/20000000`** (`1.89896235`) | `-133/20000000` (`-6.65e-6` vs `main`; `-3.4283e-7` vs PR `#1060`). **Conditional** on `Apache-2.0` `[SDP2026c]` Lean 4 bridge + disclosed 1-line `RealPlace.credit_min` adaptation (`credit(1) >= 1/8 => loss(1) = 7 ln 2 <= 5` fitting `ReserveGap.lean` `hw : loss(1) <= 5`). | `4ecb82469c2c7cda85308c72e408739c3d10675f7451fc6f73167813af4ea0c0` |
| **#80** | **$C_{4c}$** (Behrend 3-AP-Free) | UB | **`true`** | `2505332199/10^9` (`[Don2026-4c3]`); PR `#1055`: `2.50533219533908`; PR `#1106`: `2.505332195455` | **`125266609743/50000000000`** (`2.50533219486`) | `-207/50000000000` (`-4.14e-9` vs `main`; `-4.7908e-10` vs PR `#1055`). **100% Unconditional / Original**, enforcing exact Donahue Dec 17 erratum `kappa^2` quadratic S-proxy (`eps_neg = 1/250000`), LP-optimal concave quadratic slope envelope, `n = 147,456` (`135,829` ordinary nodes, `19` mark knots). | `0e4da1bd2a67fc834e948f18a8a9f826ad8eb61b79c2a16300769146e367d97c` |
| **#81** | **$C_{13a}$** (Moser Worm Area) | UB | **`true`** | `0.257574723012772` (`[Gu2026]`); PR `#1083`: `0.2569993670773649`; PR `#942`/`#1070` | **`12849929/50000000`** (`0.25699858`) | `-144035753193/(2.5 × 10^14)` (`-5.76143e-4` vs `main`; `-7.87077e-7` vs PR `#1083`). **100% Unconditional / Original** direct `SO(2)`+translation convex cover tree (`0` reflections, `242` Pythagorean rotations, `3,649` exact `isqrt` leaves; `100%` untouched from Pass 1). | `87bd47d4b58af03d95de285ca168422c333b9a7db6aafe7502a6d2b5b07392bd` |
| **#82** | **$C_{94a}$** (Online Bin Packing) | UB | `false` | `7845953247/(5 × 10^9)` (`1.5691906494`, `[Tir2026-94a]`); PR `#1038`: `1.56919050005` | **`15691801/10000000`** (`1.5691801`) | `-52747/(5 × 10^9)` (`-1.05494e-5` vs `main`; `-1.040005e-5` vs PR `#1038` — `69.7×` PR `#1038`'s gain). **Conditional** on `[Kir2026]`/`[WU2026-94a-v6]` Lean 4 bridge with canonical SHA-256 binding (`a7318f13...`). **Honest SPDX Disclosure:** `[WU2026-94a-v6]` (`deletfsi/c94-online-bin-packing`) has **no repo-level SPDX `LICENSE` file** while preserving upstream `Apache-2.0`/`MIT`/`CC-BY-4.0` notices (`0` `CC-BY-NC-SA`). | `41bbd1bbf37605522e0a1efbbf437c574b8b20e836491142129e0d0a3ab89950` |

---

## 2. Independent Hostile Soundness Referee #30 Pass-2 Verification Summary

- **Verdict:** **`4 / 4 SOUND_VERIFIED`** ([`audits_and_manifests/referee_30_hunter_lambda/REFEREE30_PASS2_VERDICT.md`](audits_and_manifests/referee_30_hunter_lambda/REFEREE30_PASS2_VERDICT.md), receipt [`referee30_pass2_receipt.json`](audits_and_manifests/referee_30_hunter_lambda/referee30_pass2_receipt.json)).
- **Pass-2 Closures Verified (`0` Open Defects):**
  - `DEF-LAMBDA-01` CLOSED (`WR #79` `C_84b`): 1-line adapted `RealPlace.credit_min` (`credit(1) >= 1/8 => loss(1) = 7 ln 2 <= 5`) + all 5 bridge checks enforced in E1 & E2 + `NC-20`.
  - `DEF-LAMBDA-02` CLOSED (`WR #80` `C_4c`): Exact Donahue Dec 17 erratum `kappa^2` quadratic S-proxy enforced in E1 & E2; `eps_neg` raised to `1/250000` (`en_need = 3.778390e-6 <= 4.0e-6`); `19/19` mark knots & `135,829/135,829` ordinary nodes re-verified in Clean-Room E3 + `NC-20`.
  - `DEF-LAMBDA-03` CLOSED (`WR #82` `C_94a`): Full `canonical_json_str` SHA-256 cryptographic binding of `cert["upstream_bridge"]` against `cert["upstream_bridge_sha256"]` and `PINNED_BRIDGE_SHA256` (`a7318f13...`) enforced in E1 & E2 + `NC-20`.
  - All 3 minor provenance/editorial notes CLOSED (`[Tir2026-94a]` attribution, honest `[WU2026-94a-v6]` no-repo-SPDX disclosure, Referee `#30` numbering).
- **Adversarial & Cross-Engine Totals (Strictly Segregated — Zero Double-Counting):**
  - **Hunter Lambda (`WR #79`–`#82`, Referee #30 Pass 2):** `80 / 80` NIST FIPS 180-4 SHA-256 vectors (`20` × `4` E2 Julia), `4 / 4` Clean-Room E3 PASS, `4 / 4` 3-way cross-OS bit-identical stdout SHA-256 matching `manifest.json`, peak WSL RSS `1,726.91 MB <= 2,048 MB`, **`110 / 110` external hostile CLI probe runs (`55` distinct probes × `2` engines) + `158 / 158` built-in NCs (`20+20+19+20` × `2` engines) = `268 / 268` Hunter Lambda rejections**.
  - **Prior Suites Segregated:** Hunter Kappa `WR #75`–`#78` = `254 / 254` (`108/108` external + `146/146` built-in); Hunter Iota `WR #71`–`#74` = `288 / 288` (`142/142` external + `146/146` built-in).

---

## 3. Immutable Core Certificates/Verifiers & Sanitized Report Ledger

All **14 / 15** core Hunter Lambda artifacts under [`teorth_world_records/wave18_hunter_lambda_wrs79_82/`](teorth_world_records/wave18_hunter_lambda_wrs79_82/) — including **all 4 certificates (`*_cert.json`), all 8 standalone verifiers (`verify_*_independent.py` & `verify_*_engine2.jl`), `manifest.json` (`a1573439...`), and `opencode_lambda_receipts.jsonl` (`eb69e921...`)** — are **100% byte-for-byte identical** to the Referee #30 Pass-2 audited originals (`13 / 13` file entries in `manifest.json` match disk SHA-256 & byte counts identically).

Only 3 human-readable / metadata report copies were sanitized strictly to strip local Windows drive URI prefixes and the local WSL lockfile path for zero-leak compliance (leaving workspace originals 100% untouched; `0` non-path semantic diffs in JSON):

| Public Artifact | Raw Source SHA-256 (Bytes) | Public Sanitized SHA-256 (Bytes) | Exact Sanitization Scope |
|---|---|---|---|
| [`teorth_world_records/wave18_hunter_lambda_wrs79_82/HUNTER_LAMBDA_REPORT.md`](teorth_world_records/wave18_hunter_lambda_wrs79_82/HUNTER_LAMBDA_REPORT.md) | `65dcf401fd07f303d532de9e7821c164b6736c9defa2b7a78b7d9605d88a8da9` (`19,568` B) | `9fcf483784812bb5d9455114a70fa242a12f1c0c89c31ce62cfcb619ec505666` (`17,073` B) | Local drive URI prefixes rewritten to repo-relative links inside `wave18_hunter_lambda_wrs79_82/`; 3 external PoC links pointed to `referee_30_receipts/REFEREE30_PASS2_VERDICT.md`; local WSL lock path replaced with `<wsl_build_lock>`. |
| [`audits_and_manifests/referee_30_hunter_lambda/REFEREE30_PASS2_VERDICT.md`](audits_and_manifests/referee_30_hunter_lambda/REFEREE30_PASS2_VERDICT.md) *(3-way bit-identical)* | `c7a60cb03083369eb050aa1895b587fc906b4de1733b70da346437ff19f25259` (`21,778` B) | `3ffc178d5b36f54c46253adc0991262340142f3497f1f0e63a37f26cb50099f9` (`20,811` B) | Local drive URI prefixes stripped to workspace-relative paths; local WSL lock path replaced with `<wsl_build_lock>`. |
| [`audits_and_manifests/referee_30_hunter_lambda/referee30_pass2_receipt.json`](audits_and_manifests/referee_30_hunter_lambda/referee30_pass2_receipt.json) *(3-way bit-identical)* | `2c1ae5c0519461cd5f25177c4c1a093e3be1f2d76a889242a9d13c36c5c619ba` (`4,670` B) | `f45bba6d03caab8fc381b3b275237d3b3c065ab91222c89f3d3d848ea08e1881` (`4,637` B) | Stripped local workspace prefix from `report_path` only (`0` non-path semantic diffs; valid JSON verified). |

---

## 4. Synchronized Portfolio Totals (`v2.4`) & Untouched Assets

- **`teorth/optimizationproblems`:** **`82 / 82` `SOUND_VERIFIED` World Records across `70` distinct constants** (`12` both sides, `20` `teorth` Hostile Referee Suites / `31` Passes, `0` retracted).
- **Hardened Python `-O` Verifiers:** **`132`** (`98` `teorth` in [`teorth_world_records/00_hardened_verifiers_v2_14_python_O_ready/`](teorth_world_records/00_hardened_verifiers_v2_14_python_O_ready/) *(superseded from `v2_4` in `v2.7`)* + `34` MIPLIB; `0` AST `assert`/`eval`/`exec`/`pickle`).
- **Whitelisted Standalone Julia `.jl` Verifiers:** **`50`** (strictly whitelisted in [`.github/workflows/verify_archive_integrity.yml`](.github/workflows/verify_archive_integrity.yml)).
- **Lean `4.33.1` Formal Mathematics (Untouched from `v2.3`):** **`209`** standalone zero-`sorry` modules (`146,635` lines, `4,673` proved decls, `1,626` `#print axioms`) + **`61`** `lefttosolve` PR `.lean` files (**`60 / 60` LIVE CI-GREEN PRs** + queued PR #6).
- **MIPLIB 2017 (Untouched from `v2.3`):** `5` certified global optimality closures + `ns1690781` Exact-Rational Dual Bound WR (`-932.6852757600417`, `0.31995%` gap, `1,403/1,404` `viprchk`, `5/5` `.vipr.gz` live; global optimality strictly open); `369 / 369` [`miplib2017_zib_package/SHA256SUMS.txt`](miplib2017_zib_package/SHA256SUMS.txt) (`bc2d63eb...`) strictly untouched.
- **Refereed Manuscripts (Untouched from `v2.3`):** All `11 / 11` PDFs (`Paper 9 v2.1` `640f9454...` & `Paper 10 v2.0` `5ca3b512...` retained as `v2.0`-snapshot editions pending the next full manuscript bump).
- **Repository Integrity:** `1,467` tracked files (`1,466 / 1,466` root [`audits_and_manifests/SHA256SUMS.txt`](audits_and_manifests/SHA256SUMS.txt) + `369 / 369` MIPLIB `SHA256SUMS.txt`), max file `21.62 MiB < 50 MiB`, **`CLEAN_ZERO_LEAK` (`0` violations)**.
