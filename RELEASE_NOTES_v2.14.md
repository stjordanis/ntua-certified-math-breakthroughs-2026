# Release Notes — Priority Release `v2.14` (December 21, 2026)

**Repository:** `ntua-certified-math-breakthroughs-2026`  
**Author:** Stylianos Iordanis — National Technical University of Athens (NTUA · [`stjordanis@mail.ntua.gr`](mailto:stjordanis@mail.ntua.gr) · ORCID `0000-0002-1217-5591`)  
**Builds Atop:** LIVE GitHub `v2.13` (`5050fb3c847795d0c41cfc21397ebf913421994b`, annotated tag `b599f5bcf3b7eb80705704a8f73f258fa65fe35a`, Editorial Referee #43 `8/8 ACCEPT (GO)`, CI Run [`50730332893`](https://github.com/stjordanis/ntua-certified-math-breakthroughs-2026/actions/runs/50730332893) `completed/success`)  
**Concept DOI:** [`10.5281/zenodo.25161966`](https://doi.org/10.5281/zenodo.25161966) (LIVE Zenodo `v1.7` DOI: [`10.5281/zenodo.25316224`](https://doi.org/10.5281/zenodo.25316224))  
**Release Status:** **LIVE GitHub `v2.14`** (`32405b5843375f4054d168e09e5c7e0e9b39e0dc`, annotated tag `b04d32d92b38b9a1f5ea7524904f8d034005870f`, Independent Adversarial Editorial Peer Reviewer — Referee #44 **`8/8 ACCEPT (GO)`**, live GitHub Actions CI Run [`50795060111`](https://github.com/stjordanis/ntua-certified-math-breakthroughs-2026/actions/runs/50795060111) `completed/success`). *(Superseded by `v2.15`.)*

---

## 1. BRAND-NEW LIVE WORLD RECORD `WR #91`: `C_83a` (The Wirsing Constant — 1,087-Digit Unconditional Two-Sided Enclosure)

Priority Release `v2.14` adds [`teorth_world_records/wave20_wr91_c83a_wirsing_1087digits/`](teorth_world_records/wave20_wr91_c83a_wirsing_1087digits/), shattering the live `teorth/optimizationproblems` **`C_83a` (The Wirsing Constant)** world record (`main` `5196f84308a2b310d3465a5ce19979576fbfdc22`, `[Tir2026-83a-v2]`, `604` shared certified decimal digits, `width 159,039 × 10^-610`, **`0` open PRs on `83a`**) with an **unconditional Tier-1 `1,087`-shared-digit two-sided Collatz–Wielandt enclosure (`width 252 × 10^-1090`)** — gaining **`+483` new certified decimal digits** and narrowing the certified interval by **`17671/28 × 10^480 ≈ 6.311 × 10^482 ×`**!

This advances the verified archive to **`91 / 91` historically certified `teorth/optimizationproblems` world records across `78` distinct constants (`12` held on BOTH sides, `0` retractions across `23` independent referee suites [`22` `teorth` + MIPLIB Referee #26])**, headlined by **THREE STILL-LIVE UNCONTESTED WORLD RECORDS** against live `teorth/optimizationproblems` `main` `5196f843` (`2026-12-21`, `0` competing open PRs on all three):

| Live WR | Constant | Certified Unconditional Bound (Tier 1) | Live Upstream `main` `5196f843` (`2026-12-21`) | Strict Live Margin (`0` Open PRs) |
|---|---|---|---|---|
| **NEW `WR #91`** | **`C_83a`** (Wirsing Constant) | **`1,087` shared digits** (`width 252 × 10^-1090`, exact `10^-1090` endpoints) | `[Tir2026-83a-v2]` (`604` shared digits, `width 159,039 × 10^-610`) | **`+483` digits (`≈ 6.311 × 10^482 ×` narrower)**, strictly nested inside BOTH endpoints |
| **LIVE `WR #87`** | **`C_36a`** ($\Delta_4$ Sphere Packing) | **`<= 126626373/200000000 = 0.633131865`** | `[Tir2026-36a]` (`<= 0.633156740353*`) | **`-0.000024875353`** (`-24875353 / 10^12`) |
| **LIVE `WR #65`** | **`C_89a`** ($K_4$ Ramsey Multiplicity) | **`<= 30138829/1000000000 = 0.030138829`** | `[Tir2026-89a-v2]` (`<= 0.0301388300636932*`) | **`-1.0636932 × 10^-9`** |

### Dual Zero-Float Arb Verification Receipts for `WR #91` (`C_83a`)

All `4` core `C_83a` deliverables (`cert_c83a.json` [`2,002,309` B, `0` JSON floats, SHA-256 `4482ee4d0cc3ea4e6873fdf530aac7a550e51f12cdf04a2796c5007be9d62248`], `generate_cert_c83a.py` [`15,753` B], `verify_c83a_independent.py` [`16,931` B], `verify_c83a_engine2.jl` [`21,759` B]) plus [`README.md`](teorth_world_records/wave20_wr91_c83a_wirsing_1087digits/README.md) were re-verified directly inside the public repository on two independent OS/language stacks with zero shared code:

- **Engine 1 (`python3 -B -O verify_c83a_independent.py cert_c83a.json`, Windows `python-flint 0.9.0` Arb):**
  - `[AST SELF-AUDIT] PASS (0 floats, 0 float() calls, 0 asserts)`
  - `[ENGINE 1 VERIFY] PASS in 20,833 ms` (`total = 43,943 ms`)
  - `h_min >= 0.610892652671...`, `E1 <= 7.664871916e-1089`, `E2 <= 1.486456586e-1094`, `E3 <= 5.198025515e-1262`, `margin = eps / h_min <= 1.254702728e-1088`
  - `Shared certified decimal digits: 1087 (width = 252 * 10^(-1090))`, strict two-sided nesting inside `[Tir2026-83a-v2]` PASS
  - **Adversarial Negative Controls:** **`10 / 10` REJECTED**
- **Engine 2 (`julia --startup-file=no verify_c83a_engine2.jl cert_c83a.json`, WSL Linux `Julia 1.12.7` `Arblib.jl`):**
  - `[ENGINE 2 JULIA ARBLIB VERIFY] PASS in 26,331 ms` (`total = 52,511 ms`, peak RSS `804,928 KB = 786.06 MiB <= 2,048 MiB`)
  - `h_min >= 0.610892652685...`, `E1 <= 7.66487191575...e-1089`, `E2 <= 1.48645658569...e-1094`, `E3 <= 5.19802551488...e-1262`, `margin = eps / h_min <= 1.25470272831...e-1088`
  - `Shared certified decimal digits: 1087 (width = 252 * 10^(-1090))`, strict two-sided nesting inside `[Tir2026-83a-v2]` PASS
  - **Adversarial Negative Controls:** **`10 / 10` REJECTED**
- **Verifier Counts Updated:** `107` hardened `teorth` Python `-O` verifiers in [`teorth_world_records/00_hardened_verifiers_v2_17_python_O_ready/`](teorth_world_records/00_hardened_verifiers_v2_17_python_O_ready/) *(upgraded to `109` in `v2.15`)* (`+ 34` MIPLIB = **`141`** total at `v2.14`, `0` AST `assert`s) + **`59`** whitelisted `.jl` verifiers. Full `teorth` guide *(upgraded to `93/93` in `v2.15`)*: [`teorth_world_records/REVIEWER_INSTRUCTIONS_TEORTH_100_WORLD_RECORDS_v2_17.md`](teorth_world_records/REVIEWER_INSTRUCTIONS_TEORTH_100_WORLD_RECORDS_v2_17.md).

---

## 2. `101 / 101` LIVE CI-GREEN `lefttosolve2/open-math-agents` PRs (`88` MERGED, `13` Open, `0` Rejected) & `252` Lean `4.33.1` Modules

- **PR [`#329433`](https://github.com/lefttosolve2/open-math-agents/pull/329433) (`reductions/oeis-a217016.R1.lean`, Batch 21 `#249`)** — which awaited upstream GitHub Actions rerun in `v2.13` after a `0s` infra `startup_failure` — is now **LIVE CI-GREEN** on commit `3b664db4f5e28ad83ba69f76229a440cb1c85d9c` (GitHub Actions Run [`50739901407`](https://github.com/lefttosolve2/open-math-agents/actions/runs/50739901407) `completed/success`, remote blob SHA-256 `5ac5a3b7a63ad234bf28278d77918f97c231ef1b2f7251f4d9cf52c1e8a85a00`, `100%` byte-identical to our bundled file!).
- **Milestone Reached:** **`101 / 101` LIVE CI-GREEN `lefttosolve2/open-math-agents` PRs** (`88` MERGED into `main`, `13` Open, `0` Rejected; `+ 1` queued PR #6 = `102` PR `.lean` files bundled bit-identically) alongside **`252` standalone zero-`sorry` Lean `4.33.1` modules (`171,260` lines · `5,589` proved declarations)**, including flagship Tier-1 full proof PR [`#329437`](https://github.com/lefttosolve2/open-math-agents/pull/329437) (`mo-389948`, `"verdict": "accepted"`). Full guide *(updated in `v2.15`)*: [`lean4_modules/REVIEWER_INSTRUCTIONS_LEAN4_v2_23.md`](lean4_modules/REVIEWER_INSTRUCTIONS_LEAN4_v2_23.md).

---

## 3. Strictly Untouched Carry-Forward Assets & Repository Integrity

- **Strictly Untouched Assets:** All `90` prior `teorth` WR bundles, all `252` standalone Lean `4.33.1` modules + `102` PR `.lean` files, `miplib2017_zib_package/` (`369/369` `SHA256SUMS.txt` `bc2d63eb...`), `srg85_receipts/`, and all `12/12` bundled PDFs (Papers 1–11 + DAIDALOS `v2.2`) remain `100%` untouched.
- **Repository Integrity:** `1,626` tracked files (`1,625 / 1,625` exact LF git-blob hashes in [`audits_and_manifests/SHA256SUMS.txt`](audits_and_manifests/SHA256SUMS.txt) + `369 / 369` MIPLIB `SHA256SUMS.txt`), `12` PDFs, `59` whitelisted `.jl`, `141` hardened Python `-O` verifiers (`107` `teorth` + `34` MIPLIB), max file `21.62 MiB < 50 MiB`, **`CLEAN_ZERO_LEAK` (`0` violations)**.
