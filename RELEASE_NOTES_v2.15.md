# Release Notes — Priority Release `v2.15` (December 21, 2026)

**Repository:** `ntua-certified-math-breakthroughs-2026`  
**Author:** Stylianos Iordanis — National Technical University of Athens (NTUA · [`stjordanis@mail.ntua.gr`](mailto:stjordanis@mail.ntua.gr) · ORCID `0000-0002-1217-5591`)  
**Builds Atop:** LIVE GitHub `v2.14` (`32405b5843375f4054d168e09e5c7e0e9b39e0dc`, annotated tag `b04d32d92b38b9a1f5ea7524904f8d034005870f`, Editorial Referee #44 `8/8 ACCEPT (GO)`, CI Run [`50795060111`](https://github.com/stjordanis/ntua-certified-math-breakthroughs-2026/actions/runs/50795060111) `completed/success`)  
**Concept DOI:** [`10.5281/zenodo.25161966`](https://doi.org/10.5281/zenodo.25161966) (LIVE Zenodo `v1.7` DOI: [`10.5281/zenodo.25316224`](https://doi.org/10.5281/zenodo.25316224))  
**Release Status:** **LIVE GitHub `v2.15`** (`0000d10192e6d7c5d0d58622ec5ea68bb1fa8a39`, annotated tag `3d55debb33070b034c3df38e482fd42236f6f6f5`, Independent Adversarial Editorial Peer Reviewer — Referee #45 **`8/8 ACCEPT (GO)`**, live GitHub Actions CI Run [`50814816228`](https://github.com/stjordanis/ntua-certified-math-breakthroughs-2026/actions/runs/50814816228) `completed/success`). *(Superseded by `v2.16`.)*

---

## 1. TWO BRAND-NEW LIVE WORLD RECORDS: `WR #92` (`C_16a` — 2,058 Digits Unconditional) & `WR #93` (`C_21b` — 1,000 Digits)

Priority Release `v2.15` adds two self-contained, dual-Arb verified Wave-23 `teorth/optimizationproblems` world-record bundles — [`teorth_world_records/wave23_wr92_c16a_bgw_2058digits/`](teorth_world_records/wave23_wr92_c16a_bgw_2058digits/) (`WR #92`) and [`teorth_world_records/wave23_wr93_c21b_epstein_1000digits/`](teorth_world_records/wave23_wr93_c21b_epstein_1000digits/) (`WR #93`) — advancing the verified archive to **`93 / 93` historically certified `teorth/optimizationproblems` records across `78` distinct constants (`12` held on BOTH sides, `0` retractions across `24` independent referee suites [`23` `teorth` + MIPLIB Referee #26])**, headlined by **FIVE STILL-LIVE UNCONTESTED WORLD RECORDS** verified against live `teorth/optimizationproblems` `main` `5196f84308a2b310d3465a5ce19979576fbfdc22` (`2026-12-21`, `0` competing open PRs on all five):

| Live WR | Constant | Certified Bound & Honest Epistemic Scope (`MATH-INV-01`) | Live Upstream `main` `5196f843` (`2026-12-21`) | Strict Live Margin (`0` Open PRs) |
|---|---|---|---|---|
| **NEW `WR #92`** | **`C_16a`** (Brezis–Gallouet–Wainger on $\mathbb{T}^2$) | **`2,058` shared fractional digits** (`width 3 × 10^-2060`, exact `10^-2060` endpoints; **100% Unconditional Tier 1 on BOTH sides**) | LB: `[Tir2026-16a-v2]` (`120`d)<br>UB: `[Du2026-16a]` (`50`d) | **`+1,938` digits** over live LB (`3.33 × 10^1939 ×` narrower than `10^-120`), **`+2,008` digits** over live UB (`≈ 1.45 × 10^2009 ×` narrower than live gap) |
| **LIVE `WR #91`** | **`C_83a`** (Wirsing Constant) | **`1,087` shared digits** (`width 252 × 10^-1090`; **100% Unconditional Tier 1 on BOTH sides**) | `[Tir2026-83a-v2]` (`604` shared digits, `width 159,039 × 10^-610`) | **`+483` digits** (`≈ 6.311 × 10^482 ×` narrower), strictly nested inside BOTH endpoints |
| **NEW `WR #93`** | **`C_21b`** (Epstein Zeta $Q_{15}$ de Bruijn–Newman) | **`1,000` certified digits** (`width 10^-1000`): **100% Unconditional Tier-1 LB** (complex-disc Rouché) + **companion 2D Krawczyk UB** (**EXPLICITLY DISCLOSED CONDITIONAL** on `[Ray2026e]` Thm 2.1 global nonreal-zero exclusion) | LB: `[Tir2026-21b]` (`50`d)<br>UB: `[Ray2026e]` (`30`d) | **`+950` new digits** unconditional LB over `[Tir2026-21b]` + **`+970` new digits** (`10^970 ×` narrower) conditional UB over `[Ray2026e]` |
| **LIVE `WR #87`** | **`C_36a`** ($\Delta_4$ Sphere Packing) | **`<= 126626373/200000000 = 0.633131865`** (**100% Unconditional Tier 1**) | `[Tir2026-36a]` (`<= 0.633156740353*`) | **`-0.000024875353`** (`-24875353 / 10^12`) |
| **LIVE `WR #65`** | **`C_89a`** ($K_4$ Ramsey Multiplicity) | **`<= 30138829/1000000000 = 0.030138829`** (**100% Unconditional Tier 1**) | `[Tir2026-89a-v2]` (`<= 0.0301388300636932*`) | **`-1.0636932 × 10^-9`** |

### Dual Zero-Float In-Repo Replay Receipts for `WR #92` (`C_16a`)

All `4` core `C_16a` deliverables (`cert_c16a.json` [`16,139` B, `0` JSON floats, SHA-256 `9913a8848f17fdf5713c1e278c6c01757846b58f4b58069a54db7d042820e886`], `generate_cert_c16a.py` [`22,603` B], `verify_c16a_independent.py` [`26,158` B], `verify_c16a_engine2.jl` [`32,799` B]) plus [`README.md`](teorth_world_records/wave23_wr92_c16a_bgw_2058digits/README.md) were re-verified directly inside the staged repository on two independent OS/language stacks with zero shared code:

- **Engine 1 (`python3 -B -O verify_c16a_independent.py cert_c16a.json`, Windows `python-flint 0.9.0` Arb):**
  - `[AST SELF-AUDIT] PASS (0 floats, 0 float() calls, 0 asserts)`
  - `[ENGINE 1 VERIFY] PASS in 37,927 ms` (`total = 84,028 ms`)
  - `Pillar 1`: `U_tail_ub <= 2.08965084051 < claimed_lo`; `Pillar 2 (24+59 ivs)`: `worst_left <= 2.15622399884`, `worst_right <= 2.15622391656`; `Pillar 3`: `D_max <= 19.33753318`, `min R' >= 0.05635940748 > 0`; `Pillar 4`: `R(mu_-) = -3.414013476e-1050 < 0 < R(mu_+) = 1.432988238e-1049`, `peak_gap <= 1.777912225e-2096`
  - `Pillar 5`: `2058 shared fractional digits (2059 total), width = 3 * 10^(-2060)`, strict two-sided nesting inside `[Tir2026-16a-v2]` & `[Du2026-16a]` PASS
  - **Adversarial Negative Controls:** **`10 / 10` REJECTED**
- **Engine 2 (`julia --startup-file=no verify_c16a_engine2.jl cert_c16a.json`, WSL Linux `Julia 1.12.7` `Arblib.jl`):**
  - `[ENGINE 2 JULIA ARBLIB VERIFY] PASS in 30,776 ms` (`total = 69,670 ms`, wall `1:11.72`, peak RSS `422,028 KB = 412.14 MiB <= 2,048 MiB`)
  - Exact agreement across all 5 pillars (`2058 shared fractional digits (2059 total), width = 3 * 10^(-2060)`)
  - **Adversarial Negative Controls:** **`10 / 10` REJECTED** (+ raw JSON float rejected by strict zero-float parser)

### Dual Zero-Float In-Repo Replay Receipts for `WR #93` (`C_21b`)

All `4` core `C_21b` deliverables (`cert_c21b.json` [`6,312` B, `0` JSON floats, SHA-256 `f51437c5b9ecceb1421fc730b1f73421fa4dd001596271194621fdcf1b441f39`], `generate_cert_c21b.py` [`14,320` B], `verify_c21b_independent.py` [`20,501` B], `verify_c21b_engine2.jl` [`26,039` B]) plus [`README.md`](teorth_world_records/wave23_wr93_c21b_epstein_1000digits/README.md) were re-verified directly inside the staged repository on both independent engines:

- **Engine 1 (`python3 -B -O verify_c21b_independent.py cert_c21b.json`, Windows `python-flint 0.9.0` Arb):**
  - `[AST SELF-AUDIT] PASS (0 floats, 0 float() calls, 0 asserts)`
  - `[ENGINE 1 VERIFY] PASS in 17,440 ms` (`total = 25,140 ms`)
  - `Pillar 0`: `|g'(0) + 1/2| <= 2.2758472e-1159`; `Pillar 1 (UNCONDITIONAL LB)`: `Rouché LHS <= 4.010592490e-1093 < RHS >= 5.170304843e-1058` (`margin >= 1.289162351e+35x`, `M2 <= 8.0211850e+7`); `Pillar 2 (2D Krawczyk)`: `step_inf <= 4.637203301e-1021`, `q_2d <= 7.024913360e-989 < 1`
  - `Certified 1,000-digit bracket: P = 1000 (width = 1 * 10^(-1000))`, strict nesting inside `[Tir2026-21b]` (50d LB) & `[Ray2026e]` (30d box) PASS
  - **Adversarial Negative Controls:** **`10 / 10` REJECTED**
- **Engine 2 (`julia --startup-file=no verify_c21b_engine2.jl cert_c21b.json`, WSL Linux `Julia 1.12.7` `Arblib.jl`):**
  - `[ENGINE 2 JULIA ARBLIB VERIFY] PASS in 22,862 ms` (`total = 35,241 ms`, wall `0:37.04`, peak RSS `402,212 KB = 392.79 MiB <= 2,048 MiB`)
  - Exact agreement across Pillars 0–2 (`|g'(0) + 1/2| <= 1.285e-1177`, Rouché margin `>= 1.28916235105e+35x`, `q_2d <= 7.02491335968e-989 < 1`, `P = 1000`, `width = 10^-1000`)
  - **Adversarial Negative Controls:** **`10 / 10` REJECTED** (+ raw JSON float rejected by strict zero-float parser)

- **Verifier Counts Updated:** `109` hardened `teorth` Python `-O` verifiers in [`teorth_world_records/00_hardened_verifiers_v2_17_python_O_ready/`](teorth_world_records/00_hardened_verifiers_v2_17_python_O_ready/) *(upgraded to `116` in `v2.17`)* (`+ 34` MIPLIB = **`143`** total at `v2.15`, `0` AST `assert`s) + **`61`** whitelisted `.jl` verifiers. Full `teorth` guide *(upgraded to `100/100` in `v2.17`)*: [`teorth_world_records/REVIEWER_INSTRUCTIONS_TEORTH_100_WORLD_RECORDS_v2_17.md`](teorth_world_records/REVIEWER_INSTRUCTIONS_TEORTH_100_WORLD_RECORDS_v2_17.md).

---

## 2. Strictly Untouched Carry-Forward Assets & Repository Integrity

- **Strictly Untouched Assets:** All `91` prior `teorth` WR bundles (including LIVE `WR #91` `C_83a` 1,087 digits), all `252` standalone Lean `4.33.1` modules (`171,260` lines · `5,589` decls) + `102` `lefttosolve` PR `.lean` files (**`101 / 101` LIVE CI-GREEN PRs: `88` MERGED, `13` Open, `0` Rejected**; guide *(updated in `v2.17`)*: [`lean4_modules/REVIEWER_INSTRUCTIONS_LEAN4_v2_21.md`](lean4_modules/REVIEWER_INSTRUCTIONS_LEAN4_v2_21.md)), `miplib2017_zib_package/` (`369/369` `SHA256SUMS.txt` `bc2d63eb...`), `srg85_receipts/`, and all `12/12` bundled PDFs (Papers 1–11 + DAIDALOS `v2.2`) remain `100%` untouched.
- **Repository Integrity:** `1,639` tracked files (`1,638 / 1,638` exact LF git-blob hashes in [`audits_and_manifests/SHA256SUMS.txt`](audits_and_manifests/SHA256SUMS.txt) + `369 / 369` MIPLIB `SHA256SUMS.txt`), `12` PDFs, `61` whitelisted `.jl`, `143` hardened Python `-O` verifiers (`109` `teorth` + `34` MIPLIB), max file `21.62 MiB < 50 MiB`, **`CLEAN_ZERO_LEAK` (`0` violations)**.
