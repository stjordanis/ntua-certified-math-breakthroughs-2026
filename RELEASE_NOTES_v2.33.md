# Release Notes — `v2.33`: WORLD-FIRST End-to-End Dual-Kernel Proof of Ballantine–Beck–Merca Conjecture 1(ii) (`arXiv:2408.13346`, All $n \ge 21$) + Independent Dual-Kernel Formalization of OEIS A003161 & A003162 (`+7` Standalone Modules `#259`–`#265`, `+10,254` Lines, `+320` Proved Declarations, `+36,552` Conservative Deduplicated Rust-Checked Declarations → `298,466` Cumulative)

**Author:** Stylianos Iordanis — Ph.D. Candidate & Researcher, Laboratory for Maritime Transport (LMT), National Technical University of Athens (NTUA · [`stjordanis@mail.ntua.gr`](mailto:stjordanis@mail.ntua.gr)) · ORCID [`0000-0002-1217-5591`](https://orcid.org/0000-0002-1217-5591)
**Date:** 25 December 2026 · **Parent release:** [`v2.32`](RELEASE_NOTES_v2.32.md) (live commit `e5b2fefc`, CI Run [`51729276943`](https://github.com/stjordanis/ntua-certified-math-breakthroughs-2026/actions/runs/51729276943) `success`, `9 / 9` steps, `run_attempt = 1`, `38 / 38` consecutive first-pass CI-green streak)

---

## :trophy: World-First Headline Breakthrough & Strict `MATH-INV-01` Honest Attribution — Read First

1. **WORLD-FIRST END-TO-END FORMAL PROOF — Ballantine–Beck–Merca Conjecture 1(ii) (`arXiv:2408.13346`, `Arxiv.«2408.13346».oddCount_three_ge_distinctCount_three`, ALL $n \ge 21$ · Modules `#259`–`#264`):**
   - **Live Upstream Status (`2026-12-25`, `google-deepmind/formal-conjectures` `main` `2413e93d`):** Marked **`@[category research open, AMS 5 11]`**.
   - **Explicit Credit to Prior/Concurrent Asymptotic Hybrid Work (`PR #11798`):** Explicitly credits **`n1ghtr1der365`** ([`n1ghtr1der365/partitions_e3`](https://github.com/n1ghtr1der365/partitions_e3), commit `4f978aff8d`, Dec 24, 2026; Palomar Registry `PALOMAR-2026-12-24-000294`; open `formal-conjectures` PR [`#11798`](https://github.com/google-deepmind/formal-conjectures/pull/11798)) for the prior/concurrent hybrid elementary proof formalizing only the asymptotic variant **`n ≥ 100,000`** in Lean 4 while checking `21 ≤ n ≤ 100,000` in an external Python script (`src/verify_proof.py`) outside Lean (keeping `∀ n ≥ 21` `@[category research open]` upstream).
   - **Our World-First Achievement:** Delivers the **first-ever 100% end-to-end machine-checked formal proof of the FULL UNCONDITIONAL CONJECTURE `∀ n ≥ 21`** (`8,019` lines across `6` modular Lean `4.33.1` files, `269` proved declarations, **zero external scripts**, `0` `sorry`, `0` `admit`, `0` `native_decide`, `0` `set_option`, `0` errors, `0` warnings; `#print axioms` strictly `[propext, Classical.choice, Quot.sound]`; **independent zero-shared-code Rust `nanoda_bin v0.4.33`: `Checked 21506 declarations with no errors`** at `875.79` MiB peak RSS). Lowers the analytic cutoff by nearly three orders of magnitude from `100,000` down to **`134`** (Franklin's Involution → pentagonal convolution → Euler's odd-divisor-sum identity → weighted `Φ₁` merge injection → 4-case `{7, 11}` shift-12 hockey-stick bound → two-exponential bridge `[1000, 2400]` → inductive `k = 33` simplex bound `[2400, ∞)`), and certifies `[40, 133]` and `[21, 39]` purely inside the Lean + Rust kernels.
2. **BONUS INDEPENDENT DUAL-KERNEL FORMALIZATION — OEIS A003161 & A003162 Supercongruences (`OeisA3161.conjecture` & `OeisA3162.conjecture` · Module `#265`):**
   - **Explicit Prior-Art Attribution (NOT claimed as world-first):** In live `google-deepmind/formal-conjectures` (`main` `2413e93d`), **both** conjectures are already marked **`@[category research solved, AMS 11]`**, crediting **Peter Bala** (OEIS A003161: Mar 20, 2023; OEIS A003162: Mar 26, 2023; correcting an earlier upstream Zhi-Wei Sun attribution) and prior Lean 4 formalizations by **Wentao Li** ([`VictorLiwentao/lean-oeis-proofs`](https://github.com/VictorLiwentao/lean-oeis-proofs), commit `41f7b2ba`, Oct 2026: `A003161.lean#L1717`, `A003162.lean#L115`).
   - **Our Verified Contribution:** An independent, unified, single-file pure-integer Lean `4.33.1` proof (`2,235` L, `51` proved decls, `0` `set_option`, `0` warnings; first-order WZ reduction to OEIS A112029 + `p`-adic block-coarsening induction) **plus conservative zero-double-counting Rust `nanoda_bin v0.4.33` dual-kernel verification** (**`Checked 15046 declarations with no errors`** for the deduplicated joint union of both theorems; individual runs `15,001` & `15,045` share `15,000` transitive declarations and are NOT double-counted!).
3. **Standing Carry-Forward Caveats:** `v2.33` opens `0` new upstream `lefttosolve` PRs, adds `0` new `teorth` world records, and adds `0` new MIPLIB closures. All prior-art credits (`A141057`: Epoch Research / Jack Burrus / Jensen Kohlmeyer & Liam Kruer / Wentao Li; `198a`: Ben Cohen / Luke Kabbash / Enzo Cage / R. Stong; `GraphConjecture100`: Kias Henry; `Brualdi`: Jon McBee DOI [`10.5281/zenodo.25108867`](https://doi.org/10.5281/zenodo.25108867) single-kernel with `0` Rust decls claimed and **Minc Problem 14 in general OPEN**; **Luca–Marques / Mandal–Mohan Question 1.20 strictly OPEN**) remain 100% intact.

Exact certified accounting delta from `v2.32` to `v2.33`:

| Certified Inventory Metric | `v2.32` | `v2.33` | Delta |
| :--- | ---: | ---: | ---: |
| Standalone Lean `4.33.1` modules (`lean4_modules/`) | `258` | **`265`** | **`+7`** (`#259`–`#265`) |
| Standalone Lean `4.33.1` zero-`sorry` lines *(CI `splitlines()`)* | `180,227` | **`190,481`** | **`+10,254`** (`+8,019` + `+2,235`) |
| Standalone Lean `4.33.1` proved declarations | `5,896` | **`6,216`** | **`+320`** (`+269` + `+51`) |
| Bundled upstream PR `.lean` files / lines | `120` / `163,065` | `120` / `163,065` | **`0`** |
| **Total `.lean` files / zero-`sorry` lines** | `378` / `343,292` | **`385` / `353,546`** | **`+7` / `+10,254`** |
| Unique live CI-green `lefttosolve` PRs (census `2026-12-25T09:42:16Z`) | `119 / 119` (`111` merged, `8` open) | `119 / 119` (`111` merged, `8` open) | **`0`** |
| `teorth/optimizationproblems` world records (`80` constants) | `100 / 100` | `100 / 100` | **`0`** |
| MIPLIB 2017 closures | `5` | `5` | **`0`** |
| **Cumulative Rust `nanoda_bin v0.4.33` dual-kernel declarations** | `261,914` | **`298,466`** | **`+36,552`** (`+21,506` + `+15,046` deduplicated union) |

*Conservative Rust `nanoda_bin` cumulative accounting (ZERO double-counting):* `212,807` (Wave-28 flagship PRs) + `14,953` (`#255` `A111035`) + `14,812` (`#256` `GraphConjecture100`) + `7,891` (`#257` `A141057`) + `11,451` (`#258` `GraphConjecture198a`) + `21,506` (`#259`–`#264` `arXiv:2408.13346`) + `15,046` (`#265` deduplicated joint union of `OeisA3161.conjecture` & `OeisA3162.conjecture`, instead of `15,001 + 15,045 = 30,046`) = **`298,466`** dual-kernel verified declarations (`0` errors). The `v2.27` Brualdi `7`-PR tree remains **explicitly single-kernel certified** (`0` Rust declarations claimed for it).

---

## 1. New Standalone Dual-Kernel Proof Suites (`#259`–`#265`)

### 1.1 Headline World-First Breakthrough (`#259`–`#264`): Ballantine–Beck–Merca Conjecture 1(ii) (`arXiv:2408.13346`)
New directory: [`lean4_modules/39_wave57_arxiv_2408_13346_ballantine_beck_merca/`](lean4_modules/39_wave57_arxiv_2408_13346_ballantine_beck_merca/) (`10` files: `6` modular `.lean` proofs + `4` receipts, `0` leaks, `-text` pinned in `.gitattributes`):
- `PartitionsE3Core.lean` (`2,788` L, `138,090` B, SHA-256 `15a88992...`, `68` proved decls; `1` benign `info: Try this: ring_nf` hint, `0` errs, `0` warns)
- `PartitionsE3Pentagonal.lean` (`1,140` L, `57,107` B, SHA-256 `b0a052f5...`, `18` proved decls, `2` anon `Decidable` instances at L219/L224)
- `PartitionsE3Tables.lean` (`1,286` L, `307,152` B, SHA-256 `42ef9feb...`, `95` proved decls; closes `40 ≤ n ≤ 133`)
- `PartitionsE3Small.lean` (`822` L, `44,283` B, SHA-256 `fa6a435c...`, `35` proved decls; closes `21 ≤ n ≤ 39`)
- `PartitionsE3Tail.lean` (`1,938` L, `104,884` B, SHA-256 `cf31b891...`, `52` proved decls; closes `n ≥ 134`)
- `PartitionsElementarySymmetric.lean` (`45` L, `2,054` B, SHA-256 `7e86a691...`, `1` proved decl: verbatim `Arxiv.«2408.13346».oddCount_three_ge_distinctCount_three`)
- **Engine 1 (Lean `4.33.1`):** All `6 / 6` modules freshly compiled in isolation (`497.12 s` total, `0` errors, `0` warnings), verbatim upstream defs (`pre`, `oddCount`, `distinctCount`) verified definitionally equal (`rfl`), `#print axioms` strictly `[propext, Classical.choice, Quot.sound]` ([`axioms_audit.txt`](lean4_modules/39_wave57_arxiv_2408_13346_ballantine_beck_merca/axioms_audit.txt)).
- **Engine 2 (Zero-Shared-Code Rust `nanoda_bin v0.4.33`):** `EXPORT_OK decls=21506 names=120666 levels=537 exprs=2256337` (`125,998,073` B, bit-identical SHA-256 `9c5e27228d40152ca2f29422e0c17900e963bb7f9cc22276cbd02b046818054c`), **`Checked 21506 declarations with no errors`** (`176.59 s`, `875.79` MiB peak RSS; [`nanoda_console.txt`](lean4_modules/39_wave57_arxiv_2408_13346_ballantine_beck_merca/nanoda_console.txt), [`dual_kernel_receipt.json`](lean4_modules/39_wave57_arxiv_2408_13346_ballantine_beck_merca/dual_kernel_receipt.json), [`README.md`](lean4_modules/39_wave57_arxiv_2408_13346_ballantine_beck_merca/README.md)).

### 1.2 Bonus Independent Dual-Kernel Formalization (`#265`): `OeisA3161.conjecture` & `OeisA3162.conjecture`
New directory: [`lean4_modules/40_wave57_oeis_a003161_a003162_supercongruences/`](lean4_modules/40_wave57_oeis_a003161_a003162_supercongruences/) (`5` files, `0` leaks, `-text` pinned in `.gitattributes`):
- [`OeisA3161_3162.lean`](lean4_modules/40_wave57_oeis_a003161_a003162_supercongruences/OeisA3161_3162.lean) — `2,235` L (`2,148` non-empty, `1,999` code), `117,427` B, SHA-256 `d6e1d83013b21a8aee4d58df67a445b662a00393b1471c4172e023d1e355063d`, `51` proved declarations (`2` public `theorem`s + `49` private `lemma`s) + `9` `def`s, `0` raw/stripped forbidden tokens.
- **Engine 1 (Lean `4.33.1`):** `EXIT=0`, `0` errors, `0` warnings (`138.65 s`), verbatim upstream defs & signatures verified (`rfl`), `#print axioms` strictly `[propext, Classical.choice, Quot.sound]` ([`axioms_audit.txt`](lean4_modules/40_wave57_oeis_a003161_a003162_supercongruences/axioms_audit.txt)).
- **Engine 2 (Zero-Shared-Code Rust `nanoda_bin v0.4.33`):** Deduplicated joint union `EXPORT_OK decls=15046 names=84591 levels=228 exprs=1307378` (`73,464,718` B, SHA-256 `b020ee5d...`), **`Checked 15046 declarations with no errors`** (`10.74 s`, `96.77` MiB RSS); individual cross-checks `OeisA3161.conjecture` (`15,001`, `cf5344aa...`) & `OeisA3162.conjecture` (`15,045`, `ee8aa499...`) both pass with `0` errors and are NOT double-counted ([`nanoda_console.txt`](lean4_modules/40_wave57_oeis_a003161_a003162_supercongruences/nanoda_console.txt), [`dual_kernel_receipt.json`](lean4_modules/40_wave57_oeis_a003161_a003162_supercongruences/dual_kernel_receipt.json), [`README.md`](lean4_modules/40_wave57_oeis_a003161_a003162_supercongruences/README.md)).

---

## 2. Archive Mechanics & Editorial Audit

- **New directories (`15` files, `-text` pinned in `.gitattributes`):** [`lean4_modules/39_wave57_arxiv_2408_13346_ballantine_beck_merca/`](lean4_modules/39_wave57_arxiv_2408_13346_ballantine_beck_merca/) (`10` files) and [`lean4_modules/40_wave57_oeis_a003161_a003162_supercongruences/`](lean4_modules/40_wave57_oeis_a003161_a003162_supercongruences/) (`5` files).
- **Renamed, with every internal pointer repointed (`0` stale `v2_32` pointers remain, `0` new broken links):** `lean4_modules/REVIEWER_INSTRUCTIONS_LEAN4_v2_32.md` → [`lean4_modules/REVIEWER_INSTRUCTIONS_LEAN4_v2_33.md`](lean4_modules/REVIEWER_INSTRUCTIONS_LEAN4_v2_33.md) · `audits_and_manifests/GITHUB_v2_32_PROVENANCE.json` → [`audits_and_manifests/GITHUB_v2_33_PROVENANCE.json`](audits_and_manifests/GITHUB_v2_33_PROVENANCE.json) · `audits_and_manifests/ZERO_SOURCE_LEAK_AUDIT_RECEIPT_GITHUB_v2_32.json` → [`audits_and_manifests/ZERO_SOURCE_LEAK_AUDIT_RECEIPT_GITHUB_v2_33.json`](audits_and_manifests/ZERO_SOURCE_LEAK_AUDIT_RECEIPT_GITHUB_v2_33.json).
- **Updated:** [`README.md`](README.md), [`README_VERIFY.md`](README_VERIFY.md), [`CITATION.cff`](CITATION.cff) (`2.33.0`, `2026-12-25`), [`.github/workflows/verify_archive_integrity.yml`](.github/workflows/verify_archive_integrity.yml) (`v2.33`, `265` standalone modules + `120` PR files = `385`), [`.gitattributes`](.gitattributes), and a fully regenerated [`audits_and_manifests/SHA256SUMS.txt`](audits_and_manifests/SHA256SUMS.txt) (`1,797` root entries across `1,798` tracked files + `369` MIPLIB = `2,166` exact SHA-256 hashes, verified on disk, on git blobs, and via `sha256sum -c`).
- **Fresh pre-query PR census snapshot `2026-12-25T09:42:16Z`:** `121` opened (`0` after), `111` merged, `8` open CI-green (all `8/8` latest check runs re-verified `completed / success` at current head), `2` self-closed superseded drafts (`#333194 → #333501`, `#335181 → #335227`), **`119 / 119` unique live CI-green with `100%` payload coverage** — identical to `v2.28`–`v2.32` in every column.
- **Editorial gate:** Independent 8-Gate Adversarial Hostile Referee **#63** (`8 / 8` ACCEPT (GO) on Pass 2 after Pass-1 catches & remediations: `R63-B1` [stale "open / Zhi-Wei Sun" docstring in `OeisA3161_3162.lean` corrected to Peter Bala + Wentao Li prior art], `R63-B2` [removed raw forbidden-token prose mentions across 4 docstrings + added explicit `n1ghtr1der365` / PR `#11798` attribution in `PartitionsElementarySymmetric.lean`], `R63-B3` [normalized CRLF → LF in 3 `.lean` files], conservative deduplicated joint union Rust `nanoda_bin` accounting [`15,046` vs `30,046`], fresh isolated full-suite rebuild & bit-identical NDJSON proof-DAG reproduction, exhaustive `n = 1..60` `d_3/o_3` verification confirming `n = 18` last failure / `n = 20` exact equality `60 = 60` / `21..60` strict hold, and `41/41` + `24/24` exact Python OEIS checks).

---

## 3. Carry-Forward Assets (`100%` Untouched)

Every carried-forward `.lean` file (`258` standalone + `120` PR = `378`), certificate, research note, methodology file, PDF, verifier and receipt from `v2.32` is **byte-identical**.

---

## 4. Citation

See [`CITATION.cff`](CITATION.cff). Zenodo concept DOI [`10.5281/zenodo.25161966`](https://doi.org/10.5281/zenodo.25161966). **Zero proprietary source code is included.**
