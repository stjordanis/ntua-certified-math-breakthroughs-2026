# Release Notes — `v2.34`: Independent Dual-Kernel Pure-Kernel Lean `4.33.1` + Rust `nanoda_bin v0.4.33` Disproof of Matt DeVos's Rainbow Directed Cycle Question (`SandsSauerWoodrow.sands_sauer_woodrow.variants.rainbow_cycle`, `+1` Standalone Module `#266`, `+321` Lines, `+13` Proved Declarations, `+4,086` Rust-Checked Declarations → **`302,552` Cumulative Rust `nanoda_bin` Declarations** — Crossing `300,000+`!)

**Author:** Stylianos Iordanis — Ph.D. Candidate & Researcher, Laboratory for Maritime Transport (LMT), National Technical University of Athens (NTUA · [`stjordanis@mail.ntua.gr`](mailto:stjordanis@mail.ntua.gr)) · ORCID [`0000-0002-1217-5591`](https://orcid.org/0000-0002-1217-5591)
**Date:** 25 December 2026 · **Parent release:** [`v2.33`](RELEASE_NOTES_v2.33.md) (live commit `7b7f75bd`, CI Run [`51769353651`](https://github.com/stjordanis/ntua-certified-math-breakthroughs-2026/actions/runs/51769353651) `success`, `9 / 9` steps, `run_attempt = 1`, `39 / 39` consecutive first-pass CI-green streak)

---

## :warning: Strict `MATH-INV-01` Honest Prior-Art Attribution & Milestone Summary — Read First

1. **INDEPENDENT DUAL-KERNEL DISPROOF — Matt DeVos's 2008 Rainbow Directed Cycle Question (`SandsSauerWoodrow.sands_sauer_woodrow.variants.rainbow_cycle` · Module `#266`):**
   - **Live Upstream Status (`2026-12-25`, `google-deepmind/formal-conjectures` `main` `b8e02458`):** Still marked **`@[category research open, question, AMS 5]`** with `0` upstream PRs and `0` Open Problem Garden comments.
   - **Explicit Prior-Art Credit (NO "world-first disproof" claim):** Our live Hostile Referee #64 GitHub-wide code search identified **two prior public single-kernel Lean 4 refutations** of the exact same formal statement using an isomorphic 6-vertex, 4-coloured tournament:
     1. **Jose Antonio Ponce Cerón** ([`jose-ponce-1/ssw-rainbow-cycle-lean`](https://github.com/jose-ponce-1/ssw-rainbow-cycle-lean), created `2026-12-24T15:47:39Z`, Lean `4.36.0`) — **earliest public Lean 4 refutation found**.
     2. **`AccelerateHumanity/open-math-swarm`** ([`results/SandsSauerWoodrow-sands-sauer-woodrow-variants-rainbow-cycle/`](https://github.com/AccelerateHumanity/open-math-swarm/tree/fb800ff3ed544fe1ba0cde8eaec08bb3a7523684/results/SandsSauerWoodrow-sands-sauer-woodrow-variants-rainbow-cycle), commit `2cf26efe`, `2026-12-25T07:06:22Z`) — independent single-kernel Lean 4 refutation crediting Jose Antonio Ponce Cerón.
     3. The underlying 6-vertex, 4-coloured tournament isomorphism class had also appeared earlier (without remark on longer rainbow cycles) in [`vibemathing/problem-opg-1808-monochromatic-reachability#8`](https://github.com/vibemathing/problem-opg-1808-monochromatic-reachability/pull/8) (`2026-09-06`) and **K. Buehler** ([`kbuehler17/ssw-four-colours-lean`](https://github.com/kbuehler17/ssw-four-colours-lean), `PALOMAR-2026-12-21-000079`, `2026-12-20`), differing in **exactly 1 arc colour** from **Galeana-Sánchez & Rojas-Monroy** (`2004`, whose `FourColours.G` contains the rainbow directed 4-cycle `0 →₀ 1 →₁ 2 →₃ 5 →₂ 0`).
   - **Our Genuine Verified Contribution:** Delivers an **independent, bitmask-closed, pure-kernel Lean `4.33.1` refutation** (`321` lines, `13` proved declarations, `0` `sorry`, `0` `admit`, `0` `native_decide`, `0` `set_option`, `0` errors, `0` warnings; `#print axioms` strictly `[propext, Classical.choice, Quot.sound]`; verbatim upstream `rfl` check against live `b8e02458`) **AND the first zero-shared-code dual-kernel certification via Rust `nanoda_bin v0.4.33`** (**`Checked 4086 declarations with no errors`**, `1.44 s`, `39.59` MiB peak RSS; bit-identical NDJSON SHA-256 `bed99fc2...`), lifting the archive's cumulative Rust `nanoda_bin` dual-kernel total past `300,000` to **`302,552` declarations** (`0` errors, `0` double-counting)!
   - **Strict Epistemic Tiering (`MATH-INV-01` & `R64-B3`):** The `n = 6, C = 4` counterexample disproof is **Tier 1 (Dual-Kernel Certified General Disproof)**. Vertex-minimality (`n = 5, C = 4` `UNSATISFIABLE` confirmed via independent `kissat` without symmetry breaking in `1.56 s` / `1.71 s`) is **NOT** formalized inside Lean and is reported strictly as separate computational SAT evidence. The original **3-colour Sands–Sauer–Woodrow conjecture (`sands_sauer_woodrow`) remains strictly OPEN**.
2. **Standing Carry-Forward Caveats:** `v2.34` opens `0` new upstream `lefttosolve` PRs, adds `0` new `teorth` world records, and adds `0` new MIPLIB closures. All prior-art credits (`arXiv:2408.13346`: `n1ghtr1der365` / PR `#11798` asymptotic `n ≥ 100,000` + external Python; `A003161`/`A003162`: Peter Bala & Wentao Li; `A141057`: Epoch Research / Jack Burrus / Jensen Kohlmeyer & Liam Kruer / Wentao Li; `198a`: Ben Cohen / Luke Kabbash / Enzo Cage / R. Stong; `GraphConjecture100`: Kias Henry; `Brualdi`: Jon McBee DOI [`10.5281/zenodo.25108867`](https://doi.org/10.5281/zenodo.25108867) single-kernel with `0` Rust decls claimed and **Minc Problem 14 in general OPEN**; **Luca–Marques / Mandal–Mohan Question 1.20 strictly OPEN**) remain 100% intact.

Exact certified accounting delta from `v2.33` to `v2.34`:

| Certified Inventory Metric | `v2.33` | `v2.34` | Delta |
| :--- | ---: | ---: | ---: |
| Standalone Lean `4.33.1` modules (`lean4_modules/`) | `265` | **`266`** | **`+1`** (`#266`) |
| Standalone Lean `4.33.1` zero-`sorry` lines *(CI `splitlines()`)* | `190,481` | **`190,802`** | **`+321`** |
| Standalone Lean `4.33.1` proved declarations | `6,216` | **`6,229`** | **`+13`** |
| Bundled upstream PR `.lean` files / lines | `120` / `163,065` | `120` / `163,065` | **`0`** |
| **Total `.lean` files / zero-`sorry` lines** | `385` / `353,546` | **`386` / `353,867`** | **`+1` / `+321`** |
| Unique live CI-green `lefttosolve` PRs (census `2026-12-25T10:30:29Z`) | `119 / 119` (`111` merged, `8` open) | `119 / 119` (`111` merged, `8` open) | **`0`** |
| `teorth/optimizationproblems` world records (`80` constants) | `100 / 100` | `100 / 100` | **`0`** |
| MIPLIB 2017 closures | `5` | `5` | **`0`** |
| **Cumulative Rust `nanoda_bin v0.4.33` dual-kernel declarations** | `298,466` | **`302,552`** | **`+4,086`** |

*Conservative Rust `nanoda_bin` cumulative accounting (ZERO double-counting):* `212,807` (Wave-28 flagship PRs) + `14,953` (`#255` `A111035`) + `14,812` (`#256` `GraphConjecture100`) + `7,891` (`#257` `A141057`) + `11,451` (`#258` `GraphConjecture198a`) + `21,506` (`#259`–`#264` `arXiv:2408.13346`) + `15,046` (`#265` deduplicated joint union of `OeisA3161.conjecture` & `OeisA3162.conjecture`) + `4,086` (`#266` `SandsSauerWoodrowRainbowCycle`) = **`302,552`** dual-kernel verified declarations (`0` errors). The `v2.27` Brualdi `7`-PR tree remains **explicitly single-kernel certified** (`0` Rust declarations claimed for it).

---

## 1. New Standalone Dual-Kernel Module (`#266`): `SandsSauerWoodrowRainbowCycle.lean`

New directory: [`lean4_modules/41_wave57_sands_sauer_woodrow_rainbow_cycle/`](lean4_modules/41_wave57_sands_sauer_woodrow_rainbow_cycle/) (`5` files, `0` leaks, `-text` pinned in `.gitattributes`):
- [`SandsSauerWoodrowRainbowCycle.lean`](lean4_modules/41_wave57_sands_sauer_woodrow_rainbow_cycle/SandsSauerWoodrowRainbowCycle.lean) — `321` L (`280` non-empty, `230` code), `13,656` B, SHA-256 `ee505182e55688af6d51da544993253da5a4516cfe61043da8054791579f33eb`, `13` proved declarations (`6` public `theorem`s + `7` private `theorem`s) + `14` `def`s (`10` public + `4` private), `0` raw/stripped forbidden tokens.
- **Engine 1 (Lean `4.33.1`):** Fresh isolated compile `EXIT=0`, `0` errors, `0` warnings (`19.75 s`); Gate 1 verbatim live upstream `rfl` check (`b8e02458`, `39.22 s`, `rc = 0`); `#print axioms` strictly `[propext, Classical.choice, Quot.sound]` ([`axioms_audit.txt`](lean4_modules/41_wave57_sands_sauer_woodrow_rainbow_cycle/axioms_audit.txt)).
- **Engine 2 (Zero-Shared-Code Rust `nanoda_bin v0.4.33`):** `EXPORT_OK decls=4086 names=26669 levels=71 exprs=283393` (`16,427,446` B, bit-identical SHA-256 `bed99fc28b6b8e4618de54865044ff6a1056f5489acc73b97bec43ae11e55fdd`), **`Checked 4086 declarations with no errors`** (`1.44 s` / `0:01.27` wall, `39.59` MiB peak RSS; [`nanoda_console.txt`](lean4_modules/41_wave57_sands_sauer_woodrow_rainbow_cycle/nanoda_console.txt), [`dual_kernel_receipt.json`](lean4_modules/41_wave57_sands_sauer_woodrow_rainbow_cycle/dual_kernel_receipt.json), [`README.md`](lean4_modules/41_wave57_sands_sauer_woodrow_rainbow_cycle/README.md)).

---

## 2. Archive Mechanics & Editorial Audit

- **New directory (`5` files, `-text` pinned in `.gitattributes`):** [`lean4_modules/41_wave57_sands_sauer_woodrow_rainbow_cycle/`](lean4_modules/41_wave57_sands_sauer_woodrow_rainbow_cycle/) (`5` files).
- **Renamed, with every internal pointer repointed (`0` stale `v2_33` pointers remain, `0` new broken links):** `lean4_modules/REVIEWER_INSTRUCTIONS_LEAN4_v2_33.md` → [`lean4_modules/REVIEWER_INSTRUCTIONS_LEAN4_v2_34.md`](lean4_modules/REVIEWER_INSTRUCTIONS_LEAN4_v2_34.md) · `audits_and_manifests/GITHUB_v2_33_PROVENANCE.json` → [`audits_and_manifests/GITHUB_v2_34_PROVENANCE.json`](audits_and_manifests/GITHUB_v2_34_PROVENANCE.json) · `audits_and_manifests/ZERO_SOURCE_LEAK_AUDIT_RECEIPT_GITHUB_v2_33.json` → [`audits_and_manifests/ZERO_SOURCE_LEAK_AUDIT_RECEIPT_GITHUB_v2_34.json`](audits_and_manifests/ZERO_SOURCE_LEAK_AUDIT_RECEIPT_GITHUB_v2_34.json).
- **Updated:** [`README.md`](README.md), [`README_VERIFY.md`](README_VERIFY.md), [`CITATION.cff`](CITATION.cff) (`2.34.0`, `2026-12-25`), [`.github/workflows/verify_archive_integrity.yml`](.github/workflows/verify_archive_integrity.yml) (`v2.34`, `266` standalone modules + `120` PR files = `386`), [`.gitattributes`](.gitattributes), and a fully regenerated [`audits_and_manifests/SHA256SUMS.txt`](audits_and_manifests/SHA256SUMS.txt) (`1,803` root entries across `1,804` tracked files + `369` MIPLIB = `2,172` exact SHA-256 hashes, verified on disk, on git blobs, and via `sha256sum -c`).
- **Fresh pre-query PR census snapshot `2026-12-25T10:30:29Z`:** `121` opened (`0` after), `111` merged, `8` open CI-green (all `8/8` latest check runs re-verified `completed / success` at current head), `2` self-closed superseded drafts (`#333194 → #333501`, `#335181 → #335227`), **`119 / 119` unique live CI-green with `100%` payload coverage** — identical to `v2.28`–`v2.33` in every column.
- **Editorial gate:** Independent 8-Gate Adversarial Hostile Referee **#64** (`8 / 8` ACCEPT (GO) on Pass 2 after Pass-1 catches & remediations: `R64-B1` [live GitHub-wide code search uncovered prior public single-kernel Lean 4 refutations by Jose Antonio Ponce Cerón `jose-ponce-1/ssw-rainbow-cycle-lean` (Dec 24, 2026 15:47 UTC) and `AccelerateHumanity/open-math-swarm` (Dec 25, 2026 07:06 UTC) plus earlier tournament-class appearances in `vibemathing#8` & `kbuehler17/ssw-four-colours-lean`; retracted all "world-first disproof" claims and credited all prior authors accurately while verifying the first zero-shared-code Rust `nanoda_bin v0.4.33` dual-kernel certification], `R64-B2` [removed raw forbidden-token prose mentions on L33 of `SandsSauerWoodrowRainbowCycle.lean` achieving `0` raw & `0` comment-stripped hits across all 13 forbidden tokens], `R64-B3` [explicitly separated Tier-1 dual-kernel `n = 6` Lean/Rust disproof from separate `kissat` no-symmetry-breaking `n = 5` UNSAT computational evidence], fresh isolated Lean `4.33.1` + Gate 1 `rfl` + Rust `nanoda_bin` re-verification reproducing bit-identical NDJSON SHA-256 `bed99fc2...`, independent from-scratch Python verifier confirming 0 rainbow cycles across lengths 3–6, exact BFS reachability, GR04 rainbow 4-cycle, and exact graph isomorphisms).

---

## 3. Carry-Forward Assets (`100%` Untouched)

Every carried-forward `.lean` file (`265` standalone + `120` PR = `385`), certificate, research note, methodology file, PDF, verifier and receipt from `v2.33` is **byte-identical**.

---

## 4. Citation

See [`CITATION.cff`](CITATION.cff). Zenodo concept DOI [`10.5281/zenodo.25161966`](https://doi.org/10.5281/zenodo.25161966). **Zero proprietary source code is included.**
