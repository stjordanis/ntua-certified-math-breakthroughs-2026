# Release Notes — `v2.36`: Dual-Kernel Lean `4.33.1` + Rust `nanoda_bin v0.4.33` Tier-2 Structural Advance on Lužar–Soták Problem 5.2 (`Arxiv.«2511.02892».homogeneous_colouring_bridgeless`, Certified `22 ≤ N` via `G22 = Star + 3 * Prism3`, `+1` Standalone Module `#268`, `+793` Lines, `+37` Proved Declarations, `+4,722` Rust-Checked Declarations → **`317,592` Cumulative Rust `nanoda_bin` Declarations**)

**Author:** Stylianos Iordanis — Ph.D. Candidate & Researcher, Laboratory for Maritime Transport (LMT), National Technical University of Athens (NTUA · [`stjordanis@mail.ntua.gr`](mailto:stjordanis@mail.ntua.gr)) · ORCID [`0000-0002-1217-5591`](https://orcid.org/0000-0002-1217-5591)
**Date:** 26 December 2026 · **Parent release:** [`v2.35`](RELEASE_NOTES_v2.35.md) (release commit `7d39b265` / CI Run [`51883636067`](https://github.com/stjordanis/ntua-certified-math-breakthroughs-2026/actions/runs/51883636067) `success`, `9 / 9` steps, `run_attempt = 1`, `41 / 41` CI-green releases)

---

## :warning: Strict `MATH-INV-01` Tier-2 Classification & 5-Channel R65 Novelty Summary — Read First

1. **NEW `v2.36` TIER-2 STRUCTURAL ADVANCE — Lužar–Soták Problem 5.2 (`Arxiv.«2511.02892».homogeneous_colouring_bridgeless` · Module `#268`):**
   - **Strict Epistemic Classification (`MATH-INV-01`):** **Tier 2 — Certified Structural Lemmas + Certified 22-Vertex Connected Bridgeless Cubic Obstruction Witness (`22 ≤ N`)**. **Lužar–Soták Problem 5.2 itself remains STRICTLY OPEN** (this release does NOT prove or disprove finiteness of connected bridgeless cubic obstructions).
   - **100% 5-Channel R65-Clean Open Target (`2026-12-26`, `0` Prior Lean Formalizations Worldwide):**
     - **Live `google-deepmind/formal-conjectures` `main` (`ba098c2f`):** `FormalConjectures/Arxiv/2511.02892/HomogeneousColouring.lean` remains `@[category research open, AMS 5]` on both `homogeneous_colouring_four` and `homogeneous_colouring_bridgeless` (untouched since PR `#9434`, `2026-12-12`; `0` proof, disproof, or bound PRs).
     - **GitHub-Wide & Literature Audit:** `0` repositories and `0` Lean 4 formalizations exist anywhere on GitHub. Explicitly cites **Borut Lužar & Roman Soták** ([`arXiv:2511.02892`](https://arxiv.org/abs/2511.02892), Problems 5.1 & 5.2, Nov 2025), **Mária Janicová, Tomáš Madaras, Roman Soták, & Borut Lužar** (*Ars Mathematica Contemporanea* 12(2) (2017), 351–360), **Rong-Xia Hao, Jianbing Liu, & Federico Romaniello** ([`arXiv:2611.16649`](https://arxiv.org/abs/2611.16649), Nov 2026 — resolving only the cubic bipartite case of Problem 5.1, $3 \le \chi_h^{(2)}(G) \le 4$), and prior computational logs on **`unsolvedscience.org`** (which exhaustively searched connected simple cubic graphs only through $n \le 16$ — listing $K_4$, three 10-vertex graphs, `GP(7, 2)` on 14 vertices, and one 16-vertex graph — plus 130,045 random cubic graphs on 16–40 vertices, finding no 22-vertex bridgeless obstruction and zero Lean formalizations).
   - **Headline Dual-Kernel Certified Contributions (`Lean 4.33.1` + Rust `nanoda_bin v0.4.33`):**
     1. **Certified 22-Vertex Connected Bridgeless Cubic Obstruction `G22` (`Star + 3 * Prism3`) → `22 ≤ N`:** Certifies that `G22` (a 4-vertex star core $\{0, 1, 2, 3\}$ centered at `1` with three 6-vertex `Prism3-(tri)` gadgets connecting `(0, 2)`, `(0, 3)`, and `(2, 3)` — `22` vertices, `33` edges, `3`-regular, connected, `0` bridges, `0` cut vertices) has **no 2-homogeneous proper colouring in any colour type $\alpha$**, proving **`22 ≤ N`** for every threshold `N` satisfying the exact verbatim upstream statement (`homogeneous_colouring_bridgeless_threshold_ge_22`, `rfl`-aligned with live `ba098c2f`).
     2. **Unified 4-Member Obstruction Hierarchy (`G4`, `G10`, `G16`, `G22`):** Unifies orders $4 + 6m \in \{4, 10, 16, 22\}$ as `Star(4v) + (3 - m) edges + m * Prism3-(tri)` ($m \in \{0, 1, 2, 3\}$), all proved via zero-enumeration gadget algebra (`prism3_gadget_neq` + `star_three_neq_no_2hom`).
     3. **Universal Cubic 2-Homogeneity Gadget Algebra & Universal Freedom Lemma (`two_terminal_no_forced_outer_eq`):** Proves `diamond_gadget_eq` ($K_4 - e$ forces $c(s) = c(t)$), `prism3_gadget_neq` (`Prism3-(tri)` forces $c(u) \ne c(v)$ and $c(a) \ne c(b)$), `star_three_prisms_no_2hom`, and **`two_terminal_no_forced_outer_eq`** (proving why no 2-terminal cubic gadget of any size can force equal outer boundary colours $c(u) = c(v)$, explaining the structural obstruction to naive 2-terminal infinite chains).
     4. **Zero-Shared-Code Rust `nanoda_bin v0.4.33` Dual-Kernel Certification:** **`Checked 4722 declarations with no errors`** (`3.12 s` / `2.99 s` cold Referee #66 re-checks, `86.5` MiB peak RSS `<< 2,048` MiB cap; bit-identical 24-decl NDJSON SHA-256 `d2251871...`), lifting the archive's cumulative Rust `nanoda_bin` dual-kernel total from `312,870` to **`317,592` declarations** (`0` errors, `0` double-counting).
2. **Standing Carry-Forward Caveats:** `v2.36` opens `0` new upstream `lefttosolve` PRs, adds `0` new `teorth` world records, and adds `0` new MIPLIB closures (`ns1690781` global optimality remains explicitly in progress and NOT Closure #6). All prior-art credits (`Erdos811.cliques_conjecture`: Kenta Kitamura & Ansatz / Zhang et al., **general Erdős #811 strictly OPEN**; `SandsSauerWoodrow.rainbow_cycle`: Jose Antonio Ponce Cerón & `AccelerateHumanity/open-math-swarm`, **3-colour `sands_sauer_woodrow` strictly OPEN**; `arXiv:2408.13346`: `n1ghtr1der365` / PR `#11798`; `A003161`/`A003162`: Peter Bala & Wentao Li; `A141057`: Epoch Research / Jack Burrus / Jensen Kohlmeyer & Liam Kruer / Wentao Li; `198a`: Ben Cohen / Luke Kabbash / Enzo Cage / R. Stong; `GraphConjecture100`: Kias Henry; `Brualdi`: Jon McBee DOI [`10.5281/zenodo.25108867`](https://doi.org/10.5281/zenodo.25108867) single-kernel with `0` Rust decls claimed and **Minc Problem 14 in general OPEN**; **Luca–Marques / Mandal–Mohan Question 1.20 strictly OPEN**) remain 100% intact.

Exact certified accounting delta from `v2.35` to `v2.36`:

| Certified Inventory Metric | `v2.35` | `v2.36` | Delta |
| :--- | ---: | ---: | ---: |
| Standalone Lean `4.33.1` modules (`lean4_modules/`) | `267` | **`268`** | **`+1`** (`#268`) |
| Standalone Lean `4.33.1` zero-`sorry` lines *(CI `splitlines()`)* | `192,880` | **`193,673`** | **`+793`** |
| Standalone Lean `4.33.1` proved declarations | `6,287` | **`6,324`** | **`+37`** |
| Bundled upstream PR `.lean` files / lines | `120` / `163,065` | `120` / `163,065` | **`0`** |
| **Total `.lean` files / zero-`sorry` lines** | `387` / `355,945` | **`388` / `356,738`** | **`+1` / `+793`** |
| Unique live CI-green `lefttosolve` PRs (census `2026-12-25T10:30:29Z`) | `119 / 119` (`111` merged, `8` open) | `119 / 119` (`111` merged, `8` open) | **`0`** |
| `teorth/optimizationproblems` world records (`80` constants) | `100 / 100` | `100 / 100` | **`0`** |
| MIPLIB 2017 closures | `5` | `5` | **`0`** |
| **Cumulative Rust `nanoda_bin v0.4.33` dual-kernel declarations** | `312,870` | **`317,592`** | **`+4,722`** |

*Conservative Rust `nanoda_bin` cumulative accounting (ZERO double-counting):* `212,807` (Wave-28 flagship PRs) + `14,953` (`#255` `A111035`) + `14,812` (`#256` `GraphConjecture100`) + `7,891` (`#257` `A141057`) + `11,451` (`#258` `GraphConjecture198a`) + `21,506` (`#259`–`#264` `arXiv:2408.13346`) + `15,046` (`#265` deduplicated joint union of `OeisA3161.conjecture` & `OeisA3162.conjecture`) + `4,086` (`#266` `SandsSauerWoodrowRainbowCycle`) + `10,318` (`#267` `Erdos811CliquesConjecture`) + `4,722` (`#268` `HomogeneousColouringObstructions`) = **`317,592`** dual-kernel verified declarations (`0` errors). The `v2.27` Brualdi `7`-PR tree remains **explicitly single-kernel certified** (`0` Rust declarations claimed for it).

---

## 1. New Standalone Dual-Kernel Module (`#268`): `HomogeneousColouringObstructions.lean`

New directory: [`lean4_modules/43_wave59_arxiv2511_02892_homogeneous_colouring/`](lean4_modules/43_wave59_arxiv2511_02892_homogeneous_colouring/) (`5` files, `0` leaks, `-text` pinned in `.gitattributes`):
- [`HomogeneousColouringObstructions.lean`](lean4_modules/43_wave59_arxiv2511_02892_homogeneous_colouring/HomogeneousColouringObstructions.lean) — `793` L (`697` non-empty, `607` code), `37,318` B, SHA-256 `89a3afa0cadcb071f014b2f4cd2b8bddff74d821df3e458a6e7c966b3e462e2c`, `37` proved declarations (`27` public `theorem`s + `10` private `lemma`s) + `26` `def`s (`6` public + `20` private) + `5` `instance`s (`4` public anonymous + `1` private named), `0` raw/stripped forbidden tokens, `0` CRLF.
- **Engine 1 (Lean `4.33.1`):** Fresh cold compile `EXIT=0`, `0` errors, `0` warnings under `-D warningAsError=true` (`32.38 s`, bit-identical `.olean` SHA-256 `60d29942...`); Gate 1 verbatim live upstream `rfl` check (`ba098c2f`, `39.84 s`, `rc = 0`); `#print axioms` on all `27 / 27` public theorems strictly `⊆ {propext, Classical.choice, Quot.sound}` ([`axioms_audit.txt`](lean4_modules/43_wave59_arxiv2511_02892_homogeneous_colouring/axioms_audit.txt)).
- **Engine 2 (Zero-Shared-Code Rust `nanoda_bin v0.4.33`):** `EXPORT_OK decls=4722 names=29096 levels=90 exprs=326182` (`18,852,397` B, bit-identical 24-decl SHA-256 `d2251871...`, all-27-decl SHA-256 `c0958863...`), **`Checked 4722 declarations with no errors`** (`3.12 s` / `2.99 s` cold Referee #66 re-checks, `86.5` MiB peak RSS; [`nanoda_console.txt`](lean4_modules/43_wave59_arxiv2511_02892_homogeneous_colouring/nanoda_console.txt), [`dual_kernel_receipt.json`](lean4_modules/43_wave59_arxiv2511_02892_homogeneous_colouring/dual_kernel_receipt.json), [`README.md`](lean4_modules/43_wave59_arxiv2511_02892_homogeneous_colouring/README.md)).

---

## 2. Archive Mechanics & Editorial Audit

- **New directory (`5` files, `-text` pinned in `.gitattributes`):** [`lean4_modules/43_wave59_arxiv2511_02892_homogeneous_colouring/`](lean4_modules/43_wave59_arxiv2511_02892_homogeneous_colouring/) (`5` files).
- **Renamed, with every internal pointer repointed (`0` stale `v2_35` pointers remain, `0` new broken links):** `lean4_modules/REVIEWER_INSTRUCTIONS_LEAN4_v2_35.md` → [`lean4_modules/REVIEWER_INSTRUCTIONS_LEAN4_v2_36.md`](lean4_modules/REVIEWER_INSTRUCTIONS_LEAN4_v2_36.md) · `audits_and_manifests/GITHUB_v2_35_PROVENANCE.json` → [`audits_and_manifests/GITHUB_v2_36_PROVENANCE.json`](audits_and_manifests/GITHUB_v2_36_PROVENANCE.json) · `audits_and_manifests/ZERO_SOURCE_LEAK_AUDIT_RECEIPT_GITHUB_v2_35.json` → [`audits_and_manifests/ZERO_SOURCE_LEAK_AUDIT_RECEIPT_GITHUB_v2_36.json`](audits_and_manifests/ZERO_SOURCE_LEAK_AUDIT_RECEIPT_GITHUB_v2_36.json).
- **Updated:** [`README.md`](README.md), [`README_VERIFY.md`](README_VERIFY.md), [`CITATION.cff`](CITATION.cff) (`2.36.0`, `2026-12-26`), [`.github/workflows/verify_archive_integrity.yml`](.github/workflows/verify_archive_integrity.yml) (`v2.36`, `268` standalone modules + `120` PR files = `388`), [`.gitattributes`](.gitattributes), and a fully regenerated [`audits_and_manifests/SHA256SUMS.txt`](audits_and_manifests/SHA256SUMS.txt) (`1,815` root entries across `1,816` tracked files + `369` MIPLIB = `2,184` exact SHA-256 hashes, verified on disk, on git blobs, and via `sha256sum --strict --quiet -c`).
- **Editorial gate:** Independent 8-Gate Adversarial Hostile Referee **#66** (`8 / 8` ACCEPT (GO) on Pass 1: verified live `ba098c2f` verbatim character + `rfl` alignment, independent 5-channel R65 live GitHub REST API + primary-source arXiv LaTeX (`2511.02892` `Luzar.tex`, `2611.16649`) + `unsolvedscience.org` audit, independent from-scratch Python canonical arbitrary-colour backtracking across `G4`/`G10`/`G16`/`G22` (`320,627` nodes on `G22`), `0` raw & comment-stripped forbidden tokens across all `13` tokens, cold Lean `4.33.1` rebuild with `#print axioms` on ALL `27/27` public theorems, cold Rust `nanoda_bin v0.4.33` reproduction of `4,722` declarations with bit-identical 24-decl NDJSON SHA-256 `d2251871...`, and full `1,816`-file zero-leak + `sha256sum` replay).

---

## 3. Carry-Forward Assets (`100%` Untouched)

Every carried-forward `.lean` file (`267` standalone + `120` PR = `387`), certificate, research note, methodology file, PDF, verifier and receipt from `v2.35` is **byte-identical**.

---

## 4. Citation

See [`CITATION.cff`](CITATION.cff). Zenodo concept DOI [`10.5281/zenodo.25161966`](https://doi.org/10.5281/zenodo.25161966). **Zero proprietary source code is included.**
