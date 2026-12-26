# Release Notes — `v2.37`: Dual-Kernel Lean `4.33.1` + Rust `nanoda_bin v0.4.33` Tier-2 Certification of Girth-5 Obstruction `GP(7, 2)`, Complete Diamond-Free Order-10 Multiplicity (`G10a`/`G10b`/`G10c`), & Multi-Terminal Propagator Algebra on Lužar–Soták Problems 5.1 & 5.2 (`arXiv:2511.02892`, `+1` Standalone Module `#269`, `+1,868` Lines, `+56` Proved Declarations, `+5,041` Rust-Checked Declarations → **`322,633` Cumulative Rust `nanoda_bin` Declarations**)

**Author:** Stylianos Iordanis — Ph.D. Candidate & Researcher, Laboratory for Maritime Transport (LMT), National Technical University of Athens (NTUA · [`stjordanis@mail.ntua.gr`](mailto:stjordanis@mail.ntua.gr)) · ORCID [`0000-0002-1217-5591`](https://orcid.org/0000-0002-1217-5591)
**Date:** 26 December 2026 · **Parent release:** [`v2.36`](RELEASE_NOTES_v2.36.md) (release commit `f6d13e7b` / CI Run [`51895282279`](https://github.com/stjordanis/ntua-certified-math-breakthroughs-2026/actions/runs/51895282279) `success`, `9 / 9` steps, `run_attempt = 1`, `42 / 42` CI-green releases)

---

## :warning: Strict `MATH-INV-01` Tier-2 Classification & 5-Channel R65 Novelty Summary — Read First

1. **NEW `v2.37` TIER-2 STRUCTURAL ADVANCE — Lužar–Soták Problems 5.1 & 5.2 (`Arxiv.«2511.02892».Track9` · Module `#269`, Strictly Disjoint from `v2.36` Module `#268` `G22`):**
   - **Strict Epistemic Classification (`MATH-INV-01`):** **Tier 2 — World-First Dual-Kernel Machine-Checked Certification of the Girth-5 Triangle-Free Obstruction `GP(7, 2)` (`Fin 14`), Complete Pairwise Non-Isomorphic Diamond-Free Order-10 Multiplicity (`G10a`, `G10b`, `G10c`), and Arbitrary-Arity Multi-Terminal / 3-Terminal `L21` Propagator Algebra**. **Lužar–Soták Problems 5.1 (`homogeneous_colouring_four`) and 5.2 (`homogeneous_colouring_bridgeless`) remain STRICTLY OPEN** (no Tier-1 proof or disproof of the global conjectures is claimed).
   - **100% 5-Channel R65-Clean Open Target & Honest Scholarly Attribution (`2026-12-26`, `0` Third-Party Lean 4 Formalizations Worldwide):**
     - **Live `google-deepmind/formal-conjectures` `main` (`685248b9`):** `FormalConjectures/Arxiv/2511.02892/HomogeneousColouring.lean` remains `@[category research open, AMS 5]` on both `homogeneous_colouring_four` and `homogeneous_colouring_bridgeless` (untouched since addition PR `#9434`; `0` proof, disproof, or bound PRs).
     - **GitHub-Wide & Primary-Source Literature Audit:** `0` third-party Lean 4 formalizations and `0` proof repositories exist anywhere on GitHub. Explicitly cites: **Borut Lužar & Roman Soták** ([`arXiv:2511.02892`](https://arxiv.org/abs/2511.02892), Problems 5.1 & 5.2, Nov 2025); **Mária Janicová, Tomáš Madaras, Roman Soták, & Borut Lužar** (*Ars Mathematica Contemporanea* 12(2) (2017), 351–360); **Rong-Xia Hao, Jianbing Liu, & Federico Romaniello** ([`arXiv:2611.16649`](https://arxiv.org/abs/2611.16649), Nov 2026 — resolving only cubic bipartite Problem 5.1); prior $n \le 16$ computational & informal prior art on **`unsolvedscience.org`** and **Sarvesh Kapre** ([`sarveshkapre/math-frontier/problems/luzar-sotak-conjecture`](https://github.com/sarveshkapre/math-frontier/tree/main/problems/luzar-sotak-conjecture), Nov 26, 2026 — informal written Markdown notes & Python exact-cover scripts for $GP(n, 2)$ / $GP(7, 2)$ and an $n \le 16$ / 8,800-graph census, verified `0` `.lean` files); and our own companion **`v2.36` module `#268` (`G22`, certified `22 ≤ N`)**.
   - **Headline Dual-Kernel Certified Contributions (`Lean 4.33.1` + Rust `nanoda_bin v0.4.33`):**
     1. **World-First Dual-Kernel Machine-Checked Girth-5 Triangle-Free Obstruction `GP72 = GP(7, 2)` (`Fin 14`):** Certifies `Connected`, `IsRegularOfDegree 3`, `IsBridgeless`, `CliqueFree 3`, `IsFourCycleFree`, `IsDiamondFree`, explicit 5-cycle `0-1-2-9-7-0` (exact girth `5`), and pure-kernel refutation `GP72_no_2hom` over **arbitrary** colour alphabets `α` (`0` `native_decide`) — proving `exists_girthFive_bridgeless_cubic_no_2hom` (formally refuting the triangle-free and girth-5 bridgeless cubic sub-conjectures) and `homogeneous_colouring_bridgeless_girthFive_threshold_ge_14`.
     2. **Complete Certified Order-10 Multiplicity & Diamond-Free Witnesses (`G10a`, `G10b`, `G10c`):** Certifies both diamond-free order-10 obstructions `G10b` (`2` disjoint triangles, `0` diamonds) and `G10c` (`1` triangle, `0` diamonds) over arbitrary colour alphabets `α`, and proves `orderedTriangleCount_iso_invariant` (`18`, `12`, `6`) to establish `IsEmpty (G10a ≃g G10b)`, `IsEmpty (G10a ≃g G10c)`, and `IsEmpty (G10b ≃g G10c)`.
     3. **Arbitrary-Arity Multi-Terminal Anti-Equality (`multi_terminal_no_forced_outer_pair_eq`, any $k \ge 2$) & Universal 3-Terminal `L21` Propagator Algebra (`local_prism3_subgadget_neq`, `L21_three_terminal_hubs_pairwise_ne`):** Formalizes why degree-1 terminal stubs of any arity $k \ge 2$ cannot force pairwise outer equalities, and proves that 2-homogeneity on the `18` internal prism vertices of `L21 = G22 - w` universally forces `c x0 ≠ c x1 ∧ c x0 ≠ c x2 ∧ c x1 ≠ c x2` inside any supergraph $G$.
     4. **Zero-Shared-Code Rust `nanoda_bin v0.4.33` Dual-Kernel Certification:** **`Checked 5041 declarations with no errors`** (`8.51 s`, `0:08.17` wall, `94.46` MiB peak RSS `<< 2,048` MiB cap, `unpermitted_axiom_hard_error: true`), lifting the archive's cumulative Rust `nanoda_bin` dual-kernel total from `317,592` to **`322,633` declarations** (`0` errors, `0` double-counting).
     5. **Separate Exhaustive $n \le 20$ Cubic Census Context (Computational Evidence, Not in Lean):** An independent `nauty 2.9.3` + C99 RGS census across all **`556,471` connected cubic graphs up to $n = 20$** (`542,145` bridgeless) confirmed **`0 / 556,471` counterexamples to Problem 5.1** and **`0 / 39,866` bridgeless obstructions at $n = 18$** and **`0 / 497,856` at $n = 20$** for Problem 5.2 (leaving only the 6 certified orders $n \le 20$ plus `G22` at $n = 22$).
2. **Standing Carry-Forward Caveats:** `v2.37` opens `0` new upstream `lefttosolve` PRs, adds `0` new `teorth` world records, and adds `0` new MIPLIB closures (`ns1690781` global optimality remains strictly open and NOT Closure #6). All prior-art credits (`v2.36` `G22`, `v2.35` Erdős #811 Cliques, `v2.34` DeVos Rainbow Directed Cycle, `v2.33` Ballantine–Beck–Merca & OEIS A003161/A003162, `v2.32` A141057/198a, `v2.31` GraphConjecture100, `v2.30` OEIS A111035, `v2.27` Brualdi single-kernel with Jon McBee DOI [`10.5281/zenodo.25108867`](https://doi.org/10.5281/zenodo.25108867) and `0` Rust decls claimed) remain 100% intact.

Exact certified accounting delta from `v2.36` to `v2.37`:

| Certified Inventory Metric | `v2.36` | `v2.37` | Delta |
| :--- | ---: | ---: | ---: |
| Standalone Lean `4.33.1` modules (`lean4_modules/`) | `268` | **`269`** | **`+1`** (`#269`) |
| Standalone Lean `4.33.1` zero-`sorry` lines *(CI `splitlines()`)* | `193,673` | **`195,541`** | **`+1,868`** |
| Standalone Lean `4.33.1` proved declarations | `6,324` | **`6,380`** | **`+56`** |
| Bundled upstream PR `.lean` files / lines | `120` / `163,065` | `120` / `163,065` | **`0`** |
| **Total `.lean` files / zero-`sorry` lines** | `388` / `356,738` | **`389` / `358,606`** | **`+1` / `+1,868`** |
| Unique live CI-green `lefttosolve` PRs (census `2026-12-25T10:30:29Z`) | `119 / 119` (`111` merged, `8` open) | `119 / 119` (`111` merged, `8` open) | **`0`** |
| `teorth/optimizationproblems` world records (`80` constants) | `100 / 100` | `100 / 100` | **`0`** |
| MIPLIB 2017 closures | `5` | `5` | **`0`** |
| **Cumulative Rust `nanoda_bin v0.4.33` dual-kernel declarations** | `317,592` | **`322,633`** | **`+5,041`** |

*Conservative Rust `nanoda_bin` cumulative accounting (ZERO double-counting):* `212,807` (Wave-28 flagship PRs) + `14,953` (`#255` `A111035`) + `14,812` (`#256` `GraphConjecture100`) + `7,891` (`#257` `A141057`) + `11,451` (`#258` `GraphConjecture198a`) + `21,506` (`#259`–`#264` `arXiv:2408.13346`) + `15,046` (`#265` deduplicated joint union of `OeisA3161.conjecture` & `OeisA3162.conjecture`) + `4,086` (`#266` `SandsSauerWoodrowRainbowCycle`) + `10,318` (`#267` `Erdos811CliquesConjecture`) + `4,722` (`#268` `HomogeneousColouringObstructions`) + `5,041` (`#269` `GirthFiveAndMultiTerminalObstructions`) = **`322,633`** dual-kernel verified declarations (`0` errors). The `v2.27` Brualdi `7`-PR tree remains **explicitly single-kernel certified** (`0` Rust declarations claimed for it).

---

## 1. New Standalone Dual-Kernel Module (`#269`): `GirthFiveAndMultiTerminalObstructions.lean`

New directory: [`lean4_modules/44_wave59_arxiv2511_02892_girth5_gp72_multiterminal/`](lean4_modules/44_wave59_arxiv2511_02892_girth5_gp72_multiterminal/) (`6` files, `0` leaks, `-text` pinned in `.gitattributes`):
- [`GirthFiveAndMultiTerminalObstructions.lean`](lean4_modules/44_wave59_arxiv2511_02892_girth5_gp72_multiterminal/GirthFiveAndMultiTerminalObstructions.lean) — `1,868` L (`1,753` non-empty, `1,655` code), `125,352` B, SHA-256 `7c00eba31c18beb487b5ac60485b55879b93a8cf2fe305894c947d44710ee82b`, `56` proved declarations (`38` public `theorem`s + `18` private `lemma`s) + `27` `def`s (`10` public + `17` private) + `5` `instance`s (`4` public anonymous + `1` private named), `0` raw/stripped forbidden tokens, `0` CRLF.
- [`verify_wave59_track9.py`](lean4_modules/44_wave59_arxiv2511_02892_girth5_gp72_multiterminal/verify_wave59_track9.py) — standalone, cross-platform, `-O`-safe (`0` AST `assert`s) verifier checking SHA-256, 13-token hygiene, independent pure-Python graph + canonical arbitrary-colour RGS verification on `G10a`/`G10b`/`G10c`/`GP72` + `L21` non-vacuity, and optional `--run-lean` replay.
- **Engine 1 (Lean `4.33.1`):** Fresh cold compile `EXIT=0`, `0` errors, `0` warnings under `-D warningAsError=true` (`109.55 s`, bit-identical `.olean` SHA-256 `377abd90...`); Gate 1 verbatim live upstream `rfl` check (`685248b9`, `27.92 s`, `rc = 0`); `#print axioms` on all `38 / 38` public theorems strictly `⊆ {propext, Classical.choice, Quot.sound}` ([`axioms_audit.txt`](lean4_modules/44_wave59_arxiv2511_02892_girth5_gp72_multiterminal/axioms_audit.txt)).
- **Engine 2 (Zero-Shared-Code Rust `nanoda_bin v0.4.33`):** `EXPORT_OK decls=5041 names=31636 levels=97 exprs=361839` (`20,921,507` B), **`Checked 5041 declarations with no errors`** (`8.51 s`, `0:08.17` wall, `94.46` MiB peak RSS; [`nanoda_console.txt`](lean4_modules/44_wave59_arxiv2511_02892_girth5_gp72_multiterminal/nanoda_console.txt), [`dual_kernel_receipt.json`](lean4_modules/44_wave59_arxiv2511_02892_girth5_gp72_multiterminal/dual_kernel_receipt.json), [`README.md`](lean4_modules/44_wave59_arxiv2511_02892_girth5_gp72_multiterminal/README.md)).

---

## 2. Archive Mechanics & Editorial Audit

- **New directory (`6` files, `-text` pinned in `.gitattributes`):** [`lean4_modules/44_wave59_arxiv2511_02892_girth5_gp72_multiterminal/`](lean4_modules/44_wave59_arxiv2511_02892_girth5_gp72_multiterminal/) (`6` files).
- **Renamed, with every internal pointer repointed (`0` stale `v2_36` pointers remain, `0` new broken links):** `lean4_modules/REVIEWER_INSTRUCTIONS_LEAN4_v2_36.md` → [`lean4_modules/REVIEWER_INSTRUCTIONS_LEAN4_v2_37.md`](lean4_modules/REVIEWER_INSTRUCTIONS_LEAN4_v2_37.md) · `audits_and_manifests/GITHUB_v2_36_PROVENANCE.json` → [`audits_and_manifests/GITHUB_v2_37_PROVENANCE.json`](audits_and_manifests/GITHUB_v2_37_PROVENANCE.json) · `audits_and_manifests/ZERO_SOURCE_LEAK_AUDIT_RECEIPT_GITHUB_v2_36.json` → [`audits_and_manifests/ZERO_SOURCE_LEAK_AUDIT_RECEIPT_GITHUB_v2_37.json`](audits_and_manifests/ZERO_SOURCE_LEAK_AUDIT_RECEIPT_GITHUB_v2_37.json).
- **Updated:** [`README.md`](README.md), [`README_VERIFY.md`](README_VERIFY.md), [`CITATION.cff`](CITATION.cff) (`2.37.0`, `2026-12-26`), [`.github/workflows/verify_archive_integrity.yml`](.github/workflows/verify_archive_integrity.yml) (`v2.37`, `269` standalone modules + `120` PR files = `389`), [`.gitattributes`](.gitattributes), and a fully regenerated [`audits_and_manifests/SHA256SUMS.txt`](audits_and_manifests/SHA256SUMS.txt) (`1,822` root entries across `1,823` tracked files + `369` MIPLIB = `2,191` exact SHA-256 hashes, verified on disk, on git blobs, and via `sha256sum --strict --quiet -c`).
- **Editorial gate:** Independent 8-Gate Adversarial Hostile Referee **#67** (`8 / 8` ACCEPT (GO) on Pass 1: verified live `685248b9` verbatim character + kernel `rfl` alignment on BOTH Problem 5.1 & Problem 5.2, independent 5-channel R65 live GitHub REST API + web/primary-source audit including `sarveshkapre/math-frontier` [`0` `.lean` files], independent pure-Python canonical RGS backtracking across `G10a`/`G10b`/`G10c`/`GP72` + `L21` non-vacuity, `0` raw & comment-stripped forbidden tokens across all `13` tokens, cold Lean `4.33.1` rebuild with bit-identical `.olean` SHA-256 `377abd90...` and `#print axioms` on ALL `38/38` dynamically discovered public theorems, cold Rust `nanoda_bin v0.4.33` verification of `5,041` declarations with `0` errors at `94.46` MiB RSS, and full `1,823`-file zero-leak + `sha256sum` replay).

---

## 3. Carry-Forward Assets (`100%` Untouched)

Every carried-forward `.lean` file (`268` standalone + `120` PR = `388`), certificate, research note, methodology file, PDF, verifier and receipt from `v2.36` is **byte-identical**.

---

## 4. Citation

See [`CITATION.cff`](CITATION.cff). Zenodo concept DOI [`10.5281/zenodo.25161966`](https://doi.org/10.5281/zenodo.25161966). **Zero proprietary source code is included.**
