# Release Notes — `v2.31`: Dual-Kernel Pure-Kernel Lean `4.33.1` + Rust `nanoda_bin v0.4.33` Formalization of `WrittenOnTheWallII.GraphConjecture100` (`GraphConjecture100.lean`, `524` Total / `502` Non-Empty Lines, `10` Proved Declarations, `14,812` Rust-Checked Declarations)

**Author:** Stylianos Iordanis — National Technical University of Athens (NTUA · [`stjordanis@mail.ntua.gr`](mailto:stjordanis@mail.ntua.gr)) · ORCID [`0000-0002-1217-5591`](https://orcid.org/0000-0002-1217-5591)
**Date:** 25 December 2026 · **Parent release:** [`v2.30`](RELEASE_NOTES_v2.30.md) (live commit `62d1fd4c`, CI Run [`51707570668`](https://github.com/stjordanis/ntua-certified-math-breakthroughs-2026/actions/runs/51707570668) `success`, `9 / 9` steps, `run_attempt = 1`)

---

## :warning: Honest Attribution & Epistemic Boundary (`MATH-INV-01`) — Read This First

- **Explicit Prior / Concurrent Proof Credit:** We explicitly credit **Kias Henry's** prior/concurrent informal proof on Zenodo, which resolves Written on the Wall II Conjecture 100 using maximum independent sets, crossing-edge double counting, and Cauchy–Schwarz / AM–GM.
- **Our Verified Contribution (`v2.31`):** An **independent algebraic discriminant–SOS rediscovery** uniformly closing the entire finite-degree regime `2 ≤ α(G) ≤ 15` via one exact identity (`8·E(s, M) = (4M + s³ - 4s² - 2s + 4)² - (s - 2)²(s²(s(s - 4) - 8) + 4) ≥ 0`) with strict `R`-term tie-breaking (`A²M(A - M)² = 128 > 0`) at `(4, 2)` **AND the pure-kernel Lean `4.33.1` + independent zero-shared-code Rust `nanoda_bin v0.4.33` dual-verified machine-checked formalization** of the **exact verbatim upstream `formal-conjectures` statement** (`WrittenOnTheWallII.GraphConjecture100.conjecture100`, tagged `@[category research open, AMS 5]` with `sorry` upstream).
- **Standing Carry-Forward Caveats:** `v2.31` opens `0` new upstream `lefttosolve` PRs, adds `0` new `teorth` world records, and adds `0` new MIPLIB closures. **Luca–Marques / Mandal–Mohan Question 1.20 remains strictly OPEN**; the `v2.27` Brualdi `7`-PR formalization tree remains **single-kernel certified** (`0` Rust declarations claimed for it) with **Jon McBee's** primary-source attribution (DOI [`10.5281/zenodo.25108867`](https://doi.org/10.5281/zenodo.25108867)) and the caveat that **Minc's Problem 14 in general remains OPEN** 100% intact.

Exact certified accounting delta from `v2.30` to `v2.31`:

| Certified Inventory Metric | `v2.30` | `v2.31` | Delta |
| :--- | ---: | ---: | ---: |
| Standalone Lean `4.33.1` modules (`lean4_modules/`) | `255` | **`256`** | **`+1`** (`#256`) |
| Standalone Lean `4.33.1` zero-`sorry` lines *(CI `splitlines()`)* | `176,536` | **`177,060`** | **`+524`** *(`502` non-empty)* |
| Standalone Lean `4.33.1` proved declarations | `5,822` | **`5,832`** | **`+10`** (`1` `theorem` + `9` `lemma`) |
| Bundled upstream PR `.lean` files / lines | `120` / `163,065` | `120` / `163,065` | **`0`** |
| **Total `.lean` files / zero-`sorry` lines** | `375` / `339,601` | **`376` / `340,125`** | **`+1` / `+524`** |
| Unique live CI-green `lefttosolve` PRs (census `2026-12-25T02:21:45Z`) | `119 / 119` (`111` merged, `8` open) | `119 / 119` (`111` merged, `8` open) | **`0`** |
| `teorth/optimizationproblems` world records (`80` constants) | `100 / 100` | `100 / 100` | **`0`** |
| MIPLIB 2017 closures | `5` | `5` | **`0`** |
| **Cumulative Rust `nanoda_bin v0.4.33` dual-kernel declarations** | `227,760` | **`242,572`** | **`+14,812`** |

*Note on the Rust `nanoda_bin` cumulative total:* `212,807` (Wave-28 flagship PRs: `mo-426338` `38,743` + `mo-258206` `67,252` + `mo-186183` `72,267` + `mo-331431` `34,545`) + `14,953` (Wave-56 `#255` `FibonacciMeansA111035.lean`) + `14,812` (Wave-56 `#256` `GraphConjecture100.lean`) = **`242,572`** dual-kernel verified declarations (`0` errors). The `v2.27` Brualdi `7`-PR tree remains **explicitly single-kernel certified** (`0` Rust declarations claimed for it).

---

## 1. New Standalone Dual-Kernel Module (`#256`): `GraphConjecture100.lean`

New directory: [`lean4_modules/36_wave56_wowii_graph_conjecture_100/`](lean4_modules/36_wave56_wowii_graph_conjecture_100/) (`5` files, `0` leaks, byte-pinned `-text` in `.gitattributes`):

- [`GraphConjecture100.lean`](lean4_modules/36_wave56_wowii_graph_conjecture_100/GraphConjecture100.lean) — `524` total lines (`502` non-empty lines, `474` code lines), `27,790` bytes (`27.14` KiB), SHA-256 `06c596e49d0a252337b0725125b45a11d883912e22b6b3bb061bef826d02a10d`, `10` proved declarations (`1` public `theorem` `conjecture100` + `9` private `lemma`s) + `2` public `def`s (`SimpleGraph.indepNeighborsCard`, `SimpleGraph.degreeL2Norm`) + `0` `abbrev` + `0` `instance`.
- [`dual_kernel_receipt.json`](lean4_modules/36_wave56_wowii_graph_conjecture_100/dual_kernel_receipt.json) — machine-readable 4-gate dual-kernel verification receipt.
- [`axioms_audit.txt`](lean4_modules/36_wave56_wowii_graph_conjecture_100/axioms_audit.txt) — exact `#print axioms` output strictly `⊆ {propext, Classical.choice, Quot.sound}`.
- [`nanoda_console.txt`](lean4_modules/36_wave56_wowii_graph_conjecture_100/nanoda_console.txt) — path-scrubbed Rust `nanoda_bin v0.4.33` console receipt (`Checked 14812 declarations with no errors`, `11.86 s` / `0:11.32` wall, `81.79` MiB peak RSS `<< 2,048` MiB WSL2 cap).
- [`README.md`](lean4_modules/36_wave56_wowii_graph_conjecture_100/README.md) — full technical manifest, verbatim upstream signature audit, proof-architecture table, and reproducibility command.

### 1.1 Dual-Kernel Certification Gates

1. **Engine 1 (Lean `4.33.1` C++ Kernel):** `lake env lean -D autoImplicit=false -D relaxedAutoImplicit=false -D pp.unicode.fun=true -D maxHeartbeats=400000` → **`EXIT=0`**, **`0` errors**, **`0` warnings** (`75.29 s` independent Referee #61 verification). Both raw and comment-stripped scans: `0` `sorry`, `0` `admit`, `0` `native_decide`, `0` `Lean.ofReduceBool`, `0` `Lean.trustCompiler`, `0` `set_option`, `0` `axiom`, `0` `unsafe`, `0` `implemented_by`.
2. **Verbatim Signature & Axiom Audit:** Independent Lean type-check `_verify_exact_sig` confirms exact verbatim signature parity with `formal-conjectures/FormalConjectures/WrittenOnTheWallII/GraphConjecture100.lean`, `Independence.lean`, and `Degrees.lean`; `#print axioms WrittenOnTheWallII.GraphConjecture100.conjecture100` returns strictly `[propext, Classical.choice, Quot.sound]`.
3. **NDJSON Transitive Proof-DAG Export:** `EXPORT_OK` (`14,812` declarations, `88,565` names, `335` levels, `1,137,249` exprs, `65,695,668` B = `62.65` MiB, SHA-256 `0c4470a4ec362b9cf05712935ca16d97525f4de6db61f9bbf85bbca27966f437`).
4. **Engine 2 (Zero-Shared-Code Rust `nanoda_bin v0.4.33`):** **`Checked 14812 declarations with no errors`** (`EXIT=0`, `unpermitted_axiom_hard_error: true`, `permitted_axioms: ["propext", "Classical.choice", "Quot.sound"]`, `11.86 s`, `83,752` kB = `81.79` MiB peak RSS).

### 1.2 Proof Summary

For any finite nontrivial connected simple graph $G$, letting $A = \alpha(G)$, $M = \max_v \alpha(N_G(v))$, and $S = \sum_v \deg_{G^c}(v)^2$:
1. Connectivity + `Nontrivial` forces $1 \le M \le A$ (`one_le_indepNeighborsCard`, `indepNeighborsCard_le_indepNum`), discharging $A \le 1$ immediately.
2. Fixing a maximum independent set $I$ ($|I| = A$) and $R = V \setminus I$ ($|R| = r$), crossing-edge double counting (`double_count_edges`) gives $A \le rM$, complement degree bounds (`compl_degree_ge_on_rest`, `compl_degree_ge_on_indep`), and Cauchy–Schwarz over $I$ yields $A \cdot S \ge (A(A - 1) + r(A - M))^2 + Ar(A - M)^2$.
3. For $A \ge 16$: $S \ge A(A - 1)^2 \ge 16(A - 1)^2 \implies \sqrt{S} \ge 4(A - 1) > 4(A - 1) - 2M$.
4. For $2 \le A \le 15$ (`algebraic_core_small`): setting $s = \sqrt{A} \in [\sqrt{2}, 4]$ yields the exact discriminant-SOS identity $8E(s, M) = (4M + s^3 - 4s^2 - 2s + 4)^2 - (s - 2)^2(s^2(s(s - 4) - 8) + 4) \ge 0$ (since $s^2(s(s - 4) - 8) + 4 \le -12 < 0$), strictly positive everywhere except $(A, M) = (4, 2)$, where the $R$-sum contributes $A^2 M (A - M)^2 = 128 > 0$ to close strictly.

---

## 2. Archive Mechanics & Editorial Audit

- **New directory (`5` files, `-text` pinned in `.gitattributes`):** [`lean4_modules/36_wave56_wowii_graph_conjecture_100/`](lean4_modules/36_wave56_wowii_graph_conjecture_100/).
- **Renamed, with every internal pointer repointed (`0` stale `v2_30` pointers remain, `0` new broken links):** `lean4_modules/REVIEWER_INSTRUCTIONS_LEAN4_v2_30.md` → `lean4_modules/REVIEWER_INSTRUCTIONS_LEAN4_v2_31.md` (renamed again in `v2.33` to [`lean4_modules/REVIEWER_INSTRUCTIONS_LEAN4_v2_33.md`](lean4_modules/REVIEWER_INSTRUCTIONS_LEAN4_v2_33.md)) · `audits_and_manifests/GITHUB_v2_30_PROVENANCE.json` → `audits_and_manifests/GITHUB_v2_31_PROVENANCE.json` (renamed again in `v2.33` to [`audits_and_manifests/GITHUB_v2_33_PROVENANCE.json`](audits_and_manifests/GITHUB_v2_33_PROVENANCE.json)) · `audits_and_manifests/ZERO_SOURCE_LEAK_AUDIT_RECEIPT_GITHUB_v2_30.json` → `audits_and_manifests/ZERO_SOURCE_LEAK_AUDIT_RECEIPT_GITHUB_v2_31.json` (renamed again in `v2.33` to [`audits_and_manifests/ZERO_SOURCE_LEAK_AUDIT_RECEIPT_GITHUB_v2_33.json`](audits_and_manifests/ZERO_SOURCE_LEAK_AUDIT_RECEIPT_GITHUB_v2_33.json)).
- **Updated:** [`README.md`](README.md), [`README_VERIFY.md`](README_VERIFY.md), [`CITATION.cff`](CITATION.cff) (`2.31.0`, `2026-12-25`), [`.github/workflows/verify_archive_integrity.yml`](.github/workflows/verify_archive_integrity.yml) (`v2.31`, `256` standalone modules + `120` PR files = `376`), [`.gitattributes`](.gitattributes), and a fully regenerated [`audits_and_manifests/SHA256SUMS.txt`](audits_and_manifests/SHA256SUMS.txt) (`1,770` root entries across `1,771` tracked files + `369` MIPLIB = `2,139` exact SHA-256 hashes, verified on disk, on git blobs, and via `sha256sum -c`).
- **Fresh pre-query PR census snapshot `2026-12-25T02:21:45Z`:** `121` opened (`0` after), `111` merged, `8` open CI-green (all `8/8` latest check runs re-verified `completed / success` at current head), `2` self-closed superseded drafts (`#333194 → #333501`, `#335181 → #335227`), **`119 / 119` unique live CI-green with `100%` payload coverage** — identical to `v2.28`–`v2.30` in every column.
- **CI guards exact:** `256` standalone `.lean` (`177,060` L) + `120` PR `.lean` (`163,065` L) = `376` `.lean` files (`340,125` L), `0` `sorry`/`admit`/`native_decide`, `0` double quotes across all `120` PR files; `116` teorth + `34` MIPLIB = `150` hardened `python3 -O` verifiers (`0` `assert`s via AST); `68` whitelisted `.jl`; `12` PDFs via `pdftotext`; all files `< 50 MiB`; `CLEAN_ZERO_LEAK` (`0` violations).
- **Editorial gate:** Independent 8-Gate Adversarial Hostile Referee **#61** (`8 / 8` ACCEPT (GO), including independent Lean `4.33.1` re-compilation + `_verify_exact_sig` + `#print axioms` check, exact rational bivariate polynomial identity verification, exhaustive `n = 2..5` connected-graph spot checks, local-path scrubbing of `nanoda_console.txt`, and transparent line-count reconciliation `R61-N1` [`524` total vs `502` non-empty]).

---

## 3. Carry-Forward Assets (`100%` Untouched)

Every carried-forward `.lean` file (`255` standalone + `120` PR = `375`), certificate, research note (`research_notes/wave50_fibonacci_means_a111035/` and `research_notes/wave50_open_conjecture_findings/`), methodology file (`methodology/certified_math_proof_discovery_v2/`), PDF, verifier and receipt from `v2.30` is **byte-identical**: the `v2.30` dual-kernel `A111035` five-structure-theorems module (`#255`, `3,107` L, `14,953` Rust decls; Q1.20 strictly open); the `v2.29` 8-step proof-discovery methodology + Apache-2.0 portable agent-skill bundle; the `v2.28` `A111035` catalogues and Wave-50 open-conjecture findings; the `v2.27` Brualdi `7`-PR formalization tree (`34,947` L, `900` proved decls, `7 / 7` merged, single-kernel certified) with **Jon McBee's primary-source attribution** (DOI [`10.5281/zenodo.25108867`](https://doi.org/10.5281/zenodo.25108867)) and standing notice that **Minc's Problem 14 in general remains OPEN**; `100 / 100` `teorth/optimizationproblems` world records across `80` constants; `5` MIPLIB 2017 closures + `ns1690781` exact dual bound WR; `srg(85,42,20,21)` strict-LRAT closure manifests; `11` papers + DAIDALOS `v2.2`; and `26` independent hostile referee suites with `0` retractions.

---

## 4. Citation

See [`CITATION.cff`](CITATION.cff). Zenodo concept DOI [`10.5281/zenodo.25161966`](https://doi.org/10.5281/zenodo.25161966). **Zero proprietary source code is included.**
