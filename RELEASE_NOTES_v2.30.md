# Release Notes — `v2.30`: Dual-Kernel Pure-Kernel Lean `4.33.1` + Rust `nanoda_bin v0.4.33` Formalization of ALL FIVE Original OEIS **A111035** Structure Theorems (`FibonacciMeansA111035.lean`, `3,107` L, `116` Proved Declarations, `14,953` Rust-Checked Declarations)

**Author:** Stylianos Iordanis — National Technical University of Athens (NTUA · [`stjordanis@mail.ntua.gr`](mailto:stjordanis@mail.ntua.gr)) · ORCID [`0000-0002-1217-5591`](https://orcid.org/0000-0002-1217-5591)
**Date:** 25 December 2026 · **Parent release:** [`v2.29`](RELEASE_NOTES_v2.29.md) (live commit `410ac6a9`, CI Run [`51462786110`](https://github.com/stjordanis/ntua-certified-math-breakthroughs-2026/actions/runs/51462786110) `success`, `9 / 9` steps, `run_attempt = 1`)

---

## :warning: Epistemic Boundary (`MATH-INV-01`) — Read This First

**Luca–Marques / Mandal–Mohan Question 1.20 itself remains STRICTLY OPEN.** `v2.30` formalizes and dual-kernel machine-checks **all five of our original Wave-50 structure theorems for OEIS A111035** (upgrading the `v2.28` pen-and-paper structure theory to a complete, from-scratch Lean `4.33.1` + Rust `nanoda_bin` certification — including a **new, strictly stronger Theorem 3**). It does **NOT** exhibit three consecutive integers in `A111035`, does **NOT** prove none exist, and does **NOT** open any new upstream pull request.

Exact certified accounting delta from `v2.29` to `v2.30`:

| Certified Inventory Metric | `v2.29` | `v2.30` | Delta |
| :--- | ---: | ---: | ---: |
| Standalone Lean `4.33.1` modules (`lean4_modules/`) | `254` | **`255`** | **`+1`** (`#255`) |
| Standalone Lean `4.33.1` zero-`sorry` lines | `173,429` | **`176,536`** | **`+3,107`** |
| Standalone Lean `4.33.1` proved declarations | `5,706` | **`5,822`** | **`+116`** (`81` `theorem` + `35` `lemma`) |
| Bundled upstream PR `.lean` files / lines | `120` / `163,065` | `120` / `163,065` | **`0`** |
| **Total `.lean` files / zero-`sorry` lines** | `374` / `336,494` | **`375` / `339,601`** | **`+1` / `+3,107`** |
| Unique live CI-green `lefttosolve` PRs (census `2026-12-25T01:59:42Z`) | `119 / 119` (`111` merged, `8` open) | `119 / 119` (`111` merged, `8` open) | **`0`** |
| `teorth/optimizationproblems` world records (`80` constants) | `100 / 100` | `100 / 100` | **`0`** |
| MIPLIB 2017 closures | `5` | `5` | **`0`** |
| **Cumulative Rust `nanoda_bin v0.4.33` dual-kernel declarations** | `212,807` | **`227,760`** | **`+14,953`** |

*Note on the Rust `nanoda_bin` cumulative total:* `212,807` (Wave-28 flagship PRs: `mo-426338` `38,743` + `mo-258206` `67,252` + `mo-186183` `72,267` + `mo-331431` `34,545`) + `14,953` (Wave-56 standalone module `#255` `FibonacciMeansA111035.lean`) = **`227,760`** dual-kernel verified declarations (`0` errors). The `v2.27` Brualdi `7`-PR formalization tree remains **explicitly single-kernel certified** (`0` Rust declarations claimed for it), and **Jon McBee**'s primary-source attribution (DOI [`10.5281/zenodo.25108867`](https://doi.org/10.5281/zenodo.25108867)) plus the caveat that **Minc's Problem 14 in general remains OPEN** stay 100% intact.

---

## 1. New Standalone Dual-Kernel Module (`#255`): `FibonacciMeansA111035.lean`

New directory: [`lean4_modules/35_wave56_a111035_fibonacci_means/`](lean4_modules/35_wave56_a111035_fibonacci_means/) (`5` files, `0` leaks, byte-pinned `-text` in `.gitattributes`):

- [`FibonacciMeansA111035.lean`](lean4_modules/35_wave56_a111035_fibonacci_means/FibonacciMeansA111035.lean) — `3,107` lines, `153,167` bytes, SHA-256 `8dadbe2de56dbaa2eb4505244b1cafb44d9b598ae19deb9fc56908d2b4fca3a4`, `116` proved declarations (`81` `theorem` + `35` `lemma`, of which `104` public + `12` private) + `10` `def` + `1` `abbrev` + `0` `instance`.
- [`dual_kernel_receipt.json`](lean4_modules/35_wave56_a111035_fibonacci_means/dual_kernel_receipt.json) — machine-readable 4-gate dual-kernel verification receipt.
- [`axioms_audit.txt`](lean4_modules/35_wave56_a111035_fibonacci_means/axioms_audit.txt) — `#print axioms` log across all `51 / 51` key theorems (supplemented by Referee #60's independent check of **all `104 / 104` public proved declarations**, strictly `⊆ {propext, Classical.choice, Quot.sound}`).
- [`nanoda_console.txt`](lean4_modules/35_wave56_a111035_fibonacci_means/nanoda_console.txt) — path-scrubbed Rust `nanoda_bin v0.4.33` console receipt (`Checked 14953 declarations with no errors`, `15.77 s`, `95.09` MiB peak RSS `<< 2,048` MiB WSL2 cap).
- [`README.md`](lean4_modules/35_wave56_a111035_fibonacci_means/README.md) — full technical manifest, theorem map, formalization upgrades, and reproducibility command.

### 1.1 Dual-Kernel Certification Gates

1. **Engine 1 (Lean `4.33.1` C++ Kernel):** `lake env lean -D autoImplicit=false -D relaxedAutoImplicit=false -D pp.unicode.fun=true -D weak.linter.mathlibStandardSet=true -D maxSynthPendingDepth=3 -D maxHeartbeats=200000` → **`EXIT=0`**, **`0` errors**, **`0` warnings** (`73.91 s`). Comment-stripped scan: `0` `sorry`, `0` `admit`, `0` `native_decide`, `0` `Lean.ofReduceBool`, `0` `Lean.trustCompiler`, `0` `set_option`, `0` `axiom`.
2. **Axiom Audit:** `51 / 51` key theorems AND **all `104 / 104` public proved declarations** depend strictly on `⊆ {propext, Classical.choice, Quot.sound}` (`0` disallowed axioms).
3. **NDJSON Transitive Proof-DAG Export:** `EXPORT_OK` (`14,953` declarations, `94,099` names, `635` levels, `1,358,201` exprs, `77,083,375` B = `73.51` MiB, SHA-256 `5f4338144618bf78091194d96b47494a07cd1050f0ccb0f9762de936e80b591c`).
4. **Engine 2 (Zero-Shared-Code Rust `nanoda_bin v0.4.33`):** **`Checked 14953 declarations with no errors`** (`EXIT=0`, `unpermitted_axiom_hard_error: true`, `permitted_axioms: ["propext", "Classical.choice", "Quot.sound"]`, `15.77 s`, `95.09` MiB RSS).

### 1.2 From-Scratch `FibMod` Library & All Five Machine-Checked Structure Theorems

Operating verbatim on Mathlib's `Nat.fib` / `Int.fib` (`HasIntegralFibonacciMean m := 0 < m ∧ m ∣ ∑ k ∈ Finset.Icc 1 m, Nat.fib k`, zero proxies), the module builds the full modular Fibonacci group theory over `GL₂(ZMod n)` absent from Mathlib `v4.33.1` — Pisano periods `π(n)`, orbit state-uniqueness, Wall's evenness theorem, entry points `z(n)`, Vinson's theorem, the Frobenius period bound `π(p) ∣ p - 1 ∨ 2(p + 1)` via `B = 2Q - I`, Wall `p`-adic matrix lifting, and exact prime-power formulas `π(2^a) = 3·2^{a-1}`, `π(3^b) = 8·3^{b-1}`, `π(5^c) = 4·5^c` — and proves:

1. **Theorem 1 — Odd-Root Rigidity** (`theorem1_odd_root_rigidity_int`, `theorem1_odd_root_rigidity`): for every prime power `p^a` (`a ≥ 1`) and every odd `r`, `F_r ≡ 1 (mod p^a) ↔ π(p^a) ∣ r - 1 ∨ π(p^a) ∣ r + 1`.
2. **Theorem 2 — Complete Root Classification & Even Channels** (`theorem2_complete_root_classification_ge_five`, `theorem2_complete_root_classification_two`, `theorem2_mod_nine_exact_roots`, `theorem2_three_anomaly_all_powers`, `corollary2_1_even_channels`, `corollary2_2_class0_automatic_two_three`, `corollary2_3_class2_14_anatomy`): full solution set for `p ≥ 5`, `p = 2`, and `p = 3` (including the universal extra even root `r = 2 + 16 · 3^{a-2}` for all `a ≥ 2`), Even Channels 2 and H, automatic `2^a, 3^b` satisfaction for `24 ∣ m`, and Class-2/14 `z(p^a) % 4 ≠ 0` + `7 ∤ m`.
3. **Theorem 3 — Strengthened Flagship Odd-Square Theorem** (`theorem3_i_no_odd_phi_numbers`, `theorem3_unconditional_odd_prime_even_pow`, `theorem3_odd_square_forces_two_wss_primes`, `theorem3_ii_no_odd_square_in_A111035`, `corollary3_mirror_square_pair_dead`): **(i)** no odd Φ-numbers; **(3A — 100% UNCONDITIONAL, ZERO Wall–Sun–Sun assumption!)** `p^(2e) ∉ A111035` for every odd prime `p` and `e ≥ 1`; **(3B — STRENGTHENED!)** any odd `k > 1` with `k² ∈ A111035` must have **every** prime factor Wall–Sun–Sun **and** `2 ≤ ω(k)`; **(3(ii) & Cor. 3)** kills the entire odd-`λ` mirror `(λ² - 1, λ²)` of the `719`-member square-pair family.
4. **Theorem 4 — Two-Channel Criterion & Channel-Width Hierarchy** (`theorem4_odd_two_channel`, `corollary4_1_*`, `corollary4_2_odd_channel_width_hierarchy`): bidirectional odd-member two-channel criterion, `5 ∤ m`, class-1 prime constraints (`7, 19, 31, 61 ∤ m`, with exact kernel-verified `z(61) = 15`), from-scratch re-derivation of Mandal–Mohan odd exclusions `m ≢ 3, 9 (mod 24)` and class-15 `9 ∤ m ∧ 8 ∣ m + 1`, and the `{1, 19} mod 24` narrowest-class valuation symmetry.
5. **Theorem 5 — Pair Asymmetry & Complete Triple Gateway Classification** (`even_inA111035_mod_24`, `theorem5a_*`, `theorem5b_evenodd_disjoint_moduli_asymmetry`, `theorem5c_triple_gateway_classification`): `(odd, even)` single-modulus coincidence sufficiency, `(even, odd)` disjoint-modulus asymmetry (`gcd(M, M+2) = 2`, `gcd(M, M+4) ∣ 4`, zero shared prime-power periods), and complete from-scratch proof of Mandal–Mohan Thm 1.24 (`n % 24 ∈ {23, 0, 13}`, forcing a `(0, 1)` or `(14, 15)` gateway pair).

Plus **five pure-kernel channel-certified concrete witnesses** (zero `native_decide`): `1`, `24`, `30049` (`F_{30051}` has `6,280` decimal digits), `(11663, 108²)`, and `(6479, 6480)`.

### 1.3 Four Genuine Mathematical Upgrades Found by Formalization

1. **Unconditional Theorem 3A & 2-WSS-Prime Theorem 3B** (removing the WSS assumption for all `p^(2e)` and proving `2 ≤ ω(k)` for any hypothetical odd square `k² > 1` in `A111035`).
2. **Exact `{1, 19} mod 24` `(2, 3)`-channel-width symmetry** separating local congruence budgets from empirical density counts.
3. **Kernel correction `z(61) = 15` (vs. `π(61) = 60`)** fixing a pen-and-paper slip in `v2.28` Corollary 4.1(2) while preserving `61 ∤ m` (since `3 ∣ 15`).
4. **Universal `p = 3` extra even root `r = 2 + 16 · 3^{a-2}`** valid for all `a ≥ 2` without colliding with `π(9)/2 - 2 = 10` at `a = 2`.

---

## 2. Archive Mechanics & Editorial Audit

- **New directory (`5` files, `-text` pinned in `.gitattributes`):** [`lean4_modules/35_wave56_a111035_fibonacci_means/`](lean4_modules/35_wave56_a111035_fibonacci_means/).
- **Renamed, with every internal pointer repointed (`0` stale `v2_29` pointers remain, `0` new broken links):** `lean4_modules/REVIEWER_INSTRUCTIONS_LEAN4_v2_29.md` → `lean4_modules/REVIEWER_INSTRUCTIONS_LEAN4_v2_30.md` (renamed again in `v2.33` to [`lean4_modules/REVIEWER_INSTRUCTIONS_LEAN4_v2_33.md`](lean4_modules/REVIEWER_INSTRUCTIONS_LEAN4_v2_33.md)) · `audits_and_manifests/GITHUB_v2_29_PROVENANCE.json` → `audits_and_manifests/GITHUB_v2_30_PROVENANCE.json` (renamed again in `v2.33` to [`audits_and_manifests/GITHUB_v2_33_PROVENANCE.json`](audits_and_manifests/GITHUB_v2_33_PROVENANCE.json)) · `audits_and_manifests/ZERO_SOURCE_LEAK_AUDIT_RECEIPT_GITHUB_v2_29.json` → `audits_and_manifests/ZERO_SOURCE_LEAK_AUDIT_RECEIPT_GITHUB_v2_30.json` (renamed again in `v2.33` to [`audits_and_manifests/ZERO_SOURCE_LEAK_AUDIT_RECEIPT_GITHUB_v2_33.json`](audits_and_manifests/ZERO_SOURCE_LEAK_AUDIT_RECEIPT_GITHUB_v2_33.json)).
- **Updated:** [`README.md`](README.md), [`README_VERIFY.md`](README_VERIFY.md), [`CITATION.cff`](CITATION.cff) (`2.30.0`, `2026-12-25`), [`.github/workflows/verify_archive_integrity.yml`](.github/workflows/verify_archive_integrity.yml) (`v2.30`, `255` standalone modules + `120` PR files = `375`), [`.gitattributes`](.gitattributes), and a fully regenerated [`audits_and_manifests/SHA256SUMS.txt`](audits_and_manifests/SHA256SUMS.txt) (`1,764` root entries across `1,765` tracked files + `369` MIPLIB = `2,133` exact SHA-256 hashes, verified on disk, on git blobs, and via `sha256sum -c`).
- **Fresh pre-query PR census snapshot `2026-12-25T01:59:42Z`:** `121` opened, `111` merged, `8` open CI-green (all `8` re-verified CI-green at their current head), `2` self-closed superseded drafts (`#333194 → #333501`, `#335181 → #335227`), **`119 / 119` unique live CI-green with `100%` payload coverage** — identical to `v2.28`/`v2.29` in every column.
- **CI guards exact:** `255` standalone `.lean` (`176,536` L) + `120` PR `.lean` (`163,065` L) = `375` `.lean` files (`339,601` L), `0` `sorry`/`admit`/`native_decide`, `0` double quotes across all `120` PR files; `116` teorth + `34` MIPLIB = `150` hardened `python3 -O` verifiers (`0` `assert`s via AST); `68` whitelisted `.jl`; `12` PDFs via `pdftotext`; all files `< 50 MiB`; `CLEAN_ZERO_LEAK` (`0` violations).
- **Editorial gate:** Independent 8-Gate Adversarial Hostile Referee **#60** (`8 / 8` ACCEPT (GO), including independent `#print axioms` verification across all `104 / 104` public proved declarations in `FibonacciMeansA111035.lean`, plus 1 transparent non-blocking docstring nit `R60-N1`).

---

## 3. Carry-Forward Assets (`100%` Untouched)

Every carried-forward `.lean` file, certificate, research note (`research_notes/wave50_fibonacci_means_a111035/` and `research_notes/wave50_open_conjecture_findings/`), methodology file (`methodology/certified_math_proof_discovery_v2/`), PDF, verifier and receipt from `v2.29` is **byte-identical**: the `v2.29` 8-step proof-discovery methodology + Apache-2.0 portable agent-skill bundle; the `v2.28` OEIS A111035 computational catalogues (`37` class-1 members to `7.2 × 10^16`, `322` `(odd, even)` pairs, `719` square pairs, `373` class-15 members, `verify_a111035_catalogs.py`) and three Wave-50 open-conjecture findings; the `v2.27` Brualdi `7`-PR formalization tree (`34,947` L, `900` proved decls, `7 / 7` merged, single-kernel certified) with **Jon McBee's primary-source attribution** (DOI [`10.5281/zenodo.25108867`](https://doi.org/10.5281/zenodo.25108867)) and standing notice that **Minc's Problem 14 in general remains OPEN**; `100 / 100` `teorth/optimizationproblems` world records across `80` constants; `5` MIPLIB 2017 closures + `ns1690781` exact dual bound WR; `srg(85,42,20,21)` strict-LRAT closure manifests; `11` papers + DAIDALOS `v2.2`; and `26` independent hostile referee suites with `0` retractions.

---

## 4. Citation

See [`CITATION.cff`](CITATION.cff). Zenodo concept DOI [`10.5281/zenodo.25161966`](https://doi.org/10.5281/zenodo.25161966). **Zero proprietary source code is included.**
