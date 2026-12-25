# Release Notes — `v2.28`: Original Pure-Mathematics Research Notes (OEIS A111035 / Luca–Marques Question 1.20 + Three Wave-50 Open-Conjecture Findings) and the **Jon McBee** Primary-Source Attribution for the Brualdi `v2.27` Formalization

**Release date:** 2026-12-23 · **Author:** Stylianos Iordanis — National Technical University of Athens (NTUA, [`stjordanis@mail.ntua.gr`](mailto:stjordanis@mail.ntua.gr)) · **ORCID:** [`0000-0002-1217-5591`](https://orcid.org/0000-0002-1217-5591)

---

## :warning: What `v2.28` Does **Not** Do — Read This First

`v2.28` is a **research-notes and attribution release.** It adds original mathematics and a scholarly credit correction, and it adds **no certified-count inflation of any kind**:

| Invariant | `v2.27` | `v2.28` | Delta |
|---|---|---|---|
| Standalone Lean `4.33.1` modules | `254` | `254` | **`0`** |
| Bundled PR `.lean` files | `120` | `120` | **`0`** |
| Total `.lean` files / zero-`sorry` lines | `374` / `336,494` | `374` / `336,494` | **`0`** |
| Unique live CI-green `lefttosolve` PRs | `119 / 119` | `119 / 119` | **`0`** |
| `teorth/optimizationproblems` world records | `100 / 100` | `100 / 100` | **`0`** |
| MIPLIB 2017 closures | `5` | `5` | **`0`** |
| Cumulative Wave-28 Rust `nanoda_bin` flagship declarations | `212,807` | **`212,807`** | **`0`** |

- **`0` new Lean 4 files.** The two new research-note directories contain **no** `.lean` files at all. Verify directly: `find research_notes -name '*.lean' | wc -l` returns `0`.
- **`0` new pull requests**, `0` new upstream submissions, `0` appended proof queues. Every upstream statement touched by this research **still carries `sorry` upstream**, and that is stated in each note.
- **`mo-237041` and `mo-200925` are deliberately NOT bundled.** Both were halted because competing upstream PRs by other authors already existed (for `mo-237041`: `8` open proof PRs by `7` other authors, `6` CI-green, at least `2` already carrying `"verdict": "accepted"`, the earliest filed `23` days before ours). Neither appears in `lefttosolve_prs/`, and neither is counted anywhere. The `119 / 119` PR figure is unchanged and uninflated.
- **The `v2.27` single-kernel honesty notice on the Brualdi tree is intact.** Rust `nanoda_bin` was never run on any node of that tree; no NDJSON export, console log or Rust declaration count exists for it; no Rust figure is claimed; the cumulative total stays at `212,807`.

---

## 1. Primary-Source Scholarly Attribution: the Brualdi Mathematics Is **Jon McBee's**

This is a **correctness debt against already-published `v2.27`**, and it is the first item of this release.

> **Attribution.** The mathematical proof that Minc's candidate uniquely minimizes the permanent on Brualdi's family of faces — i.e. the cohesiveness of `C_n = J_n − I_n + E_00` for all `n ≥ 4`, Brualdi's 1985 conjecture — is due to **Jon McBee**, *Permanent minimization on Brualdi's family of faces*, Hexagon preprint, **11 December 2026**, DOI [`10.5281/zenodo.25108867`](https://doi.org/10.5281/zenodo.25108867). The contribution archived here is an independent end-to-end pure-kernel Lean `4.33.1` formalization of that result, completed **12 days after the preprint**, verified by the upstream sandboxed checker as a `7`-PR reduction/proof tree. As McBee states, the general characterization in **Minc's Problem 14 remains open**; nothing here closes it.

Verified against primary sources rather than taken on trust (live Zenodo record re-read for this release):

| Field | Value |
|---|---|
| Title | *Permanent minimization on Brualdi's family of faces* |
| Creator | **McBee, Jon** (Independent Researcher, Coracle) — ORCID [`0009-0000-7524-4470`](https://orcid.org/0009-0000-7524-4470) |
| Publication date | **`2026-12-11`** |
| Zenodo record created | `2026-12-12T01:34:48Z` |
| Version DOI | [`10.5281/zenodo.25108867`](https://doi.org/10.5281/zenodo.25108867) |
| Concept DOI | [`10.5281/zenodo.25108866`](https://doi.org/10.5281/zenodo.25108866) |
| Resource type / licence | Preprint / CC-BY-4.0 |

Verbatim from the abstract: *"For every order n at least four, Minc's candidate is the unique global permanent minimizer on the face of doubly stochastic matrices with all diagonal entries except the first prescribed to vanish. We prove a quantitative stability bound and cohesion of Brualdi's family. **The general characterization in Minc's Problem 14 remains open.**"*

**Two consequences, applied throughout this release.** First, **credit**: the *mathematics* is McBee's; `v2.27` is a rapid, independent, end-to-end **formalization** of it, not a discovery. Second, **scope**: `v2.27`'s title paired "Brualdi's 1985 Cohesiveness Conjecture" with "Minc's Problem 14" for this specific face — correct as scoped, but it now carries McBee's own caveat so no reader infers that the general problem is closed. The attribution appears in [`README.md`](README.md), these release notes, [`lean4_modules/REVIEWER_INSTRUCTIONS_LEAN4_v2_30.md`](lean4_modules/REVIEWER_INSTRUCTIONS_LEAN4_v2_30.md) and the flagship report [`audits_and_manifests/lefttosolve_submissions/MINC_BRUALDI_FLAGSHIP_REPORT.md`](audits_and_manifests/lefttosolve_submissions/MINC_BRUALDI_FLAGSHIP_REPORT.md).

### All `7` Brualdi PRs are now merged on `upstream/main`

Re-read from the live GitHub REST API at the `v2.28` census snapshot: **`7 / 7` MERGED**, with all `7` payload paths independently re-confirmed present on `main`.

| PR | Payload | Merged (UTC) |
|---|---|---|
| [`#337875`](https://github.com/lefttosolve2/open-math-agents/pull/337875) | `reductions/…R1.lean` | `2026-12-23T03:01:11Z` |
| [`#337951`](https://github.com/lefttosolve2/open-math-agents/pull/337951) | `reductions/…R1.H2.R1.lean` | `2026-12-23T03:19:46Z` |
| [`#338003`](https://github.com/lefttosolve2/open-math-agents/pull/338003) | `proofs/…R1.H1.lean` | `2026-12-23T03:27:18Z` |
| [`#338071`](https://github.com/lefttosolve2/open-math-agents/pull/338071) | `proofs/…R1.H3.lean` | `2026-12-23T03:34:50Z` |
| [`#338106`](https://github.com/lefttosolve2/open-math-agents/pull/338106) | `proofs/…R1.H2.R1.H2.lean` | `2026-12-23T03:42:00Z` |
| [`#338357`](https://github.com/lefttosolve2/open-math-agents/pull/338357) | `proofs/…R1.H2.R1.H1.lean` | `2026-12-23T04:44:03Z` |
| [`#338458`](https://github.com/lefttosolve2/open-math-agents/pull/338458) | `proofs/…R1.H4.lean` | `2026-12-23T04:52:03Z` |

### Census snapshot and state rule

Every PR count in `v2.28` is anchored to the census snapshot **`2026-12-23T19:35:29Z`**, an instant taken **before** the census query, so completeness of the `created_at <= snapshot` set is guaranteed rather than assumed (`pr_census_snapshot_rule`). The merged/open split — **`111` merged, `8` open CI-green, `0` rejected, `0` pending-CI**, plus `2` self-closed superseded drafts (`#333194` → `#333501`, `#335181` → `#335227`) — is the state **observed at that instant** (`pr_state_snapshot_rule`). Merging an already-CI-green open PR only moves it between buckets, so the **`119 / 119` total is invariant under later merges**; a reviewer re-querying later will legitimately see a different split at the same total. Arithmetic: `111 + 8 + 2 = 121` opened at or before the snapshot; `111 + 8 = 119` unique live CI-green; `119 / 119` payloads bundled (`100%` coverage, `0` deferred) plus queued PR #6 = `120` bundled PR `.lean` files.

---

## 2. Original Number-Theory Research: Luca–Marques / Mandal–Mohan **Question 1.20**, OEIS **A111035**

New public directory: [`research_notes/wave50_fibonacci_means_a111035/`](research_notes/wave50_fibonacci_means_a111035/)

> ### :warning: Strict Epistemic Labelling (`MATH-INV-01`)
>
> **Question 1.20 REMAINS STRICTLY OPEN.** `0` consecutive triples were found in any range searched; **no disproof exists either**. The quantitative model fitted here places the first `(even, odd)` gateway pair **heuristically near `10^25` or beyond**, and a triple strictly further still — that is a **heuristic**, not a theorem. **There is `0` Lean 4 content for Question 1.20 anywhere in this release**; the upstream statement `three-consecutive-integral-fibonacci-means` still carries `sorry`, and nothing was submitted. The five structure theorems are **classical pen-and-paper mathematics and are not machine-checked** — formalising them needs Pisano-period infrastructure absent from Mathlib `v4.33.1`.

With `Σ_{k=1}^{m} F_k = F_{m+2} − 1`, the integral-mean condition is `m | F_{m+2} − 1`, i.e. `m ∈ A111035`. Question 1.20 asks for three consecutive such integers.

### 2.1 Five structure theorems — [`FIVE_STRUCTURE_THEOREMS.md`](research_notes/wave50_fibonacci_means_a111035/FIVE_STRUCTURE_THEOREMS.md)

1. **Odd-root rigidity.** For every prime power `p^a` and every **odd** `r`: `F_r ≡ 1 (mod p^a)` **iff** `r ≡ ±1 (mod π(p^a))`. No sporadic odd root ever exists.
2. **Complete root classification.** The full solution set of `F_r ≡ 1 (mod p^a)` in `Z/π(p^a)` is `{1, −1, 2} ∪ {π/2 − 2 iff z(p^a) ≢ 2 (mod 4)}` for `p ≥ 5`; `{±1, 2}` for `p = 2`; `p = 3` anomalous. **Census-confirmed across `2,261` primes `≤ 20000`** — exactly `1,508` carry the fourth root, matching the predicted count, max `|roots| = 4`.
3. **No odd square `> 1` in A111035.** For odd `λ > 1` with no Wall–Sun–Sun prime factor (true for all `λ < 2^64`), `λ² ∉ A111035`. **This kills the mirror of the `719`-member square-pair family** — the first provable one-sidedness result for an entire pair family.
4. **Channel-width hierarchy.** Odd `m > 1` lies in A111035 iff every `p^a ∥ m` satisfies `π(p^a) | m+1` or `π(p^a) | m+3`. The channel widths mod `24` reproduce the observed class abundances **exactly**, re-derive the Mandal–Mohan odd-class exclusions `m ≢ 3, 9 (mod 24)` from scratch, and show **class 1 — the triple gateway — is provably the narrowest class**.
5. **Pair asymmetry.** `(odd, even)` pairs admit a *single-modulus coincidence*, which makes them constructible and abundant; `(even, odd)` pairs **provably cannot** (reference moduli `{M}` vs `{M+2, M+4}` are disjoint with pairwise `gcd | 4`). **Consequence: `(even, odd)` pairs and triples are algebraically unobstructed, so no congruence or parity obstruction can refute Q1.20.**

### 2.2 Dual-verified computational catalogues (all `< 1 MB`)

| Catalogue | Size | Record | Prior art |
|---|---|---|---|
| [`catalogs/class1_members_37.csv`](research_notes/wave50_fibonacci_means_a111035/catalogs/class1_members_37.csv) | `37` members with full factorisations, up to **`72,097,704,167,160,097 ≈ 7.2 × 10^16`** | largest class-1 catalogue assembled | literature knew **`2`** |
| [`catalogs/oddeven_pairs_322.csv`](research_notes/wave50_fibonacci_means_a111035/catalogs/oddeven_pairs_322.csv) | **`322`** pairs (**`279`** new, **`125`** non-square) | largest new non-square pair `(5 359 506 067 565 999, 5 359 506 067 566 000) ≈ 5.36 × 10^15` | non-square record was `2.5 × 10^8` |
| [`catalogs/square_pairs_719.csv`](research_notes/wave50_fibonacci_means_a111035/catalogs/square_pairs_719.csv) | **`719`** pairs `(λ² − 1, λ²)`, `λ ≡ 0 (mod 12)`, `λ ≤ 10^8` | max `M = 9 894 119 361 379 344 < 10^16`; `0` right-pairs, `0` triples | — |
| [`catalogs/class15_members_373.csv`](research_notes/wave50_fibonacci_means_a111035/catalogs/class15_members_373.csv) | **`373`** members `≤ 10^10` (`88` exhaustive + `285` new) | the second gateway class | — |

### 2.3 Exhaustive bounds — machine-readable in [`SEARCH_BOUNDS.json`](research_notes/wave50_fibonacci_means_a111035/SEARCH_BOUNDS.json)

| Search | Bound | Outcome |
|---|---|---|
| **full exhaustive** membership sieve | **`2.62 × 10^8`** | `61,719` members, **`0` triples**, `0` `(even, odd)` pairs |
| class-1 exhaustive stride sieve | **`10^10`** (was `5 × 10^8`) | exactly `8` members, all gateway-vacant |
| class-15 exhaustive stride sieve | **`10^10`** (was `2.62 × 10^8`) | `373` members, all `(14, 15)`-vacant |
| square family `M = λ²` | `λ ≤ 10^8` (`M ≤ 10^16`) | `719` left-pairs, `0` right-pairs, `0` triples |
| smooth even-member engine | complete `≤ 10^14` (+ partial `10^15`/`10^16`) | `4.01 M` even members, `≈ 16 M` gateway trials, `0` `(even, odd)` pairs |

### 2.4 Bundled independent verifier

[`verify_a111035_catalogs.py`](research_notes/wave50_fibonacci_means_a111035/verify_a111035_catalogs.py) re-decides `m | F_{m+2} − 1` for **every** bundled entry and every neighbour, in exact integer arithmetic, by **two independent `O(log k)` algorithms** — binary powering of the Fibonacci matrix `Q = [[1,1],[1,0]]`, and the fast-doubling recursion — reporting any disagreement as a failure rather than resolving it silently. It also re-decides every factorisation prime by deterministic Miller–Rabin, re-derives every `square`/`nonsquare` and `new`/`known` tag, and re-tests the gateway vacancy. It contains **no `assert` statement**, so `-O` changes nothing.

```
$ cd research_notes/wave50_fibonacci_means_a111035 && python3 -O verify_a111035_catalogs.py
[1/5] class-1 catalogue (m = 1 mod 24): 37 entries            -> 37 distinct members, all re-verified
[2/5] (odd, even) consecutive pairs: 322 entries              -> 279 new (beyond 2.62e8), of which 125 non-square
[3/5] square-family pairs (lambda^2 - 1, lambda^2): 719        -> lambda range 108..99469188, max M = 9894119361379344
[4/5] class-15 catalogue (m = 15 mod 24): 373 entries          -> 373 distinct members, all re-verified
[5/5] gateway vacancy over all 2150 bundled members            -> 0 (even, odd) pairs, 0 consecutive triples
membership decisions made : 3431 | engine disagreements : 0 | failures : 0
VERDICT: PASS -- every bundled A111035 entry independently re-verified
```

The discovery runs used a *different* engine pair again (C `__int128` fast doubling plus PARI/GP matrix powers, and an independent pure-Python fast doubling), so every bundled entry has now been decided by **at least three independent implementations**.

### 2.5 Credit

Question: **Luca–Marques**. Triple-class and pair-gateway framework, including Theorem 1.24 and the odd-class exclusions: **Mandal–Mohan**, [`arXiv:2611.32519`](https://arxiv.org/abs/2611.32519) — Theorem 4 here *re-derives* their exclusions and does not claim them. Sequence: OEIS [A111035](https://oeis.org/A111035). The five theorems, four catalogues and new bounds are the contribution of this work.

---

## 3. Three Dual-Verified Wave-50 Open-Conjecture Findings

New public directory: [`research_notes/wave50_open_conjecture_findings/`](research_notes/wave50_open_conjecture_findings/) — overview in [`REPORT_WAVE50_OPEN_CONJECTURE_TRIAGE.md`](research_notes/wave50_open_conjecture_findings/REPORT_WAVE50_OPEN_CONJECTURE_TRIAGE.md). All six triaged targets were confirmed live with `0` open or merged **proof** PRs before any computation; all statements still carry `sorry`; all four MathOverflow questions had `0` answers. **Each finding carries `0` Lean 4 claim.**

### 3.1 `mse-3257042` — negative resolution at conjecture level

**Tier: high-precision numerical refutation — NOT a proof and NOT a rigorous disproof.**
A `300`-digit PARI/GP `lindep` plus an independent `1024`-bit Arb cross-check (zero shared code) show that the only `ℚ`-relation among the `8` constants **exactly as formalized** is

```
[ −1, 0, −13921, −1296, −6087, −4428, −192, −216 ]
```

— whose second entry, **the coefficient on the bare weight-`8` constant `Cl₈(π/3)`, is `0`**. The formalized statement requires `b ≠ 0`. The known weight-`9` identity is confirmed with residual exponent `2^{-1007}`; the dual quadratures for `Ls₈` agree to `2^{-755}`; coefficient heights `≲ 10^25` are excluded. Supporting exclusions: `π·Cl₈(π/3)` is not in the weight-`9` span (pseudo-relations at height `≈ 10^27`, residual `2^{-528}`), and `Ls₈(π/3)` does not reduce over `ℚ` to the depth-`1` basis — the structural reason the `m = 2, 4, 6` pattern stops at `m = 8`. Positive control: the pipeline independently recovered the classical duplication formula `Cl₈(2π/3) = (128/129)·Cl₈(π/3)`. A rigorous disproof needs `ℚ`-linear-independence results beyond current transcendence theory; **not Lean-closable in principle**. Full receipts: [`MSE_3257042_WEIGHT9_LINDEP_RESOLUTION.md`](research_notes/wave50_open_conjecture_findings/MSE_3257042_WEIGHT9_LINDEP_RESOLUTION.md).

### 3.2 `oeis-a385658` — `140` new exact least primes beyond Zhi-Wei Sun's published b-file

**Tier: exact finite computational verification. The conjecture itself remains OPEN.**
Zhi-Wei Sun's b-file (`n ≤ 500`) re-certified with **`0` failures**; least-ness spot-checked against OEIS for `n ≤ 60` with **`0` mismatches**; and extended into fresh territory **`n = 501..640` — `140` new exact Rabin-verified least primes, max `33,721` (at `n = 610`), `0` counterexamples**. A counterexample was the only Lean-closable outcome; the `ℚ`-reducibility channel is empty through `n = 640`. Independently re-verified for this release by a **Niebur-formula `τ` recomputation** (algorithmically distinct from the discovery run's eta-product route; `τ(1..10)` matches A000594) plus a **full flint factorisation** accepted only on a single simple factor of full degree: **`140 / 140` irreducibility re-verified, `8 / 8` sampled least-ness re-verified, `0` failures.** Scope stated exactly: the remaining `132` least-ness claims rest on the discovery run alone. Data and receipt: [`OEIS_A385658_EXTENSION_N501_640.md`](research_notes/wave50_open_conjecture_findings/OEIS_A385658_EXTENSION_N501_640.md) · [`data/a385658_least_primes_501_640.csv`](research_notes/wave50_open_conjecture_findings/data/a385658_least_primes_501_640.csv).

### 3.3 `mo-403860` / `mo-401706` — a proved partial obstruction

**Tier: partial structural obstruction (proved). Both MathOverflow questions REMAIN OPEN.**
A delta-matroid / alternating-path (symmetric exchange) argument proves that **pure two-mode unweighted `{0,1}` bipartite gadgets are impossible for `n ≥ 2`**, for both the `pm + 1` construction and the `pm(G) + pm(H)` construction with `G = H = K_{n,n}`, regardless of gadget size. This explains mechanically why every naive gadget yields a principal permanental-minor sum `Σ_S per(A[S])` instead of the target. **Limitations stated plainly:** middle-heavy weight patterns and non-conservative transforms both escape the argument, and both staged statements additionally require `Turing.TM2ComputableInPolyTime` witnesses. Note: [`MO_403860_401706_DELTA_MATROID_OBSTRUCTION.md`](research_notes/wave50_open_conjecture_findings/MO_403860_401706_DELTA_MATROID_OBSTRUCTION.md).

---

## 4. Archive Mechanics

- **Renamed, with every internal pointer repointed (`0` stale `v2_27` pointers remain):**
  `lean4_modules/REVIEWER_INSTRUCTIONS_LEAN4_v2_27.md` → `lean4_modules/REVIEWER_INSTRUCTIONS_LEAN4_v2_28.md` (renamed again in `v2.30` to [`lean4_modules/REVIEWER_INSTRUCTIONS_LEAN4_v2_30.md`](lean4_modules/REVIEWER_INSTRUCTIONS_LEAN4_v2_30.md)) · `audits_and_manifests/GITHUB_v2_27_PROVENANCE.json` → `audits_and_manifests/GITHUB_v2_28_PROVENANCE.json` (renamed again in `v2.30` to [`audits_and_manifests/GITHUB_v2_30_PROVENANCE.json`](audits_and_manifests/GITHUB_v2_30_PROVENANCE.json)) · `audits_and_manifests/ZERO_SOURCE_LEAK_AUDIT_RECEIPT_GITHUB_v2_27.json` → `audits_and_manifests/ZERO_SOURCE_LEAK_AUDIT_RECEIPT_GITHUB_v2_28.json` (renamed again in `v2.30` to [`audits_and_manifests/ZERO_SOURCE_LEAK_AUDIT_RECEIPT_GITHUB_v2_30.json`](audits_and_manifests/ZERO_SOURCE_LEAK_AUDIT_RECEIPT_GITHUB_v2_30.json))
- **Updated:** [`README.md`](README.md) (title, badges, new quickstart §1, new executive-highlight rows, McBee attribution), [`README_VERIFY.md`](README_VERIFY.md), [`CITATION.cff`](CITATION.cff) (`version: 2.28.0`), [`.github/workflows/verify_archive_integrity.yml`](.github/workflows/verify_archive_integrity.yml) (`v2.28`), [`.gitattributes`](.gitattributes), and [`audits_and_manifests/SHA256SUMS.txt`](audits_and_manifests/SHA256SUMS.txt) (regenerated, `100%` exact parity).
- **CI guards unchanged and still exact:** `254` standalone `.lean` + `120` PR `.lean` = `374`, `0` `sorry`/`admit`/`native_decide`, `0` double quotes across all `120` PR files; `116` teorth + `34` MIPLIB = `150` hardened Python `-O` verifiers with `0` `assert` via AST; `68` whitelisted `.jl`; `12` PDFs scanned via `pdftotext`; every file `< 50 MiB`. The new `research_notes/` Python verifier lives outside the two count-guarded directories, so no CI count changes — and it is assert-free regardless.
- **No multi-MB raw dumps were committed.** The discovery run's `phi_even_members.tsv` raw member dump (`492 MB`) is deliberately excluded; only compact verified catalogues (largest: `30,867` B) are bundled.
- **Editorial gate:** Independent 8-Gate Adversarial Editorial Referee **#58** — see the receipt accompanying this release. `v2.28` was not tagged, pushed or published until Referee #58 returned `8 / 8 ACCEPT (GO)`.

## 5. Carry-Forward Assets (`100%` Untouched)

`100 / 100` `teorth/optimizationproblems` world records across `80` constants (`14` both-sided, `12` still-live uncontested); `5` MIPLIB 2017 `open-v31` closures plus the `ns1690781` exact-rational dual bound world record; the `srg(85,42,20,21)` LRAT closure manifests; `11` refereed papers plus the DAIDALOS `v2.2` proposal; and all prior flagship Lean proof trees, byte-for-byte unchanged.
