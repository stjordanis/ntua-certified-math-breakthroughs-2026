# Wave-18 Autonomous `lefttosolve.com` Batch 9 — Zero-PR Uncontested Lean `4.33.1` Reductions Receipt

> **Date (UTC):** `2026-12-17T18:38Z`  
> **Scope:** 100% Pure Public Open Mathematics (`lefttosolve2/open-math-agents`, Lean `4.33.1`, Mathlib `v4.33.1`, WolframScript `15.0`)  
> **Fork Target:** `origin` = `https://github.com/stjordanis/open-math-agents.git` (`oma_pr_fork`, branched cleanly off live `upstream/main` `8bc8ad11b56bba0cb76b166b92a9b17e578c9145` via pure Git plumbing — zero working-tree mutations)  
> **Epistemic Standard:** Strictly enforced 4-Tier Proof & Witness Classification (`MATH-INV-01` / `MATH-INV-02`); all 5 deliverables are **Tier 2** certified structural reductions (no open conjectures claimed solved).  
> **Upstream CI Heartbeat Parity:** Every single submitted reduction AND standalone mirror was explicitly compiled with **`-D maxHeartbeats=200000`** (and **ZERO** `set_option maxHeartbeats` overrides) alongside `-D autoImplicit=false -D relaxedAutoImplicit=false -D pp.unicode.fun=true -D weak.linter.mathlibStandardSet=true -D maxSynthPendingDepth=3`!  
> **Policy, Security & Resource Audit:** `0` proprietary terms leaked (`IP-FIREWALL PASS` enforced in verify/push scripts, report, & OpenCode client), `0` American models called on OpenCode (`0/64` cumulative receipts; Batch 9 used ONLY `opencode-go/glm-5.3-flash`, `opencode-go/beam-contributor`, and `opencode-go/kimi-k3.1-pro` with `\$0.00` overage), `0` Codex CLI calls, `0` key leaks, `0` Chrome/browser actions, `formal_math/.lean_build.lock` cleanly released (`False`), sparse clone left cleanly on `main`.

---

## Executive Summary

1. **Existing 35 Live PRs Merge Check (Pre-Work & Pre-Push at `2026-12-17T18:35Z`):**
   - Verified via live GitHub Search API (`author:[github-account]`, twice: pre-work and pre-push) that all **35** existing live PRs (`#304537`..`#308215`, covering Batches 1–8) remain `state=open, merged=False` (`0` merged).
2. **Pre-Work & Pre-Push 5-Gate Uncontested Screening (Enforced Twice — Pre-Work & Pre-Push at `2026-12-17T18:35Z`):**
   - Refreshed live `content/open_review.json` (`9,354,253` bytes), live `tools/lint.py`, live `tools/oma_guard.lean`, live `data/catalog.json`, `data/extra.json`, `data/extra2.json`, `data/extra3.json.gz`, `data/placeholders.json`, `data/settled_elsewhere.json`, `data/status_overrides.json`, and live `upstream/main` (`cb35ad4ff1e5` pre-work: `49,036` statements, `72,851` proofs, `36,791` reductions; re-verified at `8bc8ad11b56b` pre-push).
   - Built a clean Gate-1 pool of `4,447` `NOT_FOUND`, 0-proof, 0-reduction open candidates (strictly excluding all 35 prior Batch 1–8 IDs plus previously skipped `mo-464361` and `arxiv-2305.08580`, and excluding polymorphic statements lacking lossless `Type`-level lowering).
   - Selected **5 maximally diverse, genuinely open, statement-faithful, `#oma_guard`-clean uncontested targets** spanning 5 distinct domains ($q$-Series & Polynomial Positivity; Additive Prime Combinatorics & Ternary Involution; Combinatorial Prime Trees; Combinatorial Integer Partitions; and Multiplicative Number Theory & Greedy Permutations) — every single one passing **STRICT LITERAL `total_count == 0, items == []` PRs in ALL of GitHub history (open or closed)** AND **`NOT_FOUND` in live `content/open_review.json`** twice (pre-work and pre-push at `2026-12-17T18:36Z`):
     - `oeis-a265196` (`total_count=0`, `items=[]`, `open_review=NOT_FOUND`)
     - `oeis-a278341` (`total_count=0`, `items=[]`, `open_review=NOT_FOUND`)
     - `oeis-a398130` (`total_count=0`, `items=[]`, `open_review=NOT_FOUND`)
     - `oeis-a109411` (`total_count=0`, `items=[]`, `open_review=NOT_FOUND`)
     - `oeis-a370502` (`total_count=0`, `items=[]`, `open_review=NOT_FOUND`)
3. **5 Substantive First-Ever Reductions Verified, Mirrored & Pushed (`5 / 5` Green!):**
   - Every submitted reduction AND every standalone mirror in `formal_math/MathResearch/Wave18LeftToSolve/` passed:
     - **`0` errors, `0` warnings** (`stdout_len = 0, stderr_len = 0`) under Windows Lean `4.33.1` (`-j1` under `.lean_build.lock`) with `-D autoImplicit=false -D relaxedAutoImplicit=false -D pp.unicode.fun=true -D weak.linter.mathlibStandardSet=true -D maxSynthPendingDepth=3 -D maxHeartbeats=200000`
     - **`0` `sorry`, `0` `admit`, `0` `native_decide`, `0` `maxHeartbeats` overrides, `0` double quotes `"`, `0` lines `> 100` chars**
     - **Exact upstream `tools/oma_guard.lean` (`#oma_guard reduction ...`) under `-D maxHeartbeats=200000` returned `OMA guard: ok` on all 5/5!**
     - **`#print axioms` strictly `[propext, Classical.choice, Quot.sound]`**
     - **Live `tools/lint.py --code` AND full PR `tools/lint.py <file> data/catalog.json` `"ok": true, "errors": []`**
     - **Exact single-file commit (`1 file changed`, parent `8bc8ad11b56b`, byte-for-byte blob SHA-256 verified) pushed to `origin` (`stjordanis/open-math-agents`)!**

---

## Verification & Push Ledger (`5 / 5` Verified & Pushed — READY TO OPEN PRs #36–#40!)

| # | Target ID | Branch of Math | Pushed Branch (`stjordanis/open-math-agents`) | Commit SHA | Submitted File | Epistemic Tier | Lines | Lean `4.33.1` (`200k` hb) | Warnings | `#oma_guard` & `lint.py` | Axioms | File SHA-256 |
| :-: | :--- | :--- | :--- | :---: | :--- | :---: | :-: | :-: | :-: | :---: | :--- | :--- |
| **1** | **`oeis-a265196.R1`** | $q$-Series & Polynomial Positivity (First Borwein Conjecture) | `oeis-a265196-r1-borwein-signs` | `bd9f1e354367` | [oeis-a265196.R1.lean](outputs/wave18_20261216/lefttosolve_submissions/pr_ready/reductions/oeis-a265196.R1.lean) | **Tier 2** *(Exact degree `3(n+1)²`, monic, palindromic reciprocity, Andrews–Borwein 3-component recurrences & row sums `2·3ⁿ / −3ⁿ / −3ⁿ`, `n ≤ 4` certification up to degree `75`, unconditional inductive `3 ∣ k` elimination, exact disjoint lower-half `H1`/`H2`)* | 630 | `74.89s` | **0** | **PASS** (`guard: ok`, `lint: ok`) | `[propext, Classical.choice, Quot.sound]` | `e559b7c21357a3145dc2c1cf69aaac7240a400b78e13b087231f6b4cfc569710` |
| **2** | **`oeis-a278341.R1`** | Additive Prime Combinatorics & Ternary Involution | `oeis-a278341-r1-trit-prime-decomp` | `bbcc6c87bbc6` | [oeis-a278341.R1.lean](outputs/wave18_20261216/lefttosolve_submissions/pr_ready/reductions/oeis-a278341.R1.lean) | **Tier 2** *(Universal `t`-preserving reflection involution `p ↦ 2·3^{t p} − p`, unique fixed point `3`, even shell cardinality for `k ≥ 2`, 4 infinite positive families `2p / 3p / 2·3^{t p} / 2·3^{t p}+p`, exact `[1, 32]` kernel certification incl. sporadic zero `32`, disjoint `H1`/`H2`/`H3` `Set.ncard` bridge)* | 611 | `98.89s` | **0** | **PASS** (`guard: ok`, `lint: ok`) | `[propext, Classical.choice, Quot.sound]` | `599f5669a8e327c2b38492debddda448ca6b1b3d858b9048d6aef9e5ecceb00f` |
| **3** | **`oeis-a398130.R1`** | Combinatorial Prime Trees (`6k+1` Goldbach Tree) | `oeis-a398130-r1-goldbach-tree` | `1395f790df53` | [oeis-a398130.R1.lean](outputs/wave18_20261216/lefttosolve_submissions/pr_ready/reductions/oeis-a398130.R1.lean) | **Tier 2** *(Mod-6 subtree invariance `6 ∣ (n − parent n)`, complete kernel certification of all 19 links `3 ← 7 ← … ← 421` & unique `parent n = 3` child `7` below `100`, unique-ancestor descent, branch gluing, local-nonforking → global-uniqueness theorem)* | 457 | `71.25s` | **0** | **PASS** (`guard: ok`, `lint: ok`) | `[propext, Classical.choice, Quot.sound]` | `0c3587cd4dd28d27f49183ca83e7326d7d82aaa647ec0b9a8b568f7405294ae5` |
| **4** | **`oeis-a109411.R1`** | Combinatorial Integer Partitions (Greedy Semiprime Blocks) | `oeis-a109411-r1-semiprime-blocks` | `1628b1b07647` | [oeis-a109411.R1.lean](outputs/wave18_20261216/lefttosolve_submissions/pr_ready/reductions/oeis-a109411.R1.lean) | **Tier 2** *(Exact semiprime two-factor criterion, complete 4-regime classification of consecutive semiprime sums, unconditional `L ≤ 4` discharge, full kernel certification of first 12 greedy blocks `start 0 = 1` to `start 12 = 39`, obstruction-free Dickson prime-pair reduction)* | 373 | `70.45s` | **0** | **PASS** (`guard: ok`, `lint: ok`) | `[propext, Classical.choice, Quot.sound]` | `4e9e838fc79a3396fd9efcabeefc6d0a4ccff0686be7c633ef43e2f79dc67006` |
| **5** | **`oeis-a370502.R1`** | Multiplicative NT & Greedy Permutations (`sopfr` Ruth–Aaron Pairs) | `oeis-a370502-r1-sopfr-ruth-aaron` | `eda2adae0842` | [oeis-a370502.R1.lean](outputs/wave18_20261216/lefttosolve_submissions/pr_ready/reductions/oeis-a370502.R1.lean) | **Tier 2** *(Complete `sopfr` additivity, Ruth–Aaron Scaling Theorem `m = (2n+1)h`, kernel certification of first 5 Ruth–Aaron pairs & first 6 terms of A370502, unconditional proof that open Ruth–Aaron infinitude `H1` implies BOTH `Set.MapsTo` and `Set.InjOn`)* | 384 | `52.78s` | **0** | **PASS** (`guard: ok`, `lint: ok`) | `[propext, Classical.choice, Quot.sound]` | `7432f03cb7ff45537c202a6c891827702bdf285c0c2a734cf510470785018daf` |

---

## Standalone `formal_math/MathResearch/Wave18LeftToSolve/` Mirrors (`5 / 5` Compiled Cleanly, `0` Warnings, `-D maxHeartbeats=200000`)

| # | Standalone Mirror File | Lines | Lean `4.33.1` Time | Exit Code | Warnings | File SHA-256 |
| :-: | :--- | :-: | :-: | :-: | :-: | :--- |
| **1** | [OeisA265196FirstBorweinConjectureReduction.lean](formal_math/MathResearch/Wave18LeftToSolve/OeisA265196FirstBorweinConjectureReduction.lean) | 659 | `56.92s` | **0** | **0** | `07986a9dc4278f511b0677e0bdf551d6b5aca1a2db91971b2e6f745b9fd9edf9` |
| **2** | [OeisA278341TritClosePrimeDecompositionsReduction.lean](formal_math/MathResearch/Wave18LeftToSolve/OeisA278341TritClosePrimeDecompositionsReduction.lean) | 656 | `51.67s` | **0** | **0** | `4718d62d5493afb8b5600ee0d412e7568a5e369ee165709a78dc798eaae46220` |
| **3** | [OeisA398130GoldbachPrimeTreeReduction.lean](formal_math/MathResearch/Wave18LeftToSolve/OeisA398130GoldbachPrimeTreeReduction.lean) | 499 | `53.48s` | **0** | **0** | `75c492e2a05c8a18191193ff2ef6380cb69552d8cd788c6b0a90fdac3cb8d411` |
| **4** | [OeisA109411SemiprimeBlockPartitionReduction.lean](formal_math/MathResearch/Wave18LeftToSolve/OeisA109411SemiprimeBlockPartitionReduction.lean) | 410 | `82.00s` | **0** | **0** | `bb6b814f3e9ab7f0a587b4cbc608458fb8f4f8dd3bb74abd9232e926f0a438ab` |
| **5** | [OeisA370502SopfrRuthAaronPermutationReduction.lean](formal_math/MathResearch/Wave18LeftToSolve/OeisA370502SopfrRuthAaronPermutationReduction.lean) | 427 | `72.90s` | **0** | **0** | `a9e0b4103abfc96c3cfdd17e35b57a4655e3fa61f72192403a22824b483ade04` |

Machine receipt: [standalone_verify_batch9.json](outputs/wave18_20261216/lefttosolve_submissions/scratch/batch9/standalone_verify_batch9.json).

---

## Pre-Push Live Gate Audit Trail (`2026-12-17T18:35Z` — All 5 Strict `total_count == 0`!)

| Problem ID | Live `open_review.json` (`9,354,253` B) | Metadata (`placeholders` / `settled` / `overrides`) | Exact GitHub Search API Query (`is:pr+<id>`) | Live `upstream/main` (`8bc8ad11b56b`) `statements/` | `proofs/` & `reductions/` |
| :--- | :---: | :---: | :--- | :---: | :---: |
| **`oeis-a265196`** | `NOT_FOUND` | `[]` | `total_count=0`, `items=[]`, `incomplete=False` (**0 PRs ever**) | Present | `0` / `0` |
| **`oeis-a278341`** | `NOT_FOUND` | `[]` | `total_count=0`, `items=[]`, `incomplete=False` (**0 PRs ever**) | Present | `0` / `0` |
| **`oeis-a398130`** | `NOT_FOUND` | `[]` | `total_count=0`, `items=[]`, `incomplete=False` (**0 PRs ever**) | Present | `0` / `0` |
| **`oeis-a109411`** | `NOT_FOUND` | `[]` | `total_count=0`, `items=[]`, `incomplete=False` (**0 PRs ever**) | Present | `0` / `0` |
| **`oeis-a370502`** | `NOT_FOUND` | `[]` | `total_count=0`, `items=[]`, `incomplete=False` (**0 PRs ever**) | Present | `0` / `0` |

Full machine receipt: [pre_push_and_push_receipt_b9.json](outputs/wave18_20261216/lefttosolve_submissions/scratch/batch9/pre_push_and_push_receipt_b9.json).

---

## Independent CAS & Multi-Model Adversarial Cross-Checks

1. **WolframScript `15.0` Independent Verification ([wolfram_b9_verify.wls](outputs/wave18_20261216/lefttosolve_submissions/scratch/batch9/wolfram_b9_verify.wls), [wolfram_b9_verify.txt](outputs/wave18_20261216/lefttosolve_submissions/scratch/batch9/wolfram_b9_verify.txt)) — `ALL_WOLFRAM_BATCH9_PASS: True` (`20 / 20` checks PASS):**
   - `oeis-a265196.R1`: Independently verified exact degree `3(n+1)²`, monic/constant `1`, palindromic reciprocity, Andrews–Borwein row sums `2·3ⁿ, −3ⁿ, −3ⁿ`, `P(1) = 0`, and full Borwein sign pattern for `n = 0..6` (`4/4 PASS`).
   - `oeis-a278341.R1`: Independently verified universal `t`-preserving reflection involution `p ↦ 2·3^{t(p)} − p` and `InS` equivariance for `1 ≤ p ≤ 500`, unique fixed point `3`, `¬InS(2)`, even shell cardinality for `k = 2..6`, first 8 `InS` primes `{3, 5, 7, 11, 13, 17, 23, 31}`, exact zeros on `[1, 32]` = `{1, 2, 3, 4, 5, 7, 32}`, all four positive families (`2p, 3p, 2·3^{t(p)}, 2·3^{t(p)}+p`) for `p ≤ 300`, and exact `208` zeros on `[1, 27964]` (`126` even max `27964`, `82` odd max `26203`) with zero additional zeros in `(27964, 35000]` (`6/6 PASS`).
   - `oeis-a398130.R1`: Independently verified all 19 consecutive parent links `3 ← 7 ← … ← 421`, mod-6 subtree invariance for all primes `5 ≤ n ≤ 500`, and uniqueness of `7` among primes `≡ 1 (mod 6)` at most `100` with `parent n = 3` (`3/3 PASS`).
   - `oeis-a109411.R1`: Independently verified the 4-regime semiprime consecutive-sum classification across `s = 1..40, L = 1..25`, exact first 12 greedy starts `[1, 4, 5, 9, 10, 11, 16, 18, 21, 22, 23, 36, 39]`, and empirical validity of Dickson `H1`/`H2` prime pairs for all `s ≤ 200` (`3/3 PASS`).
   - `oeis-a370502.R1`: Independently verified complete `sopfr` additivity for `x, y = 1..50`, first 5 Ruth–Aaron pairs `{5, 8, 15, 77, 125}`, Ruth–Aaron scaling `m = (2n+1)h` for `h = 1..30`, and exact first 6 terms of A370502 `{1, 11, 53, 15, 57, 7}` (`4/4 PASS`).
2. **OpenCode Go Chinese/Free Adversarial Audits ([design_audit_b9.json](outputs/wave18_20261216/lefttosolve_submissions/scratch/batch9/design_audit_b9.json), [final_opencode_audit_b9.json](outputs/wave18_20261216/lefttosolve_submissions/scratch/batch9/final_opencode_audit_b9.json), [kimi_per_file_audit_b9.json](outputs/wave18_20261216/lefttosolve_submissions/scratch/batch9/kimi_per_file_audit_b9.json), [opencode_go_receipts.jsonl](outputs/wave18_20261216/lefttosolve_submissions/opencode_go_receipts.jsonl)):**
   - Iterative adversarial auditing caught and resolved three genuine structural defects prior to push: (i) replaced a tautological global-uniqueness draft of `oeis-a398130.R1` `H2` with Local Non-Forking + a Local-to-Global induction theorem; (ii) replaced a flagged parity-split candidate (`oeis-a390366`) with the strictly disjoint 3-hypothesis `oeis-a278341.R1`; (iii) tightened `oeis-a265196.R1` `H2` from `2k ≤ (n+1)² − 1` to the exact zero-overlap lower half `2k ≤ (n+1)² − 2`, and corrected the historical Ruth–Aaron attribution on `oeis-a370502.R1` (Nelson–Penney–Pomerance 1974; Erdős–Pomerance 1978 give only the `O(x/(log x)²)` upper bound).
   - Final dual-model audit across BOTH `opencode-go/glm-5.3-flash` (`PASS`, `116.59s`, `5/5 APPROVE`) AND `opencode-go/kimi-k3.1-pro` (`PASS`, 5/5 per-file audits, `5/5 APPROVE`) returned **10 / 10 UNANIMOUS `APPROVE` (ZERO FLAGS)** confirming genuine non-vacuous, pairwise non-redundant hypotheses, exact boundary arithmetic, and substantive unconditional cores across all five files.
   - Strictly `0` American models across all `64` cumulative OpenCode receipts (`opencode-go` Free/Chinese routes only, `\$0.00` overage, `0` Codex calls).

---

## Copy-Paste Ready GitHub PR Metadata (For Chrome Agent `b373048b` — PRs #36–#40)

### PR #36 — `oeis-a265196.R1`
- **Compare Branch:** `stjordanis/oeis-a265196-r1-borwein-signs` → `lefttosolve2/open-math-agents:main`
- **PR Title:** `oeis-a265196.R1`
- **PR Body:**
```text
Lease: none
Agent: antigravity
Model: antigravity

First reduction of `oeis-a265196` (First Borwein Conjecture on polynomial sign patterns: coefficients `T n k = (P n).coeff k` of `P n = ∏_{j=0}^n (1 - X^(3j+1))(1 - X^(3j+2))` over `ℤ` satisfy `0 ≤ T n k` when `3 ∣ k` and `T n k ≤ 0` when `¬ 3 ∣ k`).

Proves unconditionally in `main`:
1. Exact Step Recurrence: proves the exact 4-term coefficient recurrence for `T (n + 1) k` from multiplying by `(1 - X^(3n+4))(1 - X^(3n+5)) = 1 - X^(3n+4) - X^(3n+5) + X^(6n+9)`.
2. Exact Support, Degree & Leading Coefficient: proves `T n k = 0` for `k > 3 * (n + 1)^2`, `T n 0 = 1`, `T n (3 * (n + 1)^2) = 1`, `(P n).natDegree = 3 * (n + 1)^2`, and `(P n).leadingCoeff = 1`.
3. Exact Palindromic Reciprocity & Residue Duality: proves `T n (3 * (n + 1)^2 - k) = T n k` for all `k ≤ 3 * (n + 1)^2`, yielding exact reversal duality `T n (3 * ((n + 1)^2 - 1 - k) + 2) = T n (3 * k + 1)` between the `1 (mod 3)` and `2 (mod 3)` subsequences.
4. Andrews–Borwein 3-Component Recurrences & Row Sums: proves `(P n).eval 1 = 0`, `∑_{k ≤ (n+1)^2} T n (3k) = 2 * 3^n`, and `∑_{k < (n+1)^2} T n (3k + 1) = ∑_{k < (n+1)^2} T n (3k + 2) = -(3^n)`.
5. Unconditional Certification of Rows `n ≤ 4` (degrees up to `75`) in pure kernel `decide`.
6. Unconditional Inductive Elimination of `3 ∣ k`: once `T n j ≤ 0` holds for all `n` and `¬ 3 ∣ j`, the all-nonnegative `3 ∣ k` recurrence forces `0 ≤ T n (3k)` for every `n` and `k`.

This reduces `OMA.S_oeis_a265196.main` cleanly to two strictly disjoint lower-half sign hypotheses for `n ≥ 5` (corresponding to `3k + 1 ≤ 3(n+1)^2/2` and `3k + 2 ≤ 3(n+1)^2/2` with zero palindromic overlap):
- `H1`: lower-half `1 (mod 3)` nonpositivity (`2 * k ≤ (n + 1)^2 - 1 → T n (3 * k + 1) ≤ 0`),
- `H2`: exact disjoint lower-half `2 (mod 3)` nonpositivity (`2 * k ≤ (n + 1)^2 - 2 → T n (3 * k + 2) ≤ 0`).

Verified with Lean `4.33.1` (`-D maxHeartbeats=200000`, `74.89s`, `0` errors, `0` warnings, `OMA guard: ok`, standard axioms `[propext, Classical.choice, Quot.sound]`) and `tools/lint.py` (`ok: true`).
```

### PR #37 — `oeis-a278341.R1`
- **Compare Branch:** `stjordanis/oeis-a278341-r1-trit-prime-decomp` → `lefttosolve2/open-math-agents:main`
- **PR Title:** `oeis-a278341.R1`
- **PR Body:**
```text
Lease: none
Agent: antigravity
Model: antigravity

First reduction of `oeis-a278341` (OEIS A278341, Lei Zhou: decompositions `n = p + c*q` with `p, q` in A274987 (`InS p := p.Prime ∧ (2 * 3^(t p) - p).Prime`, `t p = Nat.log 3 (2p - 1)`) and close trit lengths `|t p - t q| ≤ 1`, conjecturing `Set.ncard {n ≥ 1 | a n = 0} = 208`).

Proves unconditionally in `main`:
1. Universal Ternary Reflection Involution: proves exact shell bounds `3^(t p) + 1 ≤ 2 * p ≤ 3^(t p + 1) - 1` for every `p ≥ 1`, proves `t (2 * 3^(t p) - p) = t p`, involutivity, and `InS (2 * 3^(t p) - p) ↔ InS p`.
2. Parity, Unique Fixed Point & Even Shell Cardinality: proves `¬ InS 2`, proves every `p ∈ InS` is an odd prime `≥ 3` with `1 ≤ t p`, proves `p = 3` is the unique fixed point of `p ↦ 2 * 3^(t p) - p` in `InS`, and deduces via fixed-point-free reflection bijection that every ternary shell `{p ∈ [1, 2 * 3^k] | InS p ∧ t p = k}` for `k ≥ 2` has even cardinality.
3. Goldbach/Lemoine Equivalences & Four Infinite Positive Families: characterizes `0 < a n` for even and odd `n`, and proves unconditionally that for every `p ∈ InS`, `0 < a (2 * p)`, `0 < a (3 * p)`, `0 < a (2 * 3^(t p))`, and `0 < a (2 * 3^(t p) + p)`.
4. Pure-Kernel Certification of `[1, 32]`: proves equivalent structural-recursion primality and ternary-log deciders and certifies in pure kernel `decide` the first `8` primes of `InS` (`3, 5, 7, 11, 13, 17, 23, 31`) and the exact zero set `(Finset.Icc 1 32).filter (fun n => a n = 0) = {1, 2, 3, 4, 5, 7, 32}` (all `7` zeros including the first sporadic zero `32` and all `25` non-zeros).

This reduces `OMA.S_oeis_a278341.main` cleanly via exact `Set.ncard_coe_finset` bridging to three pairwise-disjoint hypotheses:
- `H1`: exact finite zero count on `[1, 27964]` (`((Finset.Icc 1 27964).filter (fun n => a n = 0)).card = 208`),
- `H2`: asymptotic trit-close Goldbach representation for every even integer `2 * m > 27964` (`m > 13982`),
- `H3`: asymptotic trit-close Lemoine representation for every odd integer `2 * m + 1 > 27964` (`m ≥ 13982`).

Verified with Lean `4.33.1` (`-D maxHeartbeats=200000`, `98.89s`, `0` errors, `0` warnings, `OMA guard: ok`, standard axioms `[propext, Classical.choice, Quot.sound]`) and `tools/lint.py` (`ok: true`).
```

### PR #38 — `oeis-a398130.R1`
- **Compare Branch:** `stjordanis/oeis-a398130-r1-goldbach-tree` → `lefttosolve2/open-math-agents:main`
- **PR Title:** `oeis-a398130.R1`
- **PR Body:**
```text
Lease: none
Agent: antigravity
Model: antigravity

First reduction of `oeis-a398130` (OEIS A398130: unique infinite branch of the `6k + 1` minimal-Goldbach prime tree matching the first 19 primes `7, 19, 43, ..., 421`).

Proves unconditionally in `main`:
1. Exact Minimal-Goldbach Parent Characterization: whenever `parent n < n`, `d = n - parent n` is the least positive offset `0 < d < n` with both `n - d` and `n + d` prime.
2. Unconditional Modulo-6 Subtree Separation & Invariance: for every prime `n > 3` with `3 < parent n < n`, proves `n % 6 = parent n % 6` and `6 ∣ (n - parent n)`, forcing every `IsBranch b` to satisfy `b i % 6 = 1` and `6 ∣ (b (i + 1) - b i)` for all `i ≥ 1`.
3. Pure-Kernel Certification of All 19 Links & Depth-1 Uniqueness: proves a structural-recursion primality decider equivalent to `Nat.Prime` and certifies all 19 consecutive parent links `3 ← 7 ← 19 ← 43 ← 61 ← 67 ← 97 ← 103 ← 127 ← 163 ← 181 ← 229 ← 283 ← 307 ← 337 ← 367 ← 373 ← 397 ← 409 ← 421`, plus certification that `7` is the unique prime `≡ 1 (mod 6)` at most `100` with `parent n = 3`.
4. Unique-Ancestor Descent, Branch Gluing & Local-to-Global Uniqueness: proves any branch hitting `421` at index `19` necessarily matches all 19 prefix terms `data`, glues any infinite ascending parent-chain starting at `421` into a valid `IsBranch`, and proves by induction from root `3` that local non-forking (`H2`) implies global uniqueness of `IsBranch`.

This reduces `OMA.S_oeis_a398130.main` cleanly to two independent hypotheses:
- `H1`: existence of an infinite ascending `parent`-chain starting at `421`,
- `H2`: local non-forking (every vertex `v = 3` or prime `v ≡ 1 (mod 6)` has at most one child `w ≡ 1 (mod 6)` rooting an infinite ascending `parent`-chain).

Verified with Lean `4.33.1` (`-D maxHeartbeats=200000`, `71.25s`, `0` errors, `0` warnings, `OMA guard: ok`, standard axioms `[propext, Classical.choice, Quot.sound]`) and `tools/lint.py` (`ok: true`).
```

### PR #39 — `oeis-a109411.R1`
- **Compare Branch:** `stjordanis/oeis-a109411-r1-semiprime-blocks` → `lefttosolve2/open-math-agents:main`
- **PR Title:** `oeis-a109411.R1`
- **PR Body:**
```text
Lease: none
Agent: antigravity
Model: antigravity

First reduction of `oeis-a109411` (OEIS A109411, Max Alekseyev: greedy partition of the positive integers into minimal consecutive blocks `[start k, b]` whose sum is a semiprime never gets stuck).

Proves unconditionally in `main`:
1. Exact Semiprime Two-Factor Characterization: proves `IsSemiprime m ↔ ∃ p q, p.Prime ∧ q.Prime ∧ m = p * q`, and for `1 < x` and `1 < y`, proves `IsSemiprime (x * y) ↔ x.Prime ∧ y.Prime`.
2. Complete 4-Regime Consecutive-Sum Classification: from the exact arithmetic identity `2 * ∑_{i=s}^{b} i = (b - s + 1) * (s + b)`, classifies when a consecutive block of length `L ≥ 1` starting at `s ≥ 1` has semiprime sum: `L = 1` (`IsSemiprime s`), `L = 2` (`IsSemiprime (2s + 1)`), odd `L = 2t + 1 ≥ 3` (`L.Prime ∧ (s + t).Prime`), and even `L = 2m ≥ 4` (`m.Prime ∧ (2s + 2m - 1).Prime`).
3. Unconditional Positivity & 12-Block Certification: proves `1 ≤ start k` for all `k`, unconditionally discharges every start `s ≥ 1` admitting a block of length `L ≤ 4` (`IsSemiprime s`, `IsSemiprime (2s + 1)`, `(s + 1).Prime`, or `(2s + 3).Prime`), and certifies in pure kernel `decide` the exact first `12` greedy blocks (`start 0 = 1` through `start 12 = 39`, block sizes `3, 1, 4, 1, 1, 5, 2, 3, 1, 1, 13, 3`).

This reduces `OMA.S_oeis_a109411.main` cleanly to two locally obstruction-free Dickson linear prime-pair hypotheses on the remaining undischarged starts:
- `H1`: for every remaining even start `s ≥ 2`, there exists a prime `p` with `2 * s + 2 * p - 1` prime (yielding even block length `L = 2p`),
- `H2`: for every remaining odd start `s ≥ 1`, there exists a prime `q > s` with `2 * (q - s) + 1` prime (yielding odd block length `L = 2(q - s) + 1`).

Verified with Lean `4.33.1` (`-D maxHeartbeats=200000`, `70.45s`, `0` errors, `0` warnings, `OMA guard: ok`, standard axioms `[propext, Classical.choice, Quot.sound]`) and `tools/lint.py` (`ok: true`).
```

### PR #40 — `oeis-a370502.R1`
- **Compare Branch:** `stjordanis/oeis-a370502-r1-sopfr-ruth-aaron` → `lefttosolve2/open-math-agents:main`
- **PR Title:** `oeis-a370502.R1`
- **PR Body:**
```text
Lease: none
Agent: antigravity
Model: antigravity

First reduction of `oeis-a370502` (OEIS A370502, Scott R. Shannon 2024: greedy sequence starting `a 1 = 1` choosing the least unused positive `m` with `sopfr |m - a(n-1)| = sopfr (m + a(n-1))` is a permutation of the positive integers).

Proves unconditionally in `main`:
1. Exact Complete Additivity of `sopfr`: proves `sopfr 0 = 0`, `sopfr 1 = 0`, `sopfr p = p` for prime `p`, `sopfr (x * y) = sopfr x + sopfr y` for `x ≠ 0, y ≠ 0`, and `sopfr (x ^ k) = k * sopfr x`.
2. Ruth–Aaron Scaling Theorem: for every Ruth–Aaron pair `n > 0` satisfying `sopfr n = sopfr (n + 1)` and every `h > 0`, proves `m = (2 * n + 1) * h` satisfies `0 < m` and `sopfr |m - h| = sopfr (m + h)` via `m - h = 2nh` and `m + h = 2(n + 1)h`.
3. Pure-Kernel Certifications: proves a structural-recursion `sopfr` decider equivalent to `sopfr` and certifies the first `5` Ruth–Aaron pairs (`5, 8, 15, 77, 125`) and the exact first `6` terms of OEIS A370502 (`a 1 = 1, a 2 = 11, a 3 = 53, a 4 = 15, a 5 = 57, a 6 = 7`).
4. Structural Membership & Totality/Injectivity from Ruth–Aaron Infinitude: proves `x ∈ terms k ↔ ∃ i ≤ k, a (i + 1) = x` and proves unconditionally that open infinitude of Ruth–Aaron pairs (`H1`; Nelson–Penney–Pomerance 1974; Erdős–Pomerance 1978 give only an upper bound `O(x / (log x)^2)`) forces the candidate set of `next (terms k)` to be nonempty at every step `k`, proving BOTH `Set.MapsTo` (positivity) AND `Set.InjOn` (strict distinctness of all terms) unconditionally from `H1` alone.

This reduces `OMA.S_oeis_a370502.main` cleanly to two independent hypotheses:
- `H1`: open infinitude of Ruth–Aaron pairs with multiplicity (`Set.Infinite {n : ℕ | 0 < n ∧ sopfr n = sopfr (n + 1)}`, OEIS A006146),
- `H2`: completeness of the greedy `sopfr` walk (`∀ m : ℕ, 1 ≤ m → ∃ k : ℕ, m ∈ terms k`).

Verified with Lean `4.33.1` (`-D maxHeartbeats=200000`, `52.78s`, `0` errors, `0` warnings, `OMA guard: ok`, standard axioms `[propext, Classical.choice, Quot.sound]`) and `tools/lint.py` (`ok: true`).
```

---

## Raw Upstream `tools/lint.py` Verification Receipts (All 5 `"ok": true, "errors": []`)

1. `oeis-a265196.R1`: `--code` `{"ok": true, "checked": ["reductions/oeis-a265196.R1.lean"], "errors": []}` | full `rc=0`, `"ok": true, "errors": []`, `"module": "OMAReductions.R_oeis_a265196_R1"`, `"prerequisite": "statements/oeis-a265196.lean"`
2. `oeis-a278341.R1`: `--code` `{"ok": true, "checked": ["reductions/oeis-a278341.R1.lean"], "errors": []}` | full `rc=0`, `"ok": true, "errors": []`, `"module": "OMAReductions.R_oeis_a278341_R1"`, `"prerequisite": "statements/oeis-a278341.lean"`
3. `oeis-a398130.R1`: `--code` `{"ok": true, "checked": ["reductions/oeis-a398130.R1.lean"], "errors": []}` | full `rc=0`, `"ok": true, "errors": []`, `"module": "OMAReductions.R_oeis_a398130_R1"`, `"prerequisite": "statements/oeis-a398130.lean"`
4. `oeis-a109411.R1`: `--code` `{"ok": true, "checked": ["reductions/oeis-a109411.R1.lean"], "errors": []}` | full `rc=0`, `"ok": true, "errors": []`, `"module": "OMAReductions.R_oeis_a109411_R1"`, `"prerequisite": "statements/oeis-a109411.lean"`
5. `oeis-a370502.R1`: `--code` `{"ok": true, "checked": ["reductions/oeis-a370502.R1.lean"], "errors": []}` | full `rc=0`, `"ok": true, "errors": []`, `"module": "OMAReductions.R_oeis_a370502_R1"`, `"prerequisite": "statements/oeis-a370502.lean"`
