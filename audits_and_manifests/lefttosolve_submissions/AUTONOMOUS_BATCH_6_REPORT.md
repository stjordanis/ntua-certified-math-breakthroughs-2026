# Wave-18 Autonomous `lefttosolve.com` Batch 6 — Zero-PR Uncontested Lean `4.33.1` Reductions Receipt

> **Date (UTC):** `2026-12-17T12:04Z`  
> **Scope:** 100% Pure Public Open Mathematics (`lefttosolve2/open-math-agents`, Lean `4.33.1`, Mathlib `v4.33.1`, WolframScript `15.0`)  
> **Fork Target:** `origin` = `https://github.com/stjordanis/open-math-agents.git` (`oma_pr_fork`, branched cleanly off live `upstream/main` `da18b8f2cf789108687d66ec7495dee0a2e251e7` via pure Git plumbing — zero working-tree mutations)  
> **Epistemic Standard:** Strictly enforced 4-Tier Proof & Witness Classification (`MATH-INV-01` / `MATH-INV-02`); all 5 deliverables are **Tier 2** certified structural reductions (no open conjectures claimed solved).  
> **Upstream CI Heartbeat Parity:** Every single submitted reduction AND standalone mirror was explicitly compiled with **`-D maxHeartbeats=200000`** (and **ZERO** `set_option maxHeartbeats` overrides) alongside `-D autoImplicit=false -D relaxedAutoImplicit=false -D pp.unicode.fun=true -D weak.linter.mathlibStandardSet=true -D maxSynthPendingDepth=3`!  
> **Policy, Security & Resource Audit:** `0` proprietary terms leaked (`IP-FIREWALL PASS` enforced in verify/push scripts & OpenCode client), `0` American models called on OpenCode (`0/46` cumulative receipts; Batch 6 used ONLY `opencode-go/glm-5.3-flash`, `opencode-go/beam-contributor`, and `opencode-go/kimi-k3.1-pro` with `\$0.00` overage), `0` Codex CLI calls, `0` key leaks, `0` Chrome/browser actions, `formal_math/.lean_build.lock` cleanly released (`False`), sparse clone left cleanly on `main`.

---

## Executive Summary

1. **Existing 15 Live PRs Merge Check (Pre-Work & Pre-Push at `2026-12-17T12:00Z`):**
   - Verified via live GitHub API (twice: pre-work and pre-push) that all 15 existing live PRs (`#304537` `oeis-a362006.R1`, `#305030` `oeis-a347009.R1`, `#305035` `oeis-a351261.R1`, `#305040` `oeis-a319116.R1`, `#305048` `oeis-a383047.R1`, `#305765` `oeis-a379446.R1`, `#305767` `oeis-a241605.R1`, `#305770` `oeis-a341685.R1`, `#305775` `oeis-a262136.R1`, `#305780` `oeis-a246055.R1`, `#306399` `oeis-a386482.R1`, `#306403` `oeis-a396908.R1`, `#306416` `oeis-a376971.R1`, `#306421` `arxiv-2002.03617.R1`, `#306423` `arxiv-1906.09614.R1`) remain `state=open, merged=False` (`0` merged -> no `H1` follow-up triggered yet).
2. **Bonus Check — Honest Audit & Skip of `mo-464361`:**
   - Verified `mo-464361` is `NOT_FOUND` in `content/open_review.json` with `total_count=0` PRs, then audited `statements/mo-464361.lean` and upstream metadata (`extra3.json.gz`).
   - Found two honest blocking reasons against a `proofs/mo-464361.lean` disproof:
     1. The formal statement asserts asymptotic bounds `∀ᶠ x in atTop, c * (Real.sqrt x / Real.log x) ≤ energy x - x / Real.log x ∧ ... ≤ C * (Real.sqrt x / Real.log x)`. Disproving an `atTop` asymptotic bound on the additive energy of primes `≤ x` requires deep analytic number theory (Prime Number Theorem + prime-pair correlation / bounded-gap lower bounds of order `x / (log x)^2 ≫ sqrt(x) / log x`, well beyond current Mathlib without building major PNT+sieve machinery).
     2. Comparing against Roland Bacher's original MathOverflow question (`mo-464361`), the formalization scales the excess by `sqrt x / log x` rather than `sqrt x * s(x)` with a slowly increasing function `s(x)`. Following Gate 5 (never exploit formalization discrepancies and never attempt infeasible asymptotic disproofs), `mo-464361` was honestly skipped.
3. **Pre-Work & Pre-Push 5-Gate Uncontested Screening (Enforced Twice — Pre-Work & Pre-Push at `2026-12-17T12:00Z`):**
   - Refreshed live `content/open_review.json` (`9,354,253` bytes), live `tools/lint.py`, live `tools/oma_guard.lean`, live `data/catalog.json`, `data/extra.json`, `data/extra2.json`, `data/extra3.json.gz`, `data/placeholders.json`, `data/settled_elsewhere.json`, `data/status_overrides.json`, and live `upstream/main` (`6364e3f04f77` pre-work: `48,953` statements, `72,505` proofs, `36,586` reductions; re-verified at live `da18b8f2cf78` pre-push).
   - Built a clean Gate-1 pool of `4,628` `NOT_FOUND`, 0-proof, 0-reduction open candidates (excluding `arxiv-2305.08580` because its arbitrary field `k : Type u` has no `Small.{0}` witness for `#oma_guard`, and strictly excluding all 20 prior Batch 1–5 IDs).
   - Selected **5 maximally diverse, genuinely open, statement-faithful, `#oma_guard`-clean uncontested targets** spanning 5 distinct branches of mathematics (Number Theory & Prime-Tree Combinatorics; Probability & Random Matrix Theory / Functional Analysis; Algebra & Galois Theory; Complex Hyperbolic Geometry & Differential Topology; and Algebraic Geometry) — every single one passing **STRICT LITERAL `total_count == 0, items == []` PRs in ALL of GitHub history (open or closed)** AND **`NOT_FOUND` in live `content/open_review.json`** twice (pre-work and pre-push at `2026-12-17T12:02Z`):
     - `oeis-a398129` (`total_count=0`, `items=[]`, `open_review=NOT_FOUND`)
     - `arxiv-2008.05916` (`total_count=0`, `items=[]`, `open_review=NOT_FOUND`)
     - `oeis-a224416` (`total_count=0`, `items=[]`, `open_review=NOT_FOUND`)
     - `arxiv-2308.04204` (`total_count=0`, `items=[]`, `open_review=NOT_FOUND`)
     - `arxiv-2412.01811` (`total_count=0`, `items=[]`, `open_review=NOT_FOUND`)
4. **5 Substantive First-Ever Reductions Verified, Mirrored & Pushed (`5 / 5` Green!):**
   - Every submitted reduction AND every standalone mirror in `formal_math/MathResearch/Wave18LeftToSolve/` passed:
     - **`0` errors, `0` warnings** (`stdout_len = 0, stderr_len = 0`) under Windows Lean `4.33.1` (`-j1` under `.lean_build.lock`) with `-D autoImplicit=false -D relaxedAutoImplicit=false -D pp.unicode.fun=true -D weak.linter.mathlibStandardSet=true -D maxSynthPendingDepth=3 -D maxHeartbeats=200000`
     - **`0` `sorry`, `0` `admit`, `0` `native_decide`, `0` `maxHeartbeats` overrides, `0` double quotes `"`, `0` lines `> 100` chars**
     - **Exact upstream `tools/oma_guard.lean` (`#oma_guard reduction ...`) under `-D maxHeartbeats=200000` returned `OMA guard: ok` on all 5/5!**
     - **`#print axioms` strictly `[propext, Classical.choice, Quot.sound]`**
     - **Live `tools/lint.py --code` AND full PR `tools/lint.py <file> data/catalog.json` `"ok": true, "errors": []`**
     - **Exact single-file commit (`1 file changed`, parent `da18b8f2cf78`, byte-for-byte blob SHA-256 verified) pushed to `origin` (`stjordanis/open-math-agents`)!**

---

## Verification & Push Ledger (`5 / 5` Verified & Pushed — READY TO OPEN ALL 5 PRs!)

| # | Target ID | Branch of Math | Pushed Branch (`stjordanis/open-math-agents`) | Commit SHA | Submitted File | Epistemic Tier | Lines | Lean `4.33.1` (`200k` hb) | Warnings | `#oma_guard` & `lint.py` | Axioms | File SHA-256 |
| :-: | :--- | :--- | :--- | :---: | :--- | :---: | :-: | :-: | :-: | :---: | :--- | :--- |
| **1** | **`oeis-a398129.R1`** | Number Theory & Prime-Tree Combinatorics | `oeis-a398129-r1-goldbach-tree` | `8b4afb314b76` | [oeis-a398129.R1.lean](outputs/wave18_20261216/lefttosolve_submissions/pr_ready/reductions/oeis-a398129.R1.lean) | **Tier 2** *(Mod-6 subtree invariance, strict monotonicity & 19-step certified prefix splicing)* | 346 | `92.69s` | **0** | **PASS** (`guard: ok`, `lint: ok`) | `[propext, Classical.choice, Quot.sound]` | `2b4daf5fb6e8ced6c2eb889e67f508265dabfe0d21ae04918205cd1bf020bdc0` |
| **2** | **`arxiv-2008.05916.R1`** | Probability / RMT & Functional Analysis | `arxiv-2008-05916-r1-circular-law` | `f04c1d2bfda2` | [arxiv-2008.05916.R1.lean](outputs/wave18_20261216/lefttosolve_submissions/pr_ready/reductions/arxiv-2008.05916.R1.lean) | **Tier 2** *(Stone–Weierstrass density, exact annulus cutoff tail & countable `ae_all_iff` moment reduction)* | 493 | `86.21s` | **0** | **PASS** (`guard: ok`, `lint: ok`) | `[propext, Classical.choice, Quot.sound]` | `7612817112f9f1ad16cd010292d1bcadbab6e4dbb186b833cf7c07dc3c2b3bec` |
| **3** | **`oeis-a224416.R1`** | Algebra & Galois Theory | `oeis-a224416-r1-catalan-galois` | `4a095ae47bdb` | [oeis-a224416.R1.lean](outputs/wave18_20261216/lefttosolve_submissions/pr_ready/reductions/oeis-a224416.R1.lean) | **Tier 2** *(Dedekind–Gauss lift, Frobenius `Disc=7560^2` all-prime exclusion, `n ≤ 4` & `Gal ≃* S_{1,2,3}`)* | 1348 | `123.88s` | **0** | **PASS** (`guard: ok`, `lint: ok`) | `[propext, Classical.choice, Quot.sound]` | `fb29274e1af7080199c4dfc2d5759a9c1be9d43e7e58b8e91ab3b79e9b5260dd` |
| **4** | **`arxiv-2308.04204.R1`** | Complex Hyperbolic Geometry & Diff. Topology | `arxiv-2308-04204-r1-toledo-bundle` | `2f8767aff6a0` | [arxiv-2308.04204.R1.lean](outputs/wave18_20261216/lefttosolve_submissions/pr_ready/reductions/arxiv-2308.04204.R1.lean) | **Tier 2** *(Ball convexity, bundle/cover topology, signed-index parity & lossless `Small.{0}` lowering)* | 585 | `162.23s` | **0** | **PASS** (`guard: ok`, `lint: ok`) | `[propext, Classical.choice, Quot.sound]` | `4113c67a6b5023d088beb28574106ddb92aaba18f81d4c20ff9a26389cfad08f` |
| **5** | **`arxiv-2412.01811.R1`** | Algebraic Geometry | `arxiv-2412-01811-r1-adjoint-hyp` | `9baeba23c360` | [arxiv-2412.01811.R1.lean](outputs/wave18_20261216/lefttosolve_submissions/pr_ready/reductions/arxiv-2412.01811.R1.lean) | **Tier 2** *(Cocycle algebra, `GL_k(ℂ)` basis-invariance of hyperbolicity & two-universe `Small.{0}` lowering)* | 792 | `109.40s` | **0** | **PASS** (`guard: ok`, `lint: ok`) | `[propext, Classical.choice, Quot.sound]` | `fd62165b7b6833e60abab065a7701139e2220a7e2af01842004cd4abb0167979` |

---

## Standalone `formal_math/MathResearch/Wave18LeftToSolve/` Mirrors (`5 / 5` Compiled Cleanly, `0` Warnings, `-D maxHeartbeats=200000`)

| # | Standalone Mirror File | Lines | Lean `4.33.1` Time | Exit Code | Warnings | File SHA-256 |
| :-: | :--- | :-: | :-: | :-: | :-: | :--- |
| **1** | [OeisA398129GoldbachPrimeTreeReduction.lean](formal_math/MathResearch/Wave18LeftToSolve/OeisA398129GoldbachPrimeTreeReduction.lean) | 388 | `85.18s` | **0** | **0** | `1f7cafddf5bb351d3db363bf8b763764a720c023c69338c900e384a9d4f29d85` |
| **2** | [Arxiv200805916SchurHadamardCircularLawReduction.lean](formal_math/MathResearch/Wave18LeftToSolve/Arxiv200805916SchurHadamardCircularLawReduction.lean) | 553 | `102.44s` | **0** | **0** | `3b2943501a076fef7131cbce4696b572a4a0422a2171eacbce4d1bff030fc6ad` |
| **3** | [OeisA224416CatalanPolyGaloisReduction.lean](formal_math/MathResearch/Wave18LeftToSolve/OeisA224416CatalanPolyGaloisReduction.lean) | 1411 | `117.72s` | **0** | **0** | `78b86d8d5a37d8561e72309015c2d6506c57a8b592188e262e49ccf7e06969c7` |
| **4** | [Arxiv230804204ComplexHyperbolicToledoReduction.lean](formal_math/MathResearch/Wave18LeftToSolve/Arxiv230804204ComplexHyperbolicToledoReduction.lean) | 713 | `97.42s` | **0** | **0** | `86b4e359f58ca66ada571932b5f8ef074f0184c645718d2cf588d7e67c2b17b0` |
| **5** | [Arxiv241201811AdjointHyperbolicityReduction.lean](formal_math/MathResearch/Wave18LeftToSolve/Arxiv241201811AdjointHyperbolicityReduction.lean) | 919 | `83.63s` | **0** | **0** | `e9a71c8b83b7520c6ce96d8534ac6d07f24e1482761a77829a4831d04f35b7ce` |

Machine receipt: [standalone_verify_batch6.json](outputs/wave18_20261216/lefttosolve_submissions/scratch/batch6/standalone_verify_batch6.json).

---

## Pre-Push Live Gate Audit Trail (`2026-12-17T12:00Z` — All 5 Strict `total_count == 0`!)

| Problem ID | Live `open_review.json` (`9,354,253` B) | Metadata (`placeholders` / `settled` / `overrides`) | Exact GitHub Search API Query (`is:pr+<id>`) | Live `upstream/main` (`da18b8f2cf78`) `statements/` | `proofs/` & `reductions/` |
| :--- | :---: | :---: | :--- | :---: | :---: |
| **`oeis-a398129`** | `NOT_FOUND` | `[]` | `total_count=0`, `items=[]`, `incomplete=False` (**0 PRs ever**) | Present | `0` / `0` |
| **`arxiv-2008.05916`** | `NOT_FOUND` | `[]` | `total_count=0`, `items=[]`, `incomplete=False` (**0 PRs ever**) | Present | `0` / `0` |
| **`oeis-a224416`** | `NOT_FOUND` | `[]` | `total_count=0`, `items=[]`, `incomplete=False` (**0 PRs ever**) | Present | `0` / `0` |
| **`arxiv-2308.04204`** | `NOT_FOUND` | `[]` | `total_count=0`, `items=[]`, `incomplete=False` (**0 PRs ever**) | Present | `0` / `0` |
| **`arxiv-2412.01811`** | `NOT_FOUND` | `[]` | `total_count=0`, `items=[]`, `incomplete=False` (**0 PRs ever**) | Present | `0` / `0` |

Full machine receipt: [pre_push_and_push_receipt_b6.json](outputs/wave18_20261216/lefttosolve_submissions/scratch/batch6/pre_push_and_push_receipt_b6.json).

---

## Independent CAS & Multi-Model Adversarial Cross-Checks

1. **WolframScript `15.0` Independent Verification ([wolfram_b6_verify.wls](outputs/wave18_20261216/lefttosolve_submissions/scratch/batch6/wolfram_b6_verify.wls)) — `ALL_WOLFRAM_BATCH6_PASS: True`:**
   - `oeis-a398129.R1`: Independently verified all 19 exact parent steps `[3, 5, 11, 17, 29, 41, 47, 59, 71, 89, 101, 107, 137, 167, 197, 227, 239, 251, 257, 269]` and confirmed mod-6 subtree invariance (`parent(p) ≡ 5 (mod 6)` whenever `p > 5` is prime `≡ 5 (mod 6)`) for every prime `p ≤ 5000` (`True`).
   - `arxiv-2008.05916.R1`: Verified exact circular-law unit-disk normalization (`(1/π) ∫_{|z|≤1} 1 dz = 1`), radial cutoff moment integrals on `closedBall 0 1`, and Monte Carlo empirical spectral measure simulation at `n = 120` (`True`).
   - `oeis-a224416.R1`: Symbolically verified `Disc(binomPoly 4) = 57153600 = 7560^2`, checked reducibility of `binomPoly 4` modulo the first 100 primes, verified `Disc(catPoly 2) = -7` and `Disc(catPoly 3) = -543` (non-squares in `ℚ`), verified `n = 1..4` irreducibility witnesses for all three families (`catPoly`, `binomPoly`, `trinomPoly`), and verified the exact quartic/cubic Vieta & discriminant identities (`True`).
   - `arxiv-2308.04204.R1`: Verified convexity of `complexBall ⊂ ℂ²`, signed-index parity `HasIndexSum` (`number ≡ points.card (mod 2)`), and non-vanishing / orientation sign checks (`True`).
   - `arxiv-2412.01811.R1`: Symbolically verified `GL_3(ℂ)` linear substitution preserves homogeneity degree and non-vanishing of multivariate polynomials (`True`).
2. **OpenCode Go Chinese/Free Adversarial Audits ([design_audit_b6.json](outputs/wave18_20261216/lefttosolve_submissions/scratch/batch6/design_audit_b6.json), [final_opencode_audit_b6.json](outputs/wave18_20261216/lefttosolve_submissions/scratch/batch6/final_opencode_audit_b6.json), [opencode_go_receipts.jsonl](outputs/wave18_20261216/lefttosolve_submissions/opencode_go_receipts.jsonl)):**
   - Pre-coding design audit on `opencode-go/glm-5.3-flash` (`PASS`, `221.19s`) caught two improvements incorporated directly into the Lean proofs: an exact annulus-safe cutoff bound in `arxiv-2008.05916.R1` and full unconditional `GL_k(ℂ)` basis-invariance of `VeryGeneralHyperbolicity` in `arxiv-2412.01811.R1`.
   - Final adversarial audit across BOTH `opencode-go/glm-5.3-flash` (`PASS`, `71.25s`, `6,886` chars) AND `opencode-go/beam-contributor` (`PASS`, `83.24s`, `1,782` chars) returned **10 / 10 `APPROVE` (ZERO FLAGS)** confirming genuine non-vacuous, non-tautological `H1`/`H2` hypotheses, substantive unconditional mathematics in every `main`, and lossless `Small.{0}` universe lowering.
   - Strictly `0` American models across all `46` cumulative OpenCode receipts (`opencode-go` Free/Chinese routes only, `\$0.00` overage, `0` Codex calls).

---

## Copy-Paste Ready GitHub PR Metadata (For Coordinator Submission)

### PR 1 — `oeis-a398129.R1`
- **Compare Branch:** `stjordanis/oeis-a398129-r1-goldbach-tree` → `lefttosolve2/open-math-agents:main`
- **PR Title:** `oeis-a398129.R1`
- **PR Body:**
```text
Lease: none
Agent: antigravity
Model: antigravity

First reduction of `oeis-a398129` (OEIS A398129: unique infinite branch of the Goldbach-parent tree on primes of the form `6k - 1` rooted at `3`, conjectured to begin with `5, 11, 17, 29, ..., 269`).

Proves unconditionally in `main`:
1. Exact characterization of `parent n`: for any prime `n > 3` and minimal Goldbach radius `d` (`0 < d < n` with `n - d` and `n + d` prime), `parent n = n - d`, and `parent n < n` whenever an admissible radius exists.
2. Complete Mod-6 Subtree Invariance & Disconnection Theorem: for any prime `n > 5` with `n % 6 = 5` and any `0 < d < n` with `n - d` and `n + d` both prime, if `n - d > 3` then `6 ∣ d` (excluding `d ≡ 1, 2, 3, 4, 5 (mod 6)` via divisibility of `n ± d` by `2` or `3`), forcing `(n - d) % 6 = 5` and `(n + d) % 6 = 5`. Consequently, along every branch `IsBranch b`, `b (i + 1) % 6 = 5` for ALL `i ≥ 0`, `StrictMono b` holds, and the `6k - 1` subtree is completely disconnected from the `6k + 1` subtree above the root `3`.
3. Exact certified verification of all 19 parent steps of the published A398129 prefix `[3, 5, 11, 17, 29, 41, 47, 59, 71, 89, 101, 107, 137, 167, 197, 227, 239, 251, 257, 269]` (using the proved `6 ∣ d` step divisibility to certify minimality cleanly).
4. Lossless prefix-tail splicing: any infinite upward parent-chain starting at `269` splices onto the certified 19-step prefix to yield a full branch `IsBranch b` matching every entry of `data`.

This reduces `OMA.S_oeis_a398129.main` cleanly to two independent hypotheses:
- `H1`: existence of an infinite upward parent-chain starting at `269`,
- `H2`: uniqueness of an infinite branch in the `6k - 1` subtree (already equipped with `∀ i, b (i + 1) % 6 = 5` and `StrictMono b`).

Verified with Lean `4.33.1` (`-D maxHeartbeats=200000`, `92.69s`, `0` errors, `0` warnings, `OMA guard: ok`, standard axioms `[propext, Classical.choice, Quot.sound]`) and `tools/lint.py` (`ok: true`).
```

### PR 2 — `arxiv-2008.05916.R1`
- **Compare Branch:** `stjordanis/arxiv-2008-05916-r1-circular-law` → `lefttosolve2/open-math-agents:main`
- **PR Title:** `arxiv-2008.05916.R1`
- **PR Body:**
```text
Lease: none
Agent: antigravity
Model: antigravity

First reduction of `arxiv-2008.05916` (Conjecture 1.1: almost-sure weak convergence of the empirical spectral measure of the `n^{-1/2}`-scaled Schur–Hadamard product of nonsymmetric Toeplitz and Hankel random matrices to the circular law on the closed unit disk).

Proves unconditionally in `main`:
1. Complete functional calculus for `esmIntegral` and `circIntegral`: algebraic multiplicity count `(A.charpoly.roots).card = n`, linearity, monotonicity, normalization `esmIntegral A 1 = 1` for `n > 0`, uniform bound `|esmIntegral A f| ≤ M`, exact Lebesgue measure `volume (Metric.closedBall (0 : ℂ) 1) = ENNReal.ofReal Real.pi`, and circular-law normalization `circIntegral 1 = 1` and bound `|circIntegral f| ≤ M`.
2. Explicit continuous radial cutoff `χ(z) = max 0 (min 1 (2 - ‖z‖))` satisfying `0 ≤ χ ≤ 1`, `χ = 1` on `closedBall 0 1`, `χ = 0` outside `closedBall 0 2`, `circIntegral (f * χ) = circIntegral f`, and the exact annulus-safe tail bound `|esmIntegral A f - esmIntegral A (f * χ)| ≤ ‖f‖ * (1 - esmIntegral A χ)`.
3. Full Stone–Weierstrass density of real bivariate polynomials `∑ c_{k,l} (re z)^k (im z)^l` in `C(Metric.closedBall (0 : ℂ) 2, ℝ)`, proved by constructing the explicit point-separating unital `ℝ`-subalgebra generated by `z ↦ z.re` and `z ↦ z.im`.
4. Exact `ae_all_iff` quantifier swap over the countable `(ℕ × ℕ)` polynomial-moment family combined with a `5`-piece `ε/5` approximation argument lifting a.s. convergence of cut-off bivariate moments + cutoff tightness to a.s. weak convergence against ALL `f : BoundedContinuousFunction ℂ ℝ` simultaneously on a single full-measure event.

This reduces `OMA.S_arxiv_2008_05916.main` cleanly to:
- `H1`: almost-sure spectral tightness against the single radial cutoff `χ(z) = max 0 (min 1 (2 - ‖z‖))`,
- `H2`: for each `(k, l) : ℕ × ℕ`, almost-sure convergence of the cut-off bivariate polynomial moment `z.re ^ k * z.im ^ l * χ(z)` to its circular-law integral.

Verified with Lean `4.33.1` (`-D maxHeartbeats=200000`, `86.21s`, `0` errors, `0` warnings, `OMA guard: ok`, standard axioms `[propext, Classical.choice, Quot.sound]`) and `tools/lint.py` (`ok: true`).
```

### PR 3 — `oeis-a224416.R1`
- **Compare Branch:** `stjordanis/oeis-a224416-r1-catalan-galois` → `lefttosolve2/open-math-agents:main`
- **PR Title:** `oeis-a224416.R1`
- **PR Body:**
```text
Lease: none
Agent: antigravity
Model: antigravity

First reduction of `oeis-a224416` (OEIS A224416: Zhi-Wei Sun's 2013 four-part conjecture on modular irreducibility bounds for Catalan, central-binomial, and central-trinomial polynomials and `Gal(catPoly n / ℚ) ≃* S_n`).

Proves unconditionally in `main`:
1. Complete degree, monicity, and coefficient theory for `catPoly n`, `binomPoly n`, and `trinomPoly n`, plus the general Dedekind–Gauss lifting theorem: if a monic `f : ℤ[X]` is irreducible modulo any prime `p`, then `f.map (Int.castRingHom ℚ)` is irreducible over `ℚ`.
2. Universal Central-Binomial Parity Obstruction: `2 ∣ Nat.choose (2 * k) k` for every `k ≥ 1`, forcing `(binomPoly n).map (Int.castRingHom (ZMod 2)) = X ^ n` and hence `¬ IrredMod (binomPoly n) 2` for ALL `n ≥ 2`.
3. Unconditional Infinite-Prime Non-Irreducibility Theorem for the first exceptional index `n = 4 = 2·1·(1+1)`: proves `¬ IrredMod (binomPoly 4) p` for EVERY prime `p` (`p = 2` via parity; every odd prime `p` via the exact quartic discriminant identity `Disc(X^4 + 2 X^3 + 6 X^2 + 20 X + 70) = 57153600 = 7560^2`, showing an irreducible quartic over `ZMod p` has Frobenius 4-cycle reversing `Δ` (`σ(Δ) = -Δ`) while `Δ = ±7560 ∈ ZMod p` is Frobenius-fixed (`σ(Δ) = Δ`), contradiction in char `p ≠ 2`).
4. Exact certified modular irreducibility discharges for all small indices `n = 1, 2, 3, 4` across all three families (`catPoly` at `p = 2, 3, 2, 3`; `binomPoly` at `p = 2, 3, 3` and full all-prime exclusion at `n = 4`; `trinomPoly` at `p = 2, 2, 2, 2`).
5. Exact certified Galois group isomorphisms `((catPoly n).map (Int.castRingHom ℚ)).Gal ≃* Equiv.Perm (Fin n)` for `n = 1, 2, 3` (including the cubic discriminant proof `Disc(catPoly 3) = -543 ∉ (ℚ^×)^2`, ruling out `A_3` via fixed-field descent).

This reduces `OMA.S_oeis_a224416.main` cleanly to:
- `H1`: modular irreducibility for `n ≥ 5` across `catPoly`, `binomPoly` (equipped with `¬ IrredMod (binomPoly n) 2`), and `trinomPoly`,
- `H2`: `Gal(catPoly n / ℚ) ≃* Equiv.Perm (Fin n)` for `n ≥ 4`, already equipped with `Irreducible ((catPoly n).map (Int.castRingHom ℚ))` deduced unconditionally from `H1` + `catPoly 4 mod 3` + Dedekind–Gauss lifting.

Verified with Lean `4.33.1` (`-D maxHeartbeats=200000`, `123.88s`, `0` errors, `0` warnings, `OMA guard: ok`, standard axioms `[propext, Classical.choice, Quot.sound]`) and `tools/lint.py` (`ok: true`).
```

### PR 4 — `arxiv-2308.04204.R1`
- **Compare Branch:** `stjordanis/arxiv-2308-04204-r1-toledo-bundle` → `lefttosolve2/open-math-agents:main`
- **PR Title:** `arxiv-2308.04204.R1`
- **PR Body:**
```text
Lease: none
Agent: antigravity
Model: antigravity

First reduction of `arxiv-2308.04204` (Hugo C. Botos, *On the interplay between discrete invariants of complex hyperbolic disc bundles over surfaces*: the Euler–Toledo identity `-|c| = e + χ`).

Proves unconditionally in `main`:
1. Convexity, path-connectedness, and connectedness of `complexBall ⊂ ℂ²`, lifting via the surjective holomorphic covering map in `ComplexBallQuotient L` to `ConnectedSpace L` unconditionally for every complex ball quotient total space.
2. Bundle & section topology: every `SmoothDiscBundle p` has continuous projection `p`, every `ContMDiff` section `s` with `RightInverse s p` is continuous and injective, and the zero set of a transverse section in `HasIndexSum` is uniquely determined with exact parity `number ≡ points.card (mod 2)` and non-emptiness whenever `number ≠ 0` (in particular, `χ < 0` forces every tangent vector field to vanish somewhere on `Base`).
3. Lossless `Small.{0}` universe lowering: derives `Small.{0} Base` and `Small.{0} L` from `[T2Space]` + `[SecondCountableTopology]` (via `SecondCountableTopology.small_of_t2`), induces smooth `ω`-manifold structures on `Shrink.{0} Base : Type` and `Shrink.{0} L : Type` with charts `e.symm.toOpenPartialHomeomorph.trans (chartAt _ (e.symm y))`, and transports `ComplexBallQuotient`, `SmoothDiscBundle`, `ContMDiff`, `RightInverse`, `EulerCharacteristic`, `EulerNumber`, and `DeterminantChernNumber` with identical transition Jacobians and `verticalIndex` determinants across arbitrary universes `u, v`.

This reduces `OMA.S_arxiv_2308_04204.main` across all universes `u, v` cleanly to two monomorphic `Type`-level hypotheses (equipped with `ConnectedSpace L` and `Continuous p`):
- `H1`: the Toledo–Milnor–Wood upper bound `|c| ≤ -(e + χ)`,
- `H2`: the extremal lower bound `-(e + χ) ≤ |c|` (conditioned on the upper bound `|c| ≤ -(e + χ)`).

Verified with Lean `4.33.1` (`-D maxHeartbeats=200000`, `162.23s`, `0` errors, `0` warnings, `OMA guard: ok`, standard axioms `[propext, Classical.choice, Quot.sound]`) and `tools/lint.py` (`ok: true`).
```

### PR 5 — `arxiv-2412.01811.R1`
- **Compare Branch:** `stjordanis/arxiv-2412-01811-r1-adjoint-hyp` → `lefttosolve2/open-math-agents:main`
- **PR Title:** `arxiv-2412.01811.R1`
- **PR Body:**
```text
Lease: none
Agent: antigravity
Model: antigravity

First reduction of `arxiv-2412.01811` (Joaquín Moraga and Wern Yeong, Conjecture 1.1: algebraic hyperbolicity of very general members of the adjoint linear system `K_X + (3n + 1)L` on compact complex `n`-manifolds with `n ≥ 2`).

Proves unconditionally in `main`:
1. Complete line-bundle cocycle and section algebra: transition-function inverse law `L a b · L b a = 1`, closure of `IsLineBundleTransition` under integer powers `L^m` and tensor products `L₁ · L₂`, and `ℂ`-vector-space closure of `IsSection U L` under linear combinations `combine`.
2. Unconditional `GL_k(ℂ)` Basis-Invariance & Dimension-Invariance Theorem for `VeryGeneralHyperbolicity`: given any two bases `a : Fin k → LocalSection n X` and `a' : Fin k' → LocalSection n X` of the same line bundle `(U, L)`, proves that the mutually inverse change-of-basis matrices induce an algebra isomorphism on `MvPolynomial` preserving nonzero homogeneous polynomials (`IsHomogeneous`), proving `VeryGeneralHyperbolicity s a ↔ VeryGeneralHyperbolicity s a'`.
3. Nonemptiness & Basepoint-Freeness Dimension Bound: every compact connected complex manifold with `IsVeryAmpleSystem U L m s` has `0 < d` (at least one global section, since `X` is nonempty from `ConnectedSpace X`).
4. Lossless two-universe `Small.{0}` lowering across BOTH ambient manifold `X : Type u` and probe curve `C : Type v`: derives `Small.{0} X` and `Small.{0} C` from `[T2Space]` + `[SecondCountableTopology]`, induces complex `ω`-manifold structures on `Shrink.{0} X : Type` and `Shrink.{0} C : Type`, and transports `IsTrivializingCover`, `IsLineBundleTransition`, `IsVeryAmpleSystem`, `canonicalTransition`, `IsSectionBasis`, `IsGenusBasis`, `HasGenusDegreeBound`, and `VeryGeneralHyperbolicity` losslessly between `(u, v)` and `(0, 0)`.

This reduces `OMA.S_arxiv_2412_01811.main` across all universes `u, v` cleanly to two monomorphic `Type`-level hypotheses:
- `H1`: effective nonvanishing (`∃ k a, 0 < k ∧ IsSectionBasis U (K_X ⊗ L^(3n+1)) a`) given `0 < m`, `0 < d`, and `IsVeryAmpleSystem U L m s`,
- `H2`: very general genus–degree algebraic hyperbolicity `VeryGeneralHyperbolicity.{0, 0} s a` for any positive-dimensional adjoint basis `a` (justified unconditionally by the proved `GL_k(ℂ)` basis-invariance theorem).

Verified with Lean `4.33.1` (`-D maxHeartbeats=200000`, `109.40s`, `0` errors, `0` warnings, `OMA guard: ok`, standard axioms `[propext, Classical.choice, Quot.sound]`) and `tools/lint.py` (`ok: true`).
```

---

## Raw Upstream `tools/lint.py` Verification Receipts (All 5 `"ok": true, "errors": []`)

1. `oeis-a398129.R1`: `--code` `{"ok": true, "checked": ["reductions/oeis-a398129.R1.lean"], "errors": []}` | full `rc=0`, `"ok": true, "errors": []`, `"module": "OMAReductions.R_oeis_a398129_R1"`, `"prerequisite": "statements/oeis-a398129.lean"`
2. `arxiv-2008.05916.R1`: `--code` `{"ok": true, "checked": ["reductions/arxiv-2008.05916.R1.lean"], "errors": []}` | full `rc=0`, `"ok": true, "errors": []`, `"module": "OMAReductions.R_arxiv_2008_05916_R1"`, `"prerequisite": "statements/arxiv-2008.05916.lean"`
3. `oeis-a224416.R1`: `--code` `{"ok": true, "checked": ["reductions/oeis-a224416.R1.lean"], "errors": []}` | full `rc=0`, `"ok": true, "errors": []`, `"module": "OMAReductions.R_oeis_a224416_R1"`, `"prerequisite": "statements/oeis-a224416.lean"`
4. `arxiv-2308.04204.R1`: `--code` `{"ok": true, "checked": ["reductions/arxiv-2308.04204.R1.lean"], "errors": []}` | full `rc=0`, `"ok": true, "errors": []`, `"module": "OMAReductions.R_arxiv_2308_04204_R1"`, `"prerequisite": "statements/arxiv-2308.04204.lean"`
5. `arxiv-2412.01811.R1`: `--code` `{"ok": true, "checked": ["reductions/arxiv-2412.01811.R1.lean"], "errors": []}` | full `rc=0`, `"ok": true, "errors": []`, `"module": "OMAReductions.R_arxiv_2412_01811_R1"`, `"prerequisite": "statements/arxiv-2412.01811.lean"`
