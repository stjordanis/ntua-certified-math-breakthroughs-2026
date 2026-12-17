# Wave-18 Autonomous `lefttosolve.com` Batch 8 — Zero-PR Uncontested Lean `4.33.1` Reductions Receipt

> **Date (UTC):** `2026-12-17T16:20Z`  
> **Scope:** 100% Pure Public Open Mathematics (`lefttosolve2/open-math-agents`, Lean `4.33.1`, Mathlib `v4.33.1`, WolframScript `15.0`)  
> **Fork Target:** `origin` = `https://github.com/stjordanis/open-math-agents.git` (`oma_pr_fork`, branched cleanly off live `upstream/main` `addece697259b3af9c5e5dedddccae40dcbbc262` via pure Git plumbing — zero working-tree mutations)  
> **Epistemic Standard:** Strictly enforced 4-Tier Proof & Witness Classification (`MATH-INV-01` / `MATH-INV-02`); all 5 deliverables are **Tier 2** certified structural reductions (no open conjectures claimed solved).  
> **Upstream CI Heartbeat Parity:** Every single submitted reduction AND standalone mirror was explicitly compiled with **`-D maxHeartbeats=200000`** (and **ZERO** `set_option maxHeartbeats` overrides) alongside `-D autoImplicit=false -D relaxedAutoImplicit=false -D pp.unicode.fun=true -D weak.linter.mathlibStandardSet=true -D maxSynthPendingDepth=3`!  
> **Policy, Security & Resource Audit:** `0` proprietary terms leaked (`IP-FIREWALL PASS` enforced in verify/push scripts & OpenCode client), `0` American models called on OpenCode (`0/54` cumulative receipts; Batch 8 used ONLY `opencode-go/glm-5.3-flash`, `opencode-go/beam-contributor`, and `opencode-go/kimi-k3.1-pro` with `\$0.00` overage), `0` Codex CLI calls, `0` key leaks, `0` Chrome/browser actions, `formal_math/.lean_build.lock` cleanly released (`False`), sparse clone left cleanly on `main`.

---

## Executive Summary

1. **Existing 30 Live PRs Merge Check (Pre-Work at `2026-12-17T14:17Z` & Pre-Push at `2026-12-17T16:15Z`):**
   - Verified via live GitHub API (twice: pre-work and pre-push) that all **30** existing live PRs (`#304537` `oeis-a362006.R1`, `#305030` `oeis-a347009.R1`, `#305035` `oeis-a351261.R1`, `#305040` `oeis-a319116.R1`, `#305048` `oeis-a383047.R1`, `#305765` `oeis-a379446.R1`, `#305767` `oeis-a241605.R1`, `#305770` `oeis-a341685.R1`, `#305775` `oeis-a262136.R1`, `#305780` `oeis-a246055.R1`, `#306399` `oeis-a386482.R1`, `#306403` `oeis-a396908.R1`, `#306416` `oeis-a376971.R1`, `#306421` `arxiv-2002.03617.R1`, `#306423` `arxiv-1906.09614.R1`, `#306835` `oeis-a371473.R1`, `#306841` `arxiv-1805.09362.R1`, `#306846` `oeis-a286657.R1`, `#306850` `arxiv-2007.00438.R1`, `#306856` `arxiv-2103.05659.R1`, `#307418` `oeis-a398129.R1`, `#307423` `arxiv-2008.05916.R1`, `#307430` `oeis-a224416.R1`, `#307437` `arxiv-2308.04204.R1`, `#307444` `arxiv-2412.01811.R1`, `#307739` `oeis-a396889.R1`, `#307742` `oeis-a394416.R1`, `#307743` `oeis-a143106.R1`, `#307746` `arxiv-2606.03176.R1`, `#307747` `arxiv-1901.09443.R1`) remain `state=open, merged=False` (`0` merged -> queued `oeis-a362006.R1.H1` not yet triggered).
2. **Pre-Work & Pre-Push 5-Gate Uncontested Screening (Enforced Twice — Pre-Work & Pre-Push at `2026-12-17T16:15Z`):**
   - Refreshed live `content/open_review.json` (`9,354,253` bytes), live `tools/lint.py`, live `tools/oma_guard.lean`, live `data/catalog.json`, `data/extra.json`, `data/extra2.json`, `data/extra3.json.gz`, `data/placeholders.json`, `data/settled_elsewhere.json`, `data/status_overrides.json`, and live `upstream/main` (`35edbf450e52` pre-work: `48,977` statements, `72,656` proofs, `36,730` reductions; re-verified at live `addece697259` pre-push).
   - Built a clean Gate-1 pool of `4,500` `NOT_FOUND`, 0-proof, 0-reduction open candidates (strictly excluding all 30 prior Batch 1–7 IDs plus previously skipped `mo-464361` and `arxiv-2305.08580`, and excluding polymorphic statements lacking lossless `Type`-level lowering).
   - Selected **5 maximally diverse, genuinely open, statement-faithful, `#oma_guard`-clean uncontested targets** spanning 5 distinct domains of mathematics (Probability, Harmonic Analysis & Random Waves; 4-Manifold Differential & Geometric Topology; Algebraic Number Theory & Diophantine Equations; Discrete Geometry & 3D Combinatorial Group Actions; and Combinatorial Digit Theory & Exponential Powers) — every single one passing **STRICT LITERAL `total_count == 0, items == []` PRs in ALL of GitHub history (open or closed)** AND **`NOT_FOUND` in live `content/open_review.json`** twice (pre-work and pre-push at `2026-12-17T16:17Z`):
     - `arxiv-2512.17524` (`total_count=0`, `items=[]`, `open_review=NOT_FOUND`)
     - `arxiv-2507.16984` (`total_count=0`, `items=[]`, `open_review=NOT_FOUND`)
     - `oeis-a396869` (`total_count=0`, `items=[]`, `open_review=NOT_FOUND`)
     - `oeis-a377335` (`total_count=0`, `items=[]`, `open_review=NOT_FOUND`)
     - `oeis-a393217` (`total_count=0`, `items=[]`, `open_review=NOT_FOUND`)
3. **5 Substantive First-Ever Reductions Verified, Mirrored & Pushed (`5 / 5` Green!):**
   - Every submitted reduction AND every standalone mirror in `formal_math/MathResearch/Wave18LeftToSolve/` passed:
     - **`0` errors, `0` warnings** (`stdout_len = 0, stderr_len = 0`) under Windows Lean `4.33.1` (`-j1` under `.lean_build.lock`) with `-D autoImplicit=false -D relaxedAutoImplicit=false -D pp.unicode.fun=true -D weak.linter.mathlibStandardSet=true -D maxSynthPendingDepth=3 -D maxHeartbeats=200000`
     - **`0` `sorry`, `0` `admit`, `0` `native_decide`, `0` `maxHeartbeats` overrides, `0` double quotes `"`, `0` lines `> 100` chars**
     - **Exact upstream `tools/oma_guard.lean` (`#oma_guard reduction ...`) under `-D maxHeartbeats=200000` returned `OMA guard: ok` on all 5/5!**
     - **`#print axioms` strictly `[propext, Classical.choice, Quot.sound]`**
     - **Live `tools/lint.py --code` AND full PR `tools/lint.py <file> data/catalog.json` `"ok": true, "errors": []`**
     - **Exact single-file commit (`1 file changed`, parent `addece697259`, byte-for-byte blob SHA-256 verified) pushed to `origin` (`stjordanis/open-math-agents`)!**

---

## Verification & Push Ledger (`5 / 5` Verified & Pushed — READY TO OPEN ALL 5 PRs!)

| # | Target ID | Branch of Math | Pushed Branch (`stjordanis/open-math-agents`) | Commit SHA | Submitted File | Epistemic Tier | Lines | Lean `4.33.1` (`200k` hb) | Warnings | `#oma_guard` & `lint.py` | Axioms | File SHA-256 |
| :-: | :--- | :--- | :--- | :---: | :--- | :---: | :-: | :-: | :-: | :---: | :--- | :--- |
| **1** | **`arxiv-2512.17524.R1`** | Probability, Harmonic Analysis & Random Waves | `arxiv-2512-17524-r1-berry-nodal` | `e8be2031a483` | [arxiv-2512.17524.R1.lean](outputs/wave18_20261216/lefttosolve_submissions/pr_ready/reductions/arxiv-2512.17524.R1.lean) | **Tier 2** *(Bessel `J₀` identities, Berry covariance Euclidean isometry invariance, corner vanishing, lossless `Type u → Type` `SmoothField` measurable pushforward & pullback tightness)* | 522 | `85.26s` | **0** | **PASS** (`guard: ok`, `lint: ok`) | `[propext, Classical.choice, Quot.sound]` | `8335b8b28c7affa89958cc1b66ab8051b5870ddd6d6c603958e8c9f6c6321630` |
| **2** | **`arxiv-2507.16984.R1`** | 4-Manifold Differential & Geometric Topology | `arxiv-2507-16984-r1-4mfd-isotopy` | `c8da64ee9405` | [arxiv-2507.16984.R1.lean](outputs/wave18_20261216/lefttosolve_submissions/pr_ready/reductions/arxiv-2507.16984.R1.lean) | **Tier 2** *(Annular inversion calculus on `E4`, smooth/topological isotopy transport, diffeomorphism conjugation of `BallChart`/`ConnectedSumCharts`, lossless `Small.{0}` `Type u → Type` lowering)* | 663 | `114.39s` | **0** | **PASS** (`guard: ok`, `lint: ok`) | `[propext, Classical.choice, Quot.sound]` | `371dc922649cf6e5feaaa1ffc60c5a4148c0dc3c320e9fb301387be59604395d` |
| **3** | **`oeis-a396869.R1`** | Algebraic Number Theory & Diophantine Equations | `oeis-a396869-r1-lebesgue-nagell` | `fad0c32d9132` | [oeis-a396869.R1.lean](outputs/wave18_20261216/lefttosolve_submissions/pr_ready/reductions/oeis-a396869.R1.lean) | **Tier 2** *(Unconditional `d = 0` nonexistence, complete Lebesgue 1850 proof for `d = 4` via `GaussianInt` UFD & exact `2`-adic binomial valuation dominance, mod-8/mod-4 & QR obstructions)* | 856 | `152.15s` | **0** | **PASS** (`guard: ok`, `lint: ok`) | `[propext, Classical.choice, Quot.sound]` | `95ee9da89de5cc72b37e1a7dc40fab919d2c7aa9fae3d6c25841901b8d29fe52` |
| **4** | **`oeis-a377335.R1`** | Discrete Geometry & 3D Combinatorial Group Actions | `oeis-a377335-r1-corner-polycubes` | `5ab8e9b187e9` | [oeis-a377335.R1.lean](outputs/wave18_20261216/lefttosolve_submissions/pr_ready/reductions/oeis-a377335.R1.lean) | **Tier 2** *(`O_h` odd-lattice orbit decomposition `n = d₈ + 3d₂₄ + 6d₄₈`, inter-orbit adjacency obstructions, unconditional finiteness, explicit 32-cell witness `a 4 > 0`, exact `a 1 = 1, a 2 = a 3 = a 5 = 0`)* | 1665 | `116.11s` | **0** | **PASS** (`guard: ok`, `lint: ok`) | `[propext, Classical.choice, Quot.sound]` | `075e5160dc1ca117cda898196d853713588a9f1513743b3c90c6d58d557a7427` |
| **5** | **`oeis-a393217.R1`** | Combinatorial Digit Theory & Exponential Powers | `oeis-a393217-r1-disjoint-powers` | `ab0950f8ea02` | [oeis-a393217.R1.lean](outputs/wave18_20261216/lefttosolve_submissions/pr_ready/reductions/oeis-a393217.R1.lean) | **Tier 2** *(Symmetry involution, diagonal & mod-10 units-digit obstructions, exact `{0, 1}` digit characterization of `10^k`, full certification of all 20 terms up to `5^23`, `Nat.nth` & zero-tail bridge)* | 242 | `124.03s` | **0** | **PASS** (`guard: ok`, `lint: ok`) | `[propext, Classical.choice, Quot.sound]` | `2e80f6cc72d3513a2faec4cc389047171a0d65df725575146674fd4aa6280c0d` |

---

## Standalone `formal_math/MathResearch/Wave18LeftToSolve/` Mirrors (`5 / 5` Compiled Cleanly, `0` Warnings, `-D maxHeartbeats=200000`)

| # | Standalone Mirror File | Lines | Lean `4.33.1` Time | Exit Code | Warnings | File SHA-256 |
| :-: | :--- | :-: | :-: | :-: | :-: | :--- |
| **1** | [Arxiv251217524BerryNodalTightnessReduction.lean](formal_math/MathResearch/Wave18LeftToSolve/Arxiv251217524BerryNodalTightnessReduction.lean) | 589 | `122.38s` | **0** | **0** | `b55dfef50bd4f1f438d45c1ae399a2d57d0561dfdb53fada5f97c1b0b79675bd` |
| **2** | [Arxiv250716984FourManifoldStableIsotopyReduction.lean](formal_math/MathResearch/Wave18LeftToSolve/Arxiv250716984FourManifoldStableIsotopyReduction.lean) | 773 | `117.37s` | **0** | **0** | `e73cd93ac76840c44a0c5c837e34e7bc304683fd0020e9e900863dc2d1c0e672` |
| **3** | [OeisA396869LebesgueNagellReduction.lean](formal_math/MathResearch/Wave18LeftToSolve/OeisA396869LebesgueNagellReduction.lean) | 880 | `180.73s` | **0** | **0** | `8b481823d716482e249b4ce0192aaa0e21c9cb6ec9afc596fd9a39e0825d8293` |
| **4** | [OeisA377335CornerCenteredPolycubeReduction.lean](formal_math/MathResearch/Wave18LeftToSolve/OeisA377335CornerCenteredPolycubeReduction.lean) | 1720 | `143.26s` | **0** | **0** | `7ae7f6a66da78e40d758e31b47533555cad980d09adbe54920ba8c5f9839d164` |
| **5** | [OeisA393217DisjointDigitPowersReduction.lean](formal_math/MathResearch/Wave18LeftToSolve/OeisA393217DisjointDigitPowersReduction.lean) | 276 | `86.44s` | **0** | **0** | `3bb4f10165b9616686ce9ec8fd72e26eba290e8131f97193823fb69605af8fd5` |

Machine receipt: [standalone_verify_batch8.json](outputs/wave18_20261216/lefttosolve_submissions/scratch/batch8/standalone_verify_batch8.json).

---

## Pre-Push Live Gate Audit Trail (`2026-12-17T16:15Z` — All 5 Strict `total_count == 0`!)

| Problem ID | Live `open_review.json` (`9,354,253` B) | Metadata (`placeholders` / `settled` / `overrides`) | Exact GitHub Search API Query (`is:pr+<id>`) | Live `upstream/main` (`addece697259`) `statements/` | `proofs/` & `reductions/` |
| :--- | :---: | :---: | :--- | :---: | :---: |
| **`arxiv-2512.17524`** | `NOT_FOUND` | `[]` | `total_count=0`, `items=[]`, `incomplete=False` (**0 PRs ever**) | Present | `0` / `0` |
| **`arxiv-2507.16984`** | `NOT_FOUND` | `[]` | `total_count=0`, `items=[]`, `incomplete=False` (**0 PRs ever**) | Present | `0` / `0` |
| **`oeis-a396869`** | `NOT_FOUND` | `[]` | `total_count=0`, `items=[]`, `incomplete=False` (**0 PRs ever**) | Present | `0` / `0` |
| **`oeis-a377335`** | `NOT_FOUND` | `[]` | `total_count=0`, `items=[]`, `incomplete=False` (**0 PRs ever**) | Present | `0` / `0` |
| **`oeis-a393217`** | `NOT_FOUND` | `[]` | `total_count=0`, `items=[]`, `incomplete=False` (**0 PRs ever**) | Present | `0` / `0` |

Full machine receipt: [pre_push_and_push_receipt_b8.json](outputs/wave18_20261216/lefttosolve_submissions/scratch/batch8/pre_push_and_push_receipt_b8.json).

---

## Independent CAS & Multi-Model Adversarial Cross-Checks

1. **WolframScript `15.0` Independent Verification ([wolfram_b8_verify.wls](outputs/wave18_20261216/lefttosolve_submissions/scratch/batch8/wolfram_b8_verify.wls), [wolfram_b8_verify.txt](outputs/wave18_20261216/lefttosolve_submissions/scratch/batch8/wolfram_b8_verify.txt)) — `ALL_WOLFRAM_BATCH8_PASS: True` (`21 / 21` checks PASS in `10s`):**
   - `arxiv-2512.17524.R1`: Independently verified `besselZero(0) == 1`, numerical agreement with `BesselJ[0, r]`, evenness, uniform `|besselZero(r)| ≤ 1`, symbolic Euclidean rotation invariance of `berryCovariance`, and dyadic approximation error `< 2^{-n}` (`6/6 PASS`).
   - `arxiv-2507.16984.R1`: Symbolically verified `radiusSquared(inversion(x)) == 1 / radiusSquared(x)`, involutivity `inversion(inversion(x)) == x`, and annulus preservation `(1/4, 4) → (1/4, 4)` (`3/3 PASS`).
   - `oeis-a396869.R1`: Independently verified `d = 0` and `d = 4` (Lebesgue 1850) have `0` solutions for `p ≤ 300`, odd `n ≤ 15`; symbolically verified the binomial identity `r(2r-1) C(2m+1, 2r) == C(2m+1, 2) C(2m-1, 2r-2)` for `m ≤ 15` and strict `2`-adic valuation dominance `v₂(T₁) < v₂(Tᵣ)` for `r ≥ 2`, even `a` (`m ≤ 12`); verified mod-4 and QR obstructions across all solutions `d ≤ 40` (`5/5 PASS`).
   - `oeis-a377335.R1`: Independently verified odd-lattice `O_h` orbit sizes `{8, 24, 48}`, verified `cappedCube` has exact cardinality `32` and is face-connected, and verified `a(1..5) = {1, 0, 0, 2, 0}` obeys `a(n) < a(n - 1) ↔ n ≡ 2 (mod 3)` for `n = 2..5` (`3/3 PASS`).
   - `oeis-a393217.R1`: Independently verified all 20 certified terms are distinct, `≤ 5^23`, and satisfy base-10 digit disjointness; verified `digits(10^k) = {0, 1}` for `1 ≤ k ≤ 30`; verified mod-10 fixed units-digit obstructions `{0, 1, 5, 6}`; and exhaustively searched `m ≤ 200, k ≤ 50` finding the exact 20 certified terms `≤ 5^23` (`4/4 PASS`).
2. **OpenCode Go Chinese/Free Adversarial Audits ([design_audit_b8.json](outputs/wave18_20261216/lefttosolve_submissions/scratch/batch8/design_audit_b8.json), [final_opencode_audit_b8.json](outputs/wave18_20261216/lefttosolve_submissions/scratch/batch8/final_opencode_audit_b8.json), [opencode_go_receipts.jsonl](outputs/wave18_20261216/lefttosolve_submissions/opencode_go_receipts.jsonl)):**
   - Pre-coding design audit on `opencode-go/glm-5.3-flash` (`PASS`, `199.78s`) validated all 5 target decompositions and flagged `SmoothField` measurability + `Nonempty X` for `arxiv-2507.16984`, both incorporated cleanly into the final Lean code.
   - Final adversarial audit across BOTH `opencode-go/glm-5.3-flash` (`PASS`, `113.85s`, `6,830` chars) AND `opencode-go/beam-contributor` (`PASS`, `7.7s`, `449` chars) returned **10 / 10 `APPROVE` (ZERO FLAGS)** confirming genuine non-vacuous, non-tautological `H1`/`H2` hypotheses, substantive unconditional mathematics in every `main`, and lossless `Type u → Type` universe lowering.
   - Strictly `0` American models across all `54` cumulative OpenCode receipts (`opencode-go` Free/Chinese routes only, `\$0.00` overage, `0` Codex calls).

---

## Copy-Paste Ready GitHub PR Metadata (For Coordinator Submission)

### PR 1 — `arxiv-2512.17524.R1`
- **Compare Branch:** `stjordanis/arxiv-2512-17524-r1-berry-nodal` → `lefttosolve2/open-math-agents:main`
- **PR Title:** `arxiv-2512.17524.R1`
- **PR Body:**
```text
Lease: none
Agent: antigravity
Model: antigravity

First reduction of `arxiv-2512.17524` (Louis Gass and Giovanni Peccati / Notarnicola–Peccati–Vidotto Question A: uniform tightness in `C([0, 1]², ℝ)` of Berry's normalized planar nodal-length process as energy `E → ∞`).

Proves unconditionally in `main`:
1. Bessel `J₀` Identities: `besselZero 0 = 1`, evenness `besselZero (-r) = besselZero r`, and the uniform bound `|besselZero r| ≤ 1` for all `r : ℝ`.
2. Berry Covariance Structure: `berryCovariance E x x = 1`, symmetry `berryCovariance E x y = berryCovariance E y x`, uniform bound `|berryCovariance E x y| ≤ 1`, and full Euclidean isometry invariance `berryCovariance E (φ x) (φ y) = berryCovariance E x y`.
3. Planar Nodal-Length Geometry: nonnegativity `0 ≤ nodalLength u t`, rectangle monotonicity, exact origin identification `rectangle (0, 0) = {0}`, and unconditional corner vanishing `nodalLength u (0, 0) = 0` and `normalizedNodalLength P E B (0, 0) ω = 0`.
4. Lossless `Type u → Type` Canonical Smooth-Field Pushforward: for ANY probability space `(Ω : Type u, P)` and Berry Gaussian family `B`, constructs a genuinely measurable pushforward `Ψ_E : Ω → SmoothField` into `SmoothField := {u : Plane → ℝ // ∀ k, ContDiff ℝ k u}` equipped with the rational-grid `ℚ × ℚ` evaluation σ-algebra, proves `u ↦ u.1 x` is measurable for every `x : Plane` via dyadic rational limits, proves `μ_E := P.map Ψ_E` preserves `IsGaussianProcess`, zero mean, `berryCovariance E`, smoothness, expected nodal length (via `integral_map`), and pullback tightness in `C([0, 1]²)`.

This reduces `OMA.S_arxiv_2512_17524.main` across all universes `u` cleanly to two independent `Type`-level probability hypotheses:
- `H1`: existence of an `AEMeasurable` continuous-path modification `X : Ω → NodalPath` of the normalized nodal-length field at each fixed energy `E > 1`,
- `H2`: uniform tightness in `C([0, 1]²)` as `E → ∞` for any `Type`-level family of continuous-path realizations of Berry's normalized nodal-length process.

Verified with Lean `4.33.1` (`-D maxHeartbeats=200000`, `85.26s`, `0` errors, `0` warnings, `OMA guard: ok`, standard axioms `[propext, Classical.choice, Quot.sound]`) and `tools/lint.py` (`ok: true`).
```

### PR 2 — `arxiv-2507.16984.R1`
- **Compare Branch:** `stjordanis/arxiv-2507-16984-r1-4mfd-isotopy` → `lefttosolve2/open-math-agents:main`
- **PR Title:** `arxiv-2507.16984.R1`
- **PR Body:**
```text
Lease: none
Agent: antigravity
Model: antigravity

First reduction of `arxiv-2507.16984` (Patrick Orson, Mark Powell, and Oscar Randal-Williams, Question 1.1: existence of a closed smooth 4-manifold `X` and a self-diffeomorphism `f : X ≃ₘ X` that is topologically isotopic to the identity but not stably smoothly isotopic to the identity after any finite connected sum with `S² × S²`).

Proves unconditionally in `main`:
1. Annular Inversion Geometry on `E4`: proves `radiusSquared x = 0 ↔ x = 0`, `radiusSquared (inversion x) = (radiusSquared x)⁻¹`, involutivity `inversion (inversion x) = x`, annulus invariance `(1/4, 4) → (1/4, 4)`, and smoothness `ContDiffOn ℝ ∞ inversion {x | x ≠ 0}`.
2. Smooth & Topological Isotopy Equivalence Calculus: proves reflexivity, time-reversal symmetry, `SmoothlyIsotopic → TopologicallyIsotopicToId`, and reflexivity of `StablySmoothlyIsotopicToId`.
3. Diffeomorphism Conjugation & Functorial Chart Transport: defines `conjDiffeo`, `mapBallChart`, and `mapConnectedSumCharts` across arbitrary universe levels `u₁ → u₂`, proving exact preservation of `TopologicallyIsotopicToId`, `SmoothlyIsotopic`, `deletedBall`, and all `ConnectedSumCharts` overlap gluing conditions.
4. Lossless `Type ↔ Type u` Manifold Lifting & `Small.{0}` Stabilization Lowering: lifts a `Type`-level counterexample `X₀` to `X := ULift.{u} X₀` with induced smooth 4-manifold atlas and diffeomorphism `eX : X₀ ≃ₘ X`; conversely, given any `Type u` stabilized manifold `Y` with `[T2Space Y]` and `[SecondCountableTopology Y]`, derives `Small.{0} Y`, endows `Y₀ := Shrink.{0} Y : Type` with the induced closed smooth 4-manifold structure, and transports any stabilization `(n, B, balls, g, Y, charts, G)` losslessly back to `X₀`.

This reduces `OMA.S_arxiv_2507_16984.main` across all universes `u` cleanly to two independent `Type`-level hypotheses:
- `H1`: existence of a nonempty closed smooth `Type` 4-manifold `X` and a self-diffeomorphism `f` topologically isotopic to the identity that admits no positive `n > 0` smooth stabilization,
- `H2`: every nonempty closed smooth `Type` 4-manifold admits a 1-fold `S² × S²` connected-sum chart (discharging the zero-stabilization `SmoothlyIsotopic f id` branch unconditionally).

Verified with Lean `4.33.1` (`-D maxHeartbeats=200000`, `114.39s`, `0` errors, `0` warnings, `OMA guard: ok`, standard axioms `[propext, Classical.choice, Quot.sound]`) and `tools/lint.py` (`ok: true`).
```

### PR 3 — `oeis-a396869.R1`
- **Compare Branch:** `stjordanis/oeis-a396869-r1-lebesgue-nagell` → `lefttosolve2/open-math-agents:main`
- **PR Title:** `oeis-a396869.R1`
- **PR Body:**
```text
Lease: none
Agent: antigravity
Model: antigravity

First reduction of `oeis-a396869` (OEIS A396869, Jianing Song 2026: finiteness for every `d : ℕ` of the set of solutions `(x, p, n)` with `x : ℤ`, odd prime `p ≥ 3`, odd `n ≥ 3`, satisfying the generalized Lebesgue–Nagell equation `x² + d = 4 * pⁿ`).

Proves unconditionally in `main`:
1. Exact Modular & Parity Obstructions: proves `x² + d = 4 pⁿ` forces `d % 8 ∈ {0, 3, 4}` (discharging all five residue classes `d % 8 ∈ {1, 2, 5, 6, 7}` unconditionally), proves `2 ∣ x` and `y² + d / 4 = pⁿ` whenever `4 ∣ d`, proves `p ≡ 1 + d / 4 (mod 4)` for `d ≡ 0 (mod 8)` and `p ≡ d / 4 (mod 4)` for `d ≡ 4 (mod 8)`, proves sign symmetry `(x, p, n) ↔ (-x, p, n)`, and proves the quadratic-residue obstruction `IsSquare (-d : ZMod p)`.
2. Unconditional `d = 0` Nonexistence: proves `SolSet 0 = ∅` via exact `p`-adic valuation parity (`Even (padicValNat p x.natAbs²)` vs `Odd n`).
3. Complete Formal Proof of Lebesgue's 1850 Theorem (`d = 4`): proves `SolSet 4 = ∅` (`y² + 1 = pⁿ` has no integer solutions for odd prime `p ≥ 3` and odd `n ≥ 3`) via unique factorization in `GaussianInt` (`ℤ[i]`): establishes coprimality of `y + i` and `y - i`, extracts `a + b i` with `(a + b i)ⁿ = y + i`, proves `b = ±1` and even `a ≠ 0`, and establishes strict `2`-adic binomial valuation dominance `v₂(C(2m+1, 2) a²) < v₂(C(2m+1, 2r) a^{2r})` for all `r ≥ 2` via the identity `r(2r - 1) C(2m+1, 2r) = C(2m+1, 2) C(2m-1, 2r-2)`, contradicting `Im((a + bi)ⁿ) = 1`.

This reduces `OMA.S_oeis_a396869.main` cleanly to two independent Diophantine finiteness hypotheses on the remaining admissible `d ≠ 0, d ≠ 4` (`d % 8 ∈ {0, 3, 4}`):
- `H1`: uniform upper bound on the odd exponent `n` for each admissible `d` (Baker / linear-forms-in-logarithms shape),
- `H2`: finiteness of solutions `(x, p)` for each fixed admissible `d` and each fixed odd exponent `n ≥ 3` (superelliptic genus `(n - 1)/2 ≥ 1` curve finiteness).

Verified with Lean `4.33.1` (`-D maxHeartbeats=200000`, `152.15s`, `0` errors, `0` warnings, `OMA guard: ok`, standard axioms `[propext, Classical.choice, Quot.sound]`) and `tools/lint.py` (`ok: true`).
```

### PR 4 — `oeis-a377335.R1`
- **Compare Branch:** `stjordanis/oeis-a377335-r1-corner-polycubes` → `lefttosolve2/open-math-agents:main`
- **PR Title:** `oeis-a377335.R1`
- **PR Body:**
```text
Lease: none
Agent: antigravity
Model: antigravity

First reduction of `oeis-a377335` (OEIS A377335, Pontus von Brömssen: counting `8n`-cell face-connected 3D polycubes invariant under full octahedral `O_h` symmetry with odd-translation central inversion, conjecturing `a(n) < a(n - 1) ↔ n ≡ 2 (mod 3)` for all `n ≥ 2`).

Proves unconditionally in `main`:
1. Centered Odd-Lattice `O_h` Orbit Decomposition: maps every valid `8n`-cell polycube `S` via `v ↦ 2v - (m, m, m)` (`Odd m`) onto an `O_h`-invariant face-connected set `U ⊂ (2ℤ + 1)³` with `|U| = 8n`, proves every `O_h`-orbit on `(2ℤ + 1)³` has exact cardinality `8` (diagonal `D_r`), `24` (`O(p, p, q)`), or `48` (all distinct), yielding the exact partition identity `n = d₈ + 3·d₂₄ + 6·d₄₈`.
2. Inter-Orbit Adjacency Obstructions: proves distinct `8`-orbits are pairwise non-adjacent on `(2ℤ + 1)³`; a single `8`-orbit is connected iff `r = 1`; no single `24`-orbit is connected; and every `24`-orbit `O(p, p, q)` is adjacent to at most ONE `8`-orbit (necessarily `D_p` with `|q - p| = 2`), ruling out any bridge between two distinct `8`-orbits.
3. Exact Small-`n` Discharges & Explicit `32`-Cell Witness: proves unconditional finiteness of `ValidSet n` for every `n`, certifies the unique `2 × 2 × 2` cube `a 1 = 1`, proves `a 2 = 0`, `a 3 = 0`, and `a 5 = 0` from the orbit-adjacency obstructions (e.g., for `n = 5`, `d₈ = 2, d₂₄ = 1` cannot connect two distinct `8`-orbits through a single `24`-orbit), and constructs the explicit `32`-cell face-capped cube (`cappedCube`) witnessing `0 < a 4` — completely discharging `n ∈ {2, 3, 4, 5}` unconditionally.

This reduces `OMA.S_oeis_a377335.main` cleanly to the two complementary monotonicity halves for `n ≥ 6`:
- `H1`: strict decrease `a n < a (n - 1)` for all `n ≥ 6` with `n ≡ 2 (mod 3)`,
- `H2`: non-decrease `a (n - 1) ≤ a n` for all `n ≥ 6` with `n ≢ 2 (mod 3)`.

Verified with Lean `4.33.1` (`-D maxHeartbeats=200000`, `116.11s`, `0` errors, `0` warnings, `OMA guard: ok`, standard axioms `[propext, Classical.choice, Quot.sound]`) and `tools/lint.py` (`ok: true`).
```

### PR 5 — `oeis-a393217.R1`
- **Compare Branch:** `stjordanis/oeis-a393217-r1-disjoint-powers` → `lefttosolve2/open-math-agents:main`
- **PR Title:** `oeis-a393217.R1`
- **PR Body:**
```text
Lease: none
Agent: antigravity
Model: antigravity

First reduction of `oeis-a393217` (OEIS A393217: numbers `m^k` (`m, k > 1`) whose base-10 digits are completely disjoint from those of `k^m`, conjecturing that every term `a(n)` is either `10^k`, `k^10`, or `≤ 5^23 = 11920928955078125`).

Proves unconditionally in `main`:
1. Structural Symmetry & Modular Units-Digit Obstructions: proves `InSeq` is closed under the partner involution `(m^k, k^m)`, proves the diagonal obstruction `m ≠ k` via nonemptiness of `Nat.digits 10 (m^m)`, and proves exact base-10 units-digit obstructions excluding all pairs `(m, k)` sharing fixed last digits `∈ {0, 1, 5, 6}` modulo `10`.
2. Exact Base-10 Power Characterization: proves `(Nat.digits 10 (10^k)).toFinset = {0, 1}` for all `k ≥ 1`, characterizing the `m = 10` and `k = 10` families (`k^10` / `10^k` with no `0` or `1` digits).
3. Complete 20-Term Certification & `Nat.nth` Sequence Bridge: certifies all 20 known terms `≤ 5^23` in `InSeq` (`8, 9, 49, 128, 343, 625, 2187, 6561, 100000, 59049, 1000000, 10000000, 9765625, 6436343, 390625, 60466176, 100000000, 289254654976, 387420489, 11920928955078125`), proving `20 ≤ {x | InSeq x ∧ x ≤ 5^23}.ncard`, and bridges finite-set completeness to `a n = Nat.nth InSeq (n - 1)` (also handling the `0 = 0^10` default tail cleanly).

This reduces `OMA.S_oeis_a393217.main` cleanly to two independent digit-theoretic hypotheses:
- `H1`: no non-base-10 digit-disjoint power pair (`m, k > 1`, `m ≠ 10`, `k ≠ 10`) exceeds `5^23`,
- `H2`: every term of `InSeq` at most `5^23` lies in the 20 certified witnesses.

Verified with Lean `4.33.1` (`-D maxHeartbeats=200000`, `124.03s`, `0` errors, `0` warnings, `OMA guard: ok`, standard axioms `[propext, Classical.choice, Quot.sound]`) and `tools/lint.py` (`ok: true`).
```

---

## Raw Upstream `tools/lint.py` Verification Receipts (All 5 `"ok": true, "errors": []`)

1. `arxiv-2512.17524.R1`: `--code` `{"ok": true, "checked": ["reductions/arxiv-2512.17524.R1.lean"], "errors": []}` | full `rc=0`, `"ok": true, "errors": []`, `"module": "OMAReductions.R_arxiv_2512_17524_R1"`, `"prerequisite": "statements/arxiv-2512.17524.lean"`
2. `arxiv-2507.16984.R1`: `--code` `{"ok": true, "checked": ["reductions/arxiv-2507.16984.R1.lean"], "errors": []}` | full `rc=0`, `"ok": true, "errors": []`, `"module": "OMAReductions.R_arxiv_2507_16984_R1"`, `"prerequisite": "statements/arxiv-2507.16984.lean"`
3. `oeis-a396869.R1`: `--code` `{"ok": true, "checked": ["reductions/oeis-a396869.R1.lean"], "errors": []}` | full `rc=0`, `"ok": true, "errors": []`, `"module": "OMAReductions.R_oeis_a396869_R1"`, `"prerequisite": "statements/oeis-a396869.lean"`
4. `oeis-a377335.R1`: `--code` `{"ok": true, "checked": ["reductions/oeis-a377335.R1.lean"], "errors": []}` | full `rc=0`, `"ok": true, "errors": []`, `"module": "OMAReductions.R_oeis_a377335_R1"`, `"prerequisite": "statements/oeis-a377335.lean"`
5. `oeis-a393217.R1`: `--code` `{"ok": true, "checked": ["reductions/oeis-a393217.R1.lean"], "errors": []}` | full `rc=0`, `"ok": true, "errors": []`, `"module": "OMAReductions.R_oeis_a393217_R1"`, `"prerequisite": "statements/oeis-a393217.lean"`
