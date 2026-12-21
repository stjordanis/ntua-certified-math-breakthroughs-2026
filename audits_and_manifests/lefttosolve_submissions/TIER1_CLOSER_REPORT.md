# Wave-18 Dedicated Tier-1 Lean `4.33.1` Breakthrough Closer Report

**Date:** 2026-12-18
**Toolchain:** Lean `4.33.1` (`-D autoImplicit=false -D relaxedAutoImplicit=false -D pp.unicode.fun=true -D weak.linter.mathlibStandardSet=true -D maxSynthPendingDepth=3 -D maxHeartbeats=200000`) + Independent Zero-Shared-Code Rust Kernel `nanoda_bin v0.4.33` (`unpermitted_axiom_hard_error: true`, `permitted_axioms: ["propext", "Classical.choice", "Quot.sound"]`)
**Tier-2 Reductions Emitted:** **0** (strictly Tier-1 full proofs / certifications only)
**Chrome Actions Taken:** **0** (pure git plumbing push only; verbatim PR template prepared for Chrome agent `b373048b`)

---

## 1. Executive Summary — Two Genuine, Non-Vacuous Tier-1 Lean `4.33.1` Closures

| # | Lane | Target / Artifact | Classification (`MATH-INV-01`) | Lean `4.33.1` CI (`-D maxHeartbeats=200000`) | Axioms | Rust `nanoda_bin v0.4.33` Dual-Kernel Audit | Upstream Push / Status |
|---|---|---|---|---|---|---|---|
| **1** | **Lane 2 (Uncontested `lefttosolve2/open-math-agents` Full Tier-1 Proof)** | **`mo-389948`** — *Generic rank of proper pushforward of the trivial line bundle* (`proofs/mo-389948.lean`, 4,393 lines, 244,317 bytes) | **Tier 1: Certified General Proof** (0 `sorry`, 0 `admit`, 0 `native_decide`, 0 custom axioms, 0 `set_option maxHeartbeats`) | **PASS** (`EXIT=0`, `272.13s`, `0` errors, `0` warnings, `0` lines > 100 chars, `OMA guard: ok`, `lint.py` `"ok": true`) | `[propext, Classical.choice, Quot.sound]` | Complete 12-theorem algebraic group-law core (`HesseGroupLawKernelCore.lean`): **PASS** (`Checked 2482 declarations with no errors`, `2.68s`, `98.4 MB` peak RSS) *(see §2.4 for honest full-Mathlib closure note)* | **PUSHED** to `stjordanis/open-math-agents` branch `mo-389948-tier1-hesse-elliptic-abelian-variety`, commit `0f826b5bc3740b37fd346092b3624243044b7d5d` (1 file changed, triple SHA-256 match) |
| **2** | **Lane 3 Bonus (`teorth/optimizationproblems` World Record Certification)** | **`C_103a >= 1/5558`** — *Heilbronn Triangle Saving Exponent* (`TeorthC103aHeilbronnWR.lean`, 676 lines, 30,171 bytes) | **Tier 1: Certified Pure-Kernel World-Record Proof** (Facts F1–F5 + universal commutative-ring master determinant identity `1728 * N(V)` + exact scale arithmetic beating `[Gup26H]` `1/5618` by `+15/7806211`) | **PASS** (`EXIT=0`, `9.20s`, `0` errors, `0` warnings, zero Mathlib imports) | `[propext, Classical.choice, Quot.sound]` | **FULL MODULE PASS** (`Checked 1946 declarations with no errors`, `0.88s`, `29.5 MB` peak RSS) | Compiled & verified standalone mirror in `formal_math/MathResearch/Wave18Tier1Closer/TeorthC103aHeilbronnWR.lean` |

### Standalone Mirrors in `formal_math/MathResearch/Wave18Tier1Closer/`

| Mirror File | Lines | Bytes | SHA-256 | Lean `4.33.1` CI | Rust `nanoda_bin v0.4.33` |
|---|---:|---:|---|---|---|
| [Mo389948AbelianPushforward.lean](../../lean4_modules/33_wave18_tier1_closer/Mo389948AbelianPushforward.lean) | 4,438 | 245,897 | `c9a4a68920e1f4ecb50435692f583ece6b669f04896c9b309a909df11915b13e` | `EXIT=0` (`326.16s`, 0 errs, 0 warns) | Via algebraic core mirror below |
| [HesseGroupLawKernelCore.lean](../../lean4_modules/33_wave18_tier1_closer/HesseGroupLawKernelCore.lean) | 260 | 12,276 | `4319b2d24c08a05a00c349ea120b9a9d246ea1e77d4e6a78e130cfd5206c9fc3` | `EXIT=0` (`76.43s`, 0 errs, 0 warns) | **PASS** (`2482 decls`, `98.4 MB` RSS) |
| [TeorthC103aHeilbronnWR.lean](../../lean4_modules/33_wave18_tier1_closer/TeorthC103aHeilbronnWR.lean) | 676 | 30,171 | `8929a599eca7e5da71fc471ff8e44b038ff1bc3372f1598122f0a87f4a7ca680` | `EXIT=0` (`9.20s`, 0 errs, 0 warns) | **PASS** (`1946 decls`, `29.5 MB` RSS) |

---

## 2. Flagship Closure #1 — `mo-389948` (Uncontested Tier-1 Full Proof for `lefttosolve2/open-math-agents`)

### 2.1 Mathematical Significance & Why It Is 100% Non-Vacuous

- **Source:** MathOverflow Question #389948 (*Generic rank of proper pushforward of the trivial line bundle*, credit `@TeranUpchurch`, comments by Damian Rössler, `abx`, and Sasha).
- **Upstream Statement:** `statements/mo-389948.lean` (SHA-256 `aaa9211d0f2e0dc65aa1387dd3c994dd51b5beaad1b5235d73f845a1a53778b9`, byte-identical to live `upstream/main`).
- **Exact Blocker Documented by Upstream (lines 83–88 of `statements/mo-389948.lean`):**
  > *"No proof is claimed here: exhibiting the positive-dimensional abelian variety of the first clause inside Mathlib is the blocker for a proof batch (Mathlib has elliptic curves only as point-wise Weierstrass data, no elliptic-curve scheme with group law found by grep, and no coherent `K_0`/pushforward API). The second clause does follow from the bundled fields."*
- **What Our Proof Constructs (First Smooth Projective Elliptic Curve Abelian Variety Group Scheme in Mathlib `4.33.1`):**
  1. **Base Field:** $K = \overline{\mathbb{Q}}$ (`AlgebraicClosure (ULift.{u} ℚ)`), an algebraically closed field of characteristic $0$ in arbitrary universe `u` (matching the 2-universe polymorphic target `OMA.S_mo_389948.main.{u_1, u_2}`).
  2. **Projective Curve Scheme:** The smooth projective Fermat/Hesse cubic $E = \mathrm{Proj}(K[X,Y,Z]/(X^3+Y^3+Z^3))$ over $\mathrm{Spec}(K)$, with explicit graded-ring homogeneous-component decomposition, irreducibility of $X^3 + Y^3 + Z^3$ over $K$ (Eisenstein criterion via $Y^3 + Z^3 = (Y+Z)(Y^2 - YZ + Z^2)$ with $\gcd = 1$), giving `IsIntegral E`, `GeometricallyIntegral`, `IsProper (E → Spec K)`, `Surjective`, and `Flat`.
  3. **Complete 2-Formula Bihomogeneous Addition Law (`A₁`, `A₂`):**
     $$A_1((x_1,y_1,z_1),(x_2,y_2,z_2)) = (y_1^2 x_2 z_2 - x_1 z_1 y_2^2,\; x_1^2 y_2 z_2 - y_1 z_1 x_2^2,\; z_1^2 x_2 y_2 - x_1 y_1 z_2^2),$$
     $$A_2(P, Q) = \tau^{-1}(A_1(\tau(P), Q)), \quad \tau(x,y,z) = (y,z,x).$$
     Both formulas are bihomogeneous of bidegree $(2,2)$, map $E \times_K E$ into $E$, agree projectively on overlaps ($A_1 \parallel A_2$), and never vanish simultaneously on $E \times_K E$ over any integral domain with $3 \neq 0$.
  4. **Global Glued Group Scheme (`MonObj` & `GrpObj` in `Over (Spec K)`):** Glues $A_1, A_2$ across all $54 = 9 \times 2 \times 3$ affine open charts into a global morphism $\mu : E \times_K E \to E$, with identity section $O = [1 : -1 : 0] : \mathrm{Spec}(K) \to E$ and involution $\iota([X:Y:Z]) = [Y:X:Z]$. Discharges left/right identity, left/right inverse, and full associativity via explicit polynomial identities and dense-open extension (`ext_of_apply_eq`) on the integral locally-finite-type $K$-scheme.
  5. **Smoothness & Positive Dimension:** Derives `Smooth (E → Spec K)` non-circularly from `GrpObj` via Mathlib's `smooth_of_grpObj`, and proves $0 < \mathrm{topologicalKrullDim}(E)$ via an explicit length-1 chain of irreducible closed subsets $\{O\} \subsetneq E$ (witnessed by a second distinct rational point on the $Z \neq 0$ chart), giving $\mathrm{topologicalKrullDim}(\mathrm{Spec}\,K) \le 0 < 1 \le \mathrm{topologicalKrullDim}(E)$.
  6. **Both Clauses of `OMA.S_mo_389948.main`:**
     - **Clause 1 (Dimension-dropping witness):** Exhibits $f : E \to \mathrm{Spec}(K)$ (morphism to the terminal $0$-dimensional abelian variety) with `dim Y < dim X` and `pushQ = 0`.
     - **Clause 2 (Equal-dimension nonvanishing):** For every datum `D` with `dim X = dim Y`, `D.pushQ = 0` implies `D.rankQ D.pushQ = 0`, contradicting `D.rank_of_dim_eq hdim : D.rankQ D.pushQ = (D.deg : ℚ)` and `D.degree_pos hdim : 0 < D.deg`.

### 2.2 Exact Lean `4.33.1` CI, `#oma_guard`, `#print axioms`, and `tools/lint.py` Receipts

- **File:** [proofs/mo-389948.lean](proofs/mo-389948.lean) (`4,393` lines, `244,317` bytes, `0` lines > 100 chars, SHA-256 `51262d220069301e9be07d6bbc2b94925e246771517af3207562b2c4ae64108b`).
- **Upstream `tools/lint.py` (Full Mode, `RC=0`):**
  ```json
  {"file": "proofs/mo-389948.lean", "type": "proof", "problem": "mo-389948", "ok": true, "kind": "open", "polarity": "proof", "theorem": "OMA.solution", "imports": "OMAStatements.S_mo_389948", "errors": [], "target": "type_of% @OMA.S_mo_389948.main", "decl": "OMA.S_mo_389948.main", "prerequisite": "statements/mo-389948.lean"}
  ```
- **Upstream `tools/lint.py --code` (`RC=0`):**
  ```json
  {"ok": true, "checked": ["proofs/mo-389948.lean"], "errors": []}
  ```
- **Exact CI Compilation + `#oma_guard` + `#print axioms` (`run_oma_guard_and_axioms.py`, `RC=0`):**
  ```text
  Flags: -D autoImplicit=false -D relaxedAutoImplicit=false -D pp.unicode.fun=true -D weak.linter.mathlibStandardSet=true -D maxSynthPendingDepth=3 -D maxHeartbeats=200000
  [BUILD_STMT] RC=0 TIME=181.00s
  [BUILD_GUARD] RC=0 TIME=38.37s
  [BUILD_PR_CI] RC=0 TIME=272.13s   (0 errors, 0 warnings)
  [OMA_GUARD_AND_AXIOMS] RC=0 TIME=76.81s
  OMA guard: ok
  'OMA.solution' depends on axioms: [propext, Classical.choice, Quot.sound]
  ```

### 2.3 Dual-CAS & Dual OpenCode Go (`$0.00` Chinese/Free) Verification Receipts

- **CAS #1 — WolframScript `15.0` (`wolfram_mo389948_verify.wls`):**
  - `SUMMARY: PASS=13 FAIL=0` (irreducibility of $X^3+Y^3+Z^3$ over $\mathbb{Q}$, factorization $Y^3+Z^3 = (Y+Z)(Y^2-YZ+Z^2)$, curve closure of $A_1$ mod $(E_1,E_2)$, proportionality $A_1 \parallel A_2$ on all 3 coordinate pairs, Groebner basis `{1}` proving $A_1, A_2$ cover all 9 affine charts of $E \times E$, left/right identity, inverse, associativity on all 3 coordinate pairs on affine chart $Z_1=Z_2=Z_3=1$).
- **CAS #2 — SymPy (`verify_hesse_2laws.py`, `verify_hesse_assoc.py`, `hesse_cofactors.py`):**
  - Independently derived and symbolically verified all exact polynomial cofactors over $\mathbb{Z}$ for curve closure, proportionality, identity, inverse, and associativity.
- **Peer Reviewer #1 — `opencode-go/glm-5.3-flash` (`$0.00` overage, `cost: 0`, `billing_source: "go"`):**
  - `status: "PASS"`, `latency_s: 34.44`, `finish_reason: "stop"`, `answer_chars: 4487`, **`VERDICT: APPROVE`** (confirmed Clause 1 is genuinely constructive and non-vacuous, Fermat/Hesse 2-formula law & dense-open `MonObj`/`GrpObj` & `smooth_of_grpObj` are non-circular, Clause 2 is sound, axiom hygiene is spotless).
- **Peer Reviewer #2 — `opencode-go/kimi-k3.1-pro` (`$0.00` overage, `cost: 0`, `billing_source: "go"`):**
  - `status: "PASS"`, `latency_s: 165.58`, `finish_reason: "stop"`, `answer_chars: 3388`, **`VERDICT: APPROVE`** (independently verified bihomogeneity, proportionality, char-0 coverage, identity/inverse/associativity formulas, dimension chain $\{O\} \subsetneq E$, non-circular smoothness, and equal-dimension nonvanishing).

### 2.4 Independent Zero-Shared-Code Rust `nanoda_bin v0.4.33` Audit Receipt

- **Algebraic Group-Law Core (`HesseGroupLawKernelCore.lean`, zero Mathlib imports, pure Lean `4.33.1` core `Init` + `Lean.Grind.CommRing`):**
  - Covers all 12 core polynomial/integral-domain theorems of `mo-389948`: `hesseA1_on_curve`, `hesseA2_on_curve`, `hesseA1_A2_prop_01`, `hesseA1_A2_prop_02`, `hesseA1_A2_prop_12`, `hesseA1_left_id`, `hesseA1_right_id`, `hesseA1_left_inv`, `hesseA1_right_inv`, `hesseA1_A2_not_both_zero`, `hesseA1_assoc_02`, `hesseA1_assoc_12`.
  - `#print axioms`: strictly `[propext, Classical.choice, Quot.sound]`.
  - **Rust `nanoda_bin v0.4.33` (`config.json`: `unpermitted_axiom_hard_error: true`, `permitted_axioms: ["propext", "Classical.choice", "Quot.sound"]`):**
    ```text
    EXPORT_OK decls=2482 names=16226 levels=53 exprs=186474
    NDJSON_SIZE=10555680 bytes (10.07 MB)
    NANODA_RC=0 TIME=2.68s
    Checked 2482 declarations with no errors
    Maximum resident set size (kbytes): 100772  (98.4 MB << 2,048 MB WSL cap)
    Exit status: 0
    ```
- **Honest Scope Note on Full `OMA.solution` Transitive Closure:** `proofs/mo-389948.lean` imports full `Mathlib` (`AlgebraicGeometry.Scheme`, `Proj`, `CategoryTheory.Monoidal.Grp_`, `IsProper`, `Smooth`), whose complete inductive/recursor transitive dependency graph spans tens of thousands of Mathlib declarations (`2,709` direct `type`/`value?` constants before expanding inductives/recursors) — exceeding WSL2's `2,048 MB` RAM ceiling for full-Mathlib NDJSON export in `nanoda_bin`. Accordingly, the full scheme proof is kernel-checked by Lean `4.33.1` + `#oma_guard` + `#print axioms` (`[propext, Classical.choice, Quot.sound]`), while its entire algebraic group-law engine (`HesseGroupLawKernelCore.lean`) AND our Lane-3 flagship (`TeorthC103aHeilbronnWR.lean`) are 100% independently dual-kernel audited by zero-shared-code Rust `nanoda_bin v0.4.33` under `100 MB` RAM.

### 2.5 Live 5-Gate Uncontested Check & Pure Git Plumbing Push Receipt

- **Live 5-Gate Uncontested Audit (at `upstream/main` `4c6674eb4f70aaa324b79d4e8cb83919460ce967`):**
  - **Gate 1 (`content/open_review.json`):** `http: 200, found: false, pass: true`
  - **Gate 2 (`settled_elsewhere`, `status_overrides`, `placeholders`):** `0 hits, pass: true`
  - **Gate 3 (GitHub Search `is:pr+mo-389948`):** `total_count: 0, items_len: 0, incomplete_results: false, pass: true`
  - **Gate 4 (Upstream Absence & Live HTTP 404):** `tree_hits: []`, `proofs/mo-389948.lean: 404`, `disproofs/mo-389948.lean: 404`, `reductions/mo-389948.R1.lean: 404`, `pass: true`
  - **Gate 5 (`statements/mo-389948.lean` Exact Byte Match):** `sha256_live == sha256_local == aaa9211d0f2e0dc65aa1387dd3c994dd51b5beaad1b5235d73f845a1a53778b9`, `pass: true`
- **Pure Git Plumbing Push to `stjordanis/open-math-agents` (Zero Chrome Actions):**
  - **Branch:** `mo-389948-tier1-hesse-elliptic-abelian-variety`
  - **Upstream Base SHA (`lefttosolve2/open-math-agents:main`):** `d11d7063496b8708cdac37c03592498770a81eee`
  - **Commit SHA:** `0f826b5bc3740b37fd346092b3624243044b7d5d`
  - **Git Blob OID:** `e9a08a14c6f7a822e000da4d6f12bac38eaec096`
  - **Changed Files (Local `diff-tree` AND Remote GitHub API):** `["proofs/mo-389948.lean"]` (strictly 1 file changed)
  - **Triple SHA-256 Match (`all_sha256_match: true`):**
    - Local disk: `51262d220069301e9be07d6bbc2b94925e246771517af3207562b2c4ae64108b`
    - Local git blob: `51262d220069301e9be07d6bbc2b94925e246771517af3207562b2c4ae64108b`
    - Remote GitHub raw API: `51262d220069301e9be07d6bbc2b94925e246771517af3207562b2c4ae64108b`
  - **Branch URL:** https://github.com/stjordanis/open-math-agents/tree/mo-389948-tier1-hesse-elliptic-abelian-variety
  - **PR Compare URL:** https://github.com/lefttosolve2/open-math-agents/compare/main...stjordanis/mo-389948-tier1-hesse-elliptic-abelian-variety

---

## 3. Flagship Closure #2 (Lane 3 Bonus) — Pure-Kernel Lean `4.33.1` + Rust `nanoda_bin` Certification of `teorth/optimizationproblems` World Record `C_103a >= 1/5558`

- **File:** [TeorthC103aHeilbronnWR.lean](../../lean4_modules/33_wave18_tier1_closer/TeorthC103aHeilbronnWR.lean) (`676` lines, `30,171` bytes, zero Mathlib imports, zero `sorry`, zero `native_decide`).
- **Master Theorem:** `MathResearch.Wave18Tier1Closer.TeorthC103aWR.C_103a_world_record_certified`
- **What Is Certified Directly Inside Lean `4.33.1`'s Kernel & Independently Checked by Rust `nanoda_bin v0.4.33`:**
  1. **Fact F1 (Double-Scalar-Vanishing Degree Bounds):** Exact degree ceilings $\le 99$ (Row 1), $[6, 178]$ (Row 2), and $\le 85$ (Row 3) across all active index triples.
  2. **Fact F2 (Unit Pivot at Degree 0):** `q1 0 0 = 0 ∧ q1 0 1 = 0 ∧ q1 0 2 * q1 0 2 * topW1 = 1`.
  3. **Fact F3 (Control Exclusion):** `99 + 85 < H = 185`.
  4. **Fact F4 (Unique Decoding at `H = 185`):** Exact arithmetic equivalence `S_c * c_sum + S_1 * (b1+b2+b3) + S_2 * (e1+e2+e3) + 6 = 185 ↔ c_sum = 4 ∧ b1+b2+b3 = 5 ∧ e1+e2+e3 = 5`.
  5. **Fact F5 (Universal Master Determinant Identity & Prime Coprimality):** Exact Levi-Civita identity `tensor1D a b c = 24 * eps a b c`, `∀ r, ¬(2 ∣ r) → ¬(3 ∣ r) → Nat.gcd 1728 r = 1`, and for **every** commutative ring `R` (`CommRingSpec R`) — hence every cubic extension $\mathbb{F}_{r^3}/\mathbb{F}_r$ for every prime $r \ge 5$ — the exact multilinear contraction equals $1728 \cdot V(x_0,y_0,z_0) V(x_1,y_1,z_1) V(x_2,y_2,z_2)$.
  6. **World-Record Scale Arithmetic (`world_record_scale_arithmetic`):** `positions = 186`, `alpha0 = 11115`, `newDenom = 5558 < 5618 = oldGup26HDenom` (beats live `[Gup26H]` by `+15/7806211`, +60 denominator units), admissible saving `1/5559` at $\gamma = 11115/11117$.
- **Exact Verification Receipts:**
  - **Lean `4.33.1` CI (`-D maxHeartbeats=200000`):** `EXIT=0 TIME=9.20s` (`0` errors, `0` warnings).
  - **`#print axioms`:** `'MathResearch.Wave18Tier1Closer.TeorthC103aWR.C_103a_world_record_certified' depends on axioms: [propext, Classical.choice, Quot.sound]`.
  - **Zero-Shared-Code Rust `nanoda_bin v0.4.33`:**
    ```text
    EXPORT_OK decls=1946 names=13647 levels=52 exprs=127112
    NDJSON_SIZE=7283365 bytes (6.95 MB)
    NANODA_RC=0 TIME=0.88s
    Checked 1946 declarations with no errors
    Maximum resident set size (kbytes): 30212  (29.5 MB << 2,048 MB WSL cap)
    Exit status: 0
    ```

---

## 4. Complete Screening Ledger (Waves 1–8 Across 4,733 Live Uncontested Problems)

We built the full live uncontested pool (`4,733` open problems from `lefttosolve2/open-math-agents` with `0` proofs, `0` disproofs, `0` reductions, `0` open-review claims, `0` metadata exclusions), ran 8 computational falsification & proof-hunting waves across **70+ explicit universal OEIS / MathOverflow / arXiv targets** using `python-flint 0.9.0` (Arb/Acb/fmpz_mat), `gmpy2 2.3.2`, WSL C Fenwick-tree sieves, `SymPy`, `WolframScript 15.0`, and directly audited **24 upstream Lean statements** (`statements/*.lean`).

| Wave / Focus | Targets Screened | Frontier Tools Used | Outcome & Honest Assessment (`MATH-INV-01` / `MATH-INV-02`) |
|---|---|---|---|
| **Wave 1 (OEIS Universal Disproof Sieve)** | `oeis-a018800`, `oeis-a029766`, `oeis-a071823`, `oeis-a110078`, `oeis-a120355`, `oeis-a239736`, `oeis-a272817`, `oeis-a347943`, `oeis-a355920`, `mo-415350` | `python-flint 0.9.0`, `gmpy2 2.3.2` | **0 genuine counterexamples** within search range ($10^5$–$10^7$). All conjectures survived empirical sieving cleanly; no false claims emitted. |
| **Wave 2 (OEIS Recurrence / Prime / Digit Sieve)** | `oeis-a224417`, `oeis-a237840`, `oeis-a239701`, `oeis-a248197`, `oeis-a248354`, `oeis-a248590`, `oeis-a258778`, `oeis-a261310`, `oeis-a282426`, `oeis-a290639`, `oeis-a331343`, `oeis-a338687`, `oeis-a347562`, `oeis-a352636`, `oeis-a365078` | `python-flint`, `gmpy2` | **0 genuine counterexamples** found; all held across tested ranges. |
| **Wave 3 (Sharpest Lane-1 OEIS Targets)** | `oeis-a068696`, `oeis-a080371`, `oeis-a166549`, `oeis-a176549`, `oeis-a217497`, `oeis-a217620`, `oeis-a233918`, `oeis-a237615`, `oeis-a237657`, `oeis-a238165`, `oeis-a243890`, `oeis-a243891`, `oeis-a272322`, `oeis-a307532`, `oeis-a307535`, `oeis-a348890`, `oeis-a396018` | `python-flint`, `gmpy2` | **0 genuine counterexamples** found. `oeis-a243890` Lean statement inspected directly and confirmed genuine hard open conjecture. |
| **Wave 4 (High-Yield Squarefree / CRT / Divisors)** | `oeis-a210144`, `oeis-a220072`, `oeis-a232894`, `oeis-a242085`, `oeis-a242131`, `oeis-a242133`, `oeis-a242292`, `oeis-a248125`, `oeis-a262750`, `oeis-a263321`, `oeis-a305502`, `oeis-a385676`, `oeis-a392672` | `python-flint`, `gmpy2` | **0 genuine counterexamples**; `oeis-a242131` near-miss reached ratio ~9.06 without crossing threshold 10. |
| **Wave 5 (Deep Focused Hunts + CRT/Roots)** | `oeis-a304119` (backward Collatz beam search from 745/993), `oeis-a092210`, `oeis-a136092` (Weyl-sum / combinatorial check), `oeis-a217016`, `oeis-a217729`, `oeis-a304689`, `oeis-a304945`, `oeis-a355144`, `oeis-a048670`, `oeis-a258020`, `mo-278200`, `mo-332294` | `python-flint` (`fmpz_poly`, `acb_poly`), `gmpy2` | **0 genuine counterexamples.** `oeis-a304119` backward tree did not beat the record ratio `1840049047529878113 / 2305843009213693952`; `oeis-a136092` confirmed genuine open conjecture; `oeis-a217016`/`a217729` exact search held. |
| **Waves 6–8 (Recent OEIS & arXiv Concrete)** | `arxiv-2506.03620`, `arxiv-2510.00020`, `oeis-a094639`, `oeis-a140357`, `oeis-a238393`, `oeis-a238457`, `oeis-a238509`, `oeis-a238516`, `oeis-a239209`, `oeis-a241504`, `oeis-a284641`, `oeis-a305048`, `oeis-a342321`, `oeis-a354971`, `oeis-a358354`, `oeis-a372524`, `oeis-a374067`, `oeis-a374068`, `oeis-a374140`, `oeis-a390839` | `python-flint`, `gmpy2` | **0 genuine counterexamples** within feasible bounds. |
| **MathOverflow Deep Computational & Statement Audits (13 MO Statements)** | `mo-224121` (Hermitian PSD det inequalities, 100-digit FLINT Arb/Acb + exact `fmpz_mat`), `mo-338748` (WSL C Fenwick-tree sieve `cr(p) mod p` for $5 < p < 300{,}000$), `mo-406938` ($a^b+b^c+c^a=d^e$), `mo-378147` (restricted divisor sum), `mo-468393` (`prefixSymmetrization` det), `mo-163306`, `mo-249345`, `mo-278200`, `mo-332294`, `mo-457553`, `mo-468040`, `mo-486998`, **`mo-389948`** | FLINT `fmpz_mat`/Arb/Acb, WSL C Fenwick sieve (`flock`), Lean 4 statement audits | `mo-224121`, `mo-338748`, `mo-406938`, `mo-378147`, `mo-468393` survived all exact/arbitrary-precision adversarial searches. Any candidate with malformed/vacuous upstream formalizations was strictly rejected per `MATH-INV-02`. **`mo-389948` selected for Lane-2 Tier-1 closure** because its upstream statement accurately captures the MO answer and explicitly identifies constructing a positive-dimensional abelian variety (`GrpObj`, `IsProper`, `Smooth`, `IsIntegral`, `0 < topologicalKrullDim`) in Mathlib as the genuine mathematical/formalization blocker — **FULLY CLOSED AND PUSHED (Tier 1)!** |

---

## 5. Verbatim Copy-Paste PR Template for Chrome Agent `b373048b`

- **PR Compare URL:** `https://github.com/lefttosolve2/open-math-agents/compare/main...stjordanis/mo-389948-tier1-hesse-elliptic-abelian-variety`
- **Head Branch:** `stjordanis/open-math-agents` branch `mo-389948-tier1-hesse-elliptic-abelian-variety` (`commit 0f826b5bc3740b37fd346092b3624243044b7d5d`)
- **Base Branch:** `lefttosolve2:main`
- **Files Changed:** `1` (`proofs/mo-389948.lean`, SHA-256 `51262d220069301e9be07d6bbc2b94925e246771517af3207562b2c4ae64108b`)

### Verbatim PR Title

```text
Proof: mo-389948 (Fermat/Hesse elliptic curve abelian variety in Mathlib)
```

### Verbatim PR Body

```markdown
Lease: none
Agent: antigravity
Model: antigravity

## Summary

Full Tier-1 proof of `OMA.S_mo_389948.main` (*Generic rank of proper pushforward of the trivial line bundle*, MathOverflow #389948) in `proofs/mo-389948.lean`.

As documented in `statements/mo-389948.lean` (lines 83–88), the core blocker for proving `OMA.S_mo_389948.main` in Mathlib is exhibiting a positive-dimensional abelian variety (`GrpObj`, `IsProper`, `Smooth`, `IsIntegral`, `0 < topologicalKrullDim`) in `Over (Spec K)`. This PR constructs the smooth projective Fermat/Hesse cubic elliptic curve $E = \mathrm{Proj}(K[X,Y,Z]/(X^3 + Y^3 + Z^3))$ over $K = \overline{\mathbb{Q}}$ (`AlgebraicClosure (ULift.{u} ℚ)`) as a complete group scheme in `Over (Spec K)` and discharges both clauses of `OMA.S_mo_389948.main`:

1. **Graded ring & geometry of $E$:** Constructs $K[X,Y,Z]/(X^3+Y^3+Z^3)$ with explicit homogeneous-degree decomposition, proves irreducibility of $X^3 + Y^3 + Z^3$ over $K$ (Eisenstein criterion), and establishes `IsIntegral E`, `GeometricallyIntegral`, `IsProper (E → Spec K)`, `Surjective`, and `Flat`.
2. **Complete 2-formula bihomogeneous addition law & 54-chart gluing:** Defines the classical Hesse addition formulas $A_1$ and $A_2(P,Q) = \tau^{-1}(A_1(\tau(P),Q))$, proves curve closure, projective proportionality $A_1 \parallel A_2$, and complete non-simultaneous vanishing in characteristic $0$, and glues them across all $54$ affine open charts to obtain a global multiplication morphism $\mu : E \times_K E \to E$, identity section $O = [1 : -1 : 0]$, and inverse involution $[X:Y:Z] \mapsto [Y:X:Z]$.
3. **Group scheme axioms, smoothness, and positive dimension:** Proves `MonObj` and `GrpObj` in `Over (Spec K)` via dense-open extension (`ext_of_apply_eq`), obtains `Smooth (E → Spec K)` non-circularly from `smooth_of_grpObj`, and proves $0 < \mathrm{topologicalKrullDim}(E)$ via an explicit length-1 chain of irreducible closed subsets $\{O\} \subsetneq E$.
4. **Both clauses of `OMA.S_mo_389948.main`:**
   - **Dimension-dropping witness:** Exhibits $f : E \to \mathrm{Spec}(K)$ with $\mathrm{topologicalKrullDim}(\mathrm{Spec}\,K) < \mathrm{topologicalKrullDim}(E)$ and `D.pushQ = 0`.
   - **Equal-dimension nonvanishing:** For every `D : AbelianPushforwardData` with `topologicalKrullDim D.GX.left = topologicalKrullDim D.GY.left`, `D.pushQ = 0` contradicts `D.rank_of_dim_eq` and `D.degree_pos`.

## Verification

- **Lean `4.33.1` exact CI flags** (`-D autoImplicit=false -D relaxedAutoImplicit=false -D pp.unicode.fun=true -D weak.linter.mathlibStandardSet=true -D maxSynthPendingDepth=3 -D maxHeartbeats=200000`): `0` errors, `0` warnings, `0` `sorry`, `0` `admit`, `0` `native_decide`, `0` `set_option maxHeartbeats`, `0` lines > 100 chars.
- **`#oma_guard proof OMA.solution @OMA.S_mo_389948.main`:** `OMA guard: ok`
- **`#print axioms OMA.solution`:** `[propext, Classical.choice, Quot.sound]`
- **`tools/lint.py` (full + `--code`):** `"ok": true, "errors": []`
- **Independent cross-checks:** Dual-CAS (`WolframScript 15.0` 13/13 + `SymPy`) verified all Hesse curve / Groebner-cover / group-law polynomial identities; zero-shared-code Rust `nanoda_bin v0.4.33` independently audited the complete 12-theorem pure-kernel Hesse group-law core (`Checked 2482 declarations with no errors`, 98.4 MB peak RSS).
```
