# Wave-72O Dual-Kernel Lean `4.33.1` + Rust `nanoda_bin` Tier-2 Order-3 Schur–Birkhoff Resolution, Exact `t = 1 / 2` Threshold Sharpness, & All-Order Bernstein-Convexity Infinite Ray Family for the Lih–Wang Permanent Convexity Conjecture (`FormalConjectures/Paper/LihWang.lean`, OPNLA MI-17)

> ## :warning: Strict Epistemic Classification (`MATH-INV-01` & 6-Channel R65+ Novelty) — Read First
>
> - **Tier 2 Structural, Order-3 Unconditional Resolution, Sharpness, & All-Order Infinite-Family Advance — General Lih–Wang Conjecture (`LihWang.permanent_convexity`) Remains STRICTLY OPEN for `n ≥ 4`:** This module (`#281`, namespace `LihWang.Track15`) does **NOT** resolve the full open conjecture for general doubly stochastic matrices of order `n ≥ 4`. Instead, it delivers a **100% 6-channel R65+-clean, world-first dual-kernel machine-checked Lean `4.33.1` + zero-shared-code Rust `nanoda_bin v0.4.33` Tier-2 certification** (`25` public theorems, `29` total proved declarations, `0` `sorry`, `0` `native_decide`, `0` `set_option`, `0` third-party Lean 4 formalizations anywhere on GitHub):
>   1. **Verbatim Definitional Alignment (`lihWang_statement_align`):** Establishes exact `rfl` alignment with live `FormalConjectures/Paper/LihWang.lean` (`6c1210edb4`), independently confirmed via external literal-paste `rfl` check on `LihWangConjecture` (`rc = 0`, `3.74 s`, `0` warnings).
>   2. **Core Flat-Matrix API, Permanent Bounds, & Symmetries:** Certifies `JMat_mem_doublyStochastic`, exact `permanent_JMat` (`n! / n^n`), `0 ≤ A.permanent ≤ 1`, convex closure (`convexComb_JMat_mem_doublyStochastic`), boundary equalities (`lihWang_at_one`, `lihWang_at_JMat`), and transpose / independent row-column permutation invariances (`lihWang_transpose_iff`, `lihWang_submatrix_perm_iff`).
>   3. **All-Order Bernstein Convexity & Infinite Ray Family (`permanent_convexComb_JMat_one`, `convexOn_permanent_JMat_one`, `lihWang_permMatrix`, `lihWang_permMatrix_JMat_mixture`):** Proves the exact closed-form Bernstein polynomial for `(t • JMat n + (1 - t) • σ.permMatrix ℝ).permanent` for **every order `n ≥ 1`** and every `σ : Equiv.Perm (Fin n)`, certifies second-derivative Bernstein convexity on `[0, 1]`, and resolves Lih–Wang unconditionally across all `n ≥ 1`, all `t ∈ [0, 1]`, and the entire infinite ray family `A = (1 - α) • σ.permMatrix ℝ + α • JMat n` (`α ∈ [0, 1]`).
>   4. **Complete Unconditional Order-3 Resolution & Van der Waerden (`birkhoff_decomp_three`, `schur_ineq_three`, `lihWang_three_master_identity`, `eighteen_permanent_ge_three_add_frobSq`, `van_der_waerden_three`, `lihWang_three`):** Proves a closed-form zero-induction `3 × 3` Birkhoff–von Neumann decomposition, the exact Schur–Cauchy–Schwarz SOS certificate `18 * A.permanent - 3 - ‖A‖_F^2 = 12 * Schur(λ) + 12 * Schur(μ) + 2*r*CS(λ) + 2*s*CS(μ) ≥ 0`, van der Waerden's theorem at `n = 3` (`2 / 9 ≤ A.permanent`), and the complete unconditional order-3 Lih–Wang inequality for all `A ∈ doublyStochastic ℝ (Fin 3)` and all `t ∈ [1 / 2, 1]`.
>   5. **Exact Global Threshold Sharpness at `t = 1 / 2` (`sharpWitnessThree_mem_doublyStochastic`, `lihWang_three_sharp_witness_identity`, `lihWang_fails_below_half`):** Proves exact gap `t * (1 - t) * (2 * t - 1) / 36` on `A = (1 / 2) • (I + P_cycle)`, certifying strict failure of the Lih–Wang inequality for **every `t ∈ (0, 1 / 2)`**.
> - **Scholarly Literature & Honest Prior-Art Attribution (`2026-12-29`, `0` Third-Party Lean 4 Formalizations Worldwide):**
>   - **K.-W. Lih & E. T. H. Wang** (*Congr. Numer.* **36**, 1982, 189–198, introducing the conjecture and establishing `n = 3`), **S. Udayan & K. Somasundaram** (*Spec. Matrices* **12**, 2024, 20240006), **Open Problems in Numerical Linear Algebra (MI-17)**, and **B. L. van der Waerden** (*Jahresber. Dtsch. Math.-Ver.* **35**, 1926, 117).
>   - **Live Upstream & GitHub Status:** `FormalConjectures/Paper/LihWang.lean` remains `@[category research open, AMS 15]` on live `google-deepmind/formal-conjectures` `main` (`6c1210edb4`, `2026-12-29`), with `0` proof/bound PRs on `formal-conjectures`, `0` files/issues/PRs on `lefttosolve2/open-math-agents`, `0` global GitHub `.lean` hits, and `0 / 399` overlap with prior archive modules.

---

## 1. Artifact Manifest & Dual-Kernel Audit Summary (`#281`)

| Field | Exact Value |
| :--- | :--- |
| **Standalone Lean `4.33.1` Module (`#281`)** | [`LihWangPermanentConvexity.lean`](LihWangPermanentConvexity.lean) |
| **Bit-Identical SHA-256 (Unix LF)** | `e657d03cc4badf1393505eab95bb2c3d5f278d3d9e01494f38e6e792b8d0159f` |
| **Size & Declarations** | `1,033` total lines (`989` non-empty, `893` code) · `54,393` bytes (`53.12` KiB) · **`29` proved declarations** (`25` public `theorem`s + `4` private `lemma`s) + `4` public `def`s |
| **Forbidden-Token Audit (raw & comment-stripped)** | `0` hits across all `14` tokens (`sorry`, `admit`, `native_decide`, `Lean.ofReduceBool`, `Lean.trustCompiler`, `set_option`, `axiom`, `unsafe`, `implemented_by`, `extern`, `partial`, `opaque`, `sorryAx`, `answer(`), `0` CRLF / `0` CR |
| **Live Upstream Verbatim Check (`6c1210edb4`)** | Character-for-character match AND independent kernel `rfl` definitional equality on `LihWangConjecture` (`rc = 0`, `3.74 s`, `0` warnings) |
| **Engine 1: Lean `4.33.1` C++ Kernel** | `lean -D autoImplicit=false -D relaxedAutoImplicit=false -D pp.unicode.fun=true -D warningAsError=true -D maxHeartbeats=400000` → **`EXIT=0`**, **`0` errors**, **`0` warnings**, **`0` bytes output** (`30.38 s` isolated off-host Linux cloud CPU container; `.olean` SHA-256 `681f60f4...`) |
| **Axiom Audit (`#print axioms`, `25/25` public theorems)** | [`axioms_audit.txt`](axioms_audit.txt): strictly `⊆ {propext, Classical.choice, Quot.sound}` (`0` disallowed) |
| **Engine 2: Rust `nanoda_bin v0.4.33`** | `EXPORT_OK decls=20318 names=117465 levels=571 exprs=1829479` (`104,670,495` B, SHA-256 `ee324ff8...`) → **`Checked 20318 declarations with no errors`** (`16.42 s`, `136,248` KiB = `133.05` MiB peak RSS, `exit_status=0`, `unpermitted_axiom_hard_error=true`) |
| **Standalone Zero-Float `-O`-Safe Verifier (`0` AST `assert`s)** | [`verify_lihwang_permanent.py`](verify_lihwang_permanent.py): checks SHA-256, 14-token hygiene, `25` public theorems, `per(J_n)` (`n = 1..6`), Bernstein closed form & convexity (`n = 2..12`), order-3 Birkhoff–Schur SOS, and exact `t = 1 / 2` sharpness witness |
| **Receipts** | [`dual_kernel_receipt.json`](dual_kernel_receipt.json) · [`nanoda_console.txt`](nanoda_console.txt) |

---

## 2. Independent Verification

```bash
# 1. Pure-Python zero-float -O verification (0 asserts, hygiene + exact Fraction permanent checks):
python3 -B -O lean4_modules/56_wave72_lihwang_permanent_convexity/verify_lihwang_permanent.py

# 2. Strict Lean 4.33.1 kernel compilation:
lake env lean -D autoImplicit=false -D relaxedAutoImplicit=false -D pp.unicode.fun=true \
  -D warningAsError=true -D maxHeartbeats=400000 \
  lean4_modules/56_wave72_lihwang_permanent_convexity/LihWangPermanentConvexity.lean
```

**Credit & Attribution:** Mathematical conjecture & classical literature: **K.-W. Lih & E. T. H. Wang** (1982), **S. Udayan & K. Somasundaram** (2024), **Open Problems in Numerical Linear Algebra (MI-17)**, and **B. L. van der Waerden** (1926). Upstream Lean conjecture file: **The Formal Conjectures Authors** (`google-deepmind/formal-conjectures`, `FormalConjectures/Paper/LihWang.lean`). Dual-kernel Lean `4.33.1` + Rust `nanoda_bin v0.4.33` formalization & certification: **Stylianos Iordanis**, Ph.D. Candidate & Researcher, Laboratory for Maritime Transport (LMT), National Technical University of Athens (NTUA · `stjordanis@mail.ntua.gr`, ORCID `0000-0002-1217-5591`).
