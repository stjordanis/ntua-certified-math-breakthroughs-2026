# Wave-72O Dual-Kernel Lean `4.33.1` + Rust `nanoda_bin` Tier-2 Spectral, Convex-Analytic, Bohemian Endpoint-Extremality, & Infinite-Family Formalization of the Fallat–Xing Rank-Two Spread Conjecture (`FormalConjectures/Arxiv/2510.15919/SymmetricSpread.lean`)

> ## :warning: Strict Epistemic Classification (`MATH-INV-01` & 6-Channel R65+ Novelty) — Read First
>
> - **Tier 2 Structural, Spectral, Convex-Analytic, & Infinite-Family Advance — General Fallat–Xing Conjecture (`Arxiv.«2510.15919».fallat_xing`) Remains STRICTLY OPEN:** This module (`#280`, namespace `Arxiv.«2510.15919».Track15`) does **NOT** resolve the full open conjecture `∀ n ≥ 2, ∀ a < b, HasRankTwoMaximizer n a b` in general dimension or for arbitrary asymmetric intervals `[a, b]`. Instead, it delivers a **100% 6-channel R65+-clean, dual-kernel machine-checked Lean `4.33.1` + zero-shared-code Rust `nanoda_bin v0.4.33` Tier-2 certification** (`31` public theorems, `42` total proved declarations, `0` `sorry`, `0` `native_decide`, `0` `set_option`, `0` third-party Lean 4 formalizations of `fallat_xing` worldwide):
>   1. **Verbatim Definitional Alignment (`fallatXing_statement_align`):** Establishes exact `rfl` alignment with live `FormalConjectures/Arxiv/2510.15919/SymmetricSpread.lean` (`6c1210edb4`), independently confirmed via external literal-paste `rfl` checks on `@spread`, `@HasRankTwoMaximizer`, and `FallatXingConjecture` (`rc = 0`, `3.60 s`, `0` warnings).
>   2. **Core Spectral Spread API, Rayleigh Bounds, Symmetries, & Convexity:** Proves eigenvector membership (`mem_range_eigenvalues_of_mulVec`), Rayleigh quotient sandwich (`rayleigh_mem_Icc_eigenvalues`, `rayleigh_sub_le_spread`), negation/scaling/identity-shift/permutation-conjugation invariances (`spread_neg`, `spread_smul`, `spread_add_scalar_one`, `spread_submatrix_perm`), and convexity of `spread` on Hermitian matrices (`spread_convex`).
>   3. **Bohemian Endpoint-Extremality Reduction (`exists_endpoint_ge_spread`, `hasRankTwoMaximizer_iff_bohemian`):** Proves via convexity induction that every real symmetric `A ∈ [a, b]^{n × n}` has spread bounded above by some symmetric `{a, b}`-valued Bohemian matrix, reducing `HasRankTwoMaximizer n a b` to endpoint matrices, together with exact positive-scaling and interval-negation equivalences (`hasRankTwoMaximizer_scale_pos`, `hasRankTwoMaximizer_neg`).
>   4. **Mirsky–Schur–Frobenius Trace-Centered Spread Ceiling (`sum_sq_eigenvalues_eq_frobenius_sq`, `mirsky_trace_centered_bound`, `spread_le_sqrt_two_mul_frobenius`, `spread_le_box_mirsky`):** Certifies `n * (spread hA)^2 ≤ 2 * n * ‖A‖_F^2 - 2 * (tr A)^2` and the universal box ceiling `spread hA ≤ √2 * n * max |a| |b|`.
>   5. **General Two-Block Rank-Two Family & Infinite/Exact Unconditional Resolutions:** Constructs `twoBlockMat n p x y z`, certifies exact rank `2` (`twoBlockMat_rank_eq_two`) and general spread lower bound `√((p*x - (n-p)*z)^2 + 4*p*(n-p)*y^2) ≤ spread` (`twoBlockMat_spread_ge`), and unconditionally resolves:
>      - **ALL even orders `n = 2 * m` (`m ≥ 1`) on every symmetric interval `[-c, c]` (`c > 0`)** (`fallat_xing_even_symmetric_interval`, attaining the exact Mirsky ceiling `√2 * (2 * m) * c` in `spread_even_symmetric_maximizer`),
>      - **Order `n = 3` on every symmetric interval `[-c, c]` (`c > 0`)** (`fallat_xing_three_symmetric_interval`, exact sharp maximum `√17 * c` via Bohemian endpoint extremality and exact 4-class characteristic-polynomial classification),
>      - **All odd orders `n = 2 * m + 1` (`m ≥ 1`)** explicit rank-two lower bound `√(2 * n^2 - 1) * c` (`odd_symmetric_rank_two_lower_bound`, within `O(1/n)` of the Mirsky ceiling), plus a self-contained proof of `fallat_xing_order_two` (`n = 2`).
> - **Scholarly Literature & Honest Prior-Art Attribution (`2026-12-29`, `R73-N1` Disclosure):**
>   - **S. M. Fallat & Y. Xing** (*Linear Multilinear Algebra* **60**, 2012, 1391–1407, Conjecture 2.7), **N. J. Calkin, R. M. Corless, L. Gonzalez-Vega, J. R. Sendra, & J. Sendra** (*On the maximal spread of symmetric Bohemian matrices*, `arXiv:2510.15919`, 2025 — which establishes `2 ≤ n ≤ 7` on `[a, 1]` informally in §8), and **L. Mirsky** (*Mathematika* **3**, 1956, 127–130).
>   - **Live Upstream & GitHub Status (`R73-N1`):** On live `google-deepmind/formal-conjectures` `main` (`6c1210edb4`, `2026-12-29`), `FormalConjectures/Arxiv/2510.15919/SymmetricSpread.lean` keeps `fallat_xing` `@[category research open, AMS 15]` (with `0` proof/bound PRs on `formal-conjectures`, `0` files/issues/PRs on `lefttosolve2/open-math-agents`, `0` global GitHub `.lean` hits, and `0 / 399` archive overlap) while already including `@[category research solved, AMS 15] fallat_xing.variants.order_two` (`n = 2`) by **The Formal Conjectures Authors**, which is explicitly credited here; the genuinely new machine-checked formalizations in `#280` are the general Bohemian endpoint reduction, Mirsky trace-centered bound, all even orders `n = 2 * m`, order `n = 3` on `[-c, c]`, and odd-order `√(2n² - 1) * c` rank-two lower bounds.

---

## 1. Artifact Manifest & Dual-Kernel Audit Summary (`#280`)

| Field | Exact Value |
| :--- | :--- |
| **Standalone Lean `4.33.1` Module (`#280`)** | [`SymmetricSpreadConjecture.lean`](SymmetricSpreadConjecture.lean) |
| **Bit-Identical SHA-256 (Unix LF)** | `bbf125406f86dc503b144e4cfdf6a7c81db58742e7c765db9fb1dd0fde7e3232` |
| **Size & Declarations** | `1,449` total lines (`1,389` non-empty, `1,295` code) · `73,004` bytes (`71.29` KiB) · **`42` proved declarations** (`31` public `theorem`s + `11` private `lemma`s) + `5` `def`s (`4` public + `1` private) |
| **Forbidden-Token Audit (raw & comment-stripped)** | `0` hits across all `14` tokens (`sorry`, `admit`, `native_decide`, `Lean.ofReduceBool`, `Lean.trustCompiler`, `set_option`, `axiom`, `unsafe`, `implemented_by`, `extern`, `partial`, `opaque`, `sorryAx`, `answer(`), `0` CRLF / `0` CR |
| **Live Upstream Verbatim Check (`6c1210edb4`)** | Character-for-character match AND independent kernel `rfl` definitional equality on `@spread`, `@HasRankTwoMaximizer`, and `FallatXingConjecture` (`rc = 0`, `3.60 s`, `0` warnings) |
| **Engine 1: Lean `4.33.1` C++ Kernel** | `lean -D autoImplicit=false -D relaxedAutoImplicit=false -D pp.unicode.fun=true -D warningAsError=true -D maxHeartbeats=400000` → **`EXIT=0`**, **`0` errors**, **`0` warnings**, **`0` bytes output** (`32.17 s` isolated off-host Linux cloud CPU container; `.olean` SHA-256 `15c44aae...`) |
| **Axiom Audit (`#print axioms`, `31/31` public theorems)** | [`axioms_audit.txt`](axioms_audit.txt): strictly `⊆ {propext, Classical.choice, Quot.sound}` (`0` disallowed) |
| **Engine 2: Rust `nanoda_bin v0.4.33`** | `EXPORT_OK decls=36094 names=215693 levels=2014 exprs=3721036` (`213,082,560` B, SHA-256 `59e6fd9d...`) → **`Checked 36094 declarations with no errors`** (`37.05 s`, `275,256` KiB = `268.80` MiB peak RSS, `exit_status=0`, `unpermitted_axiom_hard_error=true`) |
| **Standalone Zero-Float `-O`-Safe Verifier (`0` AST `assert`s)** | [`verify_symmetric_spread.py`](verify_symmetric_spread.py): checks SHA-256, 14-token hygiene, `31` public theorems, exhaustive 64-matrix `3×3` `{-1, 1}` charpoly classification, even-order Mirsky saturation (`m = 1..10`), odd-order discriminants (`m = 1..10`), and rational order-2 sharpness |
| **Receipts** | [`dual_kernel_receipt.json`](dual_kernel_receipt.json) · [`nanoda_console.txt`](nanoda_console.txt) |

---

## 2. Independent Verification

```bash
# 1. Pure-Python zero-float -O verification (0 asserts, hygiene + exact integer/rational spread checks):
python3 -B -O lean4_modules/55_wave72_arxiv2510_symmetric_spread/verify_symmetric_spread.py

# 2. Strict Lean 4.33.1 kernel compilation:
lake env lean -D autoImplicit=false -D relaxedAutoImplicit=false -D pp.unicode.fun=true \
  -D warningAsError=true -D maxHeartbeats=400000 \
  lean4_modules/55_wave72_arxiv2510_symmetric_spread/SymmetricSpreadConjecture.lean
```

**Credit & Attribution:** Mathematical conjecture & literature: **S. M. Fallat & Y. Xing** (2012), **N. J. Calkin, R. M. Corless, L. Gonzalez-Vega, J. R. Sendra, & J. Sendra** (`arXiv:2510.15919`, 2025), and **L. Mirsky** (1956). Upstream Lean conjecture file (including `fallat_xing.variants.order_two` for `n = 2`): **The Formal Conjectures Authors** (`google-deepmind/formal-conjectures`, `FormalConjectures/Arxiv/2510.15919/SymmetricSpread.lean`). Dual-kernel Lean `4.33.1` + Rust `nanoda_bin v0.4.33` formalization & certification: **Stylianos Iordanis**, Ph.D. Candidate & Researcher, Laboratory for Maritime Transport (LMT), National Technical University of Athens (NTUA · `stjordanis@mail.ntua.gr`, ORCID `0000-0002-1217-5591`).
