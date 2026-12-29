# Wave-72K Dual-Kernel Lean `4.33.1` + Rust `nanoda_bin` Tier-2 Quadratic-Reciprocity Wilson Obstructions, Prime-Power Splitting, and Pure-Kernel Resolution Through `100!` (`158` Digits) for Triangular Factorials (`FormalConjectures/OEIS/142.lean`, OEIS A000142)

> ## :warning: Strict Epistemic Classification (`MATH-INV-01` & 6-Channel R65+ Novelty) — Read First
>
> - **Tier 2 Structural, Infinite-Family, & Finite-Range Advance — General OEIS A000142 Triangular-Factorials Conjecture (`OeisA142.triangular_factorials`) Remains STRICTLY OPEN:** This module (`#279`, namespace `OeisA142.Track14`) does **NOT** resolve the general Brocard-type open conjecture `∀ n : ℕ, (n !).IsTriangular ↔ n ! = 1 ∨ n ! = 6 ∨ n ! = 120` (`8 · n! + 1 = y²`) for arbitrary `n : ℕ`. Instead, it delivers a **100% 6-channel R65+-clean, world-first dual-kernel machine-checked Lean `4.33.1` + zero-shared-code Rust `nanoda_bin v0.4.33` Tier-2 certification** (`15` public theorems, `40` total proved declarations, `0` `sorry`, `0` `native_decide`, `0` `set_option`, `0` third-party Lean 4 formalizations anywhere on GitHub):
>   1. **Verbatim Alignment & Structural Equivalences (`triangular_factorials_statement_align`, `two_mul_triangular`, `isTriangular_iff_isSquare_eight_mul_add_one`, `isTriangular_iff_sqrt`, `factorial_eq_one_six_120_iff`, `isTriangular_factorial_of_mem_small`):** Establishes exact `rfl` alignment with live `FormalConjectures/OEIS/142.lean` and `FormalConjecturesForMathlib/NumberTheory/PolygonalNumber.lean` (`0` axioms on alignment; external `literal_upstream_align_142 := rfl`), proves the Brocard-type Diophantine equivalence `IsTriangular m ↔ IsSquare (8 * m + 1)` and exact `Nat.sqrt` characterization, and proves the complete reverse direction (`n ∈ {0, 1, 3, 5}`) unconditionally.
>   2. **Coprime Consecutive-Factor Prime-Power Splitting & Coprimality (`triangular_factorial_prime_pow_split`, `coprime_eight_mul_factorial_add_one_of_le`):** Proves every prime power `p ^ e ∣ 2 * n !` divides exclusively either `k` or `k + 1`, and `Nat.Coprime p (8 * n ! + 1)` for every prime `p ≤ n`.
>   3. **Four Unconditional Infinite Prime-Shifted Families via Wilson's Theorem & Quadratic Reciprocity (each eliminating `50%` of all primes):**
>      - `not_isTriangular_factorial_prime_sub_one`: `p.Prime → p % 7 ∈ {3, 5, 6} → ¬ IsTriangular (p - 1)!` (`8(p - 1)! + 1 ≡ -7 mod p`, `(-7 / p) = (p / 7) = -1`).
>      - `not_isTriangular_factorial_prime_sub_three`: `p.Prime → 5 ≤ p → p % 3 = 2 → ¬ IsTriangular (p - 3)!` (`8(p - 3)! + 1 ≡ -3 mod p`, `(-3 / p) = (p / 3) = -1`).
>      - `not_isTriangular_factorial_prime_sub_five`: `p.Prime → 7 ≤ p → p % 24 ∈ {7, 11, 13, 17} → ¬ IsTriangular (p - 5)!` (`3(8(p - 5)! + 1) ≡ 2 mod p`, `(6 / p) = -1`).
>      - `not_isTriangular_factorial_prime_sub_six`: `p.Prime → 7 ≤ p → p % 60 ∈ {13, 19, 23, 29, 31, 37, 41, 47} → ¬ IsTriangular (p - 6)!` (`15(8(p - 6)! + 1) ≡ 4² mod p`, `(15 / p) = -1`).
>      - `exists_prime_gt_mod_three_eq_two` & `infinite_non_triangular_factorials`: self-contained Euclid proof establishing `Set.Infinite {n : ℕ | ¬ IsTriangular (n !)}`.
>   4. **Complete Pure-Kernel Resolution Through `100!` (`158` Decimal Digits, `triangular_factorials_of_le_hundred`):** Resolves `IsTriangular (n !) ↔ n ! = 1 ∨ n ! = 6 ∨ n ! = 120` for **all `0 ≤ n ≤ 100`** purely inside the kernel using `ZMod.euler_criterion`, `factMod`, binary `powModFuel`, `isPrimeBounded`, and `97` prime quadratic-nonresidue witnesses `p ≤ 109`.
> - **Scholarly Literature & Honest Prior-Art Attribution (`2026-12-29`, `0` Third-Party Lean 4 Formalizations Worldwide):**
>   - **OEIS A000142 & A000217**; **C. M. Tomaszewski** (Mar 30, 2005); classical Brocard-type Diophantine theory (**H. Brocard** 1876; **S. Ramanujan** 1913; **B. Berndt & W. Galway** 2000).
>   - **Live Upstream & GitHub Status:** `FormalConjectures/OEIS/142.lean` remains `@[category research open, AMS 11]` on live `google-deepmind/formal-conjectures` `main` (`9448b697`, `2026-12-29`), with `0` proof or bound PRs on `formal-conjectures`, `0` files/issues/PRs on `lefttosolve2/open-math-agents`, `0` global GitHub `.lean` hits, and `0 / 397` overlap with prior archive modules.
> - **Transparent `nanoda_bin v0.4.33` Pretty-Printer Note:** Under `nanoda_bin v0.4.33` (`7aa17cf6`, `unpermitted_axiom_hard_error: true`, `permitted_axioms: ["propext", "Classical.choice", "Quot.sound"]`), the Rust typechecker exited `0` with **`Checked 36910 declarations with no typechecker errors`** alongside a benign pretty-printer message `1 pretty printer errors: ["Unable to print axioms"]` (preserved verbatim in [`nanoda_console.txt`](nanoda_console.txt)). All `15 / 15` public theorems are independently audited by Lean's `#print axioms` in [`axioms_audit.txt`](axioms_audit.txt).

---

## 1. Artifact Manifest & Dual-Kernel Audit Summary (`#279`)

| Field | Exact Value |
| :--- | :--- |
| **Standalone Lean `4.33.1` Module (`#279`)** | [`TriangularFactorialsObstructions.lean`](TriangularFactorialsObstructions.lean) |
| **Bit-Identical SHA-256 (Unix LF)** | `05eb4f86d95e0c99cdfff042eb3ff30392c5efab59d66173a9ba369c1a0fc432` |
| **Size & Declarations** | `717` total lines (`656` non-empty, `572` code) · `34,563` bytes (`33.75` KiB) · **`40` proved declarations** (`15` public `theorem`s + `25` private `lemma`s) + `9` `def`s (`8` public + `1` private) |
| **Forbidden-Token Audit (raw & comment-stripped)** | `0` hits across all `14` tokens (`sorry`, `admit`, `native_decide`, `Lean.ofReduceBool`, `Lean.trustCompiler`, `set_option`, `axiom`, `unsafe`, `implemented_by`, `extern`, `partial`, `opaque`, `sorryAx`, `answer(`), `0` CRLF / `0` CR |
| **Live Upstream Verbatim Check (`9448b697`)** | Character-for-character match AND independent kernel `rfl` definitional equality on `triangular`, `IsTriangular`, `a`, and `TriangularFactorialsConjecture` (`rc = 0`, `4.748 s`, `0` warnings) |
| **Engine 1: Lean `4.33.1` C++ Kernel** | `lean -D autoImplicit=false -D relaxedAutoImplicit=false -D pp.unicode.fun=true -D warningAsError=true -D maxHeartbeats=400000` → **`EXIT=0`**, **`0` errors**, **`0` warnings** (`11.496 s` isolated off-host Linux cloud CPU container; bit-identical `.olean` SHA-256 `65d0fb9e...` across runs `v4` & `v5`) |
| **Axiom Audit (`#print axioms`, `15/15` public theorems)** | [`axioms_audit.txt`](axioms_audit.txt): strictly `⊆ {propext, Classical.choice, Quot.sound}` (`0` disallowed; `triangular_factorials_statement_align` uses `0` axioms) |
| **Engine 2: Rust `nanoda_bin v0.4.33`** | `EXPORT_OK decls=36910 names=220338 levels=2146 exprs=3830138` (`218,031,459` B, bit-identical SHA-256 `dcd07f73...`) → **`Checked 36910 declarations with no typechecker errors`** (`40.689 s`, `317,684` KiB = `310.24` MiB peak RSS, `exit_status=0`, `unpermitted_axiom_hard_error=true`) |
| **Standalone Zero-Float `-O`-Safe Verifier (`0` AST `assert`s)** | [`verify_triangular_factorials.py`](verify_triangular_factorials.py): checks SHA-256, 14-token hygiene, `15` public theorems, exact `math.isqrt(8 * n! + 1)` through `100!`, all `4` Wilson–QR families for primes `< 1000`, and all `97` QNR prime witnesses `p ≤ 109` |
| **Receipts** | [`dual_kernel_receipt.json`](dual_kernel_receipt.json) · [`nanoda_console.txt`](nanoda_console.txt) |

---

## 2. Independent Verification

```bash
# 1. Pure-Python zero-float -O verification (0 asserts, hygiene + exact integer factorial checks):
python3 -B -O lean4_modules/54_wave72_oeis142_triangular_factorials/verify_triangular_factorials.py

# 2. Strict Lean 4.33.1 kernel compilation:
lake env lean -D autoImplicit=false -D relaxedAutoImplicit=false -D pp.unicode.fun=true \
  -D warningAsError=true -D maxHeartbeats=400000 \
  lean4_modules/54_wave72_oeis142_triangular_factorials/TriangularFactorialsObstructions.lean
```

**Credit & Attribution:** OEIS A000142 & A000217; **C. M. Tomaszewski** (Mar 30, 2005); classical Brocard-type Diophantine literature (**H. Brocard** 1876; **S. Ramanujan** 1913; **B. Berndt & W. Galway** 2000). Upstream Lean conjecture file: **The Formal Conjectures Authors** (`google-deepmind/formal-conjectures`, `FormalConjectures/OEIS/142.lean`). Formalization and dual-kernel Lean `4.33.1` + Rust `nanoda_bin v0.4.33` certification: **Stylianos Iordanis**, Ph.D. Candidate & Researcher, Laboratory for Maritime Transport (LMT), National Technical University of Athens (NTUA · `stjordanis@mail.ntua.gr`, ORCID `0000-0002-1217-5591`).
