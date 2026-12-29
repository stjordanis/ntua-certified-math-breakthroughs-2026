# Wave-72Q Dual-Kernel Lean `4.33.1` + Rust `nanoda_bin` Tier-2 Prime-Power Order Lifting, Infinite Cunningham-Family Obstructions, Semiprime Classification, & `c ≤ 10,930,000` Resolution of Composite Wieferich Pseudoprimes (`FormalConjectures/Wikipedia/WieferichPseudoprime.lean`)

> ## :warning: Strict Epistemic Classification (`MATH-INV-01` & 6-Channel R65+ Novelty) — Read First
>
> - **Tier 2 Structural, Infinite-Family, Density, & Finite-Range Advance — General Composite Wieferich Pseudoprime Conjecture (`WieferichPseudoprime.exists_composite_wieferich_pseudoprime`) Remains STRICTLY OPEN:** This module (`#283`, namespace `WieferichPseudoprime.Track16`) does **NOT** resolve the general open question asking whether any composite integer `c > 1` satisfies `c ^ 2 ∣ 2 ^ (c - 1) - 1` (Ordowski's conjecture on OEIS A001220). Instead, it delivers a **100% 6-channel R65+-clean, dual-kernel machine-checked Lean `4.33.1` + zero-shared-code Rust `nanoda_bin v0.4.33` Tier-2 certification** (`26` public theorems, `46` total proved declarations, `0` `sorry`, `0` `native_decide`, `0` `set_option`, `0` third-party Lean 4 formalizations of `WieferichPseudoprime` worldwide):
>   1. **Verbatim Definitional Alignment & Basic Necessary Conditions (`wieferich_pseudoprime_statement_align`, `odd_of_isWieferichNumber`, `fermat_pseudoprime_of_isWieferichNumber`):** Exact `rfl` alignment with live `FormalConjectures/Wikipedia/WieferichPseudoprime.lean` (`6c1210edb4`), independently verified via external literal-paste `rfl` checks (`rc = 0`, `5.350 s`, `0` warnings).
>   2. **Master Higher Prime-Power Order Lifting (`orderOf_two_zmod_prime_pow_eq`, `prime_pow_two_mul_dvd_two_pow_orderOf`, `prime_pow_two_mul_dvd_two_pow_sub_one`, `prime_factor_is_wieferich`, `quartic_wieferich_of_sq_dvd`):** Proves unconditionally that if `c ^ 2 ∣ 2 ^ (c - 1) - 1` and `p ^ k ∣ c` (`p` prime, `k ≥ 1`), then **`orderOf (2 : ZMod (p ^ (2 * k))) = orderOf (2 : ZMod p)`**, forcing `p ^ (2 * k) ∣ 2 ^ (p - 1) - 1` — so every prime factor is a Wieferich prime (`k = 1`) and every repeated prime factor must be a quartic-Wieferich prime (`p ^ 4 ∣ 2 ^ (p - 1) - 1`).
>   3. **Master Valuation-Doubling & Three Infinite Cunningham-Family Obstructions (`not_isWieferichNumber_of_dvd_two_pow_sub_one_val`, `not_isWieferichNumber_mersenne`, `not_isWieferichNumber_two_pow_add_one`, `not_isWieferichNumber_fermat`, `not_isWieferichNumber_wagstaff`):** Unconditionally eliminates `100%` of all Mersenne numbers `2 ^ n - 1` (`n ≥ 2`), `100%` of all `2 ^ n + 1` (`n ≥ 1`, including all Fermat numbers `2 ^ (2 ^ m) + 1`), and `100%` of all Wagstaff numbers `(2 ^ n + 1) / 3` (`n ≥ 3` odd), prime or composite.
>   4. **Exact Semiprime Biconditional Characterization (`isWieferichNumber_mul_iff_of_wieferich_primes`):** For any two distinct Wieferich primes `p ≠ q`, proves `IsWieferichNumber (p * q) ↔ orderOf (2 : ZMod p) ∣ q - 1 ∧ orderOf (2 : ZMod q) ∣ p - 1`.
>   5. **Known Wieferich Primes (`1093`, `3511`) & Complete `{1093, 3511}`-Smooth Elimination (`wieferich_1093`, `wieferich_3511`, `not_cube_wieferich_1093`, `not_cube_wieferich_3511`, `not_isWieferichNumber_1093_mul_3511`, `not_isCompositeWieferichPseudoprime_of_primeFactors_subset_known`):** Rules out ALL composite numbers supported on `{1093, 3511}`.
>   6. **Complete Classification of Wieferich Primes `≤ 10,000`, `93.90%` Prime-Factor Obstruction, `79.22%` Mod-`2310` Density, & Complete Pure-Kernel Resolution Through `10,930,000` (`wieferich_primes_le_ten_thousand`, `not_isWieferichNumber_of_prime_dvd_le_ten_thousand`, `no_composite_wieferich_pseudoprime_le_10930000`, `no_composite_wieferich_pseudoprime_le_ten_million`, `eliminatedResidue2310_card`, `not_isWieferichNumber_of_mod_2310`):** Certifies purely inside the kernel that `{1093, 3511}` are the ONLY Wieferich primes `≤ 10,000` and that **NO composite Wieferich pseudoprime exists up to `10,930,000` (including `≤ 10,000,000`)**.
> - **Scholarly Literature & Honest Prior-Art Attribution (`2026-12-29`):**
>   - **A. Wieferich** (1909), **W. Meissner** (1913, `p = 1093`), **N. G. W. H. Beeger** (1922, `p = 3511`), **R. Crandall, K. Dilcher, & C. Pomerance** (1997), **T. Ordowski** (OEIS A001220, 2016), and **Wikipedia** (*List of unsolved problems in mathematics § Prime numbers*).
>   - **Live Upstream & GitHub Status:** On live `google-deepmind/formal-conjectures` `main` (`6c1210edb4`, `2026-12-29`), `FormalConjectures/Wikipedia/WieferichPseudoprime.lean` keeps `exists_composite_wieferich_pseudoprime` `@[category research open, question, AMS 11]` (with `0` proof/bound PRs on `formal-conjectures`, `0` files/issues/PRs on `lefttosolve2/open-math-agents`, `0` global GitHub `.lean` hits, and `0 / 401` archive overlap), while including two `@[category test, AMS 11]` sanity checks (`wieferich_1093`, `not_wieferich_pseudoprime_341`) by **The Formal Conjectures Authors**, explicitly credited here.

---

## 1. Artifact Manifest & Dual-Kernel Audit Summary (`#283`)

| Field | Exact Value |
| :--- | :--- |
| **Standalone Lean `4.33.1` Module (`#283`)** | [`WieferichPseudoprimeObstructions.lean`](WieferichPseudoprimeObstructions.lean) |
| **Bit-Identical SHA-256 (Unix LF)** | `c5f0adc8a44756a72950485be22ed784ff0cb19b01183a6be731bb5c9e8715c8` |
| **Size & Declarations** | `906` total lines (`839` non-empty, `720` code) · `44,720` bytes (`43.67` KiB) · **`46` proved declarations** (`26` public `theorem`s + `20` private `lemma`s) + `9` `def`s (`5` public + `4` private) |
| **Forbidden-Token Audit (raw & comment-stripped)** | `0` hits across all `14` tokens (`sorry`, `admit`, `native_decide`, `Lean.ofReduceBool`, `Lean.trustCompiler`, `set_option`, `axiom`, `unsafe`, `implemented_by`, `extern`, `partial`, `opaque`, `sorryAx`, `answer(`), `0` CRLF / `0` CR |
| **Live Upstream Verbatim Check (`6c1210edb4`)** | Character-for-character match AND independent kernel `rfl` definitional equality on `ExistsCompositeWieferichPseudoprimeConjecture` (`rc = 0`, `5.350 s`, `0` warnings) |
| **Engine 1: Lean `4.33.1` C++ Kernel** | `lean -D autoImplicit=false -D relaxedAutoImplicit=false -D pp.unicode.fun=true -D warningAsError=true -D maxHeartbeats=400000` → **`EXIT=0`**, **`0` errors**, **`0` warnings**, **`0` bytes output** (`21.050 s` isolated off-host Linux cloud CPU container; `.olean` SHA-256 `29849cc7...`) |
| **Axiom Audit (`#print axioms`, `26/26` public theorems)** | [`axioms_audit.txt`](axioms_audit.txt): strictly `⊆ {propext, Classical.choice, Quot.sound}` (`0` disallowed; `wieferich_pseudoprime_statement_align`: `[propext]`; `fermat_pseudoprime_of_isWieferichNumber`: `[propext, Quot.sound]`; remaining `24`: `[propext, Classical.choice, Quot.sound]`) |
| **Engine 2: Rust `nanoda_bin v0.4.33`** | `EXPORT_OK decls=11193 names=64476 levels=327 exprs=780104` (`44,860,481` B, SHA-256 `ddd409c7...`) → **`Checked 11193 declarations with no typechecker errors`** (`16.269 s`, `250,828` KiB = `244.95` MiB peak RSS, `exit_status=0`, `unpermitted_axiom_hard_error=true`; benign `nanoda_bin v0.4.33` pretty-printer note `"Unable to print axioms"` disclosed verbatim in [`nanoda_console.txt`](nanoda_console.txt)) |
| **Standalone Zero-Float `-O`-Safe Verifier (`0` AST `assert`s)** | [`verify_wieferich_pseudoprime.py`](verify_wieferich_pseudoprime.py): checks SHA-256, 14-token hygiene, `26` public theorems, `1093`/`3511` & non-cubic checks, exhaustive `p ≤ 10,000` Wieferich prime scan, `c ≤ 10,930,000` bound arithmetic, Cunningham families, and `1830 / 2310` density |
| **Receipts** | [`dual_kernel_receipt.json`](dual_kernel_receipt.json) · [`nanoda_console.txt`](nanoda_console.txt) |

---

## 2. Independent Verification

```bash
# 1. Pure-Python zero-float -O verification (0 asserts, hygiene + exact integer checks):
python3 -B -O lean4_modules/58_wave72_wikipedia_wieferich_pseudoprime/verify_wieferich_pseudoprime.py

# 2. Strict Lean 4.33.1 kernel compilation:
lake env lean -D autoImplicit=false -D relaxedAutoImplicit=false -D pp.unicode.fun=true \
  -D warningAsError=true -D maxHeartbeats=400000 \
  lean4_modules/58_wave72_wikipedia_wieferich_pseudoprime/WieferichPseudoprimeObstructions.lean
```

**Credit & Attribution:** Mathematical conjecture & literature: **A. Wieferich** (1909), **W. Meissner** (1913), **N. G. W. H. Beeger** (1922), **R. Crandall, K. Dilcher, & C. Pomerance** (1997), **T. Ordowski** (OEIS A001220, 2016), and **Wikipedia**. Upstream Lean conjecture file: **The Formal Conjectures Authors** (`google-deepmind/formal-conjectures`, `FormalConjectures/Wikipedia/WieferichPseudoprime.lean`). Dual-kernel Lean `4.33.1` + Rust `nanoda_bin v0.4.33` formalization & certification: **Stylianos Iordanis**, Ph.D. Candidate & Researcher, Laboratory for Maritime Transport (LMT), National Technical University of Athens (NTUA · `stjordanis@mail.ntua.gr`, ORCID `0000-0002-1217-5591`).
