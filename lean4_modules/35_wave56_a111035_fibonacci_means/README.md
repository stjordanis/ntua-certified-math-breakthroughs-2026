# Wave-56 Pure-Kernel Lean `4.33.1` + Rust `nanoda_bin` Dual-Kernel Formalization of the Five Original Structure Theorems for OEIS **A111035** (Luca–Marques / Mandal–Mohan Question 1.20)

> ## :warning: Epistemic Headline (`MATH-INV-01` & `MATH-INV-02`) — Read First
>
> - **Classification:** **Tier 1 / Tier 2 Certified General Structure Theorems** — complete, from-scratch, dual-kernel machine-checked (**Lean `4.33.1` C++ kernel + independent zero-shared-code Rust `nanoda_bin v0.4.33`**) formalization of **all five original Wave-50 structure theorems** (including a **strengthened, 100% unconditional Theorem 3** ruling out `p^(2e) ∉ A111035` for every odd prime `p` and `e ≥ 1`, and proving any odd square `k² > 1` in `A111035` forces every prime factor Wall–Sun–Sun and `2 ≤ ω(k)`), the complete **Mandal–Mohan mod-24 triple-gateway classification**, a from-scratch **`FibMod` / Pisano-period / Vinson / Frobenius / Wall `p`-adic lifting library**, and **five pure-kernel channel-certified witnesses** up to `F_{30051}` (`6,280` decimal digits) directly on Mathlib `Nat.fib` / `Int.fib`.
> - **Luca–Marques / Mandal–Mohan Question 1.20 itself remains STRICTLY OPEN.** Nothing in this module claims to exhibit three consecutive integers in `A111035` or to prove none exist. As proved in Theorem 5, `(even, odd)` gateway pairs are algebraically unobstructed locally while lacking any single-modulus coincidence mechanism.
> - **Companion computational catalogues & exhaustive bounds (`v2.28`, carried forward untouched):** [`../../research_notes/wave50_fibonacci_means_a111035/`](../../research_notes/wave50_fibonacci_means_a111035/).

---

## 1. Artifact Manifest & Dual-Kernel Audit Summary

| Field | Exact Value |
| :--- | :--- |
| **Standalone Lean `4.33.1` Module (`#255`)** | [`FibonacciMeansA111035.lean`](FibonacciMeansA111035.lean) |
| **Bit-Identical SHA-256 (Unix LF)** | `8dadbe2de56dbaa2eb4505244b1cafb44d9b598ae19deb9fc56908d2b4fca3a4` |
| **Size & Declarations** | `3,107` lines (`2,960` non-empty) · `153,167` bytes (`149.58` KiB) · **`116` proved declarations** (`81` `theorem` + `35` `lemma`, of which `104` public + `12` private) + `10` `def` + `1` `abbrev` + `0` `instance` = `127` top-level declarations |
| **Forbidden-Token Audit (comment-stripped)** | `0` `sorry`, `0` `admit`, `0` `native_decide`, `0` `Lean.ofReduceBool`, `0` `Lean.trustCompiler`, `0` `set_option`, `0` `axiom`, `0` `unsafe`, `0` `implemented_by` |
| **Engine 1: Lean `4.33.1` C++ Kernel** | `lake env lean -D autoImplicit=false -D relaxedAutoImplicit=false -D pp.unicode.fun=true -D weak.linter.mathlibStandardSet=true -D maxSynthPendingDepth=3 -D maxHeartbeats=200000` → **`EXIT=0`**, **`0` errors**, **`0` warnings** (`73.91 s`) |
| **Axiom Audit (`#print axioms`)** | **`51 / 51` key theorems** ([`axioms_audit.txt`](axioms_audit.txt)) AND **all `104 / 104` public proved declarations** (independently re-checked by Referee #60 in `32.82 s`) strictly `⊆ {propext, Classical.choice, Quot.sound}` (`0` disallowed axioms) |
| **NDJSON Transitive Proof-DAG Export** | `EXPORT_OK`: `14,953` declarations, `94,099` names, `635` levels, `1,358,201` exprs (`77,083,375` B = `73.51` MiB, SHA-256 `5f4338144618bf78091194d96b47494a07cd1050f0ccb0f9762de936e80b591c`) |
| **Engine 2: Rust `nanoda_bin v0.4.33`** | **`Checked 14953 declarations with no errors`** (`EXIT=0`, `unpermitted_axiom_hard_error: true`, `permitted_axioms: ["propext", "Classical.choice", "Quot.sound"]`, `15.77 s` wall time, `97,376` kB = `95.09` MiB peak RSS `<< 2,048` MiB cap; path-scrubbed log: [`nanoda_console.txt`](nanoda_console.txt)) |
| **Machine-Readable Receipt** | [`dual_kernel_receipt.json`](dual_kernel_receipt.json) |

---

## 2. Exact Verbatim Problem Encoding (Zero Proxies — `MATH-INV-02` PASS)

Every theorem in [`FibonacciMeansA111035.lean`](FibonacciMeansA111035.lean) operates directly on Mathlib `v4.33.1`'s `Nat.fib` / `Int.fib` and the exact character-for-character definition of OEIS [A111035](https://oeis.org/A111035):

```lean
def HasIntegralFibonacciMean (m : ℕ) : Prop :=
  0 < m ∧ m ∣ ∑ k ∈ Finset.Icc 1 m, Nat.fib k

abbrev InA111035 (m : ℕ) : Prop := HasIntegralFibonacciMean m
```

The telescoping identity `sum_Icc_fib` (`∑ k ∈ Finset.Icc 1 m, Nat.fib k = Nat.fib (m + 2) - 1`) bridges the sum form to `inA111035_iff_dvd_fib_sub_one`, `inA111035_iff_int_dvd`, `inA111035_iff_zmod`, and prime-power decomposition `inA111035_iff_prime_pow`. All four Fibonacci–Lucas factorization lens identities (`fib_4k_sub_one` .. `fib_4k_add_3_sub_one`) are proved universally for **all** `k : ℤ`.

---

## 3. From-Scratch `FibMod` Modular Fibonacci Library (Sections 2–3)

Because Mathlib `v4.33.1` lacks Pisano periods, entry points, Wall's theorem, Vinson's theorem, and Wall prime-power lifting, Sections 2–3 build the modular Fibonacci group theory from first principles over `GL₂(ZMod n)` (`fibUnitMod n : (Matrix (Fin 2) (Fin 2) (ZMod n))ˣ`):

- **Pisano period & orbit state-uniqueness:** `pisanoPeriod n := orderOf (fibUnitMod n)`, `fibUnitInt_zpow`, `fibUnitMod_zpow`, `fib_state_eq_iff_pisanoPeriod_dvd`, `pisanoPeriod_dvd_of_dvd`, `pisanoPeriod_prime_pow_not_dvd_four`.
- **Wall's evenness theorem:** `wall_even` (`2 < n → Even (pisanoPeriod n)`).
- **Entry point (rank of apparition) `z(n)`:** `entryPoint`, `entryPoint_dvd_iff`, `entryPoint_dvd_pisanoPeriod`, `entryPoint_dvd_of_dvd`.
- **Vinson's theorem & half-period negation criterion:** `vinson_odd_prime_pow` (`π/z = 4, 1, 2` according as `z` is odd, `z ≡ 2 (mod 4)`, or `z ≡ 0 (mod 4)`) and `fibUnitMod_half_pisano_eq_neg_one_iff` (`Q^{π/2} = -I ↔ z(p^a) % 4 ≠ 2`).
- **Frobenius period bound:** `pisanoPeriod_prime_dvd_sub_or_add` (`p ≠ 2, 5 → π(p) ∣ p - 1 ∨ π(p) ∣ 2(p + 1)` via `B = 2Q - I`, `B² = 5I`, `(I + B)^p = I + B^p`).
- **Wall `p`-adic matrix lifting & Wall–Sun–Sun dichotomy:** `IsWallSunSunPrime p := p.Prime ∧ pisanoPeriod (p ^ 2) = pisanoPeriod p` (Wall 1960 Theorem 5), `pisanoPeriod_prime_sq_dichotomy`, `pisanoPeriod_prime_pow_of_not_wss`, and exact prime-power formulas `pisanoPeriod_two_pow`, `pisanoPeriod_three_pow`, `pisanoPeriod_five_pow`.

---

## 4. All Five Structure Theorems & Pure-Kernel Witnesses

| # | Structure Theorem | Key Lean `4.33.1` Declaration(s) | Exact Formal Result |
| :---: | :--- | :--- | :--- |
| **1** | **Odd-Root Rigidity** | `theorem1_odd_root_rigidity_int`, `theorem1_odd_root_rigidity` | For every prime power `p^a` (`a ≥ 1`) and every odd `r`: `F_r ≡ 1 (mod p^a) ↔ π(p^a) ∣ r - 1 ∨ π(p^a) ∣ r + 1`. Zero sporadic odd roots ever exist. |
| **2** | **Complete Root Classification & Even Channels** | `theorem2_complete_root_classification_ge_five`, `theorem2_complete_root_classification_two`, `theorem2_mod_nine_exact_roots`, `theorem2_three_anomaly_all_powers`, `corollary2_1_even_channels`, `corollary2_2_class0_automatic_two_three`, `corollary2_3_class2_14_anatomy` | Full bidirectional solution set of `F_r ≡ 1 (mod p^a)` for `p ≥ 5` (`{1, -1, 2} ∪ {π/2 - 2 iff z % 4 ≠ 2}`), for `p = 2` (`{1, -1, 2}`), and for `p = 3` (exact 5-root mod-9 set `{1, 2, 10, 18, 23} mod 24` plus the universal extra even root `r = 2 + 16 · 3^{a-2}` outside `{1, -1, 2, π/2 - 2}` for **all** `a ≥ 2`). Plus Even Channels (2 & H), Class-0 automatic `2^a, 3^b` satisfaction (`24 ∣ m`), and Class-2/14 `z(p^a) % 4 ≠ 0` & `7 ∤ m`. |
| **3** | **No Odd Square `> 1` in `A111035` (Flagship — Strengthened!)** | `theorem3_i_no_odd_phi_numbers`, `theorem3_unconditional_odd_prime_even_pow`, `theorem3_odd_square_forces_two_wss_primes`, `theorem3_ii_no_odd_square_in_A111035`, `corollary3_mirror_square_pair_dead` | **(i)** No odd Φ-numbers. **(3A — 100% UNCONDITIONAL, ZERO WSS ASSUMPTION!)** `p^(2e) ∉ A111035` for every odd prime `p` and `e ≥ 1`. **(3B — STRENGTHENED!)** Any odd `k > 1` with `k² ∈ A111035` forces **every** prime factor of `k` to be a Wall–Sun–Sun prime **and** `2 ≤ k.primeFactors.card`. **(3(ii) & Cor. 3)** No odd square `k² > 1` free of Wall–Sun–Sun factors lies in `A111035`, killing the odd-`λ` mirror `(λ² - 1, λ²)` of the `719`-member square-pair family. |
| **4** | **Two-Channel Criterion & Channel-Width Hierarchy** | `theorem4_odd_two_channel`, `corollary4_1_five_not_dvd_odd`, `corollary4_1_class1_prime_constraints`, `corollary4_1_class1_forbidden_primes`, `corollary4_1_odd_class_3_empty`, `corollary4_1_odd_class_9_empty`, `corollary4_1_odd_class_15_forced`, `corollary4_2_odd_channel_width_hierarchy` | Odd `m > 0` lies in `A111035` iff every `p^a ∥ m` satisfies `π(p^a) ∣ m + 1` (Channel A) or `π(p^a) ∣ m + 3` (Channel B). Proves `5 ∤ m`, class-1 constraints (`3 ∤ z(p)`, `z(p) % 4 ≠ 0`, `7, 19, 31, 61 ∤ m`), re-derives Mandal–Mohan exclusions `m ≢ 3, 9 (mod 24)` and class-15 `9 ∤ m ∧ 8 ∣ m + 1`, and proves `{1, 19} mod 24` are the unique two narrowest surviving odd classes under `(2, 3)`-channel valuation width. |
| **5** | **Pair Asymmetry & Complete Triple Gateway Classification** | `even_inA111035_mod_24`, `theorem5a_oddeven_single_modulus_coincidence`, `theorem5a_oddeven_class0_single_modulus`, `theorem5b_evenodd_disjoint_moduli_asymmetry`, `theorem5c_triple_gateway_classification` | **(a)** Single shared modulus `M` suffices for `(M - 1, M) ⊂ A111035`. **(b)** For any `(even, odd)` pair `(M, M + 1) ⊂ A111035`, `gcd(M, M+2) = 2`, `gcd(M, M+4) ∣ 4`, zero prime powers of `M + 1` have `π(p^a) ∣ M`, and zero channel-2 prime powers of `M` have `π(ℓ^b) ∣ M + 2` or `M + 4`. **(c)** Complete from-scratch proof of Mandal–Mohan Thm 1.24 (`m % 24 ∈ {0, 2, 14}` for even members, `n % 24 ∈ {23, 0, 13}` for any triple, forcing a `(0, 1)` or `(14, 15)` gateway pair with all channel constraints attached). |

**Five Pure-Kernel Channel-Certified Witnesses (Section 8, zero `native_decide`):** `witness_one` (`1`), `witness_twentyfour` (`24`), `witness_class1_30049` (`30049 = 151 · 199`, where `F_{30051}` has `6,280` decimal digits), `witness_square_pair_11663_11664` (`(11663, 108²)`), and `witness_oddeven_pair_6479_6480` (`(6479, 6480)`).

---

## 5. Four Mathematical Upgrades & Refinements Discovered by Formalization

Compared against the `v2.28` pen-and-paper note [`FIVE_STRUCTURE_THEOREMS.md`](../../research_notes/wave50_fibonacci_means_a111035/FIVE_STRUCTURE_THEOREMS.md) (carried forward unchanged):

1. **Strengthened Theorem 3 (`theorem3_unconditional_odd_prime_even_pow` & `theorem3_odd_square_forces_two_wss_primes`):** removes the Wall–Sun–Sun hypothesis entirely for all prime even powers `p^(2e)` (`p` odd prime, `e ≥ 1`), and proves any odd square `k² > 1` in `A111035` must have `2 ≤ ω(k)` with **every** prime factor Wall–Sun–Sun.
2. **Exact `{1, 19} mod 24` Channel-Width Symmetry (`corollary4_2_odd_channel_width_hierarchy`):** separates the exact `(2, 3)`-valuation symmetry shared by `{1, 19} mod 24` from empirical density counts (`2` vs `11` below `2.62 × 10^8`).
3. **Kernel Catch `z(61) = 15` (vs. `π(61) = 60`):** corrects a pen-and-paper slip in `v2.28` Corollary 4.1(2) that wrote `z(61) = 60`; `F_{15} = 610 = 10 · 61`, so `entryPoint 61 = 15` and `π(61) = 4 · 15 = 60`. Because `3 ∣ 15`, `61 ∤ m` for class-1 members remains `100%` valid (`entryPoint_sixtyone`, `corollary4_1_class1_forbidden_primes`).
4. **Universal `p = 3` Extra Even Root `r = 2 + 16 · 3^{a-2}` (`theorem2_three_anomaly_all_powers`):** avoids the `a = 2` collision `2 + 8 · 3^0 = 10 = π(9)/2 - 2` and stays strictly outside `{1, -1, 2, π(3^a)/2 - 2}` for **every** `a ≥ 2`. *(Editorial Referee #60 non-blocking observation `R60-N1`: the prose docstring on `theorem2_mod_nine_exact_roots` at line 2172 still mentions `2 + 8 * 3^{a-2}`, whereas the proved theorem `theorem2_three_anomaly_all_powers` immediately below at line 2187 states and proves the exact witness `2 + 16 * 3^{a-2}`. `FibonacciMeansA111035.lean` is archived bit-identically to its dual-kernel-verified SHA-256 `8dadbe2d...` without post-certification edits.)*

---

## 6. Independent Verification

Inside any Lean `4.33.1` + Mathlib `v4.33.1` Lake project matching [`../lean-toolchain`](../lean-toolchain) and [`../lakefile.toml`](../lakefile.toml):

```bash
lake env lean -D autoImplicit=false -D relaxedAutoImplicit=false -D pp.unicode.fun=true \
  -D weak.linter.mathlibStandardSet=true -D maxSynthPendingDepth=3 -D maxHeartbeats=200000 \
  lean4_modules/35_wave56_a111035_fibonacci_means/FibonacciMeansA111035.lean
```

**Credit & Prior Art:** Question: **Luca–Marques**. Triple-class and pair-gateway framework (Theorem 1.24 and odd-class exclusions `3, 9 mod 24`): **Mandal–Mohan** (`arXiv:2611.32519`) — re-derived from scratch here via the channel mechanism. Sequence: **OEIS [A111035](https://oeis.org/A111035)**. Five structure theorems, strengthened odd-square theorem, `FibMod` library, and dual-kernel Lean `4.33.1` + Rust `nanoda_bin` formalization: Stylianos Iordanis (NTUA, `stjordanis@mail.ntua.gr`, ORCID `0000-0002-1217-5591`).
