# Flagship Tier-1 Lean `4.33.1` + Rust `nanoda_bin` Proof Report: `mo-186183` (`PR #333778` LIVE & UPSTREAM CI GREEN)

- **Problem:** `mo-186183` — *Algebraicity of a ratio of Jacobi theta constants*: for every positive natural `n` and nome `q = -exp(-π√n)` (corresponding to quadratic CM period ratio `τ = 1 + i√n`), `theta3 q ≠ 0` and `IsAlgebraic ℚ (theta2 q / theta3 q)` (MathOverflow #186183)
- **Classification (`MATH-INV-01`):** **Tier 1 — Certified General Proof** — first-ever dual-kernel machine-checked (`Lean 4.33.1` / Mathlib `v4.33.1` + independent zero-shared-code Rust `nanoda_bin v0.4.33`) formalization of this classical Jacobi theta / singular moduli algebraicity theorem for all `n > 0` (zero prior formalization in Mathlib or `lefttosolve2/open-math-agents`; `0`-open-PR uncontested target at submission; `0` `sorry`, `0` `admit`, `0` `native_decide`, `0` `set_option`, `0` custom axioms, `0` errors, `0` warnings).
- **Live Upstream PR:** [`lefttosolve2/open-math-agents#333778`](https://github.com/lefttosolve2/open-math-agents/pull/333778) (`open`, `head`: `3c93ff203f2fd1b15fa87100db42aba5fced2c15`, `commits=1`, `changed_files=1`: `proofs/mo-186183.lean`, remote git blob `c8241920fe82c1baa3b746a3d8713f7723db032d`)
- **Upstream GitHub Actions CI (`check`):** Run [`50954642637`](https://github.com/lefttosolve2/open-math-agents/actions/runs/50954642637) — **`completed / success`** (`2m 51s` job / `2m 59s` run, `2026-12-22T02:30:51Z`–`02:33:50Z`), Job [`157302230589`](https://github.com/lefttosolve2/open-math-agents/actions/runs/50954642637/job/157302230589), official verdict artifact `17503457135`: `"verdict": "accepted"`, `"reason": "kernel accepted; axioms within propext, Classical.choice, Quot.sound"`, `"OMA guard: ok"`, `OMA_AUDIT_9370352498635ff94fdfc42430abf2d1`, `0` errors, `0` warnings
- **Archived Bit-Identical File:** [`proofs/mo-186183.lean`](proofs/mo-186183.lean)
- **SHA-256 (Disk == Remote Blob):** `c278a17737c907b9cccfe48064b4bdf1a795fce0d918f3a7b7ea6659cf9d704e`
- **Upstream Statement SHA-256 (`statements/mo-186183.lean`, blob `eaac9511...`):** `a922a299cf120b8c1b057d42e56f81ab397aa15909958c70e60db62cc404d263`
- **Size & Structure:** `2,710` lines (`135,865` bytes = `132.68` KiB ≤ `512` KiB upstream cap, Unix LF), `139` proved declarations (`10` `theorem` + `129` `lemma`, plus `30` `def`, `1` `structure`, `1` `instance`), `0` `set_option`, `0` double quotes (`"`).

---

## 1. Exact Target Statement (`OMA.S_mo_186183.main`)

Imported verbatim from `OMAStatements.S_mo_186183` (where `theta2 q = 2 * q ^ ((1 : ℂ) / 4) * ∑' j : ℕ, q ^ (j * (j + 1))` using the principal complex logarithm and `theta3 q = 1 + 2 * ∑' j : ℕ, q ^ ((j + 1) ^ 2)`):

```lean
theorem main :
    ∀ n : ℕ, 0 < n →
      let q : ℂ := (-Real.exp (-Real.pi * Real.sqrt (n : ℝ)) : ℝ)
      theta3 q ≠ 0 ∧ IsAlgebraic ℚ (theta2 q / theta3 q)
```

Closed verbatim by:

```lean
theorem OMA.solution : type_of% @OMA.S_mo_186183.main := Mo186183Proof.main_proof
```

---

## 2. Dual-Kernel Verification & Axiom Receipts

| Gate | Configuration / Tool | Result | Metrics / Receipt |
|---|---|---|---|
| Static lint | `tools/lint.py proofs/mo-186183.lean data/catalog.json` | **`{"ok": true, "errors": []}`** | `135,865` B (`132.68` KiB ≤ `512` KiB), `0` `set_option`, `0` `"`, `EXIT=0` |
| Lean `4.33.1` single-file strict compile (`depth=1`) | `-D autoImplicit=false -D relaxedAutoImplicit=false -D pp.unicode.fun=true -D maxSynthPendingDepth=1 -D maxHeartbeats=200000` | **`EXIT=0`**, `0` errors, `0` warnings, `0` `sorry` | `93.6 s` |
| Lean `4.33.1` single-file strict compile (`depth=2`) | `-D autoImplicit=false -D relaxedAutoImplicit=false -D pp.unicode.fun=true -D maxSynthPendingDepth=2 -D maxHeartbeats=200000` | **`EXIT=0`**, `0` errors, `0` warnings, `0` `sorry` | `77.1 s` |
| Upstream `#oma_guard` | `#oma_guard proof OMA.solution @OMA.S_mo_186183.main` | **`OMA guard: ok`** | `72.0 s`, `EXIT=0` |
| Axiom audit | `#print axioms OMA.solution` | **`[propext, Classical.choice, Quot.sound]`** | `0` custom axioms, `0` `sorryAx`, `0` `Lean.ofReduceBool` |
| NDJSON DAG export | Transitive proof-term export of `OMA.solution` | **`EXPORT_OK`** (`EXIT=0`) | `72,267` decls, `451,769` names, `3,644` levels, `9,575,602` exprs (`347.6 s`) |
| Independent Rust kernel `nanoda_bin v0.4.33` | Zero-shared-code Rust typechecker (`unpermitted_axiom_hard_error: true`, `permitted_axioms: ["propext", "Classical.choice", "Quot.sound"]`) | **`Checked 72267 declarations with no typechecker errors`** | **`130.9 s`**, **`587,180` kB (`573.4` MiB) peak RSS** (`<< 2,048` MiB cap) |
| Live Upstream GitHub Actions CI (`check`) | Run [`50954642637`](https://github.com/lefttosolve2/open-math-agents/actions/runs/50954642637) / Job [`157302230589`](https://github.com/lefttosolve2/open-math-agents/actions/runs/50954642637/job/157302230589) / Artifact `17503457135` on PR [`#333778`](https://github.com/lefttosolve2/open-math-agents/pull/333778) | **`completed / success` (`"verdict": "accepted"`)** | Remote git blob `c8241920...` & SHA-256 `c278a177...` verified bit-identical; `0` errors, `0` warnings |

---

## 3. Four-Section Self-Contained Modular-Form & Singular-Moduli Proof Architecture (`2,710` Lines)

The standalone proof `Mo186183Proof` proves non-vanishing and algebraicity of `theta2 q / theta3 q` for all `n > 0` completely from first principles inside Mathlib `v4.33.1`:

1. **Section 1 — Jacobi Theta Identities & Modular Lambda Lifting (`Sec1_ThetaToJ`):** Constructs level-1 modular/cusp form wrappers (`mkSL2ZModularForm`, `mkSL2ZCuspForm`, `slash_T_eq_iff`, `slash_S_eq_iff`), defines `th2`, `th3`, `th4`, and `qHalf` on `ℍ` via Mathlib's `jacobiTheta₂`, bridges them to the target series (`th3_eq_theta3`, `th2_pow_four_eq_theta2_pow_four`), derives their `T` and `S` transformation laws (`th3_T`, `th4_T`, `th2_T_pow_four`, `th3_S_pow_four`, `th2_S_pow_four`, `th4_S_pow_four`), and certifies the three classical theta-modular identities via Mathlib's level-1 dimension theorems: `jacobi_quartic_identity` (`th3 τ ^ 4 = th4 τ ^ 4 + th2 τ ^ 4`), `E4_eq_theta8` (`E₄ τ = (1 / 2) * (th2 τ ^ 8 + th3 τ ^ 8 + th4 τ ^ 8)`), and `discriminant_eq_theta24` (`ModularForm.discriminant τ = (1 / 256) * th2 τ ^ 8 * th3 τ ^ 8 * th4 τ ^ 8`). Deduces `th3_ne_zero` everywhere on `ℍ`, defines `jInv` and `lam` (`jInv_SL2Z_invariant`), establishes the exact degree-6 equation `lam_jInv_poly_eq_zero` (`256 * (1 - lam τ + lam τ ^ 2) ^ 3 - jInv τ * lam τ ^ 2 * (1 - lam τ) ^ 2 = 0`), and lifts `IsAlgebraic ℚ (jInv τ)` to `IsAlgebraic ℚ (lam τ)` (`isAlgebraic_lam_of_isAlgebraic_jInv`).
2. **Section 2 — Rational `q`-Expansions & Hermite Normal Form Hecke Orbits (`Sec2_HeckeOrbit`):** Constructs explicit formal power series over `ℚ` (`E4_Q`, `E6_Q`, `Delta_Q`, `Delta_shift_Q`, `Delta_shift_Q_inv`, `qJ_Q`), certifies the analytic `q`-expansions of `deltaDivQ` and `qJ_fn` (`qExpansion_coeff_unique_fn`, `qExpansion_deltaDivQ`, `qExpansion_qJ_fn`, `hasSum_qJ_fn`), defines the finite set of upper-triangular determinant-`n` representatives (`HnfMat`, `instFintypeHnfMat`, `HnfMat.act`, `gl2Act`), proves Hermite Normal Form existence and uniqueness over `ℤ` (`exists_hnf`, `unique_hnf`, `hnfOf`), and constructs the `SL(2, ℤ)` right-action bijection (`hnfRightAct`, `hnfRightActEquiv`, `jInv_hnfRightAct`).
3. **Section 3 — Cyclotomic Galois Invariance & Modular Polynomials `Φ_n(X, Y)` over `ℚ` (`Sec3_ModularPoly`):** Defines monomial substitution (`substMonomial`), the subring `NicePer` of periodic holomorphic bounded functions (`IsNicePer`, `qExpRingHom`), and the primitive root `zetaC` (`isPrimitiveRoot_zetaC`, `qExpansion_n_scaledJ`), proving cyclotomic Galois invariance of the Hecke symmetric power series over `ℚ(ζ_n)` (`galois_fixed_hecke_coeffs`). Forms the monic Hecke polynomial `heckePoly` (`heckePoly_SL2Z_invariant`, `heckePoly_eval`, `heckePoly_monic`), proves `hecke_mul_delta_modular_and_rat`, and uses pole-order induction (`qExpansion_div_Delta_rat`, `exists_rat_poly_of_mul_delta_pow`) to establish `exists_modular_poly`: every symmetric coefficient of `∏ m : HnfMat n, (x - jInv (m.act τ))` is a rational polynomial in `jInv τ`.
4. **Section 4 — CM Singular Moduli `j(i√n)` & Final Assembly (`Sec4_Main`):** Proves `E6_at_I` and `jInv_at_I` (`jInv UpperHalfPlane.I = 1728`), introduces `imagPt`, proves `IsAlgebraic ℚ (jInv (i√n))` for square `n = m * m` via `Φ_m(X, 1728)` (`jInv_imagPt_isAlgebraic_of_sq`) and for non-square `n` via non-vanishing of `Φ_n(Y, Y)` certified through explicit cusp asymptotics (`norm_jInv_bounds_atImInfty`, `jInv_imagPt_isAlgebraic_of_not_sq`), combines both branches in `jInv_imagPt_sqrt_isAlgebraic`, shifts to `τ₁ = ModularGroup.T • τ₀ = 1 + i√n`, and concludes `theta3 q ≠ 0 ∧ IsAlgebraic ℚ (theta2 q / theta3 q)` via `IsAlgebraic.of_pow` in `main_proof` and `OMA.solution`.
