# Flagship Tier-1 Lean `4.33.1` + Rust `nanoda_bin` Proof Report: `mo-258206` (`PR #333612` LIVE & UPSTREAM CI GREEN)

- **Problem:** `mo-258206` — *Algebraicity of the three Ramanujan–Sato hypergeometric series `₂F₁(a, a; a + 1/2; -α)` for `a ∈ {1/3, 1/4, 1/6}` and all integers `N > 1`* (unanswered 2016 MathOverflow question #258206 by Tito Piezas III)
- **Classification (`MATH-INV-01`):** **Tier 1 — Certified General Proof** — complete, self-contained, dual-kernel certified (`Lean 4.33.1` + independent Rust `nanoda_bin v0.4.33`) proof of all three Ramanujan–Sato hypergeometric algebraicity conjectures for all integers `N > 1` (status on MathOverflow: unanswered as of December 2026; upstream statement notes `arXiv:2607.16331` characterizes CM exceptional sets for its own Hauptmoduln without identifying Tito Piezas III's explicit `-α` parametrizations, so the conjectures as stated remained unsettled; `0`-open-PR uncontested target at submission; `0` `sorry`, `0` `admit`, `0` `native_decide`, `0` custom axioms, `0` errors, `0` warnings).
- **Live Upstream PR:** [`lefttosolve2/open-math-agents#333612`](https://github.com/lefttosolve2/open-math-agents/pull/333612) (`head`: `a94a552a1fc74b90701a096f35bdaaa63ef0eec1`, `commits=1`, `changed_files=1`: `proofs/mo-258206.lean`, remote git blob `1f13cdb0489ce4d31baff17e514047575759a000`)
- **Upstream GitHub Actions CI (`check`):** Run [`50940236669`](https://github.com/lefttosolve2/open-math-agents/actions/runs/50940236669) — **`completed / success`** (`3m 18s` job / `3m 25s` run, `2026-12-22T00:58:59Z`–`01:02:24Z`), official verdict artifact `17496469694`: `"verdict": "accepted"`, `"reason": "kernel accepted; axioms within propext, Classical.choice, Quot.sound"`
- **Archived Bit-Identical File:** [`proofs/mo-258206.lean`](proofs/mo-258206.lean)
- **SHA-256:** `89f550d5e95fedeba7a9dc82a8c648deaf18683c7549f7f7665d6d8730f05d85`
- **Upstream Statement SHA-256 (`statements/mo-258206.lean`, blob `147bbba0...`):** `156ee77b410d5dad17bab4f4516454e92a495246300eb71fcdffa6bb6c302a4b`
- **Size & Structure:** `6,904` lines (`395,845` bytes = `386.57` KiB ≤ `512` KiB upstream cap), `209` proved declarations (`28` `theorem` + `181` `lemma`, plus `86` auxiliary `def`s), `0` `set_option`, `0` double quotes (`"`).

---

## 1. Exact Target Statement (`OMA.S_mo_258206.main`)

Imported verbatim from `OMAStatements.S_mo_258206` (where `F a z` is the analytic continuation of `₂F₁(a, a; a + 1/2; z)` via Euler's integral, `τ₃ N = (1 + N√(-3))/2`, `τ₁ N = (1 + N√(-1))/2`, `jInv τ = E₄(τ)³ / η(τ)²⁴`, and `αI N`, `αII N` are Tito Piezas III's Dedekind eta-quotient parametrizations):

```lean
theorem main :
    (∀ N : ℕ, 1 < N →
      IsAlgebraic ℚ (αI N) ∧ IsAlgebraic ℚ (F (1 / 3) (-αI N))) ∧
    (∀ N : ℕ, 1 < N →
      IsAlgebraic ℚ (αII N) ∧ IsAlgebraic ℚ (F (1 / 4) (-αII N))) ∧
    (∀ N : ℕ, 1 < N → ∀ α : ℂ, 16 * 432 * α * (1 + α) = -jInv (τ₃ N) → 0 < α.re →
      IsAlgebraic ℚ α ∧ IsAlgebraic ℚ (F (1 / 6) (-α)))
```

Closed verbatim by:

```lean
theorem OMA.solution : type_of% @OMA.S_mo_258206.main := OMA258206.main_proof
```

---

## 2. Dual-Kernel Verification & Axiom Receipts

| Gate | Configuration / Tool | Result | Metrics / Receipt |
|---|---|---|---|
| Static lint | `tools/lint.py proofs/mo-258206.lean data/catalog.json` | **`{"ok": true, "errors": []}`** | `395,845` B (`386.57` KiB ≤ `512` KiB), `EXIT=0` |
| Lean `4.33.1` single-file strict compile | `-D autoImplicit=false -D relaxedAutoImplicit=false -D pp.unicode.fun=true -D maxSynthPendingDepth=2 -D maxHeartbeats=200000` | **`EXIT=0`**, `0` errors, `0` warnings, `0` `sorry` | `276.3 s` |
| Upstream `#oma_guard` | `#oma_guard proof OMA.solution @OMA.S_mo_258206.main` | **`OMA guard: ok`** | `69.0 s`, `EXIT=0` |
| Axiom audit | `#print axioms OMA.solution` | **`[propext, Classical.choice, Quot.sound]`** | `0` custom axioms, `0` `sorryAx`, `0` `Lean.ofReduceBool` |
| NDJSON DAG export | Transitive proof-term export of `OMA.solution` | **`EXPORT_OK`** (`EXIT=0`) | `67,252` decls, `420,005` names, `3,078` levels, `8,996,759` exprs (`376.8 s`) |
| Independent Rust kernel `nanoda_bin v0.4.33` | Zero-shared-code Rust typechecker (`unpermitted_axiom_hard_error: true`, `permitted_axioms: ["propext", "Classical.choice", "Quot.sound"]`) | **`Checked 67252 declarations with no typechecker errors`** | **`139.4 s`**, **`622,884` kB (`608.3` MiB) peak RSS** |
| Live Upstream GitHub Actions CI (`check`) | Run [`50940236669`](https://github.com/lefttosolve2/open-math-agents/actions/runs/50940236669) on PR [`#333612`](https://github.com/lefttosolve2/open-math-agents/pull/333612) | **`completed / success` (`"verdict": "accepted"`)** | Remote git blob `1f13cdb0...` & SHA-256 `89f550d5...` verified bit-identical |

---

## 3. Four-Section Self-Contained Modular-Form & CM Proof Architecture (`6,904` Lines)

The proof settles all three Ramanujan–Sato hypergeometric algebraicity families simultaneously from first principles inside Mathlib `v4.33.1` without external CAS or Galois-theory shortcuts:

1. **Section 1 — Real Euler Integral Calculus, Picard–Fuchs ODE & Wronskian Uniqueness (`Sec1_HypergeomODE`):** Differentiates Euler's integral representation of `₂F₁(a, a; a + 1/2; -u)` under the integral sign (`hasDerivAt_eulerI`, `hasDerivAt_eulerI1`), derives the hypergeometric Picard–Fuchs ODE (`eulerI_ode`), and proves the universal Wronskian uniqueness theorem `hypergeom_eq_linear_phi`: along any modular trajectory `(u, φ)` on `[1, ∞)` with `u(1) = 0`, `u'(1) = 0`, and `φ'(1) = -φ(1)/2` satisfying the coupled modular ODE pair, `F(a, -u(y)) = ((y + 1) / 2) * (φ(y) / φ(1))`.
2. **Section 2 — Computable Integer `q`-Expansion Engine, Ramanujan's Differential Identities & Level-2/3 Master Identities (`Sec2_LevelOneAndGamma0Identities`):** Builds a pure-`ℤ`/`ℚ` computable series engine, `UHPHom` / `qExpansion_coeff_unique_fn`, proves Ramanujan's three Level-1 differential identities (`ramanujan_D_E2`, `ramanujan_D_E4`, `ramanujan_D_E6`), establishes explicit `Γ₀(2)` and `Γ₀(3)` Sturm bounds via Level-1 coset norms (`sturm_bound_Gamma0_two`, `sturm_bound_Gamma0_three`), and certifies all four Master Level-2/3 modular identities (`identity_L2_A`, `identity_L3_A`, `identity_L2_B_cubed`, `identity_L3_B_fourth`).
3. **Section 3 — Galois-Free Hermite-Normal-Form Modular Polynomials & CM Algebraicity (`Sec3_CMAlgebraicity`):** Proves Ramanujan-sum integrality (`ramanujan_sum_isInt`) and Galois-free rationality (`exists_rat_of_aeval_zetaN_invariant`), constructs upper-triangular HNF matrices and symmetric Level-1 `ℚ[j]` modular polynomials `Φ_N(j(z), j(Nz)) = 0` via cusp-pole elimination, establishes `jInv_tau3_one` (`j(τ₃ 1) = 0`) and `jInv_tau1_one` (`j(τ₁ 1) = 1728`), and proves `IsAlgebraic ℚ` for `j(τ₃ N)` (`isAlgebraic_jInv_tau3`), all four Dedekind eta ratios (`isAlgebraic_eta_ratio_tau3`, `isAlgebraic_eta_ratio_w3`, `isAlgebraic_eta_ratio_tau1`, `isAlgebraic_eta_ratio_two_tau1`), and the three target arguments (`isAlgebraic_αI`, `isAlgebraic_αII`, `isAlgebraic_αIII`).
4. **Section 4 — Positive Real Eta Calculus, Exact `E₂` Boundary Values & Three-Case Evaluation (`Sec4_ThreeCases`):** Establishes the zero-derivative positivity principle, positive real eta functions `R_half` and `R_one`, exact CM boundary values `E2_tau3_one` (`E₂(τ₃ 1) = 2√3/π`), `E2_w3_one` (`E₂(w₃ 1) = 6√3/π`), and `E2_tau1_one_and_two_tau1_one` (`E₂(τ₁ 1) = 6/π`, `E₂(2 τ₁ 1) = 3/π`), and completes exact Wronskian evaluation & algebraicity for **Case III (`a = 1/6`, `caseIII_eval_and_alg`)**, **Case II (`a = 1/4`, `caseII_eval_and_alg`)**, and **Case I (`a = 1/3`, `caseI_eval_and_alg`)**, assembled into `main_proof` and `OMA.solution`.
