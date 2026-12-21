# Flagship Tier-1 Lean `4.33.1` Proof Report: `mo-447394` (`PR #332607` LIVE & UPSTREAM CI GREEN)

- **Problem:** `mo-447394` — *Gerald Edgar's Apéry Limit / Beukers Theorem 3 / Kam Cheong Au (`arXiv:2610.17240v1`, Example 8.6)*
- **Classification (`MATH-INV-01`):** **Tier 1 — Certified General Proof** (machine-checked in Lean `4.33.1` / Mathlib `v4.33.1`, `0` `sorry`, `0` `admit`, `0` `native_decide`, `0` custom axioms, `0` errors, `0` warnings).
- **Live Upstream PR:** [`lefttosolve2/open-math-agents#332607`](https://github.com/lefttosolve2/open-math-agents/pull/332607) (`head`: `51249a7cdd46bb0c8f67187776ef934cf0f8536b`, single file `proofs/mo-447394.lean`, remote git blob `b98eb495a195c0f555b9a2db292e128ae4c417a4`)
- **Upstream GitHub Actions CI (`check`):** Run [`50846931924`](https://github.com/lefttosolve2/open-math-agents/actions/runs/50846931924) — **`completed / success`** (`4m 37s`, `2026-12-21T16:31:37Z`–`16:36:14Z`)
- **Archived Bit-Identical File:** [`proofs/mo-447394.lean`](proofs/mo-447394.lean)
- **SHA-256:** `ae38b0d2997a0c83554a6f614e00408a41815bf8821d260e1a8d7dc181769371`
- **Size & Structure:** `9,058` lines (`488,592` bytes), `337` proved declarations (`theorem`/`lemma`), `0` lines > 100 chars, `0` double quotes (`"`).

---

## 1. Exact Target Statement (`OMA.S_mo_447394.main`)

Imported verbatim from `OMAStatements.S_mo_447394`:

```lean
theorem main :
    IntegrableOn periodKernel (Ioi (0 : ℝ)) ∧ 0 < period ∧
    Irrational period ∧
    Tendsto (fun n : ℕ => (A (n + 1) : ℝ) / (B (n + 1) : ℝ))
      atTop (nhds period⁻¹)
```

where `A = recurrence 1 (5 / 2)`, `B = recurrence 0 1`, `etaImag t = (ModularForm.eta ((t : ℂ) * I)).re`,
`periodKernel t = 4 * π ^ 2 * t * √(η(it)⁹ η(6it)⁹ / (η(2it)³ η(3it)³))`, and `period = ∫ t in Ioi 0, periodKernel t`.

Closed by:

```lean
theorem OMA.solution : type_of% @OMA.S_mo_447394.main :=
  ⟨OMA.P_mo_447394.integrableOn_periodKernel,
   OMA.P_mo_447394.period_pos,
   OMA.P_mo_447394.irrational_period,
   OMA.P_mo_447394.tendsto_A_div_B_period_inv⟩
```

---

## 2. Upstream CI Parity & Axiom Receipts

- **Exact Compiler Flags:** `-D autoImplicit=false -D relaxedAutoImplicit=false -D pp.unicode.fun=true -D weak.linter.mathlibStandardSet=true -D maxSynthPendingDepth=2 -D maxHeartbeats=200000`
- **Single-File Cold Compile (`maxSynthPendingDepth=2`):** `RC=0`, `0` errors, `0` warnings (`208.31s`).
- **Upstream `#oma_guard`:** `OMA guard: ok`
- **`#print axioms OMA.solution`:** `[propext, Classical.choice, Quot.sound]` (`0` custom axioms, `0` `sorryAx`, `0` `Lean.ofReduceBool`).
- **Catalog-Mode `tools/lint.py proofs/mo-447394.lean data/catalog.json`:** `RC=0`, `"ok": true`, `"kind": "open"`, `"polarity": "proof"`, `"theorem": "OMA.solution"`, `"errors": []`.
- **Live Upstream GitHub Actions (`check`):** Run [`50846931924`](https://github.com/lefttosolve2/open-math-agents/actions/runs/50846931924) (`completed / success`), remote git blob `b98eb495a195c0f555b9a2db292e128ae4c417a4` verified bit-identical (`ae38b0d2997a0c83554a6f614e00408a41815bf8821d260e1a8d7dc181769371`).

---

## 3. Seven-Section Self-Contained Proof Architecture (`9,058` Lines)

1. **Section 1 — Recurrence, Casoratian, & Sturm–Liouville ODE (`RecurrenceAndODE`):** Establishes `Rval = 17 + 12√2`, `tMax = 17 - 12√2 = Rval⁻¹`, sharp growth bounds `c · (33.8)ⁿ ≤ A n ≤ Rvalⁿ`, Casoratian monotonicity (`B_n / A_n ↑ alpha`), exponential approximation `0 < alpha * A n - B n ≤ C / (33.8)ⁿ`, homogeneous/inhomogeneous Picard–Fuchs Sturm–Liouville ODEs `SLOp SA x = 0` and `SLOp SB x = 4x` on `|x| < tMax`, and Wronskian uniqueness (`SLOp_uniqueness`).
2. **Section 2 — Elementary Chebyshev Bound (`ChebyshevBound`):** Proves `eventually_lcmUpto_le_pow` (`∃ N₀, ∀ n ≥ N₀, (Nat.lcmUpto n : ℝ) ≤ (29 / 10)ⁿ`) via a self-contained explicit Chebyshev linear combination, delivering `4 · (2.9)² / 33.8 = 3364 / 3380 < 1`.
3. **Section 3 — `Γ₀(6)` Presentation & Sturm Bound (`Gamma0SixSturm`):** Constructs the 4-generator presentation of `Γ₀(6)`, proves `[SL(2, ℤ) : Γ₀(6)] ≤ 12` via 12 explicit coset representatives, and lifts Mathlib's `ModularForm.sturm_bound_levelOne_nat` via `ModularForm.norm` to `sturm_bound_G06`.
4. **Section 4 — Level-6 Modular Forms & Exact Identities (`LevelSixForms`):** Constructs `u², uv, v², H² ∈ M₂(Γ₀(6))` via Newman's `η`-quotient theorem, weight-2 Eisenstein differences `P₂, P₃, P₆`, Ramanujan's weight-4 identity `D E₂ - (1/12) E₂² = -(1/12) E₄`, and the Serre derivative `∂₂ : M₂(Γ₀(6)) → M₄(Γ₀(6))`, certifying `H² = u² + 17 uv + 72 v²`, `(1/2)(P₆ - P₂ - P₃) = u² - 72 v²`, and the weight-4 Picard–Fuchs ODE via `sturm_bound_G06`.
5. **Section 5 — Real-Axis Fricke Involution, Conjuncts 1 & 2, and ODE Identification (`RealAxisAndODE`):** Proves the real-axis Fricke involution laws under `y ↦ 1 / (6y)`, establishing **`integrableOn_periodKernel` (Conjunct 1)**, **`period_pos` (Conjunct 2)**, and transferring the weight-4 Picard–Fuchs ODE to prove `HR y = SA (tR y)` and `HR y * ER y = SB (tR y)` for all `y > 1/√6`.
6. **Section 6 — Sheet-Swap Invariance & Conjunct 4:** Proves `LR(1 / (6y)) = LR(y)` for `LR(y) = HR(y) · (ER(y) - period)`, forcing `LR'(y₀) = 0` and `alpha = period`, immediately yielding **`tendsto_A_div_B_period_inv` (Conjunct 4)**.
7. **Section 7 — Polynomial `q`-Approximations & Conjunct 3 (`Irrationality`):** Develops arbitrary-order polynomial `q`-approximations (`HasQPolyApprox`), Catalan-scaled square root preserving `4^k` denominators, and double integration preserving `4^k · lcm(1..N)²` denominators, proving `4ⁿ A n ∈ ℤ` and `4ⁿ lcm(1..n)² B n ∈ ℤ`, and combining with `eventually_lcmUpto_le_pow` (`3364 / 3380 < 1`) to prove **`irrational_period : Irrational period` (Conjunct 3)**.
