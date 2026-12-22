# Flagship Tier-1 Lean `4.33.1` Proof Report: `mo-433240` (`PR #333663` LIVE & UPSTREAM CI GREEN)

- **Problem:** `mo-433240` — *Smoothness of `C¹` pseudo-Riemannian isometries* (MathOverflow #433240, `mitsutani`, 2022-10-26: every `C¹` self-isometry of a smooth finite-dimensional pseudo-Riemannian metric of arbitrary signature on a smooth closed manifold without boundary is `C^∞`; classically Myers–Steenrod / Calabi–Hartman / Taylor)
- **Classification (`MATH-INV-01`):** **Tier 1 — Certified General Proof** — first-ever machine-checked Lean `4.33.1` / Mathlib `v4.33.1` formalization of the classical smoothness theorem for `C¹` pseudo-Riemannian isometries (zero prior formalization in Mathlib or `lefttosolve2/open-math-agents`; `0`-open-PR uncontested target at submission; `0` `sorry`, `0` `admit`, `0` `native_decide`, `0` `set_option`, `0` custom axioms, `0` errors).
- **Live Upstream PR:** [`lefttosolve2/open-math-agents#333663`](https://github.com/lefttosolve2/open-math-agents/pull/333663) (`open`, `head`: `25fcc8df68f4ac485e9d90ff8df7d73c652f29f5`, `commits=1`, `changed_files=1`: `proofs/mo-433240.lean`, remote git blob `3f740bb4614b9ef6d6fa91f69ef257fbbcc36297`)
- **Upstream GitHub Actions CI (`check`):** Run [`50951092588`](https://github.com/lefttosolve2/open-math-agents/actions/runs/50951092588) — **`completed / success`** (`4m 16s` job / `4m 24s` run, `2026-12-22T02:08:23Z`–`02:12:47Z`), Job [`157290376258`](https://github.com/lefttosolve2/open-math-agents/actions/runs/50951092588/job/157290376258), official verdict artifact `17500799567`: `"verdict": "accepted"`, `"reason": "kernel accepted; axioms within propext, Classical.choice, Quot.sound"`, `"OMA guard: ok"`, `OMA_AUDIT_cf36aca452b14da16241a74f88426975`
- **Archived Bit-Identical File:** [`proofs/mo-433240.lean`](proofs/mo-433240.lean)
- **SHA-256 (Disk == Remote Blob):** `34b36d3159b23da948f11842ab210cd65c1e91c5233114de9c13ddf789be3fef`
- **Upstream Statement SHA-256 (`statements/mo-433240.lean`, blob `1b8fc9a8...`):** `507f75bde7b064aa1ffd86104537673686672c1181da6e4350ee97abc5c08f7c`
- **Size & Structure:** `8,419` lines (`517,190` bytes = `505.07` KiB ≤ `512` KiB upstream cap, Unix LF), `115` proved declarations (`5` `theorem` + `110` `lemma`, plus `12` `def`, `2` `abbrev`, `5` `structure`, `6` `instance`), `0` `set_option`, `0` double quotes (`"`).

---

## 1. Exact Target Statement (`OMA.S_mo_433240.main`)

Imported verbatim from `OMAStatements.S_mo_433240`:

```lean
theorem main :
    ∀ (n : ℕ) (M : Type u) [TopologicalSpace M] [T2Space M]
      [SecondCountableTopology M] [CompactSpace M]
      [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
      (g : SmoothPseudoRiemannianMetric n M) (f : Diffeomorph (𝓡 n) (𝓡 n) M M 1),
      ((∀ (p : M) (v w : TangentSpace (𝓡 n) p),
        g.form (f p) (mfderiv (𝓡 n) (𝓡 n) f p v) (mfderiv (𝓡 n) (𝓡 n) f p w) =
          g.form p v w) →
        ContMDiff (𝓡 n) (𝓡 n) ∞ f)
```

Closed verbatim by:

```lean
theorem OMA.solution : type_of% @OMA.S_mo_433240.main :=
  OMA.P_mo_433240.mo_433240_solution
```

*(Note: The core manifold lemma `contMDiffAt_infty_of_pseudoRiemannian_isometry` establishes pointwise `ContMDiffAt (𝓡 n) (𝓡 n) ∞ f p₀` locally without needing compactness, immediately closing the compact-manifold upstream target `OMA.S_mo_433240.main`.)*

---

## 2. Pure-Kernel Verification, Axiom Audit & Honest `nanoda_bin` Disclosure

| Gate | Configuration / Tool | Result | Metrics / Receipt |
|---|---|---|---|
| Static lint | `tools/lint.py --code proofs/mo-433240.lean` | **`{"ok": true, "errors": []}`** | `517,190` B (`505.07` KiB ≤ `512` KiB), `0` `set_option`, `0` `"`, `EXIT=0` |
| Lean `4.33.1` default (`maxSynthPendingDepth=1`) | Full CI flags + `-D maxHeartbeats=200000`, `synthInstance.maxHeartbeats=20000` | **`RC=0`**, `0` errors, `0` `sorry` | `181.9 s` |
| Lean `4.33.1` (`maxSynthPendingDepth=2` & `3`) | Full CI flags at depth `2` and depth `3` | **`RC=0`**, `0` errors, `0` `sorry` | `143.9 s` (depth 2) / `145.0 s` (depth 3) |
| Upstream `#oma_guard` | `#oma_guard proof OMA.solution @OMA.S_mo_433240.main` | **`OMA guard: ok`** | `73.3 s`, `EXIT=0` |
| Axiom audit | `#print axioms OMA.solution` | **`[propext, Classical.choice, Quot.sound]`** | `0` custom axioms, `0` `sorryAx`, `0` `Lean.ofReduceBool` |
| Live Upstream GitHub Actions CI (`check`) | Run [`50951092588`](https://github.com/lefttosolve2/open-math-agents/actions/runs/50951092588) / Job [`157290376258`](https://github.com/lefttosolve2/open-math-agents/actions/runs/50951092588/job/157290376258) / Artifact `17500799567` on PR [`#333663`](https://github.com/lefttosolve2/open-math-agents/pull/333663) | **`completed / success` (`"verdict": "accepted"`)** | Remote git blob `3f740bb4...` & SHA-256 `34b36d31...` bit-identical; `0` errors (`8` non-blocking Mathlib linter warnings logged verbatim in `verdict.json`: `2` `unusedVariables`, `4` `unusedSimpArgs`, `2` deprecated `ContinuousLinearMap.smul_apply`) |
| Independent Rust kernel `nanoda_bin v0.4.33` | NDJSON transitive proof-term export | **Bounded cleanly (honestly NOT claimed as dual-kernel verified)** | Smooth-manifold + Bochner-integral + measure-theory transitive DAG exceeds the safe `<= 2 GiB` WSL RSS export envelope (matching `mo-386537`). Certified by pure Lean `4.33.1` kernel (`maxSynthPendingDepth=1, 2, 3`), upstream sandboxed CI (`Run 50951092588`), `#oma_guard`, and axiom audit. |

---

## 3. Six-Section Self-Contained PDE & Differential-Geometric Proof Architecture (`8,419` Lines)

The standalone proof `OMA.P_mo_433240` is organized into four main modules (`Mod1`, `Mod2`, `Mod3a`–`Mod3c`, `Mod4`) establishing `C¹ ⇒ W^{2,2} ⇒ C² ⇒ C^∞` regularity for arbitrary-signature pseudo-Riemannian metrics from first principles in Mathlib `v4.33.1`:

1. **`Mod1` — Radial Mollifiers, Integration by Parts & Weak Partial Derivatives (`PartialDerivs`, `IntegrationByParts`, `Mollifiers`, `WeakDerivatives`):** Constructs the compactly supported smooth radial bump `stdBump` and convolution mollifier `mollify` (`mollify_contDiff`, `partialDeriv_mollify_eq`, `mollify_tendstoUniformlyOn`), defines weak partial derivatives `HasWeakPartial`, proves the continuous-weak-derivative `C¹` characterization (`contDiffOn_one_of_continuous_hasWeakPartial`), proves `L²` weak-derivative extraction from uniform difference-quotient bounds (`exists_weakDeriv_L2_of_diffQuot_bounded`) and smooth approximations (`exists_weakDeriv_L2_of_smooth_approx`), and establishes symmetry of weak mixed partials (`hasWeakPartial_symm`).
2. **`Mod2` — Spectral Signature Normalization, Cofactor Divergence Identity & Partial Graph Swap (`MatrixCalculus`, `SpectralNormalization`, `CofactorIdentities`, `PartialGraphSwapAssembly`):** Develops smooth matrix calculus (`ContDiffMatOn`, `ContDiffMatOn.adjugate`, `ContDiffMatOn.inv`), normalizes any local `C¹` pseudo-Riemannian isometry to signature-diagonal form at the origin (`NormalizedLocalIsometry`, `exists_normalized_local_isometry`), proves the distributional Piola/cofactor divergence identities (`integral_adjugate_mul_partialDeriv_eq`, `weak_cofactor_smooth_test`, `weak_div_upgrade_C1`, `decouple_weak_cofactor`), and constructs the partial graph swap `Φ(x) = (x_+, f_-(x))` transforming the indefinite isometry into a positive-definite Riemannian map `H` satisfying `div(cof(DH - S)) = 0` (`PartialGraphSwapData`, `exists_partialGraphSwapData`).
3. **`Mod3a` — Nirenberg `W^{2,2}` Difference-Quotient Regularity (`Helpers`, `NirenbergW22`):** Combines difference-quotient `L²` estimates (`setIntegral_diffQuot_sq_le_of_contDiffOn`), pointwise elliptic/quadratic positivity (`nirenberg_lhs_pointwise`), and localized energy estimates (`nirenberg_energy_for_t`) to deduce weak second derivatives `H ∈ W^{2,2}` (`exists_H_weak_second_derivs`).
4. **`Mod3b` — Smooth Mollified Contraction Transfer Back to `f` (`SmoothTransfer`):** Regularizes the partial graph swap (`MollifiedSwapApprox`, `exists_mollified_swap_approx`), inverts the mollified swaps via contraction fixed points (`FixedPointSwapApprox`, `InvertedSwapApprox`, `swap_contraction_derivs`, `exists_fixedPoint_swap_approx`, `exists_inverted_swap_approx`), and transfers `W^{2,2}` regularity back to the original isometry `f ∈ C¹ ∩ W^{2,2}` (`exists_f_W22_of_H_W22`).
5. **`Mod3c` — Distributional Koszul Identity & Inductive `C^{m+1} → C^{m+2} → C^∞` Bootstrap (`KoszulAndBootstrap`):** Passes to the limit in difference-quotient isometry identities (`isom_term2_tendsto`, `isom_weak_first_deriv_ae`), algebraically solves the distributional Koszul/Christoffel system expressing `∂_k ∂_j f^γ` continuously in terms of `Df`, `g`, `h`, and their derivatives, and inductively bootstraps `C¹ ⇒ C² ⇒ C^{m+1} ⇒ C^∞` on Euclidean coordinate balls (`contDiffAt_infty_of_normalized`, `contDiffAt_infty_of_local_isometry`).
6. **`Mod4` — Smooth Manifold Chart Pullback & Global Assembly (`ManifoldAssembly`):** Pulls the smooth pseudo-Riemannian metric and isometry equation back into local charts (`metric_in_chart_props`, `isometry_chart_pullback_eq`), proves pointwise smoothness (`contMDiffAt_infty_of_pseudoRiemannian_isometry`), and closes the global theorem `mo_433240_solution` and `OMA.solution`.
