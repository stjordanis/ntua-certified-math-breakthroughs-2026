# Flagship Tier-1 Lean `4.33.1` Proof Report: `mo-500179` (`PR #334276` LIVE & UPSTREAM CI GREEN — 110th Unique Live CI-Green PR!)

- **Problem:** `mo-500179` — *Real analyticity of weakly `s`-harmonic functions* (MathOverflow #500179: every weakly `s`-harmonic function $u : \mathbb{R}^n \to \mathbb{R}$ ($n > 0$, $0 < s < 1$) on the open unit ball $B_1(0) \subset \mathbb{R}^n$ with weighted integrability $u(x) / (1 + \|x\|^{n + 2s}) \in L^1(\mathbb{R}^n)$ agrees almost everywhere on $B_1(0)$ with a real-analytic function $v$ on $B_1(0)$; classical interior real-analyticity theorem for the nonlocal fractional Laplacian $(-\Delta)^s u = 0$ on open balls)
- **Classification (`MATH-INV-01`):** **Tier 1 — Certified General Proof** — first-ever machine-checked Lean `4.33.1` / Mathlib `v4.33.1` formalization of interior real-analyticity for weakly `s`-harmonic functions in arbitrary positive dimension $n > 0$ and order $s \in (0, 1)$ (classical nonlocal elliptic regularity theorem; zero prior formalization in Mathlib or `lefttosolve2/open-math-agents`; sole proof PR ever opened on `mo-500179` — `0` competing open PRs; `0` `sorry`, `0` `admit`, `0` `native_decide`, `0` `set_option`, `0` custom axioms, `0` errors).
- **Live Upstream PR:** [`lefttosolve2/open-math-agents#334276`](https://github.com/lefttosolve2/open-math-agents/pull/334276) (`open`, `head`: `598795fce068d8776de58fc0ebf3f3e927acb99d`, `commits=28` [27 upstream `main` sync commits + 1 proof commit `598795fce068`], `changed_files=1`: `proofs/mo-500179.lean`, `additions=7953`, `deletions=0`, remote git blob `ff14e420658e877989c95a210cdf8c849a310d87`)
- **Upstream GitHub Actions CI (`check`):** Run [`51062465731`](https://github.com/lefttosolve2/open-math-agents/actions/runs/51062465731) — **`completed / success`** (`4m 12s` job / `4m 21s` run, `2026-12-22T12:53:35Z`–`12:57:56Z`), Job [`157662027591`](https://github.com/lefttosolve2/open-math-agents/actions/runs/51062465731/job/157662027591) (`14 / 14` steps `completed / success`), official verdict artifact `17547968478` (archived bit-identically at [`pr_334276_verdict.json`](pr_334276_verdict.json)): `"verdict": "accepted"`, `"ok": true`, `"errors": []`, `"reason": "kernel accepted; axioms within propext, Classical.choice, Quot.sound"`, `"OMA guard: ok"`, `OMA_AUDIT_a24241d162bb8d6e8188544a4719446e`, `0` errors (non-blocking Mathlib linter warnings — deprecated `ContinuousLinearMap.smul_apply`, `ContinuousMultilinearMap.smul_apply`, `ContinuousMultilinearMap.sum_apply`, `ofReal_norm_eq_enorm`, `Set.mem_setOf_eq`, plus `unusedSimpArgs` and `unusedVariables` `h12` — logged in the `verdict.json` tail)
- **Archived Bit-Identical Proof File:** [`proofs/mo-500179.lean`](proofs/mo-500179.lean)
- **SHA-256 (Disk == Remote Blob):** `a2784c8448b5bf65240a574dcd9f2e918ca571d865d4211a02f655d5b530d7e4`
- **Archived Official CI Verdict Artifact:** [`pr_334276_verdict.json`](pr_334276_verdict.json) (`6,517` bytes, SHA-256 `25c0876a153bea224c17c87bc3a20ec6ec92f00e7a9e604cc99b4e11c62b4e79`, bit-identical to upstream Artifact `17547968478` `verdict.json`)
- **Upstream Statement SHA-256 (`statements/mo-500179.lean`, blob `5d32f849...`):** `1df10c901015f5c8c66886ce61e9295a28203b5e8748745197f422af0121d7cf`
- **Size & Structure:** `7,953` lines (`523,373` bytes = `511.11` KiB ≤ `512` KiB upstream cap, Unix LF), `134` proved declarations (`17` `theorem` + `117` `lemma`, plus `28` `def`, `1` `abbrev`, `0` `structure`, `0` `instance`), `0` `set_option`, `0` double quotes (`"`).

---

## 1. Exact Target Statement (`OMA.S_mo_500179.main`)

Imported verbatim from `OMAStatements.S_mo_500179`:

```lean
abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

noncomputable def testKernel {n : ℕ} (s : ℝ) (φ : Space n → ℝ)
    (x y : Space n) : ℝ :=
  (2 * φ x - φ (x + y) - φ (x - y)) / ‖y‖ ^ ((n : ℝ) + 2 * s)

noncomputable def testFractionalLaplacian {n : ℕ} (s : ℝ) (φ : Space n → ℝ)
    (x : Space n) : ℝ :=
  ∫ y, testKernel s φ x y

theorem main : ∀ (n : ℕ), 0 < n → ∀ (s : ℝ), 0 < s → s < 1 →
    ∀ (u : Space n → ℝ),
    Integrable (fun x => u x / (1 + ‖x‖ ^ ((n : ℝ) + 2 * s))) →
    (∀ φ : Space n → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ Metric.ball (0 : Space n) 1 →
      (∀ x : Space n, Integrable (testKernel s φ x)) ∧
        Integrable (fun x => u x * testFractionalLaplacian s φ x) ∧
        (∫ x, u x * testFractionalLaplacian s φ x) = 0) →
    ∃ v : Space n → ℝ, AnalyticOnNhd ℝ v (Metric.ball (0 : Space n) 1) ∧
      u =ᵐ[volume.restrict (Metric.ball (0 : Space n) 1)] v
```

Closed verbatim at [`proofs/mo-500179.lean`](proofs/mo-500179.lean) (`L7950`–`L7953`) by:

```lean
theorem OMA.solution : type_of% @OMA.S_mo_500179.main := by
  intro n hn s hs0 hs1 u hu_wt hu_weak
  exact OMA.Mo500179.analytic_of_weak_fractional_harmonic hn hs0 hs1 hu_wt
    (fun φ h1 h2 h3 => (hu_weak φ h1 h2 h3).2.2)
```

---

## 2. Pure-Kernel Verification, Axiom Audit & Honest `nanoda_bin` Disclosure

| Gate | Configuration / Tool | Result | Metrics / Receipt |
|---|---|---|---|
| Static size & token audit | Upstream `<= 512` KiB cap, comment-stripped forbidden-token scan | **`PASS`** | `523,373` B (`511.11` KiB ≤ `512` KiB), `7,953` L, `0` `sorry`, `0` `admit`, `0` `native_decide`, `0` `axiom`, `0` `set_option`, `0` `"`, `0` `partial`/`extern`/`opaque` |
| Upstream `#oma_guard` | `#oma_guard proof OMA.solution @OMA.S_mo_500179.main` (inside CI Run `51062465731`) | **`OMA guard: ok`** | `OMA_AUDIT_a24241d162bb8d6e8188544a4719446e` |
| Axiom audit | `#print axioms OMA.solution` (inside CI Run `51062465731`) | **`[propext, Classical.choice, Quot.sound]`** | `0` custom axioms, `0` `sorryAx`, `0` `Lean.ofReduceBool` |
| Live Upstream GitHub Actions CI (`check`) | Run [`51062465731`](https://github.com/lefttosolve2/open-math-agents/actions/runs/51062465731) / Job [`157662027591`](https://github.com/lefttosolve2/open-math-agents/actions/runs/51062465731/job/157662027591) / Artifact `17547968478` on PR [`#334276`](https://github.com/lefttosolve2/open-math-agents/pull/334276) | **`completed / success` (`"verdict": "accepted"`)** | `4m 12s` job / `4m 21s` run (`2026-12-22T12:53:35Z`–`12:57:56Z`), `14 / 14` steps `completed / success`; remote git blob `ff14e420...` & SHA-256 `a2784c84...` bit-identical; official artifact `verdict.json` archived bit-identically at [`pr_334276_verdict.json`](pr_334276_verdict.json) (`25c0876a...`); `0` errors (non-blocking Mathlib deprecation / linter warnings logged in `verdict.json` tail) |
| Independent Rust kernel `nanoda_bin v0.4.33` | NDJSON transitive proof-term export | **Not claimed as dual-kernel verified (full-Mathlib PDE/Bochner DAG exceeds `<= 2 GiB` WSL RSS envelope)** | Full `import Mathlib` (via `OMAStatements.S_mo_500179`) real-analytic + Bochner-integral + spherical-measure + mollifier transitive proof DAG exceeds the safe `<= 2 GiB` WSL RSS export envelope (matching `mo-93456`, `mo-433240`, and `mo-386537`). Certified by pure Lean `4.33.1` kernel inside upstream sandboxed CI (`Run 51062465731`), `#oma_guard`, and axiom audit. |

---

## 3. Five-Section Self-Contained Nonlocal PDE & Fractional Poisson Kernel Proof Architecture (`7,953` Lines)

The standalone proof `OMA.Mo500179` (`L25`–`L7948`, importing `OMAStatements.S_mo_500179`) establishes real-analyticity of weakly `s`-harmonic functions on $B_1(0) \subset \mathbb{R}^n$ in five sections (`Mod1`–`Mod5`):

1. **`Mod1` (`L28`–`L1949`) — Vieta Quadratic Change of Variables, Polar Coordinates, Poisson Normalization & Torsion Fractional Laplacian:** Defines the Euler beta integral constant `Cs` (`L32`) and proves positivity and inversion symmetry (`Cs_pos`, `L58`; `Cs_eq_inv`, `L74`). Introduces the Vieta substitution `vietaDisc`, `uPlus`, `vMinus`, `wMap` (`L104`–`L109`) to evaluate the two 1D radial integrals (`theorem poisson_1d_sum_eq_Cs`, `L388`; `theorem torsion_1d_eq_Cs`, `L1192`). Develops spherical polar integration (`integral_eq_integral_toSphere_Ioi`, `L1299`), defines the normalizing constant `cns` (`L1396`), the fractional Poisson kernel `pK` (`L1412`), the torsion function `torsion(x) = (1 - ‖x‖²)_+^s` (`L1414`), and ray-sphere roots `rayRootB`/`rayRootA` (`L1416`–`L1418`), proving exact Poisson kernel normalization $\int_{\|y\| > r} P_r(x, y)\,dy = 1$ (`theorem poissonKernel_integral_eq_one`, `L1533`) and constant fractional Laplacian of the torsion barrier (`theorem torsion_fractionalLaplacian_eq`, `L1693`).
2. **`Mod2` (`L1951`–`L3635`) — Sphere Inversion (Kelvin Transform), Riesz Principal Value & Exact Fractional Laplacian of the Extended Poisson Kernel:** Defines sphere inversion `sInv` (`L1983`), Householder reflection `householderCLM` (`L2065`), and the Fréchet derivative `sphereInvDeriv` (`L2091`), certifying the exact Jacobian determinant (`abs_det_sphereInvDeriv`, `L2126`). Proves vanishing of the singular Riesz principal-value integral (`theorem riesz_pv_eq_zero`, `L2492`). Defines the extended Poisson kernel `pKExt` (`L2721`) and computes its exact fractional Laplacian on $B_1(0)$ and $B_r(0)$ via Kelvin-transform pullback (`theorem poissonKernelExt_unit_fractionalLaplacian_eq`, `L3469`; `theorem poissonKernelExt_fractionalLaplacian_eq`, `L3568`).
3. **`Mod3` (`L3637`–`L5332`) — Boundary Continuity, Fubini-Justified Pointwise `s`-Harmonicity, Maximum Principle & Smooth Poisson Representation:** Defines the weighted tail space `L1Wt` (`L3640`) and the fractional Poisson extension `pExt` (`L3834`), establishing global continuity up to $\partial B_r(0)$ (`theorem continuous_poissonExt`, `L4125`). Derives uniform second-difference and $L^1$ kernel estimates (`poissonKernelExt_second_diff_bound`, `L4187`; `poissonKernel_ball_L1_bound`, `L4710`) justifying Fubini interchange to prove pointwise `s`-harmonicity of `pExt` (`theorem poissonExt_fractionalLaplacian_eq_zero`, `L5013`). Establishes the fractional maximum principle via the torsion barrier (`theorem fractionalLaplacian_max_principle`, `L5230`) and deduces the exact Poisson representation formula for continuous `s`-harmonic functions (`theorem smooth_poisson_representation`, `L5307`).
4. **`Mod4` (`L5334`–`L6742`) — Smooth Bump Mollification, Weighted $L^1_{2s}$ Convergence & Radius-Averaged Singularity-Free Poisson Representation:** Constructs smooth compactly supported mollifiers `sBump`, `mK`, `mollify` (`L5337`–`L5344`), proving smoothness (`contDiff_mollify`, `L5399`), weighted integrability preservation (`hasL1Weight_mollify`, `L5459`), and $L^1_{2s}$ convergence (`tendsto_hasL1Weight_mollify`, `L5616`). Transfers weak `s`-harmonicity to pointwise `s`-harmonicity of mollifications (`theorem mollify_testKernel_eq_zero`, `L6088`). Introduces the radius-averaged Poisson kernel `avgPK` and representation `avgPR` (`L6181`–`L6183`) eliminating the boundary singularity (`theorem avgPoissonKernel_bound`, `L6185`), and passes to the limit $\delta \to 0$ to certify $u =^{\mathrm{ae}} \mathrm{avgPR}(n, s, r_1, r_2, u)$ on $B_{r_0}(0)$ (`theorem ae_eq_avgPoissonRep_on_ball`, `L6543`).
5. **`Mod5` (`L6744`–`L7946`) — Explicit Multilinear Power-Series Expansion & Exhaustion Gluing on $B_1(0)$:** Constructs explicit continuous multilinear monomials `monoIndexEquiv` (`L6774`), `monoLQ` (`L6804`), binomial-quadratic power-series terms `pqMLM` (`L7001`, convergence `powQuadMLM_hasSum`, `L7063`), multilinear tensor products `tensorMLM` (`L7142`), and kernel Taylor coefficients `pTMLM` (`L7248`) with uniform geometric norm bounds (`poissonTermMLM_bound_and_hasSum`, `L7294`). Integrates term-by-term to prove real-analyticity of `avgPR` on $B_{r_1}(0)$ (`theorem analyticOnNhd_avgPoissonRep`, `L7516`), glues compatible analytic representatives on concentric balls $B_{r_0(k)}(0) \uparrow B_1(0)$ via `eqOn_open_of_continuousOn_ae_eq` (`L7824`) in `theorem analytic_of_weak_fractional_harmonic` (`L7843`), and closes `OMA.solution` (`L7950`–`L7953`).
