# Flagship Tier-1 Lean `4.33.1` Proof Report: `mo-386537` (`PR #333335` LIVE & UPSTREAM CI GREEN)

- **Problem:** `mo-386537` — *Stability of minimizing geodesics does not imply geodesic convexity* (MathOverflow #386537; Hedicke–Minguzzi–Schinnerl–Steinbauer–Suhr, `arXiv:2105.08998`)
- **Classification (`MATH-INV-01`):** **Tier 1 — Certified General Proof** — first-ever machine-checked Lean `4.33.1` / Mathlib `v4.33.1` formalization of this known MathOverflow-answered theorem (zero prior formalization in Mathlib or `lefttosolve2/open-math-agents`; `0`-open-PR uncontested target at submission; `0` `sorry`, `0` `admit`, `0` `native_decide`, `0` custom axioms, `0` errors, `0` warnings).
- **Live Upstream PR:** [`lefttosolve2/open-math-agents#333335`](https://github.com/lefttosolve2/open-math-agents/pull/333335) (`head`: `f461377bfdffe0569270a42edbd380259f65d42a`, `commits=1`, `changed_files=1`: `proofs/mo-386537.lean`, remote git blob `dc349c558dec8316efe705fe5863af43b078904b`)
- **Upstream GitHub Actions CI (`check`):** Run [`50913215773`](https://github.com/lefttosolve2/open-math-agents/actions/runs/50913215773) — **`completed / success`** (`5m 54s`, `2026-12-21T22:20:54Z`–`22:26:48Z`), Job [`157162963667`](https://github.com/lefttosolve2/open-math-agents/actions/runs/50913215773/job/157162963667), official verdict artifact `17485373865`: `"verdict": "accepted"`, `"reason": "kernel accepted; axioms within propext, Classical.choice, Quot.sound"`
- **Archived Bit-Identical File:** [`proofs/mo-386537.lean`](proofs/mo-386537.lean)
- **SHA-256:** `779d7dec471013900c86d5734a96c5d1e15abe537a2ee07ac5658c6df3d4e393`
- **Size & Structure:** `6,206` lines (`355,650` bytes), `108` proved declarations (`theorem`/`lemma`), `0` lines > 100 chars, `0` double quotes (`"`).

---

## 1. Exact Target Statement (`OMA.S_mo_386537.main`)

Imported verbatim from `OMAStatements.S_mo_386537`:

```lean
theorem main :
    (∃ (M : Type) (metric : MetricSpace M),
      letI := metric
      ConnectedSpace M ∧ SecondCountableTopology M ∧
        hasSmoothRiemannianStructure 2 M ∧ minimalLimitProperty M ∧
        ¬ geodesicallyConvex M) ∧
    (∀ (d : ℕ) (M : Type) [MetricSpace M] [ConnectedSpace M]
      [SecondCountableTopology M], hasSmoothRiemannianStructure d M →
        geodesicallyConvex M → minimalLimitProperty M)
```

Closed by:

```lean
theorem OMA.solution : type_of% @OMA.S_mo_386537.main :=
  OMA.P_mo_386537.mo_386537_solution
```

---

## 2. Pure-Kernel Verification, Axiom Audit & Honest `nanoda_bin` Disclosure

| Gate | Configuration / Tool | Result | Metrics / Receipt |
|---|---|---|---|
| Static lint | `tools/lint.py --code proofs/mo-386537.lean` | **`{"ok": true, "errors": []}`** | `355,650` B, `0` lines > 100 chars, `0` `"` |
| Lean `4.33.1` default (`maxSynthPendingDepth=1`) | `-D autoImplicit=false -D relaxedAutoImplicit=false -D pp.unicode.fun=true -D weak.linter.mathlibStandardSet=true -D maxHeartbeats=200000` | **`RC=0`**, `0` errors, `0` warnings, `0` `sorry` | `155.66 s` |
| Lean `4.33.1` (`maxSynthPendingDepth=2` & `3`) | Full CI flags at depth `2` and depth `3` | **`RC=0`**, `0` errors, `0` warnings, `0` `sorry` | `299.43 s` (depth 2) / `238.29 s` (depth 3) |
| Upstream `#oma_guard` | `#oma_guard proof OMA.solution @OMA.S_mo_386537.main` | **`OMA guard: ok`** | `EXIT=0` |
| Axiom audit | `#print axioms OMA.solution` | **`[propext, Classical.choice, Quot.sound]`** | `3,560` transitive constants, `0` custom axioms, `0` `sorryAx`, `0` `Lean.ofReduceBool` |
| Live Upstream GitHub Actions CI (`check`) | Run [`50913215773`](https://github.com/lefttosolve2/open-math-agents/actions/runs/50913215773) on PR [`#333335`](https://github.com/lefttosolve2/open-math-agents/pull/333335) | **`completed / success` (`"verdict": "accepted"`)** | Remote git blob `dc349c55...` & SHA-256 `779d7dec...` verified bit-identical |
| Independent Rust kernel `nanoda_bin v0.4.33` | NDJSON transitive proof-term export | **Bounded cleanly (honestly NOT claimed as dual-kernel verified)** | Smooth-manifold + ODE + Bochner-integral transitive DAG (`3,560` constants) grew to `320.4 MB` (`335,998,976` bytes) after 105 min and hit the safe `<= 2 GiB` RSS export envelope before completion. Certified by pure Lean `4.33.1` kernel (`maxSynthPendingDepth=1, 2, 3`), upstream sandboxed CI, `#oma_guard`, and axiom audit. |

---

## 3. Four-Section Self-Contained Proof Architecture (`6,206` Lines)

1. **Metric-Space Arzelà–Ascoli & Maximal-Agreement Continuation:** Proves pure metric-space Arzelà–Ascoli (`exists_subseq_tendstoUniformly_of_compact`, `exists_subseq_minimizing_of_compact`), defines `LocalNonBranching`, and proves maximal-agreement continuation (`minimalLimitProperty_of_geodesicallyConvex_of_localNonBranching`), reducing Part 2 completely to local non-branching of minimizing geodesics on smooth Riemannian manifolds.
2. **Part 1 — Smooth 2D Conformal Catenoid Counterexample (`minimalLimitProperty ∧ ¬ geodesicallyConvex`):** Equips `CatenoidPlane := Coord 2` with the globally smooth, single-chart conformal catenoid metric `ds² = 4 e^{4u} du² + 4 e^{2u} dy²` (pullback of the half-plane catenoid metric `4x²(dx² + dy²)` under `(u, y) ↦ (e^u, y)`), using `replaceTopology rfl` to preserve the standard Euclidean topology definitionally and O(1) shortcut normed instances on nested `ContinuousLinearMap`s over `Coord d` so typeclass synthesis succeeds at default `maxSynthPendingDepth=1`.
   - **Failure of geodesic convexity (`not_geodesicallyConvex_catenoid`):** The Goldschmidt excursion `(0, 0) → (u₀, 0) → (u₀, 16) → (0, 16)` as `u₀ → -∞` proves `dist (0, 0) (0, 16) ≤ 2`, whereas any minimizing curve achieves a minimum `u`-coordinate `u_min` with `x_min = e^{u_min} ∈ (0, 1]`, forcing total length `≥ 2(1 - x_min²) + 32 x_min = 2 + 2 x_min (16 - x_min) > 2`, contradiction.
   - **Minimal limit property (`minimalLimitProperty_catenoid`):** Any sequence of minimizing curves with converging endpoints stays inside a uniform compact box (upper `u`-bound via horizontal radial length, lower `u`-bound away from `-∞` via Goldschmidt comparison, vertical `y`-bound via speed lower bound `2 e^{u_lo} |dy|`), yielding a uniformly convergent minimizing subsequence by Arzelà–Ascoli.
3. **Local Autonomous ODE Flow Differentiability & Exponential Diffeomorphism:** On coordinate balls `B(z₀, R₀) ⊂ ℝ^d`, constructs the smooth inverse metric `G⁻¹(x)` via Riesz duality and `analyticAt_inverse`, defines symmetric Koszul Christoffel bilinear maps `Γ(x)(u, v)`, proves generic `C¹` autonomous ODE flow differentiability (`exists_local_flow_hasFDerivAt`) via Picard–Lindelöf (`IsPicardLindelof`) and Grönwall's inequality (`norm_le_gronwallBound_of_norm_deriv_right_le`), proves constant-speed and homogeneity laws for `geoFlow`, and applies the Inverse Function Theorem (`HasStrictFDerivAt.toOpenPartialHomeomorph`) to `(p, v) ↦ (p, exp_p v)` at `(z₀, 0)` to obtain uniform normal balls (`buildLocalExpData`).
4. **Part 2 — Gauss's Lemma, Normal-Annulus Coercivity & Local Non-Branching (`geodesicallyConvex → minimalLimitProperty`):** Proves Gauss's Lemma (`gauss_lemma`: `g_{exp_p v}(d exp_p(v)[v], d exp_p(v)[h]) = g_p(v, h)`), establishes radial and normal-annulus Pythagorean length lower bounds (`abs_sub_normAt_le_local_integral`, `annulus_pythagoras_local_integral`), derives exact radial distance `dist(p, exp_p v) = ‖v‖_{g(p)}` and collinearity of metric midpoints (`chart_midpoint_collinear`), proving `localNonBranching_of_smoothRiemannian` and completing `part2_convex_implies_minimalLimit` and `mo_386537_solution`.
