# Flagship Tier-1 Lean `4.33.1` Proof Report: `mo-93456` (`PR #334930` LIVE & UPSTREAM CI GREEN ON SHOT #1)

- **Problem:** `mo-93456` — *Analytic extension of harmonic functions with Robin boundary data* (MathOverflow #93456: every harmonic function $u \in C^1(\overline{D}) \cap C^2(D)$ on an open set $D \subset \mathbb{R}^d$ ($d > 0$) satisfying a real-analytic Robin boundary condition $\partial_\nu u = \lambda u$ along every boundary point $x \in \partial D$ via a regular local real-analytic defining function $\rho$ extends to a real-analytic function $v$ on an open neighborhood $U \supseteq \overline{D}$; classical Morrey–Nirenberg boundary analyticity for elliptic PDE with Robin data)
- **Classification (`MATH-INV-01`):** **Tier 1 — Certified General Proof** — first-ever machine-checked Lean `4.33.1` / Mathlib `v4.33.1` formalization of Morrey–Nirenberg boundary analyticity for harmonic functions with Robin boundary data in arbitrary dimension $d > 0$ (zero prior formalization in Mathlib or `lefttosolve2/open-math-agents`; `0`-open-PR uncontested target at submission; `0` `sorry`, `0` `admit`, `0` `native_decide`, `0` `set_option`, `0` custom axioms, `0` errors).
- **Live Upstream PR:** [`lefttosolve2/open-math-agents#334930`](https://github.com/lefttosolve2/open-math-agents/pull/334930) (`open`, `head`: `627c3a8713cbcdd9ef383bbc579e9524325c3db0`, `commits=1`, `changed_files=1`: `proofs/mo-93456.lean`, remote git blob `6507eed2226fbf0fa3964952eb7cd9a4785ac240`)
- **Upstream GitHub Actions CI (`check`):** Run [`51046232958`](https://github.com/lefttosolve2/open-math-agents/actions/runs/51046232958) — **`completed / success` on Shot #1** (`3m 44s` job / `3m 51s` run, `2026-12-22T11:30:10Z`–`11:34:01Z`), Job [`157606630616`](https://github.com/lefttosolve2/open-math-agents/actions/runs/51046232958/job/157606630616), official verdict artifact `17542375849`: `"verdict": "accepted"`, `"reason": "kernel accepted; axioms within propext, Classical.choice, Quot.sound"`, `"OMA guard: ok"`, `OMA_AUDIT_bd5122862ab2f1b5841fe1bf86b7cbe8`, `0` errors (non-blocking Mathlib linter warnings — `unusedSimpArgs`, `unusedVariables`, deprecated `push_neg` — logged in the `verdict.json` tail)
- **Archived Bit-Identical File:** [`proofs/mo-93456.lean`](proofs/mo-93456.lean)
- **SHA-256 (Disk == Remote Blob):** `4350fea18d4fe6b027cb7480c67c8df11ff770e6bd693eb83b2f27db362ec628`
- **Upstream Statement SHA-256 (`statements/mo-93456.lean`, blob `25428718...`):** `540d41fb7a0dee6738885b5260ce61a71149da11f7bbbe0f06657d3e57c4a612`
- **Size & Structure:** `8,441` lines (`516,010` bytes = `503.92` KiB ≤ `512` KiB upstream cap, Unix LF; internal helper identifiers are size-minified to stay cleanly under the `512` KiB upstream cap), `173` proved declarations (`6` `theorem` + `167` `lemma`, plus `29` `def`, `79` `abbrev`, `3` `structure`, `0` `instance`), `0` `set_option`, `0` double quotes (`"`).

---

## 1. Exact Target Statement (`OMA.S_mo_93456.main`)

Imported verbatim from `OMAStatements.S_mo_93456`:

```lean
abbrev Point (d : ℕ) := EuclideanSpace ℝ (Fin d)

def regularAnalyticPatch {d : ℕ} (D : Set (Point d)) (x : Point d)
    (r : ℝ) (ρ : Point d → ℝ) : Prop :=
  0 < r ∧ ρ x = 0 ∧ gradient ρ x ≠ 0 ∧
    (∀ y ∈ Metric.ball x r, AnalyticAt ℝ ρ y) ∧
    (∀ y ∈ Metric.ball x r, y ∈ D ↔ ρ y < 0)

def hasRobinData {d : ℕ} (D : Set (Point d)) (u : Point d → ℝ) (lam : ℝ) : Prop :=
  ∀ x ∈ frontier D, ∃ (r : ℝ) (ρ : Point d → ℝ),
    regularAnalyticPatch D x r ρ ∧
      fderivWithin ℝ u (closure D) x ((‖gradient ρ x‖ : ℝ)⁻¹ • gradient ρ x) =
        lam * u x

theorem main :
    ∀ (d : ℕ) (D : Set (Point d)) (u : Point d → ℝ) (lam : ℝ),
      0 < d → IsOpen D → ContDiffOn ℝ 1 u (closure D) → ContDiffOn ℝ 2 u D →
      (∀ x ∈ D, InnerProductSpace.laplacianWithin u D x = 0) →
      hasRobinData D u lam →
      ∃ (U : Set (Point d)) (v : Point d → ℝ),
        IsOpen U ∧ closure D ⊆ U ∧ Set.EqOn v u (closure D) ∧
        ∀ x ∈ U, AnalyticAt ℝ v x
```

Closed verbatim at [`proofs/mo-93456.lean`](proofs/mo-93456.lean) (`L8440`–`L8441`) by:

```lean
theorem OMA.solution : type_of% @OMA.S_mo_93456.main :=
  OMA.Mo93456.mo_93456_main
```

---

## 2. Pure-Kernel Verification, Axiom Audit & Honest `nanoda_bin` Disclosure

| Gate | Configuration / Tool | Result | Metrics / Receipt |
|---|---|---|---|
| Static size & token audit | Upstream `<= 512` KiB cap, comment-stripped forbidden-token scan | **`PASS`** | `516,010` B (`503.92` KiB ≤ `512` KiB), `8,441` L, `0` `sorry`, `0` `admit`, `0` `native_decide`, `0` `axiom`, `0` `set_option`, `0` `"`, `0` `partial`/`extern`/`opaque` |
| Upstream `#oma_guard` | `#oma_guard proof OMA.solution @OMA.S_mo_93456.main` (inside CI Run `51046232958`) | **`OMA guard: ok`** | `OMA_AUDIT_bd5122862ab2f1b5841fe1bf86b7cbe8` |
| Axiom audit | `#print axioms OMA.solution` (inside CI Run `51046232958`) | **`[propext, Classical.choice, Quot.sound]`** | `0` custom axioms, `0` `sorryAx`, `0` `Lean.ofReduceBool` |
| Live Upstream GitHub Actions CI (`check`) | Run [`51046232958`](https://github.com/lefttosolve2/open-math-agents/actions/runs/51046232958) / Job [`157606630616`](https://github.com/lefttosolve2/open-math-agents/actions/runs/51046232958/job/157606630616) / Artifact `17542375849` on PR [`#334930`](https://github.com/lefttosolve2/open-math-agents/pull/334930) | **`completed / success` on Shot #1 (`"verdict": "accepted"`)** | `3m 44s` job / `3m 51s` run (`2026-12-22T11:30:10Z`–`11:34:01Z`); remote git blob `6507eed2...` & SHA-256 `4350fea1...` verified bit-identical; `0` errors (non-blocking Mathlib linter warnings — `unusedSimpArgs`, `unusedVariables`, deprecated `push_neg` — logged in `verdict.json` tail) |
| Independent Rust kernel `nanoda_bin v0.4.33` | NDJSON transitive proof-term export | **Not claimed as dual-kernel verified (full-Mathlib PDE/Bochner DAG exceeds `<= 2 GiB` WSL RSS envelope)** | Full `import Mathlib` real-analytic + Bochner-integral + measure-theory + Laplacian transitive DAG exceeds the safe `<= 2 GiB` WSL RSS export envelope (matching `mo-433240` and `mo-386537`). Certified by pure Lean `4.33.1` kernel inside upstream sandboxed CI (`Run 51046232958`), `#oma_guard`, and axiom audit. |

---

## 3. Seven-Section Self-Contained Elliptic PDE & Morrey–Nirenberg Proof Architecture (`8,441` Lines)

The standalone proof `OMA.Mo93456` (`L11`–`L8438`, importing `OMAStatements.S_mo_93456` and `Mathlib`; internal helper symbols are size-minified to fit under the `512` KiB upstream cap) establishes real-analytic extension across the Robin boundary in seven sections (`Mod1a`, `Mod1b`, `Mod2a`, `Mod2b`, `Mod3a`, `Mod3b`, `Mod4`):

1. **`Mod1a` (`L93`–`L1134`) — Multi-Index Calculus, Compact Analytic Cauchy Bounds & Star-Domain Extension Theorem:** Defines coordinate basis vectors (`Zc`), directional partial derivatives (`Z0`), iterated directional partials (`Zi`), sequence-indexed partials (`Y8`), multi-index partial derivatives (`Zg`, `Z3`), multi-index order (`Z2`), index-tuple histograms (`Y3`), and sub-multi-index finsets (`Zz`). Proves compact Cauchy derivative bounds for real-analytic functions (`Yy`), constructs multilinear Taylor power-series terms (`Va`), verifies smooth iterated derivative persistence (`V8`), and proves the Morrey–Nirenberg star-shaped Cauchy-estimate analytic-extension theorem (`theorem Ym`, `L861`): any $C^\infty$ function on an open convex star-shaped domain $\Omega$ with $0 \in \overline{\Omega}$, continuous on $\overline{\Omega}$, satisfying uniform factorial Cauchy bounds $|\partial^\alpha f(z)| \le K M^{|\alpha|} |\alpha|!$ extends to a real-analytic function $W$ on an open ball $B(0, \rho)$ agreeing with $f$ on $B(0, \rho) \cap \overline{\Omega}$.
2. **`Mod1b` (`L1136`–`L2000`) — Half-Cube Geometry & Sobolev $L^2 \to L^\infty$ Cube Embedding:** Defines open coordinate boxes (`Ze`), tangential cubes (`Z5`), flattened half-cubes (`Z1`), boundary slices (`Z6`), single-coordinate insertions (`Za`), and coordinate-subset multi-indices (`Zk`). Proves the explicit Sobolev $L^\infty$-from-$L^2$ pointwise control lemma (`lemma W8`, `L1954`) bounding $|f(z)|$ on boxes via sums of $L^2$ norms of mixed subset-derivatives $\partial^{\mathrm{Zk}(S)} f$.
3. **`Mod2a` (`L2002`–`L3328`) — Interior Harmonic Analyticity, 1D Closure & Local-to-Global Open Patching:** Proves local-to-global gluing of compatible local analytic extensions into a single open neighborhood $U \supseteq \overline{D}$ (`lemma Yx`, `L2079`), resolves the 1-dimensional case $d = 1$ directly where harmonicity forces piecewise affinity (`lemma Uc`, `L2168`), and establishes interior smoothness (`lemma Xa`, `L2729`) and interior real-analyticity (`lemma Vg`, `L3048`) of harmonic functions on open domains $D \subset \mathbb{R}^{m+1}$.
4. **`Mod2b` (`L3330`–`L4687`) — Analytic Boundary Flattening & Elliptic Divergence-Form Robin Package (`Zo`):** Captures the flattened elliptic Robin boundary problem in `structure Zo` (`L3502`: symmetric uniformly elliptic analytic coefficient matrix $G_{ij}$ with ellipticity constant $\lambda_0 > 0$, analytic Robin boundary coefficient $c$, divergence-form PDE $\sum_i \partial_i(\sum_j G_{ij} \partial_j u_T) = 0$ on `Z1 R₀`, and weak Robin variational identity against compactly supported $C^1$ test functions). Proves uniform ellipticity of the flattened metric tensor (`V2`, `L3528`), applies orthogonal rotation aligning $\nabla \rho(x_0)$ with the last axis (`Xm`, `V5`, `L4051`–`L4083`), inverts the real-analytic boundary-flattening chart via the analytic inverse function theorem (`Vh`, `Wn`, `L4240`–`L4270`), and packages the flattened chart + analytic pullback `Ψ_back` in `lemma Xr` (`L4458`).
5. **`Mod3a` (`L4689`–`L6000`) — Iterated Tangential Difference Quotients & Nested Half-Box Cutoffs:** Defines tangential translations (`Yg`), finite difference quotients (`Zw`), tangential projections (`X9`), lifted boundary coefficients (`Zp`), iterated tangential difference operators (`Z8`, `Zx`, `Z9`), multi-step tangential shifts (`Zf`), and anisotropic concentric half-boxes (`Zq`, `L5245`) supporting discrete Leibniz product rules and Caccioppoli energy inequalities up to the Robin boundary.
6. **`Mod3b` (`L6002`–`L7728`) — Concentric Tangential Caccioppoli Induction & Gevrey-1 Tangential $L^2$ Bounds (`W9`):** Defines half-cube $L^2$ norms (`Zm`) and gradient energy norms (`Zv`), executes the Morrey–Nirenberg concentric-shrinking Caccioppoli induction on iterated tangential difference quotients (`lemma Wi`, `L7507`), embeds tangential multi-indices (`Zu`, `Wt`, `L7544`–`L7550`), and passes step sizes to zero to certify uniform factorial $L^2$ Cauchy bounds for every tangential multi-index derivative and its full gradient on `Z1 (P.R₀ / 2)` (`theorem W9`, `L7597`).
7. **`Mod4` (`L7730`–`L8435`) — Elliptic Normal-Derivative Bootstrap (`V7`), Local Analytic Extension (`Xf`) & Global Assembly (`mo_93456_main`):** Combines multi-index binomial weights (`Y1`, `Xj`), finite-sum $L^2$ triangle inequalities (`X2`, `Vy`), and the PDE recursion solving for $\partial_{\mathrm{last}}^2 u_T$ via $G_{m,m} \ge \lambda_0 > 0$ (`Xv`, `L7863`) to lift tangential $L^2$ Cauchy estimates to ALL mixed multi-index derivatives $\alpha$ (`theorem V7`, `L7963`). Applies the Sobolev cube embedding `W8` and star-domain analytic-extension theorem `Ym` to produce a local real-analytic extension $W$ on a ball around $0$ agreeing with $u_T$ on $\overline{Z_1(R_0/2)}$ (`theorem Xf`, `L8311`), pulls $W$ back through `Ψ_back`, combines $d = 1$ (`Uc`), interior (`Vg`), and boundary (`Xr` + `Xf`) patches via `Yx` in `theorem mo_93456_main` (`L8389`), and closes `OMA.solution` (`L8440`–`L8441`).
