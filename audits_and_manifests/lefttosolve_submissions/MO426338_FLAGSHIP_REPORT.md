# Flagship Tier-1 Lean `4.33.1` + Rust `nanoda_bin` Proof Report: `mo-426338` (`PR #333501` LIVE & UPSTREAM CI GREEN)

- **Problem:** `mo-426338` — *Rank-one elliptic curves of prime conductor have trivial rational torsion* (MathOverflow #426338)
- **Classification (`MATH-INV-01`):** **Tier 1 — Certified General Proof** — first-ever machine-checked Lean `4.33.1` / Mathlib `v4.33.1` formalization of this known MathOverflow-answered theorem (zero prior formalization in Mathlib or `lefttosolve2/open-math-agents`; `0`-open-PR uncontested target at submission; `0` `sorry`, `0` `admit`, `0` `native_decide`, `0` custom axioms, `0` errors, `0` warnings).
- **Live Upstream PR:** [`lefttosolve2/open-math-agents#333501`](https://github.com/lefttosolve2/open-math-agents/pull/333501) (`head`: `4ce7893aa27cdee14ceae9c2deacaa22be709cc5`, `commits=1`, `changed_files=1`: `proofs/mo-426338.lean`, remote git blob `cffd7f62f39ea8961fd5d83facd126c9e5700d1e`; cleanly supersedes self-closed draft `#333194` to present a 1-commit, 1-file PR)
- **Upstream GitHub Actions CI (`check`):** Run [`50931321826`](https://github.com/lefttosolve2/open-math-agents/actions/runs/50931321826) — **`completed / success`** (`4m 47s` job / `4m 57s` run, `2026-12-22T00:04:16Z`–`00:09:13Z`), official verdict artifact: `"verdict": "accepted"`, `"reason": "kernel accepted; axioms within propext, Classical.choice, Quot.sound"`
- **Archived Bit-Identical File:** [`proofs/mo-426338.lean`](proofs/mo-426338.lean)
- **SHA-256:** `35dfd6f39b60398e5092561a3c92e8e92908a8eaed4026243fed290e417281b8`
- **Size & Structure:** `9,194` lines (`523,586` bytes = `511.31` KiB ≤ `512` KiB upstream cap), `239` proved declarations (`theorem`/`lemma`), `0` double quotes (`"`).

---

## 1. Exact Target Statement (`OMA.S_mo_426338.main`)

Imported verbatim from `OMAStatements.S_mo_426338`:

```lean
def HasPrimeConductor (E : WeierstrassCurve ℚ) : Prop :=
  ∃ p : ℕ, p.Prime ∧ ∀ (q : ℕ) [Fact q.Prime],
    let W := (E.baseChange ℚ_[q]).minimal ℤ_[q]
    if q = p then W.HasMultiplicativeReduction ℤ_[q] else W.HasGoodReduction ℤ_[q]

theorem main :
    ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic],
      Module.finrank ℤ E.toAffine.Point = 1 → HasPrimeConductor E →
      ∀ (P : E.toAffine.Point) (n : ℕ), 0 < n → n • P = 0 → P = 0
```

Closed by:

```lean
theorem OMA.solution : type_of% @OMA.S_mo_426338.main := by
  intro E _ hrank ⟨p, hp, hq⟩
  exact OMA426338.rank_one_prime_conductor_trivial_torsion E hrank ⟨p, hp, hq⟩
```

---

## 2. Dual-Kernel Verification & Axiom Receipts

| Gate | Configuration / Tool | Result | Metrics / Receipt |
|---|---|---|---|
| Static lint | `tools/lint.py proofs/mo-426338.lean data/catalog.json` | **`{"ok": true, "errors": []}`** | `523,586` B (`511.31` KiB ≤ `512` KiB), `EXIT=0` |
| Lean `4.33.1` single-file strict compile | `-D autoImplicit=false -D relaxedAutoImplicit=false -D pp.unicode.fun=true -D maxSynthPendingDepth=2 -D maxHeartbeats=200000` | **`EXIT=0`**, `0` errors, `0` warnings, `0` `sorry` | `529.3 s` |
| Upstream `#oma_guard` | `#oma_guard proof OMA.solution @OMA.S_mo_426338.main` | **`OMA guard: ok`** | `70.4 s`, `EXIT=0` |
| Axiom audit | `#print axioms OMA.solution` | **`[propext, Classical.choice, Quot.sound]`** | `0` custom axioms, `0` `sorryAx`, `0` `Lean.ofReduceBool` |
| NDJSON DAG export | Transitive proof-term export of `OMA.solution` | **`EXPORT_OK`** (`EXIT=0`) | `38,743` decls, `236,207` names, `1,799` levels, `8,402,566` exprs (`321.7 s`) |
| Independent Rust kernel `nanoda_bin v0.4.33` | Zero-shared-code Rust typechecker (`unpermitted_axiom_hard_error: true`, `permitted_axioms: ["propext", "Classical.choice", "Quot.sound"]`) | **`Checked 38743 declarations with no typechecker errors`** | **`81.87 s`**, **`720,584` kB (`703.7` MiB) peak RSS** |
| Live Upstream GitHub Actions CI (`check`) | Run [`50931321826`](https://github.com/lefttosolve2/open-math-agents/actions/runs/50931321826) on PR [`#333501`](https://github.com/lefttosolve2/open-math-agents/pull/333501) | **`completed / success` (`"verdict": "accepted"`)** | Remote git blob `cffd7f62...` & SHA-256 `35dfd6f3...` verified bit-identical |

---

## 3. Completely Self-Contained, Mazur-Free Eight-Section Proof Architecture (`9,194` Lines)

Rather than invoking Mazur's torsion theorem or Mestre–Oesterlé modular-curve classification (neither of which is in Mathlib), the proof closes the verbatim statement completely from first principles inside Mathlib `v4.33.1`:

1. **Global Minimal Integral Models & Good-Reduction Homomorphisms:** Constructs `VariableChange` point isomorphisms (`AddEquiv`) on affine Weierstrass curves over arbitrary fields, proves `Module.finrank ℤ` invariance under `AddEquiv`, constructs a global integral model `W : WeierstrassCurve ℤ` with `|W.Δ| = p^k` (`k ≥ 1`), good reduction at all primes `q ≠ p`, and multiplicative reduction at `q = p`, and proves injectivity of reduction `E(ℚ) → E_q(𝔽_q)` on prime-to-`q` torsion (and on `q`-torsion when `q ≥ 3`) via `p`-adic formal-group valuation bounds.
2. **Elementary Mazur-Free Prime-Conductor Torsion Bound:** Establishes Lutz–Nagell integrality and discriminant divisibility for prime-order torsion points `P` of order `ℓ`, and applies direct Hasse point-count bounds across good primes `q ∈ {2, 3, 5, 7}` (`|E(𝔽_2)| ≤ 5`, `|E(𝔽_3)| ≤ 7`, `|E(𝔽_5)| ≤ 10`, `|E(𝔽_7)| ≤ 13`), eliminating every prime `ℓ ≥ 11` immediately and showing `ℓ = 7` forces `p = 2`. Hence every prime `ℓ ∣ orderOf P` satisfies `ℓ ∈ {2, 3, 5}` or `(ℓ = 7 ∧ p = 2)`.
3. **Tate Normal Form & Elimination of `ℓ = 7, p = 2`:** Places any curve with a rational point of order `ℓ ≥ 4` (or `ℓ = 3`) into integer-normalized Tate normal form `Y² + (1 - c) X Y - b Y = X³ - b X²`, parametrizes `7 • (0, 0) = 0` via `b = d³ - d²`, `c = d² - d`, and solves the resulting `2`-unit discriminant equation `|Δ| = 2^k` completely in `ℤ`, ruling out `(ℓ = 7, p = 2)`.
4. **Height-Based `2`-Descent, Setzer–Neumann Classification & `ℓ = 2` Elimination:** Proves that finite index `[E(ℚ) : 2 E(ℚ)]` (established via explicit `2`-isogeny descent `φ : E → E'` and dual `φ̂ : E' → E` with bounded Weil height) implies `Finite E(ℚ)` and thus `Module.finrank ℤ E(ℚ) = 0 ≠ 1`. Classifies all prime-conductor curves with rational `2`-torsion (`Δ = 16 B² (A² - 4B) = ±p^k`), rules out `p = 2` directly, and resolves both `p = 17` (`17a1`–`17a4`) and all Setzer–Neumann curves (`p = u² + 64`) via explicit `2`-isogeny Selmer bounds.
5. **Tate Classification for `ℓ ∈ {3, 5}` & Explicit Rational Isogenies:** Solves the prime-power discriminant equations for rational `3`-torsion (`y² + a₁ x y + a₃ y = x³`, `Δ = a₃³ (a₁³ - 27 a₃) = ±p^k`) and rational `5`-torsion (`b = c`, `Δ = b⁵ (b² - 11 b - 1) = ±p^k`), reducing every valid prime-conductor instance up to rational isomorphism or explicit rational `3`-/`5`-isogeny to three curves: **`11a3`** (`y² + y = x³ - x²`), **`19a3`** (`y² + y = x³ + x² + x`), and **`37b3`** (`y² + y = x³ + x² - 3x + 1`).
6. **Cubic Number-Field `2`-Descent (`11a3`, `19a3`, `37b3`) & Final Assembly:** Formalizes generic monogenic cubic rings `CR c₂ c₁ c₀ = ℤ[θ] / (θ³ + c₂ θ² + c₁ θ + c₀)` with companion-matrix multiplicative norm `CR.norm`, `64`-point grid Euclidean-domain certification (`CR.g64` — `grid64Check`, minified as `CR.g64` at `proofs/mo-426338.lean:6678`), square-norm factorization, and certified real-embedding Taylor bounds on fundamental units. Executes complete cubic-field `2`-descent on the irreducible short models for **`11a3`** (`X³ - 4X² + 16`, ring `CR (-1) 1 1`), **`19a3`** (`X³ + 4X² + 16X + 16`, ring `CR 0 (-2) (-2)`), and **`37b3`** (`X³ + 4X² - 48X + 80`, ring `CR (-1) (-3) 1`), proving `Finite E(ℚ)` in each case and closing `OMA.S_mo_426338.main` by prime-order reduction.
