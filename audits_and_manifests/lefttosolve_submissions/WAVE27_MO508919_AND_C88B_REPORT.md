# Dual-Kernel Lean `4.33.1` + Rust `nanoda_bin` Report: `mo-508919` (`PR #332374` LIVE & CI GREEN) & `TeorthWR_C88b_rescued.lean`

- **Date:** `2026-12-21`
- **Toolchain:** Lean `4.33.1` + Mathlib `v4.33.1` + Independent Zero-Shared-Code Rust Kernel `nanoda_bin v0.4.33` (`unpermitted_axiom_hard_error: true`, `maxSynthPendingDepth=2`, `maxHeartbeats=200000`, `0` `sorry`, `0` `admit`, `0` `native_decide`).

---

## 1. Tier-1 Diophantine Disproof — `mo-508919` (`PR #332374` LIVE & UPSTREAM CI GREEN + Rust `nanoda_bin` Dual-Kernel Certified)

- **Problem:** `mo-508919` — *Integer solution to `(3x - 1) y^2 + x z^2 = x^3 - 2`* (Bogdan Grechuk, MathOverflow #508919; originally sieved to `|x| ≤ 10^15` with no solution when stated).
- **Classification (`MATH-INV-01`):** **Tier 1 — Certified General Disproof** (`OMA.disproof : ¬ (type_of% @OMA.S_mo_508919.main)`).
- **Live Upstream PR:** [`lefttosolve2/open-math-agents#332374`](https://github.com/lefttosolve2/open-math-agents/pull/332374) (`head`: `8d7b1a8b46df15976f4075f31a79ed784cb7f6cb`, single file `proofs/mo-508919.lean`, remote git blob `6d99c587ff9e04de778ea73d22bf5c363de4d8a2`)
- **Upstream GitHub Actions CI (`check`):** Run [`50832012635`](https://github.com/lefttosolve2/open-math-agents/actions/runs/50832012635) — **`completed / success`** (`3m 6s`, `2026-12-21T15:17:17Z`–`15:20:23Z`)
- **Archived Bit-Identical File:** [`proofs/mo-508919.lean`](proofs/mo-508919.lean) (`30` lines, `863` bytes, `2` proved declarations, SHA-256 `7e3eed251e9641f21c0a5bf5452472c02a5af5d429c5930bb0d043636714ff34`).
- **Explicit 17-Digit Integer Witness:**
  - `x₀ = 78417737604346066`
  - `y₀ = 19775147899571350`
  - `z₀ = 70541988543237903`
  - Both sides equal `482217453752926104555491218839466390950117361815494`.
- **Docstring Erratum Note:** Archived `proofs/mo-508919.lean` is kept 100% bit-identical to live CI-green PR `#332374` (`8d7b1a8b46df`), where the kernel-checked `solution_eq` theorem is exact (`(3*x₀ - 1)*y₀² + x₀*z₀² = x₀³ - 2 = 482217453752926104555491218839466390950117361815494`); line 12 of the non-kernel-checked `/-! ... -/` prose comment inside `proofs/mo-508919.lean` contains a clerical typo in the 51-digit common value (`482217799605092004623364026266692711270827079434694` instead of exact `482217453752926104555491218839466390950117361815494`), explicitly noted here for full transparency.


### Machine-Checked Verification Receipts (`mo-508919`)

| Check | Result | Timing / Metrics |
|---|---|---|
| Static lint (`tools/lint.py --code proofs/mo-508919.lean`) | `{"ok": true, "errors": []}` | `RC=0` |
| Lean `4.33.1` (`maxSynthPendingDepth=2` & `3`, `maxHeartbeats=200000`) | `RC=0`, `0` errors, `0` warnings, `0` `sorry` | `93.26s` / `116.06s` |
| Upstream `#oma_guard disproof OMA.disproof @OMA.S_mo_508919.main` | `OMA guard: ok` | `RC=0` |
| `#print axioms OMA.disproof` | **`[propext]` ONLY** (`239` transitive consts; not even `Classical.choice` or `Quot.sound`) | `RC=0` |
| Independent Rust kernel `nanoda_bin v0.4.33` | **`Checked 1323 declarations with no typechecker errors`** | `1.21s`, `6,396 kB` (`6.2 MB`) RSS |
| Live Upstream GitHub Actions CI (`check`) | Run [`50832012635`](https://github.com/lefttosolve2/open-math-agents/actions/runs/50832012635) `completed / success` | Green (`3m 6s`) |

---

## 2. Rescued Standalone Pure-Kernel Tier-2 Lean `4.33.1` + Rust `nanoda_bin` Formalization — `TeorthWR_C88b_rescued.lean`

- **Archived Standalone Module:** [`lean4_modules/34_wave27_29_flagship_lean4/TeorthWR_C88b_rescued.lean`](../../lean4_modules/34_wave27_29_flagship_lean4/TeorthWR_C88b_rescued.lean) (`2,145` lines, `105,603` bytes, `116` proved declarations, zero Mathlib imports, SHA-256 `4c8cfc5d40df812045d79d181b0a2f06c334ffaa606141d06bb2f45d5560518e`).
- **Mandatory Epistemic Honesty Disclosure (`MATH-INV-01`):**
  - Strictly classified as a **Tier-2 Certified Standalone Pure-Kernel Lean `4.33.1` + Rust `nanoda_bin` Formalization** of our earlier Dec-18 certified `WR #78` certificate (`teorth_world_records/wave18_hunter_kappa_wrs75_78/c88b_ub/c88b_ub_cert.json`, `C_88b <= 3807235706525 / 10^12 < 3807235707 / 10^9`), which beat Dec-18 `[Sta25]` (`3.8075`) and PR `#1098` (`3.80723573`), but is **already superseded on live `teorth/optimizationproblems` `main`** (`17acb035` / `5196f843`) by `[Tir2026-88b-v2] <= 3.8072357059437*`.
  - **NOT claimed as a new `teorth/optimizationproblems` world record** (`teorth` WR count stays strictly at **`100 / 100`** across `80` constants and `12` live uncontested WRs) and was NOT submitted as a `teorth/optimizationproblems` PR.
- **Technical Rescue & Dual-Kernel Certification:**
  - Replaced the `omega` heartbeat timeout in `rho6_sound_complete` with pure-kernel `decide` finite-tuple helpers (`rho6Tuples_all_pred`, `fin5_cov_of_decide`, `rho6_pair34_cases`) — zero `omega` timeout, zero `native_decide`, zero Mathlib imports.
  - **Lean `4.33.1` (`-D autoImplicit=false -D relaxedAutoImplicit=false -D maxSynthPendingDepth=2 -D maxHeartbeats=200000`):** `RC=0`, `96.86s`, `0` errors, `0` warnings, `0` `sorry`.
  - **`#print axioms`:** `TeorthWR.C88bUB.C_88b_world_record_certified` depends strictly on `[propext, Classical.choice, Quot.sound]`; `rho6_sound_complete` and `fact_F6_world_record_bound_hierarchy` depend strictly on `[propext, Quot.sound]`.
  - **Independent Rust kernel `nanoda_bin v0.4.33` (`unpermitted_axiom_hard_error: true`):** **`Checked 2183 declarations with no errors`** (`4.27s`, `92,708 kB` = `90.5 MB` peak RSS).
