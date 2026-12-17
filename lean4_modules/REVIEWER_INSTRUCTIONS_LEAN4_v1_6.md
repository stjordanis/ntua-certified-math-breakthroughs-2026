# Reviewer Instructions — 154 Kernel-Verified Lean 4.33.1 Modules (`106,074` Lines) + All 5/5 LIVE CI-Green `lefttosolve` PRs

- **Toolchain:** `leanprover/lean4:v4.33.1` with Mathlib `v4.33.1`.
- **Verified Scope:** **`154` standalone `.lean` modules** (**`106,074` lines** · **`3,240` proved declarations** · **`1,626` `#print axioms`** strictly inside `{propext, Classical.choice, Quot.sound}` · **`0` `sorry` · `0` `admit` · `0` `native_decide` · `0` custom axioms**).
- **NEW `v1.6` Highlights (`+1` standalone module `#154` + ALL `5 / 5` LIVE CI-GREEN `lefttosolve2/open-math-agents` PRs + Queued PR #6):**
  - **Standalone Module `#154` (`13_wave18_lefttosolve_batch2/OeisA362006R1H1Proof.lean`):** `395` lines, `20,051` B, `22` proved declarations, `1` `#print axioms` (`[propext, Classical.choice, Quot.sound]`), `0` warnings, `0` `native_decide`, SHA-256 `ba92154edb6f7821c795e743adca373833833965e81d6b10b077d7e15ec63128`. Complete kernel-checked proof of all `100` finite cases $1 \le n \le 100$ of `OMA.R_oeis_a362006_R1.H1` (up to $e^{100} \approx 2.688 \times 10^{43}$) via certified 180-bit integer interval arithmetic (`B = 2^180`, 1-ULP bracket on $e$ from `Real.exp_bound` at $N=47$) plus exact rational summation for $n=3$ ($S_9(3) = 22471/1120 \ge 20$).
  - **ALL `5 / 5` LIVE CI-GREEN `lefttosolve2/open-math-agents` PRs + Queued PR #6 (bundled bit-identically under `lefttosolve_submissions/` with `0` `sorry`, `0` `admit`, `0` `native_decide`, `0` `"`):**
    1. PR `#304537` — `reductions/oeis-a362006.R1.lean` (`151` L, `7,898` B, SHA-256 `26044b06...`) — CI `check` `success`
    2. PR `#305030` — `reductions/oeis-a347009.R1.lean` (`621` L, `29,972` B, SHA-256 `f3cf6968...`) — CI `check` `success`
    3. PR `#305035` — `reductions/oeis-a351261.R1.lean` (`161` L, `7,453` B, SHA-256 `787a8b53...`) — CI `check` `success`
    4. PR `#305040` — `reductions/oeis-a319116.R1.lean` (`125` L, `5,576` B, SHA-256 `95ab756f...`) — CI `check` `success`
    5. PR `#305048` — `reductions/oeis-a383047.R1.lean` (`218` L, `9,216` B, SHA-256 `9f0cae4a...`) — CI `check` `success`
    6. Queued PR #6 (`2261c2e5`) — `proofs/oeis-a362006.R1.H1.lean` (`288` L, `13,847` B, SHA-256 `9e8c3dda...`) — ready the instant `#304537` merges!
- **Prior `v1.5` Highlights (`12_wave18_lefttosolve_7modules/`, `#147–#153`, `1,350` L, `75` decls, `13` `#print axioms`):** `Mo103196BinaryPolyWeightDrop.lean`, `Mo238012SL2F2TripleSum.lean`, `Mo112419TotientLambertSeries.lean`, `OeisA362006TaylorFloorReduction.lean`, `OeisA398229GF2ContinuantAlgebra.lean`, `OeisA397445KrawtchoukPermanentVanishing.lean`, and `Arxiv260705739TanArctanSumAlgebra.lean` (`14.69%` positive density of $\mathbb{N}$).
- **Prior `v1.4` Highlights (`#136–#146`, `+5,597` lines, `+198` proved declarations, `158 / 158` `#print axioms` standard only):** Wave-18F OpenCode Go (`10_wave18f_opencode_open_conjectures/`, `#136–#140`) & Hunter Beta Macaulay2 `1.22` + WolframScript `15.0` → Lean `4.33.1` (`11_wave18_hunter_beta_m2_wolfram_nullstellensatz_sos/`, `#141–#146`).
- **Verification Command:** Inside any Lean 4.33.1 + Mathlib `v4.33.1` Lake project matching included `lean-toolchain` and `lakefile.toml`, run:
```bash
lake env lean path/to/Module.lean
```
