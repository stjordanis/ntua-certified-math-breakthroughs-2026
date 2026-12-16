# Reviewer Instructions — 146 Kernel-Verified Lean 4.33.1 Modules (`104,329` Lines)

- **Toolchain:** `leanprover/lean4:v4.33.1` with Mathlib `v4.33.1`.
- **Verified Scope:** **`146` standalone `.lean` modules** (**`104,329` lines** · **`3,143` proved declarations** · **`1,612` `#print axioms`** strictly inside `{propext, Classical.choice, Quot.sound}` · **`0` `sorry` · `0` `admit` · `0` `native_decide` · `0` custom axioms**).
- **NEW `v1.4` Highlights (`+11` modules `#136–#146`, `+5,597` lines, `+198` proved declarations, `158 / 158` `#print axioms` standard only, `0` warnings):**
  - **Wave-18F OpenCode Go Multi-Model Drafting (`10_wave18f_opencode_open_conjectures/`, `#136–#140`, `1,856` lines, `44` `#print axioms`, `62` proved decls):**
    - `LonelyRunnerStructuralBounds.lean` (`#136`, `396` L): Lonely Runner structural obstructions & finite residue bounds.
    - `SingmasterPascalMultiplicityBounds.lean` (`#137`, `468` L): Singmaster conjecture Pascal multiplicity structural lemmas & exact small-value bounds.
    - `ErdosMoserDiophantineObstructions.lean` (`#138`, `277` L): Erdős–Moser Diophantine modular obstructions (`k = 1` solution `m = 3` + congruence filters).
    - `FranklUnionClosedStructuralBounds.lean` (`#139`, `434` L): Frankl union-closed sets conjecture structural reductions (size-1/2 elements, averaging bounds).
    - `SendovCriticalPointBounds.lean` (`#140`, `281` L): Sendov conjecture critical-point bounds: `deg = 2` (`sendov_degree_two`), extremal `x^n - 1`, Gauss–Lucas unit disk, Vieta origin-root bound, and real-roots Rolle.
  - **Wave-18 Hunter Beta — Macaulay2 `1.22` Exact Nullstellensatz/Gröbner + WolframScript `15.0` → Lean `4.33.1` (`11_wave18_hunter_beta_m2_wolfram_nullstellensatz_sos/`, `#141–#146`, `3,741` lines, `114` `#print axioms`, `136` proved decls):**
    - `JacobianConjectureM2Nullstellensatz.lean` (`#141`, `413` L): Macaulay2 `1.22` Gröbner-certified degree-2/3 polynomial automorphism inversions & Jacobian structural lemmas.
    - `HadwigerNelsonM2Nullstellensatz.lean` (`#142`, `640` L): Exact Hilbert Nullstellensatz certificates (`sum g_i f_i = 1`) for `K_4`, `Diamond`, and 7-vertex `Moser Spindle` ($\chi(\mathbb{R}^2) \ge 4$) + Isbell $L_7$ Voronoi tiling (`4 <= chi(R^2) <= 7`).
    - `PythagorasMotzkinChoiLamSOS.lean` (`#143`, `1,244` L): Exact rational Sum-of-Squares (`SOS`) certificates (`3`-square Motzkin, `6`-square ternary Choi–Lam, `9`-square quaternary Choi–Lam), non-polynomial-SOS proofs, and `ternary_quadratic_psd_is_sos_three`.
    - `BealFermatCatalanM2Obstructions.lean` (`#144`, `459` L): All `10` coprime Fermat–Catalan solutions, parity & mod-4 filters, `beal_implies_flt`, and Macaulay2 `p = 3, 5, 7` cyclotomic `gcd` divisibility.
    - `LanderParkinSelfridgeM2Parametric.lean` (`#145`, `356` L): Hardy–Ramanujan `1729`, Euler–Binet/Ramanujan cubic (`k = 3`), Euler 1772 / Elkies / Frye biquadratic (`k = 4`), Lander–Parkin 1966 5th-power counterexample, and mod-5/16/9 obstructions (`(3,1,4)`, `(2,1,3)`, `(2,1,4)`).
    - `LittlewoodDiophantineApproxBounds.lean` (`#146`, `629` L): Littlewood simultaneous Diophantine approximation structural bounds for algebraic & badly approximable numbers.
- **Prior `v1.3` Highlights (`#126–#135`, Wave-18 Miner K, `6,791` lines, `101 / 101` `#print axioms` standard only):**
  - `Erdos302UnitFractionTriplesClosure.lean` (`#126`, verbatim closure of all `4` `FormalConjectures` `sorry`s on Erdős #302), `Erdos1085LenzUnitDistanceLowerBound.lean` (`#127`), `Ppr31_VertexCoverIntegralityGapDuality.lean` (`#128`), `Ppr34_BrocardRamanujanModularObstructions.lean` (`#129`), `Ppr39_Erdos104UnitCircleIncidenceBounds.lean` (`#130`), `Ppr36_ChvatalDownClosedIntersectingCore.lean` (`#131`, Chvátal 1974 shifted core, noting Chang–Liu–Liu Nov 2026), `ThiriosNestoridisPart3DirichletBergmanEnergy.lean` (`#132`), `ChebyshevPrimeGapAndDirichletMertensBounds.lean` (`#133`), `ZeroSumChevalleyWarningEGZObstructions.lean` (`#134`), `SchurRadoRamseyAndSidonExtremalObstructions.lean` (`#135`).
- **Verification Command:** Inside any Lean 4.33.1 + Mathlib `v4.33.1` Lake project matching included `lean-toolchain` and `lakefile.toml`, run:
```bash
lake env lean path/to/Module.lean
```
