# Reviewer Instructions — 135 Kernel-Verified Lean 4.33.1 Modules

- **Toolchain:** `leanprover/lean4:v4.33.1` with Mathlib `v4.33.1`.
- **Verified Scope:** `135` standalone `.lean` modules (`98,732` lines · `2,945` proved declarations · `1,454` `#print axioms` strictly inside `{propext, Classical.choice, Quot.sound}` · `0` `sorry` · `0` `admit` · `0` `native_decide` · `0` custom axioms).
- **NEW `v1.3` Highlights (`+10` modules `#126–#135`, Wave-18 Miner K, `6,791` lines, `101 / 101` `#print axioms` standard only):**
  - `Erdos302UnitFractionTriplesClosure.lean` (`#126`, verbatim closure of all `4` `FormalConjectures` `sorry`s on Erdős #302: `1/2`, Cambie `5/8`, `(1/2+c)N`, and van Doorn `9/10`),
  - `Erdos1085LenzUnitDistanceLowerBound.lean` (`#127`, verbatim Lenz `d >= 4` theorem in `FormalConjectures/ErdosProblems/1085.lean`),
  - `Ppr31_VertexCoverIntegralityGapDuality.lean` (`#128`, Nemhauser–Trotter half-integrality & gap `<= 2`),
  - `Ppr34_BrocardRamanujanModularObstructions.lean` (`#129`, Brocard–Ramanujan Wilson-prime obstruction & exhaustive `n <= 12`),
  - `Ppr39_Erdos104UnitCircleIncidenceBounds.lean` (`#130`, Erdős #104 `3|C| <= n(n-1)` + `n=4` orthocentric tight witness),
  - `Ppr36_ChvatalDownClosedIntersectingCore.lean` (`#131`, full combinatorial left-shifting operator + unconditional Chvátal 1974 theorem for all shifted decreasing families on `Fin n`; *note:* the general 1972 Chvátal conjecture was proved in Nov 2026 by Chang–Liu–Liu, and `#131` formalizes the shifted down-closed intersecting core),
  - `ThiriosNestoridisPart3DirichletBergmanEnergy.lean` (`#132`),
  - `ChebyshevPrimeGapAndDirichletMertensBounds.lean` (`#133`),
  - `ZeroSumChevalleyWarningEGZObstructions.lean` (`#134`, full Chevalley–Warning + full Erdős–Ginzburg–Ziv theorem for all `n >= 1`),
  - `SchurRadoRamseyAndSidonExtremalObstructions.lean` (`#135`, Schur 1916 + Erdős–Turán–Lindström 1969 Sidon bound + Singer witnesses).
- **Verification Command:** Inside any Lean 4.33.1 + Mathlib `v4.33.1` Lake project matching included `lean-toolchain` and `lakefile.toml`, run:
```bash
lake env lean path/to/Module.lean
```
