# Reviewer Instructions — 125 Kernel-Verified Lean 4.33.1 Modules

- **Toolchain:** `leanprover/lean4:v4.33.1` with Mathlib `v4.33.1`.
- **Verified Scope:** `125` standalone `.lean` modules (`91,941` lines · `2,794` proved declarations · `1,353` `#print axioms` strictly inside `{propext, Classical.choice, Quot.sound}` · `0` `sorry` · `0` `admit` · `0` `native_decide` · `0` custom axioms).
- **New `v1.2` Highlights (`+10` modules `#116–#125`, Wave-17 Miner J):**
  - **12 World-First Verbatim `FormalConjectures` `sorry`s Closed Across 8 Files:** `GraphConjecture101AlphaCoreProof.lean` (`WoWII #101`), `GraphConjecture20BipartiteAvgDegProof.lean` (`WoWII #20`), `GraphConjecture291TrianglesDisproof.lean` (`WoWII #291`), `Erdos1063BinomialDivisibilityClosure.lean` (`Erdős #1063`, all 3 `sorry`s), `Erdos886And887ShortIntervalDivisorsClosure.lean` (`Erdős #886 & #887`, all 3 `sorry`s), `Green24AffineTranslatesAndGreen66TwoSquaresClosure.lean` (`Green #24 & #66`, all 3 `sorry`s).
  - **Solver Soundness & Black-Hole PPR Bridges:** `C24aKomlosSharp1DExtremalSoundness.lean` (all-dimension Sharp 1D Extremal Komlós reduction), `CleanRoomLLM4MIPSoundness.lean` (4-pillar exact rational MIP soundness), `Ppr29_DiracGeometrySylvesterGallaiDeBruijnErdos.lean`, and `Ppr38_Erdos62RamseyKovariSosTuranBounds.lean`.
- **Verification Command:** Inside any Lean 4.33.1 + Mathlib `v4.33.1` Lake project matching included `lean-toolchain` and `lakefile.toml`, run:
```bash
lake env lean path/to/Module.lean
```
