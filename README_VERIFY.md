# Quickstart Verification Guide — GitHub Repository (`v2.3`, December 18, 2026)

1. **Verify Cryptographic Integrity (`SHA-256`):**
   ```bash
   sha256sum -c audits_and_manifests/SHA256SUMS.txt
   (cd miplib2017_zib_package && sha256sum -c SHA256SUMS.txt)
   ```
2. **NEW `v2.3`: Verify Any of the `209` Lean 4.33.1 Modules (`146,635` Lines · `4,673` Decls · `0 sorry` · `0 native_decide`) & `60 / 60` LIVE CI-Green `lefttosolve` PRs (`61` PR `.lean` Files):**
   ```bash
   # NEW Batch 12 (#200-#204, LIVE CI-GREEN PRs #312028..#312044):
   lake env lean lean4_modules/23_wave18_lefttosolve_batch12/OeisA326409HilbertMinesweeperReduction.lean
   lake env lean lean4_modules/23_wave18_lefttosolve_batch12/OeisA329425PrimeSumTuranK23Reduction.lean
   lake env lean lean4_modules/23_wave18_lefttosolve_batch12/OeisA275455ChristolHypergeometricReduction.lean
   lake env lean lean4_modules/23_wave18_lefttosolve_batch12/OeisA332084PiBaseDigitsFejerWeylReduction.lean
   lake env lean lean4_modules/23_wave18_lefttosolve_batch12/OeisA350086NontotientMonoidReduction.lean

   # NEW Batch 13 (#205-#209, LIVE CI-GREEN PRs #312558..#312584):
   lake env lean lean4_modules/24_wave18_lefttosolve_batch13/Mo315925RootsOfUnitySignSumReduction.lean
   lake env lean lean4_modules/24_wave18_lefttosolve_batch13/OeisA262597LurothNormalityReduction.lean
   lake env lean lean4_modules/24_wave18_lefttosolve_batch13/OeisA359858BinaryOnesCompReduction.lean
   lake env lean lean4_modules/24_wave18_lefttosolve_batch13/OeisA398149SquareSpiralSumsReduction.lean
   lake env lean lean4_modules/24_wave18_lefttosolve_batch13/OeisA336485SimilarPhiTauSigmaReduction.lean
   ```
   *(All `60/60` LIVE CI-green `lefttosolve2/open-math-agents` PR reductions `#304537`..`#312584` and queued PR #6 `oeis-a362006.R1.H1.lean` are bundled under [`audits_and_manifests/lefttosolve_submissions/`](audits_and_manifests/lefttosolve_submissions/). Full `209`-module guide: [`lean4_modules/REVIEWER_INSTRUCTIONS_LEAN4_v2_3.md`](lean4_modules/REVIEWER_INSTRUCTIONS_LEAN4_v2_3.md).)*
3. **Verify Wave-18N Hunter Kappa World Records (`78 / 78` Live `teorth` WRs Across `66` Constants [`12` Both Sides] — Zero Floats, Zero `assert`s, Zero-Import Julia; `C_1c`/`C_88b` 100% Unconditional, `C_1d`/`C_31b` Conditional Scope Explicitly Disclosed):**
   ```bash
   cd teorth_world_records/wave18_hunter_kappa_wrs75_78
   python3 -B -O c1d_lb/verify_c1d_lb_independent.py   c1d_lb/c1d_lb_cert.json   # stdout SHA-256: 6d0eb5a0...
   python3 -B -O c31b_ub/verify_c31b_ub_independent.py c31b_ub/c31b_ub_cert.json # stdout SHA-256: ab1b2e74...
   python3 -B -O c1c_lb/verify_c1c_lb_independent.py   c1c_lb/c1c_lb_cert.json   # stdout SHA-256: 170ef5da...
   python3 -B -O c88b_ub/verify_c88b_ub_independent.py c88b_ub/c88b_ub_cert.json # stdout SHA-256: 618671c4...
   julia --startup-file=no c1d_lb/verify_c1d_lb_engine2.jl   c1d_lb/c1d_lb_cert.json
   julia --startup-file=no c31b_ub/verify_c31b_ub_engine2.jl c31b_ub/c31b_ub_cert.json
   julia --startup-file=no c1c_lb/verify_c1c_lb_engine2.jl   c1c_lb/c1c_lb_cert.json
   julia --startup-file=no c88b_ub/verify_c88b_ub_engine2.jl c88b_ub/c88b_ub_cert.json
   ```
   *(Referee #27 Pass 2 `4/4 SOUND_VERIFIED`: `108/108` external hostile probe runs + `146/146` built-in NCs = `254/254` Hunter Kappa rejections, `4/4` Clean-Room E3 PASS, `4/4` 3-way cross-OS bit-identical. Full `78/78` guide: [`teorth_world_records/REVIEWER_INSTRUCTIONS_TEORTH_78_WORLD_RECORDS_v2_2.md`](teorth_world_records/REVIEWER_INSTRUCTIONS_TEORTH_78_WORLD_RECORDS_v2_2.md).)*
4. **Verify MIPLIB 2017 `ns1690781` Exact-Rational Dual Bound World Record (`-932.6852757600417`, `0.31995%` Gap) & `1,403 / 1,404` `viprchk` Certification (`5/5` Archived `.vipr.gz` Live Pure-Python Verified, Zero External Dependencies!):**
   Download official `ns1690781.mps.gz` from `https://miplib.zib.de/` (SHA-256 `73491752fd5ef563322b8a26c4040b1925c80b56e8ef33f76c9c19e362b693e1`) and run:
   ```bash
   python3 -B -O miplib2017_zib_package/ns1690781_exact_wr_v1_4/verify_ns169_closure6_all.py \
     --raw-mps ns1690781.mps.gz \
     --run-sub-verifiers \
     --require-world-record \
     --check-manifest
   ```
   *(Expected verdict: `"SOUND_VERIFIED_NS169_WORLD_RECORD_EXACT"`, `295/295` manifest files verified, `8/8` full-raw-MPS sub-verifiers PASS, `5/5` `.vipr.gz` certificates verified across `9,139/9,139` exact derivations, global optimality honestly open. Full guide: [`miplib2017_zib_package/REVIEWER_INSTRUCTIONS_MIPLIB_v2_1.md`](miplib2017_zib_package/REVIEWER_INSTRUCTIONS_MIPLIB_v2_1.md).)*
5. **Verify Wave-18L Hunter Iota World Records (`WR #71` – `WR #74`: `C_7b`, `C_102c`, `C_33a` Unconditional; `C_84a` Conditional on `[SDP2026-84a-2]*` ERH-Port):**
   ```bash
   cd teorth_world_records/wave18_hunter_iota_4wr_sound_verified
   python3 -B -O c7b_ub/verify_c7b_ub_independent.py     c7b_ub/c7b_ub_cert.json
   python3 -B -O c102c_ub/verify_c102c_ub_independent.py c102c_ub/c102c_ub_cert.json
   python3 -B -O c33a_lb/verify_c33a_lb_independent.py   c33a_lb/c33a_lb_cert.json
   python3 -B -O c84a_lb/verify_c84a_lb_independent.py   c84a_lb/c84a_lb_cert.json
   ```
6. **Verify MIPLIB 2017 Closure #5 (`graph40-20-1rand = -15`, Zero External Dependencies, ~10 s):**
   Download official `graph40-20-1rand.mps.gz` from `https://miplib.zib.de/` (SHA-256 `3b5d4b0a62c884d446ecfb97049da2fab81cd949b55189871e9413af3a0bc649`) and run:
   ```bash
   python3 -O miplib2017_zib_package/graph40-20-1rand/referee10a_verify_g40.py --mps graph40-20-1rand.mps.gz
   ```
