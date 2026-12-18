# Quickstart Verification Guide — GitHub Repository (`v2.6`, December 18, 2026)

1. **Verify Cryptographic Integrity (`SHA-256`):**
   ```bash
   sha256sum -c audits_and_manifests/SHA256SUMS.txt
   (cd miplib2017_zib_package && sha256sum -c SHA256SUMS.txt)
   ```
2. **NEW `v2.6`: Verify Any of the `219` Lean 4.33.1 Modules (`152,225` Lines · `4,864` Decls · `0 sorry` · `0 native_decide`) & `70 / 70` LIVE CI-Green `lefttosolve` PRs (`71` PR `.lean` Files):**
   ```bash
   # NEW Batch 15 (#215-#219, LIVE CI-GREEN PRs #313815..#313840):
   lake env lean lean4_modules/26_wave18_lefttosolve_batch15/OeisA291422AmicableDivTenDensityReduction.lean
   lake env lean lean4_modules/26_wave18_lefttosolve_batch15/OeisA179812HyperellipticPow15GapReduction.lean
   lake env lean lean4_modules/26_wave18_lefttosolve_batch15/OeisA260965ProductSumPrimeDichotomyReduction.lean
   lake env lean lean4_modules/26_wave18_lefttosolve_batch15/OeisA197877FibonacciModNRecurrenceReduction.lean
   lake env lean lean4_modules/26_wave18_lefttosolve_batch15/OeisA268984KourbatovPrimeGap10k1Reduction.lean

   # Batch 14 (#210-#214, LIVE CI-GREEN PRs #313297..#313400):
   lake env lean lean4_modules/25_wave18_lefttosolve_batch14/OeisA120337EulerIrregularDensityReduction.lean
   lake env lean lean4_modules/25_wave18_lefttosolve_batch14/OeisA336089HarmonicContinuedFractionReduction.lean
   lake env lean lean4_modules/25_wave18_lefttosolve_batch14/OeisA396785DivStepAvoidPrimesReduction.lean
   lake env lean lean4_modules/25_wave18_lefttosolve_batch14/OeisA344448CyclotomicPrimeColumnsReduction.lean
   lake env lean lean4_modules/25_wave18_lefttosolve_batch14/OeisA387681PermutedPowerSumsReduction.lean
   ```
   *(All `70/70` LIVE CI-green `lefttosolve2/open-math-agents` PR reductions `#304537`..`#313840` and queued PR #6 `oeis-a362006.R1.H1.lean` are bundled under [`audits_and_manifests/lefttosolve_submissions/`](audits_and_manifests/lefttosolve_submissions/). Full `219`-module guide: [`lean4_modules/REVIEWER_INSTRUCTIONS_LEAN4_v2_6.md`](lean4_modules/REVIEWER_INSTRUCTIONS_LEAN4_v2_6.md) · Batch 15 report: [`audits_and_manifests/lefttosolve_submissions/AUTONOMOUS_BATCH_15_REPORT.md`](audits_and_manifests/lefttosolve_submissions/AUTONOMOUS_BATCH_15_REPORT.md) · Release notes: [`RELEASE_NOTES_v2.6.md`](RELEASE_NOTES_v2.6.md).)*
3. **Verify Wave-18P Hunter Lambda World Records (`82 / 82` Live `teorth` WRs Across `70` Constants [`12` Both Sides] — LIVE in `v2.4`; Zero Floats, Zero `assert`s, Zero-Import Julia; `C_4c`/`C_13a` 100% Unconditional, `C_84b`/`C_94a` Conditional & License Scopes Explicitly Disclosed):**
   ```bash
   cd teorth_world_records/wave18_hunter_lambda_wrs79_82
   python3 -B -O c84b_ub/verify_c84b_ub_independent.py c84b_ub/c84b_ub_cert.json # stdout SHA-256: 4ecb8246...
   python3 -B -O c4c_ub/verify_c4c_ub_independent.py   c4c_ub/c4c_ub_cert.json   # stdout SHA-256: 0e4da1bd...
   python3 -B -O c13a_ub/verify_c13a_ub_independent.py c13a_ub/c13a_ub_cert.json # stdout SHA-256: 87bd47d4...
   python3 -B -O c94a_ub/verify_c94a_ub_independent.py c94a_ub/c94a_ub_cert.json # stdout SHA-256: 41bbd1bb...
   julia --startup-file=no c84b_ub/verify_c84b_ub_engine2.jl c84b_ub/c84b_ub_cert.json
   julia --startup-file=no c4c_ub/verify_c4c_ub_engine2.jl   c4c_ub/c4c_ub_cert.json
   julia --startup-file=no c13a_ub/verify_c13a_ub_engine2.jl c13a_ub/c13a_ub_cert.json
   julia --startup-file=no c94a_ub/verify_c94a_ub_engine2.jl c94a_ub/c94a_ub_cert.json
   ```
   *(Referee #30 Pass 2 `4/4 SOUND_VERIFIED`: `80/80` NIST SHA-256 vectors, `110/110` external hostile CLI probe runs + `158/158` built-in NCs = `268/268` Hunter Lambda rejections, `4/4` Clean-Room E3 PASS, `4/4` 3-way cross-OS bit-identical, peak WSL RSS `1,726.91 MB`. Full `82/82` guide: [`teorth_world_records/REVIEWER_INSTRUCTIONS_TEORTH_82_WORLD_RECORDS_v2_4.md`](teorth_world_records/REVIEWER_INSTRUCTIONS_TEORTH_82_WORLD_RECORDS_v2_4.md) · `v2.4` release notes: [`RELEASE_NOTES_v2.4.md`](RELEASE_NOTES_v2.4.md).)*
4. **Verify Wave-18N Hunter Kappa World Records (`WR #75` – `WR #78`: `C_1d`, `C_31b`, `C_1c`, `C_88b`):**
   ```bash
   cd teorth_world_records/wave18_hunter_kappa_wrs75_78
   python3 -B -O c1d_lb/verify_c1d_lb_independent.py   c1d_lb/c1d_lb_cert.json   # stdout SHA-256: 6d0eb5a0...
   python3 -B -O c31b_ub/verify_c31b_ub_independent.py c31b_ub/c31b_ub_cert.json # stdout SHA-256: ab1b2e74...
   python3 -B -O c1c_lb/verify_c1c_lb_independent.py   c1c_lb/c1c_lb_cert.json   # stdout SHA-256: 170ef5da...
   python3 -B -O c88b_ub/verify_c88b_ub_independent.py c88b_ub/c88b_ub_cert.json # stdout SHA-256: 618671c4...
   ```
5. **Verify MIPLIB 2017 `ns1690781` Exact-Rational Dual Bound World Record (`-932.6852757600417`, `0.31995%` Gap) & `1,403 / 1,404` `viprchk` Certification (`5/5` Archived `.vipr.gz` Live Pure-Python Verified, Zero External Dependencies!):**
   Download official `ns1690781.mps.gz` from `https://miplib.zib.de/` (SHA-256 `73491752fd5ef563322b8a26c4040b1925c80b56e8ef33f76c9c19e362b693e1`) and run:
   ```bash
   python3 -B -O miplib2017_zib_package/ns1690781_exact_wr_v1_4/verify_ns169_closure6_all.py \
     --raw-mps ns1690781.mps.gz \
     --run-sub-verifiers \
     --require-world-record \
     --check-manifest
   ```
   *(Expected verdict: `"SOUND_VERIFIED_NS169_WORLD_RECORD_EXACT"`, `295/295` manifest files verified, `8/8` full-raw-MPS sub-verifiers PASS, `5/5` `.vipr.gz` certificates verified across `9,139/9,139` exact derivations, global optimality honestly open. Full guide: [`miplib2017_zib_package/REVIEWER_INSTRUCTIONS_MIPLIB_v2_1.md`](miplib2017_zib_package/REVIEWER_INSTRUCTIONS_MIPLIB_v2_1.md).)*
6. **Verify MIPLIB 2017 Closure #5 (`graph40-20-1rand = -15`, Zero External Dependencies, ~10 s):**
   Download official `graph40-20-1rand.mps.gz` from `https://miplib.zib.de/` (SHA-256 `3b5d4b0a62c884d446ecfb97049da2fab81cd949b55189871e9413af3a0bc649`) and run:
   ```bash
   python3 -O miplib2017_zib_package/graph40-20-1rand/referee10a_verify_g40.py --mps graph40-20-1rand.mps.gz
   ```
