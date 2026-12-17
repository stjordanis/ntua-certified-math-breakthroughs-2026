# Quickstart Verification Guide — GitHub Repository (`v2.1`, December 18, 2026)

1. **Verify Cryptographic Integrity (`SHA-256`):**
   ```bash
   sha256sum -c audits_and_manifests/SHA256SUMS.txt
   (cd miplib2017_zib_package && sha256sum -c SHA256SUMS.txt)
   ```
2. **NEW `v2.1`: Verify MIPLIB 2017 `ns1690781` Exact-Rational Dual Bound World Record (`-932.6852757600417`, `0.31995%` Gap) & `1,403 / 1,404` `viprchk` Certification (`5/5` Archived `.vipr.gz` Live Pure-Python Verified, Zero External Dependencies!):**
   Download official `ns1690781.mps.gz` from `https://miplib.zib.de/` (SHA-256 `73491752fd5ef563322b8a26c4040b1925c80b56e8ef33f76c9c19e362b693e1`) and run:
   ```bash
   python3 -B -O miplib2017_zib_package/ns1690781_exact_wr_v1_4/verify_ns169_closure6_all.py \
     --raw-mps ns1690781.mps.gz \
     --run-sub-verifiers \
     --require-world-record \
     --check-manifest
   ```
   *(Expected verdict: `"SOUND_VERIFIED_NS169_WORLD_RECORD_EXACT"`, `295/295` manifest files verified, `8/8` full-raw-MPS sub-verifiers PASS, `5/5` `.vipr.gz` certificates verified across `9,139/9,139` exact derivations, global optimality honestly open. Full guide: [`miplib2017_zib_package/REVIEWER_INSTRUCTIONS_MIPLIB_v2_1.md`](miplib2017_zib_package/REVIEWER_INSTRUCTIONS_MIPLIB_v2_1.md).)*
3. **NEW `v2.1`: Verify Any of the `199` Lean 4.33.1 Modules (`138,098` Lines · `4,381` Decls · `0 sorry` · `0 native_decide`) & `50 / 50` LIVE CI-Green `lefttosolve` PRs:**
   ```bash
   lake env lean lean4_modules/22_wave18_lefttosolve_batch11/Mo437309LegendreSymbolRunsReduction.lean
   lake env lean lean4_modules/22_wave18_lefttosolve_batch11/OeisA321217GenocchiIrregularPrimesReduction.lean
   lake env lean lean4_modules/22_wave18_lefttosolve_batch11/OeisA143586KolakoskiFanRatioReduction.lean
   lake env lean lean4_modules/22_wave18_lefttosolve_batch11/OeisA124168NStepFibonacciIntersectionsReduction.lean
   lake env lean lean4_modules/22_wave18_lefttosolve_batch11/OeisA358315MirimanoffS3OrbitsReduction.lean
   ```
   *(All `50/50` LIVE CI-green `lefttosolve2/open-math-agents` PR reductions `#304537`..`#310229` and queued PR #6 `oeis-a362006.R1.H1.lean` are bundled under [`audits_and_manifests/lefttosolve_submissions/`](audits_and_manifests/lefttosolve_submissions/).)*
4. **Verify Wave-18L Hunter Iota World Records (`74/74` Live `teorth` WRs Across `62` Constants [`12` Both Sides] — Zero Floats, Zero `assert`s, Zero `BigFloat`, Zero-Import Julia; `C_7b`/`C_102c`/`C_33a` 100% Unconditional, `C_84a` Conditional on `[SDP2026-84a-2]*` ERH-Port):**
   ```bash
   cd teorth_world_records/wave18_hunter_iota_4wr_sound_verified
   python3 -B -O c7b_ub/verify_c7b_ub_independent.py     c7b_ub/c7b_ub_cert.json
   python3 -B -O c102c_ub/verify_c102c_ub_independent.py c102c_ub/c102c_ub_cert.json
   python3 -B -O c33a_lb/verify_c33a_lb_independent.py   c33a_lb/c33a_lb_cert.json
   python3 -B -O c84a_lb/verify_c84a_lb_independent.py   c84a_lb/c84a_lb_cert.json
   julia --startup-file=no c7b_ub/verify_c7b_ub_engine2.jl     c7b_ub/c7b_ub_cert.json
   julia --startup-file=no c102c_ub/verify_c102c_ub_engine2.jl c102c_ub/c102c_ub_cert.json
   julia --startup-file=no c33a_lb/verify_c33a_lb_engine2.jl   c33a_lb/c33a_lb_cert.json
   julia --startup-file=no c84a_lb/verify_c84a_lb_engine2.jl   c84a_lb/c84a_lb_cert.json
   ```
5. **Verify MIPLIB 2017 Closure #5 (`graph40-20-1rand = -15`, Zero External Dependencies, ~10 s):**
   Download official `graph40-20-1rand.mps.gz` from `https://miplib.zib.de/` (SHA-256 `3b5d4b0a62c884d446ecfb97049da2fab81cd949b55189871e9413af3a0bc649`) and run:
   ```bash
   python3 -O miplib2017_zib_package/graph40-20-1rand/referee10a_verify_g40.py --mps graph40-20-1rand.mps.gz
   ```
