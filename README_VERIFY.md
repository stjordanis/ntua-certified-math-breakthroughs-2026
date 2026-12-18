# Quickstart Verification Guide — GitHub Repository (`v2.11`, December 18, 2026)

1. **Verify Cryptographic Integrity (`SHA-256`):**
   ```bash
   sha256sum -c audits_and_manifests/SHA256SUMS.txt
   (cd miplib2017_zib_package && sha256sum -c SHA256SUMS.txt)
   ```
2. **NEW `v2.11`: Verify Any of the `239` Lean 4.33.1 Modules (`161,647` Lines · `5,348` Decls · `0 sorry` · `0 native_decide`) & HISTORIC `90 / 90` LIVE CI-Green `lefttosolve` PRs (`91` PR `.lean` Files):**
   ```bash
   # NEW Batch 19 (#235-#239, LIVE CI-GREEN PRs #315327, #315330, #315334, #315339, #315342):
   lake env lean lean4_modules/30_wave18_lefttosolve_batch19/OeisA397297EkgPascalTriangleReduction.lean
   lake env lean lean4_modules/30_wave18_lefttosolve_batch19/OeisA357432DecimalConcatPermutationReduction.lean
   lake env lean lean4_modules/30_wave18_lefttosolve_batch19/OeisA269261KourbatovMod10PrimeGapsReduction.lean
   lake env lean lean4_modules/30_wave18_lefttosolve_batch19/OeisA273995TwinPrimeDifferenceDyadicReduction.lean
   lake env lean lean4_modules/30_wave18_lefttosolve_batch19/OeisA104638ExpPrimeP2ParityBarrierReduction.lean

   # Batch 18 (#230-#234, LIVE CI-GREEN PRs #314968..#314985):
   lake env lean lean4_modules/29_wave18_lefttosolve_batch18/OeisA333676UlamPrimeEquidistributionReduction.lean
   lake env lean lean4_modules/29_wave18_lefttosolve_batch18/OeisA283152TwoUntouchableAliquotDensityReduction.lean
   lake env lean lean4_modules/29_wave18_lefttosolve_batch18/OeisA370503SopfrOmegaSumDiffBijectionReduction.lean
   lake env lean lean4_modules/29_wave18_lefttosolve_batch18/OeisA107578KourbatovRecordGapGaloisReduction.lean
   lake env lean lean4_modules/29_wave18_lefttosolve_batch18/OeisA259540SunRationalQuotientDicksonReduction.lean
   ```
   *(All `90/90` LIVE CI-green `lefttosolve2/open-math-agents` PR reductions `#304537`..`#315342` and queued PR #6 `oeis-a362006.R1.H1.lean` are bundled under [`audits_and_manifests/lefttosolve_submissions/`](audits_and_manifests/lefttosolve_submissions/). Full `239`-module guide: [`lean4_modules/REVIEWER_INSTRUCTIONS_LEAN4_v2_11.md`](lean4_modules/REVIEWER_INSTRUCTIONS_LEAN4_v2_11.md) · Batch 19 report: [`audits_and_manifests/lefttosolve_submissions/AUTONOMOUS_BATCH_19_REPORT.md`](audits_and_manifests/lefttosolve_submissions/AUTONOMOUS_BATCH_19_REPORT.md) · `v2.11` release notes: [`RELEASE_NOTES_v2.11.md`](RELEASE_NOTES_v2.11.md).)*
3. **Verify Wave-18S Hunter Mu World Records (`86 / 86` Live `teorth` WRs Across `74` Constants [`12` Both Sides] — LIVE in `v2.7`; Zero Floats, Zero `assert`s, Zero-Import Julia; `C_9a`/`C_22c` 100% Unconditional, `C_18a`/`C_102a` Conditional MIT Scopes Explicitly Disclosed):**
   ```bash
   cd teorth_world_records/wave18_hunter_mu_wrs83_86
   python3 -B -O c9a_lb/verify_c9a_lb_independent.py     c9a_lb/c9a_lb_cert.json     # stdout SHA-256: f5a1919e...
   python3 -B -O c22c_ub/verify_c22c_ub_independent.py   c22c_ub/c22c_ub_cert.json   # stdout SHA-256: 93edafb2...
   python3 -B -O c18a_ub/verify_c18a_ub_independent.py   c18a_ub/c18a_ub_cert.json   # stdout SHA-256: 1329acc4...
   python3 -B -O c102a_ub/verify_c102a_ub_independent.py c102a_ub/c102a_ub_cert.json # stdout SHA-256: 37e96827...
   julia --startup-file=no c9a_lb/verify_c9a_lb_engine2.jl     c9a_lb/c9a_lb_cert.json
   julia --startup-file=no c22c_ub/verify_c22c_ub_engine2.jl   c22c_ub/c22c_ub_cert.json
   julia --startup-file=no c18a_ub/verify_c18a_ub_engine2.jl   c18a_ub/c18a_ub_cert.json
   julia --startup-file=no c102a_ub/verify_c102a_ub_engine2.jl c102a_ub/c102a_ub_cert.json
   ```
   *(Referee #33 Pass 3 `4/4 SOUND_VERIFIED`: `80/80` NIST SHA-256 vectors, `172/172` built-in NCs + `104/104` Hunter Mu external probes = `276/276` plus Referee #33 Pass-3 `16/16` live hostile CLI negative probes REJECTED & `2/2` KeyReorder PASS, `4/4` Clean-Room E3 PASS, `4/4` 3-way cross-OS bit-identical, peak WSL RSS `1,026.57 MiB`. Full `86/86` guide: [`teorth_world_records/REVIEWER_INSTRUCTIONS_TEORTH_86_WORLD_RECORDS_v2_7.md`](teorth_world_records/REVIEWER_INSTRUCTIONS_TEORTH_86_WORLD_RECORDS_v2_7.md) · `v2.7` release notes: [`RELEASE_NOTES_v2.7.md`](RELEASE_NOTES_v2.7.md).)*
4. **Verify Wave-18P Hunter Lambda World Records (`WR #79` – `WR #82`: `C_84b`, `C_4c`, `C_13a`, `C_94a`, LIVE in `v2.4`):**
   ```bash
   cd teorth_world_records/wave18_hunter_lambda_wrs79_82
   python3 -B -O c84b_ub/verify_c84b_ub_independent.py c84b_ub/c84b_ub_cert.json # stdout SHA-256: 4ecb8246...
   python3 -B -O c4c_ub/verify_c4c_ub_independent.py   c4c_ub/c4c_ub_cert.json   # stdout SHA-256: 0e4da1bd...
   python3 -B -O c13a_ub/verify_c13a_ub_independent.py c13a_ub/c13a_ub_cert.json # stdout SHA-256: 87bd47d4...
   python3 -B -O c94a_ub/verify_c94a_ub_independent.py c94a_ub/c94a_ub_cert.json # stdout SHA-256: 41bbd1bb...
   ```
   *(Referee #30 Pass 2 `4/4 SOUND_VERIFIED`: `80/80` NIST SHA-256 vectors, `110/110` external hostile CLI probe runs + `158/158` built-in NCs = `268/268` Hunter Lambda rejections. `v2.4` release notes: [`RELEASE_NOTES_v2.4.md`](RELEASE_NOTES_v2.4.md).)*
5. **Verify Wave-18N Hunter Kappa World Records (`WR #75` – `WR #78`: `C_1d`, `C_31b`, `C_1c`, `C_88b`):**
   ```bash
   cd teorth_world_records/wave18_hunter_kappa_wrs75_78
   python3 -B -O c1d_lb/verify_c1d_lb_independent.py   c1d_lb/c1d_lb_cert.json   # stdout SHA-256: 6d0eb5a0...
   python3 -B -O c31b_ub/verify_c31b_ub_independent.py c31b_ub/c31b_ub_cert.json # stdout SHA-256: ab1b2e74...
   python3 -B -O c1c_lb/verify_c1c_lb_independent.py   c1c_lb/c1c_lb_cert.json   # stdout SHA-256: 170ef5da...
   python3 -B -O c88b_ub/verify_c88b_ub_independent.py c88b_ub/c88b_ub_cert.json # stdout SHA-256: 618671c4...
   ```
6. **Verify MIPLIB 2017 `ns1690781` Exact-Rational Dual Bound World Record (`-932.6852757600417`, `0.31995%` Gap) & `1,403 / 1,404` `viprchk` Certification (`5/5` Archived `.vipr.gz` Live Pure-Python Verified, Zero External Dependencies!):**
   Download official `ns1690781.mps.gz` from `https://miplib.zib.de/` (SHA-256 `73491752fd5ef563322b8a26c4040b1925c80b56e8ef33f76c9c19e362b693e1`) and run:
   ```bash
   python3 -B -O miplib2017_zib_package/ns1690781_exact_wr_v1_4/verify_ns169_closure6_all.py \
     --raw-mps ns1690781.mps.gz \
     --run-sub-verifiers \
     --require-world-record \
     --check-manifest
   ```
   *(Expected verdict: `"SOUND_VERIFIED_NS169_WORLD_RECORD_EXACT"`, `295/295` manifest files verified, `8/8` full-raw-MPS sub-verifiers PASS, `5/5` `.vipr.gz` certificates verified across `9,139/9,139` exact derivations, global optimality honestly open. Full guide: [`miplib2017_zib_package/REVIEWER_INSTRUCTIONS_MIPLIB_v2_1.md`](miplib2017_zib_package/REVIEWER_INSTRUCTIONS_MIPLIB_v2_1.md).)*
7. **Verify MIPLIB 2017 Closure #5 (`graph40-20-1rand = -15`, Zero External Dependencies, ~10 s):**
   Download official `graph40-20-1rand.mps.gz` from `https://miplib.zib.de/` (SHA-256 `3b5d4b0a62c884d446ecfb97049da2fab81cd949b55189871e9413af3a0bc649`) and run:
   ```bash
   python3 -O miplib2017_zib_package/graph40-20-1rand/referee10a_verify_g40.py --mps graph40-20-1rand.mps.gz
   ```
