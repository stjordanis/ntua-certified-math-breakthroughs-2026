# Quickstart Verification Guide — GitHub Repository (`v2.13`, December 21, 2026)

1. **Verify Cryptographic Integrity (`SHA-256`):**
   ```bash
   sha256sum -c audits_and_manifests/SHA256SUMS.txt
   (cd miplib2017_zib_package && sha256sum -c SHA256SUMS.txt)
   ```
2. **NEW `v2.13`: Verify Hunter Nu Pass-2 World Records (`90 / 90` Certified `teorth` WRs Across `78` Constants [`12` Both Sides]; Zero Floats, Zero `assert`s, Zero-Import Julia; `WR #87` `C_36a` STILL STRICTLY LIVE WR AHEAD OF `17acb035`!):**
   ```bash
   cd teorth_world_records/wave18_hunter_nu_pass2_wrs87_90
   python3 -B -O wr87_c36a/verify_c36a_ub_independent.py wr87_c36a/c36a_ub_cert.json # stdout SHA-256: c1d8c0cb... (LIVE WR vs 17acb035!)
   python3 -B -O wr88_c95a/verify_c95a_ub_independent.py wr88_c95a/c95a_ub_cert.json # stdout SHA-256: 5c0bb9b5... (valid Dec-18 WR, superseded Dec 20)
   python3 -B -O wr89_c22b/verify_c22b_ub_independent.py wr89_c22b/c22b_ub_cert.json # stdout SHA-256: 4c6e2f15... (valid Dec-18 WR, superseded Dec 20)
   python3 -B -O wr90_c90a/verify_c90a_ub_independent.py wr90_c90a/c90a_ub_cert.json # stdout SHA-256: f63b83bc... (valid Dec-18 WR, superseded Dec 20)
   julia --startup-file=no wr87_c36a/verify_c36a_ub_engine2.jl wr87_c36a/c36a_ub_cert.json
   julia --startup-file=no wr88_c95a/verify_c95a_ub_engine2.jl wr88_c95a/c95a_ub_cert.json
   julia --startup-file=no wr89_c22b/verify_c22b_ub_engine2.jl wr89_c22b/c22b_ub_cert.json
   julia --startup-file=no wr90_c90a/verify_c90a_ub_engine2.jl wr90_c90a/c90a_ub_cert.json
   ```
   *(Referee #40 Pass 2 `4/4 SOUND_VERIFIED`: `6/6` Pass-1 defects `R40-B1`–`R40-B6` closed, `80/80` NIST SHA-256 vectors, `194/194` built-in NCs, `158/158` hostile PoC & deep-JSON regressions REJECTED with `0 B` stderr, `4/4` 3-way cross-OS bit-identical, peak WSL RSS `813.5 MiB <= 2,048 MiB`. Full `90/90` guide: [`teorth_world_records/REVIEWER_INSTRUCTIONS_TEORTH_90_WORLD_RECORDS_v2_13.md`](teorth_world_records/REVIEWER_INSTRUCTIONS_TEORTH_90_WORLD_RECORDS_v2_13.md) · Referee #40 Pass-2 verdict: [`teorth_world_records/wave18_hunter_nu_pass2_wrs87_90/REFEREE40_PASS2_VERDICT.md`](teorth_world_records/wave18_hunter_nu_pass2_wrs87_90/REFEREE40_PASS2_VERDICT.md) · `v2.13` release notes: [`RELEASE_NOTES_v2.13.md`](RELEASE_NOTES_v2.13.md).)*
3. **NEW `v2.13`: Verify Any of the `252` Lean 4.33.1 Modules (`171,260` Lines · `5,589` Decls · `0 sorry` · `0 native_decide`) & `100` LIVE CI-Green `lefttosolve` PRs (`88` MERGED, `102` PR `.lean` Files):**
   ```bash
   # NEW Tier-1 Breakthrough Closures (#250-#252; PR #329437 CI Run 50725437832 accepted):
   lake env lean lean4_modules/33_wave18_tier1_closer/Mo389948AbelianPushforward.lean
   lake env lean lean4_modules/33_wave18_tier1_closer/HesseGroupLawKernelCore.lean
   lake env lean lean4_modules/33_wave18_tier1_closer/TeorthC103aHeilbronnWR.lean

   # NEW Batch 21 (#245-#249; LIVE CI-GREEN PRs #329428, #329429, #329430, #329431 + locally verified #329433):
   lake env lean lean4_modules/32_wave18_lefttosolve_batch21/Mo67057UniformThueEquationsReduction.lean
   lake env lean lean4_modules/32_wave18_lefttosolve_batch21/Mo271702SecondStagePrimeGapDensityReduction.lean
   lake env lean lean4_modules/32_wave18_lefttosolve_batch21/OeisA216063AdjacentDigitFreePowersReduction.lean
   lake env lean lean4_modules/32_wave18_lefttosolve_batch21/OeisA329415LexSevenWindowPrimeSumsReduction.lean
   lake env lean lean4_modules/32_wave18_lefttosolve_batch21/OeisA217016SmoothGapGoldbachBroadhurstReduction.lean
   ```
   *(All `101` live `lefttosolve2/open-math-agents` PR files `#304537`..`#329437` [`88` MERGED, `13` Open, `100` LIVE CI-GREEN + `#329433` awaiting upstream CI rerun after GitHub Actions `startup_failure` Run `50691630816`] and queued PR #6 `oeis-a362006.R1.H1.lean` are bundled under [`audits_and_manifests/lefttosolve_submissions/`](audits_and_manifests/lefttosolve_submissions/). Full `252`-module guide: [`lean4_modules/REVIEWER_INSTRUCTIONS_LEAN4_v2_13.md`](lean4_modules/REVIEWER_INSTRUCTIONS_LEAN4_v2_13.md) · Tier-1 report: [`audits_and_manifests/lefttosolve_submissions/TIER1_CLOSER_REPORT.md`](audits_and_manifests/lefttosolve_submissions/TIER1_CLOSER_REPORT.md) · Batch 21 report: [`audits_and_manifests/lefttosolve_submissions/AUTONOMOUS_BATCH_21_REPORT.md`](audits_and_manifests/lefttosolve_submissions/AUTONOMOUS_BATCH_21_REPORT.md).)*
4. **Verify Wave-18S Hunter Mu World Records (`WR #83` – `WR #86`: `C_9a`, `C_22c`, `C_18a`, `C_102a`, LIVE in `v2.7`):**
   ```bash
   cd teorth_world_records/wave18_hunter_mu_wrs83_86
   python3 -B -O c9a_lb/verify_c9a_lb_independent.py     c9a_lb/c9a_lb_cert.json     # stdout SHA-256: f5a1919e...
   python3 -B -O c22c_ub/verify_c22c_ub_independent.py   c22c_ub/c22c_ub_cert.json   # stdout SHA-256: 93edafb2...
   python3 -B -O c18a_ub/verify_c18a_ub_independent.py   c18a_ub/c18a_ub_cert.json   # stdout SHA-256: 1329acc4...
   python3 -B -O c102a_ub/verify_c102a_ub_independent.py c102a_ub/c102a_ub_cert.json # stdout SHA-256: 37e96827...
   ```
5. **Verify Wave-18P Hunter Lambda (`WR #79`–`#82`) & Wave-18N Hunter Kappa (`WR #75`–`#78`):**
   ```bash
   cd teorth_world_records/wave18_hunter_lambda_wrs79_82
   python3 -B -O c84b_ub/verify_c84b_ub_independent.py c84b_ub/c84b_ub_cert.json
   python3 -B -O c4c_ub/verify_c4c_ub_independent.py   c4c_ub/c4c_ub_cert.json
   python3 -B -O c13a_ub/verify_c13a_ub_independent.py c13a_ub/c13a_ub_cert.json
   python3 -B -O c94a_ub/verify_c94a_ub_independent.py c94a_ub/c94a_ub_cert.json
   ```
6. **Verify MIPLIB 2017 `ns1690781` Exact-Rational Dual Bound World Record (`-932.6852757600417`, `0.31995%` Gap) & `1,403 / 1,404` `viprchk` Certification:**
   Download official `ns1690781.mps.gz` from `https://miplib.zib.de/` (SHA-256 `73491752fd5ef563322b8a26c4040b1925c80b56e8ef33f76c9c19e362b693e1`) and run:
   ```bash
   python3 -B -O miplib2017_zib_package/ns1690781_exact_wr_v1_4/verify_ns169_closure6_all.py      --raw-mps ns1690781.mps.gz      --run-sub-verifiers      --require-world-record      --check-manifest
   ```
   *(Full guide: [`miplib2017_zib_package/REVIEWER_INSTRUCTIONS_MIPLIB_v2_1.md`](miplib2017_zib_package/REVIEWER_INSTRUCTIONS_MIPLIB_v2_1.md).)*
7. **NEW `v2.13`: Verify Paper 11 (`Frontier Certified Math Software Stack`, `26` pp.):**
   ```bash
   pdftotext papers/paper11_frontier_certified_math_stack/paper11_frontier_certified_math_stack.pdf - | head -n 40
   ```
   *(PDF: [`papers/paper11_frontier_certified_math_stack/paper11_frontier_certified_math_stack.pdf`](papers/paper11_frontier_certified_math_stack/paper11_frontier_certified_math_stack.pdf) · LaTeX: [`paper11_frontier_certified_math_stack.tex`](papers/paper11_frontier_certified_math_stack/paper11_frontier_certified_math_stack.tex) · BibTeX: [`references.bib`](papers/paper11_frontier_certified_math_stack/references.bib).)*
