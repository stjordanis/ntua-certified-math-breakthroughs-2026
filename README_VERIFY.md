# Quickstart Verification Guide — GitHub Repository (`v2.0`, December 17, 2026)

1. **Verify Cryptographic Integrity (`SHA-256`):**
   ```bash
   sha256sum -c audits_and_manifests/SHA256SUMS.txt
   (cd miplib2017_zib_package && sha256sum -c SHA256SUMS.txt)
   ```
2. **Verify All 4 NEW Wave-18L Hunter Iota World Records (`74/74` Live `teorth` WRs Across `62` Constants [`12` Both Sides] — Zero Floats, Zero `assert`s, Zero `BigFloat`, Zero-Import Julia; `C_7b`/`C_102c`/`C_33a` 100% Unconditional, `C_84a` Conditional on `[SDP2026-84a-2]*` ERH-Port):**
   ```bash
   cd teorth_world_records/wave18_hunter_iota_4wr_sound_verified
   # Engine 1 (Zero-Float Pure-Stdlib Python under -B -O):
   python3 -B -O c7b_ub/verify_c7b_ub_independent.py     c7b_ub/c7b_ub_cert.json     # Gamma(1/4) (17 NCs, unconditional)
   python3 -B -O c102c_ub/verify_c102c_ub_independent.py c102c_ub/c102c_ub_cert.json # 3D Dodecahedron (17 NCs, unconditional)
   python3 -B -O c33a_lb/verify_c33a_lb_independent.py   c33a_lb/c33a_lb_cert.json   # Binary Ihara A(2) (17 NCs, unconditional)
   python3 -B -O c84a_lb/verify_c84a_lb_independent.py   c84a_lb/c84a_lb_cert.json   # Planar Unit Distances (22 NCs, cond. ERH-port *)
   # Engine 2 (Pure-Base Zero-Import Julia 1.12.7 --startup-file=no; 0 BigFloat, 52/52 NIST SHA-256):
   julia --startup-file=no c7b_ub/verify_c7b_ub_engine2.jl     c7b_ub/c7b_ub_cert.json
   julia --startup-file=no c102c_ub/verify_c102c_ub_engine2.jl c102c_ub/c102c_ub_cert.json
   julia --startup-file=no c33a_lb/verify_c33a_lb_engine2.jl   c33a_lb/c33a_lb_cert.json
   julia --startup-file=no c84a_lb/verify_c84a_lb_engine2.jl   c84a_lb/c84a_lb_cert.json
   ```
   *(Prior `WR-67`–`WR-70` remain under `teorth_world_records/wave18_hunter_theta_4wr_sound_verified/`, `WR-63`–`WR-66` under `wave18_hunter_eta_4wr_sound_verified/`, `WR-59`–`WR-62` under `wave18_hunter_zeta_4wr_sound_verified/`, `WR-55`–`WR-58` under `wave18_hunter_epsilon_4wr_sound_verified/`, `WR-51`–`WR-54` under `wave18_hunter_delta_4wr_sound_verified/`, and `WR-45`–`WR-50` under `wave18_hunter_alpha_and_c71a_6wr_sound_verified/`.)*
3. **Verify MIPLIB 2017 Closure #5 (`graph40-20-1rand = -15`, Zero External Dependencies, ~10 s):**
   Download official `graph40-20-1rand.mps.gz` from `https://miplib.zib.de/` (SHA-256 `3b5d4b0a62c884d446ecfb97049da2fab81cd949b55189871e9413af3a0bc649`) and run:
   ```bash
   python3 -O miplib2017_zib_package/graph40-20-1rand/referee10a_verify_g40.py --mps graph40-20-1rand.mps.gz
   ```
4. **Verify Any of the `194` Lean 4.33.1 Modules (`133,825` Lines · `4,252` Decls · `0 sorry` · `0 native_decide`):**
   ```bash
   lake env lean lean4_modules/21_wave18_lefttosolve_batch10/OeisA326408SquareMazeMinesweeperReduction.lean
   lake env lean lean4_modules/21_wave18_lefttosolve_batch10/OeisA079404DoubleHarmonicTwoAdicReduction.lean
   lake env lean lean4_modules/21_wave18_lefttosolve_batch10/OeisA369055BilinearPrimeFormReduction.lean
   ```
   *(All `45/45` LIVE CI-green `lefttosolve2/open-math-agents` PR reductions `#304537`..`#309137` and queued PR #6 `oeis-a362006.R1.H1.lean` are bundled under `audits_and_manifests/lefttosolve_submissions/`.)*
