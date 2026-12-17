# Quickstart Verification Guide — GitHub Repository (`v1.9`, December 17, 2026)

1. **Verify Cryptographic Integrity (`SHA-256`):**
   ```bash
   sha256sum -c audits_and_manifests/SHA256SUMS.txt
   (cd miplib2017_zib_package && sha256sum -c SHA256SUMS.txt)
   ```
2. **Verify All 4 NEW Wave-18K Hunter Theta World Records (`70/70` Live `teorth` WRs Across `58` Constants [`12` Both Sides] — 100% Unconditional, Zero Floats, Zero `assert`s, Zero `BigFloat`, Zero-Import Julia, 3 Engines):**
   ```bash
   cd teorth_world_records/wave18_hunter_theta_4wr_sound_verified
   # Engine 1 (Zero-Float Pure-Stdlib Python under -B -O):
   python3 -B -O c38a_lb/verify_c38a_lb_independent.py c38a_lb/c38a_lb_cert.json  # 2D SAW (17 built-in NCs)
   python3 -B -O c4b_lb/verify_c4b_lb_independent.py   c4b_lb/c4b_lb_cert.json   # Furstenberg-Sarkozy (18 built-in NCs)
   python3 -B -O c86a_ub/verify_c86a_ub_independent.py c86a_ub/c86a_ub_cert.json # Schur-Siegel-Smyth (15 built-in NCs)
   python3 -B -O c10a_lb/verify_c10a_lb_independent.py c10a_lb/c10a_lb_cert.json # Real Grothendieck (16 built-in NCs)
   # Engine 2 (Pure-Base Zero-Import Julia 1.12.7 --startup-file=no; 0 BigFloat, 19/19 NIST SHA-256):
   julia --startup-file=no c38a_lb/verify_c38a_lb_engine2.jl c38a_lb/c38a_lb_cert.json
   julia --startup-file=no c4b_lb/verify_c4b_lb_engine2.jl   c4b_lb/c4b_lb_cert.json
   julia --startup-file=no c86a_ub/verify_c86a_ub_engine2.jl c86a_ub/c86a_ub_cert.json
   julia --startup-file=no c10a_lb/verify_c10a_lb_engine2.jl c10a_lb/c10a_lb_cert.json
   # Engine 3 (Portable Offline Clean-Room Referee #22 Verifiers under -B -O):
   python3 -B -O referee22/cleanroom_e3_c38a.py
   python3 -B -O referee22/cleanroom_e3_c4b.py
   python3 -B -O referee22/cleanroom_e3_c10a.py
   python3 -B -O referee22/cleanroom_e3_c86a.py
   ```
   *(Prior `WR-63`–`WR-66` remain under `teorth_world_records/wave18_hunter_eta_4wr_sound_verified/`, `WR-59`–`WR-62` under `wave18_hunter_zeta_4wr_sound_verified/`, `WR-55`–`WR-58` under `wave18_hunter_epsilon_4wr_sound_verified/`, `WR-51`–`WR-54` under `wave18_hunter_delta_4wr_sound_verified/`, and `WR-45`–`WR-50` under `wave18_hunter_alpha_and_c71a_6wr_sound_verified/`.)*
3. **Verify MIPLIB 2017 Closure #5 (`graph40-20-1rand = -15`, Zero External Dependencies, ~10 s):**
   Download official `graph40-20-1rand.mps.gz` from `https://miplib.zib.de/` (SHA-256 `3b5d4b0a62c884d446ecfb97049da2fab81cd949b55189871e9413af3a0bc649`) and run:
   ```bash
   python3 -O miplib2017_zib_package/graph40-20-1rand/referee10a_verify_g40.py --mps graph40-20-1rand.mps.gz
   ```
4. **Verify Any of the `189` Lean 4.33.1 Modules (`129,624` Lines · `4,103` Decls · `0 sorry` · `0 native_decide`):**
   ```bash
   lake env lean lean4_modules/18_wave18_lefttosolve_batch7/Arxiv190109443FriedlanderNadirashviliReduction.lean
   lake env lean lean4_modules/19_wave18_lefttosolve_batch8/OeisA377335CornerCenteredPolycubeReduction.lean
   lake env lean lean4_modules/20_wave18_lefttosolve_batch9/OeisA265196FirstBorweinConjectureReduction.lean
   ```
   *(All `40/40` LIVE CI-green `lefttosolve2/open-math-agents` PR reductions `#304537`..`#308476` and queued PR #6 `oeis-a362006.R1.H1.lean` are bundled under `audits_and_manifests/lefttosolve_submissions/`.)*
