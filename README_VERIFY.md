# Quickstart Verification Guide — GitHub Repository (`v1.8`, December 17, 2026)

1. **Verify Cryptographic Integrity (`SHA-256`):**
   ```bash
   sha256sum -c audits_and_manifests/SHA256SUMS.txt
   (cd miplib2017_zib_package && sha256sum -c SHA256SUMS.txt)
   ```
2. **Verify All 4 NEW Wave-18J Hunter Eta World Records (`66/66` Live `teorth` WRs Across `54` Constants [`12` Both Sides] — Zero Floats, Zero `assert`s, Zero `BigFloat`, 3 Engines):**
   ```bash
   cd teorth_world_records/wave18_hunter_eta_4wr_sound_verified
   # Engine 1 (Zero-Float Pure-Stdlib Python under -O):
   python3 -O c81a_ub/verify_c81a_ub_independent.py  # Brun's B_2 (15 built-in NCs)
   python3 -O c68a_lb/verify_c68a_lb_independent.py  # Korenblum (10,418 Rolle blocks + 14 built-in NCs)
   python3 -O c89a_ub/verify_c89a_ub_independent.py  # Ramsey K_4 (100% exact integer + 13 built-in NCs)
   python3 -O c22a_ub/verify_c22a_ub_independent.py  # Tight Knot (100% unconditional + 13 built-in NCs)
   # Clean-Room Engine 3 (Referee #20 under -O; c68a/c81a mpmath, c22a sympy+mpmath, c89a numpy):
   python3 -O referee20/cleanroom_e3_c81a.py
   python3 -O referee20/cleanroom_e3_c68a.py
   python3 -O referee20/cleanroom_e3_c89a.py
   python3 -O referee20/cleanroom_e3_c22a.py
   ```
   *(All 4 also ship with zero-`BigFloat` pure-stdlib Julia `1.12.7` Engine-2 verifiers `verify_*_engine2.jl`. Prior `WR-59`–`WR-62` verifiers remain under `teorth_world_records/wave18_hunter_zeta_4wr_sound_verified/`, `WR-55`–`WR-58` under `teorth_world_records/wave18_hunter_epsilon_4wr_sound_verified/`, `WR-51`–`WR-54` under `teorth_world_records/wave18_hunter_delta_4wr_sound_verified/`, and `WR-45`–`WR-50` under `teorth_world_records/wave18_hunter_alpha_and_c71a_6wr_sound_verified/`.)*
3. **Verify MIPLIB 2017 Closure #5 (`graph40-20-1rand = -15`, Zero External Dependencies, ~10 s):**
   Download official `graph40-20-1rand.mps.gz` from `https://miplib.zib.de/` (SHA-256 `3b5d4b0a62c884d446ecfb97049da2fab81cd949b55189871e9413af3a0bc649`) and run:
   ```bash
   python3 -O miplib2017_zib_package/graph40-20-1rand/referee10a_verify_g40.py --mps graph40-20-1rand.mps.gz
   ```
4. **Verify Any of the `174` Lean 4.33.1 Modules (`118,249` Lines · `3,663` Decls · `0 sorry` · `0 native_decide`):**
   ```bash
   lake env lean lean4_modules/15_wave18_lefttosolve_batch4/OeisA386482EkgEvenDensityReduction.lean
   lake env lean lean4_modules/16_wave18_lefttosolve_batch5/Arxiv210305659EinsteinMinVolReduction.lean
   lake env lean lean4_modules/17_wave18_lefttosolve_batch6/OeisA224416CatalanPolyGaloisReduction.lean
   ```
   *(All `25/25` LIVE CI-green `lefttosolve2/open-math-agents` PR reductions `#304537`..`#307444` and queued PR #6 `oeis-a362006.R1.H1.lean` are bundled under `audits_and_manifests/lefttosolve_submissions/`.)*
