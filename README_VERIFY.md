# Quickstart Verification Guide — GitHub Repository (`v1.7`, December 17, 2026)

1. **Verify Cryptographic Integrity (`SHA-256`):**
   ```bash
   sha256sum -c audits_and_manifests/SHA256SUMS.txt
   (cd miplib2017_zib_package && sha256sum -c SHA256SUMS.txt)
   ```
2. **Verify All 4 NEW Wave-18I Hunter Zeta World Records (`62/62` Live `teorth` WRs Across `50` Constants [`12` Both Sides] — Zero Floats, Zero `assert`s, 3 Engines):**
   ```bash
   cd teorth_world_records/wave18_hunter_zeta_4wr_sound_verified
   # Engine 1 (Zero-Float Pure-Stdlib Python under -O):
   python3 -O c4a_lb/verify_c4a_lb_independent.py    # ~28 s (100% exact integer, 12 NCs)
   python3 -O c57c_ub/verify_c57c_ub_independent.py  # ~115 s (100% unconditional, 6-arc deg-28 Bernstein + 11 NCs)
   python3 -O c82a_ub/verify_c82a_ub_independent.py  # ~185 s (100% unconditional [Doc01b], 8,500 panels + 11 NCs)
   python3 -O c57a_ub/verify_c57a_ub_independent.py  # ~215 s (exact 4x Trefethen GL + 11 NCs)
   # Clean-Room Engine 3 (Referee #18 under -O; c4a stdlib, c57c/c57a mpmath, c82a sympy+mpmath):
   python3 -O referee18/cleanroom_e3_c4a.py
   python3 -O referee18/cleanroom_e3_c57c.py
   python3 -O referee18/cleanroom_e3_c82a.py
   python3 -O referee18/cleanroom_e3_c57a.py
   ```
   *(All 4 also ship with pure-stdlib Julia `1.12.7` Engine-2 verifiers `verify_*_engine2.jl`. Prior `WR-55`–`WR-58` verifiers remain under `teorth_world_records/wave18_hunter_epsilon_4wr_sound_verified/`, `WR-51`–`WR-54` under `teorth_world_records/wave18_hunter_delta_4wr_sound_verified/`, and `WR-45`–`WR-50` under `teorth_world_records/wave18_hunter_alpha_and_c71a_6wr_sound_verified/`.)*
3. **Verify MIPLIB 2017 Closure #5 (`graph40-20-1rand = -15`, Zero External Dependencies, ~10 s):**
   Download official `graph40-20-1rand.mps.gz` from `https://miplib.zib.de/` (SHA-256 `3b5d4b0a62c884d446ecfb97049da2fab81cd949b55189871e9413af3a0bc649`) and run:
   ```bash
   python3 -O miplib2017_zib_package/graph40-20-1rand/referee10a_verify_g40.py --mps graph40-20-1rand.mps.gz
   ```
4. **Verify Any of the `159` Lean 4.33.1 Modules (`108,148` Lines · `3,319` Decls · `0 sorry` · `0 native_decide`):**
   ```bash
   lake env lean lean4_modules/14_wave18_lefttosolve_batch3/OeisA379446BinaryPopcountReduction.lean
   lake env lean lean4_modules/14_wave18_lefttosolve_batch3/OeisA246055MeanMedianReduction.lean
   lake env lean lean4_modules/13_wave18_lefttosolve_batch2/OeisA362006R1H1Proof.lean
   ```
   *(All `10/10` LIVE CI-green `lefttosolve2/open-math-agents` PR reductions `#304537/#305030/#305035/#305040/#305048/#305765/#305767/#305770/#305775/#305780` and queued PR #6 `oeis-a362006.R1.H1.lean` are bundled under `audits_and_manifests/lefttosolve_submissions/`.)*
