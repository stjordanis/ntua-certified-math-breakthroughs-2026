# Quickstart Verification Guide — GitHub Repository (`v1.6`, December 17, 2026)

1. **Verify Cryptographic Integrity (`SHA-256`):**
   ```bash
   sha256sum -c audits_and_manifests/SHA256SUMS.txt
   (cd miplib2017_zib_package && sha256sum -c SHA256SUMS.txt)
   ```
2. **Verify All 4 NEW Wave-18H Hunter Epsilon World Records (`58/58` Live `teorth` WRs Across `47` Constants — Zero Floats, Zero `assert`s, 3 Engines):**
   ```bash
   cd teorth_world_records/wave18_hunter_epsilon_4wr_sound_verified
   # Engine 1 (Zero-Float Pure-Stdlib Python under -O):
   python3 -O c13b_ub/verify_c13b_ub_independent.py    # ~4 s (100% unconditional, 48x48 Chord Lemma)
   python3 -O c100a_ub/verify_c100a_ub_independent.py  # ~35-45 s (100% unconditional, 132 tris + 1,578 secants)
   python3 -O c10b_ub/verify_c10b_ub_independent.py    # ~50-70 s (100% unconditional, 14-branch Haagerup)
   python3 -O c98a_lb/verify_c98a_lb_independent.py    # ~140-220 s (pinned SHA + 292 exact boxes)
   # Clean-Room Engine 3 (Referee #16 under -O; requires mpmath):
   python3 -O referee16/verify_ref16_c13b.py
   python3 -O referee16/verify_ref16_c100a.py
   python3 -O referee16/verify_ref16_c10b.py
   python3 -O referee16/verify_ref16_c98a.py
   ```
   *(All 4 also ship with pure-stdlib Julia `1.11.9` Engine-2 verifiers `verify_*_engine2.jl`. Prior `WR-51`–`WR-54` verifiers remain under `teorth_world_records/wave18_hunter_delta_4wr_sound_verified/` and `WR-45`–`WR-50` under `teorth_world_records/wave18_hunter_alpha_and_c71a_6wr_sound_verified/`.)*
3. **Verify MIPLIB 2017 Closure #5 (`graph40-20-1rand = -15`, Zero External Dependencies, ~10 s):**
   Download official `graph40-20-1rand.mps.gz` from `https://miplib.zib.de/` (SHA-256 `3b5d4b0a62c884d446ecfb97049da2fab81cd949b55189871e9413af3a0bc649`) and run:
   ```bash
   python3 -O miplib2017_zib_package/graph40-20-1rand/referee10a_verify_g40.py --mps graph40-20-1rand.mps.gz
   ```
4. **Verify Any of the `154` Lean 4.33.1 Modules (`106,074` Lines · `0 sorry` · `0 native_decide`):**
   ```bash
   lake env lean lean4_modules/13_wave18_lefttosolve_batch2/OeisA362006R1H1Proof.lean
   lake env lean lean4_modules/12_wave18_lefttosolve_7modules/OeisA362006TaylorFloorReduction.lean
   ```
   *(All `5/5` LIVE CI-green `lefttosolve2/open-math-agents` PR reductions `#304537/#305030/#305035/#305040/#305048` and queued PR #6 `oeis-a362006.R1.H1.lean` are bundled under `audits_and_manifests/lefttosolve_submissions/`.)*
