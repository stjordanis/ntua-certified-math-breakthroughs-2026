# Quickstart Verification Guide — GitHub Repository (`v1.5`, December 17, 2026)

1. **Verify Cryptographic Integrity (`SHA-256`):**
   ```bash
   sha256sum -c audits_and_manifests/SHA256SUMS.txt
   (cd miplib2017_zib_package && sha256sum -c SHA256SUMS.txt)
   ```
2. **Verify All 4 NEW Wave-18 Hunter Delta World Records (`54/54` Live `teorth` WRs Across `43` Constants — Zero Floats, Zero `assert`s, 3 Engines):**
   ```bash
   cd teorth_world_records/wave18_hunter_delta_4wr_sound_verified
   # Engine 1 (Zero-Float Python stdlib under -O):
   python3 -O c47a_lb/verify_c47a_lb_independent.py    # ~12 s (100% unconditional, X==Y sweep)
   python3 -O c96a_ub/verify_c96a_ub_independent.py    # ~65-130 s (6,583 F_6 + 43 PD + 10 NCs)
   python3 -O c17a_ub/verify_c17a_ub_independent.py    # ~6-12 min (961 rows + 865k L(t))
   python3 -O c57b_lb/verify_c57b_lb_independent.py    # ~8-10 min (4,142 nodes + 10 NCs)
   # Clean-Room Engine 3 (Referee #14 under -O):
   python3 -O referee14/verify_ref14_c47a.py
   python3 -O referee14/verify_ref14_c96a.py
   python3 -O referee14/verify_ref14_c17a.py
   python3 -O referee14/verify_ref14_c57b.py
   ```
   *(All 4 also ship with pure-stdlib Julia Engine-2 verifiers `verify_*_engine2.jl`. Prior `WR-45` – `WR-50` verifiers remain under `teorth_world_records/wave18_hunter_alpha_and_c71a_6wr_sound_verified/`.)*
3. **Verify MIPLIB 2017 Closure #5 (`graph40-20-1rand = -15`, Zero External Dependencies, ~10 s):**
   Download official `graph40-20-1rand.mps.gz` from `https://miplib.zib.de/` (SHA-256 `3b5d4b0a62c884d446ecfb97049da2fab81cd949b55189871e9413af3a0bc649`) and run:
   ```bash
   python3 -O miplib2017_zib_package/graph40-20-1rand/referee10a_verify_g40.py --mps graph40-20-1rand.mps.gz
   ```
4. **Verify Any of the `153` Lean 4.33.1 Modules (`105,679` Lines · `0 sorry` · `0 native_decide`):**
   ```bash
   lake env lean lean4_modules/12_wave18_lefttosolve_7modules/OeisA362006TaylorFloorReduction.lean
   lake env lean lean4_modules/12_wave18_lefttosolve_7modules/Arxiv260705739TanArctanSumAlgebra.lean
   ```
