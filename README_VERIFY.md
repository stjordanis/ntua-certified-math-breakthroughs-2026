# Quickstart Verification Guide (`v1.3`, December 16, 2026)

1. **Verify Cryptographic Integrity (`SHA-256`):**
   ```bash
   sha256sum -c 06_AUDIT_ERRATA_AND_SHA256_MANIFEST/SHA256SUMS.txt
   ```
2. **Verify MIPLIB 2017 Closure #5 (`graph40-20-1rand = -15`, Zero External Dependencies, ~10 s):**
   Download official `graph40-20-1rand.mps.gz` from `https://miplib.zib.de/` (SHA-256 `3b5d4b0a62c884d446ecfb97049da2fab81cd949b55189871e9413af3a0bc649`) and run:
   ```bash
   python3 -O 02_MIPLIB_2017_ZIB_REVIEWER_PACKAGE_v1_3/graph40-20-1rand/referee10a_verify_g40.py \
     --mps graph40-20-1rand.mps.gz
   ```
3. **Verify All 6 Wave-18 Breaker J World Records (`44/44` Live `teorth` WRs, Zero Floats, Zero `assert`s):**
   ```bash
   cd 03_TEORTH_OPTIMIZATIONPROBLEMS_WORLD_RECORDS_44_SOUND_VERIFIED/wave18_breaker_j_6wr_sound_verified
   python3 -O c103a_lb/verify_c103a_lb_independent.py c103a_lb/design_186pos_H185.json
   python3 -O c97a_ub/verify_c97a_ub_independent.py c97a_ub/c97a_ub_D294_cert.json
   python3 -O c30a_ub/verify_c30a_ub_independent.py c30a_ub/c30a_ub_cert.json
   python3 -O c30a_lb/verify_c30a_lb_independent.py c30a_lb/c30a_lb_cert.json
   python3 -O c15b_lb/verify_c15b_lb_independent.py c15b_lb/c15b_lb_cert.json
   python3 -O c31a_ub/verify_c31a_ub_independent.py c31a_ub/c31a_ub_cert.json
   ```
   *(All 6 also have independent pure-stdlib Julia Engine-2 verifiers `verify_*_engine2.jl` and clean-room Referee #10B Python verifiers in `referee10b/`.)*
4. **Verify Any of the `135` Lean 4.33.1 Modules (`0 sorry`, `0 native_decide`):**
   ```bash
   lake env lean 04_LEAN4_135_KERNEL_VERIFIED_MODULES/09_wave18_miner_k_erdos_ppr_ant_combinatorics/Erdos302UnitFractionTriplesClosure.lean
   ```
