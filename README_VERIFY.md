# Quickstart Verification Guide — GitHub Repository (`v1.4`, December 16, 2026)

1. **Verify Cryptographic Integrity (`SHA-256`):**
   ```bash
   sha256sum -c audits_and_manifests/SHA256SUMS.txt
   (cd miplib2017_zib_package && sha256sum -c SHA256SUMS.txt)
   ```
2. **Verify All 6 NEW Wave-18 World Records (`50/50` Live `teorth` WRs Across `39` Constants — Zero Floats, Zero `assert`s, 3 Engines):**
   ```bash
   cd teorth_world_records/wave18_hunter_alpha_and_c71a_6wr_sound_verified
   python3 -O c20c_ub/verify_c20c_ub_independent.py
   python3 -O c75a_ub/verify_c75a_ub_independent.py
   python3 -O c53a_ub/verify_c53a_ub_independent.py
   python3 -O c12a_lb/verify_c12a_lb_independent.py
   python3 -O c12a_ub/verify_c12a_ub_independent.py
   python3 -O c71a_lb/verify_c71a_lb_independent.py
   # Hardened Engine 3 (Referee #12 & #12B):
   python3 -O referee12/verify_ref12_c75a.py
   python3 -O referee12/verify_ref12_c12a_ub.py
   ```
   *(All 6 also ship with pure-stdlib Julia Engine-2 verifiers `verify_*_engine2.jl` and clean-room Referee #12/#12B Python Engine-3 verifiers in `referee12/` & `referee12b/`.)*
3. **Verify MIPLIB 2017 Closure #5 (`graph40-20-1rand = -15`, Zero External Dependencies, ~10 s):**
   Download official `graph40-20-1rand.mps.gz` from `https://miplib.zib.de/` (SHA-256 `3b5d4b0a62c884d446ecfb97049da2fab81cd949b55189871e9413af3a0bc649`) and run:
   ```bash
   python3 -O miplib2017_zib_package/graph40-20-1rand/referee10a_verify_g40.py      --mps graph40-20-1rand.mps.gz
   ```
4. **Verify Any of the `146` Lean 4.33.1 Modules (`104,329` Lines · `0 sorry` · `0 native_decide`):**
   ```bash
   lake env lean lean4_modules/11_wave18_hunter_beta_m2_wolfram_nullstellensatz_sos/PythagorasMotzkinChoiLamSOS.lean
   lake env lean lean4_modules/10_wave18f_opencode_open_conjectures/LonelyRunnerStructuralBounds.lean
   ```
