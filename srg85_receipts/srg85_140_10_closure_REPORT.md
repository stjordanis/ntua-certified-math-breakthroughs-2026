# Wave 9 — 100.00% Complete Strict-LRAT Closure of `srg(85,42,20,21)` $D_5$ (`d5:id:12`) Class `140/10` (`6,316 / 6,316` Tasks Closed)

- **Generated (UTC):** `2026-12-12T16:43:00Z`
- **Headline Result:** **100.00% COMPLETE CLOSURE OF `140/10` (5/5 Canonical Orbits, 20/20 Valid `(0x12, 1x12)` States) AND HENCE ALL `6,316 / 6,316` (`100.00%`) TASKS OF `d5:id:12`!**
  - **28.315 GB (`28,315,243,271` bytes)** of strict-verified LRAT proofs across **15** machine-checked UNSAT certificates (`13` branch/sub-cube proofs closing all 4 remaining canonical half-leaves of `140/10`, `1` LRAT proof of the 10-cube partition tautology, and `1` `JordanSolver v62` `CleanRoomCertSAT` certified level-1 branch).
  - Every single proof passed `lrat-check-strict` with **exact line `"c VERIFIED"` and exit code `0`** (`0` `"NOT VERIFIED"` / `"FAILED"` lines, `0` SAT models found).
- **Compute Fleet & Cleanup:**
  - **`local-8core-workstation`** (`workstation-1`): Intel Core i7-4770K (4C/8T @ 3.50 GHz, 32 GiB RAM, Ubuntu 22.04.5 LTS) — **`ZERO_SOLVER_PROCESSES_WORKSTATION_1`** verified post-run.
  - **`secondary-workstation`** (`workstation-2`): Intel Core i5-3330S (4C/4T @ 2.70 GHz, 8 GiB RAM, Ubuntu 24.04 LTS) — **`ZERO_SOLVER_PROCESSES_WORKSTATION_2`** verified post-run.
- **Read-Only Source Integrity:** Zero modifications to `[REDACTED_PRIVATE_PATH]` or `[REDACTED_LOCAL_PATH]` (all SHA-256s verified unchanged), zero touches to Memgraph or `papers/`.
- **Machine-Readable Receipt:** [closure_receipt.json](outputs/wave9_20261212/srg85_140_10_closure/closure_receipt.json)

---

## 1. Mathematical Ground Truth & Epistemic Classification (`MATH-INV-01`)

- **Existence Already Settled:** Existence of $\operatorname{srg}(85,42,20,21)$ is **already settled** (H. Verma, `arXiv:2610.08893v1`, Oct 2026: 10 isomorphism classes with $|\operatorname{Aut}| \in \{21, 3, 1\}$ and automorphism element orders only in $\{1, 3, 7\}$). This closure does **not** claim to settle existence of $\operatorname{srg}(85,42,20,21)$.
- **Open Question Targeted:** **Behbahani's automorphism question for prime order $p = 5$ ($f = 5$ fixed points)** — specifically the compact $D_5 / Z_{10}$ elimination program toward Conditional Structure Theorem T7.
- **Exact `d5:id:12` Completion Ledger:**
  - Prior to Wave 9: Out of 270 $e$-structures $\to$ **6,316** lift tasks, **6,300 / 6,316 (99.75%)** were already closed (`6,214` monolithic strict-LRAT + `21` split-LRAT + `65` mechanical renaming certificates via `split99/rename_cert.py`), and the remaining **15** open tasks mechanically mapped to **`140/10`** (Class 1, $E_2 = E_{\neq} = \emptyset$).
  - **After Wave 9:** Class **`140/10`** is now **100.00% CLOSED**, completing **6,316 / 6,316 (100.00%)** of `d5:id:12` — proving that **no $\operatorname{srg}(85,42,20,21)$ admits a $D_5$ automorphism group of type `d5:id:12`** (subject to the soundness of the unmodified `cube.py`/`gensat.py` encoding, `split99/rename_cert.py`, `extra_sb.py` order-32 residual symmetry breaking, and `lrat-check-strict`).
- **Epistemic Classification (`MATH-INV-01`):** **Tier 2 (Certified Finite Decidable Instance — Complete Machine-Checked Strict-LRAT Closure of Class `140/10` under Residual Symmetry Group $K(Q_{10})$).**

---

## 2. Independent Verification of 5-Orbit Completeness & 10-Cube Tautology Cover

An independent zero-trust Python auditor (`build_final_100pct_closure.py`, zero imports from `extra_sb.py`, reading read-only `colab_id12/L/q_140.txt` directly) mechanically verified:
1. **5-Orbit Completeness of `140/10`:**
   - $Q_{10}$ has diagonal `[4,4,4,4,0,0,0,0,4,4,0,0,0,0,4,4]` ($E_2 = E_{\neq} = \emptyset$), preserved identically by $\alpha_1=(6,7)(8,9)$, $\alpha_2=(2,3)(10,11)$, $\alpha_3=(0,1)(4,5)$, giving $K(Q_{10}) = \langle \alpha_1, \alpha_2, \alpha_3 \rangle \times \langle g_2 \rangle \cong C_2^3 \times C_4$ (order 32).
   - Under $\langle \alpha_3, g_2 \rangle$ (order 8), the 20 valid `(0x12, 1x12)` states ($\{11100, 11010\} \times \binom{\mathbb{Z}_5}{3}$) partition into **exact 5 disjoint orbits** (`4 + 2 + 8 + 4 + 2 = 20 / 20`) with canonical representatives `{00111, 01011, 01101, 01110, 11100}` (all with `0x12 = 11100`).
2. **Quadruple Mechanical Verification of the 10-Cube Partition of `halfleaf_01101` (`c00..c04, c10..c14`):**
   - Extracted the **exact `extra_lits`** directly from all 10 verified `.result.json` receipts on disk (over split variables `{122, 425, 426, 427, 428}`, where `v122` separates the two canonical `0x14` patterns `11000`/`10100` and `{425..428}` forms a 5-leaf binary decision tree forcing the 5 valid weight-4 patterns of block `12x13`).
   - **Pairwise disjointness:** All `45 / 45` cube pairs contain $\ge 1$ complementary literal.
   - **Exact rational Kraft sum:** $\sum_{i=1}^{10} 2^{-|C_i|} = 2\cdot\frac{1}{4} + 2\cdot\frac{1}{8} + 2\cdot\frac{1}{16} + 2\cdot\frac{1}{32} + 2\cdot\frac{1}{32} = 1$ (exact `fractions.Fraction(1, 1)`).
   - **Exhaustive truth table:** All $2^5 = 32$ truth assignments of `{122, 425, 426, 427, 428}` hit **exactly 1** cube (`{c00:8, c01:4, c02:2, c03:1, c04:1, c10:8, c11:4, c12:2, c13:1, c14:1}`).
   - **Z3 SMT Solver:** Negated disjunction of the 10 cubes $\to$ **`UNSAT`**.
   - **Strict LRAT Proof of Partition Cover:** [partition_01101_tautology_neg.cnf](outputs/wave9_20261212/srg85_140_10_closure/partition_01101_tautology_neg.cnf) (`sha256=0306b7c55d015703...`, 10 clauses exact-matched against the 10 receipts) $\to$ CaDiCaL 3.1.0 + `lrat-check-strict` **`UNSAT_VERIFIED`** (`0.065s`, `239 B` LRAT, `proof_sha256=31707cb2ed087966...`, exact `"c VERIFIED"`, `rc=0`).

### Canonical 5-Orbit Closure Summary (`20 / 20` States = `100.00%` CLOSED)

| Orbit | Canonical Rep (`0x12/1x12`) | States | Local $|K_{\text{stab}}|$ | Status | Certified Proof Summary |
|---:|---|---:|---:|---|---|
| **0** | `11100 / 00111` | `4/20` | `8×` | **CLOSED (Tier 2)** | Prior `srg85-split-4`: `140_10_1x12p00111` (`6,817s`, `s UNSATISFIABLE VERIFIED`, `base=d22af3fe43e5536b`, `cnf=c39c2f26a91f9c57`) |
| **1** | `11100 / 01011` | `2/20` | `16×` | **CLOSED (Tier 2)** | **Wave 9 Direct:** `422.784s`, `652,299` conf, `518.5 MB` LRAT, `c VERIFIED` (rc=0) + prior $g_2+c_{12}=1$ map into `1x12p00111` |
| **4** | `11100 / 11100` | `2/20` | `16×` | **CLOSED (Tier 2)** | **Wave 9 Direct:** `1,221.684s`, `1,842,944` conf, `1.508 GB` LRAT, `c VERIFIED` (rc=0) |
| **3** | `11100 / 01110` | `4/20` | `8×` | **CLOSED (Tier 2)** | **Wave 9 Direct:** `2,650.707s`, `3,945,343` conf, `2.894 GB` LRAT, `c VERIFIED` (rc=0) |
| **2** | `11100 / 01101` | `8/20` | `4×` | **CLOSED (Tier 2)** | **Wave 9 10/10 Exact Tautological Split:** `23.394 GB` LRAT across all 10 cubes (`c00..c04, c10..c14`), all 10 `c VERIFIED` (rc=0) |

---

## 3. Complete Per-Proof Strict-LRAT Ledger (`MATH-INV-03` Honest Algorithmic Branding)

### 3A. Binary & Source Integrity Receipts

| Artifact | SHA-256 | Drift / Verification |
|---|---|---|
| `base_140_10.cnf` (`250,614` vars, `2,466,565` clauses) | `d22af3fe43e5536b1b99bc8108db9436fd22e8b4c46712827b5b37d412454a65` | Exact canonical prefix `d22af3fe43e5536b` |
| `extra_sb.py` | `a54f9c2c666a68a22221139c49a106ef2bb5589f78d54c65a88bda0156b003a4` | Exact match with read-only `[REDACTED_PRIVATE_PATH]` |
| `L/q_140.txt` (read-only) | `e771e4bd374992495ab9a8a030d77b9b47a9b0fe69bc679e24ad6d00558eb19e` | Untouched |
| `cadical` 3.1.0 (static, `local-8core-workstation` & `secondary-workstation`) | `8d4428624a4fa492c3948cd955e5c6f6d809be3ecc9b46a9181f9852a65edea2` | Exact match with `colab_id12/SHA256SUMS` |
| `lrat-check-strict` (`local-8core-workstation`, GCC `-O3`) | `5c35ba481a5e81c6cac4116784562c85481de38e711baee261722df1c0873bfa` | Exact match with Wave 6 canary-verified binary |
| `lrat-check-strict` (`secondary-workstation`, `colab_id12`) | `1de112d1578b95cffab1b3d4d6d53c89c57c28aca80120c3e896c5a199356035` | Exact match with `colab_id12/SHA256SUMS` |
| `src/certsat.jl` (`JordanSolver v62` `CleanRoomCertSAT`) | `11366122af1b07d1e368194bfeadeb6015e144212aa76d6d85ffe6a4b6ff70c1` | Zero drift |

### 3B. All 13 Wave-9 Closure Proofs — CaDiCaL 3.1.0 (`--lrat --no-binary --modelalllits=true`) + `lrat-check-strict` (Zero-Disk FIFO Stream)

| Proof # | Branch / Sub-Cube | Unit Literals | Host | CNF SHA-256 (prefix) | Solve Wall (s) | Conflicts (Rate) | Propagations | LRAT Bytes | LRAT SHA-256 (prefix) | Checker Verdict |
|---:|---|---|---|---|---:|---:|---:|---:|---|---|
| 1 | **`halfleaf_01011`** | *(halfleaf)* | `local-8core-workstation` | `32c13c895e7596c2` | `422.784` | `652,299` (`1,542.9/s`) | `1,101,682,012` | `518,454,195` | `463f9db238f53df0` | **`c VERIFIED` (rc=0)** |
| 2 | **`halfleaf_11100`** | *(halfleaf)* | `local-8core-workstation` | `9bc8d3f68a4c296e` | `1,221.684` | `1,842,944` (`1,508.5/s`) | `3,129,522,281` | `1,508,288,041` | `9da2733bd95ec67c` | **`c VERIFIED` (rc=0)** |
| 3 | **`halfleaf_01110`** | *(halfleaf)* | `local-8core-workstation` | `9aca2539abf6bb20` | `2,650.707` | `3,945,343` (`1,488.4/s`) | `6,155,046,838` | `2,894,493,948` | `6d7eb7b6054ca879` | **`c VERIFIED` (rc=0)** |
| 4 | **`01101_c00`** | `122,-425` | `secondary-workstation` | `378716aa9fcecf73` | `1,687.968` | `2,168,341` (`1,284.6/s`) | `3,407,321,233` | `1,700,895,412` | `e107254d621c850a` | **`c VERIFIED` (rc=0)** |
| 5 | **`01101_c01`** | `122,425,-426` | `secondary-workstation` | `483a1c2cda5b4973` | `1,670.507` | `1,901,165` (`1,138.1/s`) | `3,370,333,824` | `1,563,942,072` | `4b1bf544d40dbd0c` | **`c VERIFIED` (rc=0)** |
| 6 | **`01101_c02`** | `122,425,426,-427` | `secondary-workstation` | `9de96c01c25c0c64` | `2,475.168` | `3,127,148` (`1,263.4/s`) | `5,155,169,082` | `2,540,778,765` | `d4c06b0f968a34bf` | **`c VERIFIED` (rc=0)** |
| 7 | **`01101_c03`** | `122,425,426,427,-428` | `secondary-workstation` | `28d82ae82630ed6e` | `1,953.005` | `2,389,926` (`1,223.7/s`) | `4,093,047,077` | `1,892,964,345` | `e95cf67c9e384003` | **`c VERIFIED` (rc=0)** |
| 8 | **`01101_c04`** | `122,425,426,427,428` | `secondary-workstation` | `d65eb1ea426dd513` | `1,610.775` | `1,729,797` (`1,073.9/s`) | `3,292,095,685` | `1,459,073,466` | `616a48b8e27c9c47` | **`c VERIFIED` (rc=0)** |
| 9 | **`01101_c10`** | `-122,-425` | `local-8core-workstation` | `ffd0362bb9fbea5a` | `2,954.274` | `5,133,629` (`1,737.7/s`) | `7,058,272,541` | `3,594,913,451` | `5356d69df57fc4b0` | **`c VERIFIED` (rc=0)** |
| 10 | **`01101_c11`** | `-122,425,-426` | `local-8core-workstation` | `37d301f7d6575989` | `2,618.708` | `4,279,440` (`1,634.2/s`) | `6,021,489,827` | `3,134,369,167` | `ad892bd0da1e7a29` | **`c VERIFIED` (rc=0)** |
| 11 | **`01101_c12`** | `-122,425,426,-427` | `local-8core-workstation` | `519dd1b6b9ac3b01` | `2,063.704` | `4,729,283` (`2,291.6/s`) | `6,763,410,267` | `3,397,618,725` | `7b45dc13221116f9` | **`c VERIFIED` (rc=0)** |
| 12 | **`01101_c13`** | `-122,425,426,427,-428` | `secondary-workstation` | `ec511af8cf04c57e` | `1,922.630` | `2,670,795` (`1,389.1/s`) | `3,767,798,450` | `1,870,988,545` | `5457ba2e4cbd77e3` | **`c VERIFIED` (rc=0)** |
| 13 | **`01101_c14`** | `-122,425,426,427,428` | `local-8core-workstation` | `d7b1f6fbfcb5cb13` | `1,925.068` | `3,269,649` (`1,698.5/s`) | `4,740,925,601` | `2,238,123,673` | `ac0a86073fcc90cc` | **`c VERIFIED` (rc=0)** |
| **SUM** | **All 13 Closure Proofs** | **100% of open `140/10`** | **8C** | — | **`25,176.982s` (`6.99` core-h)** | **`37,839,759`** | **`58,056,114,718`** | **`28,314,903,805` (`28.315 GB`)** | — | **13/13 `c VERIFIED` (rc=0)** |

*Every single FIFO stream had `check_drain_s = 0.0s`, `tee_rc = 0`, and `broken_pipe = false`. Total process CPU time across all 13 closure proofs: `24,448.670s` (`6.79 CPU-hours`).*

### 3C. `JordanSolver v62` (`CleanRoomCertSAT`, `src/certsat.jl`) Certification & Side-by-Side Benchmark

Run cleanly on 2 idle physical cores of `local-8core-workstation` (`julia -t2`, completely segregated from CaDiCaL runs):

| Instance | Engine & Config | Solve / Check (s) | Conflicts / Props | LRAT Proof Size & SHA-256 (prefix) | Status |
|---|---|---:|---:|---|---|
| **`140_10_1x12p00000`** (`cnf=e850c04fc3996040`, exact `srg85-split-4` match) | `JordanSolver v62` `CleanRoomCertSAT` (`certsat-1`, `depth=0, 1T`) | **`1.038s` / `0.980s`** (`wall=10.273s` incl. Julia startup) | `0` conf / `1,486` props (`9,873` proof lemmas) | `339,227 B` (`d7942b172b199ebd`) | **`c VERIFIED` (rc=0) — `UNSAT_VERIFIED` (Tier 2)** |
| `halfleaf_01011` (`32c13c895e7596c2`) | `JordanSolver v62` `CleanRoomCertSAT` (`depth=2, 2T, 60s cap`) | `60.407s` (`wall=70.617s`) | `19,975` conf / `119,103,569` props (2/3 lookahead leaves refuted; 1 open) | — | `UNKNOWN` (`RESOURCE_LIMITED_INCONCLUSIVE`) |

---

## 4. Artifact Index

- Master Machine-Readable Closure Receipt: [closure_receipt.json](outputs/wave9_20261212/srg85_140_10_closure/closure_receipt.json)
- Negated-Disjunction Tautology CNF: [partition_01101_tautology_neg.cnf](outputs/wave9_20261212/srg85_140_10_closure/partition_01101_tautology_neg.cnf)
- Tautology Audit Summary: [tautology_audit.json](outputs/wave9_20261212/srg85_140_10_closure/tautology_audit.json)
- Raw `local-8core-workstation` Receipts: `outputs/wave9_20261212/srg85_140_10_closure/raw_workstation1/`
- Raw `secondary-workstation` Receipts: `outputs/wave9_20261212/srg85_140_10_closure/raw_workstation2/`
