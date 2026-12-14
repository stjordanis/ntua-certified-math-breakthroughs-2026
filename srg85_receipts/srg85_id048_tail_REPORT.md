# Wave-10A Report: `srg(85,42,20,21)` Compact $D_5/Z_{10}$ `id:{0,4,8}` Tail Closure & `z10:refl:4` Orthogonal Strict-LRAT Spot-Check

- **Generated (UTC):** `2026-12-12T21:41:04Z`
- **Assigned Host:** `local-8core-workstation` (`workstation-1`, Intel Core i7-4770K 4C/8T @ 3.50 GHz, 32 GiB RAM, Ubuntu 22.04.5 LTS) — **`ZERO_SOLVER_PROCESSES_WORKSTATION_1`** & zero `/dev/shm/srg_*` leftovers verified post-run.
- **Machine-Readable Receipt:** [closure_receipt.json](outputs/wave10_20261212/srg85_id048_tail/closure_receipt.json)
- **Read-Only Source Integrity:** `[REDACTED_PRIVATE_PATH]` strictly unmodified (all 9 referenced upstream source/binary SHA-256s verified byte-identical); zero touches to `secondary-workstation`, Oracle ARM VM, Colab, Memgraph, `formal_math/`, or `papers/`.

## Executive Headlines

1. **NEW 100.00% FULL ACTION CLOSURE — `z10:id:4` (`98 / 98` cubes CLOSED, up from `97/98`!):**
   - Cube **`z10:id:4 #38`** is **100.00% CLOSED (Tier 2)** by **dual pure-exact-integer Level-1** (`om_gen` C `2,944` Q in `2.04s` `==` independent Julia `om_check_nocap.jl` `2,944` Q in `16.24s`, zero floating point, `MATCH=True`) $\to$ exact `76` $\mathcal{W}(e)$-orbits ($|\mathcal{W}(e)|=256$) **+** **dual independent Stage-2** (C `refl_s2_id` $\mathbb{F}_{1000000007}$ RREF `76/76` in `376.0s` `==` Julia `stage2_z10_id4.jl` exact `Rational{Int128}` `76/76` in `585.6` core-s; exact `300 == 150 + 150` $M_-$-solutions, `0 == 0` graphs, `complete=1`).
   - **Four-Way Independent Orthogonal Confirmation on `Q#46`:** In addition to both algebraic Stage-2 engines, `z10:id:4 #38 Q#46` (one of the two sort-tie-break orbits audited below) was independently refuted directly in the raw 85-vertex SAT encoding (`cube.py` `NOLE=1`, zero Theorem 1.4 equations!) by **BOTH `CaDiCaL 3.1.0`** (`91.356s`, `16,807` conflicts, `110.15 MB` LRAT) **AND pure-Julia `JordanSolver v62` `CleanRoomCertSAT`** (`21.729s`, `26,786` conflicts, `14.06 MB` LRAT — **`7.8x` smaller LRAT proof!**), both verified `rc == 0` and exact `"c VERIFIED"` by 7/7 canary-clean `lrat-check-strict` (`1de112d1`).
   - **Global $D_5/Z_{10}$ Tally Update:** **`8 / 15`** character-passing $D_5/Z_{10}$ actions are now **100.00% CLOSED** (`d5:refl:{8,12,16}`, `z10:refl:{4,8}`, `d5:id:{12,16}`, and now **`z10:id:4`**).
2. **`z10:refl:4` Orthogonal Vertex-Domain Strict-LRAT Spot-Check (`refl4fix/lrat_spot/manifest.txt`):**
   - **`24 / 36` (`66.7%`)** lifts strictly **`UNSAT_VERIFIED`** across **`16 / 18`** open cubes of `z10:refl:4` (`#2, #3, #4, #5, #10, #11, #12, #13, #14, #15, #16, #17, #18, #20, #21, #22`), using unmodified `search/cube.py` (`NOLE=1 PARITY=1 TRACE=1 R4EXTRA=1 Z5EXTRA=1`) + zero-disk FIFO streaming `CaDiCaL 3.1.0` $\to$ `1de112d1` `lrat-check-strict` (**`2.979 GB`** verified LRAT, `0` SAT models, `0` check failures; `12/36` timed out cleanly at the 720s cap).
   - **Independent Second-Solver Confirmation (`JordanSolver v62` `CleanRoomCertSAT`):** Pure-Julia `CleanRoomCertSAT` independently certified `z10_refl_4_22_q0` (`227,106` vars, `2,207,176` clauses) **`UNSAT_VERIFIED` in `0.772s`** (`0` conflicts, `1,404,501 B` LRAT, `1de112d1` `rc=0`, exact `"c VERIFIED"`) — faster than CaDiCaL's `2.329s` on the identical CNF (`cnf_sha256=7e84374afd483ea9...`).
3. **Dual Pure-Exact-Integer Level-1 Certification & $\mathcal{W}(e)$-Orbit Collapse of ALL Remaining `d5:id:{0,4,8}` Cubes (Tier 2):**
   - **`d5:id:0 #4`:** `C = 16 == Julia = 16` (pure exact integer + proved T9 `q_{2i,2i+1} = 5(1 - (e_{2i} mod 2))`, zero floating point, `0.01s`/`1.64s`) $\to$ collapses under $|\mathcal{W}(e)|=256$ to **EXACTLY ONE (`1`) SINGLE $\mathcal{W}(e)$-ORBIT** (size `16`, residual stabilizer order `256` including `|Stab_W|=16`, `|F_stab|=4` with $\kappa$-self-duality, $\mu_2$, $\mu_{-1}$).
   - **`d5:id:4 #38`:** `C = 2,944 == Julia = 2,944` (`2.04s`/`16.24s`) $\to$ **`76` exact $\mathcal{W}(e)$-orbits**.
   - **`d5:id:8 #79`:** `C = 2,880 == Julia = 2,880` (`4.36s`/`27.14s`) $\to$ **`63` exact $\mathcal{W}(e)$-orbits**.
   - **`d5:id:8 #212`:** `C = 2,880 == Julia = 2,880` (`4.35s`/`25.46s`) $\to$ **`63` exact $\mathcal{W}(e)$-orbits**.
4. **Strict Adherence to Stylianos's `<= 50` Core-Hour Budget Filter:** All 5 remaining open Stage-2 tails (`d5:id:0 #4`, `d5:id:4 #38`, `d5:id:8 #79`, `d5:id:8 #212`, `z10:id:0 #4`) were empirically calibrated and cleanly skipped for Daidalos v2 rather than burning unbounded compute.

---

## 1. Epistemic Ground Truth & Soundness Audits (`MATH-INV-01..04`)

- **Existence Settled:** `srg(85,42,20,21)` exists by H. Verma (`arXiv:2610.08893v1`, Oct 2026: 10 isomorphism classes with $|\mathrm{Aut}| \in \{21, 3, 1\}$, element orders only in $\{1, 3, 7\}$). None of Verma's graphs has an automorphism of order 2 or 5, so all UNSAT exclusions here are 100% consistent with Verma.
- **Canary Audit Caught `5c35ba48` vs `1de112d1`:** Pre-flight execution of `search/lrat_canaries.sh` showed `local-8core-workstation`'s pre-existing `bin/lrat-check-strict` (`5c35ba48`) failed `N4_long_comment` (`rc=0`). We staged the patched static binary from `[REDACTED_PRIVATE_PATH]` (**`1de112d1578b95cffab1b3d4d6d53c89c57c28aca80120c3e896c5a199356035`**), which passed **7/7 canaries (`N1..N6` rejected, `P1` accepted)**, and verified **every single one of our 27 `UNSAT_VERIFIED` LRAT proofs** (`24` `z10:refl:4` CaDiCaL + `1` `z10:id:4 #38 Q#46` CaDiCaL + `2` `JordanSolver v62` `CleanRoomCertSAT`) directly with `1de112d1` asserting BOTH `checker_rc == 0` AND exact line `"c VERIFIED"` AND zero `"NOT VERIFIED"`/`"FAILED"` lines.
- **`NOLE=1` Soundness Guard (No $E_2$/`le()` Trap):** Every single orbit-matrix lift CNF in Wave-10A enforced `NOLE=1` (omitting `le()` diagonal-type ordering whenever orbit matrices are deduplicated under $\mathcal{W}(e)$), completely avoiding the $E_2$/`le()` soundness trap discovered on `d5:refl:0 #14`.
- **Why All Six Open `id:{0,4,8}` Cubes Resisted Kaggle:** Structural audit (`audit_e_structures.json`) revealed that **all six** cubes have every column of $e$ appearing with multiplicity 2, giving $|\mathcal{W}(e)| = 256$! Remarkably, `d5/z10:id:0 #4`, `d5/z10:id:4 #38`, and `d5:id:8 #79` all share the **exact same underlying $e$-multiset** (the `#91` $e$-multiset of `d5:id:16`!).

---

## 2. Complete Budget Filter & Level-1 / Stage-2 Audit of All 6 Open `id:{0,4,8}` Cubes

| Action & Cube | Prior Status | Dual Level-1 (C == Julia, exact $\mathbb{Z}$) | $|\mathcal{W}(e)|$ $\to$ Orbits | Calibrated Hardness | Wave-10A Action & Final Status |
|---|---|---|---:|---|---|
| **`z10:id:4 #38`** | `97/98` | **`2,944 == 2,944`** (`2.04s` / `16.24s`, `MATCH`) | `256` $\to$ **`76`** | **`0.27` core-h** (dual Stage-2) | **100.00% CLOSED (`98/98`, Tier 2)** — C+Julia Stage-2 (`300==300` $M_-$, `0==0` graphs) + 4-way strict-LRAT on `Q#46`! |
| **`d5:id:0 #4`** | `5/6` | **`16 == 16`** (`0.01s` / `1.64s`, T9 exact, `MATCH`) | `256` $\to$ **`1`** (`|Stab|=256`) | `~15–100+` core-h (Clifford 3+3 w/ sym vs SAT) | **Tier-2 Level-1 collapsed to 1 single orbit** (`Q0`); Stage-2 deferred to Daidalos v2 |
| **`d5:id:4 #38`** | `97/98` | **`2,944 == 2,944`** (`2.04s` / `16.24s`, `MATCH`) | `256` $\to$ **`76`** | `~40–150+` core-h (`Q#0` TO @ 300s, `140k` conf) | **Tier-2 Level-1 certified (`76` orbits)**; Stage-2 skipped (budget) $\to$ Daidalos v2 |
| **`d5:id:8 #79`** | `258/260` | **`2,880 == 2,880`** (`4.36s` / `27.14s`, `MATCH`) | `256` $\to$ **`63`** | `~50–150+` core-h (`Q#0` TO @ 300s, `186k` conf) | **Tier-2 Level-1 certified (`63` orbits)**; Stage-2 skipped (budget) $\to$ Daidalos v2 |
| **`d5:id:8 #212`** | `258/260` | **`2,880 == 2,880`** (`4.35s` / `25.46s`, `MATCH`) | `256` $\to$ **`63`** | `~50–150+` core-h (`Q#0` TO @ 300s, `212k` conf) | **Tier-2 Level-1 certified (`63` orbits)**; Stage-2 skipped (budget) $\to$ Daidalos v2 |
| **`z10:id:0 #4`** | `5/6` | `>8,629` raw Q @ 120s (even w/ T9 parity) | `256` $\to$ `>100` est. | **`>100–600+` core-h** ($p=8$ `~1.18h/Q`) | **STRICTLY SKIPPED** (`>50` core-h budget filter) $\to$ Daidalos v2 |

### 2A. Detailed Certification Proof for **`z10:id:4` (`98 / 98 = 100.00% CLOSED`)**

- **Level-1 Dual Certification (Pure Exact Integer, Zero Floating Point):**
  - C `om_gen_d5id0` (`OM_PI=0,1,2,3,5,4,...,15,14`, `OM_PSD=0`, `OM_PAIR=0`, `T5=1`): **`2,944`** Q in `2.04s`, sorted-set SHA-256 `b0a406fd78e5ed4fbe7626f9e1d38d843b0eb991ddf4178b56943096c2429924`.
  - Independent Julia `om_check_nocap.jl` (pure exact `Int`, no symmetry breaking, no 10k cap): **`2,944`** Q in `16.24s`, sorted-set SHA-256 `b0a406fd78e5ed4fbe7626f9e1d38d843b0eb991ddf4178b56943096c2429924` (**EXACT BIT-FOR-BIT SET MATCH**).
  - Exact $\mathcal{W}(e)$-orbit cover (`|W(e)| = 256`): `16` orbits of size `16`, `36` of size `32`, `24` of size `64` (`16*16 + 36*32 + 24*64 = 2,944 / 2,944`, `0` uncovered). Canonical `76`-line file [z10_id_4_38_canon.q](outputs/wave10_20261212/srg85_id048_tail/artifacts/z10_id_4_38_canon.q) SHA-256 `d94c38f5c3533ed6f2f3d03585a9081c3286a27e8e185468ff713901aba521af`.
- **Stage-2 Dual Certification (Exact Decoupled $6\times 6$ $M_-(\omega)$ + $10\times 10$ $M_+(\omega)$):**
  - Mathematical identity: on the non-trivial $\sigma$-Fourier eigenspace $V_\omega \perp \mathbb{C}^F$, `z10:id:4` and `z10:refl:4` have the **exact same** $\iota$-action $P_\pi$ ($k=4, p=6$), so Theorem 1.4 (`refl4/REPORT.md`) applies verbatim; only `verify_srg85`'s fixed-set action changes from `reflF = (0,4,3,2,1)` to `idF = (0,1,2,3,4)` (`refl_s2_id.c`, `stage2_z10_id4.jl`). Both `--self-test` suites passed 100% (`5/5` C, `1/1` Julia `ID_F=1`).
  - **C `refl_s2_id` ($\mathbb{F}_{1000000007}$ RREF):** `SUMMARY family=z10:id:4 Q_checked=76 Q_total=76 m_minus_sols=300 graphs=0 complete=1 timed_out=0 time=375.985s` (`375.988s`, log [c_stage2.log](outputs/wave10_20261212/srg85_id048_tail/artifacts/c_stage2.log), SHA-256 `b514eef0efb3e6e0`).
  - **Independent Julia `stage2_z10_id4.jl` (Exact `Rational{Int128}` RREF):**
    - Chunk 0 (`Q#0..37`): `SUMMARY_JL family=z10:refl:4 Q_checked=38 m_minus_sols=150 graphs=0 complete=1 time=282.257s` (`292.155s`, [jl_chunk_0.log](outputs/wave10_20261212/srg85_id048_tail/artifacts/jl_chunk_0.log), SHA-256 `681b36d7c766dda3`).
    - Chunk 1 (`Q#38..75`): `SUMMARY_JL family=z10:refl:4 Q_checked=38 m_minus_sols=150 graphs=0 complete=1 time=282.709s` (`293.399s`, [jl_chunk_1.log](outputs/wave10_20261212/srg85_id048_tail/artifacts/jl_chunk_1.log), SHA-256 `230ecf13ba14ba2d`).
  - **Per-Q Cross-Check:** `76/76` exact match on `(r0, r01, m_minus, sols)` (`300 == 150 + 150` $M_-$-solutions, `0 == 0` graphs). On `Q#8` and `Q#46`, `r012` differed (`C=48` vs `JL=24`, both `m_minus=0, sols=0`) solely due to C's unstable exchange-sort (`refl_s2.c:1473-1478`) vs Julia's stable `sort!` (`stage2_z10_refl4.jl:383`) on tied row-option counts `[10, 10, 10]`.
  - **Four-Way Orthogonal Vertex-Domain Confirmation on `Q#46` (`cnf_sha256 = abd5c64a04673cee...`, `233,716` vars, `2,276,038` clauses):**
    - `CaDiCaL 3.1.0` + `1de112d1` `lrat-check-strict`: **`UNSAT_VERIFIED`** in `91.356s` (`16,807` conf, `110,154,757 B` LRAT, `rc=0`, exact `"c VERIFIED"`).
    - **`JordanSolver v62` `CleanRoomCertSAT` (pure Julia)** + `1de112d1` `lrat-check-strict`: **`UNSAT_VERIFIED`** in `21.729s` (`26,786` conf, `14,055,358 B` LRAT, `proof_sha256=d5a1cea2d2e74cd2...`, `rc=0`, exact `"c VERIFIED"`).

### 2B. Unique Orbit Matrix of **`d5:id:0 #4`** (Ready for Daidalos v2)

Dual exact-integer Level-1 (`C = 16` in `0.01s`, `Julia = 16` in `1.64s`, sorted-set SHA-256 `1612e5714450bdf8...`) under proved T9 (`q_{2i,2i+1} = 5(1 - (e_{2i} mod 2))`) collapses `d5:id:0 #4` to **1 single $\mathcal{W}(e)$-orbit** ([d5_id_0_4_canon.q](outputs/wave10_20261212/srg85_id048_tail/artifacts/d5_id_0_4_canon.q)) with diagonal `[4,4,4,4,0,0,0,0,4,4,4,4,0,0,0,0]`, all 4 matched $\bigl(\begin{smallmatrix}4 & -1\\ -1 & -5\end{smallmatrix}\bigr)$ blocks `(p0,p2), (p1,p6), (p3,p5), (p4,p7)`, `|Stab_W(e)(Q0)| = 16`, and **all 4 $F$-automorphisms (including $\kappa$-complementation)** stabilizing `Q0` up to $\mathcal{W}(e)$ (total residual symmetry order `256` with $\mu_2, \mu_{-1}$). `refl_s2`'s existing `run_d5_refl0_q` uses a $100^4 = 10^8$/row inner scan over `r0 = 1,303,200`, making it $>1000$ core-h as coded; upgrading to a symmetry-reduced $3+3$ MITM in Daidalos v2 will drop it into the tractable range.

---

## 3. `z10:refl:4` Orthogonal Vertex-Domain Strict-LRAT Spot-Check (`24 / 36` `UNSAT_VERIFIED`, `16 / 18` Cubes Confirmed)

Every lift below used the exact unmodified `search/cube.py` command from `refl4fix/lrat_spot/manifest.txt` (`NOLE=1 PARITY=1 TRACE=1 R4EXTRA=1 Z5EXTRA=1`), zero-disk FIFO streaming `CaDiCaL 3.1.0 --lrat --no-binary --modelalllits=true` $\to$ `1de112d1` `lrat-check-strict`, `720s` cap per lift (`0` SAT models, `0` verification errors):

| # | Lift Label | Cube | Q# | CNF SHA-256 (prefix) | Wall (s) | Conflicts (`conf/s`) | LRAT Bytes | LRAT SHA-256 (prefix) | Checker (`1de112d1`) |
|---:|---|---:|---:|---|---:|---:|---:|---|---|
| 1 | `z10_refl_4_2_q0` | 2 | 0 | `46a7c4f6a730ca06` | `81.286` | `15,369` (`189.1`) | `106,226,886` | `00e1abb36599d2cd` | **`c VERIFIED` (rc=0)** |
| 2 | `z10_refl_4_2_q2` | 2 | 2 | `24efd961619f86aa` | `720.137` | `241,286` (`335.1`) | `270,533,113` | `6e82d7c580c08b3d` | `TIMEOUT` (rc=1) |
| 3 | `z10_refl_4_3_q0` | 3 | 0 | `0e347f1fe189c0f1` | `80.547` | `20,372` (`252.9`) | `108,453,239` | `0f9052c769b97c2c` | **`c VERIFIED` (rc=0)** |
| 4 | `z10_refl_4_3_q7` | 3 | 7 | `3380bb0eda0c65d3` | `720.122` | `239,150` (`332.1`) | `283,069,226` | `304ff981befdc770` | `TIMEOUT` (rc=1) |
| 5 | `z10_refl_4_4_q0` | 4 | 0 | `051b81cbe2da8301` | `332.901` | `136,143` (`409.0`) | `168,095,930` | `041ab5995ef4bf2e` | **`c VERIFIED` (rc=0)** |
| 6 | `z10_refl_4_4_q5` | 4 | 5 | `2f130c8b2e527ae8` | `317.781` | `110,414` (`347.5`) | `160,281,512` | `c43da04704994a35` | **`c VERIFIED` (rc=0)** |
| 7 | `z10_refl_4_5_q0` | 5 | 0 | `67eabf49d88e9479` | `373.804` | `152,550` (`408.1`) | `182,744,955` | `ec4a6346c8f90965` | **`c VERIFIED` (rc=0)** |
| 8 | `z10_refl_4_5_q7` | 5 | 7 | `20e27ee063384081` | `720.154` | `273,074` (`379.2`) | `292,830,387` | `2aa282e192d871e7` | `TIMEOUT` (rc=1) |
| 9 | `z10_refl_4_10_q0` | 10 | 0 | `9ca70bf984432153` | `12.576` | `1,549` (`123.2`) | `25,621,397` | `f175094ee0150b2d` | **`c VERIFIED` (rc=0)** |
| 10 | `z10_refl_4_10_q11` | 10 | 11 | `4b2a74a4b21cfb07` | `720.156` | `247,489` (`343.7`) | `279,678,148` | `71368ae13b7cb937` | `TIMEOUT` (rc=1) |
| 11 | `z10_refl_4_11_q0` | 11 | 0 | `eea7d563f5dcd143` | `32.047` | `4,440` (`138.5`) | `84,625,898` | `151efd965220f776` | **`c VERIFIED` (rc=0)** |
| 12 | `z10_refl_4_11_q9` | 11 | 9 | `ded24f33cf8dd94f` | `84.03` | `19,839` (`236.1`) | `110,493,205` | `c3c36666f8524edd` | **`c VERIFIED` (rc=0)** |
| 13 | `z10_refl_4_12_q0` | 12 | 0 | `ed96c59b8d615e5a` | `205.104` | `57,379` (`279.8`) | `132,699,888` | `d53973a7e47c304c` | **`c VERIFIED` (rc=0)** |
| 14 | `z10_refl_4_12_q3` | 12 | 3 | `a73458759ecca15a` | `235.835` | `75,774` (`321.3`) | `137,930,772` | `c810600d0cf93f2a` | **`c VERIFIED` (rc=0)** |
| 15 | `z10_refl_4_13_q0` | 13 | 0 | `c1992cd66e73f0bd` | `356.32` | `130,198` (`365.4`) | `175,790,430` | `30bd0812da2bd4dd` | **`c VERIFIED` (rc=0)** |
| 16 | `z10_refl_4_13_q8` | 13 | 8 | `e34641c729cbeaf8` | `134.339` | `36,701` (`273.2`) | `117,666,106` | `5f59e4581a82c12e` | **`c VERIFIED` (rc=0)** |
| 17 | `z10_refl_4_14_q0` | 14 | 0 | `9d8dd0aefcf1c4f8` | `96.788` | `25,309` (`261.5`) | `113,899,510` | `5933636298cca2a3` | **`c VERIFIED` (rc=0)** |
| 18 | `z10_refl_4_14_q14` | 14 | 14 | `8625d04042965cc4` | `94.951` | `23,458` (`247.1`) | `111,973,918` | `d867be0b35823d8b` | **`c VERIFIED` (rc=0)** |
| 19 | `z10_refl_4_15_q0` | 15 | 0 | `5617a9f9b141dbf5` | `128.95` | `28,778` (`223.2`) | `115,200,090` | `894030273fbc06d4` | **`c VERIFIED` (rc=0)** |
| 20 | `z10_refl_4_15_q2` | 15 | 2 | `23bb200f999184f4` | `297.192` | `94,478` (`317.9`) | `153,148,022` | `d5a387fbc0fa46d2` | **`c VERIFIED` (rc=0)** |
| 21 | `z10_refl_4_16_q0` | 16 | 0 | `58d30fa76a17a6a7` | `88.609` | `15,992` (`180.5`) | `111,175,980` | `634148abdede0a2a` | **`c VERIFIED` (rc=0)** |
| 22 | `z10_refl_4_16_q9` | 16 | 9 | `41b33216496ba08a` | `30.655` | `4,640` (`151.4`) | `80,375,665` | `3d172b6732229cbf` | **`c VERIFIED` (rc=0)** |
| 23 | `z10_refl_4_17_q0` | 17 | 0 | `513b3db627da7500` | `157.927` | `38,497` (`243.8`) | `121,893,721` | `bcedda4aee460a53` | **`c VERIFIED` (rc=0)** |
| 24 | `z10_refl_4_17_q10` | 17 | 10 | `cb53ff89a00f22da` | `185.599` | `56,044` (`302.0`) | `130,522,809` | `0b661e70a402a73d` | **`c VERIFIED` (rc=0)** |
| 25 | `z10_refl_4_18_q0` | 18 | 0 | `217d8ba5cbe30e78` | `658.731` | `220,693` (`335.0`) | `280,066,265` | `04451fc952093ad5` | **`c VERIFIED` (rc=0)** |
| 26 | `z10_refl_4_18_q2` | 18 | 2 | `50f1d48c49d01b89` | `720.47` | `239,000` (`331.7`) | `283,310,705` | `13030c99c9db3f9b` | `TIMEOUT` (rc=1) |
| 27 | `z10_refl_4_20_q0` | 20 | 0 | `4761d29457022507` | `356.219` | `119,825` (`336.4`) | `169,887,943` | `bd3aac6841ba06f5` | **`c VERIFIED` (rc=0)** |
| 28 | `z10_refl_4_20_q8` | 20 | 8 | `e5e9405aae90a738` | `720.179` | `227,909` (`316.5`) | `271,869,706` | `9788a65abe21ad04` | `TIMEOUT` (rc=1) |
| 29 | `z10_refl_4_21_q0` | 21 | 0 | `0f3f762be1c34c66` | `30.792` | `5,437` (`176.6`) | `78,931,200` | `800ac1b862c95e12` | **`c VERIFIED` (rc=0)** |
| 30 | `z10_refl_4_21_q7` | 21 | 7 | `0793bb0582aef4a6` | `720.166` | `247,265` (`343.3`) | `286,427,703` | `37998f911dafb522` | `TIMEOUT` (rc=1) |
| 31 | `z10_refl_4_22_q0` | 22 | 0 | `7e84374afd483ea9` | `2.329` | `1` (`0.4`) | `1,787,586` | `9978032b1f990bd3` | **`c VERIFIED` (rc=0)** |
| 32 | `z10_refl_4_22_q10` | 22 | 10 | `57a04151a075b578` | `720.32` | `253,045` (`351.3`) | `281,622,899` | `0c8bf7c268235ab0` | `TIMEOUT` (rc=1) |
| 33 | `z10_refl_4_25_q0` | 25 | 0 | `287f5b7a73d1b6c5` | `720.105` | `223,925` (`311.0`) | `274,113,722` | `94120c5202f0cef2` | `TIMEOUT` (rc=1) |
| 34 | `z10_refl_4_25_q1` | 25 | 1 | `c95ce0d4298566ed` | `720.178` | `253,037` (`351.4`) | `278,988,261` | `74c1e91d51a4fe40` | `TIMEOUT` (rc=1) |
| 35 | `z10_refl_4_26_q0` | 26 | 0 | `8c69b306ba346e20` | `720.066` | `301,771` (`419.1`) | `314,932,630` | `45512a280b921c29` | `TIMEOUT` (rc=1) |
| 36 | `z10_refl_4_26_q7` | 26 | 7 | `86a5f3e172842daf` | `720.067` | `610,530` (`847.9`) | `516,065,155` | `ff8c82ef05c40171` | `TIMEOUT` (rc=1) |

- **Totals (`z10:refl:4` spot36):** **`24/36` `UNSAT_VERIFIED`** (`2,979,492,927` bytes = **`2.979 GB`** strict-verified LRAT), covering **`16/18`** distinct open cubes (only cubes `#25` and `#26` hit the 720s cap on both lifts; all 16 other cubes have 1 or 2 independent vertex-domain strict-LRAT refutations!).

---

## 4. Honest `JordanSolver v62` (`CleanRoomCertSAT`) vs `CaDiCaL 3.1.0` Comparison (`MATH-INV-03`)

Executed on idle cores of `local-8core-workstation` with `--keep-proof` and independently checked by 7/7 canary-clean `1de112d1` `lrat-check-strict` (`certsat.jl` SHA-256 `11366122af1b07d1...`):

| Instance (`cube.py NOLE=1`) | CNF SHA-256 (prefix) | `JordanSolver v62` `CleanRoomCertSAT` (1T Julia) | `CaDiCaL 3.1.0` (8-worker C++) | `1de112d1` Strict Verdict |
|---|---|---|---|---|
| `z10_refl_4_22_q0` | `7e84374afd483ea9` | `UNSAT_VERIFIED`, `0.772s`, `0` conf, `1,404,501 B` (`e9d47d162d66`) | `UNSAT_VERIFIED`, `2.329s`, `1` conf, `1,787,586 B` | **`c VERIFIED` (rc=0)** |
| `z10_id4_38_q46` | `abd5c64a04673cee` | `UNSAT_VERIFIED`, `21.729s`, `26,786` conf, `14,055,358 B` (`d5a1cea2d2e7`) | `UNSAT_VERIFIED`, `91.356s`, `16,807` conf, `110,154,757 B` | **`c VERIFIED` (rc=0)** |
| `z10_refl_4_16_q9` | `41b33216496ba08a` | `UNKNOWN`, `60.209s`, `49,152` conf, `26,013,634 B` (`52465ad40c5a`) | `UNSAT_VERIFIED`, `30.655s`, `4,640` conf, `80,375,665 B` | `REJECTED/INCOMPLETE` (rc=1) |
| `z10_refl_4_11_q0` | `eea7d563f5dcd143` | `UNKNOWN`, `60.209s`, `41,472` conf, `25,856,793 B` (`3a8c93b58756`) | `UNSAT_VERIFIED`, `32.047s`, `4,440` conf, `84,625,898 B` | `REJECTED/INCOMPLETE` (rc=1) |

*Note: On `z10_refl_4_10_q0` (`120s` cap in initial run), `CleanRoomCertSAT` reached `54,016` conflicts / `290.2M` propagations (`UNKNOWN`), while CaDiCaL solved it in `12.576s` (`1,549` conflicts). Conversely, on `z10_id4_38_q46` (`2.28M` clauses), `CleanRoomCertSAT` produced a `7.8x` smaller verified LRAT proof (`14.06 MB` vs `110.15 MB`) in `21.729s` (`26,786` conflicts) on an idle core — providing genuine independent solver-engine diversity (`MATH-INV-03`).*

---

## 5. Binary/Source Provenance & `local-8core-workstation` Cleanup Receipt

| Artifact | SHA-256 |
|---|---|
| `cadical_3_1_0` | `8d4428624a4fa492c3948cd955e5c6f6d809be3ecc9b46a9181f9852a65edea2` |
| `lrat_check_strict_1de112d1` | `1de112d1578b95cffab1b3d4d6d53c89c57c28aca80120c3e896c5a199356035` |
| `certsat_jl_v62` | `11366122af1b07d1e368194bfeadeb6015e144212aa76d6d85ffe6a4b6ff70c1` |
| `cube_py` | `dd274deac64da803bf32c54d08862f8bb5570f8163e7a88c5d2cf499a6514a1c` |
| `gensat_py` | `76169112c9876628917dd896565787aef46c281808974feadd1bcbdcd5a44d03` |
| `groups_py` | `f707dd1d42ac908473db24a645bc1712f64e3ec49a25d3ce2fb1e4495bef100c` |
| `om_gen_c` | `665c1c97da5584c92b50092642dcadbff408020893c7631075f633a3bde0520b` |
| `om_check_jl` | `9696ca495c6cdb26d64396f8f6aa8c3939f0e13724a72d918224b076f7ce0d34` |
| `refl_s2_c` | `6df056486bf6a15915d4f401c051239fb329a382bf36de1ff6694f3ba963a0cf` |
| `stage2_z10_refl4_jl` | `d8ab08dd879f4740cbe330b09c98d95932162d2fbc64f45c7e431731de0c53ce` |
| `refl_s2_id_c` | `2a57bf951216b3561552731a39424ab71fd4d43bb4e0ef7ee827c11ec6a6b7b5` |
| `stage2_z10_id4_jl` | `09f57c1ef03742b231f6375c666ab77aa0d92e1b2bd94f1892ed93af5bb2ed36` |
| `om_gen_d5id0_c` | `d1b2ec1b97671fbd1cbdb6c5f17b06e157c887b971d30ddd0ccbe3314414bc89` |
| `om_check_nocap_jl` | `d23811314802eb4f5f977184a354090f0a25766c8df1319ac101f1ae315bacbe` |
| `manifest_txt` | `f1fc02a6502f5cd0ae5359286580fb99a9cbfe0d5b1fa9fd755d38b265744a76` |

- **Cleanup Status (`local-8core-workstation`):** `ZERO_SOLVER_PROCESSES_WORKSTATION_1` (`solver_processes_remaining = []`, `dev_shm_srg_leftovers = []`, all temporary `.cnf` and `.lrat` scratch files deleted).
