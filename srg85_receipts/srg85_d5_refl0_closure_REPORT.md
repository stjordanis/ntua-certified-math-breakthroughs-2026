# Wave-9 Bonus Campaign Report: `srg(85,42,20,21)` — `d5:refl:0 #14` Bounded 45-Min Strict-LRAT Attack & Soundness Audit

**Generated (UTC):** `2026-12-12T17:35:23Z`  
**Machine-Readable Receipt:** [closure_receipt.json](outputs/wave9_20261212/srg85_d5_refl0_closure/closure_receipt.json)  
**Overall Outcome:** **`RESOURCE_LIMITED_INCONCLUSIVE`** for SAT refutation of the 3 remaining $\mathcal{W}(e)$-orbits within the 45-minute wall-clock cap (`0/3` orbits closed UNSAT, `0` SAT models found across `4.861` core-hours / `14,329,850` conflicts / `38.58B` propagations), **combined with a Tier 2 critical soundness audit** that uncovered and fixed an $E_2$/`le()` symmetry-breaking bug before SAT execution.

---

## 1. Ground-Truth Mathematical Context & Epistemic Classification

* **Existence Status (SETTLED):** The existence of `srg(85,42,20,21)` is **already settled** by H. Verma (`arXiv:2610.08893v1`, Oct 2026), establishing 10 isomorphism classes with $|\mathrm{Aut}| \in \{21, 3, 1\}$ and automorphism element orders restricted to $\{1, 3, 7\}$.
* **Open Mathematical Target:** **Behbahani's automorphism question for prime order $p = 5$ ($f = 5$ fixed points)** — specifically the compact $D_5/Z_{10}$ elimination program toward Conditional Structure Theorem T7.
* **Status of `d5:refl:0`:**
  * `14/15` cubes are closed; only cube **`#14`** remains open.
  * Within `#14`, `668/688` non-T9-parity lifts are strict-LRAT closed — directly re-verified on `secondary-workstation` (`[REDACTED_LOCAL_HOME]`) for the last two non-T9 lifts:
    * `refl0_14_om464`: `s UNSATISFIABLE VERIFIED chkrc=0 solve=1s check=2s cnf=51537b16f0ab562e`
    * `refl0_14_om478`: `s UNSATISFIABLE VERIFIED chkrc=0 solve=1s check=1s cnf=6dad9a1909601f41`
  * The `20` remaining T9-parity survivors collapse under $\mathcal{W}(e) \cong C_2^4$ (order 16) to **exactly 3 orbits** (`om#436`, `om#468`, `om#484`).
* **4-Tier Classification (`MATH-INV-01`):**
  * **Tier 2 (Certified Structural Lemmas & Finite Verifications):**
    1. Independent verification of the exact 3-orbit $\mathcal{W}(e)$-partition covering all `20` T9-parity survivors of `d5:refl:0 #14` (`8 + 4 + 8 = 20`) and confirming all 16 elements of $\mathcal{W}(e)$ centralize $G = \texttt{d5:refl:0}$ in $S_{85}$ while fixing $F$ and $e$.
    2. Discovery of the **$E_2$/`le()` soundness hole** in unmodified `cube_symfix.py` under $\mathcal{W}(e)$ orbit deduplication, fixed in a working copy (`cube_symfix_nole.py`, `NOLE=1`) and verified constructively on **`300/300`** random $G$-invariant graphs across all 20 survivors (`0` failures).
    3. Exhaustive verification (**`256/256`** diagonal vectors) of a sound 4-clause $\mathrm{Stab}_{\mathcal{W}(e)}(Q_{468})$ symmetry breaker (`70/256` survivors, `3.66×` diagonal reduction).
    4. Confirmation of prior `668/688` strict-LRAT non-T9 closures (including `om#464` and `om#478` on `secondary-workstation`).
  * **`RESOURCE_LIMITED_INCONCLUSIVE` (Bounded SAT Refutation):** All 8 bounded CaDiCaL 3.1.0 + streaming `lrat-check-strict` runs hit their time caps (`1900s–2400s`) without deriving the empty clause (`exact_c_verified: false`, `checker_rc: 1`, `"c NOT VERIFIED"` on incomplete streams) and without finding any SAT model. No closure claim is made for `d5:refl:0 #14`.

---

## 2. Critical Soundness Audit: The $E_2$/`le()` Obstruction & Verified Fix

Read-only inspection of [REPORT.md](file:///[REDACTED_PRIVATE_PATH]), [cube_symfix.py](file:///[REDACTED_PRIVATE_PATH]), and [proto_d5_refl_0_14.q](file:///[REDACTED_PRIVATE_PATH]) revealed a critical soundness trap:

1. **Exact 3-Orbit Cover of All 20 T9-Parity Survivors:**
   All 20 survivors `[436, 437, 460, 461, 468, 469, 476, 477, 484, 485, 492, 493, 500, 501, 508, 509, 532, 533, 540, 541]` have diagonal $(2,2,\dots,2)$ ($q_{aa}=2$ everywhere) and $|\mathcal{A}_{\mathrm{swap}}| = 1$. The group $\mathcal{W}(e) \cong C_2^4$ acts by swapping the 4 equal-$e$ pairs `[(0,1), (2,3), (4,5), (6,7)]`, partitioning the 20 survivors into 3 exact orbits:

   | Orbit | Rep | Size | $|\mathrm{Stab}_{\mathcal{W}(e)}|$ | Stabilizer Generator(s) | Members (`om#`) | Sound `NOLE=1` CNF SHA-256 |
   |---:|---|---:|---:|---|---|---|
   | 0 | `om#436` | 8 | 2 | $\beta = (2,3)(6,7)$ | `436, 437, 460, 461, 476, 477, 532, 533` | `a6da4547b42c0c9eb6e290eeb713ad6f20fa9f44a77d687ff0570f2edec3a38b` |
   | 1 | `om#468` | 4 | 4 | $\beta = (2,3)(6,7),\ \gamma = (0,1)(4,5)$ | `468, 469, 540, 541` | `936c085f7ee33a244222c66e4ecd140d460cb5952f9736e5f80040e59789dae4` |
   | 2 | `om#484` | 8 | 2 | $\gamma = (0,1)(4,5)$ | `484, 485, 492, 493, 500, 501, 508, 509` | `db863125e1f6ee2a9d75a07618bd6b7581e6590ccdcd644ef5e2fba696b56b4b` |

2. **The $E_2$/`le()` Hole Caught Before Launch:**
   Unmodified `cube_symfix.py` enforces lexicographic pair ordering `le(0,2), le(4,6), le(8,10), le(12,14)` on the **exact 4 equal-$e$ pairs swapped by $\mathcal{W}(e)$**. Dropping the 17 non-representative orbit matrices via $\mathcal{W}(e)$ while retaining `le()` is **UNSOUND** (exact analogue of the $E_2$ obstruction in `cube140/REPORT.md §B.2`): a valid graph on a dropped matrix can map under $\mathcal{W}(e)$ to a representative matrix whose diagonal violates `le()`.
3. **Sound Working-Copy Fix (`NOLE=1`):**
   Leaving `[REDACTED_PRIVATE_PATH]` 100% untouched, we created a staged working copy `cube_symfix_nole.py` (SHA-256 `7558f348b60ddc9e2ce163f6f682dfe4e6c23590c3bf6456ad114314bd0c2384`) adding a `NOLE=1` mode that omits `le()` and upgrades Layer 1 from a `le()`-guarded clause to the unconditional unit clause `-d1[0]` (`-47`).
   * **Constructive Verification:** `300/300` randomized $G$-invariant test graphs across all 20 survivors mapped via verified $N_{S_{85}}(G)$ elements to `{om#436, om#468, om#484}` satisfying `NOLE=1` + Layer 1 (`-d1[0]`) + Layer 3 (`d5_k0_double`) + Layer 4 (`hat_mu_{-1}`).
4. **Exhaustively Verified $\mathrm{Stab}_{\mathcal{W}(e)}(Q_{468})$ 4-Clause Symmetry Breaker:**
   For `om#468` (stabilizer order 4, generated by $\beta = (2,3)(6,7)$ and $\gamma = (0,1)(4,5)$), we derived and exhaustively verified over all **`256/256`** diagonal vectors a sound 4-clause breaker (`-191 248 0`, `-191 -359 376 0`, `248 -359 376 0`, `124 -295 332 0`), cutting diagonal assignments to `70/256` (`3.66×` reduction) with `0` orbits dropped (`cnf_sha256`: `3c675b4f5848e2e1b89b95feb8af89ed9a30f1e857c4d93f5d46ad777b5bd0bd`).

---

## 3. Integrity & Provenance Hashes

| Artifact | Host / Scope | SHA-256 |
|---|---|---|
| `cube_symfix.py` (read-only source, unmodified) | `[REDACTED_PRIVATE_PATH]` | `479885a7c5ecc7920d5278bb236653de1de5927ca58c9bd1ce5f574d77cfff8e` |
| `cube_symfix_nole.py` (working copy, `NOLE=1`) | Staged workspace | `7558f348b60ddc9e2ce163f6f682dfe4e6c23590c3bf6456ad114314bd0c2384` |
| `gensat.py` (read-only source, unmodified) | `[REDACTED_PRIVATE_PATH]` | `76169112c9876628917dd896565787aef46c281808974feadd1bcbdcd5a44d03` |
| `groups.py` (read-only source, unmodified) | `[REDACTED_PRIVATE_PATH]` | `f707dd1d42ac908473db24a645bc1712f64e3ec49a25d3ce2fb1e4495bef100c` |
| `d5_refl_0_14.txt` (read-only source, unmodified) | `[REDACTED_PRIVATE_PATH]` | `7225ed2862a9003c06876aac1544a026ef0391d4b14c5cc6ba40ba0cc511297c` |
| `CaDiCaL 3.1.0` static binary | `local-8core-workstation` & `secondary-workstation` | `8d4428624a4fa492c3948cd955e5c6f6d809be3ecc9b46a9181f9852a65edea2` |
| `lrat-check-strict` binary | `local-8core-workstation` (`workstation-1`) | `5c35ba481a5e81c6cac4116784562c85481de38e711baee261722df1c0873bfa` |
| `lrat-check-strict` binary | `secondary-workstation` (`workstation-2`) | `1de112d1578b95cffab1b3d4d6d53c89c57c28aca80120c3e896c5a199356035` |

*Read-only source directory `[REDACTED_PRIVATE_PATH]` and completed Wave-9 directory `outputs/wave9_20261212/srg85_140_10_closure/` were strictly untouched (`readonly_source_modified: false`).*

---

## 4. Bounded 45-Minute Execution Ledger (`local-8core-workstation` + `secondary-workstation`)

All 8 runs used zero-disk FIFO streaming `CaDiCaL 3.1.0 --lrat --no-binary --modelalllits=true` directly into `lrat-check-strict`, enforcing strict verification (`rc == 0` **AND** exact line `"c VERIFIED"`). Every run terminated cleanly on its wall-clock cap with `cadical_rc = 0`, `checker_rc = 1`, `exact_c_verified = false`, and `"c NOT VERIFIED"` (incomplete stream — strictly classified as `RESOURCE_LIMITED_INCONCLUSIVE`).

| Run Label | Host | Vars / Clauses | Extra Lits | Wall (s) | Conflicts (`conf/s`) | Propagations | Partial LRAT Bytes (SHA-256 prefix) | Checker Lines Checked | Status |
|---|---|---:|---|---:|---:|---:|---:|---:|---|
| `d5_refl0_14_om436` | `local-8core-workstation` | `222,605` / `2,122,804` | `[]` | `2400.088` | `2,210,933` (`921.2`) | `5,763,470,414` | `1,912,189,002` (`a1f4bc9cde913a15`) | `8,946,883` | `RESOURCE_LIMITED_INCONCLUSIVE` |
| `d5_refl0_14_om468` | `local-8core-workstation` | `222,586` / `2,122,732` | `[]` | `2400.100` | `2,223,307` (`926.3`) | `5,711,313,807` | `1,949,273,374` (`ee48b1880417110d`) | `8,840,485` | `RESOURCE_LIMITED_INCONCLUSIVE` |
| `d5_refl0_14_om468_stab4` | `local-8core-workstation` | `222,586` / `2,122,736` | `[]` (+4 stab) | `1900.116` | `1,711,107` (`900.5`) | `4,729,653,877` | `1,538,063,242` (`7f64df912dd767be`) | `7,817,783` | `RESOURCE_LIMITED_INCONCLUSIVE` |
| `d5_refl0_14_om484` | `local-8core-workstation` | `222,605` / `2,122,804` | `[]` | `2400.067` | `2,167,254` (`903.0`) | `5,679,494,741` | `1,841,825,398` (`4b55abe6cbcfe895`) | `8,895,644` | `RESOURCE_LIMITED_INCONCLUSIVE` |
| `om436_p124` | `secondary-workstation` | `222,605` / `2,122,805` | `[+124]` | `2100.132` | `1,507,286` (`717.7`) | `4,194,044,619` | `1,292,224,780` (`1be65487c789d844`) | `7,406,288` | `RESOURCE_LIMITED_INCONCLUSIVE` |
| `om436_n124` | `secondary-workstation` | `222,605` / `2,122,805` | `[-124]` | `2100.128` | `1,517,254` (`722.5`) | `4,178,782,766` | `1,271,499,376` (`1933dca0dec9d464`) | `7,421,211` | `RESOURCE_LIMITED_INCONCLUSIVE` |
| `om484_p124` | `secondary-workstation` | `222,605` / `2,122,805` | `[+124]` | `2100.128` | `1,465,655` (`697.9`) | `4,127,919,563` | `1,336,029,191` (`4d8a5d0c6a5bc77d`) | `7,420,463` | `RESOURCE_LIMITED_INCONCLUSIVE` |
| `om484_n124` | `secondary-workstation` | `222,605` / `2,122,805` | `[-124]` | `2100.163` | `1,527,054` (`727.1`) | `4,197,855,559` | `1,349,672,523` (`0510a76fa360f7b9`) | `7,424,877` | `RESOURCE_LIMITED_INCONCLUSIVE` |
| **TOTAL (8 runs)** | **2 hosts** | — | — | **`17,500.922s`** (**`4.861` core-h**) | **`14,329,850`** | **`38,582,535,346`** | **`12,490,776,886 B`** (**`12.491 GB`**) | — | **`0` UNSAT / `0` SAT** |

---

## 5. Hardness Calibration & Recommended Next Path

Why did `d5:refl:0 #14` remain open after `4.861` core-hours when `d5:id:12 140/10` closed cleanly in ~1.2 hours?
* Unlike `140/10` (12 fixed orbits producing palindromic 1-bit fixed-fixed blocks, where CaDiCaL ran at `1,500–2,300 conf/s` and collapsed to `13–15%` remaining variables), `d5:refl:0 #14` has **0 fixed orbits**, **8 swapped pairs**, all 16 diagonals equal to $q_{aa}=2$, and **56 non-palindromic 5-bit inter-pair blocks**.
* On this structure, CaDiCaL sustains `900–926 conf/s` on `local-8core-workstation` (`698–727 conf/s` on `secondary-workstation`) and still holds `~26–30%` remaining variables after `2.2M` conflicts (`40 min`). The earlier `refl4` estimate of *"~2–4 core-h"* for pure SAT closure was optimistic.
* **Calibrated Paths to 100% `d5:refl:0` Closure:**
  1. **Algebraic Path (Fastest Expected):** Complete the 6-integer Clifford Stage-2 engine (`refl_s2.c`'s `run_d5_refl0_q`, which already reduced Row 0 to `r0 = 860,800` and saw `r_half = 0` in a 3-second probe) and pair it with an independent dual verifier (or emit a SAT/LRAT refutation per Row-0 block).
  2. **Pure Strict-LRAT C&C Path (~15–40 core-hours):** Keep the sound `NOLE=1` base CNFs (`cube_symfix_nole.py`), apply the full verified $\mathrm{Stab}_{\mathcal{W}(e)}(Q)$ breakers on all 3 orbits (already verified exhaustively for `om#468`), and split on full 5-bit inter-pair blocks such as `(0,5)` / `(0,7)` (32 balanced sub-cubes per orbit) distributed across `local-8core-workstation` (8C) + `secondary-workstation` (4C) + cloud/batch cores.

---

## 6. Cleanup & Safety Verification

* **`local-8core-workstation` (`workstation-1`):** Verified `ZERO_SOLVER_PROCESSES_WORKSTATION_1` and `/dev/shm/srg_*` removed.
* **`secondary-workstation` (`workstation-2`):** Verified `ZERO_SOLVER_PROCESSES_WORKSTATION_2` and `/dev/shm/srg_*` removed.
* **Disjointness:** `outputs/wave9_20261212/srg85_140_10_closure/`, `[REDACTED_PRIVATE_PATH]`, `papers/`, and Memgraph were completely untouched.
