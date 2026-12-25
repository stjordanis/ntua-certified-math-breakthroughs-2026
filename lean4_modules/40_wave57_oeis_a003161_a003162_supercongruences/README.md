# Wave-57 Independent Dual-Kernel Lean `4.33.1` + Rust `nanoda_bin` Formalization of `OeisA3161.conjecture` & `OeisA3162.conjecture`

> ## :warning: Honest Attribution & Epistemic Scope (`MATH-INV-01` & `R63`) — Read First
>
> - **Explicit Prior-Art Attribution:** In live `google-deepmind/formal-conjectures` (`main` `2413e93d`), **both** `OeisA3161.conjecture` and `OeisA3162.conjecture` are already marked **`@[category research solved, AMS 11]`** (NOT claimed as world-first). We explicitly credit:
>   1. **Peter Bala** (OEIS [A003161](https://oeis.org/A003161), Mar 20, 2023; OEIS [A003162](https://oeis.org/A003162), Mar 26, 2023) for both supercongruence conjectures (correcting an earlier upstream Zhi-Wei Sun attribution).
>   2. **Wentao Li** ([`VictorLiwentao/lean-oeis-proofs`](https://github.com/VictorLiwentao/lean-oeis-proofs), commit `41f7b2ba`, Oct 2026: [`A003161.lean#L1717`](https://github.com/VictorLiwentao/lean-oeis-proofs/blob/41f7b2ba762827a74f1651e76a2ad6d77be6a021/LeanOeisProofs/NewFormalization/A003161.lean#L1717) and [`A003162.lean#L115`](https://github.com/VictorLiwentao/lean-oeis-proofs/blob/41f7b2ba762827a74f1651e76a2ad6d77be6a021/LeanOeisProofs/NewFormalization/A003162.lean#L115)) for the prior Lean 4 formalizations linked in `google-deepmind/formal-conjectures`.
> - **Our Verified Contribution (`Tier 1: Dual-Kernel Certified General Proof` — Independent Unified Formalization & Dual-Kernel Certification):**
>   1. An **independent, unified, single-file pure-integer proof** (`0` `sorry`, `0` `admit`, `0` `native_decide`, `0` `set_option`, `0` warnings) deriving BOTH supercongruences simultaneously via two explicit first-order Wilf–Zeilberger telescoping identities reducing to OEIS A112029 ($s(n) = \sum_{k=0}^{n-1} \binom{n-1+k}{k}^2$) and a `p`-adic block-coarsening induction for $p \nmid k$.
>   2. **Conservative Zero-Double-Counting Dual-Kernel Certification (`nanoda_bin v0.4.33`):** Because `OeisA3161.conjecture` (`15,001` decls) and `OeisA3162.conjecture` (`15,045` decls) share `15,000` transitive declarations inside this file, we export and verify their **joint deduplicated union** (**`Checked 15046 declarations with no errors`**, `96.77` MiB peak RSS) and add **only `15,046`** (NOT `30,046`) to the archive's cumulative Rust `nanoda_bin` total!
> - *(Referee #63 Remediation Note `R63-B1`/`R63-B2`: Pass 1 caught stale "open / Zhi-Wei Sun" wording and prose forbidden-token mentions in the initial draft's docstrings. All docstrings were corrected to cite Peter Bala and Wentao Li accurately with `0` raw forbidden tokens, and both kernels were freshly re-verified from scratch, reproducing bit-identical per-theorem NDJSON SHA-256 hashes `cf5344aa...` and `ee8aa499...` plus the joint union NDJSON hash `b020ee5d...`.)*

---

## 1. Artifact Manifest & Dual-Kernel Audit Summary (`#265`)

| Field | Exact Value |
| :--- | :--- |
| **Standalone Lean `4.33.1` Module (`#265`)** | [`OeisA3161_3162.lean`](OeisA3161_3162.lean) |
| **Bit-Identical SHA-256 (Unix LF)** | `d6e1d83013b21a8aee4d58df67a445b662a00393b1471c4172e023d1e355063d` |
| **Size & Declarations** | `2,235` total lines (`2,148` non-empty, `1,999` code) · `117,427` bytes (`114.67` KiB) · **`51` proved declarations** (`2` public `theorem`s + `49` private `lemma`s) + `9` `def`s (`4` public + `5` private) + `0` `abbrev` + `0` `instance` |
| **Forbidden-Token Audit (raw & comment-stripped)** | `0` `sorry`, `0` `admit`, `0` `native_decide`, `0` `Lean.ofReduceBool`, `0` `Lean.trustCompiler`, `0` `set_option`, `0` `axiom`, `0` `unsafe`, `0` `implemented_by`, `0` `extern` |
| **Engine 1: Lean `4.33.1` C++ Kernel** | `lake env lean -D autoImplicit=false -D relaxedAutoImplicit=false -D pp.unicode.fun=true -D maxHeartbeats=400000` → **`EXIT=0`**, **`0` errors**, **`0` warnings** (`138.65 s` isolated Referee #63 re-check) |
| **Axiom Audit (`#print axioms`)** | [`axioms_audit.txt`](axioms_audit.txt): BOTH `OeisA3161.conjecture` & `OeisA3162.conjecture` strictly `[propext, Classical.choice, Quot.sound]` |
| **Engine 2 (Counted): Rust `nanoda_bin v0.4.33` Joint Union** | `EXPORT_OK decls=15046 names=84591 levels=228 exprs=1307378` (`73,464,718` B, SHA-256 `b020ee5d7d4d4781bc9e5056897e97c624f93407c3a4cfb42b39ed33ce932e02`) → **`Checked 15046 declarations with no errors`** (`10.74 s`, `96.77` MiB RSS) |
| **Engine 2 (Cross-Check, Not Double-Counted): Per-Theorem** | `OeisA3161.conjecture`: `Checked 15001 declarations with no errors` (`cf5344aa...`, `92.75` MiB RSS); `OeisA3162.conjecture`: `Checked 15045 declarations with no errors` (`ee8aa499...`, `96.90` MiB RSS) |
| **Receipts** | [`dual_kernel_receipt.json`](dual_kernel_receipt.json) · [`nanoda_console.txt`](nanoda_console.txt) |

---

## 2. Independent Verification

```bash
lake env lean -D autoImplicit=false -D relaxedAutoImplicit=false -D pp.unicode.fun=true   -D maxHeartbeats=400000   lean4_modules/40_wave57_oeis_a003161_a003162_supercongruences/OeisA3161_3162.lean
```

**Credit & Prior Art:** Conjectures: **Peter Bala** (OEIS A003161, Mar 20, 2023; OEIS A003162, Mar 26, 2023). Upstream Lean statements: **The Formal Conjectures Authors** (`google-deepmind/formal-conjectures`). Prior Lean 4 formalizations: **Wentao Li** (`VictorLiwentao/lean-oeis-proofs`, Oct 2026). Independent unified pure-integer Lean `4.33.1` + Rust `nanoda_bin v0.4.33` dual-kernel formalization: **Stylianos Iordanis**, Ph.D. Candidate & Researcher, Laboratory for Maritime Transport (LMT), National Technical University of Athens (NTUA · `stjordanis@mail.ntua.gr`, ORCID `0000-0002-1217-5591`).
