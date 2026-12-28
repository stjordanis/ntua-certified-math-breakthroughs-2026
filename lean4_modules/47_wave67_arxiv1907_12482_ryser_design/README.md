# Wave-67 Dual-Kernel Lean `4.33.1` + Rust `nanoda_bin` Tier-2 Structural Theory, Ryser–Woodall Two-Replication Theorem, Bridges–Kramer Near-Uniformity, and `$\lambda = 1$` Resolution for the Ryser–Woodall Design Conjecture (`arXiv:1907.12482`)

> ## :warning: Strict Epistemic Classification (`MATH-INV-01` & 6-Channel R65+ Novelty) — Read First
>
> - **Tier 2 Structural & Infinite-Family Advance — The General Ryser–Woodall Design Conjecture for Arbitrary $(v, \lambda)$ Remains STRICTLY OPEN:** This module (`#272`, namespace `Arxiv.«1907.12482».Track11`) does **NOT** resolve the overarching Ryser–Woodall design conjecture `Arxiv.«1907.12482».every_ryser_design_type_one` for arbitrary $(v, \lambda)$. Instead, it delivers a **100% 6-channel R65+-clean, world-first dual-kernel machine-checked Lean `4.33.1` + zero-shared-code Rust `nanoda_bin v0.4.33` Tier-2 certification** (`18` public theorems, `29` total proved declarations, `0` `sorry`, `0` `native_decide`, `0` `set_option`, `0` third-party Lean 4 formalizations anywhere on GitHub):
>   1. **Verbatim Definitional Alignment, Universal Involutivity & Complete Complementation Dichotomy (`complementAt_involutive`, `isSymmetricDesign_three_le_v`, `isSymmetricDesign_complementAt_of_two_mul`, `isRyserDesign_complementAt_of_ne_two_mul`, `isRyserDesign_complementAt_iff`):** Proves `complementAt (complementAt D A) A = D` whenever $\emptyset \notin D$, and establishes the exact converse of the Ryser–Woodall conjecture: complementing any symmetric $(v, k, \lambda)$-design $S$ at $A \in S$ yields another symmetric $(v, 2\lambda, \lambda)$-design along the Hadamard line $k = 2\lambda$, and yields a Type-1 Ryser design of index $k - \lambda$ if and only if $k \neq 2\lambda$.
>   2. **Sharp Order Threshold ($v \ge 4$) & Type-1 Off-Block $2\lambda$ Criterion (`ryser_block_card_lt_v`, `ryser_four_le_v`, `not_exists_ryser_design_le_three`, `isTypeOne_iff_exists_off_block_card_two_mul`):** Proves $|B| < v$ for every block, proves the sharp threshold $v \ge 4$ ($\neg \mathrm{IsRyserDesign}$ for all $v \le 3$), and proves that a Ryser design $D$ of index $\lambda$ is of Type-1 if and only if there exists $A \in D$ such that every block $B \in D \setminus \{A\}$ has cardinality $2\lambda$.
>   3. **Sherman–Morrison Incidence Invertibility & The Full Ryser (1968) – Woodall (1970) Two-Replication-Number Theorem (`ryser_incidence_injective`, `ryser_woodall_point_identities`, `ryser_woodall_distinct_points_identity`, `ryser_woodall_two_replications`, `ryser_cross_class_harmonic_sum_eq_one`):** Constructs the explicit Sherman–Morrison inverse $K = \mathrm{diag}(d_i^{-1}) - \frac{\lambda}{\rho} d^{-1} (d^{-1})^\top$ of $M^\top M = \mathrm{diag}(|B| - \lambda) + \lambda J$ over $\mathbb{Q}$ (with $\rho = 1 + \lambda \sum_{B \in D} (|B| - \lambda)^{-1}$), commutes $(M^\top M) K = I_v \implies M K M^\top = I_v$ via `mul_eq_one_comm`, derives Woodall's affine-harmonic and quadratic point equations $\lambda (v - 1) s(p) = \rho (r(p) - 1)$ and $\lambda s(p)^2 - \rho s(p) + \rho = 0$, and proves that **every Ryser design on $v$ points has exactly two distinct point replication numbers $2 \le r_1 < r_2 < v$ satisfying $r_1 + r_2 = v + 1$**, with unit cross-class harmonic sum.
>   4. **Bridges–Kramer Near-Uniform Theorem, De Bruijn–Erdős $\lambda = 1$ Resolution & Infinite Near-Pencil Family (`every_ryser_design_type_one_of_near_uniform`, `every_ryser_design_type_one_of_lam_one`, `exists_ryser_design_lam_one`):** Proves for arbitrary $\lambda$ that if all blocks outside one base block $A \in D$ share any common cardinality $k'$, Woodall's Vieta sum and $r_1 + r_2 = v + 1$ force $k' = 2\lambda$ and `IsTypeOne D`; resolves `every_ryser_design_type_one` unconditionally for $\lambda = 1$; and constructs the infinite near-pencil family `nearPencil v hv` realizing $\lambda = 1$ for every $v \ge 4$.
> - **Scholarly Literature & Honest Prior-Art Attribution (`2026-12-28`, `0` Third-Party Lean 4 Formalizations Worldwide):**
>   - **N. G. de Bruijn & P. Erdős**, *On a combinatioral problem*, *Indag. Math.* 10 (1948), 421–423 ($\lambda = 1$ linear-space theorem).
>   - **H. J. Ryser**, *An extension of a theorem of de Bruijn and Erdős on combinatorial designs*, *J. Algebra* 10 (1968), 246–261 ($\lambda$-design conjecture & two-replication foundation).
>   - **D. R. Woodall**, *Square $\lambda$-linked designs*, *Proc. London Math. Soc.* (3) 20 (1970), 669–687 ($r_1 + r_2 = v + 1$ point-replication theorem).
>   - **W. G. Bridges & E. S. Kramer**, *The determination of all $\lambda$-designs with $\lambda = 3$*, *J. Combin. Theory* 8 (1970), 343–349; **W. G. Bridges**, *Some results on $\lambda$-designs*, *J. Combin. Theory* 8 (1970), 350–360; **E. S. Kramer**, *On $\lambda$-designs*, Univ. of Michigan Ph.D. dissertation (1969) / *J. Combin. Theory Ser. A* 16 (1974), 57–75.
>   - **T. D. Parulekar & S. S. Sane**, *Some results on the Ryser design conjecture*, *J. Combin. Designs* 28 (2020), 349–357 ([`arXiv:1907.12482`](https://arxiv.org/abs/1907.12482)).
>   - **Live Upstream & GitHub Status:** `FormalConjectures/Arxiv/1907.12482/RyserDesign.lean` remains `@[category research open, AMS 5 51]` on live `google-deepmind/formal-conjectures` `main` (`017f9f77`, `2026-12-28`; untouched since addition PR `#8158`, which formalized only finite `decide` sanity checks on the 7-point Fano example), with `0` proof or bound PRs on `formal-conjectures`, `0` PRs or files on `lefttosolve2/open-math-agents`, `0` `lean-eval`/`formal-papers` hits, and `0` third-party Lean 4 formalizations anywhere on GitHub.

---

## 1. Artifact Manifest & Dual-Kernel Audit Summary (`#272`)

| Field | Exact Value |
| :--- | :--- |
| **Standalone Lean `4.33.1` Module (`#272`)** | [`RyserDesignTheory.lean`](RyserDesignTheory.lean) |
| **Bit-Identical SHA-256 (Unix LF)** | `c92abd08db6420af599be780955cf164e231619f61ac6cc0e851a6c3e8c9b423` |
| **Size & Declarations** | `1,460` total lines (`1,394` non-empty, `1,270` code) · `74,919` bytes (`73.16` KiB) · **`29` proved declarations** (`18` public `theorem`s + `11` private `lemma`s) + `11` `def`s (`10` public + `1` private) + `0` `instance`s |
| **Forbidden-Token Audit (raw & comment-stripped)** | `0` hits across all `14` tokens (`sorry`, `admit`, `native_decide`, `Lean.ofReduceBool`, `Lean.trustCompiler`, `set_option`, `axiom`, `unsafe`, `implemented_by`, `extern`, `partial`, `opaque`, `sorryAx`, `answer(`), `0` CRLF / `0` CR |
| **Gate 2: Live Upstream Verbatim Check (`017f9f77`)** | Character-for-character match AND independent kernel `rfl` definitional equality on `IsSymmetricDesign`, `IsRyserDesign`, `complementAt`, `IsTypeOne`, and `every_ryser_design_type_one`, plus direct instantiations (`15.92 s`, `rc = 0`) |
| **Engine 1: Lean `4.33.1` C++ Kernel** | `lake env lean -D autoImplicit=false -D relaxedAutoImplicit=false -D pp.unicode.fun=true -D warningAsError=true -D maxHeartbeats=400000` → **`EXIT=0`**, **`0` errors**, **`0` warnings** (`24.01 s` / `24.14 s` cold Referee #69 rebuild; bit-identical `.olean` SHA-256 `293aadca...`) |
| **Axiom Audit (`#print axioms`, `18/18` public theorems)** | [`axioms_audit.txt`](axioms_audit.txt): strictly `⊆ {propext, Classical.choice, Quot.sound}` (`0` disallowed) |
| **Engine 2: Rust `nanoda_bin v0.4.33`** | `EXPORT_OK decls=9627 names=56932 levels=298 exprs=770194` (`43,467,923` B, SHA-256 `951859b0...`) → **`Checked 9627 declarations with no errors`** (`0:03.78` wall, `51.55` MiB peak RSS `<< 2,048` MiB cap, `unpermitted_axiom_hard_error: true`) |
| **Standalone Zero-Float `-O`-Safe Verifier (`0` AST `assert`s)** | [`verify_ryser_design_theory.py`](verify_ryser_design_theory.py): checks SHA-256, 14-token hygiene, `18` public theorems, and exact `Fraction` (zero floating-point) verification of $v \le 3$ non-existence, Hadamard $k = 2\lambda$ dichotomy, Woodall point/pair identities, and $r_1 + r_2 = v + 1$ across `FanoRyser(7,2)`, `BiplaneRyser(11,3)`, and `NearPencil(v,1)` ($4 \le v \le 12$) |
| **Receipts** | [`dual_kernel_receipt.json`](dual_kernel_receipt.json) · [`nanoda_console.txt`](nanoda_console.txt) |

---

## 2. Independent Verification

```bash
# 1. Pure-Python zero-float -O verification (0 asserts, hygiene + exact Fraction Ryser-Woodall checks):
python3 -B -O lean4_modules/47_wave67_arxiv1907_12482_ryser_design/verify_ryser_design_theory.py

# 2. Strict Lean 4.33.1 kernel compilation:
lake env lean -D autoImplicit=false -D relaxedAutoImplicit=false -D pp.unicode.fun=true \
  -D warningAsError=true -D maxHeartbeats=400000 \
  lean4_modules/47_wave67_arxiv1907_12482_ryser_design/RyserDesignTheory.lean
```

**Credit & Attribution:** Conjecture & classical design-theory literature: **N. G. de Bruijn & P. Erdős** (*Indag. Math.* 1948), **H. J. Ryser** (*J. Algebra* 1968), **D. R. Woodall** (*Proc. London Math. Soc.* 1970), **W. G. Bridges & E. S. Kramer** (*J. Combin. Theory* 1970), **W. G. Bridges** (*J. Combin. Theory* 1970), **E. S. Kramer** (1969 / *J. Combin. Theory Ser. A* 1974), and **T. D. Parulekar & S. S. Sane** (`arXiv:1907.12482`, *J. Combin. Designs* 2020). Upstream Lean conjecture file: **The Formal Conjectures Authors** (`google-deepmind/formal-conjectures`, PR `#8158`). Sherman–Morrison dual-Gram formalization, Ryser–Woodall two-replication proof, Bridges–Kramer & $\lambda = 1$ proofs, and dual-kernel Lean `4.33.1` + Rust `nanoda_bin v0.4.33` certification: **Stylianos Iordanis**, Ph.D. Candidate & Researcher, Laboratory for Maritime Transport (LMT), National Technical University of Athens (NTUA · `stjordanis@mail.ntua.gr`, ORCID `0000-0002-1217-5591`).
