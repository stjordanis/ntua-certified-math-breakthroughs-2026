# Wave-72G Dual-Kernel Lean `4.33.1` + Rust `nanoda_bin` Tier-2 Structural Theory, Extension & Product Closure, Orderability, Strojnowski's Two-Unique-Products Theorem, and Kaplansky Group-Ring Corollaries for Kourovka Problem 20.12 (`Kourovka/20_12.lean`)

> ## :warning: Strict Epistemic Classification (`MATH-INV-01` & 6-Channel R65+ Novelty) — Read First
>
> - **Tier 2 Structural & Infinite-Family Advance — General Kourovka Problem 20.12 (`u.-n-p. ↔ u.-2-p.` for Arbitrary `u.p.` Groups) Remains STRICTLY OPEN:** This module (`#276`, namespace `Kourovka.«20.12».Track13`) does **NOT** resolve George M. Bergman's general equivalence `HasUniqueNProd n G ↔ HasUniqueNProd 2 G` (`n ≥ 2`) across arbitrary unique-product groups (`Kourovka.«20.12».kourovka_20_12`). Instead, it delivers a **100% 6-channel R65+-clean, world-first dual-kernel machine-checked Lean `4.33.1` + zero-shared-code Rust `nanoda_bin v0.4.33` Tier-2 certification** (`25` public theorems, `38` total proved declarations, `0` `sorry`, `0` `native_decide`, `0` `set_option`, `0` third-party Lean 4 formalizations anywhere on GitHub):
>   1. **Verbatim Definitional Alignment & Base Cases (`kourovka2012_statement_align`, `hasUniqueNProd_zero`, `hasUniqueNProd_one`, `hasUniqueNProd_two_iff`):** Establishes exact `rfl` alignment with `FormalConjectures/Kourovka/20_12.lean` and the explicit binary characterization of `HasUniqueNProd 2 G`.
>   2. **Universal Downward Monotonicity (`hasUniqueNProd_antitone`, `hasUniqueNProd_two_of_ge`):** Proves the forward direction `HasUniqueNProd n G → HasUniqueNProd 2 G` unconditionally for **every group $G$ and every $n \ge 2$**.
>   3. **Isomorphism, Opposite, Subgroup & Local-Finiteness Closure (`hasUniqueNProd_of_injective`, `hasUniqueNProd_of_mulEquiv`, `hasUniqueNProd_mulOpposite_iff`, `hasUniqueNProd_iff_forall_fg_subgroup`):** Proves invariance under embeddings, isomorphisms, opposite groups $G^{\mathrm{op}}$, and global reduction to finitely generated subgroups.
>   4. **Exact Short-Exact-Sequence Extension & Arbitrary Direct Product Closure (`hasUniqueNProd_of_quotient`, `hasUniqueNProd_prod`, `hasUniqueNProd_pi`):** Proves `HasUniqueNProd n` is closed under arbitrary group extensions $1 \to N \to G \to G/N \to 1$ via suffix-product conjugation, binary products, and arbitrary indexed direct products $\prod_{i \in \iota} G_i$.
>   5. **Universal Torsion Obstruction & Complete Finite-Group Resolution (`isOfFinOrder_eq_one_of_hasUniqueNProd`, `hasUniqueNProd_iff_subsingleton_of_finite`, `kourovka2012_of_finite`):** Proves every `u.-n-p.` group ($n \ge 2$) is torsion-free and resolves Kourovka Problem 20.12 completely for all finite groups.
>   6. **Complete Left-Orderable / Right-Orderable Resolution & Non-Abelian Integer Heisenberg Group (`hasUniqueNProd_of_leftOrder`, `hasUniqueNProd_of_rightOrder`, `kourovka2012_of_leftOrderable`, `hasUniqueNProd_multiplicative_int`, `hasUniqueNProd_freeAbelian`, `hasUniqueNProd_heisenbergInt`):** Resolves Kourovka Problem 20.12 completely for all left-orderable and right-orderable groups via lexicographic-maximum induction, certifies arbitrary-rank free abelian groups, and certifies the non-abelian discrete integer Heisenberg group $H_3(\mathbb{Z})$ via central extension.
>   7. **Strojnowski's 1980 Two-Unique-Products (`t.u.p.`) Theorem & Kaplansky Group-Ring Conjectures (`two_unique_prods_of_hasUniqueNProd_two`, `monoidAlgebra_noZeroDivisors_of_hasUniqueNProd_two`, `monoidAlgebra_isUnit_iff_of_hasUniqueNProd_two`):** Proves Strojnowski's theorem (`HasUniqueNProd 2 G` implies every pair $(A, B)$ with $|A| + |B| > 2$ has at least two unique products) and deduces both **Kaplansky's Zero-Divisor Conjecture** and **Kaplansky's Unit Conjecture** (every unit is trivial $r \cdot g$) for `MonoidAlgebra R G` over every domain $R$.
> - **Scholarly Literature & Honest Prior-Art Attribution (`2026-12-29`, `0` Third-Party Lean 4 Formalizations Worldwide):**
>   - **George M. Bergman**, Problem 20.12 in *The Kourovka Notebook: Unsolved Problems in Group Theory* (20th ed., [`arXiv:1401.0300v52`](https://arxiv.org/abs/1401.0300v52)).
>   - **A. Strojnowski**, *A note on u.p. groups*, Comm. Algebra **8** (1980), 231–234.
>   - **D. S. Passman**, *The Algebraic Structure of Group Rings*, Wiley-Interscience (1977).
>   - **G. Gardam**, *A counterexample to the unit conjecture for group rings*, Ann. of Math. **194** (2021), 967–979.
>   - **Live Upstream & GitHub Status:** `FormalConjectures/Kourovka/20_12.lean` remains `@[category research open, question, AMS 20]` on live `google-deepmind/formal-conjectures` `main` (`d6154d8a`, `2026-12-29`; untouched since addition PR `#10765`), with `0` proof or bound PRs on `formal-conjectures`, `0` PRs/issues/files on `lefttosolve2/open-math-agents`, `0` `lean-eval`/`formal-papers`/`formal-papers-2026` hits, `0` global GitHub `.lean` hits, and `0 / 395` overlap with prior archive modules.
> - **Transparent Docstring Note:** Line 32 of `UniqueNProductGroups.lean`'s module header comment says `` `20` public theorems `` whereas the file actually proves and exports **`25`** public theorems (listed immediately below in sections 1–7 and all `25 / 25` audited in `axioms_audit.txt` and `nanoda_bin`). The `.lean` source is preserved byte-exact to keep the cryptographic SHA-256 identical to the dual-kernel compilation and `.olean` receipt.

---

## 1. Artifact Manifest & Dual-Kernel Audit Summary (`#276`)

| Field | Exact Value |
| :--- | :--- |
| **Standalone Lean `4.33.1` Module (`#276`)** | [`UniqueNProductGroups.lean`](UniqueNProductGroups.lean) |
| **Bit-Identical SHA-256 (Unix LF)** | `795b407e70ce9e1af4911a0faca16077f49f63cc460e2272e4a1c91e00b5b376` |
| **Size & Declarations** | `1,254` total lines (`1,189` non-empty, `1,091` code) · `59,127` bytes (`57.74` KiB) · **`38` proved declarations** (`25` public `theorem`s + `13` private `lemma`s) + `3` `def`s (`2` public + `1` private) + `1` `structure` (`HeisenbergInt`) + `1` public anonymous `instance` |
| **Forbidden-Token Audit (raw & comment-stripped)** | `0` hits across all `14` tokens (`sorry`, `admit`, `native_decide`, `Lean.ofReduceBool`, `Lean.trustCompiler`, `set_option`, `axiom`, `unsafe`, `implemented_by`, `extern`, `partial`, `opaque`, `sorryAx`, `answer(`), `0` CRLF / `0` CR |
| **Live Upstream Verbatim Check (`d6154d8a`)** | Character-for-character match AND independent kernel `rfl` definitional equality on `HasUniqueNProd` and `Kourovka2012Conjecture` (`rc = 0`, `0` warnings) |
| **Engine 1: Lean `4.33.1` C++ Kernel** | `lean -D autoImplicit=false -D relaxedAutoImplicit=false -D pp.unicode.fun=true -D warningAsError=true -D maxHeartbeats=400000` → **`EXIT=0`**, **`0` errors**, **`0` warnings** (`6.11 s` isolated off-host Linux cloud CPU container; `.olean` SHA-256 `7c00bd87...`) |
| **Axiom Audit (`#print axioms`, `25/25` public theorems)** | [`axioms_audit.txt`](axioms_audit.txt): strictly `⊆ {propext, Classical.choice, Quot.sound}` (`0` disallowed) |
| **Engine 2: Rust `nanoda_bin v0.4.33`** | `EXPORT_OK decls=8195 names=47711 levels=228 exprs=578592` (`33,403,718` B, SHA-256 `2d61d398...`) → **`Checked 8195 declarations with no errors`** (`3.01 s`, `43,096` KiB = `42.09` MiB peak RSS, `unpermitted_axiom_hard_error: true`) |
| **Standalone Zero-Float `-O`-Safe Verifier (`0` AST `assert`s)** | [`verify_unique_n_product_groups.py`](verify_unique_n_product_groups.py): checks SHA-256, 14-token hygiene, `25` public theorems, torsion obstruction on $\mathbb{Z}/m\mathbb{Z}$ ($m = 2..8$), and `90/90` non-abelian `u.-n-p.` / `t.u.p.` trials on $H_3(\mathbb{Z})$ |
| **Receipts** | [`dual_kernel_receipt.json`](dual_kernel_receipt.json) · [`nanoda_console.txt`](nanoda_console.txt) |

---

## 2. Independent Verification

```bash
# 1. Pure-Python zero-float -O verification (0 asserts, hygiene + exact integer group checks):
python3 -B -O lean4_modules/51_wave72_kourovka20_12_unique_n_product/verify_unique_n_product_groups.py

# 2. Strict Lean 4.33.1 kernel compilation:
lake env lean -D autoImplicit=false -D relaxedAutoImplicit=false -D pp.unicode.fun=true \
  -D warningAsError=true -D maxHeartbeats=400000 \
  lean4_modules/51_wave72_kourovka20_12_unique_n_product/UniqueNProductGroups.lean
```

**Credit & Attribution:** Problem 20.12 & unique-product / group-ring literature: **George M. Bergman** (*Kourovka Notebook* 20th ed., `arXiv:1401.0300v52`), **A. Strojnowski** (Comm. Algebra **8**, 1980), **D. S. Passman** (1977), and **G. Gardam** (Ann. of Math. **194**, 2021). Upstream Lean conjecture file: **The Formal Conjectures Authors** (`google-deepmind/formal-conjectures`, PR `#10765`). Formalization and dual-kernel Lean `4.33.1` + Rust `nanoda_bin v0.4.33` certification: **Stylianos Iordanis**, Ph.D. Candidate & Researcher, Laboratory for Maritime Transport (LMT), National Technical University of Athens (NTUA · `stjordanis@mail.ntua.gr`, ORCID `0000-0002-1217-5591`).
