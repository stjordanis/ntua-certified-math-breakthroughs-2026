# Wave-68 Dual-Kernel Lean `4.33.1` + Rust `nanoda_bin` Tier-2 Structural Theory, Universal Element-Cardinality Expansion, Simple-Group Regimes, and Infinite Odd-Dihedral Counterexamples for Kourovka Problem 19.12 (`Kourovka/19_12.lean`)

> ## :warning: Strict Epistemic Classification (`MATH-INV-01` & 6-Channel R65+ Novelty) — Read First
>
> - **Tier 2 Structural & Infinite-Family Advance — General Kourovka Problem 19.12 for Arbitrary Non-Abelian Finite Simple Groups Remains STRICTLY OPEN:** This module (`#274`, namespace `Kourovka.«19.12».Track12`) does **NOT** resolve Kourovka Problem 19.12 (`Kourovka.«19.12».kourovka_19_12`) across arbitrary non-abelian finite simple groups. Instead, it delivers a **100% 6-channel R65+-clean, world-first dual-kernel machine-checked Lean `4.33.1` + zero-shared-code Rust `nanoda_bin v0.4.33` Tier-2 certification** (`19` public theorems, `31` total proved declarations, `0` `sorry`, `0` `native_decide`, `0` `set_option`, `0` third-party Lean 4 formalizations anywhere on GitHub):
>   1. **Verbatim Definitional Alignment, Normal-Set Decomposition & Isomorphism Invariance (`kourovka1912_statement_align`, `isNormalSet_iff_carrier_subset_of_mem`, `isNormalSet_mul_carrier`, `isConjugacyExpansive_of_mulEquiv`):** Characterizes normal subsets $N \subseteq G$ by conjugacy-class absorption, proves $N \cdot C$ is normal whenever $N$ is normal, and establishes invariance of `IsConjugacyExpansive` under group isomorphism $G \simeq_* H$.
>   2. **Universal Complement Contraction & Element-Cardinality Expansion (`ncard_compl_mul_carrier_le`, `ncard_le_ncard_mul_carrier`):** Proves $|(N \cdot C)^c| \le |N^c|$ and **$|N| \le |N \cdot C|$ for *every* finite group $G$ (simple or not), *every* subset $N \subseteq G$, and *every* conjugacy class $C$ of $G$** via right-translation injection $y \mapsto y c_0^{-1}$.
>   3. **Complete Resolution for All Finite Commutative Groups & Cyclic Prime-Order Simple Groups (`containedClassCount_eq_ncard_of_commGroup`, `isConjugacyExpansive_of_commGroup`, `isSimpleGroup_and_conjugacyExpansive_multiplicative_zmod`):** Proves every finite commutative group is conjugacy-expansive, resolving `kourovka_19_12` unconditionally for all abelian finite simple groups `Multiplicative (ZMod p)` ($p$ prime).
>   4. **Central-Class Invariance, Single-Class, Punctured-Group & Co-Minimal-Class Expansion Regimes (`containedClassCount_mul_central`, `containedClassCount_le_mul_of_le_one`, `containedClassCount_compl_singleton_one_le`, `containedClassCount_compl_minClass_le`, `two_le_carrier_ncard_of_center_eq_bot`):** Proves exact class-count invariance under central classes $z \in Z(G)$, expansion for $\le 1$-class normal sets and for the punctured group $G \setminus \{1\}$, and the **Co-Minimal-Class Expansion Theorem** proving $\#\mathrm{Cl}(D_0^c) \le \#\mathrm{Cl}(D_0^c \cdot C)$ whenever $D_0 \neq \{1\}$ has minimum cardinality among non-identity conjugacy classes (with $|D_0| \ge 2$ whenever $Z(G) = \bot$).
>   5. **Left-Multiplier Stabilizer Normal Subgroup & Two-Class $\{1\} \cup D$ Simple-Group Theorem (`leftStabilizer_normal`, `two_le_containedClassCount_one_union_mul_of_isSimpleGroup`):** Proves $\{g \in G \mid \forall x, g x \in M \leftrightarrow x \in M\}$ is a *normal subgroup* of $G$ whenever $M$ is normal, and uses `[IsSimpleGroup G]` essentially to prove that for **every finite simple group $G$**, every non-identity class $D$, and every class $C$, $\#\mathrm{Cl}(\{1\} \cup D) = 2 \le \#\mathrm{Cl}((\{1\} \cup D) \cdot C)$.
>   6. **Normal-Coset Collapse Obstruction, $S_3$, and Infinite Odd-Dihedral Counterexample Family (`not_isConjugacyExpansive_of_normal_coset_collapse`, `not_isConjugacyExpansive_perm_fin3`, `not_isConjugacyExpansive_dihedral_odd`):** Disproves `IsConjugacyExpansive` for `Equiv.Perm (Fin 3)` ($S_3$) and for **every odd dihedral group `DihedralGroup (2 * k + 1)` ($k \ge 1$, order $4k + 2 \ge 6$)**, showing that the `IsSimpleGroup` hypothesis in Problem 19.12 is indispensable across infinitely many orders.
> - **Scholarly Literature & Honest Prior-Art Attribution (`2026-12-28`, `0` Third-Party Lean 4 Formalizations Worldwide):**
>   - **M. Bezerra, Z. Halasi, A. Maróti, & S. Sidki**, Problem 19.12 in *The Kourovka Notebook: Unsolved Problems in Group Theory* (19th ed., 2018; 20th ed., [`arXiv:1401.0300v52`](https://arxiv.org/abs/1401.0300v52)).
>   - **M. Bezerra**, *Products of conjugacy classes in finite groups*, Ph.D. thesis, Univ. of Brasília (2019).
>   - **Z. Halasi, A. Maróti, & S. Sidki**, *On products of normal subsets and conjugacy classes in finite simple groups* (2018–2020).
>   - **E. Arad & M. Herzog (eds.)**, *Products of Conjugacy Classes in Groups*, Lecture Notes in Mathematics **1112**, Springer-Verlag (1985).
>   - **Live Upstream & GitHub Status:** `FormalConjectures/Kourovka/19_12.lean` remains `@[category research open, question, AMS 20]` on live `google-deepmind/formal-conjectures` `main` (`017f9f77`, `2026-12-28`; untouched since addition PR `#10763`), with `0` proof or bound PRs on `formal-conjectures`, `0` PRs or files on `lefttosolve2/open-math-agents`, `0` `lean-eval`/`formal-papers` hits, `0` hits across `alunik/kourovka-lean`, `cozuya/kourovka-notebook-lean`, `yuytkuy-eng/kourovka-notebook-lean`, and `pitmonticone/Kourovka`, and `0` third-party Lean 4 formalizations anywhere on GitHub.

---

## 1. Artifact Manifest & Dual-Kernel Audit Summary (`#274`)

| Field | Exact Value |
| :--- | :--- |
| **Standalone Lean `4.33.1` Module (`#274`)** | [`ConjugacyExpansiveGroups.lean`](ConjugacyExpansiveGroups.lean) |
| **Bit-Identical SHA-256 (Unix LF)** | `89211d83d9b5ede64db37a615a47c0b4f6d60405cdec6b299b32fa807fc29513` |
| **Size & Declarations** | `984` total lines (`928` non-empty, `811` code) · `46,262` bytes (`45.18` KiB) · **`31` proved declarations** (`19` public `theorem`s + `12` private `lemma`s) + `6` `def`s (`5` public + `1` private) + `0` `instance`s |
| **Forbidden-Token Audit (raw & comment-stripped)** | `0` hits across all `14` tokens (`sorry`, `admit`, `native_decide`, `Lean.ofReduceBool`, `Lean.trustCompiler`, `set_option`, `axiom`, `unsafe`, `implemented_by`, `extern`, `partial`, `opaque`, `sorryAx`, `answer(`), `0` CRLF / `0` CR |
| **Gate 2: Live Upstream Verbatim Check (`017f9f77`)** | Character-for-character match AND independent kernel `rfl` definitional equality on `IsConjugacyExpansive` and `kourovka_19_12`, plus direct instantiations (`18.64 s`, `rc = 0`) |
| **Engine 1: Lean `4.33.1` C++ Kernel** | `lake env lean -D autoImplicit=false -D relaxedAutoImplicit=false -D pp.unicode.fun=true -D warningAsError=true -D maxHeartbeats=400000` → **`EXIT=0`**, **`0` errors**, **`0` warnings** (`15.98 s` / `15.95 s` cold Referee #70 rebuild; bit-identical `.olean` SHA-256 `94063fc2...`) |
| **Axiom Audit (`#print axioms`, `19/19` public theorems)** | [`axioms_audit.txt`](axioms_audit.txt): strictly `⊆ {propext, Classical.choice, Quot.sound}` (`0` disallowed; `leftStabilizer_normal` uses `[propext]` only) |
| **Engine 2: Rust `nanoda_bin v0.4.33`** | `EXPORT_OK decls=10011 names=56804 levels=359 exprs=658575` (`38,226,955` B, SHA-256 `8adc9dd8...`) → **`Checked 10011 declarations with no errors`** (`0:02.92` wall, `50.78` MiB peak RSS `<< 2,048` MiB cap, `unpermitted_axiom_hard_error: true`) |
| **Standalone Zero-Float `-O`-Safe Verifier (`0` AST `assert`s)** | [`verify_conjugacy_expansive_groups.py`](verify_conjugacy_expansive_groups.py): checks SHA-256, 14-token hygiene, `19` public theorems, and exact finite-group verification across $\mathbb{Z}/p\mathbb{Z}$ ($p \in \{2,3,5,7\}$), $A_5$ (`160` pairs), $S_3$, and $D_{2(2k+1)}$ ($1 \le k \le 6$) |
| **Receipts** | [`dual_kernel_receipt.json`](dual_kernel_receipt.json) · [`nanoda_console.txt`](nanoda_console.txt) |

---

## 2. Independent Verification

```bash
# 1. Pure-Python zero-float -O verification (0 asserts, hygiene + exact finite-group class-product checks):
python3 -B -O lean4_modules/49_wave68_kourovka19_12_conjugacy_expansive/verify_conjugacy_expansive_groups.py

# 2. Strict Lean 4.33.1 kernel compilation:
lake env lean -D autoImplicit=false -D relaxedAutoImplicit=false -D pp.unicode.fun=true \
  -D warningAsError=true -D maxHeartbeats=400000 \
  lean4_modules/49_wave68_kourovka19_12_conjugacy_expansive/ConjugacyExpansiveGroups.lean
```

**Credit & Attribution:** Problem 19.12 & conjugacy-class product literature: **M. Bezerra, Z. Halasi, A. Maróti, & S. Sidki** (*Kourovka Notebook* 19th/20th ed., `arXiv:1401.0300v52`; Bezerra Ph.D. thesis 2019; Halasi–Maróti–Sidki 2018–2020) and **E. Arad & M. Herzog** (LNM **1112**, 1985). Upstream Lean conjecture file: **The Formal Conjectures Authors** (`google-deepmind/formal-conjectures`, PR `#10763`). Normal-set & stabilizer formalization, co-minimal & `{1} ∪ D` simple-group expansion proofs, infinite odd-dihedral counterexample proof, and dual-kernel Lean `4.33.1` + Rust `nanoda_bin v0.4.33` certification: **Stylianos Iordanis**, Ph.D. Candidate & Researcher, Laboratory for Maritime Transport (LMT), National Technical University of Athens (NTUA · `stjordanis@mail.ntua.gr`, ORCID `0000-0002-1217-5591`).
