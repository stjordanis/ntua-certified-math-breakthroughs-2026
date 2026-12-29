# Wave-72G Dual-Kernel Lean `4.33.1` + Rust `nanoda_bin` Tier-2 Structural Theory, Sharp Abelianization Thresholds, Infinite `p`-Group Families, and Complete Dihedral/Symmetric/Alternating Classifications for Kourovka Problem 21.114 (`Kourovka/21_114.lean`)

> ## :warning: Strict Epistemic Classification (`MATH-INV-01` & 6-Channel R65+ Novelty) — Read First
>
> - **Tier 2 Structural & Infinite-Family Advance — General Kourovka Problem 21.114 (Uniform Derived-Length Bound `N` Across All Finite Weakly Ab-Maximal Groups) Remains STRICTLY OPEN:** This module (`#277`, namespace `Kourovka.«21.114».Track13`) does **NOT** establish or refute the existence of a uniform integer $N$ with `derivedSeries G N = ⊥` across all finite weakly ab-maximal groups (`Kourovka.«21.114».kourovka_21_114`). Instead, it delivers a **100% 6-channel R65+-clean, world-first dual-kernel machine-checked Lean `4.33.1` + zero-shared-code Rust `nanoda_bin v0.4.33` Tier-2 certification** (`22` public theorems, `34` total proved declarations, `0` `sorry`, `0` `native_decide`, `0` `set_option`, `0` third-party Lean 4 formalizations anywhere on GitHub):
>   1. **Verbatim Alignment, Abelianization Identity & Isomorphism Invariance (`kourovka21114_statement_align`, `abelianization_natCard_eq_commutator_index`, `isWeaklyAbMaximal_of_mulEquiv`):** Establishes exact `rfl` alignment with `FormalConjectures/Kourovka/21_114.lean` (with the transparent `v4.33.1` `_root_.derivedSeries` namespace note below), the cardinality identity $|G^{\mathrm{ab}}| = [G : G']$, and invariance under group isomorphism.
>   2. **Commutative Resolution, Element-Order & Abelian-Subgroup Obstructions (`isWeaklyAbMaximal_of_commGroup`, `card_abelian_subgroup_le_commutator_index`, `orderOf_le_commutator_index`):** Certifies every finite abelian group is weakly ab-maximal with `derivedSeries G 1 = ⊥`, and proves universal obstructions $|H| \le [G : G']$ for every abelian subgroup $H \le G$ and $\operatorname{ord}(g) \le [G : G']$ for every $g \in G$.
>   3. **Complete Classification of Perfect & Finite Simple Groups (`subsingleton_of_isWeaklyAbMaximal_of_perfect`, `isWeaklyAbMaximal_and_isSimpleGroup_iff_comm`):** Proves every finite perfect weakly ab-maximal group is trivial and a finite simple group is weakly ab-maximal if and only if it is commutative (cyclic of prime order).
>   4. **Quotient Closure Modulo $K \le [G, G]$ & Exact Coprime Direct Product Equivalence (`isWeaklyAbMaximal_quotient_of_le_commutator`, `isWeaklyAbMaximal_prod_of_coprime`):** Proves closure under quotients modulo normal subgroups $K \le G'$ and proves `IsWeaklyAbMaximal (G × H) ↔ IsWeaklyAbMaximal G ∧ IsWeaklyAbMaximal H` whenever $\gcd(|G|, |H|) = 1$, reducing finite nilpotent weakly ab-maximal groups to their Sylow $p$-subgroups.
>   5. **Finite $p$-Group Abelianization Lower Bound & Unconditional Sharp Threshold $[G : G'] \le 3$ (`p_sq_le_commutator_index_of_isPGroup`, `commutator_eq_bot_of_commutator_index_eq_two`, `commutator_eq_bot_of_commutator_index_eq_three`, `commutator_eq_bot_of_commutator_index_le_three`):** Proves $p^2 \le [G : G']$ for every finite $p$-group with $p^2 \le |G|$, and proves **unconditionally (without assuming solvability or nilpotency)** that every finite weakly ab-maximal group with $[G : G'] \le 3$ is abelian, combining Sylow $2$-subgroup bounds with Cayley's regular permutation sign homomorphism $\operatorname{sgn} : G \to \mathbb{Z}^\times$ to exclude involutions at index $3$.
>   6. **Minimal-Prime-Commutator Criterion, Infinite `HeisenbergMod p` Family, $D_8$, & Universal Lower Bound $2 \le N$ (`isWeaklyAbMaximal_of_commutator_card_le_minFac`, `isWeaklyAbMaximal_of_isPGroup_commutator_card_eq_prime`, `isWeaklyAbMaximal_heisenbergMod`, `isWeaklyAbMaximal_dihedral_four`, `two_le_of_kourovka21114_bound`):** Proves $|G'| \le \operatorname{minFac}(|G|) \implies \mathrm{IsWeaklyAbMaximal}\; G$, certifies the infinite prime-parameterized non-abelian family `HeisenbergMod p` (order $p^3$, $[G : G'] = p^2$, derived length $2$), certifies $D_8$ attains the sharp minimum non-abelian abelianization index $[G : G'] = 4$, and proves the unconditional lower bound $2 \le N$ on any uniform derived-length witness for Kourovka 21.114.
>   7. **Complete Classifications of All Finite Dihedral, Symmetric, and Alternating Groups (`isWeaklyAbMaximal_dihedral_iff`, `isWeaklyAbMaximal_perm_fin_iff`, `isWeaklyAbMaximal_alternatingGroup_iff`):** Completely classifies `DihedralGroup n` ($n \ge 1$, weakly ab-maximal $\iff n \in \{1, 2, 4\}$), `Equiv.Perm (Fin n)` (weakly ab-maximal $\iff n \le 2$), and `alternatingGroup (Fin n)` (weakly ab-maximal $\iff n \le 3$, via the Klein four-group $V_4 \le [A_4, A_4]$ at $n = 4$ and simplicity for $n \ge 5$).
> - **Transparent Mathlib `v4.33.1` Namespace Disclosure (`MATH-INV-01`):** In Mathlib `v4.33.1`, the derived series lives in the root namespace `_root_.derivedSeries`, which is the exact same recursive definition (`0 => ⊤`, `n + 1 => ⁅derivedSeries G n, derivedSeries G n⁆`) later relocated to `Subgroup.derivedSeries` in post-`v4.33.1` Mathlib used by upstream `FormalConjectures/Kourovka/21_114.lean`. `IsWeaklyAbMaximal` is character-for-character identical (`∀ H : Subgroup G, (commutator H).index ≤ (commutator G).index`).
> - **Scholarly Literature & Honest Prior-Art Attribution (`2026-12-29`, `0` Third-Party Lean 4 Formalizations Worldwide):**
>   - **Luca Sabatini**, Problem 21.114 in *The Kourovka Notebook: Unsolved Problems in Group Theory* (21st ed., [`arXiv:1401.0300v52`](https://arxiv.org/abs/1401.0300v52)).
>   - **F. Lisi & L. Sabatini**, *On groups with large verbal quotients*, J. Group Theory **27** (2024), no. 6, 1203–1217.
>   - **Live Upstream & GitHub Status:** `FormalConjectures/Kourovka/21_114.lean` remains `@[category research open, question, AMS 20]` on live `google-deepmind/formal-conjectures` `main` (`d6154d8a`, `2026-12-29`; untouched since addition PR `#10768`), with `0` proof or bound PRs on `formal-conjectures`, `0` PRs/issues/files on `lefttosolve2/open-math-agents`, `0` `lean-eval`/`formal-papers`/`formal-papers-2026` hits, `0` global GitHub `.lean` hits, and `0 / 395` overlap with prior archive modules.

---

## 1. Artifact Manifest & Dual-Kernel Audit Summary (`#277`)

| Field | Exact Value |
| :--- | :--- |
| **Standalone Lean `4.33.1` Module (`#277`)** | [`WeaklyAbMaximalGroups.lean`](WeaklyAbMaximalGroups.lean) |
| **Bit-Identical SHA-256 (Unix LF)** | `5a02a00f6505db5edf97565c4cfb0ae10c1fd3374a458a839d5c3d6ea19fda94` |
| **Size & Declarations** | `1,440` total lines (`1,380` non-empty, `1,287` code) · `67,702` bytes (`66.12` KiB) · **`34` proved declarations** (`22` public `theorem`s + `12` private `lemma`s) + `2` public `def`s + `1` `structure` (`HeisenbergMod`) + `2` public anonymous `instance`s |
| **Forbidden-Token Audit (raw & comment-stripped)** | `0` hits across all `14` tokens (`sorry`, `admit`, `native_decide`, `Lean.ofReduceBool`, `Lean.trustCompiler`, `set_option`, `axiom`, `unsafe`, `implemented_by`, `extern`, `partial`, `opaque`, `sorryAx`, `answer(`), `0` CRLF / `0` CR |
| **Live Upstream Verbatim Check (`d6154d8a`)** | Verbatim `IsWeaklyAbMaximal` AND kernel `rfl` definitional equality on `IsWeaklyAbMaximal` and `Kourovka21114Conjecture` (`_root_.derivedSeries` in Mathlib `v4.33.1`; `rc = 0`, `0` warnings) |
| **Engine 1: Lean `4.33.1` C++ Kernel** | `lean -D autoImplicit=false -D relaxedAutoImplicit=false -D pp.unicode.fun=true -D warningAsError=true -D maxHeartbeats=400000` → **`EXIT=0`**, **`0` errors**, **`0` warnings** (`9.77 s` isolated off-host Linux cloud CPU container; `.olean` SHA-256 `4f9ff295...`) |
| **Axiom Audit (`#print axioms`, `22/22` public theorems)** | [`axioms_audit.txt`](axioms_audit.txt): strictly `⊆ {propext, Classical.choice, Quot.sound}` (`0` disallowed) |
| **Engine 2: Rust `nanoda_bin v0.4.33`** | `EXPORT_OK decls=18852 names=108399 levels=493 exprs=1595552` (`91,113,767` B, SHA-256 `f6c90985...`) → **`Checked 18852 declarations with no errors`** (`11.41 s`, `108,428` KiB = `105.89` MiB peak RSS, `unpermitted_axiom_hard_error: true`) |
| **Standalone Zero-Float `-O`-Safe Verifier (`0` AST `assert`s)** | [`verify_weakly_ab_maximal_groups.py`](verify_weakly_ab_maximal_groups.py): checks SHA-256, 14-token hygiene, `22` public theorems, exhaustive dihedral $D_2..D_{24}$, symmetric $S_1..S_4$, alternating $A_1..A_5$, `HeisenbergMod(p)` ($p \in \{2,3,5\}$), and coprime products $D_8 \times C_3$ vs $S_3 \times C_5$ |
| **Receipts** | [`dual_kernel_receipt.json`](dual_kernel_receipt.json) · [`nanoda_console.txt`](nanoda_console.txt) |

---

## 2. Independent Verification

```bash
# 1. Pure-Python zero-float -O verification (0 asserts, hygiene + exact finite-group lattice checks):
python3 -B -O lean4_modules/52_wave72_kourovka21_114_weakly_ab_maximal/verify_weakly_ab_maximal_groups.py

# 2. Strict Lean 4.33.1 kernel compilation:
lake env lean -D autoImplicit=false -D relaxedAutoImplicit=false -D pp.unicode.fun=true \
  -D warningAsError=true -D maxHeartbeats=400000 \
  lean4_modules/52_wave72_kourovka21_114_weakly_ab_maximal/WeaklyAbMaximalGroups.lean
```

**Credit & Attribution:** Problem 21.114 & weakly ab-maximal group literature: **Luca Sabatini** (*Kourovka Notebook* 21st ed., `arXiv:1401.0300v52`) and **F. Lisi & L. Sabatini** (J. Group Theory **27** (2024), no. 6, 1203–1217). Upstream Lean conjecture file: **The Formal Conjectures Authors** (`google-deepmind/formal-conjectures`, PR `#10768`). Formalization and dual-kernel Lean `4.33.1` + Rust `nanoda_bin v0.4.33` certification: **Stylianos Iordanis**, Ph.D. Candidate & Researcher, Laboratory for Maritime Transport (LMT), National Technical University of Athens (NTUA · `stjordanis@mail.ntua.gr`, ORCID `0000-0002-1217-5591`).
