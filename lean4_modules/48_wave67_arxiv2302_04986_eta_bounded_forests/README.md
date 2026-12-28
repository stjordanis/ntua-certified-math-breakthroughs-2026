# Wave-67 Dual-Kernel Lean `4.33.1` + Rust `nanoda_bin` Tier-2 Structural Hitting-Number Theory, Edgeless & Star Forest Families, and Seinsche Cograph Perfection for Hajebi–Li–Spirkl `$\eta$`-Boundedness (`arXiv:2302.04986`)

> ## :warning: Strict Epistemic Classification (`MATH-INV-01` & 6-Channel R65+ Novelty) — Read First
>
> - **Tier 2 Structural & Infinite-Family Advance — The General Hajebi–Li–Spirkl Forest `$\eta$`-Boundedness Conjecture Remains STRICTLY OPEN:** This module (`#273`, namespace `Arxiv.«2302.04986».Track11`) does **NOT** resolve Conjecture 1.8 of Sepehr Hajebi, Yanjia Li, and Sophie Spirkl (`Arxiv.«2302.04986».eta_bounded_of_isAcyclic`) for arbitrary forests $H$. Instead, it delivers a **100% 6-channel R65+-clean, world-first dual-kernel machine-checked Lean `4.33.1` + zero-shared-code Rust `nanoda_bin v0.4.33` Tier-2 certification** (`20` public theorems, `33` total proved declarations, `0` `sorry`, `0` `native_decide`, `0` `set_option`, `0` third-party Lean 4 formalizations of `arXiv:2302.04986` anywhere on GitHub):
>   1. **Verbatim Definitional Alignment & General-Graph Hitting-Number Theory (`eta_eq_zero_of_isEmpty`, `eta_pos_of_nonempty`, `eta_le_card`, `eta_le_card_sub_indepNum_add_one`, `isHittingSet_closedNeighborhood`, `eta_le_degree_add_one`, `eta_le_minDegree_add_one`, `eta_le_cliqueNum_of_clique_cover`, `isEtaBoundedBy_of_isIndContained`):** Certifies exact `variable`-elaborated kernel `rfl` alignment with `IsHittingSet`, `eta`, `IsEtaBoundedBy`, and `eta_bounded_of_isAcyclic` (`R69-F1`), proves the stability-complement bound $\eta(G) \le |V| - \alpha(G) + 1$, proves the **Closed-Neighborhood Hitting Theorem** ($N_G[v] = \{v\} \cup N_G(v)$ meets every maximum stable set of $G$, yielding $\eta(G) \le \delta(G) + 1$), proves the **Universal Clique-Cover Perfection Bound** ($\bar{\chi}(G) \le \alpha(G) \implies \eta(G) \le \omega(G)$), and proves induced-subgraph monotonicity of `IsEtaBoundedBy`.
>   2. **Pure-Kernel Erdős–Szekeres Subset Bound & Two Infinite Forest Families (`erdos_szekeres_subset_bound`, `eta_bounded_edgeless`, `eta_bounded_starGraph`):** Proves $|U| + 1 \le \binom{a + b}{a}$ on subsets avoiding $a$-independent sets and $b$-cliques, resolving `eta_bounded_of_isAcyclic` unconditionally for **all edgeless forests** `⊥ : SimpleGraph W` ($f(k) = \binom{|W| + k + 1}{|W|}$) and **all star forests** `SimpleGraph.starGraph r` ($K_{1, t}$, covering $K_1, K_2, P_3 = K_{1, 2}$, the claw $K_{1, 3}$, and all $K_{1, t}$ with $f(k) = \binom{|W| - 1 + k}{|W| - 1}$).
>   3. **Seinsche's Cograph Dichotomy (1974), Cograph Perfection, Sharp Linear $P_4$ Resolution & Global Tightness (`pathFour_isAcyclic`, `seinsche_cograph_bipartition`, `seinsche_disconnected_or_compl_disconnected`, `exists_clique_cover_of_pathFour_free`, `eta_le_cliqueNum_of_pathFour_free`, `eta_bounded_pathFour`, `exists_pathFour_free_eta_eq_cliqueNum`):** Using the self-complementarity involution $P_4^c \cong P_4$, proves Seinsche's 1974 theorem on `SimpleGraph` (every subset $U$ with $|U| \ge 2$ in a $P_4$-free graph splits into a nonempty anti-join or complete join, so $\neg G.\mathrm{Connected} \vee \neg G^c.\mathrm{Connected}$), proves **Cograph Perfection** ($\bar{\chi}(G) \le \alpha(G)$) by strong induction along Seinsche bipartitions, deduces the sharp linear bound $\eta(G) \le \omega(G)$ (`IsEtaBoundedBy pathFour id`), and proves global optimality $\eta(K_k) = \omega(K_k) = k$ for every $k \in \mathbb{N}$.
> - **Scholarly Literature & Honest Ecosystem Attribution (`2026-12-28`, `0` Third-Party Lean 4 Formalizations of `arXiv:2302.04986` Worldwide):**
>   - **P. Erdős & G. Szekeres**, *A combinatorial problem in geometry*, *Compositio Math.* 2 (1935), 463–470 (binomial Ramsey theorem).
>   - **D. Seinsche**, *On a property of the class of $n$-colorable graphs*, *J. Combin. Theory Ser. B* 16 (1974), 191–193 ($P_4$-free cograph decomposition).
>   - **Sepehr Hajebi, Yanjia Li, & Sophie Spirkl**, *Hitting all maximum stable sets in $P_5$-free graphs*, [`arXiv:2302.04986`](https://arxiv.org/abs/2302.04986) (2023) / *J. Combin. Theory Ser. B* 165 (2024), 142–163 (Conjecture 1.8).
>   - **Live Upstream & Ecosystem Note:** `FormalConjectures/Arxiv/2302.04986/HittingMaximumStableSets.lean` remains `@[category research open, AMS 5]` on live `google-deepmind/formal-conjectures` `main` (`017f9f77`, `2026-12-28`; untouched since addition PR `#10058`), with `0` proof/bound PRs on `formal-conjectures`, `0` PRs/files on `lefttosolve2/open-math-agents`, and `0` third-party Lean 4 formalizations of `IsHittingSet`, `eta`, `IsEtaBoundedBy`, or `eta_bounded_of_isAcyclic` anywhere on GitHub (while noting transparently that classical 1974 Seinsche cograph decomposition and 1935 Erdős–Szekeres Ramsey bounds, proved here directly from scratch on Mathlib's `SimpleGraph`, have also been formalized independently in general cograph/Ramsey libraries including `google-deepmind/formal-papers` `Cograph.lean`, `LeanPool/lean-pool` `CographDecomposition.lean`, `google-deepmind/superhuman`, and `lefttosolve2/open-math-agents` `Erdos61`/`Erdos82`).

---

## 1. Artifact Manifest & Dual-Kernel Audit Summary (`#273`)

| Field | Exact Value |
| :--- | :--- |
| **Standalone Lean `4.33.1` Module (`#273`)** | [`EtaBoundedForests.lean`](EtaBoundedForests.lean) |
| **Bit-Identical SHA-256 (Unix LF)** | `ad05a1b70f33aba88b20912cc4d17c3f345570abddcc611ccf15cb80df283d56` |
| **Size & Declarations** | `1,167` total lines (`1,108` non-empty, `1,007` code) · `61,337` bytes (`59.90` KiB) · **`33` proved declarations** (`20` public `theorem`s + `13` private `lemma`s) + `6` `def`s (`5` public + `1` private) + `0` `instance`s |
| **Forbidden-Token Audit (raw & comment-stripped)** | `0` hits across all `14` tokens (`sorry`, `admit`, `native_decide`, `Lean.ofReduceBool`, `Lean.trustCompiler`, `set_option`, `axiom`, `unsafe`, `implemented_by`, `extern`, `partial`, `opaque`, `sorryAx`, `answer(`), `0` CRLF / `0` CR |
| **Gate 2: Live Upstream Verbatim Check (`017f9f77`, `R69-F1`)** | Exact `variable`-elaborated binder match AND independent kernel `rfl` definitional equality on `IsHittingSet`, `eta`, `IsEtaBoundedBy`, and `eta_bounded_of_isAcyclic`, plus direct instantiations (`15.92 s`, `rc = 0`) |
| **Engine 1: Lean `4.33.1` C++ Kernel** | `lake env lean -D autoImplicit=false -D relaxedAutoImplicit=false -D pp.unicode.fun=true -D warningAsError=true -D maxHeartbeats=400000` → **`EXIT=0`**, **`0` errors**, **`0` warnings** (`28.93 s` / `27.87 s` cold Referee #69 rebuild; bit-identical `.olean` SHA-256 `bd2b00dd...`) |
| **Axiom Audit (`#print axioms`, `20/20` public theorems)** | [`axioms_audit.txt`](axioms_audit.txt): strictly `⊆ {propext, Classical.choice, Quot.sound}` (`0` disallowed) |
| **Engine 2: Rust `nanoda_bin v0.4.33`** | `EXPORT_OK decls=7982 names=50771 levels=146 exprs=629568` (`36,092,276` B, SHA-256 `5fa11ae0...`) → **`Checked 7982 declarations with no errors`** (`0:02.45` wall, `54.07` MiB peak RSS `<< 2,048` MiB cap, `unpermitted_axiom_hard_error: true`) |
| **Standalone `-O`-Safe Verifier (`0` AST `assert`s)** | [`verify_eta_bounded_forests.py`](verify_eta_bounded_forests.py): checks SHA-256, 14-token hygiene, `20` public theorems, and exhaustive combinatorial verification across all `1,099` labeled simple graphs on $1 \le n \le 5$ vertices (`535` $P_4$-free cographs, `840` claw-free graphs) |
| **Receipts** | [`dual_kernel_receipt.json`](dual_kernel_receipt.json) · [`nanoda_console.txt`](nanoda_console.txt) |

---

## 2. Independent Verification

```bash
# 1. Pure-Python -O verification (0 asserts, hygiene + exhaustive 1,099-graph combinatorial checks):
python3 -B -O lean4_modules/48_wave67_arxiv2302_04986_eta_bounded_forests/verify_eta_bounded_forests.py

# 2. Strict Lean 4.33.1 kernel compilation:
lake env lean -D autoImplicit=false -D relaxedAutoImplicit=false -D pp.unicode.fun=true \
  -D warningAsError=true -D maxHeartbeats=400000 \
  lean4_modules/48_wave67_arxiv2302_04986_eta_bounded_forests/EtaBoundedForests.lean
```

**Credit & Attribution:** Conjecture & classical graph-theory literature: **Sepehr Hajebi, Yanjia Li, & Sophie Spirkl** (`arXiv:2302.04986`, 2023 / *J. Combin. Theory Ser. B* 2024), **D. Seinsche** (*J. Combin. Theory Ser. B* 1974), and **P. Erdős & G. Szekeres** (*Compositio Math.* 1935). Upstream Lean conjecture file: **The Formal Conjectures Authors** (`google-deepmind/formal-conjectures`, PR `#10058`). Closed-neighborhood & clique-cover hitting-number bounds, star/edgeless forest & Seinsche cograph perfection proofs, and dual-kernel Lean `4.33.1` + Rust `nanoda_bin v0.4.33` certification: **Stylianos Iordanis**, Ph.D. Candidate & Researcher, Laboratory for Maritime Transport (LMT), National Technical University of Athens (NTUA · `stjordanis@mail.ntua.gr`, ORCID `0000-0002-1217-5591`).
