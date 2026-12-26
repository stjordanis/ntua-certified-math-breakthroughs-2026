# Wave-57 Deterministic Dual-Kernel Lean `4.33.1` + Rust `nanoda_bin` Proof of the Axenovich–Clemen Cliques Conjecture (`Erdos811.erdos_811.variants.cliques_conjecture`)

> ## :warning: Honest Attribution & Epistemic Scope (`MATH-INV-01` & `R64`) — Read First
>
> - **No World-First Claim for Resolving Conjecture 1.3 Itself — Explicit Prior-Art Credit (`R65-B1`):** Although `Erdos811.erdos_811.variants.cliques_conjecture` remains marked **`@[category research open, AMS 5]`** on live `google-deepmind/formal-conjectures` (`main` `dcfa7ca3`, verified `2026-12-26T02:07:31Z`) with `0` upstream PRs, our Hostile Referee #65 R64 GitHub-wide & literature audit identified prior solutions to **Axenovich–Clemen Conjecture 1.3** ($\forall q \ge 4$):
>   1. **Kenta Kitamura** ([`KitaKen1/erdos-811-lean`](https://github.com/KitaKen1/erdos-811-lean), created **`2026-09-15T03:21:55Z`**; [`erdosproblems.com/forum/thread/811#post-9045`](https://www.erdosproblems.com/forum/thread/811#post-9045); [`google-deepmind/formal-conjectures#956`](https://github.com/google-deepmind/formal-conjectures/issues/956)) — **earliest public proof and single-kernel Lean 4 formalization** (`Lean 4.27.0` / `4.34.0-rc1`) using pre-`formal-conjectures` custom definitions (`CompleteEdgeColoring`), `250+` staged LRAT certificate files + `maxHeartbeats 0` for $q = 9$ ($K_{73}$), and non-constructive first-moment probabilistic pairing of cyclic distance classes on $K_{4m+1}$ for $q \ge 12$.
>   2. **Ansatz / Junyi Zhang, Eric Hanchen Jiang, Terence Tao, Wei Wang et al.** ([`uclanlp/continual-graph-memory`](https://github.com/uclanlp/continual-graph-memory), `2026-09-25`; [`arXiv:2610.02945`](https://arxiv.org/abs/2610.02945), Oct 2 / Nov 6, 2026, Appendix B / Supp. Note 9) — companion mathematical report proving the same 3-regime $R_q \in \{m+1, 2m+1, 4m+1\}$ construction via random cyclic-distance pairing for $q \ge 12$ (no Lean formalization).
>   3. **Foundational & Partial Results:** **Erdős & Tuza** (*Ann. Discrete Math.* 55 (1993), 81–88); **Axenovich & Clemen** (*J. Graph Theory* 106 (2024), 57–66, [`arXiv:2209.13867`](https://arxiv.org/abs/2209.13867), odd $m = \binom{q}{2}$ for $q \ge 10$, $q \equiv 2, 3 \pmod 4$, and density-1 cliques); **Clemen & Wagner** (*Electron. J. Combin.* 30 (2023), P3.17, [`arXiv:2303.15476`](https://arxiv.org/abs/2303.15476), $q = 4$ on $K_{13^k}$) formalized in Lean 4 by **Gonzalo Olivares Velázquez** ([`GurdjieffTrader/lean-aportes`](https://github.com/GurdjieffTrader/lean-aportes), `PALOMAR-2026-12-19-000293`, linked in `formal-conjectures` PR `#10891`); **`6l5uar`** ([`6l5uar/erdos-811`](https://github.com/6l5uar/erdos-811), Zenodo `10.5281/zenodo.24894621`, Dec 2026, Lean 4 exclusions for $q \ge 10$); and **Samson Fraser** ([`samsonmaximus/c6-proof`](https://github.com/samsonmaximus/c6-proof), Zenodo `10.5281/zenodo.24987537`, Dec 8, 2026, Lean exclusions for $q \in \{5, 6\}$).
> - **Our Genuine Verified Contributions (`Tier 1: Dual-Kernel Certified General Proof`):**
>   1. **New Constructive Deterministic Universal Quadratic Coloring `sqColor` on $(\mathbb{Z}/(m-1)\mathbb{Z})^2$ ($N = (m-1)^2$, All $q \ge 6$):** Replaces non-constructive probabilistic pairing on $K_{4m+1}$ ($q \ge 12$), parity case-splits ($q \in \{6,7,10,11\}$ vs $q \in \{8,9\}$), and `250+` staged LRAT files ($q = 9$) with a single explicit 3-line deterministic coloring handling **both even and odd $m = \binom{q}{2}$ uniformly**, closing **all $q \ge 8$ analytically** in 150 lines of elementary Sidon-sum difference counting (`sidon_sum_card_bound`: $q^2 - 9q + 10 \le 0$) and $q \in \{6, 7\}$ via tiny kernel `decide` sublist DFS checks — all in **one self-contained `2,078`-line file** with `0` `set_option` overrides and `0` external certificates.
>   2. **First Formalization of the Official Verbatim `google-deepmind/formal-conjectures` Target `Erdos811.erdos_811.variants.cliques_conjecture`:** Proves the exact verbatim declaration from `FormalConjectures/ErdosProblems/811.lean` (added Dec 17, 2026 in PR `#8423`; still `@[category research open, AMS 5]` on live `main` `dcfa7ca3`), definitionally equal (`rfl`) on Mathlib `SimpleGraph.TopEdgeLabeling`, `SimpleGraph.Copy`, and `SimpleGraph.IsRainbow`.
>   3. **First Zero-Shared-Code Dual-Kernel Certification (Pure-Kernel Lean `4.33.1` + Rust `nanoda_bin v0.4.33`):** `EXPORT_OK decls=10318 names=63349 levels=319 exprs=846087` → **`Checked 10318 declarations with no errors`** (`15.12 s`, `372.02` MiB peak RSS `<< 2,048` MiB cap; bit-identical NDJSON SHA-256 `b8b4e4cb...`).
> - **Main Classification Remains OPEN:** Full graph classification in Erdős Problem #811 (`Erdos811.erdos_811`) remains **strictly OPEN**.

---

## 1. Proof Architecture (`sqColor` Universal Quadratic Coloring + Lexicographic Blow-Up)

1. **Binary Lexicographic Blow-Up (`lexProd`, `not_hasRainbowProperty_of_base`):** Iterated lexicographic products of any single balanced $m$-coloring of $K_N$ ($N \ge 2$, $N \equiv 1 \pmod m$, $m = \binom{q}{2}$) avoiding rainbow $K_q$ yield balanced rainbow-$K_q$-free $m$-colorings of $K_{N^k}$ ($N^k \equiv 1 \pmod m$) for arbitrarily large $k$, refuting `HasRainbowProperty (⊤ : SimpleGraph (Fin q))`.
2. **Universal Deterministic Quadratic Coloring `sqColor` on $\mathbb{Z}/p\mathbb{Z} \times \mathbb{Z}/p\mathbb{Z}$ ($p = m - 1$, All $q \ge 6$):**
   Color distinct $(x_1, y_1), (x_2, y_2) \in (\mathbb{Z}/p\mathbb{Z})^2$ ($N = p^2 = (m-1)^2 \equiv 1 \pmod m$) using $(\mathbb{Z}/p\mathbb{Z}) \oplus \mathrm{Unit}$ ($p + 1 = m$ colors) by $\mathrm{inl}(2x_1)$ if $x_1 = x_2$, $\mathrm{inr}(())$ if $x_1 \ne x_2 \land y_1 = y_2$, and $\mathrm{inl}(x_1 + x_2)$ if $x_1 \ne x_2 \land y_1 \ne y_2$.
   - **Parity-Free Exact Balancedness (`sqColor_balanced`):** Every vertex has exact degree $p - 1 = (p^2 - 1)/m$ in every color regardless of whether $m$ is even or odd, because $x_1 + x_2 = 2x_1 \iff x_2 = x_1$ by additive cancellation in every ring $\mathbb{Z}/p\mathbb{Z}$.
   - **Analytical Closure for All $q \ge 8$ (`sidon_sum_card_bound`, `not_hasRainbowProperty_ge_eight`):** Any rainbow $K_q$ projects injectively to $\mathbb{Z}/p\mathbb{Z}$ with at most one $\mathrm{inr}(())$ edge; deleting one endpoint leaves a $(q - 1)$-element weak Sidon-sum subset $B \subseteq \mathbb{Z}/p\mathbb{Z}$. Partitioning $B.\mathrm{offDiag}$ by nonzero difference $\delta$ proves $|B|(|B| - 1) \le p + 2|B|$, yielding $q^2 - 9q + 10 \le 0$, impossible for $q \ge 8$.
   - **Certified Kernel Closure for $q = 6$ ($p = 14$) & $q = 7$ ($p = 20$):** Translation + $(\mathbb{Z}/p\mathbb{Z})^\times$ unit scaling + `noAlmostSidonSkip_sound` pure-kernel `decide`.
3. **Explicit Finite Base Colorings for $q = 4$ ($K_{13}$) & $q = 5$ ($K_{21}$):** Explicit balanced $6$-coloring of $K_{13}$ (degree `2`) and $\mathbb{Z}_7$-invariant 3-partite balanced $10$-coloring of $K_{21}$ (degree `2`), certified rainbow-free via `noRainbowCliqueSkip_sound` in pure kernel `decide`.

---

## 2. Artifact Manifest & Dual-Kernel Audit Summary (`#267`)

| Field | Exact Value |
| :--- | :--- |
| **Standalone Lean `4.33.1` Module (`#267`)** | [`Erdos811CliquesConjecture.lean`](Erdos811CliquesConjecture.lean) |
| **Bit-Identical SHA-256 (Unix LF)** | `0c2690bb5667b633ff1ba52f56721262bd90166a73d4f2af0a41d19c1eb3e787` |
| **Size & Declarations** | `2078` total lines (`1969` non-empty, `1877` code) · `104,289` bytes (`101.84` KiB) · **`58` proved declarations** (`7` public `theorem`s + `51` private `lemma`s) + `26` `def`s (`15` public + `11` private) + `0` `abbrev` + `0` `instance` |
| **Forbidden-Token Audit (raw & comment-stripped)** | `0` hits across all `13` tokens (`sorry`, `admit`, `native_decide`, `Lean.ofReduceBool`, `Lean.trustCompiler`, `set_option`, `axiom`, `unsafe`, `implemented_by`, `extern`, `partial`, `opaque`, `sorryAx`) |
| **Gate 1: Live Upstream Verbatim Check (`dcfa7ca3`)** | `SimpleGraph.IsRainbow`, `Erdos811.IsBalanced`, & `Erdos811.HasRainbowProperty` proved definitionally equal by `rfl`; `Erdos811.erdos_811.variants.cliques_conjecture` matches upstream verbatim (`21.46 s`, `rc = 0`) |
| **Engine 1: Lean `4.33.1` C++ Kernel** | `lake env lean -D autoImplicit=false -D relaxedAutoImplicit=false -D pp.unicode.fun=true -D warningAsError=true -D maxHeartbeats=400000` → **`EXIT=0`**, **`0` errors**, **`0` warnings** (`76.69 s` isolated Referee #65 re-check) |
| **Axiom Audit (`#print axioms`, `7/7` public theorems)** | [`axioms_audit.txt`](axioms_audit.txt): strictly `[propext, Classical.choice, Quot.sound]` |
| **Engine 2: Rust `nanoda_bin v0.4.33`** | `EXPORT_OK decls=10318 names=63349 levels=319 exprs=846087` (`47,920,564` B, bit-identical SHA-256 `b8b4e4cb05b583d5e30ef73d1f600ec23b2b65f5d663ee6912ca4f1b750e53a9`) → **`Checked 10318 declarations with no errors`** (`15.12 s` / `0:14.83` wall, `372.02` MiB RSS) |
| **Receipts** | [`dual_kernel_receipt.json`](dual_kernel_receipt.json) · [`nanoda_console.txt`](nanoda_console.txt) |

---

## 3. Independent Verification

```bash
lake env lean -D autoImplicit=false -D relaxedAutoImplicit=false -D pp.unicode.fun=true \
  -D maxHeartbeats=400000 \
  lean4_modules/42_wave57_erdos811_axenovich_clemen_cliques/Erdos811CliquesConjecture.lean
```

**Credit & Prior Art:** Problem & conjecture: **Paul Erdős & Zsolt Tuza** (1993), **Maria Axenovich & Felix Christian Clemen** (*J. Graph Theory* 2024, `arXiv:2209.13867`), **Felix Christian Clemen & Adam Zsolt Wagner** (*Electron. J. Combin.* 2023, `arXiv:2303.15476`). Upstream Lean statement: **The Formal Conjectures Authors** (`google-deepmind/formal-conjectures`, PR `#8423`). Prior all-cliques proofs & partial Lean formalizations: **Kenta Kitamura** (`KitaKen1/erdos-811-lean`, Sept 15, 2026), **Ansatz / Junyi Zhang, Eric Hanchen Jiang, Terence Tao, Wei Wang et al.** (`arXiv:2610.02945`, Oct 2, 2026), **`6l5uar`** (`6l5uar/erdos-811`, Dec 2026), **Samson Fraser** (`samsonmaximus/c6-proof`, Dec 8, 2026), and **Gonzalo Olivares Velázquez** (`GurdjieffTrader/lean-aportes`, `PALOMAR-2026-12-19-000293`, Dec 19, 2026). Deterministic `sqColor` $(\mathbb{Z}/(m-1)\mathbb{Z})^2$ proof + pure-kernel Lean `4.33.1` + first zero-shared-code Rust `nanoda_bin v0.4.33` dual-kernel formalization of verbatim `Erdos811.erdos_811.variants.cliques_conjecture`: **Stylianos Iordanis**, Ph.D. Candidate & Researcher, Laboratory for Maritime Transport (LMT), National Technical University of Athens (NTUA · `stjordanis@mail.ntua.gr`, ORCID `0000-0002-1217-5591`).
