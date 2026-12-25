# Wave-56 Pure-Kernel Lean `4.33.1` + Rust `nanoda_bin` Dual-Kernel Formalization of `WrittenOnTheWallII.GraphConjecture100`

> ## :warning: Honest Attribution & Epistemic Scope (`MATH-INV-01` & `MATH-INV-02`) — Read First
>
> - **Prior / Concurrent Informal Proof Attribution:** We explicitly credit **Kias Henry's** prior/concurrent informal proof on Zenodo, which resolves Written on the Wall II Conjecture 100 via maximum independent sets, crossing-edge double counting, and Cauchy–Schwarz / AM–GM.
> - **Our Verified Contribution (`Tier 1: Dual-Kernel Certified General Proof`):**
>   1. An **independent algebraic discriminant–sum-of-squares (SOS) rediscovery** that uniformly covers the entire finite-degree regime `2 ≤ α(G) ≤ 15` through a single exact polynomial identity (`8·E(s, M) = (4M + s³ - 4s² - 2s + 4)² - (s - 2)²(s²(s(s - 4) - 8) + 4) ≥ 0`) with strict `R`-term tie-breaking (`A²M(A - M)² = 128 > 0`) at the unique boundary point `(α(G), M) = (4, 2)`.
>   2. The **pure-kernel Lean `4.33.1` + independent zero-shared-code Rust `nanoda_bin v0.4.33` dual-verified machine-checked formalization** of the **exact verbatim upstream `formal-conjectures` statement** (`WrittenOnTheWallII.GraphConjecture100.conjecture100`, tagged `@[category research open, AMS 5]` with `sorry` upstream), achieving `0` errors, `0` warnings, `0` `sorry`, `0` `admit`, `0` `native_decide`, standard axioms only (`[propext, Classical.choice, Quot.sound]`), and **`Checked 14812 declarations with no errors`** in Rust `nanoda_bin`.

---

## 1. Artifact Manifest & Dual-Kernel Audit Summary

| Field | Exact Value |
| :--- | :--- |
| **Standalone Lean `4.33.1` Module (`#256`)** | [`GraphConjecture100.lean`](GraphConjecture100.lean) |
| **Bit-Identical SHA-256 (Unix LF)** | `06c596e49d0a252337b0725125b45a11d883912e22b6b3bb061bef826d02a10d` |
| **Size & Declarations** | `524` total lines (`502` non-empty lines, `474` code lines) · `27,790` bytes (`27.14` KiB) · **`10` proved declarations** (`1` public `theorem` + `9` private `lemma`s) + `2` public `def`s (`indepNeighborsCard`, `degreeL2Norm`) + `0` `abbrev` + `0` `instance` = `12` top-level declarations |
| **Forbidden-Token Audit (raw & comment-stripped)** | `0` `sorry`, `0` `admit`, `0` `native_decide`, `0` `Lean.ofReduceBool`, `0` `Lean.trustCompiler`, `0` `set_option`, `0` `axiom`, `0` `unsafe`, `0` `implemented_by` |
| **Engine 1: Lean `4.33.1` C++ Kernel** | `lake env lean -D autoImplicit=false -D relaxedAutoImplicit=false -D pp.unicode.fun=true -D maxHeartbeats=400000` → **`EXIT=0`**, **`0` errors**, **`0` warnings** (`75.29 s` independent Referee #61 re-check) |
| **Axiom Audit (`#print axioms`)** | [`axioms_audit.txt`](axioms_audit.txt): `'WrittenOnTheWallII.GraphConjecture100.conjecture100' depends on axioms: [propext, Classical.choice, Quot.sound]` (`0` disallowed axioms) |
| **NDJSON Transitive Proof-DAG Export** | `EXPORT_OK`: `14,812` declarations, `88,565` names, `335` levels, `1,137,249` exprs (`65,695,668` B = `62.65` MiB, SHA-256 `0c4470a4ec362b9cf05712935ca16d97525f4de6db61f9bbf85bbca27966f437`) |
| **Engine 2: Rust `nanoda_bin v0.4.33`** | **`Checked 14812 declarations with no errors`** (`EXIT=0`, `unpermitted_axiom_hard_error: true`, `permitted_axioms: ["propext", "Classical.choice", "Quot.sound"]`, `11.86 s` total / `0:11.32` inner wall time, `83,752` kB = `81.79` MiB peak RSS `<< 2,048` MiB cap; path-scrubbed log: [`nanoda_console.txt`](nanoda_console.txt)) |
| **Machine-Readable Receipt** | [`dual_kernel_receipt.json`](dual_kernel_receipt.json) |

*(Line-count note `R61-N1`: `GraphConjecture100.lean` has `502` non-empty lines and `524` total lines including `22` blank separator lines; repository CI counts total lines via `len(raw.splitlines())`, so archive totals increment by `+524`.)*

---

## 2. Verbatim Upstream `formal-conjectures` Encoding (Zero Proxies — `MATH-INV-02` PASS)

Both graph-invariant definitions and the theorem signature match Google DeepMind's `formal-conjectures` repository **character-for-character**:

- `SimpleGraph.indepNeighborsCard` (from `FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Independence.lean`):
  ```lean
  noncomputable def indepNeighborsCard (G : SimpleGraph α) (v : α) : ℕ :=
    (G.induce (G.neighborSet v)).indepNum
  ```
- `SimpleGraph.degreeL2Norm` (from `FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Degrees.lean`):
  ```lean
  noncomputable def degreeL2Norm (G : SimpleGraph α) [DecidableRel G.Adj] : ℝ :=
    Real.sqrt (∑ v, (G.degree v : ℝ) ^ 2)
  ```
- `WrittenOnTheWallII.GraphConjecture100.conjecture100` (from `FormalConjectures/WrittenOnTheWallII/GraphConjecture100.lean`, upstream `@[category research open, AMS 5]`):
  ```lean
  theorem conjecture100 (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected) :
      let maxL := (Finset.univ.image (indepNeighborsCard G)).max' (by simp)
      (G.indepNum : ℝ) ≤ ⌈((maxL : ℝ) + (1 / 2) * (degreeL2Norm Gᶜ : ℝ)) / 2⌉
  ```

---

## 3. Proof Architecture (`10` Proved Declarations)

Let $A := \alpha(G) = \text{G.indepNum}$, $M := \max_{v \in V} \alpha(N_G(v))$, and $S := \sum_{v \in V} \deg_{G^c}(v)^2$ so that $\text{degreeL2Norm}(G^c) = \sqrt{S}$.

| Declaration | Vis. | Mathematical Role |
| :--- | :--- | :--- |
| `isNIndepSet_le_indepNum` | `private lemma` | Bounds any $n$-element independent set cardinality by `H.indepNum` via `le_csSup`. |
| `exists_adj_of_connected` | `private lemma` | Connected + `Nontrivial α` guarantees every vertex has at least one neighbor. |
| `one_le_indepNeighborsCard` | `private lemma` | Establishes $1 \le \alpha(N_G(v))$ for every vertex $v$ (hence $1 \le M$). |
| `indepNeighborsCard_le_indepNum` | `private lemma` | Lifts any maximum independent set in $N_G(v)$ injectively to $G$, giving $M \le A$. |
| `inter_neighborFinset_card_le_indepNeighborsCard` | `private lemma` | For any independent set $I$ and vertex $w$, $|N_G(w) \cap I| \le \alpha(N_G(w)) \le M$. |
| `compl_degree_ge_on_rest` | `private lemma` | For $w \notin I$, $\deg_{G^c}(w) \ge |I| - |N_G(w) \cap I| \ge A - M$. |
| `compl_degree_ge_on_indep` | `private lemma` | For $u \in I$, $\deg_{G^c}(u) \ge (|I| - 1) + (|R| - |N_G(u) \cap R|)$ where $R = V \setminus I$. |
| `double_count_edges` | `private lemma` | Exact bipartite crossing-edge identity $\sum_{u \in I} |N_G(u) \cap R| = \sum_{w \in R} |N_G(w) \cap I|$. |
| `algebraic_core_small` | `private lemma` | Uniform discriminant-SOS closure of $4(A - 1) - 2M < \sqrt{S}$ for all $2 \le A \le 15$: sets $s = \sqrt{A} \in [\sqrt{2}, 4]$ and proves $8E(s, M) = (4M + s^3 - 4s^2 - 2s + 4)^2 - (s - 2)^2(s^2(s(s - 4) - 8) + 4) \ge 0$ since $s^2(s(s-4)-8)+4 \le -12 < 0$; strictly positive everywhere except $(A, M) = (4, 2)$, where the omitted $R$-sum $A^2 M (A - M)^2 = 128 > 0$ breaks the tie strictly. |
| **`conjecture100`** | **`public theorem`** | Reduces the ceiling inequality to $A - 1 < (M + \frac{1}{2}\sqrt{S}) / 2$; discharges $A \le 1$ from $M \ge 1$; applies double counting ($A \le rM$) + Cauchy–Schwarz over $I$ to get $A \cdot S \ge (A(A-1) + r(A-M))^2 + Ar(A-M)^2$; closes $A \ge 16$ via $S \ge A(A-1)^2 \ge 16(A-1)^2$, and $2 \le A \le 15$ via `algebraic_core_small`. |

---

## 4. Independent Verification

Inside any Lean `4.33.1` + Mathlib `v4.33.1` Lake project matching [`../lean-toolchain`](../lean-toolchain) and [`../lakefile.toml`](../lakefile.toml):

```bash
lake env lean -D autoImplicit=false -D relaxedAutoImplicit=false -D pp.unicode.fun=true \
  -D maxHeartbeats=400000 \
  lean4_modules/36_wave56_wowii_graph_conjecture_100/GraphConjecture100.lean
```

**Credit & Prior Art:** Conjecture: **E. DeLaVina**, *Written on the Wall II — Conjectures of Graffiti.pc* (WOWII #100). Upstream Lean statement: **The Formal Conjectures Authors** (`google-deepmind/formal-conjectures`). Prior/concurrent informal proof: **Kias Henry** (Zenodo). Independent algebraic discriminant-SOS rediscovery and pure-kernel Lean `4.33.1` + Rust `nanoda_bin v0.4.33` dual-kernel formalization: Stylianos Iordanis (NTUA, `stjordanis@mail.ntua.gr`, ORCID `0000-0002-1217-5591`).
