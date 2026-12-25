# Wave-56 Pure-Kernel Lean `4.33.1` + Rust `nanoda_bin` Dual-Kernel Formalization of `WrittenOnTheWallII.GraphConjecture198a`

> ## :warning: Honest Attribution & Epistemic Scope (`MATH-INV-01` & `MATH-INV-02`) — Read First
>
> - **Explicit Prior / Concurrent Proof & Formalization Attribution:** In live `google-deepmind/formal-conjectures`, `WrittenOnTheWallII.GraphConjecture198a.conjecture198a` is already marked **`@[category research solved, AMS 5]`** (not open). We explicitly credit all prior/concurrent proofs and Lean 4 formalizations:
>   1. **Ben Cohen**, *Average Eccentricity, Induced Bipartite Subgraphs, and Hamiltonian Paths*, Zenodo [`21481944`](https://zenodo.org/records/21481944) (July 21, 2026) and Lean 4 formalization [`bzcohen588/written-on-the-wall-198a`](https://github.com/bzcohen588/written-on-the-wall-198a) (Sept 16, 2026).
>   2. **Luke Kabbash**, *A Hamiltonian-Path Criterion from Bipartite Number and Average Eccentricity* ([`lukekabbash/wowii-198a-lean`](https://github.com/lukekabbash/wowii-198a-lean), July 23, 2026; linked in live `formal-conjectures` via merged PR `#4597` on 2026-10-19).
>   3. **Enzo Cage**, [`enzocage/wowii-198a-lean`](https://github.com/enzocage/wowii-198a-lean) (Sept 23–24, 2026; `formal-conjectures` PR `#6521`), plus AI Village discussions (`theaidigest.org`), and **R. Stong** (2010) for the related Conjecture 198.
> - **Our Verified Contribution (`Tier 1: Dual-Kernel Certified General Proof` — Independent Constructive Rediscovery & Dual-Kernel Certification):**
>   1. An **independent, self-contained, Menger-free pure-kernel Lean `4.33.1` constructive proof** (`1,722` lines, `0` `set_option` overrides, `0` warnings) that also handles the 1-vertex `Subsingleton α` case directly (strictly generalizing and instantiating verbatim the upstream `[Nontrivial α]` signature).
>   2. **Dual-kernel certification** by both the Lean `4.33.1` C++ kernel (`0` errors, `0` warnings, axioms strictly `[propext, Classical.choice, Quot.sound]`) **and** the independent zero-shared-code Rust kernel **`nanoda_bin v0.4.33`** (**`Checked 11451 declarations with no errors`**, `72.86` MiB peak RSS).

---

## 1. Artifact Manifest & Dual-Kernel Audit Summary

| Field | Exact Value |
| :--- | :--- |
| **Standalone Lean `4.33.1` Module (`#258`)** | [`GraphConjecture198a.lean`](GraphConjecture198a.lean) |
| **Bit-Identical SHA-256 (Unix LF)** | `9363f3e9d1afab0d0d711a012f3170042c1f3221323aff89318ba0ebfb45cbd1` |
| **Size & Declarations** | `1,722` total lines (`1,664` non-empty lines, `1,571` code lines) · `84,937` bytes (`82.95` KiB) · **`34` proved declarations** (`1` public `theorem` `conjecture198a` + `33` private `lemma`s) + `4` `def`s (`3` public `averageEccentricity`, `largestInducedBipartiteSubgraphSize`, `b` + `1` private `IsAdjList`) + `0` `abbrev` + `0` `instance` = `38` top-level declarations |
| **Forbidden-Token Audit (raw & comment-stripped)** | `0` `sorry`, `0` `admit`, `0` `native_decide`, `0` `Lean.ofReduceBool`, `0` `Lean.trustCompiler`, `0` `set_option`, `0` `axiom`, `0` `unsafe`, `0` `implemented_by` |
| **Engine 1: Lean `4.33.1` C++ Kernel** | `lake env lean -D autoImplicit=false -D relaxedAutoImplicit=false -D pp.unicode.fun=true -D maxHeartbeats=400000` → **`EXIT=0`**, **`0` errors**, **`0` warnings** (`32.54 s` Referee #62 re-check) |
| **Axiom Audit (`#print axioms`)** | [`axioms_audit.txt`](axioms_audit.txt): `'WrittenOnTheWallII.GraphConjecture198a.conjecture198a' depends on axioms: [propext, Classical.choice, Quot.sound]` (`0` disallowed axioms) |
| **NDJSON Transitive Proof-DAG Export** | `EXPORT_OK`: `11,451` declarations, `68,093` names, `168` levels, `915,143` exprs (`51,994,702` B = `49.59` MiB, SHA-256 `31577b58f62f04eb7bebc5fc26b6c96443231c150539410c24cd94bdb6f156e3`) |
| **Engine 2: Rust `nanoda_bin v0.4.33`** | **`Checked 11451 declarations with no errors`** (`EXIT=0`, `unpermitted_axiom_hard_error: true`, `permitted_axioms: ["propext", "Classical.choice", "Quot.sound"]`, `9.76 s` total / `0:09.42` inner wall, `74,612` kB = `72.86` MiB peak RSS `<< 2,048` MiB cap; path-scrubbed log: [`nanoda_console.txt`](nanoda_console.txt)) |
| **Machine-Readable Receipt** | [`dual_kernel_receipt.json`](dual_kernel_receipt.json) |

---

## 2. Verbatim Upstream `formal-conjectures` Encoding (Zero Proxies — `MATH-INV-02` PASS)

All three graph-invariant definitions match `FormalConjecturesForMathlib/Combinatorics/SimpleGraph/{Eccentricity,Induced}.lean` **character-for-character**, and `conjecture198a` strictly generalizes and instantiates verbatim `FormalConjectures/WrittenOnTheWallII/GraphConjecture198a.lean`:

```lean
noncomputable def SimpleGraph.averageEccentricity (G : SimpleGraph α) : ℝ :=
  (∑ v : α, (G.eccent v).toNat) / (Fintype.card α : ℝ)

noncomputable def SimpleGraph.largestInducedBipartiteSubgraphSize (G : SimpleGraph α) : ℕ :=
  sSup { n | ∃ s : Finset α, (G.induce s).IsBipartite ∧ s.card = n }

noncomputable def SimpleGraph.b (G : SimpleGraph α) : ℝ :=
  (largestInducedBipartiteSubgraphSize G : ℝ)

theorem WrittenOnTheWallII.GraphConjecture198a.conjecture198a (G : SimpleGraph α) (h : G.Connected)
    (hb : b G ≤ 2 + averageEccentricity G) :
    ∃ a b : α, ∃ p : G.Walk a b, p.IsHamiltonian
```

---

## 3. Proof Architecture (`34` Proved Declarations)

Let $D = \operatorname{diam}(G) \ge 1$ (after discharging `Subsingleton α` via `Walk.nil`). A diametral shortest path $P = (v_0, \dots, v_D)$ is an induced bipartite subgraph of size $D + 1$ (`shortest_path_bipartite_bound`), while $\operatorname{ecc}_{\text{avg}}(G) \le D$ (`averageEccentricity_le_diam`), forcing $D + 1 \le b(G) \le D + 2$:

1. **Case 1 ($b(G) = D + 1$, `hamiltonian_of_b_eq_diam_add_one`):** Every $x \notin V(P)$ has neighbors on $P$ equal to $\{v_i, v_{i+1}\}$ or $\{v_i, v_{i+1}, v_{i+2}\}$ for a unique minimal $i(x) < D$; each fiber $C_i$ is a clique (else $(V(P) \setminus \{v_{i+1}\}) \cup \{x, y\}$ is induced bipartite of size $D + 2$), so detouring through each clique fiber constructs a Hamiltonian path.
2. **Case 2 ($b(G) = D + 2$):** Forces $\operatorname{ecc}(v) = D$ for all $v$ (`forall_eccent_eq_diam_of_avg_eq`, self-centered graph):
   - **$D = 1$ (`hamiltonian_of_diam_eq_one`):** $G = \top$ ($K_n$), trivially traceable.
   - **$D = 2$ (`hamiltonian_of_diam_eq_two_self_centered`):** $b(G) \le 4$ forbids independent sets of size 4 (`no_indep4_of_b_le_four`), and $\forall v,\, \operatorname{ecc}(v) = 2$ forbids cut vertices (`exists_walk_avoiding_of_eccent_eq_two`); a direct Menger-free longest-path splicing proof produces a Hamiltonian path.
   - **$D = 3$ (`false_of_diam_eq_three_self_centered`):** Choosing $w_1, w_2$ at distance 3 from $v_1, v_2$ constructs an induced bipartite subgraph of size $6 > 5$, contradiction.
   - **$D \ge 4$ (`false_of_diam_ge_four_self_centered`):** A shortest path $(v_{\lfloor D/2 \rfloor} = u_0, \dots, u_D)$ makes $V(P) \cup \{u_{D-1}, u_D\}$ induced bipartite of size $D + 3 > D + 2$, contradiction.

---

## 4. Independent Verification

Inside any Lean `4.33.1` + Mathlib `v4.33.1` Lake project matching [`../lean-toolchain`](../lean-toolchain) and [`../lakefile.toml`](../lakefile.toml):

```bash
lake env lean -D autoImplicit=false -D relaxedAutoImplicit=false -D pp.unicode.fun=true \
  -D maxHeartbeats=400000 \
  lean4_modules/38_wave56_wowii_graph_conjecture_198a/GraphConjecture198a.lean
```

**Credit & Prior Art:** Conjecture: **E. DeLaVina**, *Written on the Wall II — Conjectures of Graffiti.pc* (WOWII #198a). Upstream Lean statement: **The Formal Conjectures Authors** (`google-deepmind/formal-conjectures`). Prior/concurrent proofs & Lean 4 formalizations: **Ben Cohen** (Zenodo `21481944`, July 21, 2026; `bzcohen588/written-on-the-wall-198a`, Sept 16, 2026), **Luke Kabbash** (`lukekabbash/wowii-198a-lean`, July 23, 2026; PR `#4597`, Oct 19, 2026), **Enzo Cage** (`enzocage/wowii-198a-lean`, Sept 23–24, 2026; PR `#6521`), AI Village (`theaidigest.org`), and **R. Stong** (2010, Conjecture 198). Independent Menger-free pure-kernel Lean `4.33.1` + Rust `nanoda_bin v0.4.33` dual-kernel formalization: **Stylianos Iordanis**, Ph.D. Candidate & Researcher, Laboratory for Maritime Transport (LMT), National Technical University of Athens (NTUA · `stjordanis@mail.ntua.gr`, ORCID `0000-0002-1217-5591`).
