# Wave-57 Independent Dual-Kernel Lean `4.33.1` + Rust `nanoda_bin` Disproof of Matt DeVos's Rainbow Directed Cycle Question (`SandsSauerWoodrow.sands_sauer_woodrow.variants.rainbow_cycle`)

> ## :warning: Honest Attribution & Epistemic Scope (`MATH-INV-01` & `R64`) — Read First
>
> - **No World-First Claim for the Refutation Itself — Explicit Prior-Art Credit:** Although `SandsSauerWoodrow.sands_sauer_woodrow.variants.rainbow_cycle` remains marked **`@[category research open, question, AMS 5]`** on live `google-deepmind/formal-conjectures` (`main` `b8e02458`, `2026-12-25T09:29:01Z`) with `0` upstream PRs and `0` Open Problem Garden comments, our live Hostile Referee #64 GitHub-wide code audit identified **two prior public single-kernel Lean 4 refutations** of the exact same statement using an isomorphic 6-vertex, 4-coloured tournament:
>   1. **Jose Antonio Ponce Cerón** ([`jose-ponce-1/ssw-rainbow-cycle-lean`](https://github.com/jose-ponce-1/ssw-rainbow-cycle-lean), created **`2026-12-24T15:47:39Z`**, Lean `4.36.0`) — **earliest public Lean 4 refutation found** (explicit isomorphism from our witness: `vperm = (1, 3, 0, 2, 5, 4)`, `cperm = (3, 0, 2, 1)`).
>   2. **`AccelerateHumanity/open-math-swarm`** ([`results/SandsSauerWoodrow-sands-sauer-woodrow-variants-rainbow-cycle/`](https://github.com/AccelerateHumanity/open-math-swarm/tree/fb800ff3ed544fe1ba0cde8eaec08bb3a7523684/results/SandsSauerWoodrow-sands-sauer-woodrow-variants-rainbow-cycle), commit `2cf26efe`, **`2026-12-25T07:06:22Z`**) — independent single-kernel Lean 4 refutation explicitly crediting Jose Antonio Ponce Cerón (explicit isomorphism from our witness: `vperm = (4, 0, 3, 5, 2, 1)`, `cperm = (3, 1, 0, 2)`).
>   3. **Earlier appearances of the tournament isomorphism class** (without remark on longer rainbow cycles): [`vibemathing/problem-opg-1808-monochromatic-reachability#8`](https://github.com/vibemathing/problem-opg-1808-monochromatic-reachability/pull/8) (`2026-09-06`) and **K. Buehler** ([`kbuehler17/ssw-four-colours-lean`](https://github.com/kbuehler17/ssw-four-colours-lean), `PALOMAR-2026-12-21-000079`, `2026-12-20`), differing in **exactly 1 arc colour** from **Galeana-Sánchez & Rojas-Monroy** (`2004`, whose `FourColours.G` contains the rainbow directed 4-cycle `0 →₀ 1 →₁ 2 →₃ 5 →₂ 0`).
> - **Our Verified Contribution (`Tier 1: Dual-Kernel Certified General Disproof`):**
>   1. **Independent pure-kernel bitmask-closed Lean `4.33.1` formalization** (`321` L, `13` proved declarations, `0` `sorry`, `0` `admit`, `0` `native_decide`, `0` `set_option`, `0` errors, `0` warnings, `#print axioms` strictly `[propext, Classical.choice, Quot.sound]`, verbatim upstream `rfl` definitional type-equality verified against live `b8e02458`).
>   2. **First zero-shared-code dual-kernel certification via Rust `nanoda_bin v0.4.33`:** `EXPORT_OK decls=4086 names=26669 levels=71 exprs=283393` → **`Checked 4086 declarations with no errors`** (`1.44 s`, `39.59` MiB peak RSS; bit-identical NDJSON SHA-256 `bed99fc2...`).
> - **Strict `MATH-INV-01` Epistemic Separation (`R64-B3`):**
>   - **Tier 1 (Dual-Kernel Lean `4.33.1` + Rust `nanoda_bin`):** The `n = 6, C = 4` counterexample refuting `SandsSauerWoodrow.sands_sauer_woodrow.variants.rainbow_cycle`.
>   - **Separate Computational SAT Evidence (NOT formalized in Lean):** Independent `kissat` verification without symmetry breaking confirmed `n = 5, C = 4` is `UNSATISFIABLE` (`1.56 s` forbidding rainbow 3-cycles; `1.71 s` forbidding rainbow 3- and 4-cycles), establishing computationally that `n = 6` is vertex-minimal for `C = 4`.
>   - **Original 3-Colour Conjecture Remains OPEN:** The classical 3-colour Sands–Sauer–Woodrow problem (`SandsSauerWoodrow.sands_sauer_woodrow`) is unaffected and remains **strictly OPEN**.
> - *(Referee #64 Remediation Note `R64-B1`/`R64-B2`/`R64-B3`: Pass 1 caught prior GitHub Lean 4 refutations [`R64-B1`], raw forbidden-token prose mentions on L33 [`R64-B2`], and `n = 5` SAT vs Lean tier separation [`R64-B3`]. All three were remediated and freshly re-verified in isolation across both kernels, reproducing the bit-identical NDJSON proof-DAG SHA-256 `bed99fc2...`.)*

---

## 1. Explicit `n = 6, C = 4` Counterexample Witness (`15` Arcs)

| Vertex `v` | Outgoing Coloured Arcs (`v →_c w`) | Reach Bitmasks `(c = 0, 1, 2, 3)` | Unreachable `miss(v)` |
| :---: | :--- | :---: | :---: |
| `0` | `0 →₀ 1`, `0 →₁ 3`, `0 →₁ 5` | `(3, 57, 1, 1)` | `2` |
| `1` | `1 →₃ 4`, `1 →₂ 5` | `(2, 2, 39, 22)` | `3` |
| `2` | `2 →₂ 0`, `2 →₁ 1`, `2 →₀ 3` | `(44, 6, 5, 4)` | `4` |
| `3` | `3 →₃ 1`, `3 →₀ 5` | `(40, 8, 8, 30)` | `0` |
| `4` | `4 →₀ 0`, `4 →₃ 2`, `4 →₁ 3` | `(19, 24, 16, 20)` | `5` |
| `5` | `5 →₂ 2`, `5 →₁ 4` | `(32, 56, 37, 32)` | `1` |

- **Directed cycles exhaustively checked:** `8` length-3 (`0` rainbow), `12` length-4 (`0` rainbow), `8` length-5 (`0` rainbow — ruled out in Lean by pigeonhole on `Fin 4`), `4` length-6 (`0` rainbow — ruled out by pigeonhole).
- **Monochromatic reachability:** Every vertex `v ∈ Fin 6` fails to reach `miss(v)` along any single colour `i ∈ Fin 4`, certified by induction on `Relation.ReflTransGen` over the closed bitmask table `reach v i`.

---

## 2. Artifact Manifest & Dual-Kernel Audit Summary (`#266`)

| Field | Exact Value |
| :--- | :--- |
| **Standalone Lean `4.33.1` Module (`#266`)** | [`SandsSauerWoodrowRainbowCycle.lean`](SandsSauerWoodrowRainbowCycle.lean) |
| **Bit-Identical SHA-256 (Unix LF)** | `ee505182e55688af6d51da544993253da5a4516cfe61043da8054791579f33eb` |
| **Size & Declarations** | `321` total lines (`280` non-empty, `230` code) · `13,656` bytes (`13.34` KiB) · **`13` proved declarations** (`6` public `theorem`s + `7` private `theorem`s) + `14` `def`s (`10` public + `4` private) + `0` `lemma` + `0` `abbrev` + `0` `instance` |
| **Forbidden-Token Audit (raw & comment-stripped)** | `0` `sorry`, `0` `admit`, `0` `native_decide`, `0` `Lean.ofReduceBool`, `0` `Lean.trustCompiler`, `0` `set_option`, `0` `axiom`, `0` `unsafe`, `0` `implemented_by`, `0` `extern`, `0` `partial`, `0` `opaque`, `0` `sorryAx` |
| **Gate 1: Live Upstream Verbatim Check (`b8e02458`)** | `Digraph.IsTournament` & `SandsSauerWoodrow.MonoReachable` proved definitionally equal by `rfl`; `sands_sauer_woodrow_rainbow_cycle_false` directly instantiates the exact negation of `sands_sauer_woodrow.variants.rainbow_cycle` (`39.22 s`, `rc = 0`, `0` output) |
| **Engine 1: Lean `4.33.1` C++ Kernel** | `lake env lean -D autoImplicit=false -D relaxedAutoImplicit=false -D pp.unicode.fun=true -D maxHeartbeats=400000` → **`EXIT=0`**, **`0` errors**, **`0` warnings** (`19.75 s` isolated Referee #64 re-check) |
| **Axiom Audit (`#print axioms`)** | [`axioms_audit.txt`](axioms_audit.txt): strictly `[propext, Classical.choice, Quot.sound]` |
| **Engine 2: Rust `nanoda_bin v0.4.33`** | `EXPORT_OK decls=4086 names=26669 levels=71 exprs=283393` (`16,427,446` B, bit-identical SHA-256 `bed99fc28b6b8e4618de54865044ff6a1056f5489acc73b97bec43ae11e55fdd`) → **`Checked 4086 declarations with no errors`** (`1.44 s` / `0:01.27` wall, `39.59` MiB RSS) |
| **Receipts** | [`dual_kernel_receipt.json`](dual_kernel_receipt.json) · [`nanoda_console.txt`](nanoda_console.txt) |

---

## 3. Independent Verification

```bash
lake env lean -D autoImplicit=false -D relaxedAutoImplicit=false -D pp.unicode.fun=true \
  -D maxHeartbeats=400000 \
  lean4_modules/41_wave57_sands_sauer_woodrow_rainbow_cycle/SandsSauerWoodrowRainbowCycle.lean
```

**Credit & Prior Art:** Open Problem Garden question: **Matt DeVos** (July 15, 2008), building on **Sands, Sauer & Woodrow** (1982) and **Galeana-Sánchez & Rojas-Monroy** (2004). Upstream Lean statement: **The Formal Conjectures Authors** (`google-deepmind/formal-conjectures`, PR `#10659`). Prior public single-kernel Lean 4 refutations: **Jose Antonio Ponce Cerón** (`jose-ponce-1/ssw-rainbow-cycle-lean`, Dec 24, 2026) and **`AccelerateHumanity/open-math-swarm`** (Dec 25, 2026 `07:06 UTC`); earlier appearances of the 6-vertex tournament class: `vibemathing/problem-opg-1808-monochromatic-reachability#8` (Sept 6, 2026) and **K. Buehler** (`kbuehler17/ssw-four-colours-lean`, Dec 20, 2026). Independent pure-kernel Lean `4.33.1` + first zero-shared-code Rust `nanoda_bin v0.4.33` dual-kernel formalization: **Stylianos Iordanis**, Ph.D. Candidate & Researcher, Laboratory for Maritime Transport (LMT), National Technical University of Athens (NTUA · `stjordanis@mail.ntua.gr`, ORCID `0000-0002-1217-5591`).
