# Wave-56 Pure-Kernel Lean `4.33.1` + Rust `nanoda_bin` Dual-Kernel Formalization of `OeisA141057.conjecture2`

> ## :warning: Honest Attribution & Epistemic Scope (`MATH-INV-01` & `MATH-INV-02`) — Read First
>
> - **Explicit Prior-Art Attribution:** In live `google-deepmind/formal-conjectures`, `OeisA141057.conjecture2` is already marked **`@[category research solved, AMS 11]`** (not open). We explicitly credit all prior formalizations:
>   1. **Tom Adamczewski / Epoch Research** ([`arXiv:2608.11941`](https://arxiv.org/abs/2608.11941), `epoch-research/LeanOpenProblems-results`, merged in `formal-conjectures` PR `#5594` on 2026-09-12) for the positive-index restriction `OeisA141057.conjecture1`.
>   2. **Jack Burrus** ([`jackburrus/breakthroughs`](https://github.com/jackburrus/breakthroughs), `problems/oeis-a141057/lean/A141057/Main.lean`, pushed 2026-09-25) for a prior Lean 4 proof of `OeisA141057.conjecture2`.
>   3. **Jensen Kohlmeyer and Liam Kruer**, verified and submitted by **Wentao Li** ([`JENW1N/complete-math-solutions/proofs/BalaA141057Conjecture.lean`](https://github.com/JENW1N/complete-math-solutions/blob/8b9db1d8c0ded5398d5e4e4bbdf8f2ec14ce5c23/proofs/BalaA141057Conjecture.lean#L1416), merged in `formal-conjectures` PR `#7240` on 2026-10-12), extending Epoch Research's positive-index proof.
> - **Our Verified Contribution (`Tier 1: Dual-Kernel Certified General Proof` — Independent Rediscovery & Dual-Kernel Certification):**
>   1. An **independent, unified, self-contained pure-integer proof** (not adapting Epoch Research's positive-index proof; using zero rationals, zero $p$-adic numbers, zero `padicValNat`, **`0` `set_option` overrides**, and **`0` warnings** under `maxHeartbeats = 400000`) proving both $n > 0$ and $n < 0$ simultaneously via one Jacobsthal–Kazandzidis witness `(D, N)` and the exact rising-binomial relation $(a+b)\binom{c(a+b)-1}{cb} = a\binom{c(a+b)}{cb}$.
>   2. **Dual-kernel certification** of the exact verbatim upstream statement `OeisA141057.conjecture2` by both the Lean `4.33.1` C++ kernel (`0` errors, `0` warnings, axioms strictly `[propext, Classical.choice, Quot.sound]`) **and** the independent zero-shared-code Rust kernel **`nanoda_bin v0.4.33`** (**`Checked 7891 declarations with no errors`**, `45.64` MiB peak RSS).
> - *(Referee #62 Remediation Note `R62-B1`: An earlier draft's top module docstring erroneously stated that `conjecture2` remained open based on a stale local mirror of `formal-conjectures`. Referee #62 caught this against live GitHub `main`, remediated the docstring to credit all three prior formalizations accurately, and re-verified both kernels from scratch, obtaining bit-identical NDJSON proof-DAG hash `86179b61...`.)*

---

## 1. Artifact Manifest & Dual-Kernel Audit Summary

| Field | Exact Value |
| :--- | :--- |
| **Standalone Lean `4.33.1` Module (`#257`)** | [`OeisA141057.lean`](OeisA141057.lean) |
| **Bit-Identical SHA-256 (Unix LF)** | `260a9a7adaf6f862db0d6441336b43bbcb1b45556a3c57bec29f125f222b43b1` |
| **Size & Declarations** | `1,445` total lines (`1,397` non-empty lines, `1,307` code lines) · `77,722` bytes (`75.90` KiB) · **`30` proved declarations** (`1` public `theorem` `conjecture2` + `29` private `lemma`s) + `3` `def`s (`2` public `a`, `aInt` + `1` private `unitFinset`) + `0` `abbrev` + `0` `instance` = `33` top-level declarations |
| **Forbidden-Token Audit (raw & comment-stripped)** | `0` `sorry`, `0` `admit`, `0` `native_decide`, `0` `Lean.ofReduceBool`, `0` `Lean.trustCompiler`, `0` `set_option`, `0` `axiom`, `0` `unsafe`, `0` `implemented_by` |
| **Engine 1: Lean `4.33.1` C++ Kernel** | `lake env lean -D autoImplicit=false -D relaxedAutoImplicit=false -D pp.unicode.fun=true -D maxHeartbeats=400000` → **`EXIT=0`**, **`0` errors**, **`0` warnings** (`73.52 s` Referee #62 Pass-2 re-check) |
| **Axiom Audit (`#print axioms`)** | [`axioms_audit.txt`](axioms_audit.txt): `'OeisA141057.conjecture2' depends on axioms: [propext, Classical.choice, Quot.sound]` (`0` disallowed axioms) |
| **NDJSON Transitive Proof-DAG Export** | `EXPORT_OK`: `7,891` declarations, `45,971` names, `140` levels, `580,286` exprs (`32,975,290` B = `31.45` MiB, SHA-256 `86179b61d484f57d3b5f2f4fa878dcfe2b79b63dae4d5de3abc302f2cafd51bc`) |
| **Engine 2: Rust `nanoda_bin v0.4.33`** | **`Checked 7891 declarations with no errors`** (`EXIT=0`, `unpermitted_axiom_hard_error: true`, `permitted_axioms: ["propext", "Classical.choice", "Quot.sound"]`, `5.65 s` total / `0:05.23` inner wall, `46,740` kB = `45.64` MiB peak RSS `<< 2,048` MiB cap; path-scrubbed log: [`nanoda_console.txt`](nanoda_console.txt)) |
| **Machine-Readable Receipt** | [`dual_kernel_receipt.json`](dual_kernel_receipt.json) |

---

## 2. Verbatim Upstream `formal-conjectures` Encoding (Zero Proxies — `MATH-INV-02` PASS)

Both definitions (`a`, `aInt`) and the theorem signature (`conjecture2`) match live `google-deepmind/formal-conjectures/FormalConjectures/OEIS/141057.lean` **character-for-character**:

```lean
def a (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (n + 1), (n.choose k ^ 3) * ∑ j ∈ Finset.range (k + 1), (k.choose j ^ 3)

def aInt (n : ℤ) : ℤ :=
  if 0 ≤ n then
    let nNat := n.toNat
    (∑ k ∈ Finset.range (nNat + 1), (nNat.choose k ^ 3) * ∑ j ∈ Finset.range (k + 1), (k.choose j ^ 3) : ℕ)
  else
    let nNat := (-n).toNat
    ∑ k ∈ Finset.range (nNat + 1), ((-1 : ℤ) ^ k * (nNat + k - 1).choose k : ℤ) ^ 3 *
      ∑ j ∈ Finset.range (k + 1), ((k.choose j : ℤ) ^ 3)

theorem conjecture2 (p k : ℕ) (n : ℤ) (hp : p.Prime) (h_p_ge_5 : 5 ≤ p) (h_k_pos : 1 ≤ k)
    (hn : n ≠ 0) :
    aInt (n * (p ^ k : ℤ)) ≡ aInt (n * (p ^ (k - 1) : ℤ)) [ZMOD (p ^ (3 * k) : ℤ)]
```

---

## 3. Proof Architecture (`30` Proved Declarations)

1. **Cubic-truncation product expansion (`prod_one_sub_mul_of_cube_zero`):** For $x^3 = 0$ in any commutative ring, $\prod_{t \in S} (1 - x f(t)) = 1 - x \sum f(t) + x^2 E$ with $2E = (\sum f(t))^2 - \sum f(t)^2$.
2. **Generalized Wolstenholme power sums (`sum_inv_sq_eq_zero`, `sum_inv_eq_zero_mod_sq`):** For prime $p \ge 5$ and $q = p^{s+1}$, the scaling bijection $t \mapsto 2t \bmod q$ on $U = \{t < q : p \nmid t\}$ (using $2^2 - 1 = 3 \in (\mathbb{Z}/q\mathbb{Z})^\times$) proves $\sum_{t \in U} t^{-2} = 0$ in `ZMod q`; pairing $t \leftrightarrow q - t$ lifts to $\sum_{t \in U} t^{-1} = 0$ in `ZMod (q^2)`.
3. **Unit-block polynomial congruence (`prod_unit_shift_eq_mod_cube`):** Proves $\prod_{t \in U}(qM - t) = \prod_{t \in U}(-t)$ in `ZMod (q^3)`.
4. **Unified exact Jacobsthal–Kazandzidis witnesses (`choose_jacobsthal_witness`, `choose_pred_jacobsthal_witness`):** Exhibits $(D, N)$ with $\gcd(D, p) = 1$, $D \equiv N \pmod{q^3}$, and $\binom{qa}{qb} D = \binom{ra}{rb} N$ ($q = p^{s+1}, r = p^s$); via $(a+b)\binom{c(a+b)-1}{cb} = a\binom{c(a+b)}{cb}$, the exact same witness certifies the rising binomial $\binom{qa+qb-1}{qb} D = \binom{ra+rb-1}{rb} N$ needed for $n < 0$.
5. **Cube-lift & term-by-term congruence (`cube_sub_dvd_of_witness`, `a_pos_supercongruence`, `aInt_neg_supercongruence`, `conjecture2`):** Non-multiples of $p$ contribute terms divisible by $p^k$ (cubes divisible by $p^{3k}$); multiple-of-$p$ pairs $(pr', pj')$ lift via $s = \min(k-1, v_p(r'), v_p(j'))$ to $p^{3(k-1-s) + 3(s+1)} = p^{3k}$; oddness of $p \ge 5$ aligns $(-1)^{pr'} = (-1)^{r'}$ for $n < 0$.

---

## 4. Independent Verification

Inside any Lean `4.33.1` + Mathlib `v4.33.1` Lake project matching [`../lean-toolchain`](../lean-toolchain) and [`../lakefile.toml`](../lakefile.toml):

```bash
lake env lean -D autoImplicit=false -D relaxedAutoImplicit=false -D pp.unicode.fun=true \
  -D maxHeartbeats=400000 \
  lean4_modules/37_wave56_oeis_a141057_conjecture2/OeisA141057.lean
```

**Credit & Prior Art:** Conjecture: **Peter Bala** (OEIS A141057, April 27, 2022). Upstream Lean statement: **The Formal Conjectures Authors** (`google-deepmind/formal-conjectures`). Prior formalizations: **Tom Adamczewski / Epoch Research** (`conjecture1`, `arXiv:2608.11941`, PR `#5594`), **Jack Burrus** (`jackburrus/breakthroughs`, Sept 2026), and **Jensen Kohlmeyer & Liam Kruer** (verified/submitted by **Wentao Li**, `JENW1N/complete-math-solutions`, PR `#7240`, Oct 2026). Independent unified pure-integer Lean `4.33.1` (`0` `set_option`, `0` warnings) + Rust `nanoda_bin v0.4.33` dual-kernel formalization: **Stylianos Iordanis**, Ph.D. Candidate & Researcher, Laboratory for Maritime Transport (LMT), National Technical University of Athens (NTUA · `stjordanis@mail.ntua.gr`, ORCID `0000-0002-1217-5591`).
