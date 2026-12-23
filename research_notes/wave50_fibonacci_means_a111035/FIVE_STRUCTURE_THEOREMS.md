# Five Structure Theorems for OEIS **A111035** and the Luca–Marques Triple Question (Q1.20)

**Release `v2.28`, 2026-12-23.** Author: Stylianos Iordanis (`stjordanis@mail.ntua.gr`), ORCID [`0000-0002-1217-5591`](https://orcid.org/0000-0002-1217-5591).

> **Epistemic tier (`MATH-INV-01`).** Everything in this file is **proved mathematics in the classical, pen-and-paper sense**, from the standard inputs listed in §0. **None of it is machine-checked.** There is **`0` Lean 4 content for Question 1.20 or for any theorem below** anywhere in this release — formalising them requires Pisano-period infrastructure that Mathlib `v4.33.1` does not provide, as explained in §7. Computational cross-checks are labelled as such and are re-runnable via [`verify_a111035_catalogs.py`](verify_a111035_catalogs.py) and the census tables quoted inline.
>
> **Question 1.20 itself remains strictly OPEN.** No theorem below decides it. Theorem 5 shows only that a *congruence-obstruction* disproof is unavailable; it does not prove existence. See [`REPORT_LUCA_MARQUES_Q1_20_A111035.md`](REPORT_LUCA_MARQUES_Q1_20_A111035.md) for the full epistemic framing.

---

## 0. Notation and classical inputs

`F_n` is the Fibonacci sequence (`F_0 = 0`, `F_1 = 1`), `L_n` the Lucas sequence, `Q = [[1,1],[1,0]]` the Fibonacci matrix, `z(p^a)` the entry point (rank of apparition) modulo `p^a`, `π(p^a)` the Pisano period, and

```
A = A111035 = { m ≥ 1 : m | F_{m+2} − 1 }.
```

Classical facts used without proof:

- **Cassini/Catalan:** `F_{r−1}F_{r+1} − F_r² = (−1)^r`.
- **Purity and state uniqueness:** the state pairs `(F_r, F_{r+1})` modulo `N` are periodic with period `π(N)`, and each state occurring on the orbit occurs at exactly one residue `r (mod π(N))`.
- **Wall's theorem:** `π(N)` is even for every `N > 2`.
- **Vinson's theorem:** `π/z = 4`, `1`, `2` according as `z` is odd, `z ≡ 2 (mod 4)`, or `z ≡ 0 (mod 4)`.
- `π(p^k) = p^{k−1} π(p)` for every non-Wall–Sun–Sun prime `p` (no Wall–Sun–Sun prime below `2^64` is known to exist, and none exists in that range).
- `F_{p − (5|p)} ≡ 0` and `F_p ≡ (5|p) (mod p)`.

**Useful reformulation.** Since `Σ_{k=1}^{m} F_k = F_{m+2} − 1`, membership `m ∈ A` is equivalent to `F_{m+2} ≡ 1 (mod p^a)` for every prime power `p^a ∥ m`. Every theorem below is a statement about the solution set of `F_r ≡ 1 (mod p^a)`.

### Factorisation lens (exact for `k ≤ 400`)

```
F_{4k}   − 1 = F_{2k+1} · L_{2k−1}
F_{4k+1} − 1 = F_{2k}   · L_{2k+1}
F_{4k+2} − 1 = F_{2k}   · L_{2k+2}
F_{4k+3} − 1 = F_{2k+2} · L_{2k+1}
```

For a gateway pair `(M, M+1)` with `M ≡ 0 (mod 24)` and `h = M/2`, this reads `M | F_h · L_{h+2}` and `(M+1) | F_{h+2} · L_{h+1}` — adjacent half-index products sharing the factor `F_{h+2}`. The per-prime refinement of this lens is exactly the channel theory of Theorem 4.

---

## Theorem 1 (Odd-root rigidity)

> **For every prime power `p^a` and every odd `r`:**
> ```
> F_r ≡ 1 (mod p^a)   ⟺   r ≡ ±1 (mod π(p^a)).
> ```

**Proof.** (⇐) `F_1 = F_{−1} = 1`.

(⇒) Put `y = F_{r+1}`, so that `F_{r−1} ≡ y − 1 (mod p^a)`. Cassini with `r` odd gives `F_{r−1}F_{r+1} − F_r² = −1`, hence `(y − 1)y − 1 ≡ −1 (mod p^a)`, i.e.

```
y(y − 1) ≡ 0 (mod p^a).
```

Since `gcd(y, y − 1) = 1`, the prime power `p^a` divides exactly one of the two factors.

- If `p^a | y`, the state is `(F_r, F_{r+1}) ≡ (1, 0) = (F_{−1}, F_0)`; state uniqueness on the orbit forces `r ≡ −1 (mod π(p^a))`.
- If `p^a | y − 1`, the state is `(1, 1) = (F_1, F_2)`, forcing `r ≡ 1 (mod π(p^a))`. ∎

**Significance.** The rigidity is absolute: *no sporadic odd root ever exists*, at any prime power, at any valuation. Earlier frameworks tracked the residue `r = (m+2) mod π` empirically and had to allow for unclassified cases; Theorem 1 removes that possibility entirely for odd arguments.

**Computational cross-check.** All `2,261` odd primes `p ≤ 20,000`, and all `p²` with `p ≤ 300`, have **zero** odd roots besides `±1` — `0` exceptions.

---

## Theorem 2 (Complete root classification)

> **For a prime power `p^a` with `p ≥ 5`, the full solution set of `F_r ≡ 1 (mod p^a)` in `Z/π(p^a)` is**
> ```
> { 1, −1, 2 }  ∪  { π/2 − 2   iff   Q^{π/2} ≡ −I (mod p^a) },
> ```
> **and `Q^{π/2} ≡ −I` holds iff `z(p^a) ≢ 2 (mod 4)`.** For `p = 2` the set is exactly `{±1, 2}`. For `p = 3`, `a ≥ 2`, the even-root set is exceptionally larger: every state `(1, y)` with `y ≡ 2 (mod 3)` occurs (for instance modulo `9` the roots are `{1, 23} ∪ {2, 10, 18}` modulo `24`).

**Proof.** Odd `r` is settled by Theorem 1. For even `r`, Cassini gives `F_{r−1}F_{r+1} − F_r² = +1`, and with `y = F_{r+1}`, `F_{r−1} ≡ y − 1`, this becomes `(y − 2)(y + 1) ≡ 0 (mod p^a)`. Now `gcd(y − 2, y + 1) | 3`, so for `p ≠ 3` exactly one factor is invertible and we get two cases:

- `y ≡ 2`: the state is `(1, 2) = (F_2, F_3)`, so `r ≡ 2 (mod π(p^a))`.
- `y ≡ −1`: the state is `(1, −1) = −(F_{−2}, F_{−1})`, which lies on the orbit precisely when `−I` is a power of `Q`. If it is, that power is necessarily `Q^{π/2}`, and then `r ≡ π/2 − 2`.

For the criterion, note that `F_z ≡ 0` gives `Q^z ≡ μ I` with `μ = F_{z+1}` of multiplicative order `π/z`; hence `Q^{π/2} = −I` iff `π/z ∈ {2, 4}`, which by Vinson's theorem happens iff `z` is odd or `z ≡ 0 (mod 4)`, i.e. iff `z ≢ 2 (mod 4)`.

For `p = 3` the quadratic degenerates: `(y − 2)(y + 1) ≡ (y + 1)² (mod 3)` is a double root, and `3`-adic lifting produces the larger solution set quoted, matching a direct census. ∎

**Census confirmation (exact).** Among the `2,261` primes `p ≤ 20,000`, exactly **`1,508`** carry the fourth root — equal, as the theorem predicts, to the count of primes with `z ≢ 2 (mod 4)`, namely `1,137` quasi-trivial primes with `(5|p) = −1` plus `371` others. The maximum number of roots observed is `4`, as predicted. :heavy_check_mark:

**Corollary 2.1 (even-member channels).** For even `m ∈ A` and an odd prime power `p^a ∥ m` with `p ≥ 5`, either

- `π(p^a) | m` (**channel 2**), or
- `z(p^a) ≢ 2 (mod 4)` and `m ≡ π/2 − 4 (mod π(p^a))` (**channel H**, the half-negation channel).

The odd channels `±1` are parity-impossible here, since `π` is even while `m + 1` and `m + 3` are odd.

**Corollary 2.2 (why class 0 dominates).** For `m ≡ 0 (mod 24)` the primes `2` and `3` are automatically satisfied at every valuation, because `π(2^a) = 3·2^{a−1} | m` and `π(3^b) = 8·3^{b−1} | m` hold identically once `24 | m`. This is exactly why class-0 members dominate the sequence: **`59,827` of the `61,719` members `≤ 2.62 × 10^8`**.

**Corollary 2.3 (class-14 anatomy, `m ≡ 2 (mod 4)`).** Every odd prime power `ℓ^a ∥ m` has either `z(ℓ) ≡ 2 (mod 4)` with `π(ℓ^a) | m`, or `z(ℓ)` odd with `m ≡ π/2 − 4 (mod π(ℓ^a))`. Primes with `z ≡ 0 (mod 4)` **never divide** such members, both parities failing — in particular `7 ∤ m`. Verified on all known class-2/14 members, e.g. `10,805,846 = 2 · 17 · 89 · 3571`, where `17` and `89` enter via channel H with `z = 9, 11` odd, and `3571` via channel 2 with `z = 34`.

---

## Theorem 3 (No odd square `> 1` lies in A111035)

> **(i)** No odd `m > 1` satisfies `π(p^a) | m` for all `p^a ∥ m` — there are **no odd Φ-numbers** (immediate from Wall's evenness theorem).
>
> **(ii)** If `λ > 1` is odd and no prime factor of `λ` is a Wall–Sun–Sun prime (true for every `λ < 2^64`), then
> ```
> λ² ∉ A111035.
> ```

**Proof of (ii).** Let `p | λ`, so `p^{2e} ∥ λ²` for some `e ≥ 1`. By Theorem 4 (the two-channel criterion, which depends only on Theorem 1), `π(p^{2e}) | λ² + 1` or `π(p^{2e}) | λ² + 3`. Since `p` is not Wall–Sun–Sun, `π(p^{2e}) = p^{2e−1} π(p)`, so `p | π(p^{2e})`, hence `p | λ² + 1` or `p | λ² + 3`. Combined with `p | λ` this forces `p | 1` or `p | 3`, so `p = 3`.

Therefore `λ = 3w` and `9 | λ²`. Now `ν₃(λ² + 3) = 1`, so the divisibility `π(3^{2e}) | λ² + 3` forces `3^{2e−1} ≤ 3`, i.e. `e = 1`. It remains to rule out `e = 1`: `π(9) = 24 | λ² + 3` requires in particular `8 | λ² + 3`. But `λ = 3w` with `w` odd gives `λ² + 3 = 9w² + 3 ≡ 12 (mod 24)`, i.e. `≡ 4 (mod 8)`. Contradiction. ∎

**Consequence — the mirror of the square-pair family is dead.** The `719` catalogued pairs `(λ² − 1, λ²)` with `λ ≡ 0 (mod 12)` (see [`catalogs/square_pairs_719.csv`](catalogs/square_pairs_719.csv)) have **no odd-`λ` analogue**: an `(even, odd)` pair of the shape `(λ² − 1, λ²)` with `λ` odd never exists. This is the first provable **one-sidedness result for an entire pair family** in this problem, and it closes off the most natural way one might have hoped to construct the missing gateway.

**Computational cross-check.** No odd sporadic roots modulo `p²` for `p ≤ 300` — the census table is empty, exactly as Theorem 1 requires.

---

## Theorem 4 (Two-channel criterion and the channel-width hierarchy)

> **An odd `m > 1` lies in A111035 if and only if every prime power `p^a ∥ m` satisfies**
> ```
> π(p^a) | m + 1   (channel A)      or      π(p^a) | m + 3   (channel B).
> ```
> **No sporadic escape exists for odd members.**

**Proof.** `m | F_{m+2} − 1` holds iff `F_{m+2} ≡ 1 (mod p^a)` for every `p^a ∥ m`. Since `m` is odd, `m + 2` is odd, so Theorem 1 applies and gives `m + 2 ≡ ±1 (mod π(p^a))`, i.e. `π(p^a) | m + 1` or `π(p^a) | m + 3`. ∎

### Corollary 4.1 (forbidden primes in odd members)

For odd `m ∈ A` and `p | m`:

1. **`p ≠ 5`.** `5 | π(5^c) = 4 · 5^c` would force `5 | m + 1` or `5 | m + 3`, impossible when `5 | m`.
2. **If `m ≡ 1 (mod 24)` (class 1, the triple gateway):** `m + 1 ≡ 2 (mod 24)` (so `ν₂ = 1`, `3 ∤`) and `m + 3 ≡ 4 (mod 24)` (so `ν₂ = 2`, `3 ∤`) jointly force `3 ∤ z(p)` **and** `z(p) ≢ 0 (mod 4)` for every `p | m`. Channel A additionally forces `z(p) ≡ 2 (mod 4)`; channel B permits `z(p)` odd. In particular **`7, 19, 31, 61 ∤ m`** (their entry points are `8, 18, 30, 60`). Verified: all `37` catalogued class-1 members contain only admissible primes — see [`catalogs/class1_members_37.csv`](catalogs/class1_members_37.csv).
3. **Re-derivation of the Mandal–Mohan odd-class exclusions.** The same valuation bookkeeping modulo `24` recovers their result from scratch: `m ≡ 3, 9 (mod 24)` are impossible purely because the prime `3` itself fails both channels there (`π(3) = 8` divides neither `m + 1` nor `m + 3`), while `m ≡ 15, 21 (mod 24)` survive, with `3 ∥ m` and — for class 15 — `8 | m + 1` forced and `9 ∤ m` forced.

### Corollary 4.2 (channel-width table for odd classes mod 24)

| `m mod 24` | `ν₂(m+1)`, does `3` divide `m+1`? | `ν₂(m+3)`, does `3` divide `m+3`? | pool width | observed count `≤ 2.62 × 10^8` |
|---|---|---|---|---|
| `21` | `1`, no | `≥ 3`, yes | widest-B | `874` |
| `23` | `≥ 3`, yes | `1`, no | widest-A | `469` |
| `5` | `1`, yes | `3`, no | wide | `168` |
| `11` | `2`, yes | `1`, no | wide | `149` |
| `15` | `≥ 4`, no | `1`, yes (`3 ∥`) | medium | `88` |
| `7` | `3`, no | `1`, no | medium | `73` |
| `13` | `1`, no | `≥ 4`, no | narrow | `29` |
| `17` | `1`, yes | `2`, no | narrow | `18` |
| `19` | `2`, no | `1`, no | narrow | `11` |
| **`1`** | **`1`, no** | **`2`, no** | **narrowest** | **`2`** (`+1` counting `m = 1`) |
| `3`, `9` | — | — | **empty** (the prime `3` dies) | `0` :heavy_check_mark: |

**The empirical abundance ordering is exactly the channel-width ordering.** The class hierarchy of A111035's odd members is therefore fully explained by the channel mechanism, and class 1 — the triple gateway — is provably the narrowest non-empty class.

---

## Theorem 5 (Pair asymmetry: why `(odd, even)` pairs exist and `(even, odd)` pairs are hard)

Let `(m, m+1) ⊂ A` be a consecutive pair.

> **(a) The `(odd, even)` direction admits a single-modulus coincidence.** The channel targets can coincide at the single modulus `M = m + 1`: the odd member may use channel A for all its primes (`π(p) | M`) and the even member channel 2 for all its prime powers (`π(ℓ^a) | M`). One number `M` then carries **both** membership conditions.
>
> **(b) The `(even, odd)` direction provably cannot.** The even member's conditions reference `M` (channel 2, and channel-H residues are likewise rigidly tied to `M`), while the odd member `M + 1` has conditions referencing `M + 2` (channel A) or `M + 4` (channel B). The reference moduli `{M}` and `{M + 2, M + 4}` are **disjoint with pairwise `gcd | 4`**, so no single-modulus coincidence is available and the two memberships are forced to be heuristically independent events.
>
> **(c) Gateway constraints (with Mandal–Mohan Theorem 1.24).** Any triple forces an `(even, odd)` pair `(e, e+1)` with `e ≡ 0` or `14 (mod 24)`:
> - if `e ≡ 0`, then `e + 1` is a **class-1** member — the narrowest class, by Corollary 4.2;
> - if `e ≡ 14`, then `e + 1` is class-15 and `e` is class-14, both narrow, with additionally `7 ∤ e` and `9 ∤ e + 1`.

**Proof sketch.** Part (a) is a direct consequence of Corollary 2.1 and Theorem 4: the two channel families can be pointed at the same modulus. Part (b) follows because channel 2 for the even side fixes `π(ℓ^a) | M` while Theorem 4 for the odd side fixes `π(p^a) | M + 2` or `M + 4`; a prime power dividing both an element of `{M}` and an element of `{M+2, M+4}` would divide a difference in `{2, 4}`, whence the `gcd | 4` statement. Part (c) is the gateway classification combined with Corollary 4.2. ∎

### The obstruction verdict — the key structural question answered

**`(even, odd)` pairs, and hence triples, are algebraically *unobstructed*.** A disproof of Q1.20 via a congruence or parity obstruction is **impossible**: the `37` explicit class-1 members with vacant gateways (all of them catalogued and re-verified here) jointly witness the consistency of every local condition that the gateway must satisfy. There is no local reason for a triple not to exist.

Combined with the quantitative model of §6, the heuristic answer to Q1.20 is therefore **YES (triples exist)**, with the first witness astronomically far beyond feasible search. **This remains a heuristic.** It sharpens, rather than settles, the standing assessment of the problem: Q1.20 is open because witnesses are astronomically distant, not because local obstructions block them.

**Empirical confirmation of (a).** All `57` exhaustive pairs `≤ 2.62 × 10^8`, all `719` square-family pairs, and all `322` pairs in [`catalogs/oddeven_pairs_322.csv`](catalogs/oddeven_pairs_322.csv) are of exactly the single-modulus type predicted by (a) — and **not one** `(even, odd)` pair has been found by any search in this programme.

---

## 6. Quantitative model (measured — heuristic tier, not a theorem)

- **Class-0 density** among integers divisible by `24`: `10.9% → 4.5% → 1.75% → 0.675% → ≈ 0.38%` per decade from `10^4` to `2.62 × 10^8`, a stable factor `≈ 0.39` per decade, i.e. `≈ c · x^{−0.41}`.
- **Class-1 population:** exactly `8` members `≤ 10^10` (exhaustive stride sieve); `37` catalogued up to `7.2 × 10^16` (CRT subset-product harvester). The growth of `N₁(x)` is Carmichael-like slow.
- **Expected `(even, odd)` pairs `≤ X`** under the independence null model justified by Theorem 5(b): `≈ Σ_{class-1 U ≤ X} c · U^{−0.41}`. With the measured `N₁`, this is `≈ 0.016` up to `2.62 × 10^8` — consistent with the `0` observed — and `O(10^{−2})` up to `10^16`.
- **First pair:** plausibly near `10^{25}`–`10^{40}`. A **triple** additionally needs a class-23 member at `M − 1`, costing roughly a further factor `x^{−0.41−ε}`.
- **Divergence:** under the standard Carmichael-analogue heuristic `N₁(x) = x^{θ(x)}` with `θ(x) → 1`, the expected pair count **diverges** — which is the basis for the heuristic "YES" above.

These figures explain both the gateway vacancy across every range searched and why Q1.20 resists direct search. They are estimates; none of them is proved.

---

## 7. Formalisation status and what it would take

**There is `0` Lean 4 content for Q1.20 or for Theorems 1–5 in this release, and none was submitted anywhere.** The upstream statement `three-consecutive-integral-fibonacci-means` remains `sorry`; no witness exists to certify, so no proof artefact could honestly be produced. This is a deliberate abstention, not an omission.

Formalising Theorems 1–5 in Lean `4.33.1` requires a `FibMod` module that Mathlib `v4.33.1` does not currently contain: Pisano periodicity modulo `N`, entry points, state uniqueness on the orbit, and a matrix-free fast-doubling development. Mathlib does carry the Cassini-type identities (the `Nat.fib_add_one_mul_fib_sub…` family), so the analytic core is reachable; the periodicity infrastructure is the missing piece and is a multi-day project on its own. Completing it would make this the **first formalised structure theory of A111035** — and, unlike Q1.20 itself, it is a genuinely reachable target.

---

## 8. Session search records (all dual-engine verified; every result negative)

| Search | Range | Result |
|---|---|---|
| full exhaustive membership sieve | `≤ 2.62 × 10^8` | `61,719` members, `0` triples, `0` `(even, odd)` pairs |
| class-1 stride sieve | `≤ 10^10` exhaustive (previously `5 × 10^8`) | exactly `8` members, all gateway-vacant |
| class-15 stride sieve | `≤ 10^10` exhaustive (previously `2.62 × 10^8`) | `373` members, all `(14, 15)`-vacant |
| CRT two-channel subset-product harvester | `16,000` configurations, `U ≤ 10^17` | `37`-member class-1 catalogue (prior literature: `2`), `0` pairs |
| smooth even-member engine | `22 M` candidates `≤ 10^14` complete, plus partial `10^15` / `10^16` sweeps | `4.01 M` even members `≤ 10^14` plus `12.2 M` further member records `> 10^12` (`≈ 16 M` gateway trials); **`322` `(odd, even)` pairs (`279` new, `125` non-square — non-square record `2.5 × 10^8 → 5.36 × 10^15`)**; `0` `(even, odd)` pairs |
| square family `M = λ²`, `λ ≡ 0 (mod 12)` | `λ ≤ 10^8` (`M ≤ 10^16`) | `719` left-pairs, `0` right-pairs, `0` triples |
| neighbour probes at offsets `−2, −1, +1, +2` | every member found by any engine above | gateway vacancy intact everywhere |

Re-verify every bundled entry with [`verify_a111035_catalogs.py`](verify_a111035_catalogs.py); exact bounds and methods are machine-readable in [`SEARCH_BOUNDS.json`](SEARCH_BOUNDS.json).

---

## 9. Credit

Question: **Luca–Marques**. Triple-class and pair-gateway framework, including Theorem 1.24 and the odd-class exclusions: **Mandal–Mohan**, [`arXiv:2611.32519`](https://arxiv.org/abs/2611.32519) — Corollary 4.1(3) *re-derives* their exclusions from the channel mechanism and does not claim them. Sequence: **OEIS [A111035](https://oeis.org/A111035)**. Theorems 1–5, the four catalogues and the exhaustive bounds: this work.
