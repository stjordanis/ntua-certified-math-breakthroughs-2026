# Original Number-Theory Research Note — Three Consecutive Integral Fibonacci Means (Luca–Marques / Mandal–Mohan **Question 1.20**), OEIS **A111035**

> ## :warning: EPISTEMIC HEADLINE — READ BEFORE ANYTHING ELSE
>
> **Question 1.20 REMAINS STRICTLY OPEN. Nothing in this directory closes it, and nothing here claims to.**
>
> - **No consecutive triple was found.** `0` triples exist in every range searched here, and the searches are reported with their exact bounds below.
> - **No disproof was found either**, and this note proves that a *certain class* of disproof is unavailable: `(even, odd)` pairs — the mandatory gateway for any triple — are **algebraically unobstructed**, so Q1.20 cannot be refuted by a congruence or parity obstruction. (See Theorem 5 in [`FIVE_STRUCTURE_THEOREMS.md`](FIVE_STRUCTURE_THEOREMS.md).)
> - The quantitative model fitted here places the **first `(even, odd)` gateway pair heuristically near `10^25` or beyond**, and a triple strictly further still. That is a **heuristic**, explicitly labelled as such; it is not a theorem and must not be cited as one.
> - **There is `0` Lean 4 content for Question 1.20 anywhere in this release.** The upstream statement `three-consecutive-integral-fibonacci-means` remains `sorry` upstream; no proof, reduction or partial formalisation of Q1.20 was submitted, and none is bundled. Lean 4 certification in this archive applies to *other* problems entirely.
>
> **Epistemic tier (`MATH-INV-01`):** the structure theorems are **proved mathematics** (classical-input-based, pen-and-paper, not machine-checked); the catalogues and bounds are **exact finite computational verification** (dual-engine, re-verifiable by the bundled script); the density model and the `10^25` figure are **heuristic estimates**. These three tiers are kept separate throughout and are never blended into a single claim.

- **Author:** Stylianos Iordanis (`stjordanis@mail.ntua.gr`), ORCID [`0000-0002-1217-5591`](https://orcid.org/0000-0002-1217-5591)
- **Release:** `v2.28`, 2026-12-23
- **Directory contents:** this report · [`FIVE_STRUCTURE_THEOREMS.md`](FIVE_STRUCTURE_THEOREMS.md) · [`SEARCH_BOUNDS.json`](SEARCH_BOUNDS.json) · [`verify_a111035_catalogs.py`](verify_a111035_catalogs.py) · [`catalogs/`](catalogs/)

---

## 1. The question

For `m ≥ 1` write `S(m) = Σ_{k=1}^{m} F_k`, where `F` is the Fibonacci sequence (`F_0 = 0`, `F_1 = 1`). The classical telescoping identity gives

```
S(m) = F_{m+2} − 1,
```

so the arithmetic mean `S(m)/m` is an integer exactly when `m | F_{m+2} − 1`. The set of such `m` is **OEIS [A111035](https://oeis.org/A111035)**; write

```
A = A111035 = { m ≥ 1 : m | F_{m+2} − 1 }.
```

**Question 1.20 (Luca–Marques, as recorded and studied by Mandal–Mohan, [`arXiv:2611.32519`](https://arxiv.org/abs/2611.32519)).** *Do there exist three consecutive integers `n`, `n+1`, `n+2`, all of which have an integral Fibonacci mean — i.e. is there `n ≥ 1` with `n, n+1, n+2 ∈ A`?*

The formal statement catalogued upstream as `three-consecutive-integral-fibonacci-means` is of **pure existential polarity**:

```lean
def HasIntegralFibonacciMean (m : ℕ) : Prop :=
  0 < m ∧ m ∣ ∑ k ∈ Finset.Icc 1 m, Nat.fib k

theorem main :
    ∃ n : ℕ, 0 < n ∧ HasIntegralFibonacciMean n ∧
      HasIntegralFibonacciMean (n + 1) ∧ HasIntegralFibonacciMean (n + 2) := by sorry
```

Only an **explicit witness triple** can close it. A non-existence theorem would refute it, and would not be a proof of it. We produced neither.

## 2. What this note actually contributes

Three things, in decreasing order of epistemic strength.

### 2.1 Five structure theorems (proved; see [`FIVE_STRUCTURE_THEOREMS.md`](FIVE_STRUCTURE_THEOREMS.md))

| # | Name | One-line content |
|---|---|---|
| **1** | **Odd-root rigidity** | For every prime power `p^a` and every **odd** `r`: `F_r ≡ 1 (mod p^a)` **iff** `r ≡ ±1 (mod π(p^a))`. No sporadic odd roots exist, ever. |
| **2** | **Complete root classification** | The full solution set of `F_r ≡ 1 (mod p^a)` in `Z/π(p^a)` is `{1, −1, 2} ∪ {π/2 − 2 iff z(p^a) ≢ 2 (mod 4)}` for `p ≥ 5`; `{±1, 2}` for `p = 2`; `p = 3` is anomalous with extra even roots. Census-confirmed across **`2,261` primes `≤ 20000`** (exactly `1,508` carry the fourth root; max `|roots| = 4`). |
| **3** | **No odd square `> 1` lies in A111035** | If `λ > 1` is odd and no prime factor of `λ` is a Wall–Sun–Sun prime (true for all `λ < 2^64`), then `λ² ∉ A`. **Consequence: the mirror of the `719`-member square-pair family is provably dead** — the first one-sidedness result for an entire pair family. |
| **4** | **Channel-width hierarchy** | Odd `m > 1` lies in `A` iff every `p^a ∥ m` satisfies `π(p^a) | m+1` (channel A) or `π(p^a) | m+3` (channel B). The widths of these channels mod 24 reproduce the **observed class abundances exactly**, re-derive Mandal–Mohan's odd-class exclusions `m ≢ 3, 9 (mod 24)` from scratch, and identify **class 1 as provably the narrowest class** — which is precisely the triple gateway. |
| **5** | **Pair asymmetry** | `(odd, even)` pairs admit a *single-modulus coincidence* (both memberships can be carried by the shared even `M`), which is why they are constructible and abundant. `(even, odd)` pairs **provably cannot**: the even side references `M` while the odd side references `M+2`/`M+4`, moduli that are disjoint with pairwise `gcd | 4`. No obstruction forbids them; the coincidence must simply be bought at natural density. |

**Status of the theorems:** classical, pen-and-paper proofs from standard inputs (Cassini/Catalan, purity and state-uniqueness of the Fibonacci recurrence mod `N`, Wall's theorem, Vinson's theorem, `π(p^k) = p^{k−1}π(p)` for non-Wall–Sun–Sun `p`). They are **not** machine-checked: formalising them needs Pisano-period infrastructure that Mathlib `v4.33.1` does not carry, which we state plainly rather than paper over.

### 2.2 Exact finite computational catalogues (dual-engine verified; re-verifiable here)

All four catalogues are bundled as compact CSV and are **independently re-decided from scratch** by [`verify_a111035_catalogs.py`](verify_a111035_catalogs.py) — see §4.

| Catalogue | Size | Content | Prior art |
|---|---|---|---|
| [`catalogs/class1_members_37.csv`](catalogs/class1_members_37.csv) | **`37`** members, up to **`72,097,704,167,160,097 ≈ 7.2 × 10^16`** | every known `m ≡ 1 (mod 24)` member of `A`, with full prime factorisation | the literature recorded **`2`** |
| [`catalogs/oddeven_pairs_322.csv`](catalogs/oddeven_pairs_322.csv) | **`322`** pairs (**`279`** new, of which **`125`** non-square) | explicit consecutive `(odd, even) ⊂ A` pairs; largest new non-square pair `(5 359 506 067 565 999, 5 359 506 067 566 000) ≈ 5.36 × 10^15` | non-square pair record stood at `2.5 × 10^8` |
| [`catalogs/square_pairs_719.csv`](catalogs/square_pairs_719.csv) | **`719`** pairs | the square family `(λ² − 1, λ²)`, `λ ≡ 0 (mod 12)`, `λ ≤ 10^8`, max `M = 9 894 119 361 379 344` | — |
| [`catalogs/class15_members_373.csv`](catalogs/class15_members_373.csv) | **`373`** members `≤ 10^10` | the second gateway class `m ≡ 15 (mod 24)` (`88` from the exhaustive range, `285` new) | — |

### 2.3 Exhaustive search bounds (machine-checked finite statements)

Recorded in full, with method, in [`SEARCH_BOUNDS.json`](SEARCH_BOUNDS.json):

| Search | Bound | Outcome |
|---|---|---|
| **full exhaustive** membership sieve over all `m` | **`2.62 × 10^8`** | `61,719` members, **`0` triples**, `0` `(even, odd)` pairs |
| class-1 (`m ≡ 1 mod 24`) exhaustive stride sieve | **`10^10`** | exactly **`8`** members, all gateway-vacant |
| class-15 (`m ≡ 15 mod 24`) exhaustive stride sieve | **`10^10`** | **`373`** members, all `(14, 15)`-vacant |
| square family `M = λ²`, `λ ≡ 0 (mod 12)` | `λ ≤ 10^8`, i.e. `M ≤ 10^16` | `719` left-pairs, **`0`** right-pairs, **`0`** triples |
| smooth even-member engine (`22`-prime `π`-smooth set) | complete `≤ 10^14` (+ partial `10^15` / `10^16` sweeps) | `4.01 M` even members `≤ 10^14`, `≈ 16 M` gateway trials, **`0`** `(even, odd)` pairs |

**Every single one of these is a negative result.** They narrow where a witness can be, and they do not produce one.

## 3. Why Q1.20 resists direct search (the honest explanation)

Two facts, proved and measured respectively, combine into the explanation.

1. **(Theorem 5, proved.)** Any triple forces an `(even, odd)` consecutive pair `(e, e+1)` with `e ≡ 0` or `14 (mod 24)`. In the `e ≡ 0` case `e+1` must be a **class-1** member; in the `e ≡ 14` case `e+1` is class-15 and `e` is class-14. By Theorem 4 class 1 is the narrowest class of all — the gateway is the scarcest possible object.
2. **(Measured, heuristic.)** Class-0 density among integers divisible by `24` decays like `≈ c · x^{−0.41}` (measured as a stable factor `≈ 0.39` per decade from `10^4` to `2.62 × 10^8`), while the class-1 population grows Carmichael-slowly (`8` members `≤ 10^10`; `37` catalogued `≤ 7.2 × 10^16`). Treating the two memberships of an `(even, odd)` pair as independent — which Theorem 5 says is the correct null model, since no single modulus can carry both — the expected pair count up to `2.62 × 10^8` is `≈ 0.016` (consistent with the `0` observed) and remains `O(10^{−2})` up to `10^16`.

So the first `(even, odd)` pair plausibly lies near `10^25` or beyond, and a triple additionally needs a class-23 member at `M − 1`, costing a further factor of roughly `x^{−0.41}`.

**The direction of the heuristic.** Under the standard Carmichael-analogue assumption `N₁(x) = x^{θ(x)}` with `θ(x) → 1`, the expected pair count **diverges**, so the heuristic answer to Q1.20 is **YES, triples exist** — but with the first witness astronomically beyond any feasible search. We stress again: this is a heuristic about a divergent expectation, not a proof of existence, and the problem is open in both directions.

**What this rules out.** It rules out the hope that Q1.20 is open merely because nobody looked far enough with the right sieve. It also rules out — via Theorem 5 and the `37` explicit class-1 members with vacant gateways, which jointly witness the consistency of every local condition — any disproof by congruence or parity obstruction.

## 4. Independent verification of everything bundled here

```
cd research_notes/wave50_fibonacci_means_a111035
python3 -O verify_a111035_catalogs.py
```

The script re-decides `m ∈ A111035` for **every** entry of **every** bundled catalogue — and for the neighbours of every entry — from scratch, in exact integer arithmetic, by **two independent `O(log k)` algorithms**:

- **engine A** — binary powering of the Fibonacci matrix `Q = [[1,1],[1,0]]` modulo `m`, using `Q^k = [[F_{k+1}, F_k], [F_k, F_{k−1}]]`;
- **engine B** — the fast-doubling recursion `F(2n) = F(n)·(2F(n+1) − F(n))`, `F(2n+1) = F(n)² + F(n+1)²`, evaluated modulo `m`.

A disagreement between the engines is reported as a failure, never silently resolved. The script additionally re-decides the primality of every factorisation prime by deterministic Miller–Rabin over the first `12` prime bases (proven correct below `3.3 × 10^24`), re-derives every `square` / `nonsquare` and `new` / `known` tag, and re-tests the gateway vacancy across all bundled members. It uses **no `assert` statement**, so it is unaffected by `-O`.

**Reference run (this release):**

```
[1/5] class-1 catalogue (m = 1 mod 24): 37 entries
      -> 37 distinct members, all re-verified
[2/5] (odd, even) consecutive pairs: 322 entries
      -> 279 new (beyond 2.62e8), of which 125 non-square
[3/5] square-family pairs (lambda^2 - 1, lambda^2): 719 entries
      -> lambda range 108..99469188, max M = 9894119361379344
[4/5] class-15 catalogue (m = 15 mod 24): 373 entries
      -> 373 distinct members, all re-verified
[5/5] gateway vacancy over all 2150 bundled members
      -> 0 (even, odd) pairs, 0 consecutive triples

membership decisions made : 3431
engine disagreements      : 0
failures                  : 0
VERDICT: PASS -- every bundled A111035 entry independently re-verified
```

The original discovery runs used a different pair of engines again (C `__int128` fast-doubling plus PARI/GP matrix powers as engine 1, pure-Python fast doubling as engine 2), so each bundled entry has now been decided by at least three independent implementations.

## 5. Credit and prior art

- The **question** is due to **Luca and Marques**.
- The **triple-class and pair-gateway framework**, including Theorem 1.24 and the odd-class exclusions, is due to **Mandal and Mohan**, [`arXiv:2611.32519`](https://arxiv.org/abs/2611.32519). Theorem 4 below *re-derives* their odd-class exclusions from the channel mechanism; it does not claim them.
- The sequence itself is **OEIS [A111035](https://oeis.org/A111035)**.
- The five structure theorems, the four catalogues, and the exhaustive bounds in [`SEARCH_BOUNDS.json`](SEARCH_BOUNDS.json) are the contribution of this work.

## 6. What would move the needle next (stated so others can take it)

1. **Prove the density statement** — "`(even, odd)` pairs have density `0` and expected count `~ x^{θ−0.41}`" — in the Luca / Mandal–Mohan style, using Theorem 1 plus the channel widths. The `37`-member catalogue and the `125` new non-square pairs are the supporting data. This is the most publishable thread.
2. **Build the class-14 constructive generator** (channel-2 pool over `z ≡ 2 (mod 4)` primes combined with a channel-H pool over `z`-odd primes, CRT residues `π/2 − 4`). Class-15 partners are `≈ 44 ×` denser than class-1, and nobody has built this generator. Expected yield is still `≪ 1` pair, but the territory is unexplored.
3. **Scale the CRT subset-product harvester** with a usable-prime table to `10^8` and the full configuration space. Realistic yield `500`–`2000` class-1 members `≤ 10^20`; expected pairs still `~10^{−1.5}`.
4. **Formalise Theorems 1–5 in Lean 4.33.1** by first building the missing `FibMod` / Pisano-period infrastructure. This would be the first formalised structure theory of A111035 — and, unlike Q1.20 itself, it is actually reachable.
5. **Do not** spend further compute on: odd `λ²` (Theorem 3 kills them), exhaustive sieving past `10^10` (the density math says it is hopeless), the `3, 9 (mod 24)` classes (empty), or odd members divisible by `5` (impossible).
