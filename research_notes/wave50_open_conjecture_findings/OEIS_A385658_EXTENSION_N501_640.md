# `oeis-a385658` — Exact Extension of Zhi-Wei Sun's Conjecture Beyond the Published b-File: `140` New Least Primes for `n = 501..640`

> **Epistemic tier (`MATH-INV-01`): exact finite computational verification.**
> Each of the `140` new values below is an **exactly decided finite statement** — no floating point, no probabilistic shortcut in the final decision. **The conjecture for all `n` remains OPEN**: extending a verification range is not a proof, and `0` counterexamples found is not a theorem. **`0` Lean 4 content exists for this target and none was submitted**; the upstream statement still carries `sorry`. The only Lean-closable outcome here would have been a *counterexample*, and the search found none.

- **Author:** Stylianos Iordanis (`stjordanis@mail.ntua.gr`), ORCID [`0000-0002-1217-5591`](https://orcid.org/0000-0002-1217-5591) · **Release:** `v2.28`, 2026-12-23
- **Data:** [`data/a385658_least_primes_501_640.csv`](data/a385658_least_primes_501_640.csv) · **Receipt:** [`data/a385658_reverification_receipt.json`](data/a385658_reverification_receipt.json)

---

## 1. The conjecture

Let `τ` be Ramanujan's tau function (OEIS [A000594](https://oeis.org/A000594)), the coefficient of `q^n` in `q · Π_{j ≥ 1} (1 − q^j)^{24}`, and set

```
P_n(x) = Σ_{k=1}^{n} τ(k) · x^{n−k}     (monic, degree n − 1).
```

**Conjecture (Zhi-Wei Sun, 2025; OEIS [A385658](https://oeis.org/A385658)).** *For every `n > 1` there exists a prime `p < 2n(n+1)` such that `P_n` is irreducible modulo `p`.* The sequence `a(n)` records the **least** such prime (and `1` if none exists).

The published b-file certifies `n ≤ 500`.

## 2. What was established

| Range | Result |
|---|---|
| `n = 2..500` (**re-certification of the published b-file**) | **`0` failures.** Every claimed least prime `a(n)` satisfies `a(n) < 2n(n+1)` and does give `P_n` irreducible mod `a(n)`, verified by an exact Rabin test. |
| `n ≤ 60` (**least-ness spot-check against OEIS**) | **`0` mismatches.** |
| **`n = 501..640` (fresh territory, beyond all published data)** | **The conjecture holds for all `140` values.** All `140` exact least primes recorded; **maximum least prime `33,721`** (attained at `n = 610`); the corresponding bound `2n(n+1)` in this range reaches `820,480`. |
| **Counterexamples** | **None.** |

A counterexample was the *only* Lean-closable outcome: a monic `P_n` reducible over `ℚ` is reducible modulo every prime, which would have given a clean, self-contained disproof. **The `ℚ`-reducibility channel is empty through `n = 640`.**

### Sample of the new values

| `n` | `a(n)` | | `n` | `a(n)` | | `n` | `a(n)` |
|---|---|---|---|---|---|---|---|
| `501` | `1427` | | `540` | `30071` | | `610` | **`33721`** |
| `502` | `1613` | | `560` | `61` | | `620` | `593` |
| `503` | `2647` | | `580` | `8737` | | `639` | `10399` |
| `520` | `7577` | | `600` | `15439` | | `640` | `1493` |

The complete table of all `140` values, each with its bound `2n(n+1)` and a `p_below_bound` column, is in [`data/a385658_least_primes_501_640.csv`](data/a385658_least_primes_501_640.csv).

## 3. Method (discovery run)

`τ(1..640)` was computed from `Δ = q · E^{24}` with `E = Π_{j ≥ 1}(1 − q^j)` expanded by the pentagonal number theorem and raised by truncated squarings, then sanity-checked against A000594. Irreducibility modulo `p` was decided **exactly** by distinct-degree factorisation with early exit plus a Rabin test, using python-flint `0.9` (`pow_mod` / `compose_mod` Frobenius binary exponentiation). Total runtime `1,237.5 s`.

## 4. Independent re-verification for this release

The bundled values were re-decided for `v2.28` by a **second implementation that shares no algorithm with the discovery run**:

- **`τ` by Niebur's convolution formula** — in exact integer arithmetic,
  ```
  τ(n) = n⁴σ(n) − 24 · Σ_{i=1}^{n−1} (35i⁴ − 52i³n + 18i²n²) · σ(i) · σ(n−i),
  ```
  which is wholly different from the eta-product route used in discovery. The recomputed `τ(1..10) = 1, −24, 252, −1472, 4830, −6048, −16744, 84480, −113643, −115920` matches A000594 exactly.
- **Irreducibility by a full flint factorisation** — the polynomial is completely factored and accepted only if the factorisation is a **single factor of multiplicity `1` and of the full degree `n − 1`**. A full factorisation contains none of our own early-exit logic, so it cannot inherit a bug from the discovery routine.
- **Primality of each `a(n)` by deterministic Miller–Rabin** over the first `12` prime bases.

**Result:**

```
tau(1..10) -> A000594 match: True
tau recomputed to n=640 via Niebur in 0.2s
csv rows: 140
irreducibility re-verified: 140 / 140
least-ness re-verified: 8 / 8 sampled n ([501, 502, 503, 504, ...])
failures: 0
VERDICT: PASS
```

**Scope of the re-verification, stated exactly:** irreducibility at `a(n)` was re-decided for **all `140`** values. **Least-ness** — that no smaller prime also works — was re-decided for a **bounded sample of `8`** values (`n = 501..508`), since least-ness requires testing every prime below `a(n)` and is what dominates runtime. The remaining `132` least-ness claims rest on the discovery run alone and are labelled as such here rather than presented as doubly verified.

## 5. Credit

The conjecture and the published b-file (`n ≤ 500`) are due to **Zhi-Wei Sun**; the sequence is OEIS [A385658](https://oeis.org/A385658), with `τ` from OEIS [A000594](https://oeis.org/A000594). The re-certification of `n ≤ 500`, the `140` new values for `n = 501..640`, and the independent re-verification above are the contribution of this work.
