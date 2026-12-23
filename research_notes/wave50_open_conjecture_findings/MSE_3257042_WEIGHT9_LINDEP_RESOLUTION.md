# `mse-3257042` — Negative Resolution at Conjecture Level: the Weight-`9` Relation Has **Zero** Clausen Coefficient

> **Epistemic tier (`MATH-INV-01`): high-precision numerical refutation.**
> This is **not a proof and not a rigorous disproof.** It is a dual-engine, `300`-digit / `1024`-bit numerical exclusion that settles the formalised statement *at conjecture level* only. A rigorous disproof would require `ℚ`-linear-independence results for these constants that are **beyond current transcendence theory**; a proof is impossible if the statement is false. **`0` Lean 4 content exists for this target and none was submitted.** The upstream statement still carries `sorry`.

- **Author:** Stylianos Iordanis (`stjordanis@mail.ntua.gr`), ORCID [`0000-0002-1217-5591`](https://orcid.org/0000-0002-1217-5591) · **Release:** `v2.28`, 2026-12-23
- **Machine-readable receipts:** [`data/mse3257042_lindep_receipts.json`](data/mse3257042_lindep_receipts.json)

---

## 1. The constants

With `Ls_m(θ) = −∫₀^θ log^{m−1}|2 sin(t/2)| dt` the log-sine integral, `Cl_m` the Clausen function, `ζ` the Riemann zeta function, and

```
S₉ = Σ_{n ≥ 1} 1 / (n⁹ · C(2n, n)),
```

the question concerns a possible `ℚ`-linear relation at argument `θ = π/3` among `π·Ls₈(π/3)`, `Cl₈(π/3)`, `S₉`, and the weight-`9` zeta products. The formalised statement requires such a relation **with a non-zero coefficient `b` on the bare `Cl₈(π/3)`**.

## 2. The computation

**Engine 1 — PARI/GP `2.17.4`,** at `230` then `300` decimal digits. The log-sine integral was evaluated by **two independent quadratures** (direct double-exponential integration on `[0, π/3]`, and the substitution `u = 2 sin(t/2)`); the two agree to

```
dual-quadrature agreement exponent for Ls8 : 2^-755
```

**Engine 2 — python-flint `0.9`, Arb at `1024` bits,** sharing **no code** with Engine 1: `Cl₈`, `S₉`, the `ζ`-products and the identity-implied `Ls₈` were recomputed as certified balls.

## 3. Result 1 — the known weight-`9` identity, confirmed to full precision

The weight-`9` identity stated in the question body is confirmed at `300` digits with residual exponent `2^{-1007}`:

```
(2^10 · 9π / 7!) · Ls₈(π/3)
    = −216·S₉ − 13921·ζ(9) − 1296·ζ(2)ζ(7) − 6087·ζ(3)ζ(6) − 4428·ζ(4)ζ(5) − 192·ζ(3)³
```

## 4. Result 2 — the decisive finding: the Clausen coefficient is `0`

Running `lindep` on the `8` constants **exactly as formalised** returns, at both `230` and `300` digits, the *same* integer relation — and its `Cl₈` entry is zero:

| precision | `lindep` vector over `[LHS, Cl₈(π/3), ζ(9), ζ(2)ζ(7), ζ(3)ζ(6), ζ(4)ζ(5), ζ(3)³, S₉]` |
|---|---|
| `230` digits | `[ 1, 0, 13921, 1296, 6087, 4428, 192, 216 ]` |
| `300` digits | `[ −1, 0, −13921, −1296, −6087, −4428, −192, −216 ]` |

The two are the same relation up to overall sign. **The second entry — the coefficient on the bare `Cl₈(π/3)` — is exactly `0` at both precisions.**

The formalised statement demands `b ≠ 0` on bare `Cl₈(π/3)`, a **weight-`8`** constant, among **weight-`9`** constants. No such relation exists with coefficient height `≲ 10^25` — a conservative exclusion from `300`-digit lattice reduction. **This is a weight mismatch, and it is the whole content of the finding.**

## 5. Result 3 — supporting exclusions

- **`π·Cl₈(π/3)` is not in the weight-`9` span.** `lindep` returns only pseudo-relations: coefficients of height `≈ 10^27` with residual exponent `2^{-528}`, i.e. far above the working precision and therefore lattice noise, not a relation.
- **`Ls₈(π/3)` does not reduce over `ℚ` to `{Cl₈(π/3), πζ(7), π³ζ(5), π⁵ζ(3)}`** — the `m = 8` analogue of the known `m = 2, 4, 6` reductions. The `300`-digit `lindep` returns height-`10^50` garbage. **This is the structural reason the "triple relation" is missing at `m = 8`:** a depth-`2` constant enters at weight `8`, level `6`.

## 6. Internal control — the pipeline does find true relations

As a positive control on the same lattice machinery, `lindep` independently recovered

```
Cl₈(2π/3) = (128/129) · Cl₈(π/3)     [lindep vector [0, −128, 129, 0, 0, 0]]
```

which is exactly the classical duplication formula `Cl₈(2θ) = 2⁷[Cl₈(θ) + Cl₈(θ + π)]` evaluated at `θ = π/3`. A pipeline that recovers a known closed-form identity it was not told about is a pipeline whose *negative* results carry weight.

## 7. Cross-engine agreement, reported exactly

| quantity | Engine 1 (PARI, `300` digits) | Engine 2 (Arb, `1024` bits) | ball containment |
|---|---|---|---|
| `S₉` | `0.500328117739175224738248393531513628755473654225188468792048` | same to `±1.29e-61` | **True** |
| `ζ(9)` | `1.00200839282608221441785276923241206048560585139488875654860` | same to `±3.39e-60` | **True** |
| `Ls₈(π/3)` implied by the `b = 0` identity | `−5040.09632874785209831333776915655517613675639658364021796753` | same to `±5.06e-58` | **True** |
| `Cl₈(π/3)` | `0.869393074526904164202237515853591461258221413703846302474904` | same to `±9.63e-62` **via the `polylog(8)` route** | **True** |

**Reported in full for honesty:** the Arb run's *first* `Cl₈` expression used a different Clausen normalisation and did **not** contain the PARI value (`containment: False`). Recomputing it as `Im polylog(8, e^{iπ/3})` — the same definition PARI uses — gives agreement to `±9.63e-62`. The disagreement was a normalisation convention in the second engine's first attempt, not a disagreement about the constant; it is recorded here rather than trimmed, and it does not touch Results 1–3, none of which depends on that first expression.

## 8. Honest verdict

**The formalised statement is false at conjecture level.** The honest answer to the MathOverflow question is:

> *No depth-`1` triple relation exists for `m = 8`; the complete weight-`9` relation has no Clausen term.*

A **rigorous** disproof needs `ℚ`-linear-independence results beyond current mathematics. A proof is impossible if the statement is false. The target is therefore **not Lean-closable in principle** and was retired with the receipts above — **`0` Lean files, `0` upstream submissions, upstream statement still `sorry`.**

**Next step for anyone picking this up:** the correct depth-`2` reduction of `Ls₈(π/3)` over a Nielsen / multiple-Clausen basis could be *discovered* numerically with an extended PSLQ basis. That is a publishable numerical-identity note — and still not Lean-closable.
