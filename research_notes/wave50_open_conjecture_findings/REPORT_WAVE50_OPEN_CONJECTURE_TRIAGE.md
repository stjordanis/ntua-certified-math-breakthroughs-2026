# Wave-50 Open-Conjecture Triage — Three Dual-Verified Findings on Live `0`-Proof-PR Targets

> ## :warning: EPISTEMIC HEADLINE
>
> **None of the three findings below is a Lean 4 certified proof, and none claims to be.** This directory contains **`0` Lean 4 files**, **`0` proofs**, **`0` reductions, and `0` upstream submissions**. All three underlying problems were live `0`-proof-PR targets whose upstream statements still contain `sorry`, and they **still do**. Nothing here was submitted upstream, and nothing here was appended to any proof queue.
>
> Each finding is classified under `MATH-INV-01` below, at its honest tier. Two are *negative* or *partial* results; one is an *exact finite computational extension*. None resolves its parent research question.

- **Author:** Stylianos Iordanis (`stjordanis@mail.ntua.gr`), ORCID [`0000-0002-1217-5591`](https://orcid.org/0000-0002-1217-5591)
- **Release:** `v2.28`, 2026-12-23
- **Companion package:** [`../wave50_fibonacci_means_a111035/`](../wave50_fibonacci_means_a111035/) (original number-theory research on OEIS A111035)

---

## The three findings at a glance

| # | Target | Finding | `MATH-INV-01` tier | Lean 4 claim |
|---|---|---|---|---|
| **1** | [`mse-3257042`](MSE_3257042_WEIGHT9_LINDEP_RESOLUTION.md) | **Negative resolution at conjecture level.** The formalised statement asks for a `ℚ`-relation with a **non-zero** coefficient on the bare weight-`8` constant `Cl₈(π/3)` among weight-`9` constants. A `300`-digit PARI/GP `lindep` plus an independent `1024`-bit Arb cross-check show the only relation that exists has **`Cl₈` coefficient `= 0`** — a weight-`8`-vs-weight-`9` mismatch. Coefficient heights up to `≈ 10^25` are excluded. | **High-precision numerical refutation.** Not a proof: a rigorous disproof needs `ℚ`-linear-independence results beyond current transcendence theory. | **NONE** |
| **2** | [`oeis-a385658`](OEIS_A385658_EXTENSION_N501_640.md) | **Exact extension beyond the published b-file.** Zhi-Wei Sun's b-file certifies `n ≤ 500`; we re-certify all of it (`0` failures) and extend to **`n = 501..640`** — **`140` new exact least primes**, max `33,721`, **`0` counterexamples**. | **Exact finite computational verification.** Each of the `140` values is an exactly decided finite statement. The conjecture for all `n` remains open. | **NONE** |
| **3** | [`mo-403860` / `mo-401706`](MO_403860_401706_DELTA_MATROID_OBSTRUCTION.md) | **Partial structural obstruction (proved).** A delta-matroid / alternating-path exchange argument rules out **pure two-mode unweighted `{0,1}` bipartite gadgets** for both the `pm + 1` construction and the `pm(G) + pm(H)` construction, for all `n ≥ 2`. This explains why every naive gadget yields a principal permanental-minor sum `Σ_S per(A[S])` instead of the target. | **Partial structural obstruction.** Proved, but it rules out only the two most natural designs. Both MO questions **remain open**. | **NONE** |

---

## Upstream liveness, verified before any work began

All seven statement files touched by this triage on `lefttosolve2/open-math-agents` HEAD still contained `sorry` at session time (`oeis-a061220`, `mo-325892`, `mse-3257042`, `oeis-a385658`, `mo-403860`, `mo-401706`, `mo-275037`). Every merged pull request touching those ids is a **statement-only** PR; the one extra closed PR per id was closed unmerged. All four MathOverflow questions carried **`0` answers** when checked against the StackExchange API on 2026-12-23. So all six targets were confirmed live with **`0` open or merged proof PRs** before any computation was spent on them.

## Why no Lean 4 artefact was produced (the gate that was deliberately not forced)

The Phase-2 trigger for this programme is a *complete verified zero-`sorry` proof or disproof*. **No target reached it**, and the honest breakdown is:

- **`mse-3257042`** was resolved negatively *at conjecture level*, but a rigorous disproof is not reachable with current mathematics — and a proof is impossible if the statement is false. Not Lean-closable **in principle**; retired with receipts.
- **`oeis-a385658`** and **`oeis-a061220`** are computationally unfalsified conjectures where only a **counterexample** would have been formalisable. The `ℚ`-reducibility channel for `a385658` is empty through `n = 640`; `a061220` is already community-verified to `n ≤ 70`, which caps the value of any local hunt (feasible only to `n ≈ 20`). An independent Murnaghan–Nakayama cross-check to `n ≤ 14` reproduced A061220 exactly (`−1, −1, −1, −2, −3, −6, −16, −36, −91, −224, −768, −2420, −7854`) and confirmed that for `n ≥ 7` the global argmin class is itself the transposition class.
- **`mo-403860` / `mo-401706`** are the most mathematically interesting pair, but (a) the mathematics is not closed, and (b) both staged statements additionally require `Turing.TM2ComputableInPolyTime` witnesses — a multi-week Mathlib engineering effort even with the combinatorics in hand.
- **`mo-325892`** needs a "no admissible ideal realises `n₂`" certificate over an infinite, non-discrete ideal family; no finite computation can produce it. Skipped after audit.
- **`mo-275037`** needs an uncountable, `κ`-uniform, intersecting family with all intersections `< κ` and chromatic number exactly `3`; countable families are always `2`-colourable by fresh-point disjointification, ultrafilter families fail `3`-colourability, and tree-branch families fail non-`2`-colourability. The required object runs into completely-separable-MAD-type technology, open in ZFC in related settings.

**No proof PR was fabricated, no statement was weakened, and no proof queue was appended to.** That is the finding of record for Phase 2.

---

## Independent verification of what is bundled

| Finding | Independent receipt bundled here |
|---|---|
| `mse-3257042` | Two engines with **zero shared code**: PARI/GP `2.17.4` at `230` then `300` decimal digits (log-sine integral by two independent quadratures, agreeing to `2^{-755}`), and python-flint `0.9` Arb at `1024` bits. Receipts and exact `lindep` vectors in [`MSE_3257042_WEIGHT9_LINDEP_RESOLUTION.md`](MSE_3257042_WEIGHT9_LINDEP_RESOLUTION.md); machine-readable in [`data/mse3257042_lindep_receipts.json`](data/mse3257042_lindep_receipts.json). |
| `oeis-a385658` | Re-verified for this release by a **second, independent implementation**: `τ(1..640)` recomputed via **Niebur's convolution formula** (not the eta-product route used in discovery) and irreducibility re-decided by a **full flint factorisation** (not the original DDF-early-exit + Rabin routine). Result **`140 / 140` irreducibility re-verified, `8 / 8` sampled least-ness re-verified, `0` failures** — receipt in [`data/a385658_reverification_receipt.json`](data/a385658_reverification_receipt.json), values in [`data/a385658_least_primes_501_640.csv`](data/a385658_least_primes_501_640.csv). |
| `mo-403860` / `mo-401706` | A combinatorial proof, stated in full with its limitation in [`MO_403860_401706_DELTA_MATROID_OBSTRUCTION.md`](MO_403860_401706_DELTA_MATROID_OBSTRUCTION.md). It is pen-and-paper mathematics and carries **no** machine certificate; the limitation section states exactly which gadget designs escape the argument. |

## Recommended next moves (stated so others can take them)

1. **`mo-401706` / `mo-403860`** — push the delta-matroid exchange obstruction toward either a full impossibility result for conservative transforms, or an explicit middle-weight gadget. This is the most promising genuinely original vein opened here, and an MathOverflow answer can be drafted directly from the obstruction note.
2. **`oeis-a385658`** — the scan infrastructure now exists; extending to `n ≈ 2000` is cheap on any spare machine. Expected value is low (the conjecture looks robust), but the range is free.
3. **`mse-3257042`** — the correct depth-`2` reduction of `Ls₈(π/3)` over a Nielsen / multiple-Clausen basis could be *discovered* numerically with an extended PSLQ basis. That would be a publishable numerical-identity note, though still not Lean-closable.
