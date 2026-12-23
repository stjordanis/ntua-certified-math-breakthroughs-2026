# `mo-403860` / `mo-401706` — A Delta-Matroid / Alternating-Path Obstruction: No Pure Two-Mode Unweighted `{0,1}` Bipartite Gadget Computes `pm + 1` or `pm(G) + pm(H)`

> **Epistemic tier (`MATH-INV-01`): partial structural obstruction (proved).**
> The obstruction below is **proved** combinatorics. It rules out the **two most natural gadget designs** and **does not settle either MathOverflow question** — **both remain OPEN.** §4 states exactly which designs escape the argument. **`0` Lean 4 content exists for either target and none was submitted**; both upstream statements still carry `sorry`. Even with the combinatorics closed, both staged statements additionally require `Turing.TM2ComputableInPolyTime` witnesses, which is a multi-week Mathlib engineering effort in its own right.

- **Author:** Stylianos Iordanis (`stjordanis@mail.ntua.gr`), ORCID [`0000-0002-1217-5591`](https://orcid.org/0000-0002-1217-5591) · **Release:** `v2.28`, 2026-12-23
- **Upstream liveness at session time:** both MathOverflow questions (scores `2` and `8`) had **`0` answers**; both statements `sorry`; **`0` proof PRs**.

---

## 1. The two questions

- **`mo-403860` (the `+1` construction).** Is there a polynomial-time transform taking a bipartite graph `A` to a bipartite graph `B` with `pm(B) = pm(A) + 1`, where `pm` counts perfect matchings?
- **`mo-401706` (the sum construction).** Is there a polynomial-time transform taking a pair `(G, H)` to a single bipartite graph `F` with `pm(F) = pm(G) + pm(H)`?

Both are stated for **unweighted** `{0,1}` bipartite graphs. Both staged formalisations additionally demand a `Turing.TM2ComputableInPolyTime` witness for the transform.

## 2. The conservative-gadget model

Model the natural approach: `B ⊇ A` **conservatively** — new vertices `N`, and new edges touching only `N`, with the original parts `L` and `R` of `A` left untouched inside `L × R`. Expanding the permanent of `B` along which original vertices are covered by the gadget rather than by `A` gives

```
pm(B) = Σ_{S ⊆ L, T ⊆ R, |S| = |T|}  per(A[L∖S, R∖T]) · N_Γ(S, T),
```

where `N_Γ(S, T)` is the number of perfect matchings of the gadget on `S ∪ T ∪ N`. The family

```
{ X ⊆ L ∪ R : the gadget covers X ∪ N perfectly }
```

with its multiplicities obeys the **alternating-path (delta-matroid, symmetric exchange) axiom**. Everything below is a consequence of that axiom.

## 3. The obstruction

### 3.1 Parity lemma

Take two perfect matchings of the gadget and consider the components of their symmetric difference. A component whose two endpoints are matched *differently* by the two matchings has even length, so its endpoints lie on the **same** side of the bipartition; a component whose endpoints are matched the *same* way forces endpoints on **opposite** sides.

### 3.2 Two-mode kill — the `+1` version (`mo-403860`)

> **If `N_Γ(∅, ∅) ≥ 1` and `N_Γ(L, R) ≥ 1` and `n ≥ 2`, then `N_Γ(L∖{l}, R∖{r}) ≥ 1` for some `l ∈ L`, `r ∈ R`.**

*Proof.* Take any alternating path between the full-mode and the empty-mode perfect matchings. By §3.1 its endpoints are one `L`-vertex and one `R`-vertex; swapping along it exhibits a gadget matching in the mode `(L∖{l}, R∖{r})`. ∎

**Consequence.** The "pure selector" design — a unique empty mode, a unique full mode, and **all middle modes zero** — is **impossible for `n ≥ 2`**. With `A = K_{n,n}` the surviving middle term forces `pm(B)` to overshoot `n! + 1`.

### 3.3 Two-mode kill — the sum version (`mo-401706`)

> **No pure two-mode gadget computes `pm(G) + pm(H)` when `G = H = K_{n,n}`, regardless of gadget size.**

*Proof.* Let `F = G ⊎ H` plus a gadget with a unique "`G`-active" mode and a unique "`H`-active" mode. Count left and right endpoints in the symmetric difference of the two unique mode-matchings. Either the difference contains a `G → G` path — and a single swap along it lands on a balanced middle pattern whose `K_{n,n}` minor product is positive — or it contains an equal number of left-cross and right-cross `G → H` paths, and a double swap lands on a balanced middle pattern. Either way a forbidden middle pattern is realised, contradicting purity. ∎

### 3.4 What this explains

It explains, mechanically, **why every naive gadget produces a principal permanental-minor sum `Σ_S per(A[S])` instead of the target `pm(A) + 1`.** The middle modes are not an artefact of clumsy design; the exchange axiom forces them to be non-empty.

## 4. Limitation — stated plainly, because it is the whole caveat

The argument does **not** settle either question. Two escapes remain open:

1. **Middle-heavy weight patterns.** The counting equation `Σ_k (n−k)! · c_k = n! + 1` for `A = K_{n,n}` admits solutions concentrated on the middle, e.g. all weight on `|S| = |T| ∈ {n−1, n}`. The exchange argument says nothing against those.
2. **Non-conservative transforms.** The transform may output a `B` that does not contain `A` as a conservative subgraph at all. The whole model of §2 then fails to apply.

So: **`mo-403860` and `mo-401706` remain open.** What is proved is that the two most natural "modular gadget" designs cannot work, plus the mechanism explaining the recurring principal-minor-sum failure mode.

## 5. Why no Lean artefact

Two independent blockers, either of which suffices:

1. **The mathematics is not closed** (§4).
2. **Both staged statements require `Turing.TM2ComputableInPolyTime` witnesses.** Mathlib's polynomial-time TM2 layer has essentially no composition toolkit, so constructing a machine with a polynomial-time certificate is a multi-week engineering effort even given a correct gadget. The *disproof* direction is worse still: `¬ ∃ transform …` is a uniform lower bound against all polynomial-time machines, which current complexity theory cannot supply — nothing of the kind is known, and relativisation barriers do not even apply directly.

**Preserved here as an MathOverflow-answer / preprint seed.** Pushing the exchange obstruction toward either a full impossibility result for conservative transforms, or an explicit middle-weight gadget, is the most promising genuinely original direction opened by this triage.
