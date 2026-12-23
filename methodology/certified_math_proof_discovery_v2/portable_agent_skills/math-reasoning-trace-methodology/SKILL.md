---
name: math-reasoning-trace-methodology
description: Use when attacking open mathematical conjectures, designing proof architectures, improving extremal constants (teorth/optimizationproblems, lefttosolve, FormalConjectures), formalizing proofs in Lean 4, or verifying optimization bounds (MIPLIB, SCIP, VIPR). Operationalizes concrete discovery, early falsification, multi-lens pivoting, parameter-order discipline, bottleneck tightening, and post-draft gap-auditing tactics distilled from all 10 OpenAI Math reasoning traces (openai/math/tree/main/reasoning_traces), wired to Lean 4.33.1, the 26-tool CAS toolbox, MATH-INV-01..04 epistemic tiers, and zero-leak IP hygiene.
license: Apache-2.0
---

# Mathematical Proof-Discovery & Verification Methodology

Operational playbook distilled from forensic study of all **11 files (10 problem families, 202 pages)** in `https://github.com/openai/math/tree/main/reasoning_traces` (Families `007`, `017`, `087`, `102`, `159`, `197`, `221`, `271`, `287`, `362`), adapted to research workflows spanning **Lean 4.33.1**, `teorth/optimizationproblems` exact-rational world records, `lefttosolve` Tier-2 reductions & full proofs, **MIPLIB / SCIP / VIPR** exact verification, and the **26-tool CAS super-toolbox**.

> **Epistemic Ground Rule:** Reasoning traces are *discovery engines*, NEVER proof certificates. Informal self-audits catch 90%+ of structural errors early, but **only** machine-checked Lean 4.33.1 proofs (0 `sorry`), exact rational/LRAT/VIPR certificates, or rigorous ball enclosures (`python-flint`) promote a claim to Tier 1 / Tier 2 (`MATH-INV-01`).

> **Multi-Agent Orchestration Companion:** When scaling these single-trace tactics into prover/verifier *rounds* on an open problem (orchestrator + parallel briefed provers + dual adversarial verifiers + verified-lemma/dead-end ledgers + abstention gates + Lean AND-OR blueprint DAGs), follow the Google Cogentic/Aletheia/LEAP distillation in the `certified-math-stack` skill: `certified-math-stack/references/google-proof-discovery-protocol.md` (SKILL.md section 5 has the 8-step loop).

---

## 1. Phase 0 — Bi-Directional Triage & Assumption Edge-Probing (Before Sinking Compute)

Never commit to a long proof attempt before testing whether the statement is **false at a boundary** or **structurally obstructed**.

1. **Probe Every Hypothesis Edge First** (`mezard-parisi-formula.pdf/.tex` §1; `basic-semidefinite-threshold-np-hardness.pdf` §1):
   - Perturb each hypothesis to its boundary before proving: non-integrable prefactors, asymmetric fields, interactions approaching positivity boundaries (`|b * prod f_l| -> 1`), repeated variable occurrences, duplicate constraint scopes, or degenerate small dimensions.
   - Use trivial/constant instances (e.g., constant interactions in `mezard-parisi-formula.tex`, finite groups in `kaplansky-direct-finiteness-characteristic-two.pdf`, orthant/simplex in `symmetric-and-general-mahler-conjectures.pdf`) as an immediate **normalization check** on definitions and signs.
2. **Run a 5-Minute Computational Falsification Sweep** (26-tool CAS toolbox):
   - Combinatorial / graph / Ramsey / coloring: `nauty` (`geng`/`genbg`/`directg`), `plantri`/`fullgen`, `OR-Tools` CP-SAT, `clingo` ASP, `PySAT`/`CaDiCaL`/`Kissat`.
   - Number theory / Diophantine / modular / lattices: `PARI/GP` (`cypari2`: `lindep`, `thue`, `ellinit`, `mfinit`), `python-flint` (`fmpz_mat.lll`, `fmpz_poly.factor`, `arb`/`acb`), `gmpy2`.
   - Group / algebra / ideals: `GAP` (`SmallGroups`, `CharacterTable`), `Singular`, `Macaulay2`.
   - Convex / polyhedral / inequalities: `Normaliz`, `lrslib`, `cddlib`/`pycddlib`, `cvc5` (`QF_NRA`), `Z3`, `WolframScript`.
3. **Obstruction-to-Blueprint Polarity Flip** (`kaplansky-direct-finiteness-characteristic-two.pdf` §1–15; `free-group-factor-isomorphism.pdf` §1–7):
   - Maintain a **shared obstruction log** across failed proof attempts. When 3+ independent proof lenses break at the *exact same structural wall*, **invert the wall into a constructive blueprint** for the opposite truth value:
     * *Example (`kaplansky-direct-finiteness-characteristic-two.pdf` §11–14):* Characteristic-0 lifting failed because regular vertex degree `D = 0` in char 2 kills the double-count `D * sum W_v = 0`. Inverting that exact obstruction yielded the punctured affine-line counterexample over `F_q` (`q = 2^h`) where local line sums vanish (`sum_{v in f} x_v x_v^T = 0`) yet global sum is `-I_m`.
     * *Example (`free-group-factor-isomorphism.pdf` §1–7):* Every candidate non-isomorphism invariant (width dimension, Fox derivatives, Julg–Valette index, continuous `L^2`-cohomology) collapsed under rough measurable generator changes (`P(V) - U` small while derivatives blow up). Flipping polarity turned rough logarithmic perturbations (`S = Arg(C)`, spectral-cutoff prefix inverse `h = R P* Q^{-1} E delta_e`) into an affirmative absorption construction.

---

## 2. Phase 1 — The "Too-Strong-Result" & Calibration-Model Self-Falsification Gate

The single highest-ROI bug detector observed across all 10 traces is testing every intermediate lemma against **impossible consequences** and **known calibration models** *before* investing time proving it.

| Gate Test | Concrete Check | Trace Precedent |
| :--- | :--- | :--- |
| **Absurd-Generalization / Hypothesis-Usage Alarm** | Substitute an object *outside* the conjecture's special hypothesis (a Liouville number, an arbitrary real, a generic non-sofic/amenable extreme, a constant function in a reflecting box). **If your lemma still goes through, it is FALSE** — an essential cost or hypothesis was dropped. | `irrationality-exponent-of-pi.pdf` §1 (*"Then Roth would give exponent 2 all numbers"*), §6 (*"irrationality measure arbitrarily close to 1? Must examine why impossible"*), §7 (*"Extra huge slack even mu=2, impossible => missing y amplitude/length cost"*), §45 (*"would work for any transcend, contradiction with Liouville"*). `spontaneous-magnetization-quantum-heisenberg-ferromagnet.pdf` §4 (reflecting-box constant-function & ferromagnetic-correlation checks). |
| **Static-Pole / True-Value Symmetry Trap** | Check whether your contradiction mechanism applies equally to the *true* object (e.g., substituting the actual value `t = 1/pi`, or a known valid solution). If it kills the ground truth too, your contradiction is spurious. | `irrationality-exponent-of-pi.pdf` §19 (*"Strategy need target small coefficients at true, not divide by static pole independent of t"*). |
| **Extremizer Saturation & Calibration Suite** | Evaluate every intermediate inequality on the **conjectured extremizer(s)** AND a diverse calibration suite (Euclidean ball, cube, crosspolytope, simplex/orthant, Hanner polytopes, 24-cell, Birkhoff polytope, PSD cone, Lorentz cone). Any violation kills the lemma immediately; any *strict slack* on the equality case warns that the complementary factor must turn negative! | `symmetric-and-general-mahler-conjectures.pdf` §7 (*"stronger than Mahler => random unequal endpoints"*), §15 (*"Ball violates desired geometric mean inequality!"*), §17 (*"direct criterion fails globally for PSD cones!"*), §25 (Lorentz cone reverses trace bound), §31 (oblique slice of orthant gives strict surplus => *"iterative scalar >= e false"*), §44–48 (orthant `C = R_+^m, T = 0` maintained as exact regression oracle). |
| **Conservation / Product-Formula Invariant Check** | Check whether a claimed gain violates a conservation law (volume count, Artin product formula distributing archimedean vs. finite places, rank-1 perturbation, `GL` invariance). | `irrationality-exponent-of-pi.pdf` §3 (*"Filtration cannot contradict pure volume"*), §10 (*"product formula distributes arch/finite"*). `symmetric-and-general-mahler-conjectures.pdf` §18 (*"translation of all vertices equivalent GL!"*). |

---

## 3. Phase 2 — Decomposition, Local-to-Global Obstructions & Structural Splits

When a direct global bound fails, decompose by **structural role** rather than uniform size:

1. **Preserve Signed Cancellation BEFORE Taking Absolute Values** (`relativistic-vlasov-maxwell.pdf` §1, §4–5; `ordinary-two-point-correlations.pdf` §2; `symmetric-and-general-mahler-conjectures.pdf` §12, §34; `quasipolynomial-arithmetic-progressions.pdf` §6):
   - **Anti-pattern:** Applying the triangle inequality or stripping return/coupling factors pointwise before integrating/summing destroys cancellation and loses fatal powers (e.g., losing `sqrt(w)` in Vlasov–Maxwell, or destroying singleton-prime cancellation in Chowla/Elliott).
   - **Tactic:** Combine transport + acceleration kernels *before* bounding and integrate by parts along fixed particle labels (`IBP trades source acceleration for boundary and receiver acceleration coupling`); retain return factors inside primewise sums; use operator/Schur-multiplier norms instead of entrywise absolute sums.
2. **Two-Band / Role-Separated Decompositions** (`ordinary-two-point-correlations.pdf` §2–3; `spontaneous-magnetization-quantum-heisenberg-ferromagnet.pdf` §3–4):
   - Stop forcing one parameter band or one random process to serve two conflicting roles.
   - Split primes into **core band `C`** (uncentered, heavily weighted to pay for narrow intervals and return steps) vs. **center band `Z`** (centered marks `1_{p|n} - 1/(4p)` supplying signed cancellation).
   - Split stochastic dynamics into **exposed-trajectory clocks** vs. **independent completion/hole clocks**, computing conditional first moments (`E bigwedge^k Pi = bigwedge^k K` + Schur complement) *before* conditioning on global cycle avoidance.
3. **Shift Depths / Offset Splits to Break Resonance & Align Denominators** (`mezard-parisi-formula.pdf/.tex` §2–3):
   - When dividing by small exponent gaps blows up continuity errors, **shift every internal branching depth by one level** so new splits miss old branching depths; each new branching vertex then pays a distinct fresh-divergence factor matching the denominator normalization, controlled on average by bounded vector-martingale squared increments.
4. **Strict vs. Buffered Patches & Margin Protection** (`quasipolynomial-arithmetic-progressions.pdf` §33–39):
   - Replace fragile sharp indicator sets with **paired strict/buffered cutoffs** (`E[f * B_-] > a * E[B_+]`) so small refinement perturbations never trigger boundary tangencies or collapse mass.
5. **Existential-to-Abundant Upgrade via Randomized Unions & Expectation Charging** (`basic-semidefinite-threshold-np-hardness.pdf` §6, §8; `spontaneous-magnetization-quantum-heisenberg-ferromagnet.pdf` §3, §5):
   - When an imported inverse theorem only yields *one* good slice of tiny probability (`2^{-mr}`), **randomize the union of good fibers** to prove constant-probability abundance by contradiction.
   - Charge irregular anchors **individually in expectation** instead of taking a fatal union bound over the whole test set; use weighted time-averages (`w(u), W(u)` with `int w^2/W = 4/s` + Young's inequality) to absorb overlap into gradient dissipation without all-time regularity.
6. **Monotone Integer Potentials & Abstract Minimal Counterexamples** (`quasipolynomial-arithmetic-progressions.pdf` §21, §24, §34; `kaplansky-direct-finiteness-characteristic-two.pdf` §13, §16):
   - Certify termination of recursive rank/degree downgrades with an explicit positive integer potential (e.g., `sum_h h * dim(W_h)`, dropping by `>= 1` per violation).
   - In minimal-counterexample arguments, minimize over the **broadest abstract combinatorial class** satisfying the balance inequalities (e.g., all planar balanced graphs rather than only drawable word-reduction diagrams) so contractions stay inside the class.

---

## 4. Phase 3 — Multi-Lens Representation Pivot Matrix

When one lens stalls on a structural wall (e.g., volume barrier, non-commutativity, word-problem intractability, or sparse holes), **pivot representation** deliberately using this trace-distilled routing table:

| Stuck Obstruction | Winning Representation Pivot | Trace Precedent | Local CAS / Formal Tool |
| :--- | :--- | :--- | :--- |
| Real polytope / induction loses constants at every dimension | **Complexification + conformal boundary law + Stokes/Hessian** (`f(zeta) = (8/pi^2) sum_{odd} zeta^k/k^2` triangle wave) OR **homogenize body to cone** (`chi_C(V) chi_D(U) >= 1`) + **biased Gaussian polar-proximal maps** | `symmetric-and-general-mahler-conjectures.pdf` Part I §1, Part III §19–48 | `WolframScript`, `python-flint` (`arb`/`acb`), `Normaliz`/`lrslib` |
| Rectangular degree box hits volume / Roth barrier | **Anisotropic weighted simplex support** (`sum e_i/d_i <= 1`) + **coordinatewise unitriangular truncation** + **projective blowup ampleness** (curve degree inequality `h_C >= t e_C`) | `irrationality-exponent-of-pi.pdf` §31–45 | `PARI/GP`, `python-flint`, `Singular`, `Macaulay2` |
| Word problem / group presentation collapse | **Punctured affine-line incidence geometry** (`sum_{v in f} x_v x_v^T = 0`, `sum_v x_v x_v^T = -I_m`) + **planar balanced bipartite Euler contradiction** (`B <= E/3`, `W <= E/2+1/2`, `F <= E/6+1`) | `kaplansky-direct-finiteness-characteristic-two.pdf` §11–16 | `GAP`, `Singular`/`M2`, `PySAT`/`OR-Tools`, `nauty`/`plantri` |
| Linear / Gaussian / cyclic tests cheated by adaptive provers | **Shift-equivariant nonlinear finite-field quadratic gadget** (`Q(x) = (x_2 x_3, x_1 x_3, x_1 x_2)` over `F_{2^d}^3`) + **harmonic rank-loss potential** + **exact table folding** | `basic-semidefinite-threshold-np-hardness.pdf` §5–12 | `cvc5`/`Z3`, `OR-Tools`, `PySAT`/`CaDiCaL` |
| Sparse holes defeat upper-only `L^2` / linear-forms counting | **High-moment `L^p` / entropy (`p = log(1/alpha)`)** + **concave potential `(uv)^{1/4}`** + **mixed-difference witness cover** + **warm/cold layered degree budgets** | `quasipolynomial-arithmetic-progressions.pdf` §2, §10, §28–39; `ordinary-two-point-correlations.pdf` §4 | `python-flint`, `WolframScript`, `cvc5` |
| Unbounded operators / rough generator changes | **Bounded Borel logarithm** (`S = Arg(C)`, `||sum h(g) S_g|| <= 3 pi ||h||_2`) + **spectral-cutoff prefix inverse** (`h = R P* Q^{-1} E delta_e`) + **inverse Nielsen move** | `free-group-factor-isomorphism.pdf` §6–7 | `WolframScript`, `python-flint`, `Lean 4.33.1` |
| Non-commuting matrix feedback / quadratic error | **Symmetrized matrix Riccati cancellation** (`lambda T^2 + C o T + K = 0` in Loewner order, zero commutativity assumed) + **Codazzi / Hessian-symmetry defect** | `symmetric-and-general-mahler-conjectures.pdf` §29, §36, §42, §48 | `WolframScript`, `cvc5`, `python-flint` |

---

## 5. Phase 4 — Parameter-Order DAG & Bottleneck Constant Tightening

1. **Write the Quantifier / Parameter-Dependency DAG Explicitly** (`quasipolynomial-arithmetic-progressions.pdf` §20, §28–38; `basic-semidefinite-threshold-np-hardness.pdf` §7–12; `irrationality-exponent-of-pi.pdf` §33–43; `relativistic-vlasov-maxwell.pdf` §2–5; `spontaneous-magnetization-quantum-heisenberg-ferromagnet.pdf` §4–6):
   - List every constant and parameter in strict declaration order (`C_1 -> C_2 -> ... -> scale N`). Verify the graph is a **DAG** (zero back-edges!).
   - **Tower-Blowup Detector:** Separate **additive/linear ("warm")** resource updates from **multiplicative/polynomial ("cold")** precision updates. Never let a recurrence like `P_{j+1} = P_j + (2 + P_j)^E` run for `O(log p)` steps when you need `poly(p)`; enforce a **strictly triangular layer inequality** (`Q_j^{out} <= q_j + poly(p, d_*, q_{>j})`) so current/lower widths never feed back into higher layers!
   - **Simultaneous Regime Balancing:** Pick scaling exponents to satisfy competing limits jointly (e.g., `beta = k^{-2/3}` so `k * beta^2 -> 0` AND `k * beta -> infinity` in `basic-semidefinite-threshold-np-hardness.pdf` §12; shortening stability windows by `(M^2 + A log P)^{-1}` in `relativistic-vlasov-maxwell.pdf` §2–5).
   - **Uniformity Audit on Imported Theorems:** Before invoking any external theorem (repetition, inverse theorem, equidistribution, continuation), verify its hidden constants do **not** depend on a parameter you plan to grow later (e.g., swapping Raz's alphabet-dependent repetition for Rao / Dinur–Steurer alphabet-independent repetition in `basic-semidefinite-threshold-np-hardness.pdf` §6–9).
2. **Systematic Bottleneck-Constant Tightening** (`symmetric-and-general-mahler-conjectures.pdf` §37–45; `irrationality-exponent-of-pi.pdf` §33–39):
   - **Never add separate suprema of correlated profiles!** Retain correlations between derivative and curvature profiles across compact regions (`mahler` §37).
   - **Recover Discarded Positive Terms:** When a numerical margin fails by a few percent, inspect every positive variance/Hessian term dropped earlier (e.g., `mahler` §39–41: recovering discarded variance `V_q = bar(q^2) - bar(q)^2` yielded a cubic lower bound `V_q / h^2 >= v_h z^3 / (3 * 0.193)` that absorbed the entire middle-width endpoint penalty!).
   - **Three-Regime Analytical Split + Machine-Certifiable Polynomial Positivity:**
     1. *Short intervals:* Peano kernels / Taylor expansions with explicit remainder bounds.
     2. *Compact middle:* Clear transcendental/hyperbolic denominators (e.g., multiply by `(sinh h / h)^2`), reduce to univariate polynomial positivity `T(l + d u) > 0` on `[0, 1]`, and certify via **Bernstein basis coefficients** `b_r = sum_{i<=r} (C(r,i)/C(n,i)) c_i > 0` (`mahler` §40–43) — directly verifiable in `python-flint`, `cvc5`, or `Lean 4.33.1` (`norm_num`/`positivity`)!
     3. *Tails:* Explicit Mills-ratio / asymptotic envelopes (`K(x) <= x^{-2} log x`).

---

## 6. Phase 5 — The 8-Point Post-Draft Adversarial Gap Audit

Reserve **30–50% of proof-engineering effort** for adversarial re-derivation *after* the first complete sketch. Audit these exact 8 failure joints seen repeatedly in the traces:

1. **Cited-Theorem Hypothesis & Normalization Match:** Does the cited/Mathlib theorem require stronger regularity (e.g., `H^5` instead of `C_b^infty cap L^2`, or `f/(4 pi)` normalization in `relativistic-vlasov-maxwell.pdf` §1–4; `>= 4`-gon vs. triangle or surjunctivity/soficity in `kaplansky` §12–21)? Repair explicitly (truncation + restoration) or reprove the exact needed form.
2. **Non-Commutativity & Order of Operations:** Verify every matrix squaring, Loewner order, group-ring convolution (`T_a o T_b = T_{ab}` vs `T_{ba}` in `kaplansky` §23), and operator adjoint without assuming commutativity or self-adjointness (`mahler` §42, §48; `heisenberg` §5).
3. **Background-Measure & Conditioning Integrity:** Check whether varying an auxiliary parameter or conditioning on a witness silently shifts the background law (`mezard-parisi` §3; `heisenberg` §3–5; `basic-semidefinite` §7). Distinguish conditional *first moments* from *full path laws*.
4. **Limit Ordering, Truncation Removal & Infinite Sum Exchange:** Prove local finiteness *before* exchanging infinite sums (`heisenberg` §4); specify exact limit order (`mezard-parisi` §2–3); check uniform error bounds when removing truncations (`mezard-parisi` §3).
5. **Growth Rates, Convergence Radii & Domain Membership:** Audit every claimed polynomial-vs-exponential growth (`mahler` §45: caught `X = p/phi ~ exp(x^2/2)`, not polynomial!), analytic substitution convergence when constant term != 0 (`irrationality-of-pi` §36), and operator domain membership (`free-group-factor` §3).
6. **Specialization, Degeneracy & Higher-Dimensional Leakage:** Check diagonal vanishing (`irrationality-of-pi` §2), shared-pole collisions (`irrationality-of-pi` §35–42), rank behavior under specialization (`basic-semidefinite` §7), and whether a curve test misses `dim > 1` subvarieties (`irrationality-of-pi` §39).
7. **Implication vs. Equivalence & Quantifier Scope:** Never state `<=>` when only `=>` is proved (`kaplansky` §23; `mahler` §43; `irrationality-of-pi` §18); verify whether an existential/effective threshold is actually proved (`irrationality-of-pi` §45 explicitly flags *"No effective denominator threshold is obtained"*).
8. **Machine-Verified Closure Gate:** Prose self-audit CANNOT certify Tier 1. Translate critical inequalities, finite combinatorial lemmas, and full theorem statements into **Lean 4.33.1** (0 `sorry`), exact rational / **VIPR** / **LRAT** checkers, or **Arb (`python-flint`)** ball enclosures.

---

## 7. Workflow Execution Playbooks

### A. `teorth/optimizationproblems` Certified Exact-Rational World Records
1. Run symbolic ansatz & numerical exploration (`WolframScript`, `scipy`/`numpy`), then immediately test **extremizers & boundary degeneracies** (Phase 1).
2. Tighten bottleneck constants using **retained variance**, **correlated profile bounds**, and **3-regime splitting** (Peano short-interval / Bernstein-positive middle / Mills-envelope tail — `mahler` §37–43).
3. **Never ship floating-point bounds as certificates:** convert candidates to exact rationals (`gmpy2.mpq` / `fmpq`) or rigorous enclosures (`python-flint` `arb`/`acb.integral`), verify nonlinear real sub-claims with `cvc5` (`QF_NRA`), and verify exact polyhedral bounds with `Normaliz` / `lrslib` / `cddlib`.
4. Formalize the final verification lemma in **Lean 4.33.1** (`norm_num`, `nlinarith`, `positivity`, `ring`, exact rational witnesses) with 0 `sorry`.

### B. `lefttosolve` Tier-2 Reductions & Full Lean 4.33.1 Proofs
1. Run a **5-minute falsification probe** (`nauty`/`plantri`/`OR-Tools`/`PySAT`/`GAP`/`PARI/GP`) to separate provable claims from small counterexamples (Phase 0).
2. Check exact Mathlib statement signatures and typeclasses via Lean LSP tools (`lean_local_search`, `lean_loogle`, `lean_hover_info`) *before* drafting — enforce **Hypothesis Match** (Audit Item #1).
3. Synthesize algebraic/FO proof skeletons via `Vampire` / `E Prover`, exact Nullstellensatz/Gröbner cofactors via `Singular` / `Macaulay2` (feeding Lean `linear_combination` / `ring`), and certified SAT/UNSAT finite cases via `CaDiCaL --lrat` + `lrat-check` (feeding `bv_decide`).
4. For partial breakthroughs, isolate a **clean, non-vacuous Tier-2 reduction** (explicit exact conditional theorem with cleanly stated mathematical hypothesis, zero `sorry`, zero tautological proxies — `MATH-INV-01..02`).

### C. MIPLIB / SCIP / VIPR Exact Optimization Verification
1. Audit formulation edge cases before solving (`basic-semidefinite-threshold-np-hardness.pdf` §1): duplicate scopes, variable repetitions, binary/rational weight encoding, scaling/numerical conditioning.
2. Separate **heuristic primal discovery** (Tier 3 until checked) from **certified feasibility & dual bounds** (Tier 2): verify primal feasibility AND exact rational dual/VIPR proof directly against the **immutable original model** (never trust floating-point solver status or presolved-only logs).
3. Check that parameter sweeps and cut/presolve rules obey strict DAG independence and exact rational soundness (`gmpy2`, `Normaliz`, `lrslib`, `VIPR`).

---

## 8. Anti-Patterns, Epistemic Invariants (`MATH-INV-01..04`) & Zero-Leak IP Hygiene

- **Observed Trace Anti-Patterns to Block Immediately:**
  * *Infinite-loop refinement without a decreasing potential* (`quasipolynomial-arithmetic-progressions.pdf` §3, §14) — always exhibit an explicit monotone potential or finite depth bound.
  * *Silent tower blowup from feeding old precision into new widths* (`quasipolynomial` §28–38) — enforce layered warm/cold budgets.
  * *Pointwise stripping before signed integration* (`ordinary-two-point-correlations.pdf` §2; `relativistic-vlasov-maxwell.pdf` §1, §4) — keep signs intact until after IBP / cancellation.
  * *Treating "no flaw found in prose audit" as a certified proof* — every prose claim remains **Tier 3** until machine-checked.
- **Mandatory Epistemic Classification (`MATH-INV-01..04`):**
  * **Tier 1:** Machine-checked Lean 4.33.1 proof with 0 `sorry` encoding the verbatim open statement.
  * **Tier 2:** Machine-checked structural lemma, finite decidable witness, exact rational/VIPR/LRAT/Arb certificate, or clean conditional reduction.
  * **Tier 3:** Informal proof sketch or feasible numerical candidate with non-zero residual (explicitly labeled open / uncertified).
  * **Tier 4 (Banned):** Vacuous predicates (`:= True`), scalar `linarith` masquerading as continuum theorems, boolean-contradiction proxies (`false = true -> False`), truncated prime factorization, missing uniqueness checks in sieves, or misbranded heuristics ("CP-SAT" for random local search).
- **Zero-Leak Privacy & IP Hygiene:**
  * Never embed personal emails, credentials, API keys, local machine paths, or proprietary solver internals in prompts, skills, public benchmarks, or third-party external solvers. Keep public mathematical artifacts 100% clean-room and self-contained.
