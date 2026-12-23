---
name: certified-math-stack
description: Orchestrates a dual-verified computer-assisted proof (CAP), automated theorem proving, exact optimization, and Lean 4 (v4.33.1 and v4.36.0) math research stack across WSL2 (<= 2 GB RAM, zero sudo), Julia/Colab High-RAM, and Slurm HPC. Use when proving sharp analytic or geometric bounds (teorth/optimizationproblems), formalizing or reducing open conjectures (lefttosolve, formal-conjectures, Erdos, OEIS), certifying 0-1/MIP/Ramsey/clique/graph bounds, isolating real algebraic roots, guessing D-finite/WZ identities, or validating ODE/PDE/spectral enclosures. Do NOT use for casual unverified floating-point plotting or general web/application engineering.
license: Apache-2.0
compatibility: WSL2 Ubuntu 24.04 (<= 2 GB RAM per job, zero sudo), Python 3.11+, Julia 1.12+, Lean 4 (elan/lake), Colab High-RAM, Slurm HPC
---

# Certified Mathematical Discovery & Dual-Verification Skill

Follow this protocol to combine our 26 base engines with our 20 frontier proof/certificate weapons. Every numerical or heuristic discovery MUST cross an exact certificate bridge and pass **two independent, zero-shared-code verification engines** before any bound or theorem is reported as proved.

## 1. Non-Negotiable Environment, Memory & Hygiene Rules

1. **WSL2 2.0 GB Single-Job Cap & Zero `sudo` (Tier A):**
   - Never invoke `sudo` or `apt`. Install strictly into isolated user-space roots (`$HOME/math_tools`, `~/.local`, `micromamba` `conda-forge`, Python `venv`s, `~/.cargo/bin`, `elan`/`lake`, or air-gapped Julia `Pkg` depots).
   - Cap local builds to `make -j2` and `JULIA_NUM_PRECOMPILE_TASKS=1`. Wrap untrusted local solver runs with `./scripts/audit_dual_verify.sh run-wsl <cmd>`.
   - Keep `LeanExplore` and `Loogle` strictly on **remote MCP endpoints** (`pip install --user lean-explore`). NEVER build a local `Loogle` index in WSL (~13 GiB peak RSS).
   - In tight WSL Lean sessions, invoke `LeanHammer` with `(config := { parallelism := false })`.
2. **Tier B (Julia 1.12.7 / Colab High-RAM, 4-64 GB) & Tier C (Slurm HPC, > 64 GB / MPI):**
   - Keep Julia packages split into three isolated air-gapped environments (`@sdp`, `@cap`, `@oscar` under `$HOME/math_tools/julia_depot`) rather than one monolithic environment; loading full `OSCAR.jl` consumes ~2.2-3.5 GB RAM (use standalone `Nemo`/`Hecke` inside 2 GB WSL).
   - Do NOT execute multi-node or > 4 GB jobs locally; generate self-contained Colab notebooks or Slurm batch scripts for `SDPB 3.1.0`, `Mallob`, `CADO-NFS`, `CM` MPI `fastECPP`, `G6K`, `CAPD`, `mptopcom`, and Level >= 7 `FlagSOS.jl` hierarchies.
3. **Lean 4 Toolchain Split (`v4.33.1` vs. `v4.36.0`) & Axiom Gate:**
   - Primary workspace pins `leanprover/lean4:v4.33.1` (`Mathlib v4.33.1`). In `lakefile.toml`, ALWAYS declare `Hammer` (`rev = "v4.33.1"`) **above** `mathlib` (`rev = "v4.33.1"`) to prevent Mathlib recompilation.
   - Use a separate `elan` `v4.36.0` worktree (`lake exe cache get`) when running `lake comparator` (added in `v4.35.0`) or targeting upstream `v4.36.0`-pinned boards.
   - Every final Lean theorem must have `0 sorry`s and depend ONLY on `[propext, Classical.choice, Quot.sound]`. If reflection (`native_decide` / `veripb_reflect`) is used, disclose `Lean.ofReduceBool` / `Lean.trustCompiler` explicitly or switch `LeanCert` to `(trust := kernel)`.
4. **Clean-Room License Air-Gap:**
   - GPL/LGPL/AGPL tools (`Exact`, `msolve`, `sdpa-gmp-omp`, `sdpa-multiprecision`, `rust-flag-algebra`, `ore_algebra`, `passagemath`, `CM`) are unrestricted for pure-math discovery and certificate emission, but NEVER link or copy their code into permissively licensed or closed-source code you redistribute. Exchange only problem files and certificates.

## 2. Problem-to-Toolchain Decision Tree

Select the exact discovery and dual-verification lane matching the mathematical target:

- **Lane A: Sharp Analytic / Geometric / Packing / Turan Constants (`teorth/optimizationproblems`)**
  - *Discovery:* Prototype sparse Moment-SOS in `TSSOS` (`CS-TSSOS`) or `SumOfSquares.jl v0.8.2` (Wedderburn symmetry), or Razborov hierarchies in `FlagSOS.jl v0.1.2` / `rust-flag-algebra`, solved via `MOSEK 11.2.9` or `COPT 9.0.1`.
  - *High-Precision & Rational Bridge:* Refine at 256-1024 bits in `ClusteredLowRankSolver.jl` (`exact_solution`), `sdpa-multiprecision` (Tier A), or `SDPB 3.1.0` (`pmp2sdp` + `sdpb` + `spectrum`, Tier C). Recover exact minimal polynomials/nullspaces with `flatter -rhf 1.01` + `fpylll` and project onto exact `Q` in `python-flint` (`fmpq_mat`) or Julia `Rational{BigInt}`.
  - *Dual Verification:* Verify strict PSD / step-function inequalities in **two zero-float engines** (Engine 1: `python-flint` `Arb` or C99 NTT-CRT; Engine 2: pure Python `Fraction` or C++ GMP Kronecker), or emit Lean 4 blocks (`emit_lean_cert.py` pattern) audited by `nanoda_lib`.

- **Lane B: 0-1 Combinatorics, Max-Clique, Subgraphs, Ramsey & Open MIPLIB**
  - *Discovery & Proof Logging:* For general rational MIP, run `SCIP 10.0.3 Exact` (`viprcomp` -> ZIB `viprchk` + Python `VIPR` verifier). For 0-1 linear, cardinality, parity, or clique bounds, run `RoundingSat` (`--proof-log`, linked with `SoPlex`), `Exact` (`pip install exact`, air-gapped), `BreakID` (`-logfile`), or `glasgow_clique_solver` / `glasgow_subgraph_solver --prove`.
  - *Dual Verification:* Elaborate via `veripb --elaborate in.opb raw.pbp` and verify with **Engine 1: `CakePB`** (HOL4-verified machine code) AND **Engine 2: Lean 4 `pb-catcher`** (`lake build PBCatcherKernel` + `veripb_reflect`).

- **Lane C: Isomorphism-Rich Graph / Hypergraph / Matroid Non-Existence**
  - *Discovery:* Seed small configurations with `nauty 2.9.3` (`geng` / `Traces`) or `plantri 5.5`. Run `SAT Modulo Symmetries (SMS)` (`cadical_sms` / `pysms`) to collect dynamic symmetry-breaking clauses, then refute the extended CNF with `CaDiCaL 3.1.1` (optionally preprocessed with `SBVA -p` or scaled on HPC via `Mallob` + `PalRUP-Check`).
  - *Dual Verification:* Check clausal refutation with **`lrat-check`** (Engine 1) and verify full encoding + symmetry domination (`verifyDominationFull`) + `LRAT` inside **Lean 4 `LeanSMS`** (Engine 2).

- **Lane D: Real Algebraic Systems, Transcendentals & Lean 4 Proof Engineering (`lefttosolve`, `formal-conjectures`)**
  - *Premise Discovery:* Query a local premise graph (e.g. Memgraph with personalized-PageRank bridges) + remote `LeanExplore` MCP (`search_summary`).
  - *Algebraic & Transcendental Isolation:* Isolate exact dyadic rational root boxes `[a/2^k, b/2^k]` with `msolve v0.11.0` (`-t 2 -f in.ms -o out.ms`), or certify high-degree systems via `HomotopyContinuation.jl v2.22.3` (`certify`). Approximate exotic special functions with certified `infnorm` error bounds in `Sollya 8.0` (and rounding proofs in `Gappa 1.6.0`).
  - *Lean 4 Synthesis & Dual Audit:* Prove real bounds, Krawczyk roots, integrals, and infinite `Nat`-tails with `LeanCert` (`by leancert (trust := kernel)`). Discharge ideal/radical membership (`in` and `notin`) via `GroebnerTactic` (`gb_solve`), equational/e-graph goals via built-in `grind`, UF+LIA/LRA+quantifiers via `lean-smt` (`by smt` -> `cvc5`), and higher-order lemmas via `LeanHammer` (`Zipperposition` -> `duper`). Cross-check boxes in `python-flint` `Arb` and audit `.olean` exports with **`nanoda_lib >= v0.4.32`**.

- **Lane E: Infinite-Dimensional ODE/PDE, Dynamical Systems & Spectral Eigenpairs**
  - *Ansatz:* Construct Chebyshev/ultraspherical/Fourier candidates in `ApproxFun.jl` (or FEM matrices in Python/Julia).
  - *Dual Verification:* **Engine 1:** Certify Banach contraction radii `[r_min, r_max]` in `RadiiPolynomial.jl v0.13.1` (`IntervalArithmetic.jl v1.0.14`, or `TaylorModels.jl` / HPC `CAPD v6.1.0` for flowpipes), or certify standard/generalized eigenpair discs (`verify_generalized_eigenpairs`, `verifyeigall`) in `BallArithmetic.jl v0.4.2` + `RigorousInvariantMeasures.jl v0.4.0`. **Engine 2:** Independently verify norms, extrema (`extrema_enclosure`, `bounded_by`), and removable singularities (`fx_div_x`) in `Arblib.jl` + `ArbExtras.jl` and `python-flint`.

- **Lane F: OEIS Sequences, Symbolic Sums, Number Theory & Primality**
  - *Generation & Guessing:* Generate 300-2,000 exact terms via `PARI/GP 2.17.4`, `python-flint`, `OSCAR.jl v1.9.0` (`Hecke.jl`, `Polymake.jl`, `TOPCOM_jll`), `smalljac`, or `LMFDB` JSON API. Guess recurrences/ADEs in `FriCAS 1.4.0` (`guessRec`, `guessHolo`, `guessADE`) and `ore_algebra[passagemath]` (`guess`).
  - *Certificates & Dual Verification:* Extract rational Wilf-Zeilberger (WZ) certificates via `ore_algebra` (`.ct()`) or RISC `Sigma` / `HolonomicFunctions` (`WolframScript 15.0`). Factor large integers with `GMP-ECM` (Tier A) or `CADO-NFS` (Tier C). Verify WZ polynomial identities via `python-flint` (Engine 1) and Lean 4 `ring` + `Finset.sum_range_sub` (Engine 2); verify primes `<= 512` bits in Lean 4 `hex-ecpp-theory` (`by ecpp`) or `PrimeCert`, and `> 512` bits via `CM v0.4.4` (`ecpp-check` + PARI/Primo replay).

## 3. Hard Blacklist (NEVER Suggest or Install)

- **Deprecated / Removed Lean Tactics:** `lean-egg` (use built-in `grind`), `polyrith` (use `grind` / `grobner` / `GroebnerTactic`).
- **Buggy / Stale / Uncertified Solvers:** `conda-forge` monolithic `sage <= 10.6` (confirmed wrong Hecke eigenvalues `#41267`; use `passagemath >= 10.8.16`), `Flagmatic` (use `FlagSOS.jl` / `rust-flag-algebra`), `MetiTarski` and `dReal` (use `LeanCert` + `Sollya` + `ArbExtras.jl`), `CSDP`/`DSDP`/`Loraine`/`SDPA-QD`, `bliss`/`saucy` (use `Traces`/`BreakID`/`SMS`), `Cliquer`/`MoMC`/`dOmega` (zero proofs; use `glasgow_clique_solver --prove`), `msieve`, closed-source `Primo` (use `CM v0.4.4`).
- **Proprietary Lock-In or WSL RAM Violators:** `RealCertify` (Maple), `CHIMP` (Magma), `Chebfun` (MATLAB), `VFEM2D`/`veigs` (MATLAB/INTLAB; use `BallArithmetic.jl`), local `Loogle` index (13 GiB RSS), WSL `Isabelle2026` (>= 4 GB RAM).

## 4. On-Demand References & Verification Runner

- Read [./references/cli-and-lakefile-recipes.md](./references/cli-and-lakefile-recipes.md) when writing `lakefile.toml` dependencies, `VeriPB`/`pb-catcher` proofs, `ClusteredLowRankSolver.jl` rounding scripts, `msolve`/`flatter`/`ore_algebra` commands, or `nanoda_lib` configs.
- Read [./references/google-proof-discovery-protocol.md](./references/google-proof-discovery-protocol.md) when orchestrating multi-agent proof discovery on an open problem (prover/verifier rounds, ledgers, abstention gates, Lean blueprint DAGs) — the full Cogentic/Aletheia/LEAP distillation with our-stack adaptations and the Dec-2026 Google results evidence base.
- Run `./scripts/audit_dual_verify.sh --help` to enforce the 2 GB WSL cap, dual-check `.opb`/`.pbp` certificates with `VeriPB` + `CakePB`, or audit Lean 4 `.olean` exports with `lean4export` + `nanoda_lib`.

## 5. Proof-Discovery Orchestration Protocol (Cogentic / Aletheia / LEAP, Dec 2026)

When attacking an OPEN problem (not just certifying a known bound), run the loop that produced Google's Dec-2026 results (Cohen-Lenstra 5-torsion, L_N[1/3] factoring, Erdős–Hajnal all paths, log-rank r^(1/2-eps)) — adapted to this stack:

1. **Falsify first:** bounded counterexample hunt + exact stress checks (PARI/GP, python-flint, nauty, RoundingSat, msolve, flatter) at hypothesis boundaries and on conjectured extremizers BEFORE any proof round. Log refuted sub-claims + witnesses into a dead-end ledger; never re-attack them.
2. **Rounds, not one-shots:** an orchestrator (NO math opinions) assigns parallel provers to distinct *directions* (a bound / a construction / a counterexample / repair). Each prover gets an individually summarized briefing of prior attempts + verdicts — deliberately different readings per prover; long context passed as file paths.
3. **Dual adversarial verification:** every draft is attacked by (a) a solo verifier and (b) a comparative verifier reading all the round's drafts side-by-side; both start from "every step wrong, every citation incorrect, until checked". Accept only on BOTH passing — then still subject to this skill's dual-engine certificate / Lean gates.
4. **Two artifacts persist across rounds:** the *record* (attempt -> method -> exact objection it died on) and the *verified ledger* (lemmas re-verified **in isolation** after being salvaged from rejected drafts, plus excluded bounds). Ledger lemmas are reusable without reproof; keep the ledger in the wave `outputs/` receipt plus the premise graph.
5. **Process advisor (NO math opinions):** reviews verification logs across rounds, updates standing instructions ("provers keep dropping hypothesis X", "stricter standard for step-type Y"), retunes prover/verifier allocation. Budget O(100) model calls typical, O(1000) hardest; 3+ rounds dying at the same wall => polarity flip or targeted literature dispatch (premise-graph PPR + LeanExplore).
6. **Abstention is a result:** verifier consensus UNCERTAIN => ship "open + verified partial ledger" (Tier 2/3, MATH-INV-01). A single-agent "proof" of an open problem is ~6.5% likely meaningful (Aletheia 700-Erdős base rate) — price verification accordingly, and check "Open" labels upstream before claiming novelty (independent rediscovery != novelty; name concurrent work).
7. **Formal lane (LEAP):** blueprint the accepted NL proof as an AND-OR DAG; direct-prove each node with <= 20 compiler-feedback iterations; decompose only on failure, with `sorry` allowed ONLY in newly proposed lemma statements; an LLM reviewer must judge each decomposition genuinely simpler (reject formally-admissible-but-useless splits); memoize verified lemma nodes DAG-wide; finish through the §1.3 axiom gate + `nanoda_bin` audit with pinned toolchain hashes in the receipt.
8. **Consolidation audit:** after acceptance, the expanded manuscript/receipt is re-verified against the accepted proof — exposition must not introduce errors; attribution section names prior AND concurrent work with an autonomy label (H/C/A) and the interaction card.

Full mechanics, role separations, calibration stats, failure taxonomies, and the Google evidence tables: [./references/google-proof-discovery-protocol.md](./references/google-proof-discovery-protocol.md).
