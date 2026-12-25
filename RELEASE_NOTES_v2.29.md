# Release Notes — `v2.29`: The Unified 8-Step, Zero-Hallucination, Dual-Kernel-Verified Proof-Discovery Methodology (Google **Cogentic** · **Aletheia** · **LEAP** × a `26`-Base + `20`-Frontier Certified Engine Stack) and the Open Portable Apache-2.0 Certified-Math Agent-Skill Bundle

**Author:** Stylianos Iordanis — National Technical University of Athens (NTUA · [`stjordanis@mail.ntua.gr`](mailto:stjordanis@mail.ntua.gr)) · ORCID [`0000-0002-1217-5591`](https://orcid.org/0000-0002-1217-5591)
**Date:** 24 December 2026 · **Parent release:** [`v2.28`](RELEASE_NOTES_v2.28.md) (live commit `7671a414`, CI Run [`51433992169`](https://github.com/stjordanis/ntua-certified-math-breakthroughs-2026/actions/runs/51433992169) `success`, `run_attempt = 1`)

---

## :warning: What `v2.29` Does **Not** Do — Read This First

`v2.29` publishes **methodology and tooling**, not mathematics. It adds:

- **`0`** new Lean `4.33.1` files and **`0`** new lines of Lean.
- **`0`** new upstream pull requests and **`0`** new upstream submissions.
- **`0`** new `teorth/optimizationproblems` world records.
- **`0`** new MIPLIB 2017 closures.
- **`0`** change to the cumulative Wave-28 Rust `nanoda_bin` flagship total (still `212,807` declarations).
- **`0`** resolved open problems, and **no new theorem of any kind**. The methodology document specifies a *protocol*; it asserts nothing mathematical.

Every certified count carried over from `v2.28` is **strictly unchanged**:

| Carried-forward count | `v2.28` | `v2.29` |
| :--- | ---: | ---: |
| Lean `4.33.1` files / zero-`sorry` lines | `374` / `336,494` | `374` / `336,494` |
| — standalone modules / lines | `254` / `173,429` | `254` / `173,429` |
| — bundled upstream PR payloads / lines | `120` / `163,065` | `120` / `163,065` |
| Unique live CI-green `lefttosolve` PRs | `119 / 119` | `119 / 119` |
| `teorth` world records across `80` constants | `100 / 100` | `100 / 100` |
| MIPLIB 2017 closures | `5` | `5` |
| Cumulative Rust `nanoda_bin` declarations | `212,807` | `212,807` |

Confirm the zero-Lean claim directly:

```bash
find methodology/certified_math_proof_discovery_v2 -name '*.lean' | wc -l   # -> 0
find methodology/certified_math_proof_discovery_v2 -type f | wc -l          # -> 7
```

**The December-2026 Google Research results cited throughout the new document are Google's, not this archive's.** They are the published evidence that the three loops work at research scale. The contribution here is the *wiring* of those loops into an exact-certificate, dual-kernel substrate with explicit epistemic tiering — and the open publication of that wiring.

---

## 1. The Methodology Document

[`methodology/certified_math_proof_discovery_v2/PROOF_DISCOVERY_METHODOLOGY_COGENTIC_CERTIFIED_STACK.md`](methodology/certified_math_proof_discovery_v2/PROOF_DISCOVERY_METHODOLOGY_COGENTIC_CERTIFIED_STACK.md)
— a publication-grade, self-contained specification (`592` L) of how this archive actually produces a certified result.

### 1.1 The problem it is calibrated against

Google DeepMind's own December-2026 deployment data is the sharpest available statement of why a single-agent "proof" of an open problem cannot be trusted: of **`700`** open Erdős problems, **`212`** came back as "potentially correct" by the harness's own verifier; of the **`200`** then graded by humans, **`68.5%` were fundamentally flawed**, `31.5%` were technically correct, and **only `6.5%` were *meaningfully* correct** — the rest had silently solved an unintended or vacuous reading. That is a **`1`-in-`15` prior at best**, and it is what the protocol is priced against.

### 1.2 The three Google harnesses it fuses

| Harness | Loop shape | Budget | Published evidence |
| :--- | :--- | :--- | :--- |
| **Cogentic** ([`arXiv:2609.40324v2`](https://arxiv.org/abs/2609.40324)) | Orchestrator + parallel briefed provers + adversarial verifiers + verified ledger, **in rounds** | `O(100)` calls typical, `O(1000)` hardest | `16+` open-problem results: exact `1/5`-approximate Nash (prior `0.30954`), `L_N[1/3,105]` Las Vegas factoring, log-rank `r^(1/2-eps)` with `eps = 5e-6` (square-root barrier broken), Erdős–Hajnal for all paths, edge reconstruction at `m >= 1000n` (prior Müller 1977, `49` years) |
| **Aletheia** ([`arXiv:2602.10177`](https://arxiv.org/abs/2602.10177)) | Generator → Verifier → Reviser with a hard abstention verdict | dynamic, ~`2x` cheaper than raw Deep Think at equal quality | `95.1%` IMO-ProofBench Advanced (`98.3%` conditional on answered); `13` meaningful Erdős resolutions of `700` deployed; the `6.5%` base rate above |
| **LEAP** ([`arXiv:2606.03303`](https://arxiv.org/abs/2606.03303)) | AND-OR DAG blueprint prover inside the Lean compiler loop, **general LLM only** | `46`–`3000` calls per problem | Putnam 2025 `12/12`; Lean-IMO-Bench `83.3%` Basic / `56.7%` Advanced; Teamwork-LEAP: Hilbert-10 over rings of integers ~`750K` LoC, KdV in `H^-1` ~`80K` LoC |

Plus [`google-deepmind/superhuman`](https://github.com/google-deepmind/superhuman) (IMO-Bench, FutureMath, the Cohen–Lenstra and Erdős–Hajnal Lean projects) and `google-research/google-research` → `cogentic_research_papers` (the `11` result papers with per-paper Lean toolchain pins and `SHA256SUMS`).

### 1.3 The 8 steps

1. **Pre-search computational falsification + Checks-API liveness gating.** Two independent kill gates that run *before a single prover call is spent*. The liveness gate queries upstream machine state (`pulls/<n>` → `head.sha` → `commits/<sha>/check-runs`): `conclusion == "success"` means `TAKEN_CI_PASSED` and the target is abandoned. "No `proofs/<id>` file on `main`" is **not** liveness. The falsification gate runs bounded *exact-arithmetic* counterexample hunts (`PARI/GP` `lindep` at `230`–`300` digits cross-checked against independent `1024`-bit Arb, `nauty geng`, CP-SAT, `RoundingSat --proof-log`, `msolve` dyadic boxes, dual `O(log k)` sequence engines) and aborts outright on structural obstructions — a target that silently reduces to RH, or to an irrationality/transcendence statement with no known route, is never entered.
2. **Cogentic round-based orchestration with an explicit Verified-Lemma Ledger and Dead-End Record.** Seven roles; per-prover summarized briefings with deliberately different readings of history; long context passed as file paths. Controllers (orchestrator, process advisor) are **forbidden mathematical opinions**. The Record stores attempt → method → *the exact objection it died on*; the Ledger stores confirmed lemmas **and** excluded bounds with their counterexample witnesses. Three consecutive rounds dying at the same wall triggers a polarity flip or a targeted literature dispatch — never more provers.
3. **Dual adversarial verification.** A **solo-read** verifier (fresh context, no generation trace) **and** a **comparative-read** verifier (all drafts of the round side-by-side). Acceptance requires **both**. Different lenses rather than `N` identical skeptics; different model families where quota allows.
4. **Aletheia abstention calibration.** A three-way verdict — `CORRECT` / `MINOR-FIXABLE` / `CRITICALLY-FLAWED` — plus a hard `UNCERTAIN` consensus gate that ships "open, with verified partial ledger" at Tier 2/3. Outcomes are classified as Autonomous Resolution / Partial Solution / **Independent Rediscovery** / **Literature Identification**, and labelled autonomy `H/C/A` × significance `0`–`4`.
5. **LEAP AND-OR subgoal DAG → `Lean 4.33.1` reduction/proof trees.** Direct-prove first with `<= 20` compiler-feedback iterations; decompose only on failure with `sorry` permitted **only in newly proposed lemma statements**; a mandatory LLM decomposition reviewer kills formally-admissible-but-useless splits; acyclicity enforced; lemma nodes memoized DAG-wide. Upstream reduction/proof PR trees *are* this DAG, externalized and CI-checked, under a hard **`<= 512 KiB` (`524,288` B)** payload cap per node — the cap is a forcing function on blueprint granularity.
6. **Zero-shared-code Rust `nanoda_bin` dual-kernel certification.** `lake build` (Lean C++ kernel, Engine 1) → `lean4export` → `nanoda_bin` (independent Rust kernel, Engine 2) with `permitted_axioms = [propext, Classical.choice, Quot.sound]` and `unpermitted_axiom_hard_error = true`. Where the `2 GiB` RSS cap blocks the Rust audit, the result is labelled **single-kernel certified** and is **not** claimed as dual-kernel.
7. **Knowledge-graph bridge mining.** Personalized-PageRank premise discovery and machine-readable priority provenance over the live **`1,414,206`-node / `3,602,527`-edge** cross-domain mathematical knowledge graph (public mirror: [`black-hole-math-graph-universe`](https://github.com/stjordanis/black-hole-math-graph-universe)). Ingestion is `MERGE`-only, parameterized, allowlisted, `0` deletes, readback-parity-checked and proven idempotent. **No private hostnames, ports or credentials appear anywhere in this release.**
8. **Consolidation audit + attribution gate.** The manuscript is re-verified against the accepted proof by someone who did not write it; a priority sweep precedes any "first"; prior **and** concurrent work is named.

### 1.4 What else is in the document

The `MATH-INV-01..04` epistemic tier table (Tier 4 = banned constructions, named explicitly); a `13`-item failure taxonomy verifiers are told to hunt by name (fabricated citations; the subtler *mis-citation of real papers*; specification gaming; subconscious plagiarism; hypothesis/normalization mismatch; uniformity violation; tower blowup; pointwise stripping before signed integration; …); the complete `63`-tool engine substrate with pinned versions; the hard tool blacklist; and a **Scope, Limits and Honest Caveats** section stating plainly that the calibration numbers are small-sample, that dual-kernel coverage is not universal, and that autonomy labels are self-assessed.

---

## 2. The Open Portable Agent-Skill Bundle (Apache-2.0)

[`methodology/certified_math_proof_discovery_v2/portable_agent_skills/`](methodology/certified_math_proof_discovery_v2/portable_agent_skills/) — the complete, zero-leak, vendor-neutral [`agentskills.io`](https://agentskills.io/) bundle that makes any coding agent enforce the protocol.

| File | Lines | Role |
| :--- | ---: | :--- |
| [`certified-math-stack/SKILL.md`](methodology/certified_math_proof_discovery_v2/portable_agent_skills/certified-math-stack/SKILL.md) | `84` | Environment & memory rules (`<= 2 GB` WSL2, zero `sudo`), the `6`-lane problem-to-toolchain decision tree, the Lean toolchain split + axiom gate, the clean-room licence air-gap, the hard blacklist, and the `8`-step orchestration loop |
| [`references/google-proof-discovery-protocol.md`](methodology/certified_math_proof_discovery_v2/portable_agent_skills/certified-math-stack/references/google-proof-discovery-protocol.md) | `211` | The full Cogentic/Aletheia/LEAP distillation: harness comparison, round protocol with role separations, generate–verify–revise + honesty gates, calibration statistics, failure taxonomies, the LEAP formal lane, citation grounding and priority etiquette, the pre-release checklist, and the December-2026 results evidence base with exact toolchain pins |
| [`references/cli-and-lakefile-recipes.md`](methodology/certified_math_proof_discovery_v2/portable_agent_skills/certified-math-stack/references/cli-and-lakefile-recipes.md) | `131` | Copy-paste `lakefile.toml` ordering (`Hammer` above `mathlib`, both `v4.33.1`), `LeanCert`/`Hammer`/`lean-smt`/ECPP tactic calls, `RoundingSat`→`VeriPB`→`CakePB`→`pb-catcher`, `ClusteredLowRankSolver.jl` exact rational rounding, `flatter`, `msolve`, `RadiiPolynomial.jl`/`BallArithmetic.jl`/`ArbExtras.jl`, `ore_algebra` WZ certificates |
| [`scripts/audit_dual_verify.sh`](methodology/certified_math_proof_discovery_v2/portable_agent_skills/certified-math-stack/scripts/audit_dual_verify.sh) | `111` | **Runnable.** `prlimit` `2 GiB` WSL guard (`run-wsl`), `VeriPB` elaborate + HOL4-verified `CakePB` (`pb`), and `lake build` + `lean4export` + Rust `nanoda_bin` dual-kernel audit (`lean`) with a hard unpermitted-axiom error |
| [`math-reasoning-trace-methodology/SKILL.md`](methodology/certified_math_proof_discovery_v2/portable_agent_skills/math-reasoning-trace-methodology/SKILL.md) | `155` | The single-agent companion: bi-directional triage, the too-strong-result gate, decomposition tactics, the multi-lens representation pivot matrix, parameter-order DAG discipline, and the `8`-point post-draft adversarial gap audit |
| [`README.md`](methodology/certified_math_proof_discovery_v2/portable_agent_skills/README.md) | `150` | One-line install for **`7` agents** — Antigravity, Claude Code, Codex CLI, Cursor, GitHub Copilot, Gemini CLI, OpenCode — with per-agent paths, `PROJECT`/`USER` scopes, symlink wiring, a copy-identity check, and a smoke test |

Install in one line from a clone of this archive:

```bash
SKILLS=methodology/certified_math_proof_discovery_v2/portable_agent_skills
mkdir -p .agents/skills && cp -r "$SKILLS"/certified-math-stack "$SKILLS"/math-reasoning-trace-methodology .agents/skills/
chmod +x .agents/skills/certified-math-stack/scripts/audit_dual_verify.sh
.agents/skills/certified-math-stack/scripts/audit_dual_verify.sh --help
```

The bundled skills are **byte-for-byte the live working copies** after zero-leak scrubbing — not a rewritten summary. The scrub map is the one already applied to the live public [`certified-math-stack`](https://github.com/stjordanis/certified-math-stack) repository (generic Slurm HPC wording; redistribution wording in place of commercial-repository wording; "a local premise graph" in place of a named private graph host), extended to the new Cogentic/Aletheia/LEAP reference.

---

## 3. Archive Mechanics

- **New directory (`7` files, `1,434` lines, largest `42,594` B):** [`methodology/certified_math_proof_discovery_v2/`](methodology/certified_math_proof_discovery_v2/).
- **Renamed, with every internal pointer repointed (`0` stale `v2_28` pointers remain):** `lean4_modules/REVIEWER_INSTRUCTIONS_LEAN4_v2_28.md` → `lean4_modules/REVIEWER_INSTRUCTIONS_LEAN4_v2_29.md` (renamed again in `v2.30` to [`lean4_modules/REVIEWER_INSTRUCTIONS_LEAN4_v2_30.md`](lean4_modules/REVIEWER_INSTRUCTIONS_LEAN4_v2_30.md)) · `audits_and_manifests/GITHUB_v2_28_PROVENANCE.json` → `audits_and_manifests/GITHUB_v2_29_PROVENANCE.json` (renamed again in `v2.30` to [`audits_and_manifests/GITHUB_v2_30_PROVENANCE.json`](audits_and_manifests/GITHUB_v2_30_PROVENANCE.json)) · `audits_and_manifests/ZERO_SOURCE_LEAK_AUDIT_RECEIPT_GITHUB_v2_28.json` → `audits_and_manifests/ZERO_SOURCE_LEAK_AUDIT_RECEIPT_GITHUB_v2_29.json` (renamed again in `v2.30` to [`audits_and_manifests/ZERO_SOURCE_LEAK_AUDIT_RECEIPT_GITHUB_v2_30.json`](audits_and_manifests/ZERO_SOURCE_LEAK_AUDIT_RECEIPT_GITHUB_v2_30.json)).
- **Updated:** [`README.md`](README.md) (title, `2` new badges, new quickstart §`0a`, new executive-highlight row, new release item `1`, items renumbered), [`README_VERIFY.md`](README_VERIFY.md) (new step `0`, `v2.29` notice), [`CITATION.cff`](CITATION.cff) (`2.29.0`, `13` new keywords, new abstract paragraph), [`.github/workflows/verify_archive_integrity.yml`](.github/workflows/verify_archive_integrity.yml) (`v2.29`), [`.gitattributes`](.gitattributes) (byte-exact `-text` pinning for the new bundle), and a fully regenerated [`audits_and_manifests/SHA256SUMS.txt`](audits_and_manifests/SHA256SUMS.txt).
- **Census re-anchored to a fresh pre-query snapshot** `2026-12-23T22:07:06Z`: `121` opened, `111` merged, `8` open CI-green (all re-verified green at their current head), `2` self-closed superseded drafts, **`119` unique live CI-green with `100%` payload coverage** — identical to `v2.28` in every column.
- **CI guards unchanged and still exact:** `254` standalone `.lean` + `120` PR `.lean` = `374`, `0` `sorry`/`admit`/`native_decide`, `0` double quotes across all `120` PR files; `116` teorth + `34` MIPLIB = `150` hardened `python3 -O` verifiers with `0` `assert`s via AST; `68` whitelisted `.jl`; `12` PDFs scanned via `pdftotext`; every file `< 50 MiB`.
- **Zero-leak firewall:** every added/modified file, the commit message, the tag message and the GitHub Release body were scanned against all **`19`** forbidden-token families **plus the `11` extra patterns the live CI zero-leak step enforces** — **`0` violations**.
- **Editorial gate:** Independent 8-Gate Adversarial Editorial Referee **#59**. `v2.29` was not tagged, pushed or published until Referee #59 returned **`8 / 8` ACCEPT (GO)**.

---

## 4. Carry-Forward Assets (`100%` Untouched)

Every `.lean` file, certificate, manifest entry, PDF, verifier and receipt carried over from `v2.28` is **byte-identical**: the `v2.27` Brualdi `7`-PR formalization tree (`34,947` L, `900` proved declarations, `7/7` merged upstream) with its **Jon McBee primary-source attribution** (DOI [`10.5281/zenodo.25108867`](https://doi.org/10.5281/zenodo.25108867)) and the standing notice that **Minc's Problem 14 in general remains OPEN**; the `v2.28` research notes on OEIS [A111035](https://oeis.org/A111035) / Luca–Marques **Question 1.20** (which **remains strictly OPEN**, with `0` Lean 4 content) and the three Wave-50 open-conjecture findings; `100 / 100` `teorth/optimizationproblems` world records across `80` constants (`14` both-sided, `12` still-live uncontested); `5` MIPLIB 2017 `open-v31` closures plus the `ns1690781` exact-rational dual lower bound WR; the `srg(85,42,20,21)` strict-LRAT closure manifests; `11` papers and the DAIDALOS `v2.2` proposal; and `26` independent hostile referee suites with **`0` retractions**.

---

## 5. Citation

See [`CITATION.cff`](CITATION.cff). Zenodo concept DOI [`10.5281/zenodo.25161966`](https://doi.org/10.5281/zenodo.25161966). Archive text is CC-BY-4.0 / MIT; the bundled agent skills in [`portable_agent_skills/`](methodology/certified_math_proof_discovery_v2/portable_agent_skills/) are Apache-2.0 and may be installed, modified and redistributed freely. **Zero proprietary source code is included.**
