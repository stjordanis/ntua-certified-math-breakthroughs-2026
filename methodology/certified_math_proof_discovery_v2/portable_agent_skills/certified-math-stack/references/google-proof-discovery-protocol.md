# Google Proof-Discovery Protocol (Cogentic / Aletheia / LEAP) — Operational Reference

Distilled 2026-12-23 (Wave-50) from the Google Research blog **"Mathematical proof discovery with
Gemini"** (2026-12-18, Aranyak Mehta for the Cogentic Team), the **Cogentic** paper
(arXiv:2609.40324v2, Cai–Gupta–Jiang–Liaw–Mehta–Velegkas–Wang, Google Research/DeepMind + Yale),
the **Aletheia** paper *Towards Autonomous Mathematics Research* (arXiv:2602.10177, Feng–Trinh–…–
Luong, Google DeepMind), the **LEAP** paper (arXiv:2606.03303, Kung–Song–…–Peng), and the two
public repos `google-deepmind/superhuman` (commit `40c1a885`) and
`google-research/google-research/cogentic_research_papers` (11 papers). Keep a local,
replayable archive of every primary source you cite (blog HTML, arXiv PDFs, repo clones)
under the wave `outputs/` directory, so every claim below can be re-checked at source.

Everything below is **adapted to our 26-base + 20-frontier certified stack** (PARI/GP,
python-flint, msolve, flatter, RoundingSat, nauty/SMS, Lean 4.33.1 + LeanCert + LeanHammer +
lean-smt + GroebnerTactic, nanoda_bin dual-kernel audit, a local premise graph with
personalized-PageRank bridges, and a 2-stage blueprint -> executor agent daemon) and to
`MATH-INV-01..04` epistemic tiers.
It NEVER relaxes the SKILL.md ground rules: dual zero-shared-code verification, 0-`sorry`
axiom-gated Lean, exact-rational certificates, WSL 2 GB cap, clean-room license air-gap.

---

## 1. What the three harnesses are (and what each is for)

| Harness | Loop shape | Domain | Budget | Evidence it works |
| :--- | :--- | :--- | :--- | :--- |
| **Cogentic** | Orchestrator + parallel provers + adversarial verifiers + verified ledger, in rounds | Natural-language research proofs (TCS, combinatorics, number theory, game theory) | O(100) Gemini calls typical, O(1000) hardest | 16+ open-problem results (§8); e.g. 1/5-approx Nash (prior 0.30954), L_N[1/3] factoring, log-rank r^(1/2−ε), EH for all paths, Cohen–Lenstra 5-torsion = 2 |
| **Aletheia** | Generator → Verifier → Reviser (3 subagents, each internally orchestrating Deep Think), preset attempt cap | Research-level NL math w/ literature + tools | dynamic; ~2× cheaper than raw Deep Think at same quality | 95.1% IMO-ProofBench Advanced (98.3% conditional on answered); 13 meaningful Erdős resolutions out of 700 deployed |
| **LEAP** | AND-OR DAG blueprint prover inside Lean compiler loop | Formal (Lean 4) theorem proving with a **general** LLM only | 46–3000 LLM calls/problem | Putnam 2025: 12/12; Lean-IMO-Bench 83.3% Basic / 56.7% Advanced; Teamwork-LEAP: Hilbert-10-over-OK ~750K LoC, KdV H^{-1} ~80K LoC, Erdős #1063/#289 formal |

Pipeline composition used for the December 2026 releases: **Cogentic discovers the NL proof →
Lean 4 formalization of the entire proof → human experts verify + write exposition → explicit
scholarly attribution** (three release pillars: mechanical verification, human-readable
exposition, attribution). We reproduce the same tri-gate: dual-engine certificate → Lean 4.33.1
axiom-gated proof → wave-receipt write-up with named prior/concurrent work.

## 2. Cogentic round protocol (NL proof discovery) — adapted to our stack

Roles (each role = one briefed agent call; the executor is a 2-stage blueprint -> executor daemon,
with stuck jobs escalated to your strongest available reasoning model):

1. **Orchestrator** — tracks global state, decides how many provers and which *direction* each
   attends to (a direction = a specific claim: a bound, a constant, a construction, a
   counterexample hunt, or late-run "repair & finalize"). **Never does math.**
2. **Literature reviewers** — fetch definitions/known theorems up front; re-dispatched mid-run
   when attempts stall at the same step. Ours: premise-graph personalized-PageRank bridges +
   LeanExplore MCP + erdosproblems/OEIS/arXiv lookups.
3. **Provers** (population, parallel) — each receives an individually-written **briefing**, not
   the raw history: a per-prover *summarizer* reads all prior attempts + verdicts and selects
   what this prover needs. Different provers deliberately get **different readings of history**
   (diversity). Long documents are passed as file paths the prover opens selectively.
4. **Verifiers** (≥2, adversarial by construction) — start from "every step is wrong until
   justified, every citation incorrect until checked". Verifier 1 reads each draft **alone**;
   Verifier 2 reads **all drafts of the round side-by-side** to catch shared blind spots and
   compare strengths. A draft is accepted only if it passes **both**.
5. **Ledger auditor** — at round end, extracts lemmas that verifiers confirmed *inside rejected
   proofs*, rewrites each as a self-contained statement, re-verifies it **in isolation**, then
   promotes it to the ledger.
6. **Process advisor** — reads verification logs across rounds; updates *standing instructions*
   (e.g. "provers keep making mistake X", "stricter justification for step-type Y"); advises
   prover/verifier allocation. **Also never does math.**
7. **Consolidation chain** (after a draft clears): comparator picks the strongest verified
   proof → formal writer expands to a self-contained manuscript → paper verifier audits that
   exposition introduced **no new errors**.

Two persistent artifacts (keep both under the wave `outputs/` directory plus the premise graph):
- **Record** = every attempt, keyed by what it tried to establish, with method used + the exact
  objection it died on. Read by orchestrator/advisor to plan the next round.
- **Verified ledger** = confirmed intermediate lemmas (reusable without reproving) **and dead
  ends** ("bound b excluded by verified counterexample C") so later rounds never revisit them.

Hard invariants worth copying verbatim:
- **Role separation:** controllers (orchestrator/advisor) may not speculate on answers,
  recommend techniques, or declare a direction promising/dead — that is the verifiers' evidence
  and the provers' job. Prevents controller bias from collapsing the search.
- **Dual-verifier acceptance** maps 1:1 onto our two-independent-engines rule — for NL drafts
  use two independent adversarial referee passes (different model families when quota allows)
  before any Lean/certificate investment.
- **Ledger promotion only via isolated re-verification** — a lemma praised inside a failed
  proof is NOT verified until it survives standalone attack. Matches MATH-INV: Tier 3 until
  machine-checked or independently refereed.
- **Round budget** — plan O(10) provers/round, O(10) rounds; most Cogentic results needed only
  O(100) total calls. If 3+ rounds die at the same wall, flip polarity (see trace-methodology
  skill §1.3) or dispatch literature reviewers at that exact wall.

## 3. Aletheia generate–verify–revise + honesty gates

- **Decouple verification from the generation trace.** Verify the *final output only*, in a
  fresh context: a long thinking trace acts as misleading "supporting context" that inflates
  the model's confidence in its own wrong solution (and training incentivizes bluffing). Never
  ask "check your proof" inside the same context that produced it.
- **Three-way verdict with hard abstention.** Verifier returns CORRECT / minor-fixable
  (→ Reviser) / critically-flawed (→ regenerate). Honest "no solution" beats a bluffed proof:
  Aletheia answered <60% of FutureMath problems but was >82% right *when it answered* (95.1%
  IMO-ProofBench, 98.3% conditional). Our `UNCERTAIN` gate is this; preserve it in every brief.
- **Calibration base rates (700 open Erdős problems, Dec 2025 deployment):** 212/700 returned
  as "potentially correct" by the self-verifier; of the 200 human-graded: **68.5%
  fundamentally flawed, 31.5% technically correct, only 6.5% meaningfully correct** (the rest
  solved an unintended/vacuous reading). Treat any single-agent "proof" of an open problem as
  ~1-in-15 real *at best*; price adversarial verification accordingly.
- **Outcome taxonomy for open-problem claims** (use in receipts): Autonomous Resolution /
  Partial Solution / **Independent Rediscovery** (correct but later found in literature) /
  **Literature Identification** (problem was already solved; "Open" labels lie — cf. our OMA
  rule: fetch `statements/<id>.lean` and grep `sorry`, check PR files, not titles).
- **Failure taxonomy to hunt for explicitly:** (i) fabricated citations (no-tool mode);
  (ii) *subtler* mis-citation with tools: the reference exists but does not contain the claimed
  result — check the actual source, page/theorem number; (iii) specification gaming: ambiguous
  statements interpreted in the easiest-to-answer way (re-read the intended reading, test both);
  (iv) subconscious plagiarism: reproducing a literature proof without attribution — scan for
  priority before claiming novelty; (v) Python tool use barely helps arithmetic reliability —
  our exact engines (PARI/GP, python-flint, gp one-liners) remain mandatory, not optional.
- **Transparency:** label every result with autonomy level (H: primarily human / C:
  collaboration / A: essentially autonomous) × significance (0 negligible…4 landmark), and keep
  a Human-AI Interaction card (prompt→output turns) in the wave receipt. Google's own spread:
  most Erdős hits were A0–A1; eigenweights paper A2; nothing above level 2.

## 4. Computational falsification BEFORE proof search

Cogentic directions explicitly include **counterexample hunting against candidate lemmas**, and
the ledger records *excluded* bounds with their verified counterexamples. Protocol:
1. Before any prover round on claim X, spend a bounded falsification pass: PARI/GP + python-flint
   exact sweeps, nauty/geng small graphs, RoundingSat/SAT for 0-1 claims, msolve for algebraic
   systems, flatter/fpylll for lattice/linear-relation sanity (PSLQ-style refutations).
2. Every surviving candidate bound gets stress-tested at hypothesis boundaries and on the
   conjectured extremizer suite (see math-reasoning-trace-methodology Phases 0–1).
3. Log refuted sub-claims into the dead-end ledger WITH the exact counterexample witness — this
   is what stops round t+1 from re-proposing round t's corpse.

## 5. LEAP: the formal (Lean) lane — our Blueprint→Fable upgrade

AND-OR proof DAG, shared across the whole run (OR node = goal/lemma statement; AND node = one
decomposition of its parent; parent proved iff some AND child has all its OR children proved):
1. **Direct first:** state reader pulls goal + deps + related lemmas (LeanSearch/LeanExplore);
   NL prover writes an informal proof; formal prover translates; Lean compiler checks; reviser
   iterates on compiler errors (up to ~20 feedback steps — Gemini-class models gain 20%→36.6%
   Pass@1 from iteration; specialized provers like Goedel-Prover-V2 do NOT benefit).
2. **Decompose only when direct fails:** draft an *informal blueprint* → translate to a Lean
   sketch where the parent body is `sorry`-free and **`sorry` appears only in the newly
   proposed lemma statements** (preserves AND-OR semantics). Compiler must accept the sketch.
3. **LLM decomposition reviewer (the critical filter):** before committing a decomposition,
   judge whether subgoals are relevant, genuinely easier, and plausibly completable. Without
   it, agents loop on formally-admissible-but-useless splits (e.g. subgoal syntactically
   identical to the grandparent goal) until budget death. Reject → backtrack → alternative split.
4. **State writer enforces acyclicity** before any DAG commit.
5. **Memoization + anticipatory lemmas:** verified lemma nodes are shared by all branches
   (never reprove); blueprints may propose not-yet-needed auxiliary lemmas that stay available.
   DAG-vs-tree ablation: 83.3%→73.3% Basic, 56.7%→40% Advanced without sharing.
Our wiring: node-level closers = `norm_num`/`positivity`/`grind`/`GroebnerTactic`/`lean-smt`/
`LeanHammer` (WSL: `parallelism := false`) / `LeanCert (trust := kernel)`; final artifact passes
the SKILL.md axiom gate and **nanoda_bin** `.olean` audit (dual kernel); keep the DAG as the
Blueprint stage-1 output and let the stage-2 executor own one OR node per job. Toolchain
fidelity matters: Google ships per-paper pins (Lean v4.33.0/v4.33.1/v4.35.0, Mathlib commit
`0df444a360eaa60ab8c11dca51a86af692955474`, `lake comparator` configs, SHA256SUMS) — mirror that
in receipts.

## 6. Literature & citation grounding (anti-hallucination)

- Verifiers treat **every citation as incorrect until checked** — resolve each cited statement
  against the actual source (arXiv/DOI), confirm the theorem number and hypotheses (also audit
  item #1 of the trace-methodology skill).
- Literature reviewers run at start AND mid-run, targeted at the current wall.
- Priority & concurrency etiquette (the Erdős–Hajnal case is the template: Tung H. Nguyen
  proved P_k first, arXiv:2610.24887; Google acknowledged explicitly, coordinated announcement,
  published raw outputs first, expository arXiv after): before announcing any "first", sweep
  arXiv/hexagonmath/GitHub for concurrent work, name it, and if contacted-party priority is
  plausible, say so in the receipt. Independent rediscovery ≠ novelty.
- Ground truths: the premise graph is the first literature stop (personalized-PageRank bridges from
  the problem node to papers/lemmas); "Open" flags on aggregator sites are advisory only — verify upstream
  (`sorry`-grep statements, merged-PR file lists, OEIS b-files, MathSciNet-grade citation).

## 7. Pre-release checklist (merge of Google's 3 pillars with ours)

1. Dual adversarial verification passed (solo-read + comparative-read; two independent engines
   for certificates) — no single-verifier acceptance, ever.
2. Exposition audit: the final write-up re-checked against the accepted proof (consolidation
   introduces errors; audit the *document*, not just the proof).
3. Lean 4.33.1 formalization where feasible: 0 `sorry`, axioms ⊆ {propext, Classical.choice,
   Quot.sound}, `native_decide`/reflection disclosed, nanoda_bin audit; pin + publish toolchain
   and hashes.
4. Attribution section names prior AND concurrent work; autonomy/significance labels + HAI
   interaction card in the wave receipt; no novelty claim without a priority sweep.
5. Abstention honored: if the verifier consensus is UNCERTAIN, ship "open, with verified
   partial ledger" (Tier 2/3 per MATH-INV), never a bluffed theorem.

## 8. Result corpus (evidence base + Memgraph anchor set, Dec 2026)

Cogentic companion papers (paper §3, Gemini 3.1 Pro / early Gemini 4 Argon): O(d)-regret proper
online inverse linear optimization (2609.13440); two-sided Bulow–Klemperer STR(m,n+2) ≥
OPT(m,n) (2609.27304); anytime experts regret (1+O(√(lnlnn/lnn)))√(t·ln n/2) (2609.27206);
3.52·max(SRev,BRev) ≥ OPT additive buyer (2609.28873); autobidding PoA 1.5 (n=2) and
2−1/(4n+1) (forthcoming); + AlphaEvolve-assisted bilateral-trade lower bound (2603.08679).
Gemini 4 era (`cogentic_research_papers/`, Oct 30–Dec 2 2026, several with full Lean
formalizations): 1/5-approx Nash `MaximinKiteNE` (Lean v4.35.0); L_N[1/3,105] Las Vegas
factoring (Lean v4.35.0); sub-quasi-poly fixed-char discrete log (pn)^{o(log n)} (Lean
v4.35.0); deterministic L_N[3/4] factoring + QNR (vs hexagon:2610.00600/00711); log-rank
D^{cc} ≤ C'·r^{1/2−ε}, ε=5e-6 (Lean v4.33.0); edge reconstruction at m ≥ 1000·n (Lean
v4.33.0; prior Müller 1977 n·log n); no-FPTAS for ε-CE in convex games (exp(Ω(d^{1/16}))
oracle LB); O(logloglog m) subadditive prophet inequalities (tight up to llll m); fictitious
play Θ(N^{-1/2}) exponent (concurrent: 2610.08768); near-quadratic O(d² log² d) VC sample
compression (weak Floyd–Warmuth conjecture settled); Erdős–Hajnal for ALL paths + spiders,
birds, sawtooths, brooms, small trees (superhuman/FutureMath, 23 Lean files ≈ 2.4M LoC total
project; Nguyen 2610.24887 has P_k priority). Cohen–Lenstra (superhuman/cohen_lenstra, w/
Carlo Pagano + Aletheia 2, "Discovery Strike" effort): average 5-torsion in imaginary
quadratic class groups = 2 (first new Cohen–Lenstra moment since Davenport–Heilbronn 1971;
Lean v4.33.1, 4,534 files ≈ 3.87M LoC, Mathlib-only, axiom-clean) and second moment of
3-torsion bounded (Lean v4.33.0, 279 files ≈ 151k LoC; imaginary case in Lean). Benchmarks in
`superhuman/`: IMO-AnswerBench(400) / ProofBench(60) / GradingBench(1000) / LeanProofBench
(Lean+Mathlib 4.27.0), FutureMath, LEAP solutions (Putnam-2025 12/12, LEAN-IMO-Bench,
Erdős-457, Knuth cycles subproblem >5K LoC); `aletheia/` raw prompts+outputs (BKKKZ26, Erdos
case study 2601.22401, F26 eigenweights 2601.23245, FYZ26 2601.18557, ACGKMP26 2601.23229,
LeeSeo26 2602.02450, HodgeBundle 2603.19052, Kirby 5.16, FirstProof FP2/5/7/8/9/10).
