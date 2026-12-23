# Portable Agent Skills — Certified Math Stack + Proof-Discovery Methodology (`v2`)

Vendor-neutral, zero-leak, ready-to-install [`agentskills.io`](https://agentskills.io/) bundles that
make any coding agent enforce **dual-kernel, zero-hallucination mathematical verification** out of
the box. Companion to
[`../PROOF_DISCOVERY_METHODOLOGY_COGENTIC_CERTIFIED_STACK.md`](../PROOF_DISCOVERY_METHODOLOGY_COGENTIC_CERTIFIED_STACK.md).

**Author:** Stylianos Iordanis — National Technical University of Athens (NTUA ·
[`stjordanis@mail.ntua.gr`](mailto:stjordanis@mail.ntua.gr)) ·
ORCID [`0000-0002-1217-5591`](https://orcid.org/0000-0002-1217-5591)
**License:** Apache-2.0 · **Self-contained:** no network calls, no telemetry, no private paths, no
proprietary source code.

---

## 1. What is in the bundle

```
portable_agent_skills/
├── certified-math-stack/
│   ├── SKILL.md                                   # 84 L  — environment rules, 6-lane routing, blacklist, 8-step loop
│   ├── references/
│   │   ├── google-proof-discovery-protocol.md     # 211 L — Cogentic / Aletheia / LEAP distillation (Dec 2026)
│   │   └── cli-and-lakefile-recipes.md            # 131 L — exact Lean 4 / VeriPB / Julia / msolve recipes
│   └── scripts/
│       └── audit_dual_verify.sh                   # 111 L — runnable 2 GiB guard + PB + dual-kernel Lean auditor
└── math-reasoning-trace-methodology/
    └── SKILL.md                                   # 155 L — single-agent discovery & 8-point gap-audit playbook
```

| Skill | Load it when | Do **not** load it for |
| :--- | :--- | :--- |
| **`certified-math-stack`** | Proving sharp analytic/geometric bounds, formalizing or reducing open conjectures, certifying `0-1`/MIP/Ramsey/clique/graph bounds, isolating real algebraic roots, guessing D-finite/WZ identities, validating ODE/PDE/spectral enclosures | Casual unverified floating-point plotting; general web or application engineering |
| **`math-reasoning-trace-methodology`** | Designing a proof architecture, improving an extremal constant, auditing a finished draft for gaps, routing a stuck proof to a different representation | Anything that is not a mathematical argument |

Both skills are progressive-disclosure: the `SKILL.md` files stay small and the agent loads the
`references/` only when the task actually needs them.

---

## 2. One-line install (any agent, from a clone of this archive)

```bash
# from the repository root
SKILLS=methodology/certified_math_proof_discovery_v2/portable_agent_skills

mkdir -p .agents/skills && cp -r "$SKILLS"/certified-math-stack "$SKILLS"/math-reasoning-trace-methodology .agents/skills/ && chmod +x .agents/skills/certified-math-stack/scripts/audit_dual_verify.sh
```

`.agents/skills/` is the shared convention read natively by **Antigravity, Codex CLI, Cursor,
GitHub Copilot and Gemini CLI**. The table below gives the exact per-agent path for every target,
plus the extra wiring Claude Code and OpenCode want.

---

## 3. Per-agent installation

Run the one-liner in §2 first, then the row you need. `PROJECT` = project-local (checked into the
repo, shared with collaborators); `USER` = available in every project on the machine.

| Agent | Scope | Command |
| :--- | :--- | :--- |
| **Antigravity** | `PROJECT` | already done by §2 — reads `.agents/skills/` |
| | `USER` | `mkdir -p ~/.agents/skills && cp -r "$SKILLS"/* ~/.agents/skills/` |
| **Claude Code** | `PROJECT` | `mkdir -p .claude/skills && cp -r "$SKILLS"/* .claude/skills/` |
| | `USER` | `mkdir -p ~/.claude/skills && cp -r "$SKILLS"/* ~/.claude/skills/` |
| **Codex CLI** | `PROJECT` | already done by §2 — reads `.agents/skills/` |
| | `USER` | `mkdir -p ~/.codex/skills && cp -r "$SKILLS"/* ~/.codex/skills/` |
| **Cursor** | `PROJECT` | `mkdir -p .cursor/skills && cp -r "$SKILLS"/* .cursor/skills/` |
| **GitHub Copilot** | `PROJECT` | already done by §2 — reads `.agents/skills/` |
| **Gemini CLI** | `PROJECT` | already done by §2 — reads `.agents/skills/` |
| | `USER` | `mkdir -p ~/.gemini/config/skills && cp -r "$SKILLS"/* ~/.gemini/config/skills/` |
| **OpenCode** | `USER` | `mkdir -p ~/.config/opencode/skills && cp -r "$SKILLS"/* ~/.config/opencode/skills/` |

Prefer symlinks to a single source of truth when an agent supports them (keeps all copies
bit-identical):

```bash
mkdir -p .claude/skills
ln -sfn ../../.agents/skills/certified-math-stack .claude/skills/certified-math-stack
ln -sfn ../../.agents/skills/math-reasoning-trace-methodology .claude/skills/math-reasoning-trace-methodology
```

Verify every copy is identical after installing to more than one location:

```bash
find . ~/.agents ~/.claude -name SKILL.md -path '*certified-math-stack*' -exec sha256sum {} +
```

---

## 4. Smoke-test the runnable gate

```bash
chmod +x .agents/skills/certified-math-stack/scripts/audit_dual_verify.sh
.agents/skills/certified-math-stack/scripts/audit_dual_verify.sh --help

# pseudo-Boolean lane (needs veripb + cake_pb on PATH)
.agents/skills/certified-math-stack/scripts/audit_dual_verify.sh pb instance.opb raw.pbp

# Lean 4 dual-kernel lane (needs lake + lean4export + nanoda_bin on PATH)
.agents/skills/certified-math-stack/scripts/audit_dual_verify.sh lean ./MyLeanProject MyModule
```

The `lean` subcommand builds the target with the Lean 4 C++ kernel (Engine 1), exports the kernel
declarations with `lean4export`, and re-checks the export in the zero-shared-code Rust
`nanoda_lib`/`nanoda_bin` kernel (Engine 2) with
`permitted_axioms = ["propext", "Classical.choice", "Quot.sound"]` and
`unpermitted_axiom_hard_error = true`. Pass `--allow-native-decide` **only** when you intend to
disclose `Lean.ofReduceBool` / `Lean.trustCompiler` in the release; it widens the axiom allowlist.

The script auto-sources `$HOME/math_tools/env.sh` when present and enforces a `2 GiB` RSS ceiling via
`prlimit` for `run-wsl`, matching the zero-`sudo`, zero-OS-mutation installation discipline the
skills assume.

---

## 5. Hard ground rules the skills will not let an agent relax

1. **Two independent, zero-shared-code verification engines** before any bound or theorem is
   reported as proved. Agreement between an engine and itself is worth nothing.
2. **`0` `sorry`, axioms ⊆ `{propext, Classical.choice, Quot.sound}`** for every final Lean theorem;
   any reflection (`native_decide`, `veripb_reflect`) disclosed explicitly or replaced by
   `LeanCert (trust := kernel)`.
3. **Exact certificates only** — exact rationals, Arb balls, LRAT/DRAT, VIPR, pseudo-Boolean kernel
   proofs. Floating-point output is never a certificate.
4. **Abstention is a result.** `UNCERTAIN` verifier consensus ships as "open, with verified partial
   ledger" at Tier 2/3, never as a bluffed theorem.
5. **Zero `sudo`, zero OS-wide mutation, `<= 2 GB` RAM per WSL job**; multi-node and `> 4 GB` work is
   emitted as self-contained Colab notebooks or Slurm batch scripts instead of being run locally.
6. **Clean-room license air-gap.** GPL/LGPL/AGPL tools are unrestricted for discovery and
   certificate emission, but their code is never linked or copied into permissively licensed or
   closed-source code you redistribute — only problem files and certificates are exchanged.
7. **Zero-leak hygiene.** Never embed personal emails, credentials, API keys, local machine paths or
   proprietary internals in prompts, skills, public benchmarks or third-party solvers.

---

## 6. Related

- [`../PROOF_DISCOVERY_METHODOLOGY_COGENTIC_CERTIFIED_STACK.md`](../PROOF_DISCOVERY_METHODOLOGY_COGENTIC_CERTIFIED_STACK.md)
  — the full `8`-step protocol these skills operationalize.
- [`certified-math-stack`](https://github.com/stjordanis/certified-math-stack) — the `63`-tool stack
  with the complete tool inventory, the frontier software survey, Lean 4 + Rust `nanoda_bin`
  examples, and Paper 11.
- [`black-hole-math-graph-universe`](https://github.com/stjordanis/black-hole-math-graph-universe) —
  public mirror of the cross-domain mathematical knowledge graph used for premise and priority
  mining.
- [`README_VERIFY.md`](../../../README_VERIFY.md) — one-command verification quickstarts for this
  archive.
