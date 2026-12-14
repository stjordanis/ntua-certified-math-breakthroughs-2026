# Security & Mathematical Soundness Policy

## Scope

This repository is a static, cryptographically verifiable scientific archive mirroring the live Zenodo **`v1.1`** deposit ([`https://doi.org/10.5281/zenodo.25199634`](https://doi.org/10.5281/zenodo.25199634)). Every mathematical claim is backed by an immutable witness or formal proof checkable with independent open-source tools.

## Reporting a Mathematical Soundness Issue or Verifier Bug

We actively welcome hostile adversarial audits, forged-certificate canary attacks, and independent re-verification across distinct compilers, arithmetic libraries, and proof assistants.

If you discover:
1. Any discrepancy in a mathematical certificate, witness, or Lean 4 formalization,
2. Any soundness bug, overflow hazard, or `python3 -O` assertion bypass in a standalone verifier script, or
3. Any cryptographic checksum mismatch against `audits_and_manifests/SHA256SUMS.txt` or Zenodo `v1.1`,

please open a GitHub Issue or Security Advisory with:
- The exact file path and SHA-256 hash of the artifact under review,
- A minimal reproducible script or forged certificate demonstrating the issue, and
- Your environment details (OS, Python/GCC/FLINT/MPFR/Lean version).

## Automated Integrity Guarantees

Every push and pull request is automatically checked by [`.github/workflows/verify_archive_integrity.yml`](.github/workflows/verify_archive_integrity.yml):
- 100% `SHA256SUMS.txt` verification across the entire archive and MIPLIB 2017 ZIB bundle,
- Nesting-aware Lean 4 scan confirming `0` `sorry`, `0` `admit`, and `0` `native_decide` across all `115` `.lean` modules,
- Python AST verification confirming `0` `assert` statements in all `v1.1` hardened verifiers (`python3 -O`-immune),
- Automated binary-executable and zero-leak audit across all text files and PDFs.
