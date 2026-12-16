# Security & Mathematical Soundness Policy (`v1.3`)

## Scope

This repository is a static, cryptographically verifiable scientific archive mirroring the **`v1.3`** release (Concept DOI [`https://doi.org/10.5281/zenodo.25161966`](https://doi.org/10.5281/zenodo.25161966)). Every mathematical claim is backed by an immutable witness or formal proof checkable with independent open-source tools.

## Automated Integrity Guarantees

Every push and pull request is automatically checked by [`.github/workflows/verify_archive_integrity.yml`](.github/workflows/verify_archive_integrity.yml):
- 100% `SHA256SUMS.txt` verification across the entire archive and MIPLIB 2017 ZIB bundle,
- Nesting-aware Lean 4 scan confirming `0` `sorry`, `0` `admit`, and `0` `native_decide` across all `135` `.lean` modules,
- Python AST verification confirming `0` `assert` statements in all hardened `python3 -O` verifiers,
- Strict 12-file standalone verifier `.jl` whitelist, `< 50 MiB` per-file cap, binary-executable ban, and zero-leak scan across all text files and all `11` PDFs (`pdftotext`, also enforcing `0` `??`).
