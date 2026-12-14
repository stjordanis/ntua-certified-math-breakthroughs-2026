# Contributing & Independent Replication

Thank you for your interest in replicating, auditing, or extending the certified mathematical breakthroughs in this archive!

## High-Value Contributions

1. **Independent Clean-Room Verification:** Re-verifying any MIPLIB 2017 closure (`genus-sym-g62-2`, `xmas10`, `xmas10-2`), `teorth/optimizationproblems` world record (e.g., `C_1a >= 1.403`, `C_83a` 300-digit, `C_21b`/`C_21c` 100-digit), or Lean 4.33.1 module in a separate language, interval arithmetic library, or theorem prover.
2. **Adversarial Negative-Control Canaries:** Submitting new mutation tests that attempt to forge a certificate or bypass a verifier check under `python3 -O`.
3. **Tighter Bounds or Upstream Integration:** Improved exact rational witnesses, upstream PR links to `teorth/optimizationproblems`, `google-deepmind/formal-conjectures`, or ZIB MIPLIB 2017 status updates.

## Immutability Policy for `v1.1` Certificates

- Published `v1.1` certificates, witnesses, peer-reviewed PDFs, and Zenodo provenance records mirror [`https://doi.org/10.5281/zenodo.25199634`](https://doi.org/10.5281/zenodo.25199634) and are treated as immutable archival records.
- New verification engines, independent replication receipts, or stricter bounds should be proposed via Pull Request without modifying existing `v1.1` witness bytes, and must pass all checks in `.github/workflows/verify_archive_integrity.yml`.
- All submitted Python verifiers must use explicit `if ...: raise RuntimeError(...)` guards (`0` `assert` statements) so verification remains sound under `python3 -O`, and must never use dynamic execution (`eval`, `exec`, `pickle.loads`, or `shell=True`).
