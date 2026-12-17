# Contributing & Independent Replication (`v1.7`)

We welcome independent clean-room verification, adversarial negative-control mutation attacks, and tighter certified bounds for any MIPLIB 2017 closure (`genus-sym-g62-2`, `xmas10`, `xmas10-2`, `neos-3695882-vesdre`, `graph40-20-1rand`), `teorth/optimizationproblems` world record (`62/62` across `50` distinct constants [`12` held on both sides — `C_82a` now joins both sides!] + `C_1a >= 1.403`), or Lean 4.33.1 module (`159` kernel-verified modules + all `10/10` LIVE CI-green `lefttosolve2/open-math-agents` PRs `#304537`, `#305030`, `#305035`, `#305040`, `#305048`, `#305765`, `#305767`, `#305770`, `#305775`, `#305780` + queued PR #6 `oeis-a362006.R1.H1`).

All submitted Python verifiers must use explicit `if ...: raise RuntimeError(...)` guards (`0` `assert` statements so verification remains sound under `python3 -O`), and must never use dynamic execution (`eval`, `exec`, `pickle.loads`, or `shell=True`).
