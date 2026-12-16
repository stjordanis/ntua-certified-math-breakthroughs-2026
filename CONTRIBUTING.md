# Contributing & Independent Replication (`v1.3`)

We welcome independent clean-room verification, adversarial negative-control mutation attacks, and tighter certified bounds for any MIPLIB 2017 closure (`genus-sym-g62-2`, `xmas10`, `xmas10-2`, `neos-3695882-vesdre`, `graph40-20-1rand`), `teorth/optimizationproblems` world record (`44/44` + `C_1a >= 1.403`), or Lean 4.33.1 module (`135` modules).

All submitted Python verifiers must use explicit `if ...: raise RuntimeError(...)` guards (`0` `assert` statements so verification remains sound under `python3 -O`), and must never use dynamic execution (`eval`, `exec`, `pickle.loads`, or `shell=True`).
