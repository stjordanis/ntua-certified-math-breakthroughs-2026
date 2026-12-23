# Exact CLI, Julia & Lean 4 Recipes

## 1. Lean 4.33.1 `lakefile.toml` Ordering Rule

Always list `Hammer` BEFORE `mathlib` so shared `batteries` dependencies do not trigger a full Mathlib rebuild. Pin companion tactics (`leancert`, `smt`, `pblean`, `hex-ecpp-theory`, `PrimeCert`, `GroebnerTactic`) to commits matching your active `lean-toolchain` (`v4.33.1` main workspace, or `v4.36.0` in a separate `elan` worktree):

```toml
[[require]]
name = "Hammer"
git = "https://github.com/JOSHCLUNE/LeanHammer"
rev = "v4.33.1"

[[require]]
name = "mathlib"
scope = "leanprover-community"
rev = "v4.33.1"
```

## 2. LeanCert, Hammer, lean-smt & ECPP Tactics

```lean
import LeanCert.Tactic
import Hammer
import Smt
import HexECPPTheory

-- Pure kernel interval verification (no Lean.ofReduceBool axiom):
example : Real.log 2 < 7 / 10 := by leancert (trust := kernel)

-- Unique root certification on [1, 2]:
example : ExistsUnique (fun x => x >= (1 : Real) ∧ x <= 2 ∧ x ^ 2 - 2 = 0) := by
  leancert (trust := kernel)

-- Low-RAM WSL LeanHammer call:
example (h : a = b) : f a = f b := by hammer { parallelism := false }

-- cvc5 proof reconstruction via lean-smt:
example [Group G] : ∀ (a : G), a * a⁻¹ = 1 := by
  smt +mono [mul_assoc, one_mul, inv_mul_cancel]
```

## 3. Pseudo-Boolean & Max-Clique Dual Verification (`RoundingSat` / `Glasgow` -> `CakePB` + Lean 4)

```bash
# Activate isolated user-space math toolchain if present:
[[ -f "$HOME/math_tools/env.sh" ]] && source "$HOME/math_tools/env.sh"

# 1a. Solve 0-1 OPB with RoundingSat:
roundingsat instance.opb --proof-log=raw.pbp

# 1b. Or solve Max-Clique / Subgraph Isomorphism with proof logging:
glasgow_clique_solver graph.dimacs --prove raw

# 2. Elaborate to explicit kernel format & verify in HOL4-verified CakePB (Engine 1):
veripb --elaborate instance.opb raw.pbp --proofOutput kernel.pbp
cake_pb instance.opb kernel.pbp

# 3. Precompile native reflection checker & verify in Lean 4 pb-catcher (Engine 2):
lake build PBCatcherKernel
```

In Lean 4 (`pb-catcher`):

```lean
import PBCatcher
veripb_reflect my_verified_bound "instance.opb" "kernel.pbp"
```

## 4. Arbitrary-Precision SDP & Exact Rational Rounding (`ClusteredLowRankSolver.jl` & `flatter`)

```julia
# Run inside air-gapped Tier-B env:
# JULIA_DEPOT_PATH="$HOME/math_tools/julia_depot" julia --project="$HOME/math_tools/julia_envs/sdp"
using ClusteredLowRankSolver, Nemo
status, dualsol, primalsol, elapsed, err = solvesdp(problem; duality_gap_threshold=1e-40)
ok, esol = exact_solution(problem, dualsol, primalsol)
ok || error("Exact rational rounding failed; increase working precision or basis degree")
exact_bound = objvalue(problem, esol)    # Exact Rational / Algebraic value
exact_gram = matrixvar(esol, :X)         # Exact PSD matrix for second-engine check
```

Fast sub-quadratic lattice reduction (26.5x faster than `fplll` on large/million-bit bases):

```bash
flatter -rhf 1.01 < basis_fplll.txt > reduced_basis.txt
```

## 5. Exact Real Root Isolation (`msolve v0.11.0`) & Certified Homotopy (`HomotopyContinuation.jl`)

```bash
# Input format (in.ms): line 1 = comma-separated vars, line 2 = 0 (char 0), lines 3+ = polynomials
msolve -t 2 -f in.ms -o boxes.ms
# Outputs guaranteed dyadic rational isolating boxes [[a1 / 2^k, b1 / 2^k], ...]
```

```julia
# Run inside air-gapped Tier-B env:
# JULIA_DEPOT_PATH="$HOME/math_tools/julia_depot" julia --project="$HOME/math_tools/julia_envs/cap"
using HomotopyContinuation
@var x y
F = System([x^2 + 2y - 1, y^2 - 2])
res = solve(F)
cert = certify(F, res; max_precision = 256)  # Rigorous Arblib Krawczyk interval enclosures
```

## 6. Validated PDE/BVP (`RadiiPolynomial.jl`), Spectral (`BallArithmetic.jl`) & Extrema (`ArbExtras.jl`)

```julia
# Run inside air-gapped Tier-B env:
# JULIA_DEPOT_PATH="$HOME/math_tools/julia_depot" julia --project="$HOME/math_tools/julia_envs/cap"
using BallArithmetic, Arblib, ArbExtras
# Directed-rounding generalized symmetric-definite eigenpair enclosures (Ax = lambda Bx):
certs = verify_generalized_eigenpairs(BallMatrix(A), BallMatrix(B))
# Rigorous univariate upper-bound verification f(x) <= C on [a, b] via ArbSeries Taylor jets:
is_valid = ArbExtras.bounded_by(f, Arf(a), Arf(b), Arf(C))
```

## 7. Holonomic Guessing & Wilf-Zeilberger Certificates (`ore_algebra` via `passagemath`)

```bash
ORE_PY="${ORE_PYTHON:-$HOME/math_tools/venvs/ore/bin/python}"
[[ -x "$ORE_PY" ]] || ORE_PY="$HOME/.venvs/ore/bin/python"
"$ORE_PY" - << 'EOF'
from ore_algebra import OreAlgebra, guess
from sage.all import QQ, PolynomialRing
R, n = PolynomialRing(QQ, 'n').objgen()
A, Sn = OreAlgebra(R, 'Sn').objgen()
rec = guess([1, 1, 2, 5, 14, 42, 132, 429, 1430], A)
print(rec)
EOF
```
