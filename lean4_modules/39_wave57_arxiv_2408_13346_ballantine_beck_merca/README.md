# Wave-57 World-First End-to-End Dual-Kernel Proof of Ballantine–Beck–Merca Conjecture 1(ii) (`arXiv:2408.13346`, All $n \ge 21$)

> ## :trophy: World-First End-to-End Formal Proof & Honest Attribution (`MATH-INV-01` & `R63`)
>
> - **Live Upstream Status (Verified `2026-12-25` on `google-deepmind/formal-conjectures` `main` `2413e93d`):** [`FormalConjectures/Arxiv/2408.13346/PartitionsElementarySymmetric.lean`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Arxiv/2408.13346/PartitionsElementarySymmetric.lean) marks `Arxiv.«2408.13346».oddCount_three_ge_distinctCount_three` (`∀ n ≥ 21`) as **`@[category research open, AMS 5 11]`**.
> - **Explicit Credit to Prior/Concurrent Asymptotic Hybrid Work (`PR #11798`):** We explicitly credit **`n1ghtr1der365`** ([`n1ghtr1der365/partitions_e3`](https://github.com/n1ghtr1der365/partitions_e3), commit `4f978aff8d`, pushed Dec 24, 2026; Palomar Registry `PALOMAR-2026-12-24-000294`; open `formal-conjectures` PR [`#11798`](https://github.com/google-deepmind/formal-conjectures/pull/11798)) for the prior/concurrent hybrid elementary proof combining a Lean 4 formalization of the asymptotic variant **`n ≥ 100,000`** (`oddCount_three_ge_distinctCount_three.variants.ge_100000`) with an external Python script (`src/verify_proof.py`) verifying `21 ≤ n ≤ 100,000` outside Lean (explicitly keeping the full `∀ n ≥ 21` conjecture `@[category research open]` upstream).
> - **Our World-First Verified Contribution (`Tier 1: Dual-Kernel Certified General Proof`):**
>   1. The **first-ever 100% end-to-end machine-checked formal proof of the FULL UNCONDITIONAL CONJECTURE `∀ n ≥ 21`** (`Arxiv.«2408.13346».oddCount_three_ge_distinctCount_three`), with **zero external scripts**, closing the entire `21 ≤ n < 100,000` finite-to-asymptotic gap AND the infinite tail directly inside the Lean `4.33.1` kernel (`0` `sorry`, `0` `admit`, `0` `native_decide`, `0` `set_option`, `0` errors, `0` warnings; `#print axioms` strictly `[propext, Classical.choice, Quot.sound]`).
>   2. **Three-Order-of-Magnitude Threshold Reduction (`100,000 → 134`):** Lowers the infinite-tail analytic threshold from `100,000` down to **`134`** via Franklin's Involution (`euler_pentagonal_sum`), the pentagonal convolution recurrence (`D_pentagonal_convolution`), Euler's odd-divisor-sum identity (`euler_divisor_sum_D`), a weighted `Φ₁` merge injection on `U10`, a 4-case `{7, 11}` shift-12 hockey-stick bound, a two-exponential divisor-sum bridge on `[1000, 2400]`, and an inductive `k = 33` simplex bound on `[2400, ∞)`, while certifying `[40, 133]` via exact kernel-verified tables and `[21, 39]` via explicit disjoint odd-partition witness families.
>   3. **Independent Zero-Shared-Code Rust Dual-Kernel Verification (`nanoda_bin v0.4.33`):** **`Checked 21506 declarations with no errors`** (`125,998,073` B NDJSON proof-DAG, bit-identical SHA-256 `9c5e27228d40152ca2f29422e0c17900e963bb7f9cc22276cbd02b046818054c`, `875.79` MiB peak RSS `<< 2,048` MiB cap, `unpermitted_axiom_hard_error: true`).

---

## 1. Modular 6-File Proof Suite Manifest (`#259`–`#264`)

| # | Module | Lines (Total / NE / Code) | Bytes | Proved Decls (`thm`+`lem`) | SHA-256 (Unix LF) | Role & Lean `4.33.1` Status |
| :-: | :--- | ---: | ---: | ---: | :--- | :--- |
| `#259` | [`PartitionsE3Core.lean`](PartitionsE3Core.lean) | `2,788` / `2,681` / `2,627` | `138,090` | `68` (`14`+`54`) | `15a8899296a78544730bd6216c2bb1ea7c98b4206998494f634881bd2e59729c` | Verbatim defs, $S_1/S_2/S_3$ bounds, `S10` forbidden 4-tuples, `pivot_reduction_ge_134` (`EXIT=0`, `0` errs, `0` warns; `1` benign `info: Try this: ring_nf` hint) |
| `#260` | [`PartitionsE3Pentagonal.lean`](PartitionsE3Pentagonal.lean) | `1,140` / `1,102` / `1,056` | `57,107` | `18` (`3`+`15`) | `b0a052f5d53321b05e2e0f0c5540139c0074ba145f89510cca9b2bde56f145b2` | Franklin's Involution (`euler_pentagonal_sum`), `D_pentagonal_convolution`, `euler_divisor_sum_D` (`EXIT=0`, `0` errs, `0` warns, `0` output; `2` anon `Decidable` instances at L219/L224) |
| `#261` | [`PartitionsE3Tables.lean`](PartitionsE3Tables.lean) | `1,286` / `1,175` / `1,148` | `307,152` | `95` (`52`+`43`) | `42ef9feb0d155d77dda9f72818f1958631140e0d9853a03db5393059ad9a3770` | Kernel-certified `getD`/`getU10` (`0..1000`), `O3_eq_D_sub`, `OcompGe2` (`1..72`), `getForbS10`, closes **`40 ≤ n ≤ 133`** (`EXIT=0`, `0` errs, `0` warns, `0` output) |
| `#262` | [`PartitionsE3Small.lean`](PartitionsE3Small.lean) | `822` / `776` / `759` | `44,283` | `35` (`20`+`15`) | `fa6a435c3573b1109c09e1452e76fa054741d087e32245be7bd9984348469b1b` | Disjoint explicit witness families `E(n)` (`|E(n)| ≤ 15`) + `{1,3,5,5,5,5}` at `n = 24`, closes **`21 ≤ n ≤ 39`** (`EXIT=0`, `0` errs, `0` warns, `0` output) |
| `#263` | [`PartitionsE3Tail.lean`](PartitionsE3Tail.lean) | `1,938` / `1,866` / `1,824` | `104,884` | `52` (`20`+`32`) | `cf31b891457c077418014c0e20cedc4e92f8b874abe25fe4d14658f1bffde079` | Weighted `Φ₁` merge injection, 4-case `{7,11}` shift-12 hockey-stick, 2-exp bridge `[1000, 2400]`, `k = 33` simplex `[2400, ∞)`, closes **`n ≥ 134`** (`EXIT=0`, `0` errs, `0` warns, `0` output) |
| `#264` | [`PartitionsElementarySymmetric.lean`](PartitionsElementarySymmetric.lean) | `45` / `38` / `16` | `2,054` | `1` (`1`+`0`) | `7e86a691df89035ea27717325302f64aed57fd9a354ab9880017fcfb6f0466f8` | Top-level verbatim theorem **`oddCount_three_ge_distinctCount_three`** (`∀ n ≥ 21`) (`EXIT=0`, `0` errs, `0` warns, `0` output) |
| **Total** | **6 Modules** | **`8,019`** / `7,638` / `7,430` | **`653,570`** | **`269`** (`110`+`159`) | — | **`+145` `def`s + `2` anon `instance`s · `0` raw & stripped forbidden tokens** |

### Dual-Kernel Verification Receipts
- **Engine 1 (Lean `4.33.1` C++ Kernel):** All `6 / 6` modules freshly built in an isolated directory (`-D autoImplicit=false -D relaxedAutoImplicit=false -D pp.unicode.fun=true -D maxHeartbeats=400000`), total `497.12 s`, `0` errors, `0` warnings. Verbatim upstream definitions (`pre`, `oddCount`, `distinctCount`) verified definitionally equal (`rfl`) to live `google-deepmind/formal-conjectures` `main` (`2413e93d`).
- **Axiom Audit (`#print axioms`):** [`axioms_audit.txt`](axioms_audit.txt): `'Arxiv.«2408.13346».oddCount_three_ge_distinctCount_three' depends on axioms: [propext, Classical.choice, Quot.sound]`.
- **Engine 2 (Zero-Shared-Code Rust `nanoda_bin v0.4.33`):** `EXPORT_OK decls=21506 names=120666 levels=537 exprs=2256337` (`125,998,073` B = `120.16` MiB, bit-identical SHA-256 `9c5e27228d40152ca2f29422e0c17900e963bb7f9cc22276cbd02b046818054c`), **`Checked 21506 declarations with no errors`** (`176.59 s` / `2:55.95` inner wall, `896,808` kB = `875.79` MiB peak RSS `<< 2,048` MiB cap; path-scrubbed log: [`nanoda_console.txt`](nanoda_console.txt); JSON receipt: [`dual_kernel_receipt.json`](dual_kernel_receipt.json)).

---

## 2. Verbatim Upstream Statement & Exact Threshold Verification (`n = 1..60`)

```lean
namespace Arxiv.«2408.13346»

def pre (j : ℕ) {n : ℕ} (p : Nat.Partition n) : Multiset ℕ :=
  (p.parts.powersetCard j).map Multiset.prod

noncomputable def oddCount (j n : ℕ) : ℕ :=
  {m : Multiset ℕ | (∃ p : Nat.Partition n, pre j p = m) ∧ ∀ x ∈ m, Odd x}.ncard

noncomputable def distinctCount (j n : ℕ) : ℕ :=
  {m : Multiset ℕ | (∃ p : Nat.Partition n, pre j p = m) ∧ m.Nodup}.ncard

theorem oddCount_three_ge_distinctCount_three (n : ℕ) (hn : 21 ≤ n) :
    distinctCount 3 n ≤ oddCount 3 n
```

Independent exhaustive verification for `n = 1..60` confirms that `d_3(n) ≤ o_3(n)` fails at `n ∈ {6, 8, 10, 12, 14, 16, 18}` (last failure `n = 18`: `d_3(18) = 45 > o_3(18) = 42`), hits exact equality at `n = 20` (`d_3(20) = o_3(20) = 60`, making `n = 21` the sharp strict-inequality threshold), and holds strictly for all `21 ≤ n ≤ 60` (`n = 21`: `69 < 76`; `n = 22`: `82 < 84`; `n = 24`: `114 < 117`; `n = 60`: `7,780 < 10,866`).

---

## 3. Independent Verification

Inside any Lean `4.33.1` + Mathlib `v4.33.1` Lake project matching [`../lean-toolchain`](../lean-toolchain) and [`../lakefile.toml`](../lakefile.toml), compile the 6 modules in dependency order with `LEAN_PATH` pointing to this directory:

```bash
DIR=lean4_modules/39_wave57_arxiv_2408_13346_ballantine_beck_merca
FLAGS="-D autoImplicit=false -D relaxedAutoImplicit=false -D pp.unicode.fun=true -D maxHeartbeats=400000"
for m in PartitionsE3Core PartitionsE3Pentagonal PartitionsE3Tables PartitionsE3Small PartitionsE3Tail PartitionsElementarySymmetric; do
  LEAN_PATH="$DIR:$(lake env printenv LEAN_PATH)" lake env lean --root="$DIR" $FLAGS -o "$DIR/$m.olean" "$DIR/$m.lean"
done
```

**Credit & Attribution:** Conjecture 1(ii): **Cristina Ballantine, George Beck, and Mircea Merca** (`arXiv:2408.13346`). Upstream Lean statement: **Arav Bhandari & The Formal Conjectures Authors** (`google-deepmind/formal-conjectures`, PR `#10016`). Prior/concurrent asymptotic Lean 4 (`n ≥ 100,000`) + external Python (`21 ≤ n ≤ 100,000`) hybrid proof: **`n1ghtr1der365`** (`n1ghtr1der365/partitions_e3`, Palomar `PALOMAR-2026-12-24-000294`, open PR `#11798`). First-ever 100% end-to-end machine-checked Lean `4.33.1` + Rust `nanoda_bin v0.4.33` dual-kernel proof for ALL `n ≥ 21`: **Stylianos Iordanis**, Ph.D. Candidate & Researcher, Laboratory for Maritime Transport (LMT), National Technical University of Athens (NTUA · `stjordanis@mail.ntua.gr`, ORCID `0000-0002-1217-5591`).
