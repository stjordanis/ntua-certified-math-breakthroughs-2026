"""
Wave-18 Hostile Referee #10B — Zero-Shared-Code Independent Verifier for WR-3:
C_30a (Stanley-Wilf limit of Av(1324)) Upper Bound < 40384/3125 = 12.922880.

Checks ONLY c30a_ub_cert.json from scratch (zero floats, zero asserts):
  - Strict JSON schema (no floats, no duplicate keys)
  - Brute-force calibration of our 2-line Block-Minkowski shuffle recurrence against exact
    enumeration of admissible shuffles for all |u|<=5, |w|<=3
  - Exact rational weighted-domino bound m_0 = 2 + x + 3*r0 + r0^2/y + x*y/r0 <= M ([Gu2026] Lem 5.3)
  - Exact 3-way Holder reduction at p=7: M^{12} * K^{14} < (40384/3125)^{13} < (64657/5000)^{13}
  - Strict positivity & contraction: G[s] > D_g, B_vec[s] > 0, U[s] > 0 for all N = 2^14 = 16,384 states
  - Exact zero-division integer verification of ALL 16,384 outer Collatz-Wielandt inequalities
  - Exact zero-division integer supersolution verification of ALL 126 * 16,384 * 2 = 4,128,768
    directed prefix transitions (B=6 Block-Minkowski)
  - Exact zero-division integer verification of ALL 32,768 inner 7th-power inequalities (j=0 and j=1)
"""

import itertools
import sys
from fractions import Fraction
from math import gcd
from pathlib import Path

from ref10b_iv import VerificationError, div_ceil, load_strict_json, require


def _lcm(a: int, b: int) -> int:
    return a // gcd(a, b) * b


def _calibrate_shuffle_recurrence() -> int:
    """
    Brute-force verify our exact 2-line Block-Minkowski recurrence for
      S(u, w) = sum_{m=0}^{|u|} c(u_{<=m}, w) * V_{c_k}(u_{>m})
    against direct enumeration of all admissible shuffles (no blue 1 followed by red 1)
    ending with the last letter of w, over all |u|<=5 and 1<=|w|<=3.
    """
    # Assign deterministic arbitrary integer weights V_0(u), V_1(u)
    def v_weight(u: tuple[int, ...], j: int) -> int:
        val = 3 + 2 * j
        for idx, b in enumerate(u):
            val = val * 7 + (b + 1) * (idx + 2)
        return val

    def count_shuffles_ending_red(u_pref: tuple[int, ...], w: tuple[int, ...]) -> int:
        # Count interleavings of u_pref (blue) and w (red) ending with w[-1] avoiding (blue 1, red 1)
        m, k = len(u_pref), len(w)
        # DP: dp[i][j][last_is_blue] for i in 0..m, j in 0..k
        dp0 = [[0] * (k + 1) for _ in range(m + 1)]  # last is red (or empty)
        dp1 = [[0] * (k + 1) for _ in range(m + 1)]  # last is blue
        dp0[0][0] = 1
        for i in range(m + 1):
            for j in range(k + 1):
                if i == 0 and j == 0:
                    continue
                if i > 0:
                    dp1[i][j] = dp0[i - 1][j] + dp1[i - 1][j]
                if j > 0:
                    ways = dp0[i][j - 1]
                    if i > 0:
                        # From blue u_pref[i-1] to red w[j-1]: forbidden iff u_pref[i-1]==1 and w[j-1]==1
                        if not (u_pref[i - 1] == 1 and w[j - 1] == 1):
                            ways += dp1[i][j - 1]
                    dp0[i][j] = ways
        return dp0[m][k]

    # Compute S(u, w) and S_blue(u, w) via our 2-line recurrence
    memo_S: dict[tuple[tuple[int, ...], tuple[int, ...]], int] = {}
    memo_Sb: dict[tuple[tuple[int, ...], tuple[int, ...]], int] = {}

    def rec_S(u: tuple[int, ...], w: tuple[int, ...]) -> int:
        key = (u, w)
        if key in memo_S:
            return memo_S[key]
        s_red = v_weight(u, w[0]) if len(w) == 1 else rec_S(u, w[1:])
        s_blue = rec_Sb(u, w)
        memo_S[key] = s_red + s_blue
        return memo_S[key]

    def rec_Sb(u: tuple[int, ...], w: tuple[int, ...]) -> int:
        key = (u, w)
        if key in memo_Sb:
            return memo_Sb[key]
        if len(u) == 0:
            memo_Sb[key] = 0
            return 0
        if u[0] == 0 or w[0] == 0:
            memo_Sb[key] = rec_S(u[1:], w)
        else:
            memo_Sb[key] = rec_Sb(u[1:], w)
        return memo_Sb[key]

    checked = 0
    for lu in range(6):
        for u in itertools.product((0, 1), repeat=lu):
            for lw in range(1, 4):
                for w in itertools.product((0, 1), repeat=lw):
                    brute = sum(
                        count_shuffles_ending_red(u[:m], w) * v_weight(u[m:], w[-1])
                        for m in range(lu + 1)
                    )
                    got = rec_S(u, w)
                    require(brute == got, f"Shuffle recurrence mismatch on u={u}, w={w}: {brute} != {got}")
                    checked += 1
    return checked


def verify_c30a_ub(cert_path: Path, run_calibration: bool = True) -> dict:
    data = load_strict_json(cert_path)
    require(isinstance(data, dict), "Top-level JSON must be object")
    require(data.get("constant_id") == "C_30a", "constant_id must be C_30a")
    require(data.get("bound_type") == "upper", "bound_type must be upper")

    p = data["p"]
    B_step = data["B"]
    L = data["L"]
    require(isinstance(p, int) and p >= 2, "p must be int >= 2")
    require(isinstance(B_step, int) and 1 <= B_step <= 8, "B must be int in 1..8")
    require(isinstance(L, int) and 1 <= L <= 16, "L must be int in 1..16")
    N = 1 << L

    def frac_pair(key: str) -> Fraction:
        arr = data[key]
        require(isinstance(arr, list) and len(arr) == 2, f"{key} must be [num, den]")
        require(all(isinstance(v, int) and not isinstance(v, bool) for v in arr), f"{key} must be ints")
        require(arr[1] > 0, f"{key} denominator must be > 0")
        return Fraction(arr[0], arr[1])

    x = frac_pair("x_frac")
    y = frac_pair("y_frac")
    r0 = frac_pair("r0_frac")
    M = frac_pair("M_frac")
    K = frac_pair("K_frac")
    target = frac_pair("target_bound_frac")
    require(x > 0 and y > 0 and r0 > 0 and M > 0 and K > 0 and target > 0, "Parameters must be > 0")

    D_g = data["D_g"]
    D_B = data["D_B"]
    D_U = data["D_U"]
    require(isinstance(D_g, int) and D_g > 0, "D_g must be positive int")
    require(isinstance(D_B, int) and D_B > 0, "D_B must be positive int")
    require(isinstance(D_U, int) and D_U > 0, "D_U must be positive int")

    G = data["G"]
    B_vec = data["B_vec"]
    U = data["U"]
    require(isinstance(G, list) and len(G) == N, f"len(G) != {N}")
    require(isinstance(B_vec, list) and len(B_vec) == N, f"len(B_vec) != {N}")
    require(isinstance(U, list) and len(U) == N, f"len(U) != {N}")

    for s in range(N):
        gs, bs, us = G[s], B_vec[s], U[s]
        require(isinstance(gs, int) and not isinstance(gs, bool) and gs > D_g,
                f"Contraction/positivity violation at state {s}: G[s]={gs} <= D_g={D_g}")
        require(isinstance(bs, int) and not isinstance(bs, bool) and bs > 0,
                f"Non-positive B_vec[{s}]={bs}")
        require(isinstance(us, int) and not isinstance(us, bool) and us > 0,
                f"Non-positive U[{s}]={us}")

    cal_count = _calibrate_shuffle_recurrence() if run_calibration else 0

    # 1. Exact rational domino bound ([Gu2026] Lemma 5.3 / Prop 4.2)
    m0 = Fraction(2, 1) + x + 3 * r0 + (r0 * r0) / y + (x * y) / r0
    require(m0 <= M, f"Weighted domino bound m0 > M")

    # 2. Exact 3-way Holder reduction: S_n <= D_n^{2(p-1)/(2p-1)} * T_n^{2/(2p-1)}
    #    => C_30a <= (M^{2(p-1)} * K^{2p})^{1/(2p-1)} < target
    holder_lhs = (M ** (2 * (p - 1))) * (K ** (2 * p))
    holder_rhs = target ** (2 * p - 1)
    require(holder_lhs < holder_rhs, "Holder inequality M^{2(p-1)} K^{2p} < target^{2p-1} FAILED")
    require(target < Fraction(64657, 5000), "Target bound does not strictly beat live [Kaw2026-30a] 64657/5000")

    # 3. Exact zero-division outer Collatz-Wielandt check (16,384 states)
    t_frac = x ** (-(p - 1))
    q_frac = y ** (-(p - 1))
    w0 = t_frac * q_frac
    w1 = t_frac
    Kp = K ** p
    Kp_n, Kp_d = Kp.numerator, Kp.denominator
    Dg_p = D_g ** p
    w0_n, w0_d = w0.numerator, w0.denominator
    w1_n, w1_d = w1.numerator, w1.denominator

    G_pow_p = [g ** p for g in G]
    mask = N - 1
    min_outer_slack_num = None
    min_outer_slack_den = 1
    for s in range(N):
        c0 = s & 1
        s0 = (s << 1) & mask
        s1 = ((s << 1) | 1) & mask
        wn, wd = (w0_n, w0_d) if c0 == 0 else (w1_n, w1_d)
        lhs = (G_pow_p[s0] * U[s0] * wd + wn * G_pow_p[s1] * U[s1]) * Kp_d
        rhs = Kp_n * Dg_p * U[s] * wd
        require(lhs <= rhs, f"Outer Collatz-Wielandt inequality FAILED at state {s}")
        # Track min relative slack = (rhs - lhs) / rhs
        diff = rhs - lhs
        if min_outer_slack_num is None or diff * min_outer_slack_den < min_outer_slack_num * rhs:
            min_outer_slack_num = diff
            min_outer_slack_den = rhs

    # 4. Exact zero-division integer supersolution for ALL 126 prefix words (1 <= |w| <= B_step)
    S = 10 ** 8  # Exact integer fixed-point scale (1e-8 resolution vs ~9e-4 slack)
    half = N >> 1
    s_next0 = [s >> 1 for s in range(N)]
    s_next1 = [(s >> 1) | half for s in range(N)]
    B_scaled = [div_ceil(B_vec[s] * S, D_B) for s in range(N)]
    ones_scaled = [S] * N

    M_hi: dict[tuple[int, int], list[int]] = {}
    prefix_transitions_verified = 0

    for length in range(1, B_step + 1):
        sub_mask = (1 << (length - 1)) - 1
        for w_int in range(1 << length):
            c1 = (w_int >> (length - 1)) & 1
            if length == 1:
                Mred = ones_scaled if c1 == 0 else B_scaled
            else:
                Mred = M_hi[(length - 1, w_int & sub_mask)]

            # Monotone in-place integer Gauss-Seidel from 0 until exact supersolution fixed point!
            mb = [0] * N
            converged = False
            for _it in range(250):
                changed = False
                if c1 == 0:
                    for s in range(N):
                        a = s_next0[s]
                        b_st = s_next1[s]
                        v0 = Mred[a] + mb[a]
                        v1 = Mred[b_st] + mb[b_st]
                        mx = v0 if v0 >= v1 else v1
                        nv = (D_g * mx + G[s] - 1) // G[s]
                        if nv > mb[s]:
                            mb[s] = nv
                            changed = True
                else:
                    for s in range(N):
                        a = s_next0[s]
                        b_st = s_next1[s]
                        if (s & 1) == 0:
                            v0 = Mred[a] + mb[a]
                            v1 = Mred[b_st] + mb[b_st]
                        else:
                            v0 = mb[a]
                            v1 = mb[b_st]
                        mx = v0 if v0 >= v1 else v1
                        nv = (D_g * mx + G[s] - 1) // G[s]
                        if nv > mb[s]:
                            mb[s] = nv
                            changed = True
                if not changed:
                    converged = True
                    break
            require(converged, f"Integer supersolution did not stabilize for length={length}, w={w_int}")

            # Independent ZERO-DIVISION verification pass over ALL 2*N directed transitions!
            M_cur = [Mred[s] + mb[s] for s in range(N)]
            if c1 == 0:
                for s in range(N):
                    lhs = G[s] * mb[s]
                    require(lhs >= D_g * M_cur[s_next0[s]], f"Prefix transition 0 failed at l={length}, w={w_int}, s={s}")
                    require(lhs >= D_g * M_cur[s_next1[s]], f"Prefix transition 1 failed at l={length}, w={w_int}, s={s}")
                    prefix_transitions_verified += 2
            else:
                for s in range(N):
                    lhs = G[s] * mb[s]
                    if (s & 1) == 0:
                        require(lhs >= D_g * M_cur[s_next0[s]], f"Prefix transition 0 failed at l={length}, w={w_int}, s={s}")
                        require(lhs >= D_g * M_cur[s_next1[s]], f"Prefix transition 1 failed at l={length}, w={w_int}, s={s}")
                    else:
                        require(lhs >= D_g * mb[s_next0[s]], f"Prefix blue transition 0 failed at l={length}, w={w_int}, s={s}")
                        require(lhs >= D_g * mb[s_next1[s]], f"Prefix blue transition 1 failed at l={length}, w={w_int}, s={s}")
                    prefix_transitions_verified += 2

            M_hi[(length, w_int)] = M_cur

    # 5. Exact zero-division inner 7th-power inequalities for ALL 2*N = 32,768 (state, j) pairs!
    def omega_j_frac(j: int, w_int: int, length: int) -> Fraction:
        prev = j
        prod = Fraction(1, 1)
        for shift in range(length - 1, -1, -1):
            bit = (w_int >> shift) & 1
            if bit == 1:
                prod *= (w0 if prev == 0 else w1)
            prev = bit
        return prod

    n_words = 1 << B_step
    w_j0_fracs = []
    w_j1_fracs = []
    common_den = 1
    for w_int in range(n_words):
        cB = w_int & 1
        f0 = omega_j_frac(0, w_int, B_step)
        if cB == 1:
            f0 = f0 / q_frac
        f1 = omega_j_frac(1, w_int, B_step)
        if cB == 0:
            f1 = f1 * q_frac
        w_j0_fracs.append(f0)
        w_j1_fracs.append(f1)
        common_den = _lcm(common_den, f0.denominator)
        common_den = _lcm(common_den, f1.denominator)

    w0_ints = [f.numerator * (common_den // f.denominator) for f in w_j0_fracs]
    w1_ints = [f.numerator * (common_den // f.denominator) for f in w_j1_fracs]
    KpB = K ** (p * B_step)
    KpB_n, KpB_d = KpB.numerator, KpB.denominator
    S_p = S ** p
    DB_p = D_B ** p
    rhs0_const = KpB_n * common_den * S_p
    rhs1_scale = KpB_n * common_den * S_p

    M_final = [M_hi[(B_step, w_int)] for w_int in range(n_words)]
    min_A_slack_num = None
    min_A_slack_den = 1
    min_B_slack_num = None
    min_B_slack_den = 1

    for s in range(N):
        tot0 = 0
        tot1 = 0
        for w_int in range(n_words):
            mp = M_final[w_int][s] ** p
            tot0 += w0_ints[w_int] * mp
            tot1 += w1_ints[w_int] * mp
        lhs0 = tot0 * KpB_d
        require(lhs0 <= rhs0_const, f"Inner 7th-power inequality j=0 (A) FAILED at state {s}")
        d0 = rhs0_const - lhs0
        if min_A_slack_num is None or d0 * min_A_slack_den < min_A_slack_num * rhs0_const:
            min_A_slack_num = d0
            min_A_slack_den = rhs0_const

        lhs1 = tot1 * KpB_d * DB_p
        rhs1 = rhs1_scale * (B_vec[s] ** p)
        require(lhs1 <= rhs1, f"Inner 7th-power inequality j=1 (B) FAILED at state {s}")
        d1 = rhs1 - lhs1
        if min_B_slack_num is None or d1 * min_B_slack_den < min_B_slack_num * rhs1:
            min_B_slack_num = d1
            min_B_slack_den = rhs1

    return {
        "wr": "C_30a_UB",
        "status": "PASS",
        "p": p,
        "B": B_step,
        "L": L,
        "N": N,
        "target_bound": str(target),
        "shuffle_calibrations_passed": cal_count,
        "prefix_directed_transitions_verified": prefix_transitions_verified,
        "inner_inequalities_verified": 2 * N,
        "outer_inequalities_verified": N,
        "min_slack_A_ppm": int((min_A_slack_num * 1000000) // min_A_slack_den),
        "min_slack_B_ppm": int((min_B_slack_num * 1000000) // min_B_slack_den),
        "min_slack_outer_ppm": int((min_outer_slack_num * 1000000) // min_outer_slack_den),
    }


if __name__ == "__main__":
    default_cert = (
        Path(__file__).resolve().parent.parent / "teorth_breaker_j" / "c30a_ub" / "c30a_ub_cert.json"
    )
    target = Path(sys.argv[1]) if len(sys.argv) > 1 else default_cert
    print(verify_c30a_ub(target))
