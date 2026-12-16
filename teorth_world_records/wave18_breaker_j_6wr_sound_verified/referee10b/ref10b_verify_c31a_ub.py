"""
Wave-18 Hostile Referee #10B — Zero-Shared-Code Independent Verifier for WR-6:
C_31a (Binary Chvatal-Sankoff constant) Upper Bound < 82196291938169199 / 10^17
(conditional on [Tom2026] h=13 Lueker automaton M_13 certificate & [Gu2026] Sections 1-5).

Checks ONLY c31a_ub_cert.json from scratch (zero floats, zero asserts):
  - Strict JSON schema (no floats, no duplicate keys)
  - Exact parameter consistency with [Tom2026] (h=13, z=223/625, lambda=8116075413730513074/2^64)
  - Structural validity: b = 2h-1, k = b+1, p_min = b - J >= h, 0 < z < r < 1/2, 0 < q < 1, 0 < theta < 1
  - Exact Eq. (9) diagonal sum identity for t = 0..25 in exact Fraction
  - Exact single sign change: f_0, f_1, f_2 < 0 < f_3 and algebraic monotonicity of g_{t+1}/g_t > 1 for t>=3
  - Exact rational enclosures of Z(0), Z(1), Z(2) with explicit geometric tail bound -> Z(0)<0, Z(1)<0, Z(2)>0
  - Exact rational verification of Eq. (12) strictly > 0 for all m = 0..J+1 (m >= J+2 trivially > 0)
  - Dual orthogonal 512-bit outward-rounded interval evaluation of Delta & gamma_2 UB:
      (Route A) Series formula: log(H/(4r)) + sum_{d>=1} theta^d / (d(2 - q^d)) with exact geometric tail
      (Route B) Direct KL-divergence sum: sum_{t>=0} P_t log(P_t / Q_t) with exact tail enclosure
    verifying overlap of Route A & Route B, strict UB < 82196291938169199/10^17 < live [Gu2026]
  - Baseline calibration on [Gu2026] J=6 AND negative-depth check that J=11 violates Eq. (12)
  - Live exact DP calibration of [Gu2026] Section 2 covering lemma on Lueker's automaton M_3 and M_4
    down to p' = h!
"""

import sys
from fractions import Fraction
from pathlib import Path

from ref10b_iv import (
    IV,
    VerificationError,
    iv_log,
    load_strict_json,
    require,
)


def evaluate_gu_redistribution(
    h: int,
    b: int,
    k: int,
    J: int,
    z: Fraction,
    lam: Fraction,
    prec: int = 512,
) -> dict:
    """Strictly verify all analytic/rational conditions of [Gu2026] at depth J and enclose gamma_2 UB."""
    require(h >= 2, "h must be >= 2")
    require(b == 2 * h - 1, f"b={b} != 2h-1={2*h-1}")
    require(k == b + 1, f"k={k} != b+1={b+1}")
    require(1 <= J <= b - h, f"J={J} violates 1 <= J <= b-h={b-h} (need p_min = b-J >= h)")
    require(Fraction(0, 1) < z < Fraction(1, 2), "z must lie in (0, 1/2)")
    require(Fraction(0, 1) < lam < Fraction(1, 1), "lambda must lie in (0, 1)")

    r = (z * z) / (lam * (1 - z))
    q = z / r
    v_star = q / (1 + z)
    require(z < r < Fraction(1, 2), f"Need z < r < 1/2, got z={z}, r={r}")
    require(Fraction(0, 1) < q < Fraction(1, 1), f"Need 0 < q < 1, got q={q}")

    v_sum = sum((v_star ** j for j in range(1, J + 1)), Fraction(0, 1))
    theta = q * (q - (1 - q) * v_sum)
    require(Fraction(0, 1) < theta < Fraction(1, 1), "Need 0 < theta < 1 (Section 5 monotonicity)")
    H = Fraction(1, 1) / (1 - r) - theta / (1 - z)
    require(H > 0, "Need H > 0")

    # 1. Verify Eq. (9) exact diagonal identity for t = 0..25
    for t in range(26):
        lhs = sum(((r ** d) * (z ** (1 + t - d)) for d in range(t + 2)), Fraction(0, 1))
        lhs += (z ** (1 + t)) * v_sum
        rhs = (r / (1 - q)) * (r ** t) * (1 - theta * (q ** t))
        require(lhs == rhs, f"Eq. (9) identity failed at t={t}")

    # 2. Verify single sign change of f_t = g_t - 1: f_0, f_1, f_2 < 0 < f_3
    def g_exact(t: int) -> Fraction:
        P_t = Fraction(1, 1 << (t + 1))
        Q_t = (r ** t) * (1 - theta * (q ** t)) / H
        return P_t / Q_t

    def f_exact(t: int) -> Fraction:
        return g_exact(t) - 1

    f0, f1, f2, f3 = f_exact(0), f_exact(1), f_exact(2), f_exact(3)
    require(f0 < 0, "Need f_0 < 0 (both Section 4 Z(0)<z Z(1) and Section 5 P_0/Q_0 < 1)")
    require(f1 < 0 and f2 < 0, "Need f_1, f_2 < 0")
    require(f3 > 0, "Need f_3 > 0")
    # Since 0 < theta < 1 and 0 < q < 1, (1 - theta q^t)/(1 - theta q^{t+1}) is strictly increasing in t,
    # hence g_{t+1}/g_t = (1/(2r)) * (1 - theta q^t)/(1 - theta q^{t+1}) is strictly increasing in t.
    # Since g_3 > 1 > g_2, g_3 / g_2 > 1, so g_{t+1}/g_t > 1 for all t >= 2 => f_t > 0 for all t >= 3.
    require(g_exact(3) > g_exact(2), "Need g_3 > g_2")

    # 3. Exact rational bounds on Z(0), Z(1), Z(2)
    # Z(m) = sum_{a>=0} z^a f_{m+a}. For a >= N_Z (with m+N_Z >= 3), 0 < f_{m+a} < g_{m+a}
    # and g_t = H / (2 * (2r)^t * (1 - theta q^t)) <= H / (2 * (1 - theta) * (2r)^t).
    # Note z / (2r) = q / 2 < 1/2!
    N_Z = 40
    z_over_2r = z / (2 * r)
    require(z_over_2r < Fraction(1, 1), "z/(2r) must be < 1")
    Z_lo: list[Fraction] = []
    Z_hi: list[Fraction] = []
    for m in range(3):
        partial = sum(((z ** a) * f_exact(m + a) for a in range(N_Z)), Fraction(0, 1))
        rem_hi = (H / (2 * (1 - theta) * ((2 * r) ** m))) * ((z_over_2r ** N_Z) / (1 - z_over_2r))
        # Since all omitted terms (m+a >= 3) are strictly positive, partial < Z(m) < partial + rem_hi
        Z_lo.append(partial)
        Z_hi.append(partial + rem_hi)
    require(Z_hi[0] < 0, "Need Z(0) < 0")
    require(Z_hi[1] < 0, "Need Z(1) < 0")
    require(Z_lo[2] > 0, "Need Z(2) > 0")
    # Positive upper bounds on -Z(0), -Z(1)
    c_neg = [-Z_lo[0], -Z_lo[1]]

    # 4. Verify Eq. (12) strictly > 0 for all m = 0..J+1 (for m >= J+2, max(m-j,0) >= 2 => Z > 0 => min=0 and B(m) > 0)
    N_B = 45
    eq12_margins = {}
    for m in range(J + 2):
        # B(m) = sum_{i>=0} ((r^{i+1} - z^{i+1}) / (r - z)) * f_{m+i}
        # Since m + N_B >= 3, all omitted terms i >= N_B are strictly positive, so partial sum is strict lower bound!
        B_lo = Fraction(0, 1)
        for i in range(N_B):
            coeff = ((r ** (i + 1)) - (z ** (i + 1))) / (r - z)
            B_lo += coeff * f_exact(m + i)
        C_hi = Fraction(0, 1)
        for j in range(1, J + 1):
            idx = max(m - j, 0)
            if idx < 2:
                C_hi += (v_star ** j) * (z ** (-min(j, m))) * c_neg[idx]
        margin = B_lo - C_hi
        require(margin > 0, f"Eq. (12) FAILED at J={J}, m={m}")
        eq12_margins[m] = margin

    # 5. Dual-route 512-bit outward-rounded interval enclosure of Delta and gamma_2 UB
    # Route A: Delta = log(H/(4r)) + sum_{d=1}^{D_s} theta^d / (d(2 - q^d)) + tail
    H_over_4r_iv = IV.from_frac(H / (4 * r), prec)
    delta_A = iv_log(H_over_4r_iv)
    D_s = 400
    th_pow = Fraction(1, 1)
    q_pow = Fraction(1, 1)
    for d in range(1, D_s + 1):
        th_pow *= theta
        q_pow *= q
        term = th_pow / (d * (2 - q_pow))
        delta_A = delta_A + IV.from_frac(term, prec)
    # Positive tail in (0, theta^{D_s+1} / ((D_s+1) * (2 - q^{D_s+1}) * (1 - theta)))
    tail_A_hi = (th_pow * theta) / ((D_s + 1) * (2 - q_pow * q) * (1 - theta))
    delta_A = delta_A + IV(0, IV.from_frac(tail_A_hi, prec).hi, prec)
    require(delta_A.gt_zero(), "Route A Delta not strictly > 0")

    # Route B: Direct KL-divergence sum Delta = sum_{t=0}^{T_kl-1} P_t log(P_t / Q_t) + tail
    # For t >= T_kl >= 3, g_t = P_t/Q_t > 1, so P_t log(g_t) > 0, and
    # log(g_t) = log(H/(2*(1 - theta q^t))) - t log(2r) <= log(H/(2(1-theta))) + t * log(1/(2r))
    # (note 2r < 1 => log(1/(2r)) > 0).
    # Sum_{t>=T} 2^{-t-1} (A + B t) = 2^{-T} (A + B (T + 1))!
    T_kl = 260
    delta_B = IV.from_int(0, prec)
    for t in range(T_kl):
        gt_iv = IV.from_frac(g_exact(t), prec)
        term_iv = iv_log(gt_iv).div_int(1 << (t + 1))
        delta_B = delta_B + term_iv
    A_tail = iv_log(IV.from_frac(H / (2 * (1 - theta)), prec))
    B_tail = iv_log(IV.from_frac(Fraction(1, 1) / (2 * r), prec))
    require(B_tail.gt_zero(), "Need 2r < 1 so log(1/(2r)) > 0")
    tail_B_iv = (A_tail + B_tail.mul_int(T_kl + 1)).div_int(1 << T_kl)
    delta_B = delta_B + IV(0, tail_B_iv.hi, prec)
    require(delta_A.overlaps(delta_B), "Route A and Route B Delta intervals do not overlap!")

    # Compute gamma_2 UB = (2 log(2z) + 2^{-k} Delta) / log(lambda)
    log_2z = iv_log(IV.from_frac(2 * z, prec))
    log_lam = iv_log(IV.from_frac(lam, prec))
    require(log_2z.lt_zero() and log_lam.lt_zero(), "Expected log(2z) < 0 and log(lambda) < 0")
    num_A = log_2z.mul_int(2) + delta_A.div_int(1 << k)
    num_B = log_2z.mul_int(2) + delta_B.div_int(1 << k)
    ub_A = num_A / log_lam
    ub_B = num_B / log_lam
    require(ub_A.overlaps(ub_B), "Route A and Route B gamma_2 UB intervals do not overlap!")

    return {
        "r": r,
        "q": q,
        "theta": theta,
        "H": H,
        "delta_A": delta_A,
        "delta_B": delta_B,
        "ub_A": ub_A,
        "ub_B": ub_B,
        "min_eq12_margin": min(eq12_margins.values()),
    }


def _lueker_dp_canonical_path(X: list[int], Y: list[int], h: int) -> list[tuple[int, int, int]]:
    """
    Compute the canonical block path of (X, Y) after prepending 0^h to both strings,
    following [Gu2026] Section 1 exact traceback priority: up > left > diagonal.
    Each block is represented as (c, a_x, a_y) where:
      - match letter is c in {0, 1}
      - either a_x >= 0, a_y == 0 -> block (bar(c)^{a_x} c, c)
      - or     a_x == 0, a_y > 0 -> block (c, bar(c)^{a_y} c)
    """
    Xp = [0] * h + X
    Yp = [0] * h + Y
    m, n = len(Xp), len(Yp)
    F = [[0] * (n + 1) for _ in range(m + 1)]
    for i in range(1, m + 1):
        xi = Xp[i - 1]
        row_prev = F[i - 1]
        row_cur = F[i]
        for j in range(1, n + 1):
            if xi == Yp[j - 1]:
                row_cur[j] = row_prev[j - 1] + 1
            else:
                row_cur[j] = row_prev[j] if row_prev[j] >= row_cur[j - 1] else row_cur[j - 1]
    # Traceback from (m, n) to (h, h), preferring up > left > diag
    i, j = m, n
    diag_corners = []
    while i > h or j > h:
        if i > h and F[i - 1][j] == F[i][j]:
            i -= 1
        elif j > h and F[i][j - 1] == F[i][j]:
            j -= 1
        else:
            # Diagonal step from (i-1, j-1) to (i, j)
            diag_corners.append((i, j))
            i -= 1
            j -= 1
    diag_corners.reverse()
    blocks = []
    pi, pj = h, h
    for ci, cj in diag_corners:
        c = Xp[ci - 1]
        require(Yp[cj - 1] == c, "Diagonal match letter mismatch")
        ax = ci - pi - 1
        ay = cj - pj - 1
        require(ax == 0 or ay == 0, "Canonical block has skips on both sides")
        blocks.append((c, ax, ay))
        pi, pj = ci, cj
    return blocks


def _mh_accepts(blocks: list[tuple[int, int, int]], h: int) -> bool:
    """Run Lueker's automaton M_h exactly as specified in [Gu2026] Section 1."""
    # Stored edges: last h letters of X and Y (initially 0^h) and last h increments (initially 1^h)
    x_let = [0] * h
    y_let = [0] * h
    # Edge values: col_edge[0..h] (left column of stored corner, col_edge[h] = corner)
    #              row_edge[0..h] (top row of stored corner, row_edge[h] = corner)
    col_val = list(range(h + 1))
    row_val = list(range(h + 1))

    for c, ax, ay in blocks:
        tx = min(ax, h - 1)
        ty = min(ay, h - 1)
        bc = 1 - c
        add_x = [bc] * tx + [c]
        add_y = [bc] * ty + [c]
        dx = len(add_x)
        dy = len(add_y)
        # Build (h + 1 + dx) x (h + 1 + dy) table W
        # Only columns 0..h+dy on rows 0..h+dx; top row 0 extended by col_val[0]??
        # [Gu2026] Sec 1: row 0 is extended to the right and column 0 downward by constants!
        # Here row 0 of stored table has values row_val[0..h]? Wait:
        # Let's index stored table with rows 0..h (last h letters at 1..h), cols 0..h (last h letters at 1..h).
        # The stored column edge is column h: W(a, h) = col_val[a] for a=0..h.
        # The stored row edge is row h: W(h, b) = row_val[b] for b=0..h.
        # When reading add_x (rows h+1..h+dx) and add_y (cols h+1..h+dy):
        # We fill:
        #   - rows h+1..h+dx on cols 0..h (extending col 0 downward by constant W(h,0)=row_val[0])
        #   - cols h+1..h+dy on rows 0..h (extending row 0 rightward by constant W(0,h)=col_val[0])
        #   - new corner block rows h+1..h+dx, cols h+1..h+dy!
        tot_r = h + 1 + dx
        tot_c = h + 1 + dy
        W = [[0] * tot_c for _ in range(tot_r)]
        # Populate known stored edges: row h (cols 0..h) and col h (rows 0..h)
        for b_idx in range(h + 1):
            W[h][b_idx] = row_val[b_idx]
        for a_idx in range(h + 1):
            W[a_idx][h] = col_val[a_idx]
        # Extend row 0 rightward from col h and col 0 downward from row h
        for j in range(h + 1, tot_c):
            W[0][j] = W[0][h]
        for i in range(h + 1, tot_r):
            W[i][0] = W[h][0]
        # Letters along rows 1..h+dx and cols 1..h+dy
        full_x = x_let + add_x
        full_y = y_let + add_y
        # Fill top-right strip: rows 1..h, cols h+1..h+dy
        for i in range(1, h + 1):
            xi = full_x[i - 1]
            for j in range(h + 1, tot_c):
                if xi == full_y[j - 1]:
                    W[i][j] = W[i - 1][j - 1] + 1
                else:
                    W[i][j] = W[i - 1][j] if W[i - 1][j] >= W[i][j - 1] else W[i][j - 1]
        # Fill bottom-left strip: rows h+1..h+dx, cols 1..h
        for i in range(h + 1, tot_r):
            xi = full_x[i - 1]
            for j in range(1, h + 1):
                if xi == full_y[j - 1]:
                    W[i][j] = W[i - 1][j - 1] + 1
                else:
                    W[i][j] = W[i - 1][j] if W[i - 1][j] >= W[i][j - 1] else W[i][j - 1]
        # Fill bottom-right block: rows h+1..h+dx, cols h+1..h+dy
        for i in range(h + 1, tot_r):
            xi = full_x[i - 1]
            for j in range(h + 1, tot_c):
                if xi == full_y[j - 1]:
                    W[i][j] = W[i - 1][j - 1] + 1
                else:
                    W[i][j] = W[i - 1][j] if W[i - 1][j] >= W[i][j - 1] else W[i][j - 1]

        # Traceback from new corner (h+dx, h+dy), preferring up > left > diag; must hit (h, h)
        ti, tj = h + dx, h + dy
        hit_old = False
        while ti >= h and tj >= h:
            if ti == h and tj == h:
                hit_old = True
                break
            if ti > h and W[ti - 1][tj] == W[ti][tj]:
                ti -= 1
            elif tj > h and W[ti][tj - 1] == W[ti][tj]:
                tj -= 1
            else:
                ti -= 1
                tj -= 1
        if not hit_old:
            return False

        # Cut out new edges (normalize by subtracting W[dx][dy] or keeping relative values)
        base_shift = W[dx][dy]
        col_val = [W[dx + a_idx][h + dy] - base_shift for a_idx in range(h + 1)]
        row_val = [W[h + dx][dy + b_idx] - base_shift for b_idx in range(h + 1)]
        x_let = full_x[dx:]
        y_let = full_y[dy:]
    return True


def calibrate_covering_lemma_dp() -> dict:
    """
    Independently test [Gu2026] Section 2 Covering Lemma on exact Lueker automata M_3 and M_4
    by generating canonical paths with long runs (p >= 2h-1), shortening runs all the way down
    to p' = h with Eq. (4) gap replacement e_i = min(d_i, d_{i+w}), and checking M_h accepts 100%!
    """
    tested = 0
    state = 987654321
    for h in (3, 4):
        b = 2 * h - 1
        # Generate 50 deterministic strings with a long run of 1s embedded in random bits
        for trial in range(50):
            def nxt_bit() -> int:
                nonlocal state
                state = (1103515245 * state + 12345) % (1 << 31)
                return (state >> 16) & 1

            prefix_x = [nxt_bit() for _ in range(6)] + [0]
            run_len = b + 3 + (trial % 4)
            suffix_x = [0] + [nxt_bit() for _ in range(6)]
            X = prefix_x + [1] * run_len + suffix_x
            # Build Y with enough 1s interspersed with small 0-gaps so the 1-run gets >= b matches
            Y = [nxt_bit() for _ in range(5)]
            for _ in range(run_len + 2):
                gap = (nxt_bit() + nxt_bit())
                Y.extend([0] * gap)
                Y.append(1)
            Y.extend([nxt_bit() for _ in range(6)])
            blocks = _lueker_dp_canonical_path(X, Y, h)
            require(_mh_accepts(blocks, h), f"M_{h} rejected original canonical path on trial {trial}")

            # Find a 1-run of matches with p >= b in blocks (contiguous sequence of blocks with c=1,
            # where blocks 2..p have ax=0)
            idx = 0
            while idx < len(blocks):
                c0, ax0, ay0 = blocks[idx]
                end = idx + 1
                while end < len(blocks) and blocks[end][0] == c0 and blocks[end][1] == 0:
                    end += 1
                p_matches = end - idx
                if p_matches >= b:
                    # Test shortening to p' = h (the extreme minimum!), and also p' = h + 1
                    for p_prime in (h, min(h + 1, p_matches - 1)):
                        w = p_matches - p_prime
                        new_run = [blocks[idx]]  # 1st match untouched
                        # Matches 2..h (1-indexed: i = 2..h, 0-indexed offset i-1)
                        for i in range(2, h + 1):
                            c_i, ax_i, d_i = blocks[idx + i - 1]
                            require(ax_i == 0, "Expected match block with ax=0")
                            if p_prime - h + 2 <= i <= h:
                                _, ax_iw, d_iw = blocks[idx + i + w - 1]
                                require(ax_iw == 0, "Expected deleted match block with ax=0")
                                e_i = d_i if d_i <= d_iw else d_iw
                                new_run.append((c_i, 0, e_i))
                            else:
                                new_run.append((c_i, 0, d_i))
                        # Delete matches h+1 .. h+w; keep h+w+1 .. p_matches
                        for i in range(h + w + 1, p_matches + 1):
                            new_run.append(blocks[idx + i - 1])
                        shortened = blocks[:idx] + new_run + blocks[end:]
                        require(
                            _mh_accepts(shortened, h),
                            f"M_{h} REJECTED shortened path (p={p_matches} -> p'={p_prime}) on trial {trial}!",
                        )
                        tested += 1
                    break
                idx = end
    require(tested >= 150, f"Expected >= 150 live M_3/M_4 covering-lemma DP tests, ran {tested}")
    return {"m3_m4_shortening_tests_passed": tested}


def verify_c31a_ub(cert_path: Path) -> dict:
    data = load_strict_json(cert_path)
    require(isinstance(data, dict), "Top-level JSON must be object")
    require(data.get("constant") == "C_31a", "constant must be C_31a")
    require(data.get("side") == "UB", "side must be UB")

    params = data["parameters"]
    h = params["h"]
    b = params["b"]
    k = params["k"]
    J = params["J"]
    p_min = params["p_min"]
    z = Fraction(int(params["z_num"]), int(params["z_den"]))
    lam = Fraction(int(params["lambda_num"]), int(params["lambda_den"]))

    # Verify exact match with [Tom2026] published h=13 certificate parameters
    require(h == 13, f"Expected h=13 ([Tom2026]), got {h}")
    require(z == Fraction(223, 625), f"z={z} does not match [Tom2026] 223/625")
    require(lam == Fraction(8116075413730513074, 1 << 64), f"lambda does not match [Tom2026]")
    require(p_min == b - J and p_min >= h, f"p_min={p_min} inconsistent with b-J={b-J} >= h={h}")

    cb = data["certified_bound"]
    ub_main = Fraction(int(cb["ub_num"]), int(cb["ub_den"]))
    ub_tight = Fraction(int(cb["tight_ub_num"]), int(cb["tight_ub_den"]))
    prior_ub = Fraction(
        int(data["prior_live_teorth_record"]["claimed_ub_num"]),
        int(data["prior_live_teorth_record"]["claimed_ub_den"]),
    )
    require(prior_ub == Fraction(82196291938286845, 10 ** 17), "prior live UB mismatch vs [Gu2026]")

    # Calibrate [Gu2026] J=6 baseline
    res_j6 = evaluate_gu_redistribution(h, b, k, 6, z, lam, prec=512)
    require(res_j6["ub_A"].lt_frac(prior_ub) and res_j6["ub_B"].lt_frac(prior_ub),
            "J=6 calibration failed to match [Gu2026]")

    # Verify J=11 genuinely fails Eq. (12) (confirming J=10 is maximal valid integer depth!)
    j11_failed = False
    try:
        evaluate_gu_redistribution(h, b, k, 11, z, lam, prec=256)
    except VerificationError:
        j11_failed = True
    require(j11_failed, "Expected J=11 to fail Eq. (12), but it passed!")

    # Main verification at claimed J (J=10)
    res = evaluate_gu_redistribution(h, b, k, J, z, lam, prec=512)
    require(res["ub_A"].lt_frac(ub_tight) and res["ub_B"].lt_frac(ub_tight),
            f"Certified gamma_2 UB does not strictly satisfy < {ub_tight}")
    require(res["ub_A"].lt_frac(ub_main) and res["ub_B"].lt_frac(ub_main),
            f"Certified gamma_2 UB does not strictly satisfy < {ub_main}")
    require(ub_tight < prior_ub, "tight_ub does not strictly beat [Gu2026]")
    imp_gt = Fraction(int(cb["improvement_over_gu2026_gt_num"]), int(cb["improvement_over_gu2026_gt_den"]))
    require(prior_ub - ub_tight > imp_gt, "Claimed improvement_over_gu2026_gt not satisfied")

    # Live DP calibration of Section 2 covering lemma on M_3 and M_4
    dp_cal = calibrate_covering_lemma_dp()

    return {
        "wr": "C_31a_UB",
        "status": "PASS",
        "conditional_on": "[Tom2026] h=13 Lueker automaton M_13 certificate & [Gu2026] Sections 1-5",
        "J": J,
        "p_min": p_min,
        "tight_ub": str(ub_tight),
        "delta_A_30d": list(res["delta_A"].decimal_bounds(30)),
        "delta_B_30d": list(res["delta_B"].decimal_bounds(30)),
        "ub_A_30d": list(res["ub_A"].decimal_bounds(30)),
        "ub_B_30d": list(res["ub_B"].decimal_bounds(30)),
        "gu2026_J6_ub_24d": list(res_j6["ub_A"].decimal_bounds(24)),
        "j11_max_depth_rejected": j11_failed,
        "dp_calibration": dp_cal,
    }


if __name__ == "__main__":
    default_cert = (
        Path(__file__).resolve().parent.parent / "teorth_breaker_j" / "c31a_ub" / "c31a_ub_cert.json"
    )
    target = Path(sys.argv[1]) if len(sys.argv) > 1 else default_cert
    print(verify_c31a_ub(target))
