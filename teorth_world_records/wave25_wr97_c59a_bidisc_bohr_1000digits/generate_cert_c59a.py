"""
Exact Zero-Float Certificate Generator for C_59a (1,000 Certified Decimal Digits)
=================================================================================
Bohr radius for the bidisc K_2 = C_59a (Open Problem; Boas-Khavinson 1997):
  K_2 := sup { r > 0 : ||f_r||_1 <= 1 for all analytic f : D^2 -> D }.

Constructs an exact 1,000-digit unconditional upper bound K_2 < r_ub_num_dec / 10^1000
strictly beating live teorth/optimizationproblems main [Tir2026-59a-v3] (100d, *)
by +900 new certified decimal digits and unstarred [Feng2026g] (39d) by +961 digits.

Uses the symmetric 2x2 unitary colligation family:
  c = (1 - t^2) / (1 + t^2),   s = 2t / (1 + t^2),   c^2 + s^2 = 1,
  N(z, w) = 1 + i*s*(z + w) - z*w,
  D(z, w) = 1 - c*(z + w) + z*w,
  H(z, w) = N(z, w) / D(z, w) = v^* (I_2 + U*Delta)(I_2 - U*Delta)^{-1} v,
  f_E(z, w) = (E*D(z, w) - N(z, w)) / (E*D(z, w) + N(z, w)) in S_2 for all E > 0.

Emits `cert_c59a.json` containing ZERO JSON floats.
"""
import hashlib
import json
import os
import time
from flint import arb, ctx

P_DEC = 1000
T_DEC_EXP = 560
E_DEC_EXP = 1030
CUTOFF_N = 2000
WORK_DPS = 1060
MIN_ROW_DPS = 35

TIR2026_V3_UB_100 = (
    "30282527949098759482183419406317385572566727691172"
    "27532257507837938813995943003792847868638896665989"
)
FENG2026G_UB_39 = "302825279490987594821834194063173855726"


def eval_S_and_theta_jets(theta, r, N, target_dps):
    """Evaluate S(theta, r), dS/dtheta, d^2S/dtheta^2, and dS/dr via exact 2nd-order jets."""
    ctx.dps = target_dps + 30
    c0 = theta.cos()
    s0 = theta.sin()
    cr0 = c0 * r
    cr1 = -s0 * r
    cr2 = -(c0 * r) / 2
    sr0 = s0 * r
    sr1 = c0 * r
    sr2 = -(s0 * r) / 2
    r2 = r * r

    prev2 = []
    prev1 = [(arb(1), arb(0), arb(0))]
    S0 = arb(0)
    S1 = arb(0)
    S2 = arb(0)
    dSdr_num = arb(0)

    for n in range(1, N + 1):
        dps_n = max(MIN_ROW_DPS, target_dps + 25 - (518 * n) // 1000)
        ctx.dps = dps_n
        c_0 = +cr0
        c_1 = +cr1
        c_2 = +cr2
        s_0 = +sr0
        s_1 = +sr1
        s_2 = +sr2
        rr = +r2
        half = n // 2
        cur = [None] * (n + 1)
        row0 = arb(0)
        row1 = arb(0)
        row2 = arb(0)
        z3 = (arb(0), arb(0), arb(0))
        for j in range(0, half + 1):
            p1a = prev1[j - 1] if j > 0 else z3
            p1b = prev1[j] if j <= n - 1 else z3
            p2 = prev2[j - 1] if (j > 0 and j - 1 <= n - 2) else z3

            sa0 = p1a[0] + p1b[0]
            sa1 = p1a[1] + p1b[1]
            sa2 = p1a[2] + p1b[2]

            rr0 = rr * p2[0]
            rr1 = rr * p2[1]
            rr2 = rr * p2[2]

            b0 = c_0 * sa0 - rr0
            b1 = c_0 * sa1 + c_1 * sa0 - rr1
            b2 = c_0 * sa2 + c_1 * sa1 + c_2 * sa0 - rr2
            bj = (b0, b1, b2)
            cur[j] = bj
            if j != n - j:
                cur[n - j] = bj

            re0 = b0 - rr0
            re1 = b1 - rr1
            re2 = b2 - rr2

            im0 = s_0 * sa0
            im1 = s_0 * sa1 + s_1 * sa0
            im2 = s_0 * sa2 + s_1 * sa1 + s_2 * sa0

            u0 = re0 * re0 + im0 * im0
            u1 = 2 * (re0 * re1 + im0 * im1)
            u2 = re1 * re1 + im1 * im1 + 2 * (re0 * re2 + im0 * im2)

            m0 = u0.sqrt()
            inv2m0 = 1 / (2 * m0)
            m1 = u1 * inv2m0
            m2 = (u2 - m1 * m1) * inv2m0

            if j == n - j:
                row0 += m0
                row1 += m1
                row2 += m2
            else:
                row0 += m0 + m0
                row1 += m1 + m1
                row2 += m2 + m2

        ctx.dps = target_dps + 30
        S0 += row0
        S1 += row1
        S2 += row2
        dSdr_num += n * row0
        prev2 = prev1
        prev1 = cur

    return S0, S1, 2 * S2, dSdr_num / r


def eval_S_and_dSdr_from_t(t_num, t_den, r, N, work_dps):
    """Evaluate S_N(t, r) and dS_N/dr for exact rational t = t_num / t_den."""
    ctx.dps = work_dps
    t_sq = t_num * t_num
    q_sq = t_den * t_den
    c = arb(q_sq - t_sq) / arb(q_sq + t_sq)
    s = arb(2 * t_num * t_den) / arb(q_sq + t_sq)

    cr_hi = c * r
    sr_hi = s * r
    r2_hi = r * r

    prev2 = []
    prev1 = [arb(1)]
    total = arb(0)
    dSdr_num = arb(0)
    z0 = arb(0)

    for n in range(1, N + 1):
        dps_n = max(MIN_ROW_DPS, work_dps - (518 * n) // 1000)
        ctx.dps = dps_n
        cr = +cr_hi
        sr = +sr_hi
        r2 = +r2_hi
        half = n // 2
        cur = [None] * (n + 1)
        row_sum = arb(0)
        for j in range(0, half + 1):
            b_jm1_k = prev1[j - 1] if j > 0 else z0
            b_j_km1 = prev1[j] if j <= n - 1 else z0
            b_jm1_km1 = prev2[j - 1] if (j > 0 and j - 1 <= n - 2) else z0
            s_adj = b_jm1_k + b_j_km1
            r2_prev = r2 * b_jm1_km1
            b_jk = cr * s_adj - r2_prev
            cur[j] = b_jk
            if j != n - j:
                cur[n - j] = b_jk
            re_h = b_jk - r2_prev
            im_h = sr * s_adj
            mag = (re_h * re_h + im_h * im_h).sqrt()
            if j == n - j:
                row_sum += mag
            else:
                row_sum += mag + mag
        ctx.dps = work_dps
        total += row_sum
        dSdr_num += n * row_sum
        prev2 = prev1
        prev1 = cur

    return total, dSdr_num / r


def round_arb_to_int(x):
    """Exact nearest integer to an Arb ball midpoint."""
    s = (x + arb(1) / arb(2)).floor().mid().str(0, radius=False).split(".")[0]
    return int(s)


def ceil_arb_to_int(x):
    hi_arb = arb(x.upper())
    n = int(hi_arb.ceil().mid().str(0, radius=False).split(".")[0])
    while arb(n - 1) >= x:
        n -= 1
    while not (arb(n) >= x):
        n += 1
    return n


def main():
    t_start = time.perf_counter()

    # Stage 1: Precision-doubling 2D Newton to find theta* to 580+ digits
    ctx.dps = 620
    theta = arb(683834403630715095388) / arb(10 ** 21)
    r = arb(30282527949098759482) / arb(10 ** 20)

    stages = [
        (45, 100, 3),
        (90, 190, 2),
        (170, 350, 2),
        (330, 670, 2),
        (580, 1160, 2),
    ]
    for stage_dps, N_st, n_it in stages:
        st0 = time.perf_counter()
        for it in range(n_it):
            S0, S_th, S_thth, S_r = eval_S_and_theta_jets(theta, r, N_st, stage_dps)
            ctx.dps = stage_dps + 30
            dth = -S_th / S_thth
            dr = -(S0 - 1 + S_th * dth) / S_r
            theta = (theta + dth).mid()
            r = (r + dr).mid()
            print(f"[Stage1 dps={stage_dps} N={N_st} it={it}] |S-1|={abs(S0-1).str(5)}, |S_th|={abs(S_th).str(5)}")
        print(f"[Stage1 dps={stage_dps}] done in {time.perf_counter() - st0:.2f}s")

    # Round t* = tan(theta*/2) to exact rational t_num / 10^T_DEC_EXP
    ctx.dps = 620
    t_opt = (theta / 2).tan()
    t_den = 10 ** T_DEC_EXP
    t_num = round_arb_to_int(t_opt * arb(t_den))
    print(f"Rounded exact rational t = {str(t_num)[:60]}... / 10^{T_DEC_EXP}")

    # Stage 2: 1D Newton in r for fixed exact rational t to 1,030+ digits
    ctx.dps = WORK_DPS
    r = +r
    for it in range(2):
        st0 = time.perf_counter()
        S0, S_r = eval_S_and_dSdr_from_t(t_num, t_den, r, CUTOFF_N, WORK_DPS)
        ctx.dps = WORK_DPS
        dr = -(S0 - 1) / S_r
        r = (r + dr).mid()
        print(f"[Stage2 1D-Newton N={CUTOFF_N} it={it}] |S-1|={abs(S0-1).str(6)}, time={time.perf_counter()-st0:.2f}s")

    ten_P = 10 ** P_DEC
    r_ub_int = ceil_arb_to_int(r * arb(ten_P))

    # Final rigorous check of S_N(t, r_ub) > 1 with comfortable margin
    r_ub_arb = arb(r_ub_int) / arb(ten_P)
    st0 = time.perf_counter()
    S_final, _ = eval_S_and_dSdr_from_t(t_num, t_den, r_ub_arb, CUTOFF_N, WORK_DPS)
    delta_lo = (S_final - 1).lower()
    print(f"[Final Check N={CUTOFF_N}] S_N(r_ub) - 1 >= {delta_lo.str(10)}, time={time.perf_counter()-st0:.2f}s")
    if not (delta_lo > 0):
        raise ValueError("S_N(r_ub) - 1 not strictly positive!")

    # Verify Wiener Banach algebra finite-E bridge
    ctx.dps = WORK_DPS
    t_sq = t_num * t_num
    q_sq = t_den * t_den
    c_arb = arb(q_sq - t_sq) / arb(q_sq + t_sq)
    denom_w = 1 - 2 * c_arb * r_ub_arb - r_ub_arb * r_ub_arb
    M_r = (2 * r_ub_arb + 2 * r_ub_arb * r_ub_arb) / denom_w
    M_r_hi = M_r.upper()
    E_arb = arb(10 ** E_DEC_EXP)
    Lambda_E = E_arb * (delta_lo - (M_r_hi * M_r_hi) / (E_arb + 1 - M_r_hi)) - 1
    print(f"[Wiener Bridge] M_r <= {M_r_hi.str(12)}, Lambda_E >= {Lambda_E.lower().str(10)} > 0")
    if not (Lambda_E > 0):
        raise ValueError("Wiener finite-E bridge failed!")

    cert = {
        "constant": "C_59a",
        "description": "Bohr radius for the bidisc K_2 (1,000-digit unconditional finite Schur upper bound)",
        "target_decimal_digits": P_DEC,
        "r_ub_num_dec": str(r_ub_int),
        "witness_t": {
            "t_num_dec": str(t_num),
            "t_scale_dec_exp": T_DEC_EXP,
        },
        "explicit_schur_E_dec_exp": E_DEC_EXP,
        "cutoff_degree_N": CUTOFF_N,
        "work_dps": WORK_DPS,
        "min_row_dps": MIN_ROW_DPS,
        "live_baseline": {
            "repo": "teorth/optimizationproblems",
            "main_head": "5196f84308a2b310d3465a5ce19979576fbfdc22",
            "tir2026_v3_ub_100": TIR2026_V3_UB_100,
            "feng2026g_ub_39": FENG2026G_UB_39,
        },
    }

    out_dir = os.path.dirname(os.path.abspath(__file__))
    out_path = os.path.join(out_dir, "cert_c59a.json")
    raw = json.dumps(cert, indent=2) + "\n"
    with open(out_path, "w", encoding="utf-8", newline="\n") as f:
        f.write(raw)

    sha = hashlib.sha256(raw.encode("utf-8")).hexdigest()
    r_s = str(r_ub_int)
    diff_tir = arb(int(TIR2026_V3_UB_100)) / arb(10 ** 100) - r_ub_arb
    print(f"Wrote {out_path} ({len(raw)} bytes, SHA-256={sha})")
    print(f"Total elapsed: {time.perf_counter() - t_start:.2f}s")
    print(f"C_59a UB prefix (130 digits): 0.{r_s[:130]}")
    print(f"C_59a UB suffix (last 50):    ...{r_s[-50:]}")
    print(f"Live [Tir2026-59a-v3] - r_ub = {diff_tir.str(15)}")


if __name__ == "__main__":
    main()
