#!/usr/bin/env python3
"""
Clean-Room Engine-3 Independent Verifier for WR #63: C_68a LB (Korenblum's Constant).
Zero shared code with Hunter Eta E1/E2.
Backend: mpmath.iv (80-digit / ~266-bit outward-rounded interval arithmetic) + exact Fraction.
"""
import json
import random
import sys
import time
from fractions import Fraction
from pathlib import Path

from mpmath import iv

iv.dps = 80  # ~266 bits of outward-rounded interval precision


def require(cond: bool, msg: str = "verification failed") -> None:
    if not cond:
        raise ValueError(msg)

def strict_load_json(path: Path):
    def bad_float(s):
        raise ValueError(f"Float rejected: {s}")

    def bad_const(s):
        raise ValueError(f"Constant rejected: {s}")

    def no_dups(pairs):
        d = {}
        for k, v in pairs:
            if k in d:
                raise ValueError(f"Duplicate key: {k}")
            d[k] = v
        return d

    return json.loads(path.read_text(encoding="utf-8"), parse_float=bad_float, parse_constant=bad_const, object_pairs_hook=no_dups)


def frac(s: str) -> Fraction:
    require(isinstance(s, str) and "." not in s and "e" not in s and "E" not in s)
    parts = s.split("/")
    if len(parts) == 1:
        return Fraction(int(parts[0]), 1)
    require(len(parts) == 2)
    n, d = int(parts[0]), int(parts[1])
    require(d > 0)
    return Fraction(n, d)


def iv_from_frac(f: Fraction):
    return iv.mpf(f.numerator) / iv.mpf(f.denominator)


def iv_phi_q(x_iv, q_iv, N: int):
    """Rigorous enclosure of prod_{m>=0} (1 - x q^m) / (1 + x q^m)."""
    require(x_iv.a > 0 and x_iv.b < 1 and q_iv.a > 0 and q_iv.b < 1)
    prod_iv = iv.mpf(1)
    xq = x_iv
    for _ in range(N):
        prod_iv *= (1 - xq) / (1 + xq)
        xq *= q_iv
    # Tail: prod_{m>=N} (1 - x q^m)/(1 + x q^m) in [1 - 2*xq / ((1 - xq)(1 - q)), 1]
    xq_hi = xq.b
    require(2 * xq_hi < 1)
    eps_iv = (2 * iv.mpf(xq_hi)) / ((1 - iv.mpf(xq_hi)) * (1 - q_iv))
    eps_hi = eps_iv.b
    require(eps_hi < 1)
    tail_iv = iv.mpf([1 - eps_hi, 1])
    res = prod_iv * tail_iv
    require(res.a > 0)
    return res


def main():
    t0 = time.perf_counter()
    _out_dir = Path(__file__).resolve().parent
    cert_path = Path(sys.argv[1]) if len(sys.argv) > 1 else next(
        (p for p in (
            _out_dir.parent / "c68a_lb" / "c68a_lb_cert.json",
            _out_dir.parent / "wave18_hunter_eta_4wr_sound_verified" / "c68a_lb" / "c68a_lb_cert.json",
        ) if p.is_file()),
        _out_dir.parent / "c68a_lb" / "c68a_lb_cert.json",
    )
    cert = strict_load_json(cert_path)

    p = cert["parameters"]
    c_f = frac(p["c"])
    require(c_f == frac(cert["claimed_lower_bound"]))
    sota = Fraction(527550005, 1000000000)
    require(Fraction(0) < c_f < Fraction(1) and c_f > sota)

    q_f = c_f * c_f
    R_f = frac(p["R"])
    r1_f = frac(p["r1_tail_B"])
    r2_f = frac(p["r2_tail_B"])
    require(q_f < R_f < r1_f < r2_f < Fraction(1))

    N_phi = int(p["N_phi_factors"])
    k_cut = int(p["k_cut_exact"])
    k_A = int(p["k_A_tail"])
    k_B = int(p["k_B_tail"])

    rad = [(frac(it["t"]), frac(it["w"])) for it in cert["radial_atoms"]]
    ker = [(frac(it["s"]), frac(it["v"])) for it in cert["kernel_atoms"]]
    w_R = Fraction(0)
    for tf, wf in rad:
        require(q_f <= tf <= R_f and wf > 0)
        if tf == R_f:
            w_R += wf
    require(w_R > 0)
    for sf, vf in ker:
        require(sf > 0 and vf > 0)

    # Verify gap-free partitions
    def check_blocks(blks, start_k, end_k):
        exp_k = start_k
        for L, U in blks:
            require(isinstance(L, int) and isinstance(U, int) and L == exp_k and L <= U <= end_k)
            exp_k = U + 1
        require(exp_k == end_k + 1)
        return blks

    blocks_A = check_blocks(cert["blocks_A"], k_cut, k_A - 1)
    blocks_B = check_blocks(cert["blocks_B"], k_cut, k_B - 1)

    # Fundamental intervals in mpmath.iv
    c_iv = iv_from_frac(c_f)
    q_iv = iv_from_frac(q_f)
    R_iv = iv_from_frac(R_f)
    omR_iv = iv_from_frac(Fraction(1) - R_f)
    invR_iv = iv_from_frac(Fraction(1) / R_f)

    phi_c = iv_phi_q(c_iv, q_iv, N_phi)
    kappa_iv = phi_c * phi_c

    rad_t_iv = [iv_from_frac(tf) for tf, _ in rad]
    rad_w_iv = [iv_from_frac(wf) for _, wf in rad]
    ker_s_iv = [iv_from_frac(sf) for sf, _ in ker]
    ker_v1s_iv = [iv_from_frac(vf * (Fraction(1) + sf)) for sf, vf in ker]

    wb_hi_iv = []
    for (tf, wf), w_iv in zip(rad, rad_w_iv):
        if tf == q_f:
            b_hi = iv.mpf(1)
        else:
            p1 = iv_phi_q(iv_from_frac(q_f * tf), q_iv, N_phi)
            p2 = iv_phi_q(iv_from_frac(q_f / tf), q_iv, N_phi)
            sig = kappa_iv * iv_from_frac((Fraction(1) - tf) / (Fraction(1) + tf)) * p1 * p2
            require(sig.a > 0 and sig.b < 1)
            beta = (1 - sig) / (1 + sig)
            b_hi = iv.mpf(min(beta.b, iv.mpf(1).b))
        wb_hi_iv.append(iv.mpf((w_iv * b_hi).b))

    pR1 = iv_phi_q(iv_from_frac(q_f * R_f), q_iv, N_phi)
    pR2 = iv_phi_q(iv_from_frac(q_f / R_f), q_iv, N_phi)
    kR_iv = (kappa_iv / 2) * pR1 * pR2
    gR_iv = (2 * kR_iv) / (1 + kR_iv * omR_iv)
    require(gR_iv.a > 0)
    # Fixed constant G_R <= g_R (exact point interval at gR_iv.a)
    G_R = iv.mpf(gR_iv.a)

    C_nu_sum = iv.mpf(0)
    for sf, vf in ker:
        C_nu_sum += iv_from_frac(vf * (Fraction(1) + sf) / sf)
    C_nu_hi = iv.mpf(C_nu_sum.b)

    # Stage 4: Exact Fraction Tail A
    require(w_R * (k_A + 1) > R_f, "Tail A failed!")
    tailA_margin = w_R * (k_A + 1) - R_f

    # Stage 5: mpmath.iv Tail B
    c_tail = G_R * iv_from_frac((Fraction(1) - r2_f) * (r2_f - r1_f))
    rhs_B = C_nu_hi * (iv_from_frac(q_f / r1_f) ** k_B)
    for (tf, _), w_iv in zip(rad, rad_w_iv):
        rhs_B += w_iv * (iv_from_frac(tf / r1_f) ** k_B)
    require(c_tail.a > rhs_B.b, f"Tail B failed: {c_tail} vs {rhs_B}")

    # Stage 1: Exact low degrees 0 <= k < k_cut
    minA_margin = None
    minB_margin = None
    n_rad = len(rad)
    t_pow = [iv.mpf(1)] * n_rad
    R_kp1 = R_iv
    q_k = iv.mpf(1)
    for k in range(k_cut):
        tau = R_kp1 / (k + 1)
        sA = iv.mpf(0)
        sB = iv.mpf(0)
        for i in range(n_rad):
            sA += rad_w_iv[i] * t_pow[i]
            sB += wb_hi_iv[i] * t_pow[i]
        nu = iv.mpf(0)
        for s_iv, v1s_iv in zip(ker_s_iv, ker_v1s_iv):
            nu += (v1s_iv * q_k) / (q_k + s_iv)
        mA = (sA + nu - tau).a
        require(mA > 0, f"Stage 1 Cond A failed at k={k}")
        if minA_margin is None or mA < minA_margin:
            minA_margin = mA

        num_J = 1 - R_kp1 * (1 + (k + 1) * omR_iv)
        J_iv = (G_R * num_J) / ((k + 1) * (k + 2)) if num_J.a > 0 else iv.mpf(0)
        mB = (tau + J_iv - sB - nu).a
        require(mB > 0, f"Stage 1 Cond B failed at k={k}")
        if minB_margin is None or mB < minB_margin:
            minB_margin = mB

        for i in range(n_rad):
            t_pow[i] *= rad_t_iv[i]
        R_kp1 *= R_iv
        q_k *= q_iv

    # Stage 2 & 3: Rolle C^2 block verification via mpmath.iv log
    gamma_iv = -iv.log(R_iv)
    sq_iv = iv_from_frac(q_f / R_f)
    alpha_q = -iv.log(sq_iv)
    s_iv = [iv_from_frac(tf / R_f) for tf, _ in rad]
    is_at_R = [tf == R_f for tf, _ in rad]
    alpha_iv = [iv.mpf(0) if is_at_R[i] else -iv.log(s_iv[i]) for i in range(n_rad)]

    def gA_at(x: int):
        s = iv.mpf(0)
        for i in range(n_rad):
            s += rad_w_iv[i] * (iv.mpf(1) if is_at_R[i] else (s_iv[i] ** x))
        return (x + 1) * s - R_iv

    min_blockA_ratio = None
    for b_idx, (L, U) in enumerate(blocks_A):
        gL = gA_at(L).a
        require(gL > 0, f"blocks_A[{b_idx}] gA(L)<=0")
        if L == U:
            continue
        gU = gA_at(U).a
        require(gU > 0, f"blocks_A[{b_idx}] gA(U)<=0")
        gmin = min(gL, gU)
        M2 = iv.mpf(0)
        for i in range(n_rad):
            if is_at_R[i]:
                continue
            ua = (U + 1) * alpha_iv[i]
            if ua.b > 2:
                M2 += rad_w_iv[i] * (s_iv[i] ** L) * alpha_iv[i] * (ua - 2)
        d = U - L
        err_hi = ((iv.mpf(d * d) * M2) / 8).b
        require(gmin > err_hi, f"blocks_A[{b_idx}] Rolle failed")
        ratio = float(err_hi.b) / float(gmin.a) if gmin > 0 else 1.0
        if min_blockA_ratio is None or ratio > min_blockA_ratio:
            min_blockA_ratio = ratio

    def gB_at(x: int):
        invR_x = invR_iv ** x
        sub_x = R_iv * (1 + (x + 1) * omR_iv)
        j_term = (G_R * (invR_x - sub_x)) / (x + 2)
        s = C_nu_hi * (sq_iv ** x)
        for i in range(n_rad):
            s += wb_hi_iv[i] * (iv.mpf(1) if is_at_R[i] else (s_iv[i] ** x))
        return R_iv + j_term - (x + 1) * s

    max_blockB_ratio = 0.0
    for b_idx, (L, U) in enumerate(blocks_B):
        gL = gB_at(L).a
        require(gL > 0, f"blocks_B[{b_idx}] gB(L)<=0")
        if L == U:
            continue
        gU = gB_at(U).a
        require(gU > 0, f"blocks_B[{b_idx}] gB(U)<=0")
        gmin = min(gL, gU)
        invR_U = invR_iv ** U
        sub_U = R_iv * (1 + (U + 1) * omR_iv)
        Jtilde_U = (G_R * (invR_U - sub_U)) / ((U + 1) * (U + 2))
        M2 = gamma_iv * (2 + (U + 1) * gamma_iv) * Jtilde_U
        for i in range(n_rad):
            if is_at_R[i]:
                continue
            la = (L + 1) * alpha_iv[i]
            if la.a < 2:
                M2 += wb_hi_iv[i] * (s_iv[i] ** L) * alpha_iv[i] * (2 - la)
        la_q = (L + 1) * alpha_q
        if la_q.a < 2:
            M2 += C_nu_hi * (sq_iv ** L) * alpha_q * (2 - la_q)
        d = U - L
        err_hi = ((iv.mpf(d * d) * M2) / 8).b
        require(gmin > err_hi, f"blocks_B[{b_idx}] Rolle failed")
        ratio = float(err_hi.b) / float(gmin.a)
        if ratio > max_blockB_ratio:
            max_blockB_ratio = ratio

    # Independent randomized interior point spot-checks (200 degrees)
    rng = random.Random(20261217)
    for _ in range(200):
        kA_pt = rng.randint(k_cut, k_A - 1)
        require(gA_at(kA_pt).a > 0)
        kB_pt = rng.randint(k_cut, k_B - 1)
        require(gB_at(kB_pt).a > 0)

    elapsed = time.perf_counter() - t0
    print(f"CLEANROOM_E3_C68A_LB: PASS (elapsed={elapsed:.2f}s)")
    print(f"  c = {c_f.numerator}/{c_f.denominator} > SOTA {sota.numerator}/{sota.denominator}")
    print(f"  gR_lo = {str(G_R.a)[:22]}, C_nu_hi = {str(C_nu_hi.b)[:22]}")
    print(f"  Stage1 minA_margin={str(minA_margin)[:18]}, minB_margin={str(minB_margin)[:18]}")
    print(f"  Stage2 blocks_A={len(blocks_A)} (max err/gmin={min_blockA_ratio:.4f})")
    print(f"  Stage3 blocks_B={len(blocks_B)} (max err/gmin={max_blockB_ratio:.4f})")
    print(f"  Stage4 Tail A exact margin={float(tailA_margin):.6e}")
    print(f"  Stage5 Tail B c_tail_lo={str(c_tail.a)[:18]} > rhs_B_hi={str(rhs_B.b)[:18]}")
    print(f"  200 random interior spot-checks: PASS")


if __name__ == "__main__":
    main()
