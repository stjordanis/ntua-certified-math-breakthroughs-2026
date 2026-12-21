"""
Exact Zero-Float Certificate Generator for C_48a (3,000 Certified Decimal Digits)
=================================================================================
One-dimensional convex sub-Gaussian comparison constant [DP2026] (arXiv:2604.03170):
  C_48a = inf { C > 0 : for all 1-sub-Gaussian X, X <=_cx sqrt(C) * G } = c_0^2,
where:
  t_0 = sqrt(2 ln 2),
  A   = t_0 + 2 * int_{t_0}^inf exp(-t^2/2) dt = t_0 + sqrt(2*pi) * erfc(t_0 / sqrt(2)),
  B   = A / 2,
  H(x) = 2*x*exp(-x^2/2) + sqrt(2*pi) * erfc(x / sqrt(2)),
  a > t_0 is the unique root of H(a) = B,
  p_0 = 2 * exp(-a^2/2),
  z > 0 is the unique root of Phibar(z) = (1/2) * erfc(z / sqrt(2)) = p_0,
  c_0 = B / phi(z) = B * sqrt(2*pi) * exp(z^2 / 2),
  C_48a = c_0^2 = 2*pi * B^2 * exp(z^2).

Emits `cert_c48a.json` containing ZERO JSON floats (integers and integer strings only).
"""
import hashlib
import json
import os
import time
from flint import arb, ctx

P_DEC = 3000
SCALE_BITS = 10200
WORK_DPS = 3200
KUMMER_K_T0 = 1500
KUMMER_K_A = 1650
KUMMER_K_Z = 1100


def erf_kummer(u, K):
    """Positive-term Kummer series for erf(u) with closed-form geometric remainder."""
    u2 = u * u
    two_u2 = 2 * u2
    term = arb(1)
    s = arb(1)
    for k in range(1, K + 1):
        term = term * two_u2 / (2 * k + 1)
        s += term
    t_next = term * two_u2 / (2 * K + 3)
    rho = two_u2 / (2 * K + 3)
    if not (rho < 1):
        raise ValueError("Kummer truncation K too small")
    tail_hi = (t_next / (1 - rho)).upper()
    tail_ball = arb(0).union(arb(tail_hi))
    pref = 2 * u * (-u2).exp() / arb.pi().sqrt()
    return pref * (s + tail_ball)


def erfc_kummer(u, K):
    return 1 - erf_kummer(u, K)


def floor_arb_to_int(x):
    """Exact integer floor certified inside Arb."""
    lo_arb = arb(x.lower())
    n = int(lo_arb.floor().mid().str(0, radius=False).split(".")[0])
    while arb(n + 1) <= x:
        n += 1
    while not (arb(n) <= x):
        n -= 1
    return n


def ceil_arb_to_int(x):
    """Exact integer ceiling certified inside Arb."""
    hi_arb = arb(x.upper())
    n = int(hi_arb.ceil().mid().str(0, radius=False).split(".")[0])
    while arb(n - 1) >= x:
        n -= 1
    while not (arb(n) >= x):
        n += 1
    return n


def main():
    t_start = time.perf_counter()
    ctx.dps = WORK_DPS

    sqrt2 = arb(2).sqrt()
    sqrt2pi = (2 * arb.pi()).sqrt()
    t0 = (2 * arb(2).log()).sqrt()
    A = t0 + sqrt2pi * erfc_kummer(t0 / sqrt2, KUMMER_K_T0)
    B = A / 2

    # Precision-doubling Newton iteration for H(a) = B
    a = arb(180334) / arb(100000)
    for stage_dps in (60, 120, 250, 520, 1050, 2100, WORK_DPS):
        ctx.dps = stage_dps
        s2 = arb(2).sqrt()
        s2p = (2 * arb.pi()).sqrt()
        t0_s = (2 * arb(2).log()).sqrt()
        B_s = (t0_s + s2p * (t0_s / s2).erfc()) / 2
        a = +a
        for _ in range(3):
            ex = (-a * a / 2).exp()
            Ha = 2 * a * ex + s2p * (a / s2).erfc()
            Hpa = -2 * a * a * ex
            a = (a - (Ha - B_s) / Hpa).mid()

    # Precision-doubling Newton iteration for Phibar(z) = p_0 = 2*exp(-a^2/2)
    z = arb(27041) / arb(100000)
    for stage_dps in (60, 120, 250, 520, 1050, 2100, WORK_DPS):
        ctx.dps = stage_dps
        s2 = arb(2).sqrt()
        s2p = (2 * arb.pi()).sqrt()
        p0_s = 2 * (-a * a / 2).exp()
        z = +z
        for _ in range(3):
            Pb = (z / s2).erfc() / 2
            Pbp = -(-z * z / 2).exp() / s2p
            z = (z - (Pb - p0_s) / Pbp).mid()

    ctx.dps = WORK_DPS
    scale_bi = 1 << SCALE_BITS
    scale_arb = arb(scale_bi)

    # Extract adjacent dyadic bracket for a and expand if needed for strict Kummer IVT
    a_lo_num = floor_arb_to_int(a * scale_arb)
    a_hi_num = a_lo_num + 1

    def H_kummer(x):
        return 2 * x * (-x * x / 2).exp() + sqrt2pi * erfc_kummer(x / sqrt2, KUMMER_K_A)

    while not (H_kummer(arb(a_lo_num) / scale_arb) > B):
        a_lo_num -= 1
    while not (H_kummer(arb(a_hi_num) / scale_arb) < B):
        a_hi_num += 1

    a_lo = arb(a_lo_num) / scale_arb
    a_hi = arb(a_hi_num) / scale_arb
    p0_lo = 2 * (-a_hi * a_hi / 2).exp()
    p0_hi = 2 * (-a_lo * a_lo / 2).exp()

    # Extract adjacent dyadic bracket for z satisfying Phibar(z_hi) < p0_lo < p0_hi < Phibar(z_lo)
    z_lo_num = floor_arb_to_int(z * scale_arb)
    z_hi_num = z_lo_num + 1

    def Phibar_kummer(x):
        return erfc_kummer(x / sqrt2, KUMMER_K_Z) / 2

    while not (Phibar_kummer(arb(z_lo_num) / scale_arb) > p0_hi):
        z_lo_num -= 1
    while not (Phibar_kummer(arb(z_hi_num) / scale_arb) < p0_lo):
        z_hi_num += 1

    z_lo = arb(z_lo_num) / scale_arb
    z_hi = arb(z_hi_num) / scale_arb

    two_pi = 2 * arb.pi()
    c_sq_lo_arb = two_pi * B * B * (z_lo * z_lo).exp()
    c_sq_hi_arb = two_pi * B * B * (z_hi * z_hi).exp()

    ten_P = 10 ** P_DEC
    ten_P_arb = arb(ten_P)
    lo_int = floor_arb_to_int(c_sq_lo_arb * ten_P_arb)
    hi_int = ceil_arb_to_int(c_sq_hi_arb * ten_P_arb)

    if not (arb(lo_int) / ten_P_arb < c_sq_lo_arb):
        lo_int -= 1
    if not (c_sq_hi_arb < arb(hi_int) / ten_P_arb):
        hi_int += 1

    if hi_int - lo_int != 1:
        raise ValueError(f"Expected width 1*10^-{P_DEC}, got {hi_int - lo_int}")

    cert = {
        "constant": "C_48a",
        "description": "One-dimensional convex sub-Gaussian comparison constant (Davis-Power 2026, arXiv:2604.03170)",
        "target_decimal_digits": P_DEC,
        "c_sq_lo_num_dec": str(lo_int),
        "c_sq_hi_num_dec": str(hi_int),
        "root_a_bracket": {
            "scale_bits": SCALE_BITS,
            "a_lo_num": str(a_lo_num),
            "a_hi_num": str(a_hi_num),
        },
        "root_z_bracket": {
            "scale_bits": SCALE_BITS,
            "z_lo_num": str(z_lo_num),
            "z_hi_num": str(z_hi_num),
        },
        "verification_params": {
            "work_dps": WORK_DPS,
            "kummer_K_t0": KUMMER_K_T0,
            "kummer_K_a": KUMMER_K_A,
            "kummer_K_z": KUMMER_K_Z,
        },
        "live_baseline": {
            "repo": "teorth/optimizationproblems",
            "main_head": "5196f84308a2b310d3465a5ce19979576fbfdc22",
            "dp2026_approx_num": 533386,
            "dp2026_approx_den": 100000,
            "elementary_lb": 1,
        },
    }

    out_dir = os.path.dirname(os.path.abspath(__file__))
    out_path = os.path.join(out_dir, "cert_c48a.json")
    raw = json.dumps(cert, indent=2) + "\n"
    with open(out_path, "w", encoding="utf-8", newline="\n") as f:
        f.write(raw)

    sha = hashlib.sha256(raw.encode("utf-8")).hexdigest()
    lo_s = str(lo_int)
    hi_s = str(hi_int)
    shared = 0
    for c1, c2 in zip(lo_s, hi_s):
        if c1 == c2:
            shared += 1
        else:
            break

    print(f"Wrote {out_path} ({len(raw)} bytes, SHA-256={sha})")
    print(f"Elapsed: {time.perf_counter() - t_start:.3f}s")
    print(f"a bracket width: ({a_hi_num - a_lo_num}) * 2^-{SCALE_BITS}")
    print(f"z bracket width: ({z_hi_num - z_lo_num}) * 2^-{SCALE_BITS}")
    print(f"C_48a prefix (100 frac digits): {lo_s[0]}.{lo_s[1:101]}")
    print(f"C_48a lo suffix (last 40): ...{lo_s[-40:]}")
    print(f"C_48a hi suffix (last 40): ...{hi_s[-40:]}")
    print(f"Total shared digits: {shared} ({shared - 1} shared fractional digits), width = {hi_int - lo_int} * 10^-{P_DEC}")


if __name__ == "__main__":
    main()
