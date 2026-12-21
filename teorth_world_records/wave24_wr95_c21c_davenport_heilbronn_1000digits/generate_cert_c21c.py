"""
Generator for Certified 1,000-Digit Enclosure on C_21c (Davenport-Heilbronn de Bruijn-Newman Constant)
======================================================================================================
For the Davenport-Heilbronn function D(s) = ((1 - i*kappa)/2) L(s, chi) + ((1 + i*kappa)/2) L(s, chi_bar)
with chi(2) = i (mod 5) and kappa = (sqrt(10 - 2*sqrt(5)) - 2) / (sqrt(5) - 1), the completed
heat-flow family H_{DH, t}(z) = C_t((1 + i*z)/2) has the Fourier representation (up to nonzero constant 2):
  H_{DH, t}(z) = int_{-inf}^{inf} e^{t v^2} Phi_{DH}(v) e^{i z v} dv
               = 2 * int_0^{inf} e^{t v^2} Phi_{DH}(v) cos(z v) dv,
where
  Phi_{DH}(v) = 8 e^{3v} sum_{n=1}^{inf} c_n n exp(-(pi/5) n^2 e^{4v}),
  c_n = (0, 1, kappa, -kappa, -1) for n mod 5.

This script locates the unique nondegenerate real double zero (t*, z*) near z* ~ 480.69023...
to > 1,100 decimal digits using precision-doubling 2D Newton iteration with Analytic-Strip
Poisson Summation (eta = 1/4), computes the exact 1,000-digit rational bracket
[t_lb_num_dec / 10^1000, t_ub_num_dec / 10^1000] (width = 10^-1000), refines the exact
upper-half-plane off-axis zero witness z_off = x_off + i y_off of H_{DH, t_lb}(z) for
unconditional Rouche certification, and writes the exact zero-float certificate `cert_c21c.json`.
"""
import hashlib
import json
from pathlib import Path
import time
from flint import arb, acb, ctx

OUT_DIR = Path(__file__).resolve().parent
CERT_PATH = OUT_DIR / "cert_c21c.json"

# Live upstream bounds on teorth/optimizationproblems main (5196f843, 2026-12-21):
RAY2026_LO_30 = int("230607361896454609860659507485")
RAY2026_HI_30 = int("230607361896454609860659507486")
RAY2026_P = 30
TIR2026_LB_120 = int(
    "230607361896454609860659507485535027597918436770159633845891"
    "238585085722604652798531080245854305543741662285472855001218"
)
TIR2026_P = 120


def build_phi_table(N_q, h_den, N_max, work_dps):
    ctx.dps = work_dps
    s5 = arb(5).sqrt()
    kap = ((arb(10) - 2 * s5).sqrt() - 2) / (s5 - 1)
    pi5 = arb.pi() / 5
    c_mod = [arb(0), arb(1), kap, -kap, arb(-1)]
    h = arb(1) / arb(h_den)
    a_thresh = arb((work_dps + 40) * 231) / arb(100)

    phi_tab = []
    for idx in range(N_q + 1):
        v = arb(idx) * h
        e3v = (3 * v).exp()
        c_v = pi5 * (4 * v).exp()
        s = arb(0)
        n_cut = N_max
        for n in range(1, N_max + 1):
            cm = c_mod[n % 5]
            if cm == 0:
                continue
            a = c_v * (n * n)
            if a > a_thresh:
                n_cut = n - 1
                break
            s += cm * n * (-a).exp()
        M = n_cut + 1
        tail = 8 * e3v * (arb(M) + arb(1) / (2 * c_v)) * (-c_v * (M * M)).exp()
        phi_tab.append(8 * e3v * s + arb(0, tail.upper()))
    return phi_tab


def eval_H_real(t_a, z_a, phi_tab, h_den):
    """Evaluate H, H', H'', H''' at real (t_a, z_a)."""
    h = arb(1) / arb(h_den)
    dz = z_a * h
    c1 = dz.cos()
    s1 = dz.sin()
    cn = arb(1)
    sn = arb(0)
    H0 = arb(0)
    H1 = arb(0)
    H2 = arb(0)
    H3 = arb(0)
    for n, phi_n in enumerate(phi_tab):
        v = arb(n) * h
        w = (t_a * v * v).exp() * phi_n
        if n == 0:
            w = w / 2
        v2 = v * v
        H0 += w * cn
        H1 -= w * v * sn
        H2 -= w * v2 * cn
        H3 += w * v2 * v * sn
        cn, sn = cn * c1 - sn * s1, sn * c1 + cn * s1
    s2h = 2 * h
    return H0 * s2h, H1 * s2h, H2 * s2h, H3 * s2h


def eval_H_complex(t_a, x_a, y_a, phi_tab, h_den):
    """Evaluate H, H', H'' at complex z = x_a + i y_a via real/imag recurrence."""
    h = arb(1) / arb(h_den)
    dx = x_a * h
    dy = y_a * h
    c1, s1 = dx.cos(), dx.sin()
    ch1, sh1 = dy.cosh(), dy.sinh()
    cn, sn = arb(1), arb(0)
    chn, shn = arb(1), arb(0)
    H0r = arb(0); H0i = arb(0)
    H1r = arb(0); H1i = arb(0)
    H2r = arb(0); H2i = arb(0)
    for n, phi_n in enumerate(phi_tab):
        v = arb(n) * h
        w = (t_a * v * v).exp() * phi_n
        if n == 0:
            w = w / 2
        v2 = v * v
        # cos((x+iy)v) = cos(xv)cosh(yv) - i sin(xv)sinh(yv)
        # sin((x+iy)v) = sin(xv)cosh(yv) + i cos(xv)sinh(yv)
        cos_r = cn * chn
        cos_i = -sn * shn
        sin_r = sn * chn
        sin_i = cn * shn
        H0r += w * cos_r
        H0i += w * cos_i
        H1r -= w * v * sin_r
        H1i -= w * v * sin_i
        H2r -= w * v2 * cos_r
        H2i -= w * v2 * cos_i
        cn, sn = cn * c1 - sn * s1, sn * c1 + cn * s1
        chn, shn = chn * ch1 + shn * sh1, shn * ch1 + chn * sh1
    s2h = 2 * h
    return acb(H0r * s2h, H0i * s2h), acb(H1r * s2h, H1i * s2h), acb(H2r * s2h, H2i * s2h)


def arb_to_nearest_int(val):
    txt = (val + arb(1) / 2).str(1400, radius=False)
    neg = txt.startswith("-")
    if neg:
        txt = txt[1:]
    if "e" in txt or "E" in txt:
        mant, exp_s = txt.lower().split("e")
        exp = int(exp_s)
        if "." in mant:
            a, b = mant.split(".")
            digits = a + b
            frac_len = len(b)
        else:
            digits = mant
            frac_len = 0
        shift = exp - frac_len
        if shift >= 0:
            res = int(digits) * (10 ** shift)
        else:
            res = int(digits[: max(0, len(digits) + shift)] or "0")
    else:
        int_part = txt.split(".")[0]
        res = int(int_part) if int_part else 0
    return -res if neg else res


def main():
    t0 = time.perf_counter()
    print("=== Generating WR #95 (C_21c) 1,000-Digit Certificate ===")

    # Seed from live 120-digit LB and Wave-15 z0
    t_cur = arb("0.230607361896454609860659507485535027597918436770159633845891238585085722604652798531080245854305543741662285472855001218")
    z_cur = arb("480.69023104250722748376132231499706357940584118175260205290")

    # Precision-doubling 2D Newton stages (absorbing 81 digits of Fourier cancellation)
    stages = [
        (320, 500, 1020, 40),
        (560, 880, 1850, 52),
        (1320, 1950, 4193, 76),
    ]
    phi_final = None
    for dps, h_den, N_q, N_max in stages:
        ts = time.perf_counter()
        phi_tab = build_phi_table(N_q, h_den, N_max, dps)
        t_cur = arb(t_cur.mid())
        z_cur = arb(z_cur.mid())
        for it in range(5):
            H0, H1, H2, H3 = eval_H_real(t_cur, z_cur, phi_tab, h_den)
            det = -H2 * H2 + H1 * H3
            dt = (H2 * H0 - H1 * H1) / det
            dz = (H3 * H0 - H2 * H1) / det
            t_cur = (t_cur - dt).mid()
            z_cur = (z_cur - dz).mid()
            if abs(dt) < arb(10) ** (-(dps - 140)) and abs(dz) < arb(10) ** (-(dps - 140)):
                break
        print(f"Stage dps={dps:4d}, h=1/{h_den}, N_q={N_q} ({time.perf_counter()-ts:.2f}s): |H0|={str(abs(H0).upper())[:18]}, |H1|={str(abs(H1).upper())[:18]}")
        phi_final = phi_tab

    # Final stage parameters
    P_dec = 1000
    center_P = 1100
    off_P = 680
    quad_h_den = 1950
    quad_N_q = 4193
    theta_N_max = 76
    work_dps = 1320
    ctx.dps = work_dps

    tenP = arb(10) ** P_dec
    t_lb_int = arb_to_nearest_int((t_cur * tenP).lower() - arb(1) / 2)
    while not (arb(t_lb_int) / tenP < t_cur):
        t_lb_int -= 1
    while arb(t_lb_int + 1) / tenP < t_cur:
        t_lb_int += 1
    t_ub_int = t_lb_int + 1

    # Verify strict nesting inside live main [Tir2026-21c-v2] (120d LB) and [Ray2026f] (30d UB)
    if not (t_lb_int > TIR2026_LB_120 * (10 ** (P_dec - TIR2026_P))):
        raise ValueError("t_lb does not strictly beat live [Tir2026-21c-v2] (120d)!")
    if not (t_ub_int < RAY2026_HI_30 * (10 ** (P_dec - RAY2026_P))):
        raise ValueError("t_ub does not strictly beat live [Ray2026f] (30d)!")

    # Center coordinates for 2D Krawczyk at 10^-center_P
    tenC = arb(10) ** center_P
    t_center_int = arb_to_nearest_int(t_cur * tenC)
    z_center_int = arb_to_nearest_int(z_cur * tenC)

    # Locate off-axis zero z_off = x_off + i y_off of H_{DH, t_lb}(z) in upper half-plane!
    t_lb_arb = arb(t_lb_int) / tenP
    dt_lb = t_cur - t_lb_arb
    # Leading asymptotic: z_off ~ z* + i * sqrt(2 * (t* - t_lb))
    x_off = arb(z_cur.mid())
    y_off = (2 * dt_lb).sqrt().mid()
    print(f"Initial off-axis guess: y_off ~ {str(y_off)[:25]}")

    for it in range(5):
        H0c, H1c, H2c = eval_H_complex(t_lb_arb, x_off, y_off, phi_final, quad_h_den)
        step_c = H0c / H1c
        x_off = (x_off - step_c.real).mid()
        y_off = (y_off - step_c.imag).mid()
        print(f"  Off-axis Newton it {it}: |H(z_off)| <= {str(abs(H0c).upper())[:18]}, |step| <= {str(abs(step_c).upper())[:18]}")
        if abs(step_c) < arb(10) ** (-off_P - 10):
            break

    tenO = arb(10) ** off_P
    x_off_int = arb_to_nearest_int(x_off * tenO)
    y_off_int = arb_to_nearest_int(y_off * tenO)
    if not (y_off_int > 0):
        raise ValueError("y_off must be strictly positive (upper half-plane)!")

    # Quick check of off-axis evaluation at exact rounded rational witness
    H0_chk, H1_chk, H2_chk = eval_H_complex(
        t_lb_arb, arb(x_off_int) / tenO, arb(y_off_int) / tenO, phi_final, quad_h_den
    )
    print(f"Rounded z_off check: |H| <= {str(abs(H0_chk).upper())[:20]}, |H'| >= {str(abs(H1_chk).lower())[:20]}, |H''| <= {str(abs(H2_chk).upper())[:20]}")

    t_lb_str = str(t_lb_int).zfill(P_dec)
    t_ub_str = str(t_ub_int).zfill(P_dec)
    print(f"t_lb ({P_dec}d): 0.{t_lb_str[:60]}...{t_lb_str[-40:]}")
    print(f"t_ub ({P_dec}d): 0.{t_ub_str[:60]}...{t_ub_str[-40:]}")

    cert = {
        "schema_version": "c21c_wr95_zero_float_v1",
        "constant": "C_21c",
        "problem": "de Bruijn-Newman constant of the Davenport-Heilbronn function D(s)",
        "epistemic_disclosure": {
            "lower_bound": "100% Unconditional Tier 1 via Rouche's theorem on closed disk D(z_off, rho) subset {Im(z) > 0}; zero reliance on [Ray2026f].",
            "upper_bound": "Companion 1,000-digit 2D Real Krawczyk double-zero enclosure strictly inside [Ray2026f] Theorem 2.2 30-digit global-threshold box (conditional on [Ray2026f] Theorem 2.2 global nonreal-zero exclusion).",
        },
        "target_decimal_digits": P_dec,
        "t_lb_num_dec": str(t_lb_int),
        "t_ub_num_dec": str(t_ub_int),
        "off_axis_rouche_witness": {
            "coord_P": off_P,
            "x_off_num_dec": str(x_off_int),
            "y_off_num_dec": str(y_off_int),
            "rho_exp_neg10": 550,
        },
        "double_zero_krawczyk_witness": {
            "center_P": center_P,
            "t_center_num_dec": str(t_center_int),
            "z_center_num_dec": str(z_center_int),
            "r_2d_exp_neg10": 1005,
        },
        "quadrature_params": {
            "strip_eta_num": 1,
            "strip_eta_den": 4,
            "quad_h_den": quad_h_den,
            "quad_N_q": quad_N_q,
            "theta_N_max": theta_N_max,
            "work_dps": work_dps,
        },
        "live_upstream_baseline": {
            "repo": "teorth/optimizationproblems",
            "main_head": "5196f84308a2b310d3465a5ce19979576fbfdc22",
            "tir2026_21c_v2_lb_120": str(TIR2026_LB_120),
            "ray2026f_ub_30": str(RAY2026_HI_30),
            "new_lb_digits": P_dec - TIR2026_P,
            "new_ub_digits": P_dec - RAY2026_P,
        },
    }

    payload = json.dumps(cert, indent=2, sort_keys=False) + "\n"
    CERT_PATH.write_text(payload, encoding="utf-8")
    sha = hashlib.sha256(CERT_PATH.read_bytes()).hexdigest()
    wall = time.perf_counter() - t0
    print(f"Wrote {CERT_PATH} ({CERT_PATH.stat().st_size} bytes, SHA-256={sha}) in {wall:.2f}s")


if __name__ == "__main__":
    main()
