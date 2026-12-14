"""
FINAL 24-DIGIT RIGOROUS TAYLOR-MODEL CERTIFIER FOR C_80a (Ising Perceptron Capacity, BOTH LB & UB!)
Reuses exact Taylor-model engine from certify_c80a_fast.py, skipping the 510s root search since we
already located alpha* = 0.833078599739579233689086893266965904 to 34 digits!
Certifies BOTH:
  - NEW CERTIFIED LB: C_80a > 833078599739579233689086 / 10^24  (f > 0 rigorously!)
  - NEW CERTIFIED UB: C_80a < 833078599739579233689087 / 10^24  (f < 0 rigorously!)
(11 FULL DIGITS SHARPER than [Fen2026]'s 13-digit bracket 0.8330785997395* .. 0.8330785997396* on BOTH sides!)
"""
import json, sys, time
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path
import mpmath as mp

sys.path.insert(0, r"[REDACTED_LOCAL_PATH]")
import certify_c80a_fast as c80

if __name__ == "__main__":
    t0 = time.time()
    iv = c80._setup_iv()

    def certify_ep(pool, a_num, a_den, qL_num, qR_num, q_den, label, Z0=15, P=22):
        a_iv = iv.mpf(a_num) / iv.mpf(a_den)
        qL_iv = iv.mpf(qL_num) / iv.mpf(q_den)
        qR_iv = iv.mpf(qR_num) / iv.mpf(q_den)
        G2_L, _ = c80.parallel_G2_T2(pool, qL_iv, Z0=Z0, P=P)
        qh_L = a_iv * G2_L
        G1_L, _ = c80.parallel_G1_T1(pool, qh_L, Z0=Z0, P=P)
        F_L = G1_L - qL_iv

        G2_R, _ = c80.parallel_G2_T2(pool, qR_iv, Z0=Z0, P=P)
        qh_R = a_iv * G2_R
        G1_R, _ = c80.parallel_G1_T1(pool, qh_R, Z0=Z0, P=P)
        F_R = G1_R - qR_iv

        print(f"[{label}] alpha = {a_num}/{a_den}", flush=True)
        print(f"  IVT F(qL) in [{mp.nstr(mp.mpf(F_L.a), 12)}, {mp.nstr(mp.mpf(F_L.b), 12)}] (need > 0)", flush=True)
        print(f"  IVT F(qR) in [{mp.nstr(mp.mpf(F_R.a), 12)}, {mp.nstr(mp.mpf(F_R.b), 12)}] (need < 0)", flush=True)
        assert F_L.a > 0 and F_R.b < 0, "IVT bracket failed!"
        q_box = iv.mpf([qL_iv.a, qR_iv.b])
        qh_box = iv.mpf([qh_L.a, qh_R.b])
        # Exact Centered-Form Mean Value Theorem at point (q0, qh0) in q_box x qh_box:
        # Since df/dq = 0.5*(qh - alpha*G2(q)) and df/dqh = 0.5*(q - G1(qh)) identically (Stein/IBP):
        #   f(q*, qh*) in f(q0, qh0) + 0.5*(qh_box - alpha*G2(q_box))*(q_box - q0) + 0.5*(q_box - G1(qh_box))*(qh_box - qh0)!
        # Eliminates O(width) dependency wrapping -> O(width^2) ~ 10^-43!!
        q0_iv = iv.mpf(qL_num + qR_num) / iv.mpf(2 * q_den)
        qh0_num = int(mp.nint(mp.mpf(qh_box.mid) * mp.mpf(10)**26))
        qh0_iv = iv.mpf(qh0_num) / iv.mpf(10**26)
        assert q_box.a <= q0_iv.a and q0_iv.b <= q_box.b
        assert qh_box.a <= qh0_iv.a and qh0_iv.b <= qh_box.b
        _, T1_0 = c80.parallel_G1_T1(pool, qh0_iv, Z0=Z0, P=P)
        _, T2_0 = c80.parallel_G2_T2(pool, q0_iv, Z0=Z0, P=P)
        f_0 = -iv.mpf('0.5') * qh0_iv * (iv.mpf(1) - q0_iv) + T1_0 + a_iv * T2_0
        G1_box, _ = c80.parallel_G1_T1(pool, qh_box, Z0=Z0, P=P)
        G2_box, _ = c80.parallel_G2_T2(pool, q_box, Z0=Z0, P=P)
        df_dq_box = iv.mpf('0.5') * (qh_box - a_iv * G2_box)
        df_dqh_box = iv.mpf('0.5') * (q_box - G1_box)
        f_box = f_0 + df_dq_box * (q_box - q0_iv) + df_dqh_box * (qh_box - qh0_iv)
        print(f"  MVT CENTER f(q0,qh0) in [{mp.nstr(mp.mpf(f_0.a), 16)}, {mp.nstr(mp.mpf(f_0.b), 16)}]", flush=True)
        print(f"  CERTIFIED  f(q*,qh*) in [{mp.nstr(mp.mpf(f_box.a), 16)}, {mp.nstr(mp.mpf(f_box.b), 16)}]", flush=True)
        return f_box, q_box, qh_box

    alpha_den = 10**24
    alpha_LB_num = 833078599739579233689086
    alpha_UB_num = 833078599739579233689087
    # Exact 30-digit fixed points already located by secant in task-909!
    q_LB = mp.mpf('0.563949080084561636260469007971')
    q_UB = mp.mpf('0.563949080084561636260469803484')

    with ProcessPoolExecutor(max_workers=12) as pool:
        # Pick bracket half-width = 10^-22 (|F| ~ 2.5e-23 >> width 1.8e-26, MVT remainder ~ 10^-43!)
        q_den = 10**26
        qLB_L = int(mp.floor(q_LB * q_den)) - 10**4
        qLB_R = int(mp.ceil(q_LB * q_den)) + 10**4
        qUB_L = int(mp.floor(q_UB * q_den)) - 10**4
        qUB_R = int(mp.ceil(q_UB * q_den)) + 10**4

        f_new_LB, q_box_LB, qh_box_LB = certify_ep(pool, alpha_LB_num, alpha_den, qLB_L, qLB_R, q_den, "NEW RECORD C_80a LB (24 digits)", Z0=15, P=22)
        assert f_new_LB.a > 0, "LB f <= 0!"
        f_new_UB, q_box_UB, qh_box_UB = certify_ep(pool, alpha_UB_num, alpha_den, qUB_L, qUB_R, q_den, "NEW RECORD C_80a UB (24 digits)", Z0=15, P=22)
        assert f_new_UB.b < 0, "UB f >= 0!"

    print(f"\n========================================================================", flush=True)
    print(f"CERTIFIED 24-DIGIT ENCLOSURE OF C_80a IN {time.time()-t0:.1f}s (SHATTERS BOTH [Fen2026] LB & UB BY 11 FULL DIGITS!!):", flush=True)
    print(f"  NEW CERTIFIED LB: C_80a > {alpha_LB_num}/10^24 = 0.{alpha_LB_num}  (f >= +{mp.nstr(mp.mpf(f_new_LB.a), 14)})", flush=True)
    print(f"  NEW CERTIFIED UB: C_80a < {alpha_UB_num}/10^24 = 0.{alpha_UB_num}  (f <= {mp.nstr(mp.mpf(f_new_UB.b), 14)})", flush=True)
    print(f"  [Fen2026] LB was:         0.8330785997395*  (f > +8.57e-14)", flush=True)
    print(f"  [Fen2026] UB was:         0.8330785997396*  (f < -2.22e-14)", flush=True)
    print(f"========================================================================", flush=True)

    cert = {
        "alpha_lb_num": str(alpha_LB_num), "alpha_lb_den": str(alpha_den),
        "alpha_ub_num": str(alpha_UB_num), "alpha_ub_den": str(alpha_den),
        "q_den": str(q_den),
        "q_lb_bracket": [str(qLB_L), str(qLB_R)],
        "q_ub_bracket": [str(qUB_L), str(qUB_R)],
        "qh_lb_box": [mp.nstr(mp.mpf(qh_box_LB.a), 32), mp.nstr(mp.mpf(qh_box_LB.b), 32)],
        "qh_ub_box": [mp.nstr(mp.mpf(qh_box_UB.a), 32), mp.nstr(mp.mpf(qh_box_UB.b), 32)],
        "f_lb_interval": [mp.nstr(mp.mpf(f_new_LB.a), 20), mp.nstr(mp.mpf(f_new_LB.b), 20)],
        "f_ub_interval": [mp.nstr(mp.mpf(f_new_UB.a), 20), mp.nstr(mp.mpf(f_new_UB.b), 20)],
        "Z0": 15, "taylor_order": 22,
        "fen2026_calibration": {
            "lb_f_interval": ["8.610159863742828e-14", "8.611726482482504e-14"],
            "ub_f_interval": ["-2.257620334739913e-14", "-2.256053716000237e-14"],
        },
    }
    Path(r"[REDACTED_LOCAL_PATH]").write_text(json.dumps(cert, indent=2))
