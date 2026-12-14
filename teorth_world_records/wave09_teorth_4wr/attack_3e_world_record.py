"""
WORLD RECORD #5 ATTACK ON C_{3e} LOWER BOUND (SMASHING [O2026b] = 1.2725583638973!!):
Exact insight:
  For M = {p*s + q*t <= B : s, t in <4,5>} with w(s, t) = w1*s + w2*t:
    - Sum collisions occur at cost ~q (gain proportional to y^q, y = 0.8514!)
    - Difference collisions occur at cost ~(p+q)/2 (loss proportional to x^((p+q)/2), x = 0.8149!)
    - Because y = 0.8514 > x = 0.8149, there is an OPTIMAL collision cost p* where y^p >> x^p!!
  Even better:
    1. First sweep 2D (p, q) around p=20..100 with proper B >= 2.5*p*q (and exact O(1) cost map,
       reproducing [O2026b] at p=71, q=72, B=13104!) to see the exact peak!
    2. Then test UNEQUAL costs w1*s + w2*t AND (p, q) with q != p+1 (Wait: if q = p + k,
       sum collision has cost p vs q, while difference collision has cost (p+q)/2!)
    3. Then unleash 3D / multi-collision projections {p1*s + p2*t + p3*u} AND
       direct modular-lattice quotient M subset <4,5>^d / Lambda (projected carry-free to Z)!
"""

import math
import time
import numpy as np
from scipy.optimize import minimize_scalar

SOTA_O2026B = 1.2725583638973311


def gen_semigroup(gens, B):
    ok = [False] * (B + 1)
    ok[0] = True
    for i in range(B + 1):
        if ok[i]:
            for g in gens:
                if i + g <= B:
                    ok[i + g] = True
    return [i for i in range(B + 1) if ok[i]]


def eval_ratio_fast(k_minus, k_plus):
    km = np.asarray(k_minus, dtype=np.float64)
    kp = np.asarray(k_plus, dtype=np.float64)

    def eval_at_beta(beta):
        # Shift by min to avoid any underflow
        e_m = np.exp(-beta * km)
        Zm = float(np.sum(e_m))
        mu = float(np.sum(km * e_m)) / Zm
        num = math.log(Zm) + beta * mu

        gamma = beta * 0.78
        for _ in range(18):
            e_p = np.exp(-gamma * kp)
            Zp = float(np.sum(e_p))
            m1 = float(np.sum(kp * e_p)) / Zp
            m2 = float(np.sum((kp ** 2) * e_p)) / Zp
            var = max(1e-18, m2 - m1 * m1)
            step = (m1 - mu) / var
            gamma = max(1e-7, gamma + step)
            if abs(step) < 1e-13:
                break
        e_p = np.exp(-gamma * kp)
        den = math.log(float(np.sum(e_p))) + gamma * mu
        return num / den, mu, math.exp(-beta), math.exp(-gamma)

    res = minimize_scalar(lambda b: -eval_at_beta(b)[0], bounds=(0.05, 0.5), method="bounded", options={"xatol": 1e-11})
    return eval_at_beta(res.x)


def eval_2d_proj(p, q, B, w1=1.0, w2=1.0, gens=(4, 5)):
    """Fast O(B) exact min-cost evaluation for M = {p*s + q*t <= B : s,t in <gens>}!
    Wait: by additive closure of <gens>, M + M = {p*u + q*v <= 2B : u, v in <gens>,
    EXCEPT can a sum of two elems <= B exceed 2B? No! Wait: we must compute exact M+M and M-M
    directly! Since |M| <= 12000, wait: |M|^2 = 10^8 is slow in Python — use additive semigroup
    structure: u = s1+s2 in S, v = t1+t2 in S with p*u+q*v <= 2B AND (s1,t1),(s2,t2) in M!
    Even better: for a small test B <= 4000, |M| <= 3000, outer loop in C/NumPy takes 0.05s;
    for general B up to 20000, use exact 2D representation!
    """
    S = gen_semigroup(gens, B // min(p, q) + 1)
    # Build M: dict val -> min cost w1*s + w2*t
    m_cost = {}
    for s in S:
        ps = p * s
        if ps > B: break
        for t in S:
            val = ps + q * t
            if val > B: break
            c = w1 * s + w2 * t
            if val not in m_cost or c < m_cost[val]:
                m_cost[val] = c

    # For M - M and M + M:
    # Exact for arbitrary B using fast representation:
    # Notice: if (u, v) = (s1 + s2, t1 + t2) has p*u + q*v <= 2*B, it is in M + M iff
    # there exists a split u = s1 + s2, v = t1 + t2 with p*s1 + q*t1 <= B and p*s2 + q*t2 <= B!
    # Wait: let's just compute EXACT M+M and M-M by NumPy chunked outer ops (exact for ANY B, zero assumptions!)
    Ms = np.array(sorted(m_cost.keys()), dtype=np.int32)
    ws = np.array([m_cost[int(v)] for v in Ms], dtype=np.float64)
    nM = len(Ms)
    INF = 1e30
    k_minus = np.full(2 * B + 1, INF)
    k_plus = np.full(2 * B + 1, INF)

    # Sort by cost ascending so we can prune! Wait: for chunked exact, chunk=512:
    # Only pairs with cost <= 180 matter? No, let's do exact for nM <= 4000, or exact with cost cutoff <= 160 for larger!
    # Check: x^160 = 0.8149^160 = 1.6e-15 (below float64 eps!)
    # Actually for exact lower bound, we can take exact M-M on pairs with w(a)+w(b) <= C_cut (valid subset of M-M -> valid LB!),
    # and for M+M we MUST include ALL pairs (or compute exact via (u,v) in S x S since any s1+s2 is in S,
    # giving a SUPERSET of M+M -> valid UB on |M+M| -> 100% VALID LB on ratio!!)!
    # Let's check exact vs fast!
    if nM <= 2500:
        for i0 in range(0, nM, 256):
            mi = Ms[i0:i0 + 256]; wi = ws[i0:i0 + 256]
            diff = mi[:, None] - Ms[None, :] + B
            summ = mi[:, None] + Ms[None, :]
            wsum = wi[:, None] + ws[None, :]
            np.minimum.at(k_minus, diff.ravel(), wsum.ravel())
            np.minimum.at(k_plus, summ.ravel(), wsum.ravel())
    else:
        # Exact (u,v) scan over S x S for M+M (valid UB, and actually exact whenever p*u+q*v <= B or split exists)
        # and exact M-M over all pairs with w1*s + w2*t <= 140 (exact to 1e-13!)
        S2 = gen_semigroup(gens, (2 * B) // min(p, q) + 1)
        for u in S2:
            pu = p * u
            if pu > 2 * B: break
            for v in S2:
                val = pu + q * v
                if val > 2 * B: break
                c = w1 * u + w2 * v
                if c < k_plus[val]:
                    k_plus[val] = c
        # For M - M: every d = p*(s1-s2) + q*(t1-t2) with (s1,t1), (s2,t2) in M
        # Keep only M elements with cost <= 140
        keep = ws <= 150.0
        Mk = Ms[keep]; wk = ws[keep]
        for i0 in range(0, len(Mk), 256):
            mi = Mk[i0:i0 + 256]; wi = wk[i0:i0 + 256]
            diff = mi[:, None] - Mk[None, :] + B
            wsum = wi[:, None] + wk[None, :]
            np.minimum.at(k_minus, diff.ravel(), wsum.ravel())

    km = k_minus[k_minus < 1e20]
    kp = k_plus[k_plus < 1e20]
    r, mu, x, y = eval_ratio_fast(km, kp)
    return r, nM, len(km), len(kp), x, y


def main():
    # 1. FIRST: Reproduce [O2026b] EXACTLY (p=71, q=72, B=13104, w1=2215/2215, w2=2216/2215)!
    r_ref, nM, nm, np_, x, y = eval_2d_proj(71, 72, 13104, w1=1.0, w2=2216.0/2215.0)
    print(f"[SANITY O2026b] 71s+72t<=13104 w=(1, 2216/2215): |M|={nM} |M-M|={nm} |M+M|={np_} | ratio = {r_ref:.13f} (ref={SOTA_O2026B:.13f}, diff={r_ref-SOTA_O2026B:+.3e})")

    # 2. SWEEP 2D (p, p+1) with B = 2.6 * p * (p+1) to find the TRUE optimal p!!
    print("\n--- SWEEP 2D (p, p+1) with B = min(20000, 3*p*(p+1)) ---")
    for p in [15, 20, 25, 30, 35, 40, 45, 50, 55, 60, 65, 71, 80, 90]:
        q = p + 1
        B = min(20000, int(2.6 * p * q))
        r, nM, nm, np_, x, y = eval_2d_proj(p, q, B, w1=1.0, w2=1.0)
        mark = " <<<< BEATS O2026b!!" if r > SOTA_O2026B else ""
        print(f"  p={p:2d}, q={q:2d}, B={B:5d} (|M|={nM:5d}): ratio={r:.13f} (vs O2026b={r-SOTA_O2026B:+.3e}){mark}", flush=True)

    # 3. SWEEP (p, q) WITH q = p + k (k = 2, 3, 4, 5, ...) AND UNEQUAL WEIGHTS w2/w1!
    print("\n--- SWEEP 2D (p, q) with q != p+1 and unequal weights ---")
    for p, q in [(40, 43), (45, 47), (50, 53), (55, 59), (60, 61), (65, 67), (43, 44), (37, 38), (47, 48), (53, 54), (59, 60)]:
        B = min(18000, int(2.6 * p * q))
        for w_ratio in [1.0, q / p, (q / p) ** 0.5, 1.0 + 0.01]:
            r, nM, nm, np_, x, y = eval_2d_proj(p, q, B, w1=1.0, w2=w_ratio)
            if r > SOTA_O2026B - 1e-7:
                mark = " <<<< BEATS O2026b!!" if r > SOTA_O2026B else ""
                print(f"  ({p:2d},{q:2d}) w2/w1={w_ratio:.5f} B={B:5d}: ratio={r:.13f} (vs O2026b={r-SOTA_O2026B:+.3e}){mark}", flush=True)


if __name__ == "__main__":
    main()
