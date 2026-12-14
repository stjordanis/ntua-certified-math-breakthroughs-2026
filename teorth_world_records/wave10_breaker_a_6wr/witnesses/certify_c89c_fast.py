"""
FAST MULTIPROCESSED ZERO-FLOAT CRT CERTIFIER FOR C_89c (K_6 Ramsey Multiplicity UB)
Runs all primes in parallel across CPU cores (~15s total for full exact polynomial + full 32-x0 verification!).
"""
import itertools, json, time
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction
from pathlib import Path
import numpy as np
import mpmath as mp

def Q4(v):
    return ((v & 1) | ((v >> 1) & 1)) ^ (((v >> 3) & 1) & (1 - ((v >> 2) & 1)))

F4 = [1, 3, 6, 14]
F4_set = set(F4)

def psi4(v, dv):
    v1, v2, v3 = (v >> 1) & 1, (v >> 2) & 1, (v >> 3) & 1
    if dv == 1: return v1
    if dv == 3: return 0
    if dv == 6: return v1 ^ v2 ^ v3
    if dv == 14: return v1 ^ v2
    raise ValueError(dv)

def build_iso_groups():
    edges = [(i, j) for i in range(6) for j in range(i + 1, 6)]
    edge_idx_map = {}
    for idx, (i, j) in enumerate(edges):
        edge_idx_map[(i, j)] = idx; edge_idx_map[(j, i)] = idx
    def rref_sig(ws):
        pivots = []; res = []
        for w in ws:
            v = w; comb = 0
            for (bit, pvec, pmask) in pivots:
                if (v >> bit) & 1: v ^= pvec; comb ^= pmask
            if v != 0:
                idx = len(pivots); nm = 1 << idx; bit = v.bit_length() - 1
                pivots.append((bit, v, comb ^ nm)); res.append(nm)
            else:
                res.append(comb)
        return tuple(res)
    orbit_counts = Counter()
    for w1 in range(8):
      for w2 in range(8):
        for w3 in range(8):
          for w4 in range(8):
            for w5 in range(8):
              orbit_counts[rref_sig((w1, w2, w3, w4, w5))] += 1
    pair_weights = Counter()
    for sig, mult in orbit_counts.items():
        w = (0,) + sig
        dw = [w[i] ^ w[j] for (i, j) in edges]
        m_eq = 0; neq_idxs = []
        for e_idx, d in enumerate(dw):
            if d == 0: m_eq |= (1 << e_idx)
            else: neq_idxs.append(e_idx)
        k_neq = len(neq_idxs)
        e_vec = [(dw[e] << (3 * edges[e][0])) | (dw[e] << (3 * edges[e][1])) for e in neq_idxs]
        half = k_neq // 2
        left_map = {}
        for sub in range(1 << half):
            xv = 0; mask = 0
            for b in range(half):
                if (sub >> b) & 1: xv ^= e_vec[b]; mask |= (1 << neq_idxs[b])
            left_map.setdefault(xv, []).append(mask)
        rl = k_neq - half
        for sub in range(1 << rl):
            xv = 0; mask = 0
            for b in range(rl):
                if (sub >> b) & 1: xv ^= e_vec[half + b]; mask |= (1 << neq_idxs[half + b])
            if xv in left_map:
                for lm in left_map[xv]:
                    pair_weights[(m_eq, lm | mask)] += mult
    perm_edge_tables = [[edge_idx_map[(p[i], p[j])] for (i, j) in edges] for p in itertools.permutations(range(6))]
    iso_weights = Counter()
    for (m_eq, S), wt in pair_weights.items():
        best = (m_eq, S)
        for tab in perm_edge_tables:
            ne = 0; ns = 0
            for e in range(15):
                te = tab[e]
                if (m_eq >> e) & 1: ne |= (1 << te)
                if (S >> e) & 1: ns |= (1 << te)
            if (ne, ns) < best: best = (ne, ns)
        iso_weights[best] += wt
    iso_groups = {}
    for (m_eq, S), wt in iso_weights.items():
        et = [1 if ((m_eq >> e) & 1) else (2 if ((S >> e) & 1) else 0) for e in range(15)]
        l_id = et[0]*9 + et[1]*3 + et[5]
        u3_id = et[2]*9 + et[6]*3 + et[9]
        u4_id = et[3]*9 + et[7]*3 + et[10]
        u5_id = et[4]*9 + et[8]*3 + et[11]
        t34, t35, t45 = et[12], et[13], et[14]
        iso_groups.setdefault((u4_id, t34, t45), []).append((l_id, u3_id, u5_id, t35, int(wt)))
    return iso_groups

_ISO_GROUPS = None
def _init_worker(ig):
    global _ISO_GROUPS
    _ISO_GROUPS = ig

def _eval_one_task(args):
    p_num, p_den, P, x0_subset = args
    N = 32
    D = p_den % P
    S2 = (2 * p_den) % P
    p2 = (2 * p_num) % P
    A = np.zeros((N, N), dtype=np.int64)
    Mp = np.full((N, N), D, dtype=np.int64)
    Mm = np.zeros((N, N), dtype=np.int64)
    for x in range(N):
        vx, ax = x >> 1, x & 1
        for y in range(N):
            vy, ay = y >> 1, y & 1
            dv = vx ^ vy
            q = Q4(dv)
            da_eff = ax ^ ay ^ (psi4(vx, dv) if dv in F4_set else 0)
            Mm[x, y] = D if q == 1 else (P - D) % P
            if q == 0: A[x, y] = 0
            elif dv not in F4_set: A[x, y] = S2
            else: A[x, y] = p2 if da_eff == 1 else S2

    res_by_color = []
    for is_blue in (False, True):
        mats = [(S2 - Mp) % P, (S2 - A) % P, (-Mm) % P] if is_blue else [Mp, A, Mm]
        vals = []
        for x0 in x0_subset:
            U_all = [None] * 27; L_all = [None] * 27
            for t0 in range(3):
                m0_y = mats[t0][x0]
                for t1 in range(3):
                    m01_y = (mats[t1][:, None, :] * m0_y[None, None, :]) % P
                    l01 = (mats[t0][x0][:, None] * mats[t1][x0][None, :]) % P
                    for t2 in range(3):
                        idx = t0 * 9 + t1 * 3 + t2
                        U_all[idx] = ((m01_y * mats[t2][None, :, :]) % P).reshape(N * N, N)
                        L_all[idx] = ((l01 * mats[t2]) % P).reshape(N * N)
            acc = 0
            for (u4_id, t34, t45), group in _ISO_GROUPS.items():
                U4 = U_all[u4_id]
                Q = np.matmul((U4[:, None, :] * mats[t34][None, :, :]) % P, mats[t45]) % P
                for (l_id, u3_id, u5_id, t35, wt) in group:
                    Qm = (Q * mats[t35][None, :, :]) % P
                    v = np.matmul(Qm, U_all[u5_id][:, :, None]).squeeze(-1) % P
                    inner = np.sum((v * U_all[u3_id]) % P, axis=-1) % P
                    s_grp = int(np.sum((L_all[l_id] * inner) % P)) % P
                    acc = (acc + (wt % P) * s_grp) % P
            vals.append(acc)
        res_by_color.append(vals)
    return res_by_color

def is_prime(n):
    if n < 2 or n % 2 == 0: return n == 2
    d = 3
    while d * d <= n:
        if n % d == 0: return False
        d += 2
    return True

def crt_reconstruct(residues, primes):
    M = 1
    for p in primes: M *= p
    x = 0
    for r, p in zip(residues, primes):
        Mi = M // p
        x = (x + r * Mi * pow(Mi, -1, p)) % M
    return x, M

if __name__ == "__main__":
    t0 = time.time()
    ig = build_iso_groups()
    print(f"Built {len(ig)} Q-groups in {time.time()-t0:.2f}s", flush=True)

    PRIMES = []
    cand = (1 << 27) - 1
    while len(PRIMES) < 18:
        if is_prime(cand): PRIMES.append(cand)
        cand -= 2

    def eval_exact_parallel(pool, p_num, p_den, full_32=False):
        max_raw = 2 * (8**5) * (32**6) * ((2 * max(abs(p_num), p_den))**15)
        n_rec = 1
        prod_P = 1
        while prod_P <= 2 * max_raw:
            prod_P *= PRIMES[n_rec - 1]
            n_rec += 1
        n_rec -= 1
        rec_primes = PRIMES[:n_rec]
        chk_primes = PRIMES[n_rec:n_rec + 2]
        use_primes = rec_primes + chk_primes
        if not full_32:
            tasks = [(p_num, p_den, P, [0]) for P in use_primes]
            outs = list(pool.map(_eval_one_task, tasks))
            res_all = [((32 * o[0][0] + 32 * o[1][0]) % P) for o, P in zip(outs, use_primes)]
        else:
            # Shard 32 x0 across workers (4 x0 per task) for each prime!
            tasks = [(p_num, p_den, P, list(range(s, s + 4))) for P in use_primes for s in range(0, 32, 4)]
            outs = list(pool.map(_eval_one_task, tasks))
            res_all = []
            idx = 0
            for P in use_primes:
                c0_vals = []; c1_vals = []
                for _ in range(8):
                    o = outs[idx]; idx += 1
                    c0_vals.extend(o[0]); c1_vals.extend(o[1])
                assert all(v == c0_vals[0] for v in c0_vals) and all(v == c1_vals[0] for v in c1_vals)
                res_all.append((sum(c0_vals) + sum(c1_vals)) % P)
        val, M = crt_reconstruct(res_all[:n_rec], rec_primes)
        for rc, Pc in zip(res_all[n_rec:], chk_primes):
            assert val % Pc == rc, f"Check prime {Pc} failed!"
        return Fraction(val, (8**5) * (32**6) * ((2 * p_den)**15))

    PAR_EXACT = Fraction(291642684592835492281149, 6451130939727446197512699904)
    with ProcessPoolExecutor(max_workers=12, initializer=_init_worker, initargs=(ig,)) as pool:
        t1 = time.time()
        c6_par = eval_exact_parallel(pool, 49, 113, full_32=False)
        assert c6_par == PAR_EXACT
        print(f"Step 1 [Par2026] calibration PASSED in {time.time()-t1:.2f}s (BIT-FOR-BIT EXACT!)", flush=True)

        # Step 2: 16 exact rational points p = k/15 in [0, 1] (all matrix entries non-negative, ZERO sign wrap!)
        t2 = time.time()
        pts = [Fraction(k, 15) for k in range(16)]
        vals = [eval_exact_parallel(pool, k, 15, full_32=False) for k in range(16)]
        print(f"Step 2 (16 exact points in [0,1]) done in {time.time()-t2:.2f}s", flush=True)

        def poly_mul(a, b):
            res = [Fraction(0)] * (len(a) + len(b) - 1)
            for i, ai in enumerate(a):
                for j, bj in enumerate(b): res[i + j] += ai * bj
            return res
        def poly_add(a, b):
            res = [Fraction(0)] * max(len(a), len(b))
            for i, v in enumerate(a): res[i] += v
            for i, v in enumerate(b): res[i] += v
            return res

        dd = list(vals); nc = [dd[0]]
        for order in range(1, len(pts)):
            dd = [(dd[i + 1] - dd[i]) / (pts[i + order] - pts[i]) for i in range(len(dd) - 1)]
            nc.append(dd[0])
        poly = [Fraction(0)]; basis = [Fraction(1)]
        for k, c in enumerate(nc):
            if c != 0: poly = poly_add(poly, [c * b for b in basis])
            basis = poly_mul(basis, [-pts[k], Fraction(1)])
        while len(poly) > 1 and poly[-1] == 0: poly.pop()
        deg = len(poly) - 1
        print(f"EXACT DEGREE OF f_Par(p) = {deg}", flush=True)
        for k, ck in enumerate(poly):
            print(f"  c_{k:2d} = {ck}", flush=True)

        def eval_poly(poly, x):
            acc = Fraction(0)
            for c in reversed(poly): acc = acc * x + c
            return acc
        assert eval_poly(poly, Fraction(49, 113)) == PAR_EXACT

        mp.mp.dps = 60
        def df_mp(x):
            acc = mp.mpf(0)
            for k in range(len(poly) - 1, 0, -1):
                c = poly[k]; acc = acc * x + mp.mpf(k * c.numerator) / mp.mpf(c.denominator)
            return acc
        def d2f_mp(x):
            acc = mp.mpf(0)
            for k in range(len(poly) - 1, 1, -1):
                c = poly[k]; acc = acc * x + mp.mpf(k * (k - 1) * c.numerator) / mp.mpf(c.denominator)
            return acc
        p_cur = mp.mpf('0.43365')
        for _ in range(15): p_cur = p_cur - df_mp(p_cur) / d2f_mp(p_cur)
        print(f"\nExact minimizer p* = {mp.nstr(p_cur, 50)}", flush=True)
        p_rat = Fraction(int(mp.nint(p_cur * 10**18)), 10**18).limit_denominator(20000)
        c6_star_poly = eval_poly(poly, p_rat)
        print(f"Clean exact rational p* = {p_rat.numerator}/{p_rat.denominator}", flush=True)

        # Step 3: FULL SYMMETRY-FREE (ALL 32 x0) exact CRT verification at BOTH 49/113 AND p_rat!
        t3 = time.time()
        c6_par_32 = eval_exact_parallel(pool, 49, 113, full_32=True)
        assert c6_par_32 == PAR_EXACT
        c6_star_32 = eval_exact_parallel(pool, p_rat.numerator, p_rat.denominator, full_32=True)
        assert c6_star_32 == c6_star_poly
        print(f"Step 3 FULL SYMMETRY-FREE (ALL 32 x0) exact CRT PASSED for BOTH in {time.time()-t3:.2f}s!", flush=True)

    diff = PAR_EXACT - c6_star_32
    assert diff > 0
    print("\n========================================================================", flush=True)
    print(f"NEW CERTIFIED WORLD RECORD FOR C_89c (UN-ASTERISKED MAIN TABLE!!):", flush=True)
    print(f"  [Par2026] p = 49/113:   {mp.nstr(mp.mpf(PAR_EXACT.numerator)/PAR_EXACT.denominator * 16384, 24)} * 2^-14", flush=True)
    print(f"  OUR NEW   p = {p_rat}:  {mp.nstr(mp.mpf(c6_star_32.numerator)/c6_star_32.denominator * 16384, 24)} * 2^-14", flush=True)
    print(f"  STRICT IMPROVEMENT:    -{mp.nstr(mp.mpf(diff.numerator)/diff.denominator * 16384, 12)} * 2^-14", flush=True)
    print(f"  EXACT FRACTION:         {c6_star_32.numerator} / {c6_star_32.denominator}", flush=True)
    print(f"  DECIMAL VALUE:          {mp.nstr(mp.mpf(c6_star_32.numerator)/c6_star_32.denominator, 30)}", flush=True)
    print("========================================================================", flush=True)

    out = {
        "p_par": "49/113",
        "c6_par_num": str(PAR_EXACT.numerator),
        "c6_par_den": str(PAR_EXACT.denominator),
        "p_star_num": p_rat.numerator,
        "p_star_den": p_rat.denominator,
        "c6_star_num": str(c6_star_32.numerator),
        "c6_star_den": str(c6_star_32.denominator),
        "margin_num": str(diff.numerator),
        "margin_den": str(diff.denominator),
        "poly_degree": deg,
        "poly_coeffs": [[str(c.numerator), str(c.denominator)] for c in poly],
        "primes_used": PRIMES,
    }
    Path(r"[REDACTED_LOCAL_PATH]").write_text(json.dumps(out, indent=2))
