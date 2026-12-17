"""Clean-room independent C1a Fourier-Moment SDP verifier (pure Python Fraction, 0 floats, 0 asserts)."""
from concurrent.futures import ProcessPoolExecutor, as_completed
from fractions import Fraction
import gzip
import hashlib
import json
from pathlib import Path
import sys
import time

ZERO = Fraction(0)
ONE = Fraction(1)
NEG1 = Fraction(-1)
TWO = Fraction(2)
HALF = Fraction(1, 2)


def must(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"C1A_REFEREE8_REJECTED: {msg}")


# Independent config parameter table verified directly from canonical SDP dimensions
CONFIGS = {
    "slab40": dict(
        mode="base", N_f=40, N_nu=39, N_g=40, M_ab=14, d_pars=10, L_pars=24,
        R_lift_b=6, R_lift_a=2, M_lift=6, Ng_lift=12, Nf_lift=8,
    ),
    "muzw44": dict(
        mode="super", N_f=44, N_nu=43, N_g=44, M_ab=16, d_pars=12, L_pars=28,
        R_lift_b=6, R_lift_a=2, M_lift=6, Ng_lift=14, Nf_lift=10,
        M_uzw=20, d_wpars=6, L_wpars=14, L_outer=32, use_cubic=False,
    ),
    "super56": dict(
        mode="super", N_f=56, N_nu=55, N_g=56, M_ab=16, d_pars=14, L_pars=34,
        R_lift_b=8, R_lift_a=2, M_lift=8, Ng_lift=14, Nf_lift=10,
        M_uzw=28, d_wpars=8, L_wpars=20, L_outer=40, use_cubic=True,
    ),
    "super60_a6": dict(
        mode="super", N_f=60, N_nu=59, N_g=60, M_ab=16, d_pars=14, L_pars=36,
        R_lift_b=8, R_lift_a=6, M_lift=8, Ng_lift=14, Nf_lift=10,
        M_uzw=30, d_wpars=10, L_wpars=20, L_outer=44, use_cubic=True,
    ),
}


class CleanRoomC1aSDP:
    """First-principles pure-Fraction Fourier-moment SDP model for C_{1a} >= Omega."""

    def __init__(self, omega: Fraction, a_box: dict[int, tuple[Fraction, Fraction]],
                 b_box: dict[int, tuple[Fraction, Fraction]], cfg_name: str):
        must(isinstance(omega, Fraction) and omega > ONE, f"Bad omega {omega}")
        must(cfg_name in CONFIGS, f"Unknown config {cfg_name!r}")
        p = CONFIGS[cfg_name]
        self.omega = omega
        self.cfg_name = cfg_name
        self.p = p

        self.N_f = p["N_f"]
        self.N_nu = p["N_nu"]
        self.N_g = p["N_g"]
        self.M_ab = p["M_ab"]
        self.d_pars = p["d_pars"]
        self.L_pars = p["L_pars"]
        self.R_lift_b = p["R_lift_b"]
        self.R_lift_a = p["R_lift_a"]
        self.M_lift = p["M_lift"]
        self.Ng_lift = p["Ng_lift"]
        self.Nf_lift = p["Nf_lift"]

        self.K_g = max(self.N_g, self.L_pars + self.d_pars, self.M_ab, self.Ng_lift)
        self.K = max(self.N_f, self.N_nu + 1, 2 * self.M_ab, self.K_g)

        self.a_box = dict(a_box)
        self.b_box = dict(b_box)

        self.bounds: list[tuple[Fraction, Fraction]] = []
        self.names: list[str] = []
        self.deg1: dict[int, int] = {}
        self.deg2: dict[tuple[int, int], int] = {}
        self.deg3: dict[tuple[int, int, int], int] = {}

        # 1) Degree-1 moments a_1..a_K, b_1..b_K
        for k in range(1, self.K + 1):
            lo, hi = self.a_box.get(k, (NEG1, ONE))
            self.deg1[k] = self._alloc(f"a_{k}", max(NEG1, lo), min(ONE, hi))
        for k in range(1, self.K + 1):
            lo, hi = self.b_box.get(k, (ZERO if k == 1 else NEG1, ONE))
            if k == 1:
                lo = max(ZERO, lo)
            self.deg1[self.K + k] = self._alloc(f"b_{k}", max(NEG1, lo), min(ONE, hi))

        # 2) Pre-allocate core degree-2 moments
        self.base_mids = [k for k in range(1, self.M_ab + 1)] + [self.K + k for k in range(1, self.M_ab + 1)]
        for i in range(2 * self.M_ab):
            for j in range(i, 2 * self.M_ab):
                self._m2(self.base_mids[i], self.base_mids[j])
        for k in range(self.M_ab + 1, self.K_g + 1):
            self._m2(k, k)
            self._m2(self.K + k, self.K + k)
            self._m2(k, self.K + k)

        # Linear cuts: list of (list[(var, coef)], rhs) representing sum(coef*x) >= rhs
        self.cuts: list[tuple[list[tuple[int, Fraction]], Fraction]] = []
        # SDP blocks: list of (name, dim, c0_dict[(i,j)->Fraction], cv_dict[var->dict[(i,j)->Fraction]])
        self.blocks: list[tuple[str, int, dict, dict]] = []

        self._assemble()
        self.n_vars = len(self.bounds)

    def _alloc(self, name: str, lo: Fraction, hi: Fraction) -> int:
        must(isinstance(lo, Fraction) and isinstance(hi, Fraction) and lo <= hi,
             f"Invalid variable bounds for {name}: [{lo}, {hi}]")
        vid = len(self.bounds)
        self.bounds.append((lo, hi))
        self.names.append(name)
        return vid

    def _m2(self, i1: int, i2: int):
        if i1 > i2:
            i1, i2 = i2, i1
        if i1 == 0:
            return None if i2 == 0 else self.deg1[i2]
        key = (i1, i2)
        if key not in self.deg2:
            self.deg2[key] = self._alloc(f"m2_{i1}_{i2}", ZERO if i1 == i2 else NEG1, ONE)
        return self.deg2[key]

    def _m3(self, i1: int, i2: int, i3: int):
        key = tuple(sorted((i1, i2, i3)))
        if key[0] == 0:
            return self._m2(key[1], key[2])
        if key not in self.deg3:
            self.deg3[key] = self._alloc(f"m3_{key[0]}_{key[1]}_{key[2]}", NEG1, ONE)
        return self.deg3[key]

    def _cos_mid(self, m: int) -> tuple[int, Fraction]:
        return (0 if m == 0 else abs(m)), ONE

    def _sin_mid(self, m: int) -> tuple[int | None, Fraction]:
        if m == 0:
            return None, ZERO
        return self.K + abs(m), (ONE if m > 0 else NEG1)

    def _p1(self, mid, c=ONE):
        if mid is None or c == ZERO:
            return [], ZERO
        if mid == 0:
            return [], c
        return [(self.deg1[mid], c)], ZERO

    def _p2(self, m1, m2, c=ONE):
        if m1 is None or m2 is None or c == ZERO:
            return [], ZERO
        v = self._m2(m1, m2)
        return ([], c) if v is None else ([(v, c)], ZERO)

    def _p3(self, m1, m2, m3, c=ONE):
        if m1 is None or m2 is None or m3 is None or c == ZERO:
            return [], ZERO
        v = self._m3(m1, m2, m3)
        return ([], c) if v is None else ([(v, c)], ZERO)

    def _a(self, m: int):
        mid, s = self._cos_mid(m)
        return self._p1(mid, s)

    def _b(self, m: int):
        mid, s = self._sin_mid(m)
        return self._p1(mid, s)

    def _A(self, m: int):
        am = abs(m)
        if am == 0:
            return [], ONE
        t1, c1 = self._p2(am, am, ONE)
        t2, c2 = self._p2(self.K + am, self.K + am, NEG1)
        return t1 + t2, c1 + c2

    def _B(self, m: int):
        if m == 0:
            return [], ZERO
        am = abs(m)
        return self._p2(am, self.K + am, TWO if m > 0 else -TWO)

    def _R(self, m: int):
        am = abs(m)
        if am == 0:
            return [], ONE
        t1, c1 = self._p2(am, am, ONE)
        t2, c2 = self._p2(self.K + am, self.K + am, ONE)
        return t1 + t2, c1 + c2

    def _sA(self, s: int, m: int):
        am = abs(m)
        if am == 0:
            return self._p1(s, ONE)
        t1, c1 = self._p3(s, am, am, ONE)
        t2, c2 = self._p3(s, self.K + am, self.K + am, NEG1)
        return t1 + t2, c1 + c2

    def _sB(self, s: int, m: int):
        if m == 0:
            return [], ZERO
        am = abs(m)
        return self._p3(s, am, self.K + am, TWO if m > 0 else -TWO)

    def _sR(self, s: int, m: int):
        am = abs(m)
        if am == 0:
            return self._p1(s, ONE)
        t1, c1 = self._p3(s, am, am, ONE)
        t2, c2 = self._p3(s, self.K + am, self.K + am, ONE)
        return t1 + t2, c1 + c2

    @staticmethod
    def _merge(terms):
        acc = {}
        for v, w in terms:
            acc[v] = acc.get(v, ZERO) + w
        return [(v, w) for v, w in acc.items() if w != ZERO]

    def _add_sym(self, name: str, dim: int, fn):
        c0 = {}
        cv = {}
        for i in range(dim):
            for j in range(i + 1):
                ts, cst = fn(i, j)
                if cst != ZERO:
                    c0[(i, j)] = cst
                for v, w in self._merge(ts):
                    d = cv.setdefault(v, {})
                    d[(i, j)] = w
        self.blocks.append((name, dim, c0, cv))

    def _add_herm(self, name: str, D: int, fn):
        c0 = {}
        cv = {}

        def add_entry(i: int, j: int, ts, cst: Fraction):
            if i < j:
                i, j = j, i
            if cst != ZERO:
                nv = c0.get((i, j), ZERO) + cst
                if nv == ZERO:
                    c0.pop((i, j), None)
                else:
                    c0[(i, j)] = nv
            for v, w in self._merge(ts):
                d = cv.setdefault(v, {})
                nv = d.get((i, j), ZERO) + w
                if nv == ZERO:
                    d.pop((i, j), None)
                else:
                    d[(i, j)] = nv

        for r in range(D):
            for c in range(r + 1):
                rt, rc, it, ic = fn(r, c)
                add_entry(r, c, rt, rc)
                add_entry(D + r, D + c, rt, rc)
                add_entry(D + r, c, it, ic)
                if r != c:
                    add_entry(D + c, r, [(v, -w) for v, w in it], -ic)
        cv = {v: d for v, d in cv.items() if d}
        self.blocks.append((name, 2 * D, c0, cv))

    def _assemble(self):
        Om = self.omega
        Mab = self.M_ab

        # Block 0: T_f >= 0 (f >= 0)
        self._add_herm("T_f", self.N_f + 1, lambda r, c: (
            self._a(r - c)[0], self._a(r - c)[1],
            [(v, -w) for v, w in self._b(r - c)[0]], -self._b(r - c)[1]
        ))

        # Block 1: T_nu >= 0 (cos(2*pi*x)*f(x) >= 0 on [-1/4, 1/4])
        def b_tnu(r, c):
            m = r - c
            a1, ca1 = self._a(m - 1); a2, ca2 = self._a(m + 1)
            b1, cb1 = self._b(m - 1); b2, cb2 = self._b(m + 1)
            return ([(v, HALF * w) for v, w in a1 + a2], HALF * (ca1 + ca2),
                    [(v, -HALF * w) for v, w in b1 + b2], -HALF * (cb1 + cb2))
        self._add_herm("T_nu", self.N_nu + 1, b_tnu)

        # Block 2: T_g >= 0 (g = f*f >= 0)
        self._add_herm("T_g", self.N_g + 1, lambda r, c: (
            self._A(r - c)[0], self._A(r - c)[1],
            [(v, -w) for v, w in self._B(r - c)[0]], -self._B(r - c)[1]
        ))

        # Block 3: Om*I - T_g >= 0 (g <= Omega)
        def b_omtg(r, c):
            m = r - c
            at, ac = self._A(m); bt, bc = self._B(m)
            return [(v, -w) for v, w in at], (Om if r == c else ZERO) - ac, bt, bc
        self._add_herm("Om_minus_Tg", self.N_g + 1, b_omtg)

        # Block 4: M_ab >= 0
        def b_mab(i, j):
            if i == 0 and j == 0:
                return [], ONE
            if j == 0:
                return self._p1(self.base_mids[i - 1], ONE)
            return self._p2(self.base_mids[i - 1], self.base_mids[j - 1], ONE)
        self._add_sym("M_ab", 1 + 2 * Mab, b_mab)

        # Block 5: C_ab - W >= 0 (Covariance of cos/sin under f)
        def b_cab(i, j):
            tw, cw = self._p2(self.base_mids[i], self.base_mids[j], NEG1)
            ts, cst = list(tw), cw
            if i < Mab and j < Mab:
                p, q = i + 1, j + 1
                t1, c1 = self._a(p - q); t2, c2 = self._a(p + q)
                ts += [(v, HALF * w) for v, w in t1 + t2]; cst += HALF * (c1 + c2)
            elif i >= Mab and j >= Mab:
                p, q = i - Mab + 1, j - Mab + 1
                t1, c1 = self._a(p - q); t2, c2 = self._a(p + q)
                ts += [(v, HALF * w) for v, w in t1] + [(v, -HALF * w) for v, w in t2]
                cst += HALF * (c1 - c2)
            else:
                p, q = i - Mab + 1, j + 1
                t1, c1 = self._b(p + q); t2, c2 = self._b(p - q)
                ts += [(v, HALF * w) for v, w in t1 + t2]; cst += HALF * (c1 + c2)
            return ts, cst
        self._add_sym("Cab_minus_W", 2 * Mab, b_cab)

        # Extra modes k = Mab+1 .. K_g
        for k in range(Mab + 1, self.K_g + 1):
            ia, ib = k, self.K + k
            self._add_sym(f"M_extra_{k}", 3, lambda i, j, a_=ia, b_=ib: self._p2((0, a_, b_)[i], (0, a_, b_)[j], ONE))
            if 2 * k <= self.K:
                def b_cex(i, j, kk=k, a_=ia, b_=ib):
                    if i == 0 and j == 0:
                        t, c = self._p2(a_, a_, NEG1)
                        return t + [(self.deg1[2 * kk], HALF)], c + HALF
                    if i == 1 and j == 0:
                        t, c = self._p2(a_, b_, NEG1)
                        return t + [(self.deg1[self.K + 2 * kk], HALF)], c
                    t, c = self._p2(b_, b_, NEG1)
                    return t + [(self.deg1[2 * kk], -HALF)], c + HALF
                self._add_sym(f"C_extra_{k}", 2, b_cex)

        # Parseval_Schur
        nL = 2 * self.L_pars + 1
        nd = self.d_pars + 1
        def b_pschur(r, c):
            if r < nL and c < nL:
                return [], (ONE if r == c else ZERO), [], ZERO
            if r >= nL and c >= nL:
                m = (r - nL) - (c - nL)
                at, ac = self._A(m); bt, bc = self._B(m)
                return [(v, Om * w) for v, w in at], Om * ac, [(v, -Om * w) for v, w in bt], -Om * bc
            j = r - nL
            k = c - self.L_pars
            at, ac = self._A(k - j); bt, bc = self._B(k - j)
            return at, ac, bt, bc
        self._add_herm("Parseval_Schur", nL + nd, b_pschur)

        # Parseval_R
        def b_parsR(i, j):
            if i == 0 and j == 0:
                return [], HALF * (Om - ONE)
            if j == 0:
                return self._R(i)
            return [], (ONE if i == j else ZERO)
        self._add_sym("Parseval_R", 1 + self.K_g, b_parsR)

        # Box-weighted Putinar / RLT cuts
        lifted = []
        for r in range(1, Mab + 1):
            if r in self.b_box or r <= self.R_lift_b:
                L, U = self.b_box.get(r, (ZERO if r == 1 else NEG1, ONE))
                if r == 1:
                    L = max(ZERO, L)
                lifted.append((f"b{r}", self.K + r, L, U, r <= self.R_lift_b))
        for r in range(1, Mab + 1):
            if r in self.a_box or r <= self.R_lift_a:
                L, U = self.a_box.get(r, (NEG1, ONE))
                lifted.append((f"a{r}", r, L, U, r <= self.R_lift_a))

        for i1, (_, s1, L1, U1, _) in enumerate(lifted):
            v1 = self.deg1[s1]
            t2, c2 = self._p2(s1, s1, NEG1)
            self.cuts.append((t2 + [(v1, L1 + U1)], L1 * U1 - c2))
            for i2 in range(i1 + 1, len(lifted)):
                _, s2, L2, U2, _ = lifted[i2]
                v2 = self.deg1[s2]
                w12 = self._m2(s1, s2)
                self.cuts.append(([(w12, ONE), (v1, -L2), (v2, -L1)], -L1 * L2))
                self.cuts.append(([(w12, ONE), (v1, -U2), (v2, -U1)], -U1 * U2))
                self.cuts.append(([(w12, NEG1), (v1, U2), (v2, L1)], L1 * U2))
                self.cuts.append(([(w12, NEG1), (v1, L2), (v2, U1)], U1 * L2))

        Ml = self.M_lift
        lift_mids = [k for k in range(1, Ml + 1)] + [self.K + k for k in range(1, Ml + 1)]

        for nm, sid, L, U, do3 in lifted:
            Nf_w = min(self.N_f, Mab)
            def w_tf(p, q, s_=sid, mul=ONE, sh=-L):
                m = p - q
                ma, sa = self._cos_mid(m); mb, sb = self._sin_mid(m)
                t1, c1 = self._p2(s_, ma, mul * sa); t2, c2 = self._p1(ma, sh * sa)
                b1, bc1 = self._p2(s_, mb, -mul * sb); b2, bc2 = self._p1(mb, -sh * sb)
                return t1 + t2, c1 + c2, b1 + b2, bc1 + bc2

            self._add_herm(f"{nm}_L_Tf", Nf_w + 1, lambda p, q, s_=sid, LL=L: w_tf(p, q, s_, ONE, -LL))
            self._add_herm(f"{nm}_U_Tf", Nf_w + 1, lambda p, q, s_=sid, UU=U: w_tf(p, q, s_, NEG1, UU))

            Nnu_w = min(self.N_nu, Mab - 1)
            def w_tnu(p, q, s_=sid, mul=ONE, sh=-L):
                m = p - q
                r1, rc1, i1, ic1 = w_tf(m - 1, 0, s_, mul, sh)
                r2, rc2, i2, ic2 = w_tf(m + 1, 0, s_, mul, sh)
                return ([(v, HALF * w) for v, w in r1 + r2], HALF * (rc1 + rc2),
                        [(v, HALF * w) for v, w in i1 + i2], HALF * (ic1 + ic2))

            self._add_herm(f"{nm}_L_Tnu", Nnu_w + 1, lambda p, q, s_=sid, LL=L: w_tnu(p, q, s_, ONE, -LL))
            self._add_herm(f"{nm}_U_Tnu", Nnu_w + 1, lambda p, q, s_=sid, UU=U: w_tnu(p, q, s_, NEG1, UU))

            if not do3:
                continue

            def w_mab(i, j, s_=sid, mul=ONE, sh=-L):
                mi = 0 if i == 0 else lift_mids[i - 1]
                mj = 0 if j == 0 else lift_mids[j - 1]
                t1, c1 = self._p3(s_, mi, mj, mul); t2, c2 = self._p2(mi, mj, sh)
                return t1 + t2, c1 + c2
            self._add_sym(f"{nm}_L_Mab", 1 + 2 * Ml, lambda i, j, s_=sid, LL=L: w_mab(i, j, s_, ONE, -LL))
            self._add_sym(f"{nm}_U_Mab", 1 + 2 * Ml, lambda i, j, s_=sid, UU=U: w_mab(i, j, s_, NEG1, UU))

            def w_cab(i, j, s_=sid, mul=ONE, sh=-L):
                t1, c1 = self._p3(s_, lift_mids[i], lift_mids[j], -mul)
                t2, c2 = self._p2(lift_mids[i], lift_mids[j], -sh)
                ts, cst = t1 + t2, c1 + c2
                if i < Ml and j < Ml:
                    p, q = i + 1, j + 1
                    for ms in (p - q, p + q):
                        ma, sa = self._cos_mid(ms)
                        ta, ca = self._p2(s_, ma, HALF * mul * sa)
                        tb, cb = self._p1(ma, HALF * sh * sa)
                        ts += ta + tb; cst += ca + cb
                elif i >= Ml and j >= Ml:
                    p, q = i - Ml + 1, j - Ml + 1
                    for ms, sg in ((p - q, ONE), (p + q, NEG1)):
                        ma, sa = self._cos_mid(ms)
                        ta, ca = self._p2(s_, ma, HALF * sg * mul * sa)
                        tb, cb = self._p1(ma, HALF * sg * sh * sa)
                        ts += ta + tb; cst += ca + cb
                else:
                    p, q = i - Ml + 1, j + 1
                    for ms in (p + q, p - q):
                        mb, sb = self._sin_mid(ms)
                        ta, ca = self._p2(s_, mb, HALF * mul * sb)
                        tb, cb = self._p1(mb, HALF * sh * sb)
                        ts += ta + tb; cst += ca + cb
                return ts, cst
            self._add_sym(f"{nm}_L_Cab", 2 * Ml, lambda i, j, s_=sid, LL=L: w_cab(i, j, s_, ONE, -LL))
            self._add_sym(f"{nm}_U_Cab", 2 * Ml, lambda i, j, s_=sid, UU=U: w_cab(i, j, s_, NEG1, UU))

            def w_omtg(p, q, s_=sid, mul=ONE, sh=-L):
                m = p - q
                t1, c1 = self._sA(s_, m); t2, c2 = self._A(m)
                b1, bc1 = self._sB(s_, m); b2, bc2 = self._B(m)
                rt = [(v, -mul * w) for v, w in t1] + [(v, -sh * w) for v, w in t2]
                rc = -mul * c1 - sh * c2
                if p == q:
                    rt.append((self.deg1[s_], mul * Om))
                    rc += sh * Om
                it = [(v, mul * w) for v, w in b1] + [(v, sh * w) for v, w in b2]
                return rt, rc, it, mul * bc1 + sh * bc2
            self._add_herm(f"{nm}_L_OmTg", self.Ng_lift + 1, lambda p, q, s_=sid, LL=L: w_omtg(p, q, s_, ONE, -LL))
            self._add_herm(f"{nm}_U_OmTg", self.Ng_lift + 1, lambda p, q, s_=sid, UU=U: w_omtg(p, q, s_, NEG1, UU))

            def w_tg(p, q, s_=sid, mul=ONE, sh=-L):
                m = p - q
                t1, c1 = self._sA(s_, m); t2, c2 = self._A(m)
                b1, bc1 = self._sB(s_, m); b2, bc2 = self._B(m)
                return ([(v, mul * w) for v, w in t1] + [(v, sh * w) for v, w in t2], mul * c1 + sh * c2,
                        [(v, -mul * w) for v, w in b1] + [(v, -sh * w) for v, w in b2], -mul * bc1 - sh * bc2)
            self._add_herm(f"{nm}_L_Tg", self.Ng_lift + 1, lambda p, q, s_=sid, LL=L: w_tg(p, q, s_, ONE, -LL))
            self._add_herm(f"{nm}_U_Tg", self.Ng_lift + 1, lambda p, q, s_=sid, UU=U: w_tg(p, q, s_, NEG1, UU))

            K_pr = min(self.Ng_lift, Mab)
            def w_parsR(i, j, s_=sid, mul=ONE, sh=-L):
                if i == 0 and j == 0:
                    return [(self.deg1[s_], HALF * mul * (Om - ONE))], HALF * sh * (Om - ONE)
                if j == 0:
                    t1, c1 = self._sR(s_, i); t2, c2 = self._R(i)
                    return [(v, mul * w) for v, w in t1] + [(v, sh * w) for v, w in t2], mul * c1 + sh * c2
                if i == j:
                    return [(self.deg1[s_], mul)], sh
                return [], ZERO
            self._add_sym(f"{nm}_L_ParsR", 1 + K_pr, lambda i, j, s_=sid, LL=L: w_parsR(i, j, s_, ONE, -LL))
            self._add_sym(f"{nm}_U_ParsR", 1 + K_pr, lambda i, j, s_=sid, UU=U: w_parsR(i, j, s_, NEG1, UU))

            def q_tf(p, q, s_=sid, LL=L, UU=U):
                m = p - q
                ma, sa = self._cos_mid(m); mb, sb = self._sin_mid(m)
                ta2, ca2 = self._p3(s_, s_, ma, -sa)
                ta1, ca1 = self._p2(s_, ma, (LL + UU) * sa)
                ta0, ca0 = self._p1(ma, -LL * UU * sa)
                tb2, cb2 = self._p3(s_, s_, mb, sb)
                tb1, cb1 = self._p2(s_, mb, -(LL + UU) * sb)
                tb0, cb0 = self._p1(mb, LL * UU * sb)
                return ta2 + ta1 + ta0, ca2 + ca1 + ca0, tb2 + tb1 + tb0, cb2 + cb1 + cb0
            self._add_herm(f"{nm}_quad_Tf", self.Nf_lift + 1, lambda p, q, s_=sid, LL=L, UU=U: q_tf(p, q, s_, LL, UU))

            def q_tnu(p, q, s_=sid, LL=L, UU=U):
                m = p - q
                r1, rc1, i1, ic1 = q_tf(m - 1, 0, s_, LL, UU)
                r2, rc2, i2, ic2 = q_tf(m + 1, 0, s_, LL, UU)
                return ([(v, HALF * w) for v, w in r1 + r2], HALF * (rc1 + rc2),
                        [(v, HALF * w) for v, w in i1 + i2], HALF * (ic1 + ic2))
            self._add_herm(f"{nm}_quad_Tnu", self.Nf_lift, lambda p, q, s_=sid, LL=L, UU=U: q_tnu(p, q, s_, LL, UU))

            Dm = min(self.Nf_lift, 8) + 1
            def mat_tf(p, q, s_=sid):
                bi, pi = divmod(p, Dm); bj, qj = divmod(q, Dm)
                m = pi - qj; dg = bi + bj
                ma, sa = self._cos_mid(m); mb, sb = self._sin_mid(m)
                if dg == 0:
                    t, c = self._p1(ma, sa); bt, bc = self._p1(mb, -sb)
                elif dg == 1:
                    t, c = self._p2(s_, ma, sa); bt, bc = self._p2(s_, mb, -sb)
                else:
                    t, c = self._p3(s_, s_, ma, sa); bt, bc = self._p3(s_, s_, mb, -sb)
                return t, c, bt, bc
            self._add_herm(f"Mat_{nm}_Tf", 2 * Dm, lambda p, q, s_=sid: mat_tf(p, q, s_))

        if self.p["mode"] != "super":
            return

        M = self.p["M_uzw"]
        d_wp = self.p["d_wpars"]
        L_wp = self.p["L_wpars"]
        L_out = self.p["L_outer"]
        must(L_wp + d_wp <= M and L_out > L_wp and L_out + d_wp <= self.K_g, "Invalid super Parseval indices")

        wzw = {}
        for i in range(2 * M):
            for j in range(i, 2 * M):
                v = self._alloc(f"Wzw_{i}_{j}", ZERO if i == j else NEG1, ONE)
                wzw[(i, j)] = v; wzw[(j, i)] = v
        qtail = {k: self._alloc(f"qtail_{k}", ZERO, ONE) for k in range(M + 1, self.K_g + 1)}

        def zz(p1, p2):
            a1, a2 = abs(p1), abs(p2)
            if a1 == 0 and a2 == 0: return [], ONE
            if a1 == 0: return self._A(a2)
            if a2 == 0: return self._A(a1)
            return [(wzw[(a1 - 1, a2 - 1)], ONE)], ZERO

        def ww(p1, p2):
            if p1 == 0 or p2 == 0: return [], ZERO
            sg = (ONE if p1 > 0 else NEG1) * (ONE if p2 > 0 else NEG1)
            return [(wzw[(M + abs(p1) - 1, M + abs(p2) - 1)], sg)], ZERO

        def zw(p1, p2):
            if p2 == 0: return [], ZERO
            s2 = ONE if p2 > 0 else NEG1
            a1 = abs(p1)
            if a1 == 0:
                t, c = self._B(abs(p2))
                return [(v, s2 * w) for v, w in t], s2 * c
            return [(wzw[(a1 - 1, M + abs(p2) - 1)], s2)], ZERO

        def b_mzw(i, j):
            if i == 0 and j == 0: return [], ONE
            if j == 0: return self._A(i) if i <= M else self._B(i - M)
            return [(wzw[(i - 1, j - 1)], ONE)], ZERO
        self._add_sym("M_zw", 1 + 2 * M, b_mzw)

        for k in range(1, M + 1):
            def b_u2(i, j, kk=k):
                if i == 0 and j == 0: return [], ONE
                if i == 1 and j == 0: return self._R(kk)
                return [(wzw[(kk - 1, kk - 1)], ONE), (wzw[(M + kk - 1, M + kk - 1)], ONE)], ZERO
            self._add_sym(f"u2_eq_z2w2_{k}", 2, b_u2)

        for k in range(M + 1, self.K_g + 1):
            def b_qt(i, j, kk=k):
                if i == 0 and j == 0: return [], ONE
                if i == 1 and j == 0: return self._R(kk)
                return [(qtail[kk], ONE)], ZERO
            self._add_sym(f"qtail_blk_{k}", 2, b_qt)

        def cg_entry(gi, gj):
            if gi < M and gj < M:
                p, q = gi + 1, gj + 1
                t1, c1 = self._A(p - q); t2, c2 = self._A(p + q)
                return [(v, HALF * w) for v, w in t1 + t2], HALF * (c1 + c2)
            if gi >= M and gj >= M:
                p, q = gi - M + 1, gj - M + 1
                t1, c1 = self._A(p - q); t2, c2 = self._A(p + q)
                return [(v, HALF * w) for v, w in t1] + [(v, -HALF * w) for v, w in t2], HALF * (c1 - c2)
            p, q = gi - M + 1, gj + 1
            t1, c1 = self._B(p + q); t2, c2 = self._B(p - q)
            return [(v, HALF * w) for v, w in t1 + t2], HALF * (c1 + c2)

        self._add_sym("Cg_minus_Wzw", 2 * M, lambda i, j: (cg_entry(i, j)[0] + [(wzw[(i, j)], NEG1)], cg_entry(i, j)[1]))

        def b_cov_om(i, j):
            t, c = cg_entry(i, j)
            diag = (HALF * Om * (Om - ONE)) if i == j else ZERO
            return [(v, -(Om - ONE) * w) for v, w in t] + [(wzw[(i, j)], NEG1)], diag - (Om - ONE) * c
        self._add_sym("Cov_Om_minus_g_full", 2 * M, b_cov_om)

        pt = []
        for k in range(M):
            pt.append((wzw[(k, k)], NEG1)); pt.append((wzw[(M + k, M + k)], NEG1))
        for k in range(M + 1, self.K_g + 1):
            pt.append((qtail[k], NEG1))
        self.cuts.append((pt, -HALF * (Om - ONE)))

        k_out = list(range(-L_out, -L_wp)) + list(range(L_wp + 1, L_out + 1))
        n_out = len(k_out)
        def b_comb(r, c):
            if r < n_out and c < n_out:
                return [], (ONE if r == c else ZERO), [], ZERO
            if r >= n_out and c >= n_out:
                j, l = r - n_out, c - n_out
                m = j - l
                ta, ca = self._A(m); tb, cb = self._B(m)
                rt = [(v, Om * w) for v, w in ta]; rc = Om * ca
                it = [(v, -Om * w) for v, w in tb]; ic = -Om * cb
                for k in range(-L_wp, L_wp + 1):
                    p1, p2 = k - j, k - l
                    tzz, czz = zz(p1, p2); tww, cww = ww(p1, p2)
                    twz, cwz = zw(p2, p1); tzw, czw = zw(p1, p2)
                    rt += [(v, -w) for v, w in tzz + tww]; rc -= (czz + cww)
                    it += [(v, -w) for v, w in twz] + [(v, w) for v, w in tzw]; ic -= (cwz - czw)
                return rt, rc, it, ic
            j = r - n_out
            k = k_out[c]
            ta, ca = self._A(k - j); tb, bc = self._B(k - j)
            return ta, ca, tb, bc
        self._add_herm("Combined_Weighted_Parseval_Schur", n_out + d_wp + 1, b_comb)

        if self.p["use_cubic"]:
            for k in range(1, M + 1):
                az = self._alloc(f"c3_az_{k}", NEG1, ONE)
                aw = self._alloc(f"c3_aw_{k}", NEG1, ONE)
                bz = self._alloc(f"c3_bz_{k}", NEG1, ONE)
                bw = self._alloc(f"c3_bw_{k}", NEG1, ONE)
                uz = self._alloc(f"c4_uz_{k}", NEG1, ONE)
                uw = self._alloc(f"c4_uw_{k}", NEG1, ONE)
                def b_c6(i, j, kk=k, az_=az, aw_=aw, bz_=bz, bw_=bw, uz_=uz, uw_=uw):
                    if i == 0 and j == 0: return [], ONE
                    if j == 0:
                        if i == 1: return self._a(kk)
                        if i == 2: return self._b(kk)
                        if i == 3: return self._R(kk)
                        if i == 4: return self._A(kk)
                        return self._B(kk)
                    if i == 1 and j == 1: return self._p2(kk, kk, ONE)
                    if i == 2 and j == 1: return self._p2(kk, self.K + kk, ONE)
                    if i == 2 and j == 2: return self._p2(self.K + kk, self.K + kk, ONE)
                    if i == 3 and j == 1: return [(az_, ONE), (bw_, ONE)], ZERO
                    if i == 3 and j == 2: return [(aw_, ONE), (bz_, NEG1)], ZERO
                    if i == 4 and j == 1: return [(az_, ONE)], ZERO
                    if i == 4 and j == 2: return [(bz_, ONE)], ZERO
                    if i == 5 and j == 1: return [(aw_, ONE)], ZERO
                    if i == 5 and j == 2: return [(bw_, ONE)], ZERO
                    if i == 3 and j == 3: return [(wzw[(kk - 1, kk - 1)], ONE), (wzw[(M + kk - 1, M + kk - 1)], ONE)], ZERO
                    if i == 4 and j == 3: return [(uz_, ONE)], ZERO
                    if i == 5 and j == 3: return [(uw_, ONE)], ZERO
                    if i == 4 and j == 4: return [(wzw[(kk - 1, kk - 1)], ONE)], ZERO
                    if i == 5 and j == 4: return [(wzw[(kk - 1, M + kk - 1)], ONE)], ZERO
                    return [(wzw[(M + kk - 1, M + kk - 1)], ONE)], ZERO
                self._add_sym(f"Cubic_M6_{k}", 6, b_c6)


def exact_rational_ldlt_psd(mat_int: list[list[int]]) -> tuple[bool, int, Fraction]:
    """Exact pivoted rational LDL^T on symmetric integer matrix mat_int.
    Verifies mat_int is PSD (all pivots >= 0, zero off-diagonal when pivot == 0)
    and verifies exact L * D * L^T == P * mat_int * P^T."""
    n = len(mat_int)
    A = [[Fraction(mat_int[i][j]) for j in range(n)] for i in range(n)]
    perm = list(range(n))
    L = [[ONE if i == j else ZERO for j in range(n)] for i in range(n)]
    D = [ZERO] * n
    rank = 0
    min_pos_piv = None

    for k in range(n):
        # Find largest diagonal entry among k..n-1
        piv_idx = k
        piv_val = A[k][k]
        for i in range(k + 1, n):
            if A[i][i] > piv_val:
                piv_val = A[i][i]
                piv_idx = i
        if piv_val < ZERO:
            return False, rank, piv_val
        if piv_val == ZERO:
            # For PSD, entire remaining submatrix must be identically zero!
            for i in range(k, n):
                for j in range(i, n):
                    if A[i][j] != ZERO:
                        return False, rank, -ONE
            break
        # Swap rows/cols k and piv_idx in A, perm, and previously computed L[*, 0..k-1]
        if piv_idx != k:
            perm[k], perm[piv_idx] = perm[piv_idx], perm[k]
            A[k], A[piv_idx] = A[piv_idx], A[k]
            for r in range(n):
                A[r][k], A[r][piv_idx] = A[r][piv_idx], A[r][k]
            for j in range(k):
                L[k][j], L[piv_idx][j] = L[piv_idx][j], L[k][j]
        D[k] = A[k][k]
        rank += 1
        if min_pos_piv is None or D[k] < min_pos_piv:
            min_pos_piv = D[k]
        for i in range(k + 1, n):
            lik = A[i][k] / D[k]
            L[i][k] = lik
            for j in range(i, n):
                A[i][j] -= lik * A[k][j]
            for j in range(i + 1, n):
                A[j][i] = A[i][j]

    # Direct reconstruction check: L * D * L^T == P * mat_int * P^T
    for i in range(n):
        pi = perm[i]
        for j in range(i + 1):
            pj = perm[j]
            s = ZERO
            for k in range(j + 1):
                if D[k] != ZERO and L[i][k] != ZERO and L[j][k] != ZERO:
                    s += L[i][k] * D[k] * L[j][k]
            if s != Fraction(mat_int[pi][pj]):
                return False, rank, -ONE

    return True, rank, (min_pos_piv if min_pos_piv is not None else ZERO)


def parse_box(d: dict, expected_keys: list[str]) -> dict[int, tuple[Fraction, Fraction]]:
    must(isinstance(d, dict) and sorted(d.keys()) == sorted(expected_keys),
         f"Box keys mismatch: got {sorted(d.keys()) if isinstance(d, dict) else type(d)}, expected {expected_keys}")
    out = {}
    for k in expected_keys:
        pair = d[k]
        must(isinstance(pair, list) and len(pair) == 2, f"Bad box interval for {k}: {pair}")
        must(isinstance(pair[0], str) and isinstance(pair[1], str),
             f"Box bounds must be exact rational strings, got {pair}")
        lo, hi = Fraction(pair[0]), Fraction(pair[1])
        must(lo < hi, f"Non-positive box width at dim {k}: [{lo}, {hi}]")
        out[int(k)] = (lo, hi)
    return out


def verify_14d_partition(leaves: list[dict]) -> dict:
    """Exact pure-Fraction 14D partition completeness proof:
       - All boxes inside H_0 = [-1,1]^6 x [0,1] x [-1,1]^7
       - Pairwise interior disjoint across all N*(N-1)/2 pairs
       - Sum of exact 14D volumes == Fraction(8192)
    """
    boxes = []
    vol_sum = ZERO
    for idx, lf in enumerate(leaves):
        ab = parse_box(lf["a_box"], [str(k) for k in range(1, 7)])
        bb = parse_box(lf["b_box"], [str(k) for k in range(1, 9)])
        coords = []
        vol = ONE
        for k in range(1, 7):
            lo, hi = ab[k]
            must(lo >= NEG1 and hi <= ONE, f"Leaf {idx} a_{k} out of [-1,1]: [{lo},{hi}]")
            coords.append((lo, hi))
            vol *= (hi - lo)
        for k in range(1, 9):
            lo, hi = bb[k]
            lo_min = ZERO if k == 1 else NEG1
            must(lo >= lo_min and hi <= ONE, f"Leaf {idx} b_{k} out of [{lo_min},1]: [{lo},{hi}]")
            coords.append((lo, hi))
            vol *= (hi - lo)
        boxes.append(coords)
        vol_sum += vol

    overlaps = 0
    n = len(boxes)
    for i in range(n):
        bi = boxes[i]
        for j in range(i + 1, n):
            bj = boxes[j]
            # Interior overlaps iff for ALL 14 dims: max(lo_i, lo_j) < min(hi_i, hi_j)
            sep = False
            for d in range(14):
                if bi[d][1] <= bj[d][0] or bj[d][1] <= bi[d][0]:
                    sep = True
                    break
            if not sep:
                overlaps += 1

    must(overlaps == 0, f"14D partition has {overlaps} overlapping leaf pairs!")
    must(vol_sum == Fraction(8192), f"14D partition volume {vol_sum} != 8192!")
    return {
        "n_leaves": n,
        "pairs_checked": n * (n - 1) // 2,
        "pairwise_interior_overlaps": overlaps,
        "exact_volume": str(vol_sum),
        "exact_cover_verified": True,
    }


def verify_leaf_exact(omega: Fraction, leaf: dict, leaf_idx: int, check_ldlt_max_dim: int = 8) -> dict:
    """Exact pure-Fraction Farkas verification + Gram SOS + exact rational LDL^T on a single leaf."""
    ab = parse_box(leaf["a_box"], [str(k) for k in range(1, 7)])
    bb = parse_box(leaf["b_box"], [str(k) for k in range(1, 9)])
    cfg_name = leaf["cfg"]
    D_rat = leaf["D_rat"]
    must(type(D_rat) is int and D_rat > 0, f"Leaf {leaf_idx}: invalid D_rat {D_rat}")
    inv_D = Fraction(1, D_rat)
    inv_D2 = Fraction(1, D_rat * D_rat)

    sdp = CleanRoomC1aSDP(omega, ab, bb, cfg_name)
    p = sdp.n_vars
    m_lin = len(sdp.cuts)

    # Parse and check nonnegativity of lam_l, lam_u, mu
    # Note: let's support exact int values strictly >= 0, no duplicate indices!
    def parse_sparse_nonneg(entries, limit: int, label: str) -> dict[int, int]:
        must(isinstance(entries, list), f"Leaf {leaf_idx} {label} not list")
        out = {}
        for pair in entries:
            must(isinstance(pair, list) and len(pair) == 2, f"Bad {label} pair {pair}")
            idx, val = pair[0], pair[1]
            must(type(idx) is int and 0 <= idx < limit, f"Leaf {leaf_idx} {label} idx {idx} out of [0,{limit})")
            must(type(val) is int and val >= 0, f"Leaf {leaf_idx} {label}[{idx}]={val} violates >= 0!")
            must(idx not in out, f"Leaf {leaf_idx} duplicate {label} idx {idx}")
            out[idx] = val
        return out

    lam_l = parse_sparse_nonneg(leaf["lam_l_nz"], p, "lam_l_nz")
    lam_u = parse_sparse_nonneg(leaf["lam_u_nz"], p, "lam_u_nz")
    mu = parse_sparse_nonneg(leaf["mu_nz"], m_lin, "mu_nz")

    # Accumulate constant term S0 and variable gradient vector g[0..p-1] as exact Fractions
    S0 = ZERO
    g = [ZERO] * p

    # All dual multipliers (lam_l, lam_u, mu, and Gram Z_b = U_int @ U_int^T) share common scale 1 / D_rat^2
    for v, iv in lam_l.items():
        val = iv * inv_D2
        L_v, _ = sdp.bounds[v]
        S0 -= val * L_v
        g[v] += val

    for v, iv in lam_u.items():
        val = iv * inv_D2
        _, U_v = sdp.bounds[v]
        S0 += val * U_v
        g[v] -= val

    for ci, iv in mu.items():
        val = iv * inv_D2
        terms, rhs = sdp.cuts[ci]
        S0 -= val * rhs
        for v, coef in terms:
            g[v] += val * coef

    # Process all active PSD blocks: Z_b = (1 / D_rat^2) * U_int @ U_int^T >= 0 identically by Gram SOS!
    seen_bidx = set()
    ldlt_checked = 0
    total_blocks = 0
    for blk in leaf["active_blocks"]:
        total_blocks += 1
        b_idx = blk["b_idx"]
        must(type(b_idx) is int and 0 <= b_idx < len(sdp.blocks),
             f"Leaf {leaf_idx}: b_idx {b_idx} out of [0,{len(sdp.blocks)})")
        must(b_idx not in seen_bidx, f"Leaf {leaf_idx}: duplicate b_idx {b_idx}")
        seen_bidx.add(b_idx)
        b_name, b_dim, c0, cv = sdp.blocks[b_idx]
        must(blk["name"] == b_name and blk["dim"] == b_dim,
             f"Leaf {leaf_idx} block {b_idx} mismatch: cert=({blk['name']},{blk['dim']}) vs model=({b_name},{b_dim})")
        U = blk["U_int"]
        rank = blk["rank"]
        must(type(rank) is int and rank >= 0 and isinstance(U, list) and len(U) == b_dim,
             f"Leaf {leaf_idx} block {b_idx} bad U_int shape")
        for row in U:
            must(isinstance(row, list) and len(row) == rank,
                 f"Leaf {leaf_idx} block {b_idx} ragged U_int row")
            for x in row:
                must(type(x) is int, f"Leaf {leaf_idx} block {b_idx} non-int U_int entry {type(x)}")

        # Compute exact integer Gram matrix entries S[i][j] = dot(U[i], U[j]) on demand / dense
        # Since S = U U^T is symmetric and we only need (i,j) with i>=j present in c0 or cv:
        # Computing all needed (i,j) via integer dot product is fast and exact!
        # For small blocks (dim <= check_ldlt_max_dim), ALSO run full exact rational pivoted LDL^T!
        cache_S = {}
        def get_S(i: int, j: int) -> int:
            key = (i, j) if i >= j else (j, i)
            val = cache_S.get(key)
            if val is None:
                ui, uj = U[key[0]], U[key[1]]
                val = sum(a * b for a, b in zip(ui, uj))
                cache_S[key] = val
            return val

        if b_dim <= check_ldlt_max_dim:
            S_full = [[get_S(i, j) for j in range(b_dim)] for i in range(b_dim)]
            ok_ldlt, _, _ = exact_rational_ldlt_psd(S_full)
            must(ok_ldlt, f"Leaf {leaf_idx} block {b_idx} ({b_name}) FAILED exact rational LDL^T PSD check!")
            ldlt_checked += 1

        # Inner product <Z_b, C_{b,0}>: remember c0 stores lower triangle (i >= j); off-diagonal counts 2x!
        if c0:
            acc_c0 = ZERO
            for (i, j), coef in c0.items():
                s_ij = get_S(i, j)
                if s_ij:
                    acc_c0 += coef * (s_ij if i == j else 2 * s_ij)
            S0 += acc_c0 * inv_D2

        for v, entries in cv.items():
            acc_v = ZERO
            for (i, j), coef in entries.items():
                s_ij = get_S(i, j)
                if s_ij:
                    acc_v += coef * (s_ij if i == j else 2 * s_ij)
            if acc_v != ZERO:
                g[v] += acc_v * inv_D2

    # Rigorous worst-case residual absorption over exact variable bounds [L_v, U_v]
    res_bound = ZERO
    max_abs_g = ZERO
    for v in range(p):
        gv = g[v]
        if gv != ZERO:
            ag = abs(gv)
            if ag > max_abs_g:
                max_abs_g = ag
            L_v, U_v = sdp.bounds[v]
            res_bound += U_v * gv if gv > ZERO else L_v * gv

    farkas_exact = S0 + res_bound
    must(farkas_exact < ZERO,
         f"Leaf {leaf_idx} ({cfg_name}) NOT strictly infeasible: farkas_exact = {farkas_exact} >= 0!")

    return {
        "leaf_idx": leaf_idx,
        "node_id": leaf.get("node_id"),
        "cfg": cfg_name,
        "D_rat": D_rat,
        "n_vars": p,
        "n_cuts": m_lin,
        "n_active_blocks": total_blocks,
        "n_ldlt_checked": ldlt_checked,
        "farkas_exact_str": f"{farkas_exact.numerator}/{farkas_exact.denominator}",
        "farkas_float_display": float(farkas_exact),
        "max_abs_grad_display": float(max_abs_g),
    }


def _worker_leaf(args: tuple) -> dict:
    omega_str, leaf, idx, ldlt_max_dim = args
    return verify_leaf_exact(Fraction(omega_str), leaf, idx, check_ldlt_max_dim=ldlt_max_dim)


def main() -> None:
    import argparse
    ap = argparse.ArgumentParser()
    ap.add_argument("--cert", default="")
    ap.add_argument("--leaves", default="", help="Optional comma-separated leaf indices for pilot test")
    ap.add_argument("--ldlt-max-dim", type=int, default=8)
    ap.add_argument("--workers", type=int, default=6)
    ap.add_argument("--out-json", default="")
    args = ap.parse_args()

    base = Path(__file__).resolve().parents[4]
    cert_path = Path(args.cert) if args.cert else (
        base / "outputs/wave15_20261214/xmas10_and_c1a_closer/certificates/c1a_1403_super_certs.json.gz"
    )
    t0 = time.perf_counter()
    raw_bytes = cert_path.read_bytes()
    cert_sha = hashlib.sha256(raw_bytes).hexdigest()
    d = json.loads(gzip.decompress(raw_bytes).decode("utf-8"))

    target_str = d["target_omega"]
    must(isinstance(target_str, str), "target_omega must be exact rational string")
    omega = Fraction(target_str)
    must(omega == Fraction(1403, 1000), f"Expected target 1403/1000, got {omega}")

    leaves = d["leaves"]
    must(isinstance(leaves, list) and len(leaves) == d["n_leaves"] == 113,
         f"Expected 113 leaves, got {len(leaves)}")

    part = verify_14d_partition(leaves)
    print(f"[14D PARTITION PASS] leaves={part['n_leaves']} vol={part['exact_volume']} "
          f"overlaps={part['pairwise_interior_overlaps']} pairs={part['pairs_checked']}", flush=True)

    selected = [int(x) for x in args.leaves.split(",") if x.strip()] if args.leaves else list(range(len(leaves)))
    leaf_res = []
    tasks = [(target_str, leaves[idx], idx, args.ldlt_max_dim) for idx in selected]
    if args.workers <= 1 or len(tasks) <= 2:
        for t in tasks:
            leaf_res.append(_worker_leaf(t))
    else:
        with ProcessPoolExecutor(max_workers=args.workers) as ex:
            futs = [ex.submit(_worker_leaf, t) for t in tasks]
            for fut in as_completed(futs):
                leaf_res.append(fut.result())

    leaf_res.sort(key=lambda r: r["leaf_idx"])
    worst_val = None
    worst_idx = None
    for r in leaf_res:
        fv = Fraction(r["farkas_exact_str"])
        if worst_val is None or fv > worst_val:
            worst_val = fv
            worst_idx = r["leaf_idx"]

    dt = time.perf_counter() - t0
    out = {
        "python_optimize_flag": sys.flags.optimize,
        "cert_path": str(cert_path),
        "cert_sha256": cert_sha,
        "cert_bytes": len(raw_bytes),
        "target_omega": str(omega),
        "partition_14d": part,
        "leaves_verified": len(leaf_res),
        "worst_leaf_idx": worst_idx,
        "worst_farkas_exact": f"{worst_val.numerator}/{worst_val.denominator}",
        "worst_farkas_float_display": float(worst_val),
        "total_ldlt_blocks_checked": sum(r["n_ldlt_checked"] for r in leaf_res),
        "total_sos_blocks_checked": sum(r["n_active_blocks"] for r in leaf_res),
        "elapsed_sec": round(dt, 3),
        "status": "SOUND_VERIFIED" if len(selected) == 113 else "PARTIAL_LEAVES_PASSED",
        "leaf_results": leaf_res,
    }
    if args.out_json:
        Path(args.out_json).write_text(json.dumps(out, indent=2), encoding="utf-8")
    print(f"FINAL_STATUS={out['status']} opt_flag={sys.flags.optimize} leaves={len(leaf_res)}/113 "
          f"worst_leaf={worst_idx} worst={out['worst_farkas_exact']} ({out['worst_farkas_float_display']:.6e}) "
          f"ldlt_blocks={out['total_ldlt_blocks_checked']} sos_blocks={out['total_sos_blocks_checked']} "
          f"elapsed={out['elapsed_sec']}s")


if __name__ == "__main__":
    main()
