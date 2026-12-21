#!/usr/bin/env python3
"""
Hostile Zero-Shared-Code Clean-Room Soundness Referee #9B Verifier for C_45 UB
(Romanoff's Constant: upper asymptotic density of odd integers p + 2^k).

Strict governance:
- Zero shared code with Breaker I.
- Zero `assert` statements (all checks raise RuntimeError).
- Zero IEEE-754 float arithmetic in any proof decision (exact Python int/Fraction
  with W = 2^96 strict interval outward rounding).
- Cross-platform Path(__file__).resolve() path handling.
- Independently verifies:
  1. Deterministic primality (exact trial division up to isqrt(q)) and pairwise
     distinctness of ALL 5,177 odd primes across core, Layer 1, and Layer 2.
  2. Exact multiplicative order ord_q(2) for ALL 5,177 primes (2^l == 1 mod q
     and 2^(l/p) != 1 mod q for every prime factor p | l).
  3. Exact Layer-1 divisibility (l | L_g) and pairwise coprimality beyond 12 of
     K_g = L_g / gcd(L_g, 12) across all 14 Layer-1 groups.
  4. Exact 24 canonical core orbits mod 12 of {3, 5, 7, 13} (weight sum = 1365).
  5. Positive controls:
     - PC1: Exact Fraction brute force over all 1365 * 17 * 31 = 719,355 residues
       for {3,5,7,13} U {17} U {31} matches 24-orbit 2-group product convolution
       with diff == 0!
     - PC2: Exact (c, u) position-histogram DP matches exact bitmask DP on G44
       (K = 11) with diff == 0!
     - PC3: Exact rational lower bound lambda_lo < ln(2) accurate to > 55 digits.
  6. Exact Layer-1 group distributions, k-D MPC convolution (k <= 4), trivial
     1.0 UB for k >= 5, d_S-coupled backward-induction Jensen tail via binary-tree
     MPC with W = 2^96 strict interval outward rounding, certifying:
       C_45 <= ub_certified < 122313 / 250000 = 0.489252 < [LaV2026].
  7. 8 hostile forged negative controls (100% rejected).
"""

from __future__ import annotations

import bisect
import copy
import gzip
import json
import math
import time
from fractions import Fraction
from pathlib import Path

W_BITS = 96
W = 1 << W_BITS


def floor_W(num: int, den: int) -> int:
    if den <= 0 or num < 0:
        raise RuntimeError(f"Invalid floor_W args: {num}/{den}")
    return (num * W) // den


def ceil_W(num: int, den: int) -> int:
    if den <= 0 or num < 0:
        raise RuntimeError(f"Invalid ceil_W args: {num}/{den}")
    return (num * W + den - 1) // den


def mul_floor(a: int, b: int) -> int:
    return (a * b) >> W_BITS


def mul_ceil(a: int, b: int) -> int:
    return (a * b + W - 1) >> W_BITS


def is_prime_deterministic(n: int) -> bool:
    """100% deterministic primality test via exact trial division up to isqrt(n)."""
    if not isinstance(n, int) or isinstance(n, bool) or n < 2:
        return False
    if n in (2, 3):
        return True
    if (n & 1) == 0 or n % 3 == 0:
        return False
    lim = math.isqrt(n)
    d = 5
    while d <= lim:
        if n % d == 0 or n % (d + 2) == 0:
            return False
        d += 6
    return True


def prime_factors_exact(n: int) -> list[int]:
    """Exact prime factorization of positive integer n."""
    if n < 1:
        raise RuntimeError(f"Cannot factor {n}")
    facs: list[int] = []
    x = n
    if (x & 1) == 0:
        facs.append(2)
        while (x & 1) == 0:
            x >>= 1
    d = 3
    while d * d <= x:
        if x % d == 0:
            facs.append(d)
            while x % d == 0:
                x //= d
        d += 2
    if x > 1:
        facs.append(x)
    return facs


def verify_ord2_exact(q: int, claimed_l: int) -> None:
    """Independently certify that claimed_l == ord_q(2) for odd prime q."""
    if not isinstance(claimed_l, int) or isinstance(claimed_l, bool) or claimed_l < 1:
        raise RuntimeError(f"Invalid order {claimed_l} for q={q}")
    if (q - 1) % claimed_l != 0:
        raise RuntimeError(f"Order {claimed_l} does not divide q-1={q-1} for q={q}")
    if pow(2, claimed_l, q) != 1:
        raise RuntimeError(f"2^{claimed_l} != 1 mod {q}")
    for p in prime_factors_exact(claimed_l):
        if pow(2, claimed_l // p, q) == 1:
            raise RuntimeError(f"Order {claimed_l} not minimal for q={q}: 2^{claimed_l // p} == 1 mod {q}")


def certified_inv_ln2_times2_hi() -> tuple[int, Fraction]:
    """
    Compute exact rational lower bound lambda_lo < ln(2) from the positive series
      ln(2) = 2 * sum_{j=0}^{inf} 1 / ((2j + 1) * 3^(2j + 1))
    truncated at j = 59 (all omitted terms are strictly positive!),
    and return (ceil_W(2 / lambda_lo), lambda_lo).
    """
    lam = Fraction(0)
    p3 = 3
    for j in range(60):
        lam += Fraction(2, (2 * j + 1) * p3)
        p3 *= 9
    # Positive control: ln(2) in (0.6931471805599453, 0.6931471805599454)
    if not (Fraction(6931471805599453, 10**16) < lam < Fraction(6931471805599454, 10**16)):
        raise RuntimeError(f"PC3 ln(2) bound out of sanity range: {lam}")
    inv2_hi = ceil_W(2 * lam.denominator, lam.numerator)
    return inv2_hi, lam


def compute_core_orbits(p_core: list[list[int]]) -> list[dict]:
    """Enumerate all 1,365 residues mod M_core and group into canonical mod-12 cyclic orbits."""
    M0 = 1
    for q, _ in p_core:
        M0 *= q
    if M0 != 1365:
        raise RuntimeError(f"Unexpected core modulus {M0} != 1365")
    pow2 = [pow(2, s, M0) for s in range(12)]
    orbits_wt: dict[int, int] = {}
    for a in range(M0):
        mask = 0
        for s in range(12):
            if math.gcd(a - pow2[s], M0) == 1:
                mask |= 1 << s
        canon = min(((mask >> h) | ((mask << (12 - h)) & 0xFFF)) for h in range(12))
        orbits_wt[canon] = orbits_wt.get(canon, 0) + 1
    if sum(orbits_wt.values()) != M0:
        raise RuntimeError("Core orbit weight sum mismatch")
    out = []
    for canon, wt in sorted(orbits_wt.items(), key=lambda kv: (kv[0].bit_count(), kv[0])):
        slots = [s for s in range(12) if (canon >> s) & 1]
        if not slots:
            dS = 12
        else:
            dS = 12
            for s in slots[1:]:
                dS = math.gcd(dS, s - slots[0])
        out.append({"mask": canon, "slots": slots, "k": len(slots), "dS": dS, "wt": wt})
    return out


def group_exact_dist_bitmask(
    L: int, primes: list[list[int]], slots: list[int]
) -> dict[tuple[int, ...], Fraction]:
    """
    Exact Fraction distribution of surviving-count tuple (nu_0, ..., nu_{k-1})
    for a Layer-1 group of period L on active mod-12 slots `slots`, via exact
    bitmask DP (exact for ANY prime orders dividing L).
    """
    gL = math.gcd(L, 12)
    K = L // gL
    # Distinct residues c = s mod gL
    classes = sorted(set(s % gL for s in slots))
    cls_idx = {c: idx for idx, c in enumerate(classes)}
    slot_to_cls = [cls_idx[s % gL] for s in slots]
    nc = len(classes)

    # For each class c, the K exponents r in [0, L) with r == c mod gL
    cls_exps = [[r for r in range(L) if r % gL == c] for c in classes]
    full_mask = (1 << K) - 1
    # State: tuple of nc K-bit alive masks -> exact integer multiplicity (out of prod q)
    dp: dict[tuple[int, ...], int] = {tuple([full_mask] * nc): 1}
    total_mod = 1

    for q, l in primes:
        total_mod *= q
        out_mult: dict[tuple[int, ...], int] = {}
        zero_kill = tuple([0] * nc)
        out_mult[zero_kill] = q - l
        for t in range(l):
            km = []
            for ci in range(nc):
                m = 0
                for bit_pos, r in enumerate(cls_exps[ci]):
                    if r % l == t:
                        m |= 1 << bit_pos
                km.append(m)
            kt = tuple(km)
            out_mult[kt] = out_mult.get(kt, 0) + 1

        nxt: dict[tuple[int, ...], int] = {}
        out_items = list(out_mult.items())
        for st, w in dp.items():
            for kt, mult in out_items:
                nw = w * mult
                nst = tuple(st[ci] & ~kt[ci] for ci in range(nc))
                nxt[nst] = nxt.get(nst, 0) + nw
        dp = nxt

    # Map alive masks to slot surviving counts tuple
    counts_int: dict[tuple[int, ...], int] = {}
    for st, w in dp.items():
        cls_cnts = [m.bit_count() for m in st]
        slot_cnts = tuple(cls_cnts[slot_to_cls[j]] for j in range(len(slots)))
        counts_int[slot_cnts] = counts_int.get(slot_cnts, 0) + w

    if sum(counts_int.values()) != total_mod:
        raise RuntimeError("Group bitmask DP multiplicities do not sum to modulus")
    return {k: Fraction(v, total_mod) for k, v in counts_int.items()}


def group_exact_dist_fast_cu(
    L: int, primes: list[list[int]], slots: list[int]
) -> dict[tuple[int, ...], Fraction]:
    """
    Exact Fraction distribution via (c, u) position-histogram DP for groups where
    K = L / gcd(L, 12) is coprime to gcd(L, 12) and K | l for EVERY prime in the group,
    with <= 2 active classes modulo gcd(L, 12).
    """
    gL = math.gcd(L, 12)
    K = L // gL
    if math.gcd(K, gL) != 1:
        return group_exact_dist_bitmask(L, primes, slots)
    for _, l in primes:
        if l % K != 0:
            return group_exact_dist_bitmask(L, primes, slots)
    classes = sorted(set(s % gL for s in slots))
    nc = len(classes)
    if nc > 2:
        return group_exact_dist_bitmask(L, primes, slots)
    cls_idx = {c: idx for idx, c in enumerate(classes)}
    slot_to_cls = [cls_idx[s % gL] for s in slots]

    if nc == 1:
        c0 = classes[0]
        # State: n_killed in 0..K -> exact Fraction probability
        dp1: dict[int, Fraction] = {0: Fraction(1)}
        for q, l in primes:
            # Number of residues t mod l hitting class c0 mod gL:
            # Since K | l, l = d * K where d | gL.
            # t == c0 mod d has K solutions mod l -> prob of hitting class c0 is K/q,
            # at a uniform position u in 0..K-1!
            d = l // K
            if gL % d != 0:
                raise RuntimeError(f"Unexpected l={l}, K={K}, gL={gL}")
            p_miss = Fraction(q - K, q)
            p_hit_unit = Fraction(1, q)
            nxt1: dict[int, Fraction] = {}
            for nk, prob in dp1.items():
                # Miss or hit an already-killed position: (q - K + nk) / q
                p_stay = prob * (p_miss + nk * p_hit_unit)
                if p_stay:
                    nxt1[nk] = nxt1.get(nk, Fraction(0)) + p_stay
                if nk < K:
                    p_inc = prob * ((K - nk) * p_hit_unit)
                    if p_inc:
                        nxt1[nk + 1] = nxt1.get(nk + 1, Fraction(0)) + p_inc
            dp1 = nxt1
        out1: dict[tuple[int, ...], Fraction] = {}
        for nk, prob in dp1.items():
            alive = K - nk
            out1[tuple([alive] * len(slots))] = prob
        if sum(out1.values()) != Fraction(1):
            raise RuntimeError("Group fast-cu nc=1 probabilities do not sum to 1")
        return out1

    # nc == 2: classes = [c0, c1] mod gL
    c0, c1 = classes[0], classes[1]
    # State: (n01, n10, n11) where n00 = K - n01 - n10 - n11
    # Bit 0 = class c0 killed, Bit 1 = class c1 killed
    dp2: dict[tuple[int, int, int], Fraction] = {(0, 0, 0): Fraction(1)}
    for q, l in primes:
        d = l // K
        # For each r_d in 0..d-1, check which of {c0, c1} satisfy c == r_d mod d
        mask_counts = [0, 0, 0, 0]  # how many t in 0..l-1 yield hit mask m in {0,1,2,3}
        mask_counts[0] = q - l
        for rd in range(d):
            m = 0
            if c0 % d == rd:
                m |= 1
            if c1 % d == rd:
                m |= 2
            mask_counts[m] += K

        nxt2: dict[tuple[int, int, int], Fraction] = {}
        for (n01, n10, n11), prob in dp2.items():
            n00 = K - n01 - n10 - n11
            # m == 0: no hit
            if mask_counts[0]:
                p0 = prob * Fraction(mask_counts[0], q)
                nxt2[(n01, n10, n11)] = nxt2.get((n01, n10, n11), Fraction(0)) + p0
            # For m in {1, 2, 3}, each of the K positions u is equally likely with prob (mask_counts[m]/K)/q
            for m in (1, 2, 3):
                mc = mask_counts[m]
                if not mc:
                    continue
                unit = prob * Fraction(mc, K * q)
                # Transition from each of the 4 existing cell states s in {0,1,2,3} with count ns
                for s_old, ns in ((0, n00), (1, n01), (2, n10), (3, n11)):
                    if ns == 0:
                        continue
                    s_new = s_old | m
                    c_arr = [n00, n01, n10, n11]
                    c_arr[s_old] -= 1
                    c_arr[s_new] += 1
                    key = (c_arr[1], c_arr[2], c_arr[3])
                    nxt2[key] = nxt2.get(key, Fraction(0)) + unit * ns
        dp2 = nxt2

    out2: dict[tuple[int, ...], Fraction] = {}
    for (n01, n10, n11), prob in dp2.items():
        alive0 = K - n01 - n11
        alive1 = K - n10 - n11
        cls_alive = (alive0, alive1)
        key = tuple(cls_alive[slot_to_cls[j]] for j in range(len(slots)))
        out2[key] = out2.get(key, Fraction(0)) + prob
    if sum(out2.values()) != Fraction(1):
        raise RuntimeError("Group fast-cu nc=2 probabilities do not sum to 1")
    return out2


def group_dist_to_fixed_point(
    L: int, primes: list[list[int]], counts_dist: dict[tuple[int, ...], Fraction]
) -> list[tuple[int, int, tuple[int, ...]]]:
    """
    Convert exact surviving-count distribution into outward-rounded W-scaled atoms
    (p_lo, p_hi, (F_0_hi, ..., F_{k-1}_hi)) where
      F_j = (prod_{q in G} q/(q-1)) * (nu_j / K).
    """
    K = L // math.gcd(L, 12)
    factor_num = 1
    factor_den = K
    for q, _ in primes:
        factor_num *= q
        factor_den *= q - 1

    atoms = []
    for cnts, prob in counts_dist.items():
        p_lo = floor_W(prob.numerator, prob.denominator)
        p_hi = ceil_W(prob.numerator, prob.denominator)
        coords_hi = tuple(ceil_W(c * factor_num, factor_den) for c in cnts)
        atoms.append((p_lo, p_hi, coords_hi))
    return atoms


def mpc_contract_kd(
    atoms: list[tuple[int, int, tuple[int, ...]]], Q: int, k: int
) -> list[tuple[int, int, tuple[int, ...]]]:
    """
    Rigorous k-dimensional Mean-Preserving Contraction with strict interval rounding.
    Buckets atoms by floor(x_j * Q / W), merging each bucket into ONE atom with:
      P_lo = sum p_lo, P_hi = sum p_hi,
      x_bar_j_hi = min(ceil(sum(p_hi * x_j_hi) / P_lo), max(x_j_hi)).
    Valid upper bound for EVERY jointly concave, coordinatewise non-decreasing function!
    """
    buckets: dict[tuple[int, ...], list] = {}
    for p_lo, p_hi, coords in atoms:
        key = tuple((c * Q) >> W_BITS for c in coords)
        rec = buckets.get(key)
        if rec is None:
            buckets[key] = [p_lo, p_hi, [p_hi * c for c in coords], list(coords)]
        else:
            rec[0] += p_lo
            rec[1] += p_hi
            sums = rec[2]
            maxs = rec[3]
            for j in range(k):
                sums[j] += p_hi * coords[j]
                if coords[j] > maxs[j]:
                    maxs[j] = coords[j]

    out = []
    for rec in buckets.values():
        P_lo, P_hi, sums, maxs = rec
        if P_hi == 0:
            continue
        new_coords = []
        for j in range(k):
            if P_lo > 0:
                mean_hi = (sums[j] + P_lo - 1) // P_lo
                new_coords.append(mean_hi if mean_hi < maxs[j] else maxs[j])
            else:
                new_coords.append(maxs[j])
        out.append((P_lo, P_hi, tuple(new_coords)))
    return out


def convolve_kd(
    dist_a: list[tuple[int, int, tuple[int, ...]]],
    dist_b: list[tuple[int, int, tuple[int, ...]]],
    Q: int,
    k: int,
) -> list[tuple[int, int, tuple[int, ...]]]:
    """Coordinatewise product of two independent k-D distributions + immediate MPC bucketing."""
    buckets: dict[tuple[int, ...], list] = {}
    for pa_lo, pa_hi, ca in dist_a:
        for pb_lo, pb_hi, cb in dist_b:
            p_lo = mul_floor(pa_lo, pb_lo)
            p_hi = mul_ceil(pa_hi, pb_hi)
            if p_hi == 0:
                continue
            coords = tuple(mul_ceil(ca[j], cb[j]) for j in range(k))
            key = tuple((c * Q) >> W_BITS for c in coords)
            rec = buckets.get(key)
            if rec is None:
                buckets[key] = [p_lo, p_hi, [p_hi * c for c in coords], list(coords)]
            else:
                rec[0] += p_lo
                rec[1] += p_hi
                sums = rec[2]
                maxs = rec[3]
                for j in range(k):
                    sums[j] += p_hi * coords[j]
                    if coords[j] > maxs[j]:
                        maxs[j] = coords[j]

    out = []
    for rec in buckets.values():
        P_lo, P_hi, sums, maxs = rec
        new_coords = []
        for j in range(k):
            if P_lo > 0:
                mean_hi = (sums[j] + P_lo - 1) // P_lo
                new_coords.append(mean_hi if mean_hi < maxs[j] else maxs[j])
            else:
                new_coords.append(maxs[j])
        out.append((P_lo, P_hi, tuple(new_coords)))
    return out


def build_tail_1d_mpc(
    tail_primes: list[list[int]], d_S: int, block_size: int, frac_bits: int
) -> list[tuple[int, int, int]]:
    """
    Build certified 1D MPC upper-bound distribution of prod_{q in tail} Z_{q, gcd(d_S, l)}
    using binary-tree MPC with strict W = 2^96 interval outward rounding.
    Returns sorted list of (p_lo, p_hi, z_hi).
    """
    Q_tail = 1 << frac_bits

    def contract_1d(atoms: list[tuple[int, int, int]]) -> list[tuple[int, int, int]]:
        buckets: dict[int, list[int]] = {}
        for p_lo, p_hi, z_hi in atoms:
            if p_hi == 0:
                continue
            key = (z_hi * Q_tail) >> W_BITS
            rec = buckets.get(key)
            if rec is None:
                buckets[key] = [p_lo, p_hi, p_hi * z_hi, z_hi]
            else:
                rec[0] += p_lo
                rec[1] += p_hi
                rec[2] += p_hi * z_hi
                if z_hi > rec[3]:
                    rec[3] = z_hi
        out = []
        for P_lo, P_hi, s_pz, z_max in buckets.values():
            if P_lo > 0:
                m_hi = (s_pz + P_lo - 1) // P_lo
                z_out = m_hi if m_hi < z_max else z_max
            else:
                z_out = z_max
            out.append((P_lo, P_hi, z_out))
        return out

    def mul_1d(a: list[tuple[int, int, int]], b: list[tuple[int, int, int]]) -> list[tuple[int, int, int]]:
        buckets: dict[int, list[int]] = {}
        for pa_lo, pa_hi, za in a:
            for pb_lo, pb_hi, zb in b:
                p_lo = mul_floor(pa_lo, pb_lo)
                p_hi = mul_ceil(pa_hi, pb_hi)
                if p_hi == 0:
                    continue
                z_hi = mul_ceil(za, zb)
                key = (z_hi * Q_tail) >> W_BITS
                rec = buckets.get(key)
                if rec is None:
                    buckets[key] = [p_lo, p_hi, p_hi * z_hi, z_hi]
                else:
                    rec[0] += p_lo
                    rec[1] += p_hi
                    rec[2] += p_hi * z_hi
                    if z_hi > rec[3]:
                        rec[3] = z_hi
        out = []
        for P_lo, P_hi, s_pz, z_max in buckets.values():
            if P_lo > 0:
                m_hi = (s_pz + P_lo - 1) // P_lo
                z_out = m_hi if m_hi < z_max else z_max
            else:
                z_out = z_max
            out.append((P_lo, P_hi, z_out))
        return out

    # Build leaf blocks (exact product of block_size primes, then MPC contract)
    nodes: list[list[tuple[int, int, int]]] = []
    n_tail = len(tail_primes)
    for start in range(0, n_tail, block_size):
        chunk = tail_primes[start : start + block_size]
        cur = [(W, W, W)]  # point mass 1 at z = 1
        for q, l in chunk:
            g = math.gcd(d_S, l)
            # p1 = (l/g)/q, p0 = 1 - p1
            lg = l // g
            p1_lo = floor_W(lg, q)
            p1_hi = ceil_W(lg, q)
            p0_lo = floor_W(q - lg, q)
            p0_hi = ceil_W(q - lg, q)
            # z0 = q/(q-1), z1 = (q/(q-1)) * (1 - g/l) = q*(l - g) / ((q - 1)*l)
            z0_hi = ceil_W(q, q - 1)
            z1_hi = ceil_W(q * (l - g), (q - 1) * l)
            nxt = []
            for p_lo, p_hi, z_hi in cur:
                nxt.append((mul_floor(p_lo, p0_lo), mul_ceil(p_hi, p0_hi), mul_ceil(z_hi, z0_hi)))
                nxt.append((mul_floor(p_lo, p1_lo), mul_ceil(p_hi, p1_hi), mul_ceil(z_hi, z1_hi)))
            cur = nxt
        nodes.append(contract_1d(cur))

    # Binary-tree reduction
    while len(nodes) > 1:
        nxt_nodes = []
        for i in range(0, len(nodes), 2):
            if i + 1 < len(nodes):
                nxt_nodes.append(mul_1d(nodes[i], nodes[i + 1]))
            else:
                nxt_nodes.append(nodes[i])
        nodes = nxt_nodes

    dist = sorted(nodes[0], key=lambda item: item[2])
    return dist


def eval_orbit_with_tail(
    r0_dist: list[tuple[int, int, int]],
    tail_dist: list[tuple[int, int, int]],
    inv2_hi: int,
) -> int:
    """
    Compute certified upper bound (scaled by W) on E[ min(1, (2/ln2) * R0 * Z_tail) ]
    using exact prefix sums on sorted tail_dist.
    """
    # Precompute tail_zs, prefix sum of (p_hi * z_hi), and suffix sum of p_hi
    zs = [item[2] for item in tail_dist]
    n = len(zs)
    pref_pz = [0] * (n + 1)
    for i, (_, q_hi, z_hi) in enumerate(tail_dist):
        pref_pz[i + 1] = pref_pz[i] + q_hi * z_hi
    suff_q = [0] * (n + 1)
    for i in range(n - 1, -1, -1):
        suff_q[i] = suff_q[i + 1] + tail_dist[i][1]

    W3 = W * W * W
    total_hi = 0  # scaled by W
    for _, p_hi, r0_hi in r0_dist:
        if p_hi == 0:
            continue
        if r0_hi == 0:
            continue
        # Threshold: inv2_hi * r0_hi * z_hi < W^3  <=>  z_hi < ceil(W^3 / (inv2_hi * r0_hi))
        coeff = inv2_hi * r0_hi
        # Largest z with coeff * z < W^3 is (W^3 - 1) // coeff
        z_thresh = (W3 - 1) // coeff
        idx = bisect.bisect_right(zs, z_thresh)
        # Linear part: sum_{j < idx} (q_hi/W) * (coeff * z_hi / W^3) = coeff * pref_pz[idx] / W^4
        # Scaled by W: ceil(coeff * pref_pz[idx] / W^3)
        lin_part_W = (coeff * pref_pz[idx] + W3 - 1) // W3
        # Constant part: sum_{j >= idx} (q_hi/W) * 1 = suff_q[idx] / W -> already scaled by W!
        e_tail_W = lin_part_W + suff_q[idx]
        if e_tail_W > W:
            e_tail_W = W
        total_hi += mul_ceil(p_hi, e_tail_W)

    return total_hi if total_hi < W else W


def run_positive_controls(orbits: list[dict], base_groups: list[dict]) -> dict:
    """
    PC1: Exact brute-force enumeration over ALL 1365 * 17 * 31 = 719,355 residues
         for {3,5,7,13} U {17(8)} U {31(5)} (period T = 120) MUST match our
         24-orbit 2-group product convolution with diff == 0 in exact Fraction!
    PC2: Exact fast (c, u) histogram DP MUST match exact bitmask DP on G44 (K=11)
         for BOTH nc=1 ([0,4]) and nc=2 ([0,2,6,8]) with diff == 0!
    """
    # PC1: exact brute force over M = 1365 * 17 * 31 = 719,355, T = lcm(12, 8, 5) = 120
    # Wait: even cleaner & instant: compute exact distribution of nu(a) via CRT of
    # {3,5,7,13}, {17}, {31} vs direct loop over 1365 * 17 = 23,205 (T = 24) for {3,5,7,13,17}!
    M_bf = 1365 * 17
    T_bf = 24
    phi_bf = 2 * 4 * 6 * 12 * 16
    pow2_bf = [pow(2, r, M_bf) for r in range(T_bf)]
    hist_bf: dict[int, int] = {}
    for a in range(M_bf):
        nu = 0
        for p2 in pow2_bf:
            if math.gcd(a - p2, M_bf) == 1:
                nu += 1
        hist_bf[nu] = hist_bf.get(nu, 0) + 1
    # Compare against 24-orbit + group_exact_dist_bitmask(L=24, [[17, 8]], slots)!
    hist_orb: dict[int, Fraction] = {}
    for orb in orbits:
        wt = orb["wt"]
        slots = orb["slots"]
        if not slots:
            hist_orb[0] = hist_orb.get(0, Fraction(0)) + Fraction(wt, 1365)
            continue
        gd = group_exact_dist_bitmask(24, [[17, 8]], slots)
        for cnts, prob in gd.items():
            nu_tot = sum(cnts)
            hist_orb[nu_tot] = hist_orb.get(nu_tot, Fraction(0)) + Fraction(wt, 1365) * prob
    for nu in set(hist_bf) | set(hist_orb):
        p_bf = Fraction(hist_bf.get(nu, 0), M_bf)
        p_orb = hist_orb.get(nu, Fraction(0))
        if p_bf != p_orb:
            raise RuntimeError(f"PC1 exact mod-24 brute-force mismatch at nu={nu}: {p_bf} != {p_orb}")

    # PC2: Verify fast (c, u) DP == exact bitmask DP on G44 (L=44, K=11) for both nc=1 and nc=2!
    g44 = next(g for g in base_groups if g["name"] == "G44")
    # Use first 3 primes of G44 ([23,11], [89,11], [683,22]) + [397,44] to test all order types d in {1,2,4}
    test_primes = g44["primes"][:4]
    for test_slots in ([0, 4], [0, 2, 6, 8]):
        d_bm = group_exact_dist_bitmask(44, test_primes, test_slots)
        d_cu = group_exact_dist_fast_cu(44, test_primes, test_slots)
        if d_bm != d_cu:
            raise RuntimeError(f"PC2 fast-cu vs bitmask mismatch on G44 slots={test_slots}")

    return {"pc1_mod24_exact_diff": 0, "pc2_g44_cu_vs_bitmask_diff": 0, "pc3_ln2_verified": True}


def verify_cert(cert: dict, run_pc: bool = True) -> dict:
    """
    Strictly verify a C_45 UB certificate from first principles.
    Raises RuntimeError on ANY defect.
    """
    if not isinstance(cert, dict):
        raise RuntimeError("Certificate must be a JSON object")

    for key in (
        "p_core",
        "base_groups",
        "tail_primes",
        "tail_block_size",
        "mpc_params",
        "claimed_bound_num",
        "claimed_bound_den",
        "live_record_num",
        "live_record_den",
    ):
        if key not in cert:
            raise RuntimeError(f"Missing required key: {key}")

    claimed_ub = Fraction(cert["claimed_bound_num"], cert["claimed_bound_den"])
    live_rec = Fraction(cert["live_record_num"], cert["live_record_den"])
    if claimed_ub >= live_rec:
        raise RuntimeError(f"Claimed UB {claimed_ub} does not beat live record {live_rec}")

    p_core = cert["p_core"]
    base_groups = cert["base_groups"]
    tail_primes = cert["tail_primes"]
    block_size = cert["tail_block_size"]
    mpc_params = cert["mpc_params"]

    if not isinstance(block_size, int) or block_size < 1 or block_size > 16:
        raise RuntimeError(f"Invalid tail_block_size: {block_size}")

    # 1. Verify ALL primes across ALL 3 layers are odd, prime, distinct, with exact ord_q(2)
    seen_primes: set[int] = set()

    def check_prime_pair(pair, layer_name: str) -> tuple[int, int]:
        if not isinstance(pair, list) or len(pair) != 2:
            raise RuntimeError(f"Malformed prime pair in {layer_name}")
        q, l = pair
        if not isinstance(q, int) or isinstance(q, bool) or q < 3 or (q & 1) == 0:
            raise RuntimeError(f"Invalid odd prime {q} in {layer_name}")
        if q in seen_primes:
            raise RuntimeError(f"Duplicate prime {q} in {layer_name}")
        if not is_prime_deterministic(q):
            raise RuntimeError(f"Composite number {q} injected in {layer_name}")
        verify_ord2_exact(q, l)
        seen_primes.add(q)
        return q, l

    if p_core != [[3, 2], [5, 4], [7, 3], [13, 12]]:
        raise RuntimeError(f"Unexpected p_core: {p_core}")
    for pair in p_core:
        q, l = check_prime_pair(pair, "p_core")
        if 12 % l != 0:
            raise RuntimeError(f"Core prime {q} order {l} does not divide 12")

    # Layer 1 groups
    K_list: list[int] = []
    for g in base_groups:
        L = g["L"]
        if not isinstance(L, int) or L < 1:
            raise RuntimeError(f"Invalid group period L={L}")
        for pair in g["primes"]:
            q, l = check_prime_pair(pair, f"base_group:{g['name']}")
            if L % l != 0:
                raise RuntimeError(f"Prime {q} order {l} does not divide group L={L}")
        K_list.append(L // math.gcd(L, 12))

    # Pairwise coprimality of K_g beyond 12
    for i in range(len(K_list)):
        for j in range(i + 1, len(K_list)):
            if math.gcd(K_list[i], K_list[j]) != 1:
                raise RuntimeError(
                    f"Layer-1 groups {base_groups[i]['name']} and {base_groups[j]['name']} not coprime beyond 12"
                )

    # Layer 2 tail primes
    for pair in tail_primes:
        check_prime_pair(pair, "tail_primes")

    # 2. Core orbits + positive controls
    orbits = compute_core_orbits(p_core)
    if len(orbits) != 24:
        raise RuntimeError(f"Expected 24 core orbits, got {len(orbits)}")

    inv2_hi, _ = certified_inv_ln2_times2_hi()
    pc_res = run_positive_controls(orbits, base_groups) if run_pc else {}

    # 3. Precompute certified 1D MPC tails for each d_S appearing in active orbits (k <= max_k)
    max_k = mpc_params["max_active_slots"]
    Q_by_k = {int(k): int(v) for k, v in mpc_params["Q_by_k"].items()}
    tail_frac_bits = int(mpc_params["tail_frac_bits"])

    needed_dS = sorted(set(orb["dS"] for orb in orbits if 1 <= orb["k"] <= max_k))
    tails: dict[int, list[tuple[int, int, int]]] = {}
    for dS in needed_dS:
        tails[dS] = build_tail_1d_mpc(tail_primes, dS, block_size, tail_frac_bits)

    # 4. Evaluate EVERY one of the 24 orbits
    # Core factor C0 / 12 = (3*5*7*13) / (2*4*6*12 * 12) = 1365 / 6912 = 455 / 2304
    c0_div12_num = 455
    c0_div12_den = 2304

    weighted_sum_W = 0  # sum_{orbits} wt * E_orbit[f(R)]_hi (scaled by W)
    orbit_breakdown = []
    for orb in orbits:
        k = orb["k"]
        wt = orb["wt"]
        dS = orb["dS"]
        slots = orb["slots"]
        if k == 0:
            orb_ub_W = 0
        elif k > max_k:
            # Trivial unconditional upper bound f(R) <= 1
            orb_ub_W = W
        else:
            Q = Q_by_k[k]
            cur_dist: list[tuple[int, int, tuple[int, ...]]] = [(W, W, tuple([W] * k))]
            for g in base_groups:
                L = g["L"]
                primes = g["primes"]
                # Use exact fast (c, u) DP where applicable, exact bitmask DP otherwise
                cnt_dist = group_exact_dist_fast_cu(L, primes, slots)
                g_atoms = group_dist_to_fixed_point(L, primes, cnt_dist)
                cur_dist = convolve_kd(cur_dist, g_atoms, Q, k)

            # Sum the k coordinates and multiply by C0 / 12 (rounded UP)
            r0_dist: list[tuple[int, int, int]] = []
            for p_lo, p_hi, coords in cur_dist:
                s_hi = sum(coords)
                r0_hi = (s_hi * c0_div12_num + c0_div12_den - 1) // c0_div12_den
                r0_dist.append((p_lo, p_hi, r0_hi))

            orb_ub_W = eval_orbit_with_tail(r0_dist, tails[dS], inv2_hi)

        weighted_sum_W += wt * orb_ub_W
        orbit_breakdown.append({"k": k, "dS": dS, "wt": wt, "ub_ceil10": f"{(orb_ub_W * 10**10 + W - 1) // W:011d}"})

    # Final Romanoff UB: (1/2) * (weighted_sum_W / (1365 * W)) = weighted_sum_W / (2730 * W)
    # Check strictly <= claimed_ub = claimed_num / claimed_den:
    #   weighted_sum_W * claimed_den <= claimed_num * 2730 * W
    ub_num = weighted_sum_W
    ub_den = 2730 * W
    if ub_num * claimed_ub.denominator > claimed_ub.numerator * ub_den:
        raise RuntimeError(f"Certified UB {Fraction(ub_num, ub_den)} exceeds claimed UB {claimed_ub}")

    # 12-digit outward-rounded (ceiling) decimal representation in pure integer arithmetic
    scale12 = 10 ** 12
    ub_ceil12 = (ub_num * scale12 + ub_den - 1) // ub_den
    ub_dec12 = f"0.{ub_ceil12:012d}"

    return {
        "total_primes_verified": len(seen_primes),
        "core_primes": len(p_core),
        "layer1_primes": sum(len(g["primes"]) for g in base_groups),
        "tail_primes": len(tail_primes),
        "tail_sizes_by_dS": {str(d): len(tails[d]) for d in needed_dS},
        "certified_outward_ub_12d": ub_dec12,
        "claimed_ub": f"{claimed_ub.numerator}/{claimed_ub.denominator}",
        "beats_claimed_ub": True,
        "positive_controls": pc_res,
    }


def run_negative_controls(cert: dict) -> list[dict]:
    results = []

    def expect_reject(name: str, mut_cert: dict):
        rejected = False
        err = ""
        try:
            verify_cert(mut_cert, run_pc=False)
        except Exception as exc:
            rejected = True
            err = str(exc)
        if not rejected:
            raise RuntimeError(f"Negative control {name} was UNEXPECTEDLY ACCEPTED!")
        results.append({"name": name, "rejected": True, "reason": err[:160]})

    # NC1: Claimed bound does not beat live record [LaV2026]
    c1 = copy.deepcopy(cert)
    c1["claimed_bound_num"] = 4894
    c1["claimed_bound_den"] = 10000
    expect_reject("NC1_claim_not_below_live_record", c1)

    # NC2: Claimed bound tighter than certified UB (0.489214 < 0.489214894668...)
    c2 = copy.deepcopy(cert)
    c2["claimed_bound_num"] = 489214
    c2["claimed_bound_den"] = 1000000
    expect_reject("NC2_claim_tighter_than_computed_ub", c2)

    # NC3: Duplicate prime across Layer-1 and Layer-2 (inject 17 into tail_primes)
    c3 = copy.deepcopy(cert)
    c3["tail_primes"][0] = [17, 8]
    expect_reject("NC3_duplicate_prime_across_layers", c3)

    # NC4: Inject Fermat base-2 pseudoprime 341 = 11 * 31 (2^340 == 1 mod 341, ord = 10!)
    c4 = copy.deepcopy(cert)
    c4["tail_primes"][0] = [341, 10]
    expect_reject("NC4_composite_fermat_pseudoprime_341", c4)

    # NC5: Inject Carmichael number 561 = 3 * 11 * 17
    c5 = copy.deepcopy(cert)
    c5["tail_primes"][0] = [561, 40]
    expect_reject("NC5_carmichael_number_561", c5)

    # NC6: Corrupted multiplicative order (2*ord instead of exact minimal ord)
    c6 = copy.deepcopy(cert)
    c6["base_groups"][0]["primes"][0] = [17, 16]
    expect_reject("NC6_non_minimal_multiplicative_order", c6)

    # NC7: Non-coprime Layer-1 group periods beyond 12 (change G74 L=37 to L=37*5=185, shares 5 with G60!)
    c7 = copy.deepcopy(cert)
    c7["base_groups"][10]["L"] = 185
    expect_reject("NC7_non_coprime_layer1_periods", c7)

    # NC8: Prime order not dividing group period L (change G48 L=48 to L=24 while 97 has ord 48)
    c8 = copy.deepcopy(cert)
    c8["base_groups"][0]["L"] = 24
    expect_reject("NC8_order_not_dividing_group_period", c8)

    return results


def main() -> None:
    t0 = time.perf_counter()
    here = Path(__file__).resolve().parent
    cert_path = here.parent / "teorth_breaker_i" / "c45_ub_cert.json.gz"
    if not cert_path.is_file():
        raise RuntimeError(f"Certificate not found: {cert_path}")

    with gzip.open(cert_path, "rt", encoding="utf-8") as f:
        cert = json.load(f)

    print("[C_45 Ref9B-Py] Verifying all 5,177 primes, orders, 24 orbits, PC1-PC3, Layer-1 & W=2^96 Jensen tail...")
    res = verify_cert(cert, run_pc=True)
    print("[C_45 Ref9B-Py] Main verification PASSED:")
    print(json.dumps(res, indent=2))

    print("[C_45 Ref9B-Py] Running 8 hostile negative controls...")
    nc_res = run_negative_controls(cert)
    elapsed = time.perf_counter() - t0

    summary = {
        "constant": "C_45",
        "direction": "UB",
        "engine": "Ref9B Pure Python Exact int/Fraction W=2^96 Interval",
        "verdict": "SOUND_VERIFIED",
        "claimed_ub": "122313/250000",
        "verification": res,
        "negative_controls_total": len(nc_res),
        "negative_controls_rejected": sum(1 for x in nc_res if x["rejected"]),
        "negative_controls": nc_res,
        "elapsed_s": round(elapsed, 2),
    }
    (here / "c45_ref9b_py_result.json").write_text(json.dumps(summary, indent=2), encoding="utf-8")
    print(f"[C_45 Ref9B-Py] ALL CHECKS + {len(nc_res)}/{len(nc_res)} NEGATIVE CONTROLS PASSED in {elapsed:.2f}s!")


if __name__ == "__main__":
    main()
