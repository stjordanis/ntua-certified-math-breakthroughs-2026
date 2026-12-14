import json, time, sys
from fractions import Fraction
from pathlib import Path
import numpy as np

OUT_DIR = Path(__file__).resolve().parent
npy_path = Path(sys.argv[1]) if len(sys.argv) > 1 else (OUT_DIR / "c1a_ub_wave9_best.npy")
a_raw = np.load(npy_path).astype(np.float64)
n = len(a_raw)
a_raw = np.maximum(a_raw, 0.0)
a_raw = a_raw / np.max(a_raw)

SCALE = 10**9
A = [int(round(float(x) * SCALE)) for x in a_raw]
assert len(A) == n and all(v >= 0 for v in A) and sum(A) > 0

(OUT_DIR / "c1a_ub_wave9_exact_int.json").write_text(json.dumps({"n": n, "scale": SCALE, "A": A}))

# 3 NTT primes > 4.6e8; product ~ 4.7e26 >> 45000 * 10^18 = 4.5e22!
PRIMES = [998244353, 1004535809, 469762049]
max_possible = n * (max(A) ** 2)
P_prod = PRIMES[0] * PRIMES[1] * PRIMES[2]
assert P_prod > 100 * max_possible, f"NTT modulus too small: {P_prod} vs {max_possible}"

def ntt_convolve_mod(vec, mod, root=3):
    m = 2 * len(vec) - 1
    size = 1 << (m - 1).bit_length()
    a = [v % mod for v in vec] + [0] * (size - len(vec))
    j = 0
    for i in range(1, size):
        bit = size >> 1
        while j & bit:
            j ^= bit; bit >>= 1
        j ^= bit
        if i < j: a[i], a[j] = a[j], a[i]
    length = 2
    while length <= size:
        wlen = pow(root, (mod - 1) // length, mod)
        half = length >> 1
        for i in range(0, size, length):
            w = 1
            for k in range(i, i + half):
                u = a[k]
                v = (a[k + half] * w) % mod
                a[k] = u + v if u + v < mod else u + v - mod
                a[k + half] = u - v if u >= v else u - v + mod
                w = (w * wlen) % mod
        length <<= 1
    for i in range(size): a[i] = (a[i] * a[i]) % mod
    j = 0
    for i in range(1, size):
        bit = size >> 1
        while j & bit:
            j ^= bit; bit >>= 1
        j ^= bit
        if i < j: a[i], a[j] = a[j], a[i]
    inv_root = pow(root, mod - 2, mod)
    length = 2
    while length <= size:
        wlen = pow(inv_root, (mod - 1) // length, mod)
        half = length >> 1
        for i in range(0, size, length):
            w = 1
            for k in range(i, i + half):
                u = a[k]
                v = (a[k + half] * w) % mod
                a[k] = u + v if u + v < mod else u + v - mod
                a[k + half] = u - v if u >= v else u - v + mod
                w = (w * wlen) % mod
        length <<= 1
    inv_n = pow(size, mod - 2, mod)
    return [(a[i] * inv_n) % mod for i in range(m)]

t0 = time.time()
p0, p1, p2 = PRIMES
r0 = ntt_convolve_mod(A, p0)
r1 = ntt_convolve_mod(A, p1)
r2 = ntt_convolve_mod(A, p2)

inv_p0_p1 = pow(p0, p1 - 2, p1)
p01 = p0 * p1
inv_p01_p2 = pow(p01 % p2, p2 - 2, p2)
C = []
for c0, c1, c2 in zip(r0, r1, r2):
    t1 = ((c1 - c0) * inv_p0_p1) % p1
    x01 = c0 + p0 * t1
    t2 = ((c2 - x01 % p2) * inv_p01_p2) % p2
    C.append(x01 + p01 * t2)

S_A = sum(A)
assert sum(C) == S_A * S_A, "EXACT sum(C) != sum(A)^2!"
argmax_r = max(range(len(C)), key=lambda r: C[r])
max_C = C[argmax_r]
for r in sorted(set([0, 1, argmax_r, len(C) // 2, len(C) - 2, len(C) - 1])):
    lo = max(0, r - n + 1); hi = min(n - 1, r)
    assert sum(A[i] * A[r - i] for i in range(lo, hi + 1)) == C[r], f"Direct mismatch at r={r}!"

exact_frac = Fraction(2 * n * max_C, S_A * S_A)
dec30 = (exact_frac.numerator * 10**30) // exact_frac.denominator
dec30_hi = (exact_frac.numerator * 10**30 + exact_frac.denominator - 1) // exact_frac.denominator
s_lo = f"{dec30 // 10**30}.{dec30 % 10**30:030d}"
s_hi = f"{dec30_hi // 10**30}.{dec30_hi % 10**30:030d}"
elapsed = time.time() - t0
print(f"Pure-Python EXACT integer NTT+CRT verified in {elapsed:.2f}s (n={n}, argmax={argmax_r})")
print(f"EXACT RATIONAL C1a <= {exact_frac.numerator} / {exact_frac.denominator}")
print(f"Exact 30-digit interval: [{s_lo}, {s_hi}]")
print(f"Beats Wave 6 (1.503160632357): {exact_frac < Fraction(1503160632357, 10**12)}")
print(f"Beats SOTA   (1.5028628587):   {exact_frac < Fraction(15028628587, 10**10)}")

(OUT_DIR / "c1a_ub_wave9_exact_verified.json").write_text(json.dumps({
    "status": "CERTIFIED_TIER_2_EXACT_RATIONAL_STEP_WITNESS",
    "n": n, "argmax_r": argmax_r,
    "exact_numerator": str(exact_frac.numerator),
    "exact_denominator": str(exact_frac.denominator),
    "decimal_lo_30": s_lo, "decimal_hi_30": s_hi,
    "float_val": float(exact_frac),
    "beats_wave6_1_503160632357": bool(exact_frac < Fraction(1503160632357, 10**12)),
    "beats_alphaevolve_1_5031635547": bool(exact_frac < Fraction(15031635547, 10**10)),
    "beats_sota_1_5028628587": bool(exact_frac < Fraction(15028628587, 10**10)),
    "elapsed_s": round(elapsed, 2),
}, indent=2))
