import sys, gzip, time, hashlib, ctypes, json
from fractions import Fraction
from decimal import Decimal, getcontext
import numpy as np

"""
Independent Zero-Float Exact Upper-Bound Verifier #2:
  Uses libgmp.so.10 (__gmpn_sqr) carry-free 192-bit-per-coefficient Kronecker squaring
  (NO NTT, NO FFT, NO floats anywhere!) + direct O(N) peak re-sum + sum conservation check!
"""

def exact_sum_u64(arr):
    # Split each uint64 into 32-bit halves: 2^20 * 2^32 = 2^52 < 2^64 -> ZERO overflow!
    lo = arr & np.uint64(0xFFFFFFFF)
    hi = arr >> np.uint64(32)
    step = 1 << 20
    s_lo = sum(int(x) for x in np.add.reduceat(lo, np.arange(0, len(arr), step)))
    s_hi = sum(int(x) for x in np.add.reduceat(hi, np.arange(0, len(arr), step)))
    return s_lo + (s_hi << 32)

def verify_gmp_kronecker(path_gz_or_raw):
    t0 = time.time()
    raw_bytes = gzip.open(path_gz_or_raw, "rb").read() if path_gz_or_raw.endswith(".gz") else open(path_gz_or_raw, "rb").read()
    sha_file = hashlib.sha256(open(path_gz_or_raw, "rb").read()).hexdigest()
    w = np.frombuffer(raw_bytes, dtype="<i8")
    N = len(w)
    assert np.all(w >= 0), "Negative weight found!"
    max_w = int(w.max())
    zeros = int(np.sum(w == 0))
    S = exact_sum_u64(w.astype(np.uint64))
    # Check max possible convolution entry < 2^192
    # Each coefficient gets 3 uint64 limbs (192 bits). Max entry <= N * max_w^2.
    assert N * (max_w ** 2) < (1 << 192), "192-bit Kronecker stride overflow!"

    # Pack w into N * 3 uint64 limbs (192-bit little-endian stride per coefficient)
    limbs_in = np.zeros(N * 3, dtype=np.uint64)
    limbs_in[0::3] = w.astype(np.uint64)
    # Trim trailing zeros for __gmpn_sqr (GMP requires most-significant limb != 0)
    nz = np.nonzero(limbs_in)[0]
    n_in = int(nz[-1]) + 1
    limbs_out = np.zeros(2 * n_in, dtype=np.uint64)

    gmp = ctypes.CDLL("libgmp.so.10")
    gmp.__gmpn_sqr.argtypes = [ctypes.c_void_p, ctypes.c_void_p, ctypes.c_size_t]
    gmp.__gmpn_sqr.restype = None
    t_sq0 = time.time()
    gmp.__gmpn_sqr(limbs_out.ctypes.data, limbs_in.ctypes.data, ctypes.c_size_t(n_in))
    t_sq = time.time() - t_sq0

    # Pad limbs_out to (2*N - 1) * 3 limbs
    L = 2 * N - 1
    full_limbs = np.zeros(L * 3, dtype=np.uint64)
    full_limbs[:min(len(limbs_out), L * 3)] = limbs_out[:min(len(limbs_out), L * 3)]
    c0 = full_limbs[0::3]
    c1 = full_limbs[1::3]
    c2 = full_limbs[2::3]

    # Exact lexicographic argmax over (c2, c1, c0) with ZERO floats!
    max_c2 = c2.max()
    m2 = np.flatnonzero(c2 == max_c2)
    max_c1 = c1[m2].max()
    m1 = m2[c1[m2] == max_c1]
    max_c0 = c0[m1].max()
    m0 = m1[c0[m1] == max_c0]
    peak_lag = int(m0[0])
    peak_M = int(c0[peak_lag]) + (int(c1[peak_lag]) << 64) + (int(c2[peak_lag]) << 128)

    # Exact sum conservation: sum_k c_k == S^2
    sum_c0 = exact_sum_u64(c0)
    sum_c1 = exact_sum_u64(c1)
    sum_c2 = exact_sum_u64(c2)
    total_conv = sum_c0 + (sum_c1 << 64) + (sum_c2 << 128)
    assert total_conv == S * S, f"Sum conservation FAILED: {total_conv} != {S*S}"

    # Direct O(N) exact integer re-sum at peak_lag (in Python arbitrary-precision int!)
    i0 = max(0, peak_lag - N + 1)
    i1 = min(N - 1, peak_lag)
    # Chunked exact dot product
    w_a = w[i0:i1+1]
    w_b = w[peak_lag - i1 : peak_lag - i0 + 1][::-1]
    direct_M = 0
    for j in range(0, len(w_a), 4096):
        aa = w_a[j:j+4096].tolist()
        bb = w_b[j:j+4096].tolist()
        for x, y in zip(aa, bb):
            direct_M += x * y
    assert direct_M == peak_M, f"Direct peak re-sum FAILED: {direct_M} != {peak_M}"

    frac = Fraction(2 * N * peak_M, S * S)
    getcontext().prec = 50
    dec = Decimal(frac.numerator) / Decimal(frac.denominator)

    out = {
        "verifier": "Independent Zero-Float Verifier #2 (libgmp.so.10 __gmpn_sqr 192-bit Kronecker squaring)",
        "file": path_gz_or_raw,
        "sha256": sha_file,
        "N": N,
        "zeros": zeros,
        "max_w": max_w,
        "S": str(S),
        "peak_lag": peak_lag,
        "peak_M": str(peak_M),
        "exact_numerator": str(frac.numerator),
        "exact_denominator": str(frac.denominator),
        "decimal_30dp": str(dec)[:32],
        "sum_conservation_ok": True,
        "direct_peak_ok": True,
        "gmp_sqr_sec": round(t_sq, 3),
        "total_sec": round(time.time() - t0, 3),
    }
    print(json.dumps(out, indent=2))
    return out

if __name__ == "__main__":
    verify_gmp_kronecker(sys.argv[1])
