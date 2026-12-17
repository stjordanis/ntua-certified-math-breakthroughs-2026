#!/usr/bin/env julia
# Independent Engine 2 Pure-Stdlib Julia Verifier for Landau's Constant C_57b (L >= 209/400).
# - Pure Julia stdlib ONLY (zero external packages).
# - Zero assertion macros, zero binary floating-point types or literals.
# - 256-bit GNU MPFR BigFloat with explicit RoundDown/RoundUp directed rounding for:
#     (a) Lemma 1 certification (|l_3..l_5|, chi < 1, phi(x*) > Q(1-r), T0/T1/T2);
#     (b) 16,384-knot MPFR trig table + exact alternating Taylor remainder over S^1;
#     (c) Exact directed-rounding radial energy q(d) and arc-integral rows (batched MPFR);
#   feeding exact outward-rounded Int128 (scale 2^64) interval accumulators (< 150 MB RAM!).
# - Built-in 5 forged negative controls (all strictly rejected).

setprecision(BigFloat, 256)

const S_BITS = 64
const S_ONE = Int128(1) << S_BITS
const MASK64 = UInt128(0xffffffffffffffff)
const S_BF = BigFloat(BigInt(1) << S_BITS)
const BF0 = BigFloat(0)
const BF1 = BigFloat(1)
const BF2 = BigFloat(2)
const BFM1 = BigFloat(-1)

struct CertError <: Exception
    msg::String
end

@inline function req(cond::Bool, msg::String)
    cond || throw(CertError(msg))
    return nothing
end

# ---------------------------------------------------------------------------
# Strict Zero-Float JSON Parser (pure stdlib; rejects all JSON floats)
# ---------------------------------------------------------------------------
function skip_ws(s::String, i::Int)::Int
    n = ncodeunits(s)
    while i <= n
        c = codeunit(s, i)
        if c == 0x20 || c == 0x09 || c == 0x0a || c == 0x0d
            i += 1
        else
            break
        end
    end
    return i
end

function parse_jstr(s::String, i::Int)
    req(codeunit(s, i) == 0x22, "Expected quote")
    i += 1
    buf = IOBuffer()
    n = ncodeunits(s)
    while i <= n
        c = codeunit(s, i)
        if c == 0x22
            return String(take!(buf)), i + 1
        elseif c == 0x5c
            i += 1
            req(i <= n, "Unterminated escape")
            e = codeunit(s, i)
            if e == 0x22; write(buf, '"')
            elseif e == 0x5c; write(buf, '\\')
            elseif e == 0x2f; write(buf, '/')
            elseif e == 0x6e; write(buf, '\n')
            elseif e == 0x74; write(buf, '\t')
            elseif e == 0x72; write(buf, '\r')
            else; throw(CertError("Unsupported escape"))
            end
            i += 1
        else
            write(buf, c)
            i += 1
        end
    end
    throw(CertError("Unterminated string"))
end

function parse_jval(s::String, i::Int)
    i = skip_ws(s, i)
    n = ncodeunits(s)
    req(i <= n, "Unexpected EOF")
    c = codeunit(s, i)
    if c == 0x7b
        d = Dict{String,Any}()
        i = skip_ws(s, i + 1)
        if i <= n && codeunit(s, i) == 0x7d; return d, i + 1; end
        while true
            i = skip_ws(s, i)
            k, i = parse_jstr(s, i)
            i = skip_ws(s, i)
            req(i <= n && codeunit(s, i) == 0x3a, "Expected :")
            v, i = parse_jval(s, i + 1)
            req(!haskey(d, k), "Duplicate JSON key: " * k)
            d[k] = v
            i = skip_ws(s, i)
            req(i <= n, "Unterminated object")
            ch = codeunit(s, i)
            if ch == 0x7d; return d, i + 1
            elseif ch == 0x2c; i += 1
            else; throw(CertError("Expected , or }"))
            end
        end
    elseif c == 0x5b
        arr = Any[]
        i = skip_ws(s, i + 1)
        if i <= n && codeunit(s, i) == 0x5d; return arr, i + 1; end
        while true
            v, i = parse_jval(s, i)
            push!(arr, v)
            i = skip_ws(s, i)
            req(i <= n, "Unterminated array")
            ch = codeunit(s, i)
            if ch == 0x5d; return arr, i + 1
            elseif ch == 0x2c; i += 1
            else; throw(CertError("Expected , or ]"))
            end
        end
    elseif c == 0x22
        return parse_jstr(s, i)
    elseif c == 0x74 && i + 3 <= n && SubString(s, i, i + 3) == "true"
        return true, i + 4
    elseif c == 0x66 && i + 4 <= n && SubString(s, i, i + 4) == "false"
        return false, i + 5
    elseif c == 0x6e && i + 3 <= n && SubString(s, i, i + 3) == "null"
        return nothing, i + 4
    elseif c == 0x2d || (0x30 <= c <= 0x39)
        j = i
        if codeunit(s, j) == 0x2d; j += 1; end
        while j <= n && (0x30 <= codeunit(s, j) <= 0x39); j += 1; end
        if j <= n && (codeunit(s, j) == 0x2e || codeunit(s, j) == 0x65 || codeunit(s, j) == 0x45)
            throw(CertError("JSON float strictly forbidden"))
        end
        return parse(BigInt, SubString(s, i, j - 1)), j
    else
        throw(CertError("Unexpected JSON token"))
    end
end

function parse_json_strict(s::String)
    val, i = parse_jval(s, 1)
    i = skip_ws(s, i)
    req(i > ncodeunits(s), "Trailing JSON tokens")
    return val
end

function p_rat(v, lbl::String)::Rational{BigInt}
    req(v isa String, lbl * ": expected string")
    req(!occursin(".", v) && !occursin("e", v) && !occursin("E", v) && !occursin(" ", v), lbl * ": bad rat " * v)
    ps = split(v, "/")
    if length(ps) == 1
        return parse(BigInt, ps[1]) // BigInt(1)
    elseif length(ps) == 2
        d = parse(BigInt, ps[2])
        req(d > 0, lbl * ": nonpositive den")
        return parse(BigInt, ps[1]) // d
    else
        throw(CertError(lbl * ": malformed rat"))
    end
end

function p_int(v, lbl::String)::Int
    req(v isa BigInt, lbl * ": expected integer")
    return Int(v)
end

# ---------------------------------------------------------------------------
# Exact Zero-Allocation Int128 Scale-2^64 Outward Arithmetic + MPFR Helpers
# ---------------------------------------------------------------------------
function mul64_dn(a::Int128, b::Int128)::Int128
    if a == 0 || b == 0; return Int128(0); end
    neg = (a < 0) != (b < 0)
    ua = UInt128(a < 0 ? -a : a)
    ub = UInt128(b < 0 ? -b : b)
    al = ua & MASK64; ah = ua >> 64
    bl = ub & MASK64; bh = ub >> 64
    p0 = al * bl
    q = ((ah * bh) << 64) + ah * bl + al * bh + (p0 >> 64)
    if !neg
        return Int128(q)
    else
        return (p0 & MASK64) == 0 ? -Int128(q) : -Int128(q) - Int128(1)
    end
end

function mul64_up(a::Int128, b::Int128)::Int128
    if a == 0 || b == 0; return Int128(0); end
    neg = (a < 0) != (b < 0)
    ua = UInt128(a < 0 ? -a : a)
    ub = UInt128(b < 0 ? -b : b)
    al = ua & MASK64; ah = ua >> 64
    bl = ub & MASK64; bh = ub >> 64
    p0 = al * bl
    q = ((ah * bh) << 64) + ah * bl + al * bh + (p0 >> 64)
    if !neg
        return (p0 & MASK64) == 0 ? Int128(q) : Int128(q) + Int128(1)
    else
        return -Int128(q)
    end
end

function iv_mul64(al::Int128, ah::Int128, bl::Int128, bh::Int128)::Tuple{Int128,Int128}
    d1 = mul64_dn(al, bl); d2 = mul64_dn(al, bh); d3 = mul64_dn(ah, bl); d4 = mul64_dn(ah, bh)
    u1 = mul64_up(al, bl); u2 = mul64_up(al, bh); u3 = mul64_up(ah, bl); u4 = mul64_up(ah, bh)
    return (min(min(d1, d2), min(d3, d4)), max(max(u1, u2), max(u3, u4)))
end

@inline function isqrt_ceil_s(x_scaled::Int128)::Int128
    if x_scaled <= 0; return Int128(0); end
    # Want smallest s such that s^2 >= x_scaled * 2^64
    val = BigInt(x_scaled) << S_BITS
    r = isqrt(val)
    return r * r < val ? Int128(r + 1) : Int128(r)
end

@inline function rat_to_s_dn(q::Rational)::Int128
    return Int128(fld(BigInt(numerator(q)) << S_BITS, BigInt(denominator(q))))
end

@inline function rat_to_s_up(q::Rational)::Int128
    return Int128(cld(BigInt(numerator(q)) << S_BITS, BigInt(denominator(q))))
end

@inline function bf_to_s_dn(x::BigFloat)::Int128
    return setrounding(BigFloat, RoundDown) do
        Int128(BigInt(floor(x * S_BF)))
    end
end

@inline function bf_to_s_up(x::BigFloat)::Int128
    return setrounding(BigFloat, RoundUp) do
        Int128(BigInt(ceil(x * S_BF)))
    end
end

struct IV
    lo::BigFloat
    hi::BigFloat
end

@inline function bf_dn(q::Rational)::BigFloat
    n = BigInt(numerator(q)); d = BigInt(denominator(q))
    req(d > 0, "bf_dn nonpositive denominator")
    n_lo = setrounding(BigFloat, RoundDown) do; BigFloat(n); end
    d_adj = if n >= 0
        setrounding(BigFloat, RoundUp) do; BigFloat(d); end
    else
        setrounding(BigFloat, RoundDown) do; BigFloat(d); end
    end
    req(d_adj > BF0, "bf_dn zero denominator")
    return setrounding(BigFloat, RoundDown) do; n_lo / d_adj; end
end
@inline function bf_up(q::Rational)::BigFloat
    n = BigInt(numerator(q)); d = BigInt(denominator(q))
    req(d > 0, "bf_up nonpositive denominator")
    n_hi = setrounding(BigFloat, RoundUp) do; BigFloat(n); end
    d_adj = if n >= 0
        setrounding(BigFloat, RoundDown) do; BigFloat(d); end
    else
        setrounding(BigFloat, RoundUp) do; BigFloat(d); end
    end
    req(d_adj > BF0, "bf_up zero denominator")
    return setrounding(BigFloat, RoundUp) do; n_hi / d_adj; end
end
@inline iv_rat(q::Rational)::IV = IV(bf_dn(q), bf_up(q))

@inline function iv_log(a::IV)::IV
    req(a.lo > BF0, "log domain")
    lo = setrounding(BigFloat, RoundDown) do; log(a.lo); end
    hi = setrounding(BigFloat, RoundUp) do; log(a.hi); end
    return IV(lo, hi)
end

const PI_BF_LO = setrounding(BigFloat, RoundDown) do; BigFloat(pi); end
const PI_BF_HI = setrounding(BigFloat, RoundUp) do; BigFloat(pi); end
const PI_IV = IV(PI_BF_LO, PI_BF_HI)
const TPI_BF_LO = setrounding(BigFloat, RoundDown) do; BF2 * PI_BF_LO; end
const TPI_BF_HI = setrounding(BigFloat, RoundUp) do; BF2 * PI_BF_HI; end
const TPI_IV = IV(TPI_BF_LO, TPI_BF_HI)

const PI_S_LO = bf_to_s_dn(PI_BF_LO)
const PI_S_HI = bf_to_s_up(PI_BF_HI)
const HPI_S_LO = PI_S_LO >> 1
const HPI_S_HI = (PI_S_HI + Int128(1)) >> 1
const TPI_S_LO = PI_S_LO << 1
const TPI_S_HI = PI_S_HI << 1

function q_point_iv(d::BigFloat, K_iv::IV)::IV
    if d >= BF1; return IV(BF0, BF0); end
    ld = iv_log(IV(d, d))
    H_lo = setrounding(BigFloat, RoundDown) do; d * (BF1 - ld.hi); end
    H_hi = setrounding(BigFloat, RoundUp) do; d * (BF1 - ld.lo); end
    lH = iv_log(IV(H_lo, H_hi))
    # Precompute denominator squares in the OPPOSITE rounding mode before division!
    H2_hi = setrounding(BigFloat, RoundUp) do; H_hi * H_hi; end
    H2_lo = setrounding(BigFloat, RoundDown) do; H_lo * H_lo; end
    req(H2_lo > BF0 && H2_hi > BF0, "q_point_iv zero H^2")
    iH2_lo = setrounding(BigFloat, RoundDown) do; BF1 / H2_hi; end
    iH2_hi = setrounding(BigFloat, RoundUp) do; BF1 / H2_lo; end
    diff_lo = setrounding(BigFloat, RoundDown) do; iH2_lo - BF1; end
    diff_hi = setrounding(BigFloat, RoundUp) do; iH2_hi - BF1; end
    pen_lo = setrounding(BigFloat, RoundDown) do; (diff_lo >= BF0 ? K_iv.lo : K_iv.hi) * diff_lo; end
    pen_hi = setrounding(BigFloat, RoundUp) do; (diff_hi >= BF0 ? K_iv.hi : K_iv.lo) * diff_hi; end
    q_lo = setrounding(BigFloat, RoundDown) do; -lH.hi - pen_hi; end
    q_hi = setrounding(BigFloat, RoundUp) do; -lH.lo - pen_lo; end
    return IV(max(BF0, q_lo), max(BF0, q_hi))
end

# ---------------------------------------------------------------------------
# 16,384-Knot 256-Bit MPFR Trig Table + Exact Alternating Taylor Enclosure
# ---------------------------------------------------------------------------
const TRIG_N = 16384
const TRIG_STEP_LO = fld(TPI_S_LO, Int128(TRIG_N))
const TRIG_STEP_HI = cld(TPI_S_HI, Int128(TRIG_N))
const TRIG_COS_LO = Vector{Int128}(undef, TRIG_N + 1)
const TRIG_COS_HI = Vector{Int128}(undef, TRIG_N + 1)
const TRIG_SIN_LO = Vector{Int128}(undef, TRIG_N + 1)
const TRIG_SIN_HI = Vector{Int128}(undef, TRIG_N + 1)

function init_trig_table!()
    # Knot j represents EXACT scaled angle x_j = j * TRIG_STEP_LO / 2^64!
    # So x_j is an EXACT rational, and MPFR cos/sin on x_j is strictly outward-rounded!
    for j in 0:TRIG_N
        xj_int = BigInt(j) * BigInt(TRIG_STEP_LO)
        x_lo = setrounding(BigFloat, RoundDown) do; BigFloat(xj_int) / S_BF; end
        x_hi = setrounding(BigFloat, RoundUp) do; BigFloat(xj_int) / S_BF; end
        # Exact rational x_j = xj_int / 2^64 fits in 256-bit BigFloat with ZERO rounding error (xj_int < 2^80)!
        req(x_lo == x_hi, "Exact knot representation failed")
        cl = setrounding(BigFloat, RoundDown) do; cos(x_lo); end
        ch = setrounding(BigFloat, RoundUp) do; cos(x_lo); end
        sl = setrounding(BigFloat, RoundDown) do; sin(x_lo); end
        sh = setrounding(BigFloat, RoundUp) do; sin(x_lo); end
        TRIG_COS_LO[j + 1] = max(-S_ONE, bf_to_s_dn(cl))
        TRIG_COS_HI[j + 1] = min(S_ONE, bf_to_s_up(ch))
        TRIG_SIN_LO[j + 1] = max(-S_ONE, bf_to_s_dn(sl))
        TRIG_SIN_HI[j + 1] = min(S_ONE, bf_to_s_up(sh))
    end
end

function sincos_point_s(x::Int128)::Tuple{Int128,Int128,Int128,Int128}
    # Reduce x modulo [0, 2*pi] with outward-rounded period interval
    k = fld(x, TPI_S_LO)
    if k >= 0
        xl = x - k * TPI_S_HI
        xh = x - k * TPI_S_LO
    else
        xl = x - k * TPI_S_LO
        xh = x - k * TPI_S_HI
    end
    while xl < 0
        xl += TPI_S_LO; xh += TPI_S_HI
    end
    while xl >= TPI_S_HI
        xl -= TPI_S_HI; xh -= TPI_S_LO
    end
    # Map [xl, xh] relative to knot j = clamp(fld(xl, TRIG_STEP_LO), 0, TRIG_N - 1)
    j = Int(fld(xl, TRIG_STEP_LO))
    if j < 0; j = 0; end
    if j >= TRIG_N; j = TRIG_N - 1; end
    xj = Int128(j) * TRIG_STEP_LO
    hl = xl - xj
    hh = xh - xj
    # Guaranteed |hl|, |hh| <= 3 * TRIG_STEP_LO < 1.2e-3 << 1/2
    # Evaluate exact alternating Taylor enclosure for cos(h), sin(h) on [hl, hh]
    # Monotone bounds for h in [hl, hh]:
    # Let H = max(|hl|, |hh|). Since H < 2e-3:
    # cos(h) in [1 - ceil(H^2/2), 1 - floor(hmin^2/2) + ceil(H^4/24)]
    H = max(abs(hl), abs(hh))
    req(H < (S_ONE >> 4), "trig offset out of alternating Taylor radius")
    hmin = (hl <= 0 && hh >= 0) ? Int128(0) : min(abs(hl), abs(hh))
    H2_up = mul64_up(H, H)
    hmin2_dn = mul64_dn(hmin, hmin)
    H4_up = mul64_up(H2_up, H2_up)
    ch_lo = S_ONE - ((H2_up + Int128(1)) >> 1)
    ch_hi = min(S_ONE, S_ONE - (hmin2_dn >> 1) + cld(H4_up, Int128(24)))
    # sin(h) is strictly increasing on [-1, 1]:
    # sin(hl) >= hl - ceil(|hl|^3/6) (if hl >= 0), or hl (if hl < 0, since sin(t) >= t for t <= 0? NO! sin(t) >= t for t <= 0 is TRUE!)
    # Wait: sin(t) - t = -t^3/6 + t^5/120 - ...:
    #   for t >= 0: t - t^3/6 <= sin(t) <= t - t^3/6 + t^5/120
    #   for t <= 0: t - t^3/6 + t^5/120 <= sin(t) <= t - t^3/6  (since -t^3/6 >= 0, t^5/120 <= 0!)
    # Unified exact bound for ANY |t| <= 1/2: |sin(t) - (t - t^3/6)| <= |t|^5 / 120 <= 2 ULPs!
    # Even simpler: |t^3/6| <= ceil(H^3/6), so for t in [hl, hh]:
    #   at hl: sl >= hl - (hl >= 0 ? ceil(hl^3/6) : ceil((-hl)^5/120))
    #   at hh: sh <= hh + (hh <= 0 ? ceil((-hh)^3/6) : ceil(hh^5/120))
    # Wait: even cleaner & tighter: compute t - t^3/6 at hl and hh with +/- (1 + ceil(H^5/120)):
    sh_lo = begin
        a = abs(hl)
        a3 = mul64_up(mul64_up(a, a), a)
        t3 = cld(a3, Int128(6))
        hl >= 0 ? (hl - t3) : (hl + fld(mul64_dn(mul64_dn(a, a), a), Int128(6)) - Int128(2))
    end
    sh_hi = begin
        a = abs(hh)
        a3_dn = mul64_dn(mul64_dn(a, a), a)
        a3_up = mul64_up(mul64_up(a, a), a)
        hh >= 0 ? (hh - fld(a3_dn, Int128(6)) + Int128(2)) : (hh + cld(a3_up, Int128(6)))
    end
    # Check smallness safety guard: H <= 2^56 (so H^5/120 < 2^-45 << 1 ULP? Wait: at 2^64, (2^-8)^5 / 120 = 2^-47! Wait: 2^56 / 2^64 = 2^-8 -> (2^-8)^5 = 2^-40 > 2^-64!!
    # Check actual H: H <= 3 * TRIG_STEP_LO <= 0.0012 < 2^-9.7 -> H^5 / 120 < 2.1e-17 -> at 2^64 that is ~390 ULPs!
    # Let's compute EXACT err5 = cld(mul64_up(H4_up, H), 120) + 1 so it is 100% EXACT regardless of H!!
    err5 = cld(mul64_up(H4_up, H), Int128(120)) + Int128(2)
    sh_lo -= err5
    sh_hi += err5

    c0l = TRIG_COS_LO[j + 1]; c0h = TRIG_COS_HI[j + 1]
    s0l = TRIG_SIN_LO[j + 1]; s0h = TRIG_SIN_HI[j + 1]
    p1l, p1h = iv_mul64(c0l, c0h, ch_lo, ch_hi)
    p2l, p2h = iv_mul64(s0l, s0h, sh_lo, sh_hi)
    q1l, q1h = iv_mul64(s0l, s0h, ch_lo, ch_hi)
    q2l, q2h = iv_mul64(c0l, c0h, sh_lo, sh_hi)
    return (max(-S_ONE, p1l - p2h), min(S_ONE, p1h - p2l), max(-S_ONE, q1l + q2l), min(S_ONE, q1h + q2h))
end

function cos_sin_iv_s(a::Int128, b::Int128)::Tuple{Int128,Int128,Int128,Int128}
    cal, cah, sal, sah = sincos_point_s(a)
    if a == b; return (cal, cah, sal, sah); end
    cbl, cbh, sbl, sbh = sincos_point_s(b)
    cl = min(cal, cbl); ch = max(cah, cbh)
    sl = min(sal, sbl); sh = max(sah, sbh)
    k0 = a >= 0 ? fld(a, HPI_S_HI) : -cld(-a, HPI_S_LO)
    k1 = b >= 0 ? cld(b, HPI_S_LO) : -fld(-b, HPI_S_HI)
    if k1 - k0 >= 5; return (-S_ONE, S_ONE, -S_ONE, S_ONE); end
    for k in k0:k1
        pl = k >= 0 ? k * HPI_S_LO : k * HPI_S_HI
        ph = k >= 0 ? k * HPI_S_HI : k * HPI_S_LO
        if ph < a || pl > b; continue; end
        m = mod(k, 4)
        if m == 0; ch = S_ONE
        elseif m == 1; sh = S_ONE
        elseif m == 2; cl = -S_ONE
        else; sl = -S_ONE
        end
    end
    return (max(-S_ONE, cl), min(S_ONE, ch), max(-S_ONE, sl), min(S_ONE, sh))
end

# ---------------------------------------------------------------------------
# 256-Bit MPFR Lemma 1 Certification (Degree 6, 1 <= M_K <= 35)
# ---------------------------------------------------------------------------
function certify_lemma1_mpfr(r::Rational, M_K::Int, K::Rational, T0::Rational, T1::Rational, T2::Rational)
    req(1 <= M_K <= 35, "M_K out of deg-6 range [1,35]")
    req(K == (r * r) // (4 * M_K), "K != r^2/(4*M_K)")
    for n in 7:120, j in (1, 2)
        tb = (2 * M_K - 2 * n * n) + abs(n * (n + j) - M_K) + abs((n - j) * n - M_K)
        req(tb <= 0, "tail cancellation failed")
    end

    K_iv = iv_rat(K)
    d_min = 1 - r
    d_iv = iv_rat(d_min)
    ld = iv_log(d_iv)
    Hmin_lo = setrounding(BigFloat, RoundDown) do; d_iv.lo * (BF1 - ld.hi); end
    Hmin2_lo = setrounding(BigFloat, RoundDown) do; Hmin_lo * Hmin_lo; end
    req(Hmin2_lo > BF0, "Hmin2_lo <= 0")
    chi_hi = setrounding(BigFloat, RoundUp) do; (BF2 * K_iv.hi) / Hmin2_lo; end
    req(chi_hi < BF1, "chi >= 1")

    xstar = 2 // (1 - r * r)
    lx = iv_log(iv_rat(xstar))
    pen_x = iv_rat(K * (xstar * xstar - 1))
    Fx_lo = setrounding(BigFloat, RoundDown) do; lx.lo - pen_x.hi; end
    Qmin_hi = q_point_iv(d_iv.lo, K_iv).hi
    req(Fx_lo > Qmin_hi, "phi(x*) <= Q(1-r)")

    l_bounds = Dict{Int,Rational{BigInt}}(2 => 1 // 1)
    for (n, sf, bf) in ((3, 39//50, 3953//1000), (4, 21//25, 4919//1000), (5, 87//100, 5677//1000))
        oms2 = iv_rat(1 - sf * sf)
        l_oms2_lo = iv_log(oms2).lo
        lhs_hi = setrounding(BigFloat, RoundUp) do; (-BF2) * l_oms2_lo; end
        rhs_lo = bf_dn(bf * (sf ^ n))
        req(lhs_hi < rhs_lo, "|l_n| bound failed")
        l_bounds[n] = bf
    end

    l2 = l_bounds[2]; l3 = l_bounds[3]; l4 = l_bounds[4]; l5 = l_bounds[5]
    p = Rational{BigInt}[
        0//1, 1//2, 0//1,
        (l2 // 3) // 8,
        (l3 // 4) // 16,
        ((7//30)*l2*l2 + l4//5) // 32,
        ((5//12)*l2*l3 + l5//6) // 64,
    ]
    function pm6(a, b)
        out = fill(BigInt(0)//BigInt(1), 7)
        for i in 1:7, j in 1:(8 - i)
            out[i + j - 1] += a[i] * b[j]
        end
        return out
    end
    pows = Vector{Vector{Rational{BigInt}}}(undef, 4)
    pows[1] = p
    for k in 2:4; pows[k] = pm6(pows[k - 1], p); end

    x = (r * r) // 4
    U = 1 - x
    invU = 1 // U
    S_val = x * invU - (1 // M_K) * (x * (1 + x) * invU^3 + 2 * x * invU^2)
    req(S_val > 0, "S_val <= 0")

    E0 = BigInt(0) // BigInt(1)
    for k in 1:4, n in (k + 2):6
        D = 1 - (n * n) // M_K
        if D > 0; E0 += D * (1 // k) * (r ^ (2 * n)) * (pows[k][n + 1] ^ 2); end
    end
    Ej = Dict{Int,Rational{BigInt}}()
    for j in (1, 2)
        E = BigInt(0) // BigInt(1)
        for k in 1:4
            for n in (k + 2):6
                D = 1 - (n * n) // M_K
                if n + j >= 7; D += abs(M_K - n * (n + j)) // (2 * M_K); end
                if D > 0; E += D * (1 // k) * (r ^ (2 * n)) * (pows[k][n + 1] ^ 2); end
            end
            for n in (k + 2):(6 - j)
                E += (abs(M_K - n * (n + j)) // (M_K * k)) * (r ^ (2 * n + j)) * pows[k][n + 1] * pows[k][n + j + 1]
            end
        end
        Ej[j] = E
    end

    lU = iv_log(iv_rat(U))
    B_pen_lo = bf_dn(K * (invU * invU - 1))
    B_hi = setrounding(BigFloat, RoundUp) do; -lU.lo - B_pen_lo; end
    for (lbl, add_f, Tf) in (("T0", E0, T0), ("T1", Ej[1], T1), ("T2", (r*r)//8 + (r*r*S_val)//12 + Ej[2], T2))
        add_up = bf_up(add_f)
        lhs_hi = setrounding(BigFloat, RoundUp) do; TPI_IV.hi * (B_hi + add_up); end
        req(lhs_hi < bf_dn(Tf), "Lemma 1 " * lbl * " failed")
    end
    return true
end

# ---------------------------------------------------------------------------
# Batched 256-Bit MPFR Arc Table -> Compact Outward-Rounded Int128 Rows
# ---------------------------------------------------------------------------
struct Vec9
    s0::Int128
    c1l::Int128; c1h::Int128
    s1l::Int128; s1h::Int128
    c2l::Int128; c2h::Int128
    s2l::Int128; s2h::Int128
end
const ZVEC = Vec9(0, 0, 0, 0, 0, 0, 0, 0, 0)
@inline function vadd(a::Vec9, b::Vec9)::Vec9
    return Vec9(a.s0 + b.s0, a.c1l + b.c1l, a.c1h + b.c1h, a.s1l + b.s1l, a.s1h + b.s1h,
                a.c2l + b.c2l, a.c2h + b.c2h, a.s2l + b.s2l, a.s2h + b.s2h)
end
@inline function min_abs(lo::Int128, hi::Int128)::Int128
    if lo <= 0 && hi >= 0; return Int128(0); end
    return lo > 0 ? lo : -hi
end

struct Row128
    A0::Vector{Int128}
    Ac1l::Vector{Int128}; Ac1h::Vector{Int128}
    As1l::Vector{Int128}; As1h::Vector{Int128}
    Ac2l::Vector{Int128}; Ac2h::Vector{Int128}
    As2l::Vector{Int128}; As2h::Vector{Int128}
end

mutable struct ArcTableMPFR
    r::Rational{BigInt}
    K::Rational{BigInt}
    K_hi::BigFloat
    NC::Int; NT::Int; NT_NZ::Int
    C_MIN::Rational{BigInt}; DC::Rational{BigInt}
    cmin_num::BigInt; cmin_den::BigInt
    dc_num::BigInt; dc_den::BigInt
    fast_grid::Bool; cmin_s::Int128; dc_den_128::Int128
    dt_lo::Int128; dt_hi::Int128
    cos_tb_lo::Vector{BigFloat}
    ic1l::Vector{Int128}; ic1h::Vector{Int128}
    is1l::Vector{Int128}; is1h::Vector{Int128}
    ic2l::Vector{Int128}; ic2h::Vector{Int128}
    is2l::Vector{Int128}; is2h::Vector{Int128}
    rows::Dict{Int,Row128}
end

function make_arc_table(r, K, NC::Int, NT::Int, NT_NZ::Int, C_MIN, DC)::ArcTableMPFR
    dt_bf_lo = setrounding(BigFloat, RoundDown) do; PI_BF_LO / BigFloat(NT); end
    dt_bf_hi = setrounding(BigFloat, RoundUp) do; PI_BF_HI / BigFloat(NT); end
    dt_lo = bf_to_s_dn(dt_bf_lo)
    dt_hi = bf_to_s_up(dt_bf_hi)

    # Exact 256-bit MPFR endpoint values for cos/sin(m*dt) and cos/sin(2*m*dt)
    c1l = Vector{BigFloat}(undef, NT_NZ + 1); c1h = Vector{BigFloat}(undef, NT_NZ + 1)
    s1l = Vector{BigFloat}(undef, NT_NZ + 1); s1h = Vector{BigFloat}(undef, NT_NZ + 1)
    c2l = Vector{BigFloat}(undef, NT_NZ + 1); c2h = Vector{BigFloat}(undef, NT_NZ + 1)
    s2l = Vector{BigFloat}(undef, NT_NZ + 1); s2h = Vector{BigFloat}(undef, NT_NZ + 1)
    for m in 0:NT_NZ
        a = setrounding(BigFloat, RoundDown) do; BigFloat(m) * dt_bf_lo; end
        b = setrounding(BigFloat, RoundUp) do; BigFloat(m) * dt_bf_hi; end
        # Since 0 <= m*dt <= pi, cos is decreasing and sin is concave (checked via endpoints + pi/2)
        c1l[m+1] = setrounding(BigFloat, RoundDown) do; cos(b); end
        c1h[m+1] = setrounding(BigFloat, RoundUp) do; cos(a); end
        sa_l = setrounding(BigFloat, RoundDown) do; sin(a); end
        sb_l = setrounding(BigFloat, RoundDown) do; sin(b); end
        sa_h = setrounding(BigFloat, RoundUp) do; sin(a); end
        sb_h = setrounding(BigFloat, RoundUp) do; sin(b); end
        hpi_lo = setrounding(BigFloat, RoundDown) do; PI_BF_LO / BF2; end
        hpi_hi = setrounding(BigFloat, RoundUp) do; PI_BF_HI / BF2; end
        s1l[m+1] = min(sa_l, sb_l)
        s1h[m+1] = (a <= hpi_hi && b >= hpi_lo) ? BF1 : max(sa_h, sb_h)

        # For 2*m*dt in [0, 2*pi], use exact 4-quadrant check
        a2 = setrounding(BigFloat, RoundDown) do; BF2 * a; end
        b2 = setrounding(BigFloat, RoundUp) do; BF2 * b; end
        ca2_l = setrounding(BigFloat, RoundDown) do; cos(a2); end
        cb2_l = setrounding(BigFloat, RoundDown) do; cos(b2); end
        ca2_h = setrounding(BigFloat, RoundUp) do; cos(a2); end
        cb2_h = setrounding(BigFloat, RoundUp) do; cos(b2); end
        sa2_l = setrounding(BigFloat, RoundDown) do; sin(a2); end
        sb2_l = setrounding(BigFloat, RoundDown) do; sin(b2); end
        sa2_h = setrounding(BigFloat, RoundUp) do; sin(a2); end
        sb2_h = setrounding(BigFloat, RoundUp) do; sin(b2); end
        cl2 = min(ca2_l, cb2_l); ch2 = max(ca2_h, cb2_h)
        sl2 = min(sa2_l, sb2_l); sh2 = max(sa2_h, sb2_h)
        thpi_lo = setrounding(BigFloat, RoundDown) do; BigFloat(3) * hpi_lo; end
        thpi_hi = setrounding(BigFloat, RoundUp) do; BigFloat(3) * hpi_hi; end
        if a2 <= BF0 && b2 >= BF0; ch2 = BF1; end
        if a2 <= hpi_hi && b2 >= hpi_lo; sh2 = BF1; end
        if a2 <= PI_BF_HI && b2 >= PI_BF_LO; cl2 = BFM1; end
        if a2 <= thpi_hi && b2 >= thpi_lo; sl2 = BFM1; end
        c2l[m+1] = cl2; c2h[m+1] = ch2; s2l[m+1] = sl2; s2h[m+1] = sh2
    end

    cos_tb_lo = Vector{BigFloat}(undef, NT_NZ)
    ic1l = Vector{Int128}(undef, NT_NZ); ic1h = Vector{Int128}(undef, NT_NZ)
    is1l = Vector{Int128}(undef, NT_NZ); is1h = Vector{Int128}(undef, NT_NZ)
    ic2l = Vector{Int128}(undef, NT_NZ); ic2h = Vector{Int128}(undef, NT_NZ)
    is2l = Vector{Int128}(undef, NT_NZ); is2h = Vector{Int128}(undef, NT_NZ)
    for m in 1:NT_NZ
        cos_tb_lo[m] = c1l[m + 1]
        ic1l[m] = bf_to_s_dn(setrounding(BigFloat, RoundDown) do; s1l[m + 1] - s1h[m]; end)
        ic1h[m] = bf_to_s_up(setrounding(BigFloat, RoundUp) do; s1h[m + 1] - s1l[m]; end)
        is1l[m] = bf_to_s_dn(setrounding(BigFloat, RoundDown) do; c1l[m] - c1h[m + 1]; end)
        is1h[m] = bf_to_s_up(setrounding(BigFloat, RoundUp) do; c1h[m] - c1l[m + 1]; end)
        ic2l[m] = bf_to_s_dn(setrounding(BigFloat, RoundDown) do; (s2l[m + 1] - s2h[m]) / BF2; end)
        ic2h[m] = bf_to_s_up(setrounding(BigFloat, RoundUp) do; (s2h[m + 1] - s2l[m]) / BF2; end)
        is2l[m] = bf_to_s_dn(setrounding(BigFloat, RoundDown) do; (c2l[m] - c2h[m + 1]) / BF2; end)
        is2h[m] = bf_to_s_up(setrounding(BigFloat, RoundUp) do; (c2h[m] - c2l[m + 1]) / BF2; end)
    end
    fg = (denominator(C_MIN) == 1 && numerator(DC) == 1 && denominator(DC) <= 1_000_000 && abs(numerator(C_MIN)) <= 1000)
    return ArcTableMPFR(r, K, bf_up(K), NC, NT, NT_NZ, C_MIN, DC,
                        BigInt(numerator(C_MIN)), BigInt(denominator(C_MIN)),
                        BigInt(numerator(DC)), BigInt(denominator(DC)),
                        fg, fg ? Int128(numerator(C_MIN)) * S_ONE : Int128(0), fg ? Int128(denominator(DC)) : Int128(1),
                        dt_lo, dt_hi, cos_tb_lo,
                        ic1l, ic1h, is1l, is1h, ic2l, ic2h, is2l, is2h,
                        Dict{Int,Row128}())
end

function get_row!(tbl::ArcTableMPFR, ic::Int)::Row128
    hit = get(tbl.rows, ic, nothing)
    if hit !== nothing; return hit; end
    c_f = tbl.C_MIN + ic * tbl.DC
    c2r2_hi = bf_up(c_f * c_f + tbl.r * tbl.r)
    twocr_lo = bf_dn(2 * c_f * tbl.r)
    twocr_hi = bf_up(2 * c_f * tbl.r)
    dmin_hi = bf_up(1 - tbl.r)
    K_hi = tbl.K_hi
    N = tbl.NT_NZ

    # Batched MPFR directed rounding: ONLY 6 setrounding calls for the ENTIRE row!
    sub_lo = Vector{BigFloat}(undef, N)
    d_hi = Vector{BigFloat}(undef, N)
    m_cut = N
    setrounding(BigFloat, RoundDown) do
        for m in 1:N
            ctb = tbl.cos_tb_lo[m]
            sub_lo[m] = (ctb >= BF0 ? twocr_lo : twocr_hi) * ctb
        end
    end
    setrounding(BigFloat, RoundUp) do
        for m in 1:N
            d2 = c2r2_hi - sub_lo[m]
            if d2 >= BF1
                m_cut = m - 1
                break
            end
            d_hi[m] = max(dmin_hi, sqrt(max(BF0, d2)))
        end
    end

    qs_vec = zeros(Int128, m_cut)
    if m_cut > 0
        ld_lo = Vector{BigFloat}(undef, m_cut)
        ld_hi = Vector{BigFloat}(undef, m_cut)
        H_lo = Vector{BigFloat}(undef, m_cut)
        H_hi = Vector{BigFloat}(undef, m_cut)
        lH_hi = Vector{BigFloat}(undef, m_cut)
        pen_hi = Vector{BigFloat}(undef, m_cut)

        setrounding(BigFloat, RoundDown) do
            for m in 1:m_cut; ld_lo[m] = log(d_hi[m]); end
        end
        setrounding(BigFloat, RoundUp) do
            for m in 1:m_cut
                ld_hi[m] = log(d_hi[m])
                H_hi[m] = d_hi[m] * (BF1 - ld_lo[m])
                lH_hi[m] = log(H_hi[m])
            end
        end
        H2_lo = Vector{BigFloat}(undef, m_cut)
        setrounding(BigFloat, RoundDown) do
            for m in 1:m_cut
                hl = d_hi[m] * (BF1 - ld_hi[m])
                H_lo[m] = hl
                H2_lo[m] = hl * hl
            end
        end
        setrounding(BigFloat, RoundUp) do
            for m in 1:m_cut
                # H2_lo[m] was strictly rounded DOWN, so BF1 / H2_lo[m] in RoundUp is a true upper bound!
                pen_hi[m] = K_hi * (BF1 / H2_lo[m] - BF1)
            end
        end
        setrounding(BigFloat, RoundDown) do
            for m in 1:m_cut
                ql = -lH_hi[m] - pen_hi[m]
                if ql > BF0
                    qs_vec[m] = Int128(BigInt(floor(ql * S_BF)))
                end
            end
        end
    end

    A0 = zeros(Int128, N + 1)
    Ac1l = zeros(Int128, N + 1); Ac1h = zeros(Int128, N + 1)
    As1l = zeros(Int128, N + 1); As1h = zeros(Int128, N + 1)
    Ac2l = zeros(Int128, N + 1); Ac2h = zeros(Int128, N + 1)
    As2l = zeros(Int128, N + 1); As2h = zeros(Int128, N + 1)
    dt_lo = tbl.dt_lo
    for m in 1:m_cut
        qs = qs_vec[m]
        if qs == 0
            A0[m+1] = A0[m]
            Ac1l[m+1] = Ac1l[m]; Ac1h[m+1] = Ac1h[m]
            As1l[m+1] = As1l[m]; As1h[m+1] = As1h[m]
            Ac2l[m+1] = Ac2l[m]; Ac2h[m+1] = Ac2h[m]
            As2l[m+1] = As2l[m]; As2h[m+1] = As2h[m]
        else
            A0[m+1] = A0[m] + mul64_dn(qs, dt_lo)
            Ac1l[m+1] = Ac1l[m] + mul64_dn(qs, tbl.ic1l[m])
            Ac1h[m+1] = Ac1h[m] + mul64_up(qs, tbl.ic1h[m])
            As1l[m+1] = As1l[m] + mul64_dn(qs, tbl.is1l[m])
            As1h[m+1] = As1h[m] + mul64_up(qs, tbl.is1h[m])
            Ac2l[m+1] = Ac2l[m] + mul64_dn(qs, tbl.ic2l[m])
            Ac2h[m+1] = Ac2h[m] + mul64_up(qs, tbl.ic2h[m])
            As2l[m+1] = As2l[m] + mul64_dn(qs, tbl.is2l[m])
            As2h[m+1] = As2h[m] + mul64_up(qs, tbl.is2h[m])
        end
    end
    for m in (m_cut + 1):N
        A0[m+1] = A0[m_cut+1]
        Ac1l[m+1] = Ac1l[m_cut+1]; Ac1h[m+1] = Ac1h[m_cut+1]
        As1l[m+1] = As1l[m_cut+1]; As1h[m+1] = As1h[m_cut+1]
        Ac2l[m+1] = Ac2l[m_cut+1]; Ac2h[m+1] = Ac2h[m_cut+1]
        As2l[m+1] = As2l[m_cut+1]; As2h[m+1] = As2h[m_cut+1]
    end
    row = Row128(A0, Ac1l, Ac1h, As1l, As1h, Ac2l, Ac2h, As2l, As2h)
    tbl.rows[ic] = row
    return row
end

function arc_contrib!(tbl::ArcTableMPFR, c_hi::Int128, th0::Int128, th1::Int128, ell::Int128, ee::Int128)::Vec9
    if ell <= 0 && ee <= 0; return ZVEC; end
    if tbl.fast_grid
        diff = c_hi - tbl.cmin_s
        ic = diff <= 0 ? 0 : Int(cld(diff * tbl.dc_den_128, S_ONE))
    else
        num = (BigInt(c_hi) * tbl.cmin_den - tbl.cmin_num * BigInt(S_ONE)) * tbl.dc_den
        den = BigInt(S_ONE) * tbl.cmin_den * tbl.dc_num
        ic = num <= 0 ? 0 : Int(cld(num, den))
    end
    if ic >= tbl.NC; return ZVEC; end
    kl = ell > 0 ? min(tbl.NT_NZ, Int(fld(ell, tbl.dt_hi))) : 0
    ke = ee > 0 ? min(tbl.NT_NZ, Int(fld(ee, tbl.dt_hi))) : 0
    if kl == 0 && ke == 0; return ZVEC; end
    row = get_row!(tbl, ic)
    s0 = row.A0[kl+1] + row.A0[ke+1]
    C1l = row.Ac1l[kl+1] + row.Ac1l[ke+1]; C1h = row.Ac1h[kl+1] + row.Ac1h[ke+1]
    S1l = row.As1l[ke+1] - row.As1h[kl+1]; S1h = row.As1h[ke+1] - row.As1l[kl+1]
    C2l = row.Ac2l[kl+1] + row.Ac2l[ke+1]; C2h = row.Ac2h[kl+1] + row.Ac2h[ke+1]
    S2l = row.As2l[ke+1] - row.As2h[kl+1]; S2h = row.As2h[ke+1] - row.As2l[kl+1]
    c1l, c1h, s1l, s1h = cos_sin_iv_s(th0, th1)
    c2l, c2h, s2l, s2h = cos_sin_iv_s(th0 << 1, th1 << 1)
    p1l, p1h = iv_mul64(C1l, C1h, c1l, c1h)
    p2l, p2h = iv_mul64(-S1h, -S1l, s1l, s1h)
    q1l, q1h = iv_mul64(C1l, C1h, s1l, s1h)
    q2l, q2h = iv_mul64(S1l, S1h, c1l, c1h)
    r1l, r1h = iv_mul64(C2l, C2h, c2l, c2h)
    r2l, r2h = iv_mul64(-S2h, -S2l, s2l, s2h)
    w1l, w1h = iv_mul64(C2l, C2h, s2l, s2h)
    w2l, w2h = iv_mul64(S2l, S2h, c2l, c2h)
    return Vec9(s0, p1l + p2l, p1h + p2h, q1l + q2l, q1h + q2h,
                r1l + r2l, r1h + r2h, w1l + w2l, w1h + w2h)
end

@inline function vec_refutes(v::Vec9, T0_hi::Int128, T1_hi::Int128, T2_hi::Int128)::Bool
    if v.s0 > T0_hi || v.s0 > T1_hi; return true; end
    n1 = min_abs(v.c1l, v.c1h); m1 = min_abs(v.s1l, v.s1h)
    d1 = T1_hi - v.s0
    if mul64_up(d1, d1) < mul64_dn(n1, n1) + mul64_dn(m1, m1); return true; end
    if v.s0 > T2_hi; return true; end
    n2 = min_abs(v.c2l, v.c2h); m2 = min_abs(v.s2l, v.s2h)
    d2 = T2_hi - v.s0
    return mul64_up(d2, d2) < mul64_dn(n2, n2) + mul64_dn(m2, m2)
end

function s1_dist_lo(u0::Int128, u1::Int128, v0::Int128, v1::Int128)::Int128
    dl = u0 - v1; dh = u1 - v0
    best = PI_S_HI
    for k in -2:2
        sl = dl + (k >= 0 ? Int128(k) * TPI_S_LO : Int128(k) * TPI_S_HI)
        sh = dh + (k >= 0 ? Int128(k) * TPI_S_HI : Int128(k) * TPI_S_LO)
        if sl <= 0 && sh >= 0; return Int128(0); end
        dist = sl > 0 ? sl : -sh
        if dist < best; best = dist; end
    end
    return max(Int128(0), best)
end

function cmax_hi_s(ym_lo::Int128, ym_hi::Int128, ph_lo::Int128, ph_hi::Int128, R_hi::Int128, t0::Int128, t1::Int128)::Int128
    if ym_hi == 0; return R_hi; end
    amin = min(PI_S_LO, s1_dist_lo(t0, t1, ph_lo, ph_hi))
    _, chi, slo, _ = sincos_point_s(amin)
    slo = max(Int128(0), slo); chi = min(S_ONE, chi)
    t1_v = mul64_up(chi >= 0 ? ym_hi : ym_lo, chi)
    ys = mul64_dn(ym_lo, slo)
    disc_s = mul64_up(R_hi, R_hi) - mul64_dn(ys, ys)
    if disc_s < 0; return -S_ONE; end
    return t1_v + isqrt_ceil_s(disc_s)
end

function bmax_hi_s(R::Rational, a0::Rational, delta0::Rational)::Int128
    d0l = rat_to_s_dn(delta0); d0h = rat_to_s_up(delta0)
    cl, _, sl, _ = cos_sin_iv_s(d0l, d0h)
    sin_lo = max(Int128(0), sl); cos_lo = max(Int128(0), cl)
    R_hi = rat_to_s_up(R); a0_lo = rat_to_s_dn(a0)
    asin_lo = mul64_dn(a0_lo, sin_lo)
    disc_s = mul64_up(R_hi, R_hi) - mul64_dn(asin_lo, asin_lo)
    req(disc_s >= 0, "negative bmax disc")
    return R_hi + isqrt_ceil_s(disc_s) - mul64_dn(a0_lo, cos_lo)
end

const S_QTR = S_ONE >> 2
const S_35 = fld(Int128(35) * S_ONE, Int128(100))
const S_04 = fld(Int128(4) * S_ONE, Int128(100))
const S_45 = fld(Int128(45) * S_ONE, Int128(100))

function eval_upper!(tbl::ArcTableMPFR, a1_hi::Int128, b1_hi::Int128, h0_lo::Int128, h1_hi::Int128, cv_hi::Int128, t0::Int128, t1::Int128)::Vec9
    tm = (t0 + t1) >> 1
    while tm < -h1_hi
        t0 += TPI_S_LO; t1 += TPI_S_HI; tm = (t0 + t1) >> 1
    end
    while tm >= TPI_S_LO - h1_hi
        t0 -= TPI_S_HI; t1 -= TPI_S_LO; tm = (t0 + t1) >> 1
    end
    hh = HPI_S_LO + h0_lo
    pi_h0_lo = PI_S_LO + h0_lo
    pi_h1_hi = PI_S_HI + h1_hi
    best = vadd(arc_contrib!(tbl, a1_hi, -h1_hi, -h0_lo, Int128(0), hh),
                arc_contrib!(tbl, b1_hi, pi_h0_lo, pi_h1_hi, hh, Int128(0)))
    if t0 < -h0_lo || t1 > pi_h0_lo; return best; end
    sp = min(S_QTR, max(Int128(0), mul64_dn(cv_hi - a1_hi, S_45)))
    sq = min(S_QTR, max(Int128(0), mul64_dn(cv_hi - b1_hi, S_45)))
    u1 = max(-h0_lo, min(t0, ((-h0_lo + tm) >> 1) + sp))
    u2 = min(pi_h0_lo, max(t1, ((tm + pi_h0_lo) >> 1) - sq))
    if u1 > u2; return best; end
    req(-h0_lo <= u1 && u1 <= t0 && t0 <= t1 && t1 <= u2 && u2 <= pi_h0_lo, "upper disjointness violated")
    res = vadd(vadd(arc_contrib!(tbl, a1_hi, -h1_hi, -h0_lo, Int128(0), u1 + h0_lo),
                    arc_contrib!(tbl, cv_hi, t0, t1, t0 - u1, u2 - t1)),
               arc_contrib!(tbl, b1_hi, pi_h0_lo, pi_h1_hi, pi_h0_lo - u2, Int128(0)))
    return res.s0 > best.s0 ? res : best
end

function eval_lower!(tbl::ArcTableMPFR, a1_hi::Int128, b1_hi::Int128, h0_lo::Int128, h1_hi::Int128, cv_hi::Int128, t0::Int128, t1::Int128)::Vec9
    tm = (t0 + t1) >> 1
    while tm < h0_lo
        t0 += TPI_S_LO; t1 += TPI_S_HI; tm = (t0 + t1) >> 1
    end
    while tm >= TPI_S_LO + h0_lo
        t0 -= TPI_S_HI; t1 -= TPI_S_LO; tm = (t0 + t1) >> 1
    end
    hl = max(Int128(0), HPI_S_LO - h1_hi)
    pi_h0_lo = PI_S_LO + h0_lo; pi_h1_hi = PI_S_HI + h1_hi
    tpi_h1_lo = TPI_S_LO - h1_hi; tpi_h0_hi = TPI_S_HI - h0_lo
    best = vadd(arc_contrib!(tbl, b1_hi, pi_h0_lo, pi_h1_hi, Int128(0), hl),
                arc_contrib!(tbl, a1_hi, tpi_h1_lo, tpi_h0_hi, hl, Int128(0)))
    lowL = pi_h1_hi; lowR = tpi_h1_lo
    if t0 < lowL || t1 > lowR; return best; end
    sq = min(S_QTR, max(Int128(0), mul64_dn(cv_hi - b1_hi, S_45)))
    sp = min(S_QTR, max(Int128(0), mul64_dn(cv_hi - a1_hi, S_45)))
    w1 = max(lowL, min(t0, ((lowL + tm) >> 1) + sq))
    w2 = min(lowR, max(t1, ((tm + lowR) >> 1) - sp))
    if w1 > w2; return best; end
    req(lowL <= w1 && w1 <= t0 && t0 <= t1 && t1 <= w2 && w2 <= lowR, "lower disjointness violated")
    res = vadd(vadd(arc_contrib!(tbl, b1_hi, pi_h0_lo, pi_h1_hi, Int128(0), w1 - lowL),
                    arc_contrib!(tbl, cv_hi, t0, t1, t0 - w1, w2 - t1)),
               arc_contrib!(tbl, a1_hi, tpi_h1_lo, tpi_h0_hi, lowR - w2, Int128(0)))
    return res.s0 > best.s0 ? res : best
end

function center_polar_mpfr(yx::Rational, yy::Rational, R::Rational)::NTuple{4,Int128}
    req(yx * yx + yy * yy < R * R, "|y| >= R")
    if yx == 0 && yy == 0; return (Int128(0), Int128(0), Int128(0), Int128(0)); end
    r2 = iv_rat(yx * yx + yy * yy)
    ym_lo = bf_to_s_dn(setrounding(BigFloat, RoundDown) do; sqrt(r2.lo); end)
    ym_hi = bf_to_s_up(setrounding(BigFloat, RoundUp) do; sqrt(r2.hi); end)
    if yy == 0
        ph_lo, ph_hi = yx > 0 ? (Int128(0), Int128(0)) : (PI_S_LO, PI_S_HI)
    elseif yx == 0
        ph_lo, ph_hi = yy > 0 ? (HPI_S_LO, HPI_S_HI) : (-HPI_S_HI, -HPI_S_LO)
    else
        yx_iv = iv_rat(yx); yy_iv = iv_rat(yy)
        pl = setrounding(BigFloat, RoundDown) do
            min(atan(yy_iv.lo, yx_iv.lo), atan(yy_iv.lo, yx_iv.hi), atan(yy_iv.hi, yx_iv.lo), atan(yy_iv.hi, yx_iv.hi))
        end
        phh = setrounding(BigFloat, RoundUp) do
            max(atan(yy_iv.lo, yx_iv.lo), atan(yy_iv.lo, yx_iv.hi), atan(yy_iv.hi, yx_iv.lo), atan(yy_iv.hi, yx_iv.hi))
        end
        ph_lo = bf_to_s_dn(pl); ph_hi = bf_to_s_up(phh)
    end
    return (ym_lo, ym_hi, ph_lo, ph_hi)
end

function check_4pt_pairs(vp::Vector{Vec9}, vm::Vector{Vec9}, T0_hi::Int128, T1_hi::Int128, T2_hi::Int128)::Nothing
    @inbounds for i in 1:length(vp)
        a = vp[i]
        for j in 1:length(vm)
            req(vec_refutes(vadd(a, vm[j]), T0_hi, T1_hi, T2_hi), "4pt pair failed")
        end
    end
    return nothing
end

function sector_bins_vec!(tbl::ArcTableMPFR, R, h0, h1, a0, a1, b0, b1, yx, yy, delta0, is_upper::Bool, Kbase::Int, fsub::Int)::Vector{Vec9}
    req(Kbase >= 4 && fsub >= 1, "sector_bins_vec!: require Kbase >= 4 and fsub >= 1")
    ym_lo, ym_hi, ph_lo, ph_hi = center_polar_mpfr(yx, yy, R)
    R_hi = rat_to_s_up(R)
    h0_lo = rat_to_s_dn(h0); h1_hi = rat_to_s_up(h1)
    a0_lo = rat_to_s_dn(a0); a1_hi = rat_to_s_up(a1)
    b0_lo = rat_to_s_dn(b0); b1_hi = rat_to_s_up(b1)
    d0_hi = rat_to_s_up(delta0)
    pi_h0_lo = PI_S_LO + h0_lo; pi_h1_hi = PI_S_HI + h1_hi
    out_v = Vec9[]
    K128 = Int128(Kbase)
    for k in 0:(Kbase - 1)
        n0 = Int128(2 * k - Kbase); n1 = n0 + Int128(2)
        T0_lo = n0 < 0 ? fld(n0 * PI_S_HI, K128) : fld(n0 * PI_S_LO, K128)
        T1_hi = n1 < 0 ? cld(n1 * PI_S_LO, K128) : cld(n1 * PI_S_HI, K128)
        dp = s1_dist_lo(T0_lo, T1_hi, -h1_hi, -h0_lo)
        mm = dp >= d0_hi ? b0_lo : a0_lo
        cm = cmax_hi_s(ym_lo, ym_hi, ph_lo, ph_hi, R_hi, T0_lo, T1_hi)
        if cm < mm; continue; end
        dq = s1_dist_lo(T0_lo, T1_hi, pi_h0_lo, pi_h1_hi)
        sub = (dp < S_35 || dq < S_35 || cm < mm + S_04) ? fsub : 1
        den = Int128(Kbase * sub)
        for s in 0:(sub - 1)
            m0 = n0 * Int128(sub) + Int128(2 * s); m1 = m0 + Int128(2)
            t0_lo = m0 < 0 ? fld(m0 * PI_S_HI, den) : fld(m0 * PI_S_LO, den)
            t1_hi = m1 < 0 ? cld(m1 * PI_S_LO, den) : cld(m1 * PI_S_HI, den)
            dp2 = s1_dist_lo(t0_lo, t1_hi, -h1_hi, -h0_lo)
            mm2 = dp2 >= d0_hi ? b0_lo : a0_lo
            cm2 = cmax_hi_s(ym_lo, ym_hi, ph_lo, ph_hi, R_hi, t0_lo, t1_hi)
            if cm2 < mm2; continue; end
            if is_upper
                push!(out_v, eval_upper!(tbl, a1_hi, b1_hi, h0_lo, h1_hi, cm2, t0_lo, t1_hi))
            else
                push!(out_v, eval_lower!(tbl, a1_hi, b1_hi, h0_lo, h1_hi, cm2, t0_lo, t1_hi))
            end
        end
    end
    return out_v
end

function sector_bins_3pt!(tbl::ArcTableMPFR, R, h0, h1, a0, a1, b0, b1, yx, yy, delta0, Kbase::Int, fsub::Int)::Vector{Tuple{Int128,Int128,Int128}}
    req(Kbase >= 4 && fsub >= 1, "sector_bins_3pt!: require Kbase >= 4 and fsub >= 1")
    ym_lo, ym_hi, ph_lo, ph_hi = center_polar_mpfr(yx, yy, R)
    R_hi = rat_to_s_up(R)
    h0_lo = rat_to_s_dn(h0); h1_hi = rat_to_s_up(h1)
    a0_lo = rat_to_s_dn(a0)
    b0_lo = rat_to_s_dn(b0)
    d0_hi = rat_to_s_up(delta0)
    pi_h0_lo = PI_S_LO + h0_lo; pi_h1_hi = PI_S_HI + h1_hi
    out_t = Tuple{Int128,Int128,Int128}[]
    K128 = Int128(Kbase)
    for k in 0:(Kbase - 1)
        n0 = Int128(2 * k - Kbase); n1 = n0 + Int128(2)
        T0_lo = n0 < 0 ? fld(n0 * PI_S_HI, K128) : fld(n0 * PI_S_LO, K128)
        T1_hi = n1 < 0 ? cld(n1 * PI_S_LO, K128) : cld(n1 * PI_S_HI, K128)
        dp = s1_dist_lo(T0_lo, T1_hi, -h1_hi, -h0_lo)
        mm = dp >= d0_hi ? b0_lo : a0_lo
        cm = cmax_hi_s(ym_lo, ym_hi, ph_lo, ph_hi, R_hi, T0_lo, T1_hi)
        if cm < mm; continue; end
        dq = s1_dist_lo(T0_lo, T1_hi, pi_h0_lo, pi_h1_hi)
        sub = (dp < S_35 || dq < S_35 || cm < mm + S_04) ? fsub : 1
        den = Int128(Kbase * sub)
        for s in 0:(sub - 1)
            m0 = n0 * Int128(sub) + Int128(2 * s); m1 = m0 + Int128(2)
            t0_lo = m0 < 0 ? fld(m0 * PI_S_HI, den) : fld(m0 * PI_S_LO, den)
            t1_hi = m1 < 0 ? cld(m1 * PI_S_LO, den) : cld(m1 * PI_S_HI, den)
            dp2 = s1_dist_lo(t0_lo, t1_hi, -h1_hi, -h0_lo)
            mm2 = dp2 >= d0_hi ? b0_lo : a0_lo
            cm2 = cmax_hi_s(ym_lo, ym_hi, ph_lo, ph_hi, R_hi, t0_lo, t1_hi)
            if cm2 < mm2; continue; end
            push!(out_t, (t0_lo, t1_hi, cm2))
        end
    end
    return out_t
end

function check_exact_keys(d::Dict{String,Any}, expected::Vector{String}, label::String)
    got = Set{String}(keys(d))
    exp_s = Set{String}(expected)
    missing_k = setdiff(exp_s, got)
    extra_k = setdiff(got, exp_s)
    req(isempty(missing_k), label * ": missing keys " * string(sort(collect(missing_k))))
    req(isempty(extra_k), label * ": unexpected extra keys " * string(sort(collect(extra_k))))
    return nothing
end

const C57B_ROOT_KEYS = String[
    "schema", "target_L", "R", "r", "M_K", "K", "delta0", "h_top", "b_top",
    "T0", "T1", "T2", "table", "h_cuts", "summary", "trees",
]
const C57B_TABLE_KEYS = String["NC", "NT", "NT_NZ", "C_MIN", "DC"]
const C57B_SUMMARY_KEYS = String["total_nodes", "certified_leaves", "leaves_2pt", "leaves_3pt", "leaves_4pt", "pruned_leaves"]

function verify_cert_mpfr(cert::Dict{String,Any}; tbl_reuse=nothing)
    check_exact_keys(cert, C57B_ROOT_KEYS, "root")
    req(cert["schema"] == "landau_c57b_exact_rational_tree_v1", "bad schema")
    L_val = p_rat(cert["target_L"], "target_L")
    R = p_rat(cert["R"], "R")
    r = p_rat(cert["r"], "r")
    M_K = p_int(cert["M_K"], "M_K")
    K = p_rat(cert["K"], "K")
    delta0 = p_rat(cert["delta0"], "delta0")
    h_top = p_rat(cert["h_top"], "h_top")
    b_top = p_rat(cert["b_top"], "b_top")
    T0 = p_rat(cert["T0"], "T0"); T1 = p_rat(cert["T1"], "T1"); T2 = p_rat(cert["T2"], "T2")
    req(R == 2 * L_val && R > 1, "R != 2*target_L or R <= 1")
    req(delta0 > 0 && delta0 < 1 // 2, "bad delta0")
    req(bmax_hi_s(R, BigInt(1)//BigInt(1), delta0) <= rat_to_s_dn(b_top), "b_top invalid")
    # Strict check: h_top >= pi/2 - delta0/2
    req(rat_to_s_dn(h_top) >= HPI_S_HI - (rat_to_s_dn(delta0) >> 1), "h_top < pi/2 - delta0/2")
    certify_lemma1_mpfr(r, M_K, K, T0, T1, T2)

    tb = cert["table"]::Dict{String,Any}
    check_exact_keys(tb, C57B_TABLE_KEYS, "table")
    NC = p_int(tb["NC"], "NC"); NT = p_int(tb["NT"], "NT"); NT_NZ = p_int(tb["NT_NZ"], "NT_NZ")
    C_MIN = p_rat(tb["C_MIN"], "C_MIN"); DC = p_rat(tb["DC"], "DC")
    req(NC > 0 && 0 < NT_NZ <= NT && C_MIN == 1 && DC > 0, "bad table parameters")
    tbl = if tbl_reuse !== nothing && tbl_reuse.r == r && tbl_reuse.K == K && tbl_reuse.NC == NC && tbl_reuse.NT == NT && tbl_reuse.NT_NZ == NT_NZ && tbl_reuse.C_MIN == C_MIN && tbl_reuse.DC == DC
        tbl_reuse
    else
        make_arc_table(r, K, NC, NT, NT_NZ, C_MIN, DC)
    end
    T0_hi = rat_to_s_up(T0); T1_hi = rat_to_s_up(T1); T2_hi = rat_to_s_up(T2)

    h_cuts = [p_rat(x, "h_cut") for x in cert["h_cuts"]]
    trees = cert["trees"]
    req(length(h_cuts) == length(trees) + 1 && h_cuts[1] == 0 && h_cuts[end] == h_top, "bad h_cuts")
    for i in 1:(length(h_cuts) - 1); req(h_cuts[i] < h_cuts[i + 1], "h_cuts non-increasing"); end

    total_nodes = 0; leaves_2pt = 0; leaves_3pt = 0; leaves_4pt = 0; pruned = 0

    function check_node(nd::Dict{String,Any}, h0, h1, a0, a1, b0, b1)
        total_nodes += 1
        req(h0 < h1 && a0 < a1 && b0 < b1, "degenerate box")
        req(haskey(nd, "t") && haskey(nd, "bm"), "node missing t/bm")
        bm = p_rat(nd["bm"], "bm")
        req(bmax_hi_s(R, a0, delta0) <= rat_to_s_dn(bm), "bm invalid")
        b0_eff = max(b0, a0)
        b1_eff = min(b1, bm)
        a1_eff = min(a1, b1_eff)
        t = nd["t"]
        if t == "prune"
            check_exact_keys(nd, String["t", "bm"], "prune")
            req(b0_eff >= b1_eff || a0 >= a1_eff, "illegal prune on non-empty box")
            pruned += 1
            return
        end
        req(b0_eff < b1_eff && a0 < a1_eff, "non-prune node on empty box")
        if t == "split"
            check_exact_keys(nd, String["t", "bm", "ax", "m", "L", "R"], "split")
            ax = nd["ax"]; mid = p_rat(nd["m"], "m")
            if ax == "h"
                req(h0 < mid && mid < h1, "bad h split")
                check_node(nd["L"], h0, mid, a0, a1_eff, b0_eff, b1_eff)
                check_node(nd["R"], mid, h1, a0, a1_eff, b0_eff, b1_eff)
            elseif ax == "a"
                req(a0 < mid && mid < a1_eff, "bad a split")
                check_node(nd["L"], h0, h1, a0, mid, b0_eff, b1_eff)
                check_node(nd["R"], h0, h1, mid, a1_eff, b0_eff, b1_eff)
            elseif ax == "b"
                req(b0_eff < mid && mid < b1_eff, "bad b split")
                check_node(nd["L"], h0, h1, a0, a1_eff, b0_eff, mid)
                check_node(nd["R"], h0, h1, a0, a1_eff, mid, b1_eff)
            else
                throw(CertError("bad split axis"))
            end
        elseif t == "2pt"
            check_exact_keys(nd, String["t", "bm"], "2pt")
            leaves_2pt += 1
            a1h = rat_to_s_up(a1_eff); b1h = rat_to_s_up(b1_eff)
            h0l = rat_to_s_dn(h0); h1h = rat_to_s_up(h1)
            hh = HPI_S_LO + h0l; hl = max(Int128(0), HPI_S_LO - h1h)
            v = vadd(arc_contrib!(tbl, a1h, -h1h, -h0l, hl, hh),
                     arc_contrib!(tbl, b1h, PI_S_LO + h0l, PI_S_HI + h1h, hh, hl))
            req(vec_refutes(v, T0_hi, T1_hi, T2_hi), "2pt refutation failed")
        elseif t == "3pt"
            check_exact_keys(nd, String["t", "bm", "y", "K", "f"], "3pt")
            leaves_3pt += 1
            y = nd["y"]; req(y isa Vector && length(y) == 2, "bad 3pt y")
            yx = p_rat(y[1], "yx"); yy = p_rat(y[2], "yy")
            Kb = p_int(nd["K"], "K"); fs = p_int(nd["f"], "f")
            req(Kb >= 4 && fs >= 1, "3pt requires K >= 4 and f >= 1")
            h0l = rat_to_s_dn(h0); h1h = rat_to_s_up(h1)
            a1h = rat_to_s_up(a1_eff); b1h = rat_to_s_up(b1_eff)
            hl = max(Int128(0), HPI_S_LO - h1h); hh = HPI_S_LO + h0l
            v_low = vadd(arc_contrib!(tbl, b1h, PI_S_LO + h0l, PI_S_HI + h1h, Int128(0), hl),
                         arc_contrib!(tbl, a1h, TPI_S_LO - h1h, TPI_S_HI - h0l, hl, Int128(0)))
            v_upp = vadd(arc_contrib!(tbl, a1h, -h1h, -h0l, Int128(0), hh),
                         arc_contrib!(tbl, b1h, PI_S_LO + h0l, PI_S_HI + h1h, hh, Int128(0)))
            bins = sector_bins_3pt!(tbl, R, h0, h1, a0, a1_eff, b0_eff, b1_eff, yx, yy, delta0, Kb, fs)
            for (t0, t1, cm) in bins
                v1 = vadd(eval_upper!(tbl, a1h, b1h, h0l, h1h, cm, t0, t1), v_low)
                v2 = vadd(v_upp, eval_lower!(tbl, a1h, b1h, h0l, h1h, cm, t0, t1))
                req(vec_refutes(v1, T0_hi, T1_hi, T2_hi) || vec_refutes(v2, T0_hi, T1_hi, T2_hi), "3pt bin failed")
            end
        elseif t == "4pt"
            check_exact_keys(nd, String["t", "bm", "yp", "ym", "K", "f"], "4pt")
            leaves_4pt += 1
            yp = nd["yp"]; ym = nd["ym"]
            req(yp isa Vector && length(yp) == 2 && ym isa Vector && length(ym) == 2, "bad 4pt yp/ym")
            Kb = p_int(nd["K"], "K"); fs = p_int(nd["f"], "f")
            req(Kb >= 4 && fs >= 1, "4pt requires K >= 4 and f >= 1")
            vp = sector_bins_vec!(tbl, R, h0, h1, a0, a1_eff, b0_eff, b1_eff, p_rat(yp[1], "ypx"), p_rat(yp[2], "ypy"), delta0, true, Kb, fs)
            vm = sector_bins_vec!(tbl, R, h0, h1, a0, a1_eff, b0_eff, b1_eff, p_rat(ym[1], "ymx"), p_rat(ym[2], "ymy"), delta0, false, Kb, fs)
            check_4pt_pairs(vp, vm, T0_hi, T1_hi, T2_hi)
        else
            throw(CertError("unknown node type"))
        end
    end

    for idx in 1:length(trees)
        check_node(trees[idx], h_cuts[idx], h_cuts[idx + 1], BigInt(1)//BigInt(1), R, BigInt(1)//BigInt(1), b_top)
    end
    sm = cert["summary"]::Dict{String,Any}
    check_exact_keys(sm, C57B_SUMMARY_KEYS, "summary")
    req(total_nodes == p_int(sm["total_nodes"], "total_nodes"), "total_nodes mismatch")
    req(leaves_2pt + leaves_3pt + leaves_4pt == p_int(sm["certified_leaves"], "certified_leaves"), "certified_leaves mismatch")
    req(leaves_2pt == p_int(sm["leaves_2pt"], "leaves_2pt"), "leaves_2pt mismatch")
    req(leaves_3pt == p_int(sm["leaves_3pt"], "leaves_3pt"), "leaves_3pt mismatch")
    req(leaves_4pt == p_int(sm["leaves_4pt"], "leaves_4pt"), "leaves_4pt mismatch")
    req(pruned == p_int(sm["pruned_leaves"], "pruned_leaves"), "pruned mismatch")
    return (L = L_val, total_nodes = total_nodes, leaves = leaves_2pt + leaves_3pt + leaves_4pt, rows_computed = length(tbl.rows), tbl = tbl)
end

function run_self_tests()
    # Cross-check mul64_dn/up against BigInt on signed corner cases
    vals = Int128[0, 1, -1, S_ONE, -S_ONE, S_ONE + 7, -(S_ONE + 7), (S_ONE << 3) - 13, -((S_ONE << 3) + 19)]
    for a in vals, b in vals
        req(BigInt(mul64_dn(a, b)) == fld(BigInt(a) * BigInt(b), BigInt(1) << S_BITS), "mul64_dn test failed")
        req(BigInt(mul64_up(a, b)) == cld(BigInt(a) * BigInt(b), BigInt(1) << S_BITS), "mul64_up test failed")
    end
    # Cross-check MPFR-seeded trig table + Taylor enclosure against direct 256-bit MPFR cos/sin
    for k in -200:200
        x = fld(Int128(k) * TPI_S_LO, Int128(97)) + Int128(12345678901234)
        cl, ch, sl, sh = sincos_point_s(x)
        x_bf = BigFloat(BigInt(x)) / S_BF
        c_lo = setrounding(BigFloat, RoundDown) do; cos(x_bf); end
        c_hi = setrounding(BigFloat, RoundUp) do; cos(x_bf); end
        s_lo = setrounding(BigFloat, RoundDown) do; sin(x_bf); end
        s_hi = setrounding(BigFloat, RoundUp) do; sin(x_bf); end
        req(BigFloat(BigInt(cl)) / S_BF <= c_lo && BigFloat(BigInt(ch)) / S_BF >= c_hi, "cos enclosure self-test failed")
        req(BigFloat(BigInt(sl)) / S_BF <= s_lo && BigFloat(BigInt(sh)) / S_BF >= s_hi, "sin enclosure self-test failed")
    end
end

function run_main()
    t0 = time_ns()
    init_trig_table!()
    run_self_tests()
    cert_path = length(ARGS) >= 1 ? ARGS[1] : joinpath(@__DIR__, "c57b_lb_cert.json")
    cert = parse_json_strict(read(cert_path, String))
    res = verify_cert_mpfr(cert)

    # 5 Forged Negative Controls (all MUST throw CertError!)
    neg_ok = 0
    function chk_neg(name::String, fn)
        threw = false
        try; fn()
        catch e
            if e isa CertError; threw = true; else; rethrow(e); end
        end
        req(threw, "Negative control unexpectedly passed: " * name)
        neg_ok += 1
    end

    function find_first_4pt(nd::Dict{String,Any})
        nd["t"] == "4pt" && return nd
        if nd["t"] == "split"
            r = find_first_4pt(nd["L"])
            r !== nothing && return r
            return find_first_4pt(nd["R"])
        end
        return nothing
    end

    chk_neg("NC1_json_float", () -> parse_json_strict("{\"target_L\": 0.5225}"))
    c2 = deepcopy(cert); c2["T0"] = "3/2"
    chk_neg("NC2_shrunk_T0", () -> verify_cert_mpfr(c2; tbl_reuse=res.tbl))
    c3 = deepcopy(cert); c3["h_cuts"][end] = "13/10"
    chk_neg("NC3_truncated_h_top", () -> verify_cert_mpfr(c3; tbl_reuse=res.tbl))
    c4 = deepcopy(cert); c4["R"] = "210/200"
    chk_neg("NC4_inconsistent_R", () -> verify_cert_mpfr(c4; tbl_reuse=res.tbl))
    c5 = deepcopy(cert); c5["trees"][1]["bm"] = "1"
    chk_neg("NC5_tampered_bm", () -> verify_cert_mpfr(c5; tbl_reuse=res.tbl))
    c6 = deepcopy(cert); c6["M_K"] = BigInt(36)
    chk_neg("NC6_invalid_MK_36", () -> verify_cert_mpfr(c6; tbl_reuse=res.tbl))
    c7 = deepcopy(cert); lf7 = find_first_4pt(c7["trees"][1]); req(lf7 !== nothing, "no 4pt leaf"); lf7["K"] = BigInt(0)
    chk_neg("NC7_vacuous_4pt_K0", () -> verify_cert_mpfr(c7; tbl_reuse=res.tbl))
    c8 = deepcopy(cert); lf8 = find_first_4pt(c8["trees"][1]); req(lf8 !== nothing, "no 4pt leaf"); lf8["f"] = BigInt(0)
    chk_neg("NC8_vacuous_4pt_f0", () -> verify_cert_mpfr(c8; tbl_reuse=res.tbl))
    c9 = deepcopy(cert); lf9 = find_first_4pt(c9["trees"][1]); req(lf9 !== nothing, "no 4pt leaf")
    bm9 = lf9["bm"]; empty!(lf9); lf9["t"] = "prune"; lf9["bm"] = bm9
    chk_neg("NC9_illegal_prune_nonempty", () -> verify_cert_mpfr(c9; tbl_reuse=res.tbl))
    c10 = deepcopy(cert); c10["rogue_field"] = BigInt(1)
    chk_neg("NC10_schema_extra_key", () -> verify_cert_mpfr(c10; tbl_reuse=res.tbl))

    req(neg_ok == 10, "expected 10 negative controls")
    elapsed_ms = div(time_ns() - t0, 1_000_000)
    println("ENGINE2_JULIA_PASS")
    println("  constant          = C_57b")
    println("  target_L          = ", numerator(res.L), "/", denominator(res.L))
    println("  total_nodes       = ", res.total_nodes)
    println("  certified_leaves  = ", res.leaves)
    println("  rows_computed     = ", res.rows_computed)
    println("  mpfr_self_tests   = PASS (401 angles + 81 mul64 checks)")
    println("  negative_controls = ", neg_ok, "/10 REJECTED")
    println("  elapsed_ms        = ", elapsed_ms)
end

run_main()
