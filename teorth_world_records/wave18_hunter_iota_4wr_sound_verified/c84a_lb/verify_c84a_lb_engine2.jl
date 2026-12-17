#!/usr/bin/env julia
#=
Engine 2 Independent Zero-Float Pure-Base Verifier for C_84a Lower Bound
(Erdos Planar Unit Distances Exponent).

Zero external packages, zero using/import, zero Float16/Float32/Float64,
zero BigFloat/setrounding, zero @assert, zero hardcoded OS paths.
Uses ONLY Julia Core/Base BigInt and Rational{BigInt}.

Verifies:
    exponent >= 262012009 / 250000000 = 1.048048036
strictly beating live teorth/optimizationproblems SOTA [SDP2026-84a-2]*
    1048048 / 1000000 = 1.048048000
by +3.6e-8 under the exact same ERH-port scope as live SOTA [SDP2026-84a-2]*
(depends on the unrefereed openai/math ExtendedRiemannHypothesis Lean 4 port,
dedekindZeta_criticalLine @ 0a7d702b; asterisk marker retained on teorth).

Includes FULL Option-A complex-strip Fourier tube & dynamic Fourier rate
certification (w_tube = 29/200, omega = 1/6, loss = 1/3, compact_delta = 1/2000),
with ZERO hardcoded 188 literal and 22 built-in adversarial negative controls.
=#

const MAX_INT_BITS = 512
const PREC = 128
const SCALE = BigInt(1) << PREC
const LIVE_SOTA = BigInt(1048048) // BigInt(1000000)
const PIN_TOWER_SHA256 = "fef706fe378649d8c6db294f041d302315564ac13dd3353da3fb95d80a1b83a5"

# ---------------------------------------------------------------------------
# Pure-Base FIPS 180-4 Streaming SHA-256 (zero using/import, zero floats)
# ---------------------------------------------------------------------------
const SHA256_K = (
    0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
    0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
    0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
    0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
    0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
    0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
    0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
    0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2,
)

mutable struct Sha256Ctx
    h::Vector{UInt32}
    buf::Vector{UInt8}
    buflen::Int
    total_bytes::UInt64
    w::Vector{UInt32}
end

function Sha256Ctx()
    return Sha256Ctx(
        UInt32[0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19],
        zeros(UInt8, 64), 0, UInt64(0), zeros(UInt32, 64),
    )
end

@inline rotr32(x::UInt32, n::Int)::UInt32 = (x >> n) | (x << (32 - n))

function sha256_compress!(ctx::Sha256Ctx)
    b = ctx.buf; w = ctx.w
    for i in 1:16
        j = 4 * (i - 1)
        w[i] = (UInt32(b[j + 1]) << 24) | (UInt32(b[j + 2]) << 16) | (UInt32(b[j + 3]) << 8) | UInt32(b[j + 4])
    end
    for i in 17:64
        s0 = rotr32(w[i - 15], 7) ⊻ rotr32(w[i - 15], 18) ⊻ (w[i - 15] >> 3)
        s1 = rotr32(w[i - 2], 17) ⊻ rotr32(w[i - 2], 19) ⊻ (w[i - 2] >> 10)
        w[i] = w[i - 16] + s0 + w[i - 7] + s1
    end
    h = ctx.h
    a, b0, c, d, e, f, g, h0 = h[1], h[2], h[3], h[4], h[5], h[6], h[7], h[8]
    for i in 1:64
        S1 = rotr32(e, 6) ⊻ rotr32(e, 11) ⊻ rotr32(e, 25)
        ch = (e & f) ⊻ ((~e) & g)
        t1 = h0 + S1 + ch + SHA256_K[i] + w[i]
        S0 = rotr32(a, 2) ⊻ rotr32(a, 13) ⊻ rotr32(a, 22)
        maj = (a & b0) ⊻ (a & c) ⊻ (b0 & c)
        t2 = S0 + maj
        h0 = g; g = f; f = e; e = d + t1
        d = c; c = b0; b0 = a; a = t1 + t2
    end
    h[1] += a; h[2] += b0; h[3] += c; h[4] += d
    h[5] += e; h[6] += f;  h[7] += g; h[8] += h0
    return nothing
end

function sha256_update_bytes!(ctx::Sha256Ctx, data::Vector{UInt8})
    for byte in data
        ctx.buflen += 1
        ctx.buf[ctx.buflen] = byte
        ctx.total_bytes += UInt64(1)
        if ctx.buflen == 64
            sha256_compress!(ctx)
            ctx.buflen = 0
        end
    end
    return nothing
end

function sha256_update_str!(ctx::Sha256Ctx, s::String)
    for byte in codeunits(s)
        ctx.buflen += 1
        ctx.buf[ctx.buflen] = byte
        ctx.total_bytes += UInt64(1)
        if ctx.buflen == 64
            sha256_compress!(ctx)
            ctx.buflen = 0
        end
    end
    return nothing
end

function sha256_hexdigest!(ctx::Sha256Ctx)::String
    bit_len = ctx.total_bytes << 3
    ctx.buflen += 1
    ctx.buf[ctx.buflen] = UInt8(0x80)
    if ctx.buflen > 56
        while ctx.buflen < 64
            ctx.buflen += 1; ctx.buf[ctx.buflen] = UInt8(0x00)
        end
        sha256_compress!(ctx)
        ctx.buflen = 0
    end
    while ctx.buflen < 56
        ctx.buflen += 1; ctx.buf[ctx.buflen] = UInt8(0x00)
    end
    for k in 0:7
        ctx.buf[57 + k] = UInt8((bit_len >> (56 - 8 * k)) & 0xff)
    end
    sha256_compress!(ctx)
    ctx.buflen = 0
    hex_chars = "0123456789abcdef"
    out = Vector{UInt8}(undef, 64)
    pos = 1
    for hv in ctx.h
        for sh in 28:-4:0
            out[pos] = codeunit(hex_chars, Int((hv >> sh) & 0x0f) + 1)
            pos += 1
        end
    end
    return String(out)
end

function sha256_hex_bytes(data::Vector{UInt8})::String
    ctx = Sha256Ctx()
    sha256_update_bytes!(ctx, data)
    return sha256_hexdigest!(ctx)
end

function sha256_hex_str(s::String)::String
    ctx = Sha256Ctx()
    sha256_update_str!(ctx, s)
    return sha256_hexdigest!(ctx)
end

struct CertRejectError <: Exception
    msg::String
end

@inline function req(cond::Bool, msg::String)
    cond || throw(CertRejectError(msg))
    return nothing
end

# ---------------------------------------------------------------------------
# Strict Zero-Float, Zero-Duplicate-Key Recursive-Descent JSON Parser
# ---------------------------------------------------------------------------
mutable struct JsonScanner
    s::String
    pos::Int
    len::Int
end

function skip_ws!(sc::JsonScanner)
    while sc.pos <= sc.len
        c = sc.s[sc.pos]
        if c == ' ' || c == '\t' || c == '\r' || c == '\n'
            sc.pos = nextind(sc.s, sc.pos)
        else
            break
        end
    end
end

function parse_json_string!(sc::JsonScanner)::String
    req(sc.pos <= sc.len && sc.s[sc.pos] == '"', "expected string quote")
    sc.pos = nextind(sc.s, sc.pos)
    buf = IOBuffer()
    while sc.pos <= sc.len
        c = sc.s[sc.pos]
        if c == '"'
            sc.pos = nextind(sc.s, sc.pos)
            return String(take!(buf))
        elseif c == '\\'
            sc.pos = nextind(sc.s, sc.pos)
            req(sc.pos <= sc.len, "unterminated escape in JSON string")
            esc = sc.s[sc.pos]
            sc.pos = nextind(sc.s, sc.pos)
            if esc == '"' || esc == '\\' || esc == '/'
                write(buf, esc)
            elseif esc == 'b'
                write(buf, '\b')
            elseif esc == 'f'
                write(buf, '\f')
            elseif esc == 'n'
                write(buf, '\n')
            elseif esc == 'r'
                write(buf, '\r')
            elseif esc == 't'
                write(buf, '\t')
            elseif esc == 'u'
                hex_chars = UInt8[]
                for _ in 1:4
                    req(sc.pos <= sc.len, "short \\u escape")
                    h = sc.s[sc.pos]
                    req(isascii(h), "non-ASCII in \\u escape")
                    push!(hex_chars, UInt8(h))
                    sc.pos = nextind(sc.s, sc.pos)
                end
                hex_str = String(hex_chars)
                parsed = tryparse(UInt32, hex_str; base=16)
                req(parsed !== nothing, "invalid hex in \\u escape: " * hex_str)
                code = parsed::UInt32
                req(!(UInt32(0xD800) <= code <= UInt32(0xDFFF)), "lone UTF-16 surrogate in \\u escape")
                write(buf, Char(code))
            else
                throw(CertRejectError("invalid escape char in JSON string"))
            end
        else
            req(UInt32(c) >= UInt32(0x20), "unescaped control char in JSON string")
            write(buf, c)
            sc.pos = nextind(sc.s, sc.pos)
        end
    end
    throw(CertRejectError("unterminated JSON string"))
end

function parse_json_int!(sc::JsonScanner)::BigInt
    start_pos = sc.pos
    if sc.pos <= sc.len && sc.s[sc.pos] == '-'
        sc.pos = nextind(sc.s, sc.pos)
    end
    req(sc.pos <= sc.len && '0' <= sc.s[sc.pos] <= '9', "expected digit in JSON integer")
    if sc.s[sc.pos] == '0'
        sc.pos = nextind(sc.s, sc.pos)
        if sc.pos <= sc.len && '0' <= sc.s[sc.pos] <= '9'
            throw(CertRejectError("leading zero in JSON number"))
        end
    else
        while sc.pos <= sc.len && '0' <= sc.s[sc.pos] <= '9'
            sc.pos = nextind(sc.s, sc.pos)
        end
    end
    if sc.pos <= sc.len
        nxt = sc.s[sc.pos]
        req(nxt != '.' && nxt != 'e' && nxt != 'E', "JSON float/scientific notation forbidden")
    end
    end_pos = prevind(sc.s, sc.pos)
    num_str = sc.s[start_pos:end_pos]
    v = parse(BigInt, num_str)
    req(v == 0 || ndigits(abs(v); base=2) <= MAX_INT_BITS, "JSON integer exceeds bit cap")
    return v
end

function parse_json_value!(sc::JsonScanner)::Any
    skip_ws!(sc)
    req(sc.pos <= sc.len, "unexpected end of JSON")
    c = sc.s[sc.pos]
    if c == '{'
        sc.pos = nextind(sc.s, sc.pos)
        skip_ws!(sc)
        obj = Dict{String, Any}()
        if sc.pos <= sc.len && sc.s[sc.pos] == '}'
            sc.pos = nextind(sc.s, sc.pos)
            return obj
        end
        while true
            skip_ws!(sc)
            k = parse_json_string!(sc)
            req(!haskey(obj, k), "Duplicate JSON key forbidden: " * k)
            skip_ws!(sc)
            req(sc.pos <= sc.len && sc.s[sc.pos] == ':', "expected ':' in JSON object")
            sc.pos = nextind(sc.s, sc.pos)
            v = parse_json_value!(sc)
            obj[k] = v
            skip_ws!(sc)
            req(sc.pos <= sc.len, "unterminated JSON object")
            sep = sc.s[sc.pos]
            if sep == ','
                sc.pos = nextind(sc.s, sc.pos)
            elseif sep == '}'
                sc.pos = nextind(sc.s, sc.pos)
                return obj
            else
                throw(CertRejectError("expected ',' or '}' in JSON object"))
            end
        end
    elseif c == '['
        sc.pos = nextind(sc.s, sc.pos)
        skip_ws!(sc)
        arr = Any[]
        if sc.pos <= sc.len && sc.s[sc.pos] == ']'
            sc.pos = nextind(sc.s, sc.pos)
            return arr
        end
        while true
            push!(arr, parse_json_value!(sc))
            skip_ws!(sc)
            req(sc.pos <= sc.len, "unterminated JSON array")
            sep = sc.s[sc.pos]
            if sep == ','
                sc.pos = nextind(sc.s, sc.pos)
            elseif sep == ']'
                sc.pos = nextind(sc.s, sc.pos)
                return arr
            else
                throw(CertRejectError("expected ',' or ']' in JSON array"))
            end
        end
    elseif c == '"'
        return parse_json_string!(sc)
    elseif c == '-' || ('0' <= c <= '9')
        return parse_json_int!(sc)
    elseif c == 't'
        req(startswith(SubString(sc.s, sc.pos), "true"), "invalid JSON literal")
        for _ in 1:4; sc.pos = nextind(sc.s, sc.pos); end
        return true
    elseif c == 'f'
        req(startswith(SubString(sc.s, sc.pos), "false"), "invalid JSON literal")
        for _ in 1:5; sc.pos = nextind(sc.s, sc.pos); end
        return false
    elseif c == 'n'
        req(startswith(SubString(sc.s, sc.pos), "null"), "invalid JSON literal")
        for _ in 1:4; sc.pos = nextind(sc.s, sc.pos); end
        return nothing
    else
        throw(CertRejectError("unexpected token in JSON"))
    end
end

function parse_strict_json(raw_text::String)::Dict{String, Any}
    sc = JsonScanner(raw_text, firstindex(raw_text), lastindex(raw_text))
    val = parse_json_value!(sc)
    skip_ws!(sc)
    req(sc.pos > sc.len, "trailing garbage after JSON root")
    req(val isa Dict{String, Any}, "Top-level JSON must be an object")
    return val::Dict{String, Any}
end

# ---------------------------------------------------------------------------
# Strict Field Parsers
# ---------------------------------------------------------------------------
@inline function bit_length_bi(v::BigInt)::Int
    return v == 0 ? 0 : ndigits(abs(v); base=2)
end

function parse_int_str(val::Any, label::String)::BigInt
    req(val isa String, label * ": must be integer string")
    s = strip(val::String)
    req(!isempty(s), label * ": empty integer string")
    req(isascii(s), label * ": non-ASCII char in integer")
    i0 = firstindex(s)
    if s[i0] == '-'
        i0 = nextind(s, i0)
        req(i0 <= lastindex(s), label * ": lone minus sign")
    end
    idx = i0
    while idx <= lastindex(s)
        ch = s[idx]
        req('0' <= ch <= '9', label * ": invalid ASCII digit")
        idx = nextind(s, idx)
    end
    v = parse(BigInt, s)
    req(bit_length_bi(v) <= MAX_INT_BITS, label * ": exceeds bit cap")
    return v
end

function parse_exact_int(val::Any, label::String)::BigInt
    req(val isa BigInt, label * ": must be JSON integer")
    v = val::BigInt
    req(bit_length_bi(v) <= MAX_INT_BITS, label * ": exceeds bit cap")
    return v
end

function parse_exact_bool(val::Any, label::String)::Bool
    req(val isa Bool, label * ": must be JSON boolean")
    return val::Bool
end

function parse_exact_rat(val::Any, label::String)::Rational{BigInt}
    req(val isa String, label * ": must be rational string")
    s = String(strip(val::String))
    req(!isempty(s), label * ": empty rational string")
    for ch in s
        req(ch != '.' && ch != 'e' && ch != 'E' && ch != ' ' && ch != '\t' && ch != '\n' && ch != '\r' && ch != '+',
            label * ": forbidden char in rational")
    end
    if occursin("/", s)
        parts = split(s, "/")
        req(length(parts) == 2, label * ": malformed fraction")
        num = parse_int_str(String(parts[1]), label * ".num")
        den = parse_int_str(String(parts[2]), label * ".den")
        req(den > 0, label * ": denominator must be > 0")
        return num // den
    end
    return parse_int_str(s, label) // BigInt(1)
end

# ---------------------------------------------------------------------------
# Pure-Integer 128-Bit Fixed-Point Outward Interval Arithmetic (ZERO floats)
# ---------------------------------------------------------------------------
const FIv = Tuple{BigInt, BigInt}

@inline function isqrt_ceil(n::BigInt)::BigInt
    req(n >= 0, "isqrt_ceil requires non-negative integer")
    r = isqrt(n)
    return r * r == n ? r : r + BigInt(1)
end

function comb_exact(n::Int, k::Int)::BigInt
    if k < 0 || k > n
        return BigInt(0)
    end
    num = BigInt(1)
    den = BigInt(1)
    m = k <= n - k ? k : n - k
    for i in 1:m
        num *= BigInt(n - i + 1)
        den *= BigInt(i)
    end
    return fld(num, den)
end

@inline function fiv_int(n::Integer)::FIv
    v = BigInt(n) << PREC
    return (v, v)
end

@inline function fiv_frac(q::Rational{BigInt})::FIv
    lo = fld(numerator(q) << PREC, denominator(q))
    hi = cld(numerator(q) << PREC, denominator(q))
    return (lo, hi)
end

@inline fiv_add(a::FIv, b::FIv)::FIv = (a[1] + b[1], a[2] + b[2])
@inline fiv_sub(a::FIv, b::FIv)::FIv = (a[1] - b[2], a[2] - b[1])
@inline fiv_neg(a::FIv)::FIv = (-a[2], -a[1])

function fiv_mul(a::FIv, b::FIv)::FIv
    p0 = a[1] * b[1]
    p1 = a[1] * b[2]
    p2 = a[2] * b[1]
    p3 = a[2] * b[2]
    pmin = p0
    if p1 < pmin; pmin = p1; end
    if p2 < pmin; pmin = p2; end
    if p3 < pmin; pmin = p3; end
    pmax = p0
    if p1 > pmax; pmax = p1; end
    if p2 > pmax; pmax = p2; end
    if p3 > pmax; pmax = p3; end
    return (fld(pmin, SCALE), cld(pmax, SCALE))
end

function fiv_mul_int(a::FIv, k::Integer)::FIv
    bk = BigInt(k)
    if bk >= 0
        return (a[1] * bk, a[2] * bk)
    end
    return (a[2] * bk, a[1] * bk)
end

function fiv_div_int_pos(a::FIv, d::Integer)::FIv
    bd = BigInt(d)
    req(bd > 0, "Division by non-positive integer")
    return (fld(a[1], bd), cld(a[2], bd))
end

function fiv_div(a::FIv, b::FIv)::FIv
    if b[1] > 0
        a0s = a[1] << PREC
        a1s = a[2] << PREC
        q0 = fld(a0s, b[1]); q1 = fld(a0s, b[2]); q2 = fld(a1s, b[1]); q3 = fld(a1s, b[2])
        lo = q0
        if q1 < lo; lo = q1; end
        if q2 < lo; lo = q2; end
        if q3 < lo; lo = q3; end
        r0 = cld(a0s, b[1]); r1 = cld(a0s, b[2]); r2 = cld(a1s, b[1]); r3 = cld(a1s, b[2])
        hi = r0
        if r1 > hi; hi = r1; end
        if r2 > hi; hi = r2; end
        if r3 > hi; hi = r3; end
        return (lo, hi)
    end
    req(b[2] < 0, "Division by interval containing 0")
    return fiv_div(fiv_neg(a), fiv_neg(b))
end

function fiv_sqrt(a::FIv)::FIv
    req(a[1] >= 0, "sqrt of negative interval")
    return (isqrt(a[1] << PREC), isqrt_ceil(a[2] << PREC))
end

function fiv_atan_inv(m::Int, terms::Int)::FIv
    acc = (BigInt(0), BigInt(0))
    m2 = BigInt(m) * BigInt(m)
    pow_m = BigInt(m)
    for k in 0:(terms - 1)
        t = fiv_frac(BigInt(1) // (BigInt(2 * k + 1) * pow_m))
        acc = (k % 2 == 0) ? fiv_add(acc, t) : fiv_sub(acc, t)
        pow_m *= m2
    end
    nxt_hi = cld(SCALE, BigInt(2 * terms + 1) * pow_m)
    if terms % 2 == 0
        return (acc[1], acc[2] + nxt_hi)
    end
    return (acc[1] - nxt_hi, acc[2])
end

const PI_IV = fiv_sub(fiv_mul_int(fiv_atan_inv(5, 45), 16), fiv_mul_int(fiv_atan_inv(239, 25), 4))

function _log_near1_iv(m_iv::FIv)::FIv
    one_iv = fiv_int(1)
    u = fiv_div(fiv_sub(m_iv, one_iv), fiv_add(m_iv, one_iv))
    u2 = fiv_mul(u, u)
    acc = (BigInt(0), BigInt(0))
    upow = u
    N = 36
    for j in 0:(N - 1)
        acc = fiv_add(acc, fiv_div_int_pos(upow, 2 * j + 1))
        upow = fiv_mul(upow, u2)
    end
    a0 = upow[1] < 0 ? -upow[1] : upow[1]
    a1 = upow[2] < 0 ? -upow[2] : upow[2]
    abs_hi = a0 >= a1 ? a0 : a1
    denom_lo = BigInt(2 * N + 1) * (SCALE - u2[2])
    req(denom_lo > 0, "log near-1 denominator non-positive")
    rem_hi = cld(abs_hi << PREC, denom_lo)
    acc = (acc[1] - rem_hi, acc[2] + rem_hi)
    return (acc[1] * 2, acc[2] * 2)
end

const LOG2_IV = _log_near1_iv(fiv_int(2))

function fiv_log_pt_scaled(x_sc::BigInt)::FIv
    req(x_sc > 0, "log of non-positive value")
    k = bit_length_bi(x_sc) - 1 - PREC
    if k >= 0
        m_num = x_sc
        m_den = BigInt(1) << (PREC + k)
    else
        m_num = x_sc << (-k)
        m_den = BigInt(1) << PREC
    end
    while 2 * m_num >= 3 * m_den
        m_den <<= 1
        k += 1
    end
    while 4 * m_num < 3 * m_den
        m_num <<= 1
        k -= 1
    end
    m_iv = (fld(m_num << PREC, m_den), cld(m_num << PREC, m_den))
    lm = _log_near1_iv(m_iv)
    if k == 0
        return lm
    end
    return fiv_add(lm, fiv_mul_int(LOG2_IV, k))
end

function fiv_log_frac(q::Rational{BigInt})::FIv
    req(q > 0, "log of non-positive fraction")
    k = bit_length_bi(numerator(q)) - bit_length_bi(denominator(q))
    if k >= 0
        m_num = numerator(q)
        m_den = denominator(q) << k
    else
        m_num = numerator(q) << (-k)
        m_den = denominator(q)
    end
    while 2 * m_num >= 3 * m_den
        m_den <<= 1
        k += 1
    end
    while 4 * m_num < 3 * m_den
        m_num <<= 1
        k -= 1
    end
    m_iv = (fld(m_num << PREC, m_den), cld(m_num << PREC, m_den))
    lm = _log_near1_iv(m_iv)
    if k == 0
        return lm
    end
    return fiv_add(lm, fiv_mul_int(LOG2_IV, k))
end

function fiv_log(x_iv::FIv)::FIv
    req(x_iv[1] > 0, "log of interval not strictly positive")
    return (fiv_log_pt_scaled(x_iv[1])[1], fiv_log_pt_scaled(x_iv[2])[2])
end

function _exp_small_pt(r_sc::BigInt)::FIv
    req(r_sc >= -SCALE && r_sc <= SCALE, "exp reduced argument out of [-1, 1]")
    r_iv = (r_sc, r_sc)
    acc = fiv_int(1)
    term = fiv_int(1)
    N = 40
    for j in 1:(N - 1)
        term = fiv_div_int_pos(fiv_mul(term, r_iv), j)
        acc = fiv_add(acc, term)
    end
    nxt = fiv_div_int_pos(fiv_mul(term, r_iv), N)
    a0 = nxt[1] < 0 ? -nxt[1] : nxt[1]
    a1 = nxt[2] < 0 ? -nxt[2] : nxt[2]
    rem_hi = (a0 >= a1 ? a0 : a1) * 2
    return (acc[1] - rem_hi, acc[2] + rem_hi)
end

function fiv_exp_pt(x_sc::BigInt)::FIv
    log2_mid = fld(LOG2_IV[1] + LOG2_IV[2], BigInt(2))
    half_l2 = fld(log2_mid, BigInt(2))
    k_bi = x_sc >= 0 ? fld(x_sc + half_l2, log2_mid) : -fld(-x_sc + half_l2, log2_mid)
    req(BigInt(-256) <= k_bi <= BigInt(256), "exp exponent out of safe range")
    k = Int(k_bi)
    r_iv = fiv_sub((x_sc, x_sc), fiv_mul_int(LOG2_IV, k))
    e_lo = _exp_small_pt(r_iv[1])[1]
    e_hi = _exp_small_pt(r_iv[2])[2]
    if k >= 0
        return (e_lo << k, e_hi << k)
    end
    sh = BigInt(1) << (-k)
    return (fld(e_lo, sh), cld(e_hi, sh))
end

function fiv_exp(x_iv::FIv)::FIv
    return (fiv_exp_pt(x_iv[1])[1], fiv_exp_pt(x_iv[2])[2])
end

function fiv_rpow_frac(base_q::Rational{BigInt}, exp_q::Rational{BigInt})::FIv
    req(base_q > 0, "rpow requires positive base")
    return fiv_exp(fiv_mul(fiv_log_frac(base_q), fiv_frac(exp_q)))
end

const BERN_EVEN = (
    (2, BigInt(1) // BigInt(6)),
    (4, BigInt(-1) // BigInt(30)),
    (6, BigInt(1) // BigInt(42)),
    (8, BigInt(-1) // BigInt(30)),
    (10, BigInt(5) // BigInt(66)),
    (12, BigInt(-691) // BigInt(2730)),
    (14, BigInt(7) // BigInt(6)),
    (16, BigInt(-3617) // BigInt(510)),
    (18, BigInt(43867) // BigInt(798)),
)

function fiv_digamma(x::Rational{BigInt})::FIv
    req(x > 0, "digamma requires x > 0")
    y = x
    shift = (BigInt(0), BigInt(0))
    while y < BigInt(25) // BigInt(1)
        shift = fiv_add(shift, fiv_frac(inv(y)))
        y += BigInt(1) // BigInt(1)
    end
    acc = fiv_sub(fiv_log_frac(y), fiv_frac(BigInt(1) // (BigInt(2) * y)))
    y2_iv = fiv_frac(y * y)
    ypow_iv = y2_iv
    for idx in 1:(length(BERN_EVEN) - 1)
        two_k, b2k = BERN_EVEN[idx]
        term_iv = fiv_div(fiv_frac((-b2k) // BigInt(two_k)), ypow_iv)
        acc = fiv_add(acc, term_iv)
        ypow_iv = fiv_mul(ypow_iv, y2_iv)
    end
    two_k_last, b_last = BERN_EVEN[end]
    rem_iv = fiv_div(fiv_frac((-b_last) // BigInt(two_k_last)), ypow_iv)
    req(rem_iv[2] < 0, "digamma Euler-Maclaurin remainder must be negative")
    acc = (acc[1] + rem_iv[1], acc[2])
    return fiv_sub(acc, shift)
end

const GAMMA_IV = fiv_neg(fiv_digamma(BigInt(1) // BigInt(1)))

function fiv_to_dec_floor(x_sc::BigInt, digits::Int)::String
    scale10 = BigInt(10)^digits
    v = fld(x_sc * scale10, SCALE)
    neg = v < 0
    if neg; v = -v; end
    whole, frac = divrem(v, scale10)
    fstr = string(frac)
    if length(fstr) < digits
        fstr = repeat("0", digits - length(fstr)) * fstr
    end
    return (neg ? "-" : "") * string(whole) * "." * fstr
end

function fiv_to_dec_ceil(x_sc::BigInt, digits::Int)::String
    scale10 = BigInt(10)^digits
    v = cld(x_sc * scale10, SCALE)
    neg = v < 0
    if neg; v = -v; end
    whole, frac = divrem(v, scale10)
    fstr = string(frac)
    if length(fstr) < digits
        fstr = repeat("0", digits - length(fstr)) * fstr
    end
    return (neg ? "-" : "") * string(whole) * "." * fstr
end

function frac_to_dec_floor(q::Rational{BigInt}, digits::Int)::String
    scale10 = BigInt(10)^digits
    v = fld(numerator(q) * scale10, denominator(q))
    neg = v < 0
    if neg; v = -v; end
    whole, frac = divrem(v, scale10)
    fstr = string(frac)
    if length(fstr) < digits
        fstr = repeat("0", digits - length(fstr)) * fstr
    end
    return (neg ? "-" : "") * string(whole) * "." * fstr
end

function bern_to_power_Q(C_Q::Matrix{Rational{BigInt}})::Matrix{Rational{BigInt}}
    M = fill(BigInt(0) // BigInt(1), 4, 4)
    for k in 0:3
        for m in k:3
            sgn = ((m - k) % 2 == 0) ? BigInt(1) : BigInt(-1)
            M[m + 1, k + 1] = (comb_exact(3, k) * comb_exact(3 - k, m - k) * sgn) // BigInt(1)
        end
    end
    T = fill(BigInt(0) // BigInt(1), 4, 4)
    for i in 1:4, j in 1:4
        s = BigInt(0) // BigInt(1)
        for k in 1:4
            s += M[i, k] * C_Q[k, j]
        end
        T[i, j] = s
    end
    A = fill(BigInt(0) // BigInt(1), 4, 4)
    for i in 1:4, j in 1:4
        s = BigInt(0) // BigInt(1)
        for k in 1:4
            s += T[i, k] * M[j, k]
        end
        A[i, j] = s
    end
    return A
end

function bernstein_forward_diff(C_Q::Matrix{Rational{BigInt}}, r::Int, s::Int, i::Int, j::Int)::Rational{BigInt}
    acc = BigInt(0) // BigInt(1)
    for k in 0:r
        crk = comb_exact(r, k)
        for l in 0:s
            csl = comb_exact(s, l)
            sgn = ((r - k + s - l) % 2 == 0) ? BigInt(1) : BigInt(-1)
            acc += ((sgn * crk * csl) // BigInt(1)) * C_Q[i + k + 1, j + l + 1]
        end
    end
    return acc
end

function verify_cert_dict(cert::Dict{String, Any})
    req(get(cert, "schema_version", nothing) == "c84a_unit_distance_lb_v1", "Unexpected schema_version")
    req(get(cert, "constant_id", nothing) == "84a", "Unexpected constant_id")
    req(get(cert, "side", nothing) == "lower_bound", "Unexpected side")

    # 1. Verify base_tower invariants against hardcoded SHA-256 pin FIRST
    bt_any = get(cert, "base_tower", nothing)
    req(bt_any isa Dict{String, Any}, "base_tower must be object")
    bt = bt_any::Dict{String, Any}
    D_base = parse_int_str(get(bt, "D_base", nothing), "base_tower.D_base")
    deg_base = parse_exact_int(get(bt, "degree", nothing), "base_tower.degree")
    ram_w1 = parse_exact_int(get(bt, "ram_weight_1", nothing), "base_tower.ram_weight_1")
    ram_f1 = parse_exact_rat(get(bt, "ram_frac_1", nothing), "base_tower.ram_frac_1")
    ram_w2 = parse_exact_int(get(bt, "ram_weight_2", nothing), "base_tower.ram_weight_2")
    ram_f2 = parse_exact_rat(get(bt, "ram_frac_2", nothing), "base_tower.ram_frac_2")
    disc_eps = parse_exact_rat(get(bt, "disc_eps", nothing), "base_tower.disc_eps")
    mark_q = parse_exact_int(get(bt, "mark_q", nothing), "base_tower.mark_q")
    mark_w = parse_exact_int(get(bt, "mark_width", nothing), "base_tower.mark_width")

    tower_canon =
        "SDP2026_84A2_TOWER_V1:D=" * string(D_base) *
        ";DEG=" * string(deg_base) *
        ";R1=" * string(ram_w1) * "*" * string(numerator(ram_f1)) * "/" * string(denominator(ram_f1)) *
        ";R2=" * string(ram_w2) * "*" * string(numerator(ram_f2)) * "/" * string(denominator(ram_f2)) *
        ";EPS=" * string(numerator(disc_eps)) * "/" * string(denominator(disc_eps)) *
        ";MARK_Q=" * string(mark_q) * ";MARK_W=" * string(mark_w) * "\n"
    tower_sha = sha256_hex_str(tower_canon)
    req(tower_sha == PIN_TOWER_SHA256, "Base tower SHA-256 pin mismatch: " * tower_sha)

    prov_any = get(cert, "provenance", nothing)
    req(prov_any isa Dict{String, Any}, "provenance must be object")
    prov = prov_any::Dict{String, Any}
    req(get(prov, "base_tower_pin_sha256", nothing) == PIN_TOWER_SHA256, "provenance base_tower pin mismatch")
    req(
        parse_exact_bool(get(prov, "unconditional", nothing), "provenance.unconditional") === false,
        "provenance.unconditional must be false (inherits ERH-port scope of [SDP2026-84a-2]*)",
    )

    # 2. Target increment & exponent vs live SOTA
    inc_Q = parse_exact_rat(get(cert, "target_increment", nothing), "target_increment")
    exp_Q = parse_exact_rat(get(cert, "claimed_exponent_lb", nothing), "claimed_exponent_lb")
    req(inc_Q > 0 && inc_Q < BigInt(1) // BigInt(2), "target_increment out of (0, 1/2)")
    req(exp_Q == BigInt(1) // BigInt(1) + inc_Q, "claimed_exponent_lb != 1 + target_increment")
    req(exp_Q > LIVE_SOTA, "claimed_exponent_lb does not strictly beat live SOTA")

    req_margin_floor = parse_exact_rat(get(cert, "required_margin_floor", nothing), "required_margin_floor")
    req(req_margin_floor >= BigInt(1) // BigInt(100000000), "required_margin_floor < 1/10^8")

    # 3. Pair profile & PairMono Bernstein checks
    pp_any = get(cert, "pair_profile", nothing)
    req(pp_any isa Dict{String, Any}, "pair_profile must be object")
    pp = pp_any::Dict{String, Any}
    s_Q = parse_exact_rat(get(pp, "s", nothing), "pair_profile.s")
    a_inv = parse_exact_int(get(pp, "a_inv", nothing), "pair_profile.a_inv")
    b_deg = parse_exact_int(get(pp, "bernstein_degree", nothing), "pair_profile.bernstein_degree")
    b_den = parse_exact_int(get(pp, "bernstein_den", nothing), "pair_profile.bernstein_den")
    N_grid_bi = parse_exact_int(get(pp, "mass_grid_N", nothing), "pair_profile.mass_grid_N")
    req(b_deg == BigInt(3), "bernstein_degree must equal 3")
    req(b_den > 0 && a_inv >= BigInt(100), "bernstein_den and a_inv invalid")
    req(BigInt(4) <= N_grid_bi <= BigInt(64), "mass_grid_N out of safe range 4..64")
    N_grid = Int(N_grid_bi)

    b_rows = get(pp, "bernstein_int", nothing)
    req(b_rows isa Vector && length(b_rows) == 4, "bernstein_int must be 4x4")
    C_int = Matrix{BigInt}(undef, 4, 4)
    for i in 1:4
        row = b_rows[i]
        req(row isa Vector && length(row) == 4, "bernstein_int row must have length 4")
        for j in 1:4
            C_int[i, j] = parse_int_str(row[j], "bernstein_int[" * string(i - 1) * "][" * string(j - 1) * "]")
        end
    end
    for i in 1:4, j in 1:4
        req(C_int[i, j] > 0, "bernstein_int must be strictly positive")
        req(C_int[i, j] == C_int[j, i], "bernstein_int not symmetric")
    end
    for i in 1:3, j in 1:4
        req(C_int[i + 1, j] >= C_int[i, j], "bernstein_int not monotone")
    end

    p_Q = (BigInt(2) // BigInt(1)) / exp_Q
    sp1_Q = s_Q * p_Q - (BigInt(1) // BigInt(1))
    q_beta_Q = BigInt(2) * sp1_Q
    req(s_Q > BigInt(1) // BigInt(1) && sp1_Q > 0 && q_beta_Q > 0, "Invalid profile exponents")

    # 4. Base field ell & period
    half = fiv_frac(BigInt(1) // BigInt(2))
    ram_sum = (ram_w1 * ram_f1 + ram_w2 * ram_f2) // deg_base
    ell_iv = fiv_add(
        fiv_div_int_pos(fiv_log_frac(D_base // BigInt(1)), deg_base),
        fiv_mul(fiv_frac(BigInt(1) // BigInt(1) + ram_sum + disc_eps), LOG2_IV),
    )
    period_iv = fiv_mul(fiv_frac(BigInt(2) // deg_base), fiv_log_frac(mark_q // BigInt(1)))

    # 5. Complex Fourier Tube & Dynamic Fourier Rate Certification (DEF-IOTA-01 & DEF-IOTA-02)
    ft_any = get(cert, "fourier_tube", nothing)
    req(ft_any isa Dict{String, Any}, "fourier_tube must be object")
    ft = ft_any::Dict{String, Any}
    w_tube = parse_exact_rat(get(ft, "w_tube", nothing), "fourier_tube.w_tube")
    omega = parse_exact_rat(get(ft, "omega", nothing), "fourier_tube.omega")
    tube_loss = parse_exact_rat(get(ft, "fourier_tube_loss", nothing), "fourier_tube.fourier_tube_loss")
    compact_delta = parse_exact_rat(get(ft, "compact_delta", nothing), "fourier_tube.compact_delta")

    req(w_tube > 0 && w_tube < BigInt(1) // BigInt(1), "fourier_tube.w_tube must lie in (0, 1)")
    req(omega > 0, "fourier_tube.omega must be > 0")
    req(tube_loss >= 0 && tube_loss < BigInt(3) // BigInt(5), "fourier_tube.fourier_tube_loss must lie in [0, 3/5)")
    req(compact_delta > 0, "fourier_tube.compact_delta must be > 0")

    # 5a) StudentComplexRoots quadratic discriminant
    w2 = w_tube * w_tube
    one_m_w2 = (BigInt(1) // BigInt(1)) - w2
    tube_disc = omega * omega * one_m_w2 - omega * w2 - w2
    req(omega * one_m_w2 - w2 > 0, "StudentComplexRoots constant term omega*(1-w^2)-w^2 <= 0")
    req(tube_disc >= 0, "StudentComplexRoots discriminant < 0")

    # 5b) RelativeTube.relative_certificate
    C_Q = Matrix{Rational{BigInt}}(undef, 4, 4)
    for i in 1:4, j in 1:4
        C_Q[i, j] = C_int[i, j] // b_den
    end
    max_rel_ratio = BigInt(0) // BigInt(1)
    for i in 0:3, j in 0:3
        rb = BigInt(0) // BigInt(1)
        for r in 0:i
            cir = comb_exact(i, r)
            for s_idx in 0:j
                if r + s_idx == 0; continue; end
                cjs = comb_exact(j, s_idx)
                dv = bernstein_forward_diff(C_Q, r, s_idx, i - r, j - s_idx)
                dv_abs = dv < 0 ? -dv : dv
                rb += ((cir * cjs) // BigInt(1)) * dv_abs * (omega^(r + s_idx))
            end
        end
        req(rb <= tube_loss * C_Q[i + 1, j + 1], "RelativeTube.relative_certificate failed")
        ratio = rb / C_Q[i + 1, j + 1]
        if ratio > max_rel_ratio
            max_rel_ratio = ratio
        end
    end

    # 5c) WitnessFourierConstants.fourierTubeConstant_le_four
    ftc_iv = fiv_mul(
        fiv_rpow_frac(inv(one_m_w2), BigInt(2) * s_Q * p_Q),
        fiv_rpow_frac((BigInt(1) // BigInt(1)) + tube_loss, p_Q),
    )
    req(ftc_iv[2] <= (BigInt(4) << PREC), "WitnessFourierConstants.fourierTubeConstant exceeds 4")

    # 5d) Dynamic studentFourierSigma, compactRate, and dynamic fourier_gap (ZERO hardcoded 188)
    sigma_student_iv = fiv_mul(fiv_mul(fiv_mul_int(PI_IV, 2), fiv_frac(w_tube)), fiv_sqrt(fiv_int(a_inv)))
    b_comp = BigInt(2) * compact_delta * p_Q
    compact_rate_iv = fiv_sqrt(fiv_div(fiv_mul(fiv_mul_int(LOG2_IV, 4), fiv_mul(PI_IV, PI_IV)), fiv_frac(b_comp)))
    eff_rate_lo = sigma_student_iv[1] <= compact_rate_iv[1] ? sigma_student_iv[1] : compact_rate_iv[1]
    req(eff_rate_lo >= (BigInt(94) << PREC), "Effective Fourier decay rate min(sigma_student, compactRate) < 94")

    fg_lhs = fiv_add(fiv_add(LOG2_IV, fiv_mul_int(fiv_log_frac(BigInt(5) // BigInt(1)), 2)), fiv_frac(BigInt(407) // BigInt(1000)))
    fg_rhs = fiv_mul((eff_rate_lo * BigInt(2), eff_rate_lo * BigInt(2)), fiv_exp(fiv_sub(fiv_mul(period_iv, half), ell_iv)))
    fg_gap_lo = fg_rhs[1] - fg_lhs[2]
    req(fg_gap_lo > 0, "Dynamic fourier_gap failed")

    # 6. Overlap O_lo
    A_Q = bern_to_power_Q(C_Q)
    eta_Q = Matrix{Rational{BigInt}}(undef, 4, 4)
    for i in 0:3, k in 0:3
        ev = BigInt(2) * s_Q + (BigInt(i + k) // BigInt(2)) - (BigInt(1) // BigInt(1))
        req(ev >= BigInt(1) // BigInt(1), "eta_Q < 1")
        eta_Q[i + 1, k + 1] = ev
    end
    psi_s = FIv[fiv_digamma(s_Q + (BigInt(i) // BigInt(2))) for i in 0:3]
    psi_eta = FIv[fiv_digamma(BigInt(2) * s_Q + (BigInt(s_ik) // BigInt(2)) - (BigInt(1) // BigInt(1))) for s_ik in 0:6]
    part_iv = Matrix{FIv}(undef, 4, 4)
    for i in 1:4, k in 1:4
        part_iv[i, k] = fiv_add(
            fiv_frac(inv(eta_Q[i, k])),
            fiv_mul(fiv_sub(fiv_sub(fiv_sub(psi_eta[i + k - 1], psi_s[i]), psi_s[k]), GAMMA_IV), half),
        )
    end
    log_ainv = fiv_log_frac(a_inv // BigInt(1))

    O_lead_iv = (BigInt(0), BigInt(0))
    neg_sum = BigInt(0) // BigInt(1)
    for i in 1:4, j in 1:4, k in 1:4, l in 1:4
        coeff = A_Q[i, j] * A_Q[k, l]
        if coeff < 0
            neg_sum += coeff
        end
        den = eta_Q[i, k] * eta_Q[j, l]
        term_iv = fiv_mul(
            fiv_add(fiv_add(log_ainv, part_iv[i, k]), part_iv[j, l]),
            fiv_frac(coeff / den),
        )
        O_lead_iv = fiv_add(O_lead_iv, term_iv)
    end
    a_Q = BigInt(1) // a_inv
    a_q4 = a_Q / BigInt(4)
    eps_rem_iv = fiv_mul(
        fiv_frac(a_q4 * a_q4),
        fiv_add(fiv_log_frac((BigInt(4) * a_inv) // BigInt(1)), fiv_int(1)),
    )
    O_lo_iv = fiv_add(O_lead_iv, fiv_mul(fiv_frac(neg_sum), eps_rem_iv))
    O_lo_sc = O_lo_iv[1]
    req(O_lo_sc > 0, "Overlap lower bound O_lo <= 0")

    # 7. Pair mass M_hi (PairMassRat)
    cPow = fill(BigInt(0) // BigInt(1), 4, 10, 10)
    cPow[1, 1, 1] = BigInt(1) // BigInt(1)
    for i in 1:4, j in 1:4
        cPow[2, i, j] = A_Q[i, j]
    end
    for m in 3:4
        for i1 in 1:10, j1 in 1:10
            v1 = cPow[m - 1, i1, j1]
            if v1 == 0; continue; end
            for i2 in 1:4, j2 in 1:4
                cPow[m, i1 + i2 - 1, j1 + j2 - 1] += v1 * A_Q[i2, j2]
            end
        end
    end

    gc = Vector{Rational{BigInt}}(undef, 5)
    gc[1] = BigInt(1) // BigInt(1)
    for k in 0:3
        gc[k + 2] = gc[k + 1] * (p_Q - (BigInt(k) // BigInt(1))) / BigInt(k + 1)
    end

    XL = Vector{BigInt}(undef, N_grid + 1)
    XU = Vector{BigInt}(undef, N_grid + 1)
    XL[1] = BigInt(0); XU[1] = BigInt(0)
    for k in 1:(N_grid - 1)
        rp = fiv_rpow_frac(BigInt(k) // BigInt(N_grid), q_beta_Q)
        XL[k + 1] = rp[1]; XU[k + 1] = rp[2]
    end
    XL[N_grid + 1] = SCALE; XU[N_grid + 1] = SCALE

    muLo = Matrix{BigInt}(undef, N_grid, 10)
    muHi = Matrix{BigInt}(undef, N_grid, 10)
    for k in 0:(N_grid - 1)
        lk = BigInt(k) // BigInt(N_grid)
        rk = BigInt(k + 1) // BigInt(N_grid)
        for m in 0:9
            fac = q_beta_Q / (q_beta_Q + (BigInt(m) // BigInt(1)))
            t1 = fiv_mul(fiv_frac(fac * (rk^m)), (XL[k + 2], XU[k + 2]))
            t2 = fiv_mul(fiv_frac(fac * (lk^m)), (XL[k + 1], XU[k + 1]))
            diff = fiv_sub(t1, t2)
            muLo[k + 1, m + 1] = diff[1] > 0 ? diff[1] : BigInt(0)
            muHi[k + 1, m + 1] = diff[2]
        end
    end

    function eval_PQ(x::Rational{BigInt}, y::Rational{BigInt})::Rational{BigInt}
        s_val = BigInt(0) // BigInt(1)
        for ii in 0:3
            xi = x^ii
            for jj in 0:3
                s_val += A_Q[ii + 1, jj + 1] * xi * (y^jj)
            end
        end
        return s_val
    end

    M_hi_sc = BigInt(0)
    for i in 0:(N_grid - 1), j in 0:(N_grid - 1)
        lo_p = eval_PQ(BigInt(i) // BigInt(N_grid), BigInt(j) // BigInt(N_grid))
        hi_p = eval_PQ(BigInt(i + 1) // BigInt(N_grid), BigInt(j + 1) // BigInt(N_grid))
        req(lo_p > 0 && hi_p >= lo_p, "Invalid cell polynomial range")
        h = (lo_p + hi_p) / BigInt(2)
        r_up = hi_p / h - (BigInt(1) // BigInt(1))
        r_dn = (BigInt(1) // BigInt(1)) - lo_p / h
        rho = r_up >= r_dn ? r_up : r_dn
        req(rho >= 0 && rho < BigInt(1) // BigInt(1), "Cell binomial radius rho >= 1")
        binA1 = gc[1] - gc[2] + gc[3] - gc[4]
        binA2 = (gc[2] - BigInt(2) * gc[3] + BigInt(3) * gc[4]) / h
        binA3 = (gc[3] - BigInt(3) * gc[4]) / (h * h)
        binA4 = gc[4] / (h * h * h)
        gc4_abs = gc[5] < 0 ? -gc[5] : gc[5]
        tail_q = gc4_abs * (rho^4) / ((BigInt(1) // BigInt(1)) - rho)
        ebar_hi = BigInt(0)
        for a in 1:10, b in 1:10
            cc = binA1 * cPow[1, a, b] + binA2 * cPow[2, a, b] + binA3 * cPow[3, a, b] + binA4 * cPow[4, a, b]
            if a == 1 && b == 1
                cc += tail_q
            end
            if cc == 0; continue; end
            cc_iv = fiv_frac(cc)
            if cc > 0
                prod_mu = fiv_mul((muHi[i + 1, a], muHi[i + 1, a]), (muHi[j + 1, b], muHi[j + 1, b]))
                ebar_hi += fiv_mul(cc_iv, prod_mu)[2]
            else
                prod_mu = fiv_mul((muLo[i + 1, a], muLo[i + 1, a]), (muLo[j + 1, b], muLo[j + 1, b]))
                ebar_hi += fiv_mul(cc_iv, prod_mu)[2]
            end
        end
        if ebar_hi > 0
            H_hi = fiv_rpow_frac(h, p_Q)[2]
            M_hi_sc += cld(H_hi * ebar_hi, SCALE)
        end
    end
    req(M_hi_sc > 0, "Pair mass upper bound M_hi <= 0")

    # 8. Marked place 2x2 shell at q = 729, width = 2
    ms_any = get(cert, "marked_shell_q729", nothing)
    req(ms_any isa Dict{String, Any}, "marked_shell_q729 must be object")
    ms = ms_any::Dict{String, Any}
    edge_mark = parse_exact_rat(get(ms, "edge", nothing), "marked_shell_q729.edge")
    corner_mark = parse_exact_rat(get(ms, "corner", nothing), "marked_shell_q729.corner")
    w_min = BigInt(1) // BigInt(200000000)
    req(w_min <= edge_mark <= BigInt(1) // BigInt(1), "marked_shell edge out of weight_range")
    req(w_min <= corner_mark <= BigInt(1) // BigInt(1), "marked_shell corner out of weight_range")

    r_m = (mark_q - BigInt(1)) // BigInt(1)
    k_m = (mark_w + BigInt(1)) // BigInt(1)
    en_m =
        k_m +
        BigInt(4) * edge_mark +
        BigInt(2) * (k_m * r_m + r_m - (BigInt(1) // BigInt(1))) * (edge_mark * edge_mark) +
        BigInt(4) * r_m * edge_mark * corner_mark +
        (k_m * r_m * r_m + BigInt(2) * r_m * (r_m - (BigInt(1) // BigInt(1)))) * (corner_mark * corner_mark)
    lp_m_iv = fiv_add(
        fiv_add(fiv_int(1), fiv_mul(fiv_frac(BigInt(2) * r_m), fiv_rpow_frac(edge_mark, p_Q))),
        fiv_mul(fiv_frac(r_m * r_m), fiv_rpow_frac(corner_mark, p_Q)),
    )
    mark_num_iv = fiv_add(
        fiv_sub(
            fiv_sub(fiv_log_frac(en_m), fiv_mul(fiv_frac(exp_Q), fiv_log(lp_m_iv))),
            fiv_mul(fiv_frac(inc_Q * mark_w), fiv_log_frac(mark_q // BigInt(1))),
        ),
        fiv_log_frac((mark_q - BigInt(1)) // mark_q),
    )
    mark_gain_iv = fiv_div_int_pos(mark_num_iv, deg_base)

    # 9. DirectDebit + DirectCensus + ShellZero
    dd_any = get(cert, "direct_debit", nothing)
    req(dd_any isa Dict{String, Any}, "direct_debit must be object")
    dd = dd_any::Dict{String, Any}
    q_split = parse_exact_int(get(dd, "q_split", nothing), "direct_debit.q_split")
    q_max = parse_exact_int(get(dd, "q_max", nothing), "direct_debit.q_max")
    M_cut = parse_exact_int(get(dd, "M_cut", nothing), "direct_debit.M_cut")
    c0_Q = parse_exact_rat(get(dd, "width0_edge_c", nothing), "direct_debit.width0_edge_c")
    rel_slack = parse_exact_rat(get(dd, "relative_residue_slack", nothing), "direct_debit.relative_residue_slack")
    knots_raw = get(dd, "shell_knots_sqrt_q", nothing)
    req(knots_raw isa Vector && 2 <= length(knots_raw) <= 64, "shell_knots_sqrt_q invalid length")
    knots = BigInt[parse_exact_int(knots_raw[i], "shell_knots_sqrt_q[" * string(i - 1) * "]") for i in 1:length(knots_raw)]

    req(q_split == BigInt(1690000), "direct_debit.q_split must equal 1690000")
    req(q_split < q_max <= BigInt(49000000), "direct_debit.q_max out of range")
    req(M_cut > 0, "direct_debit.M_cut must be > 0")
    req(c0_Q > 0 && w_min <= c0_Q / (q_max // BigInt(1)) <= BigInt(1) // BigInt(1), "width0_edge_c out of weight_range")
    req(rel_slack >= BigInt(1) // BigInt(100000000), "relative_residue_slack < 1/10^8")

    extra_floor = fiv_frac(BigInt(1) // BigInt(3000))[2]
    ug1 = fiv_add(fiv_sub(LOG2_IV, fiv_mul(fiv_frac(inc_Q), fiv_log_frac(BigInt(300) // BigInt(1)))), fiv_log_frac(BigInt(2) // BigInt(3)))
    ug2 = fiv_add(fiv_sub(LOG2_IV, fiv_mul(fiv_frac(inc_Q), fiv_log_frac(q_split // BigInt(1)))), fiv_log_frac(BigInt(299) // BigInt(300)))
    req(ug1[1] > extra_floor && ug2[1] > extra_floor, "MarginDirect.extras check failed")

    rt_qmax = isqrt(q_max)
    req(rt_qmax * rt_qmax == q_max, "q_max must be exact square")
    req((M_cut << PREC) <= fiv_log_frac(q_max // BigInt(1))[1] * (rt_qmax + BigInt(1)), "DirectDebit.direct_tail check failed")

    r_lo0 = isqrt(q_split)
    req(r_lo0 * r_lo0 == q_split, "q_split must be exact square")
    req(knots[1] == r_lo0 && knots[end] == rt_qmax, "shell_knots must span [sqrt(q_split), sqrt(q_max)]")
    e_r = BigInt(2) * ((BigInt(2) // BigInt(1)) - p_Q)
    req(e_r > 0 && e_r < BigInt(1) // BigInt(1), "ShellZero tangent exponent out of (0, 1)")
    c0_p_hi = fiv_rpow_frac(c0_Q, p_Q)[2]
    coeff_m_hi = fiv_mul(fiv_frac(BigInt(2) * exp_Q), (c0_p_hi, c0_p_hi))[2]

    min_shell_gap = BigInt(1000) << PREC
    for idx in 1:(length(knots) - 1)
        req(knots[idx] < knots[idx + 1], "shell_knots must be strictly increasing")
        ra_bi = knots[idx]
        rb_bi = knots[idx + 1]
        ra = ra_bi // BigInt(1)
        rb = rb_bi // BigInt(1)
        rmid = (ra + rb) / BigInt(2)
        q0 = ra * ra
        A_lo = BigInt(4) * c0_Q + BigInt(4) * c0_Q * c0_Q - BigInt(6) * c0_Q * c0_Q / q0
        req(A_lo > 0, "ShellZero A_lo <= 0")
        en_q_lo_sc = fiv_frac(A_lo / ((BigInt(1) // BigInt(1)) + A_lo / q0))[1]
        rmid_e_hi = fiv_rpow_frac(rmid, e_r)[2]
        log_q0_lo = fiv_log_frac(q0)[1]
        q0_fac_hi = fiv_frac(q0 / (q0 - (BigInt(1) // BigInt(1))))[2]
        slope_lo = fld(log_q0_lo, M_cut)
        for (r_end, r_end_bi) in ((ra, ra_bi), (rb, rb_bi))
            lin_fac = (BigInt(1) // BigInt(1)) + e_r * (r_end / rmid - (BigInt(1) // BigInt(1)))
            req(lin_fac > 0, "ShellZero tangent linear factor <= 0")
            mass_hi = fiv_mul(fiv_mul((coeff_m_hi, coeff_m_hi), (rmid_e_hi, rmid_e_hi)), fiv_frac(lin_fac))[2]
            g_zero = en_q_lo_sc - mass_hi
            sub_hi = q0_fac_hi - slope_lo * (r_end_bi + BigInt(1))
            g_pos = g_zero - sub_hi
            g_here = g_zero < g_pos ? g_zero : g_pos
            if g_here < min_shell_gap
                min_shell_gap = g_here
            end
        end
    end
    req(min_shell_gap > 0, "ShellZero.gain failed on [q_split, q_max]")

    cap_ell_iv = fiv_mul(fiv_sub(fiv_sub(ell_iv, fiv_log(fiv_mul_int(PI_IV, 8))), GAMMA_IV), half)
    tail_direct_hi_sc = cld(cap_ell_iv[2], M_cut)
    cons_tail_hi_sc = tail_direct_hi_sc + fiv_frac(rel_slack)[2]

    # 10. Functional J, Margin, and auxiliary
    J_iv = fiv_sub(
        fiv_sub(
            fiv_add(
                fiv_log_pt_scaled(O_lo_sc),
                fiv_mul(fiv_frac(BigInt(2) * exp_Q), fiv_log_frac(sp1_Q)),
            ),
            fiv_mul(fiv_frac(BigInt(2) * inc_Q), fiv_add(fiv_log(PI_IV), log_ainv)),
        ),
        fiv_mul(fiv_frac(exp_Q), fiv_log_pt_scaled(M_hi_sc)),
    )
    margin_iv = fiv_sub(
        fiv_sub(
            fiv_add(
                fiv_add(
                    fiv_mul(fiv_frac((BigInt(1) // BigInt(1)) - inc_Q), LOG2_IV),
                    fiv_mul(fiv_add(fiv_log(PI_IV), J_iv), half),
                ),
                mark_gain_iv,
            ),
            fiv_mul(fiv_frac((BigInt(1) // BigInt(2)) - inc_Q), ell_iv),
        ),
        (cons_tail_hi_sc, cons_tail_hi_sc),
    )
    req_floor_hi = fiv_frac(req_margin_floor)[2]
    req(margin_iv[1] > req_floor_hi, "Margin lower bound does not exceed required_margin_floor")

    aux_iv = fiv_add(
        fiv_add(fiv_sub(LOG2_IV, ell_iv), period_iv),
        fiv_mul(
            fiv_sub(
                fiv_mul_int(fiv_sub(fiv_add(fiv_log(PI_IV), log_ainv), fiv_log_frac(sp1_Q)), 2),
                fiv_mul(fiv_frac(p_Q), fiv_log_frac(BigInt(401) // BigInt(100))),
            ),
            half,
        ),
    )
    req(aux_iv[1] > 0, "auxiliary check failed")

    return (
        exp_Q = exp_Q,
        gain_Q = exp_Q - LIVE_SOTA,
        tube_disc = tube_disc,
        max_rel_ratio = max_rel_ratio,
        ftc_hi_sc = ftc_iv[2],
        sigma_student_lo_sc = sigma_student_iv[1],
        compact_rate_lo_sc = compact_rate_iv[1],
        fg_gap_lo_sc = fg_gap_lo,
        O_lo_sc = O_lo_sc,
        M_hi_sc = M_hi_sc,
        J_lo_sc = J_iv[1],
        cons_tail_hi_sc = cons_tail_hi_sc,
        shell_gap_sc = min_shell_gap,
        margin_lo_sc = margin_iv[1],
    )
end

# ---------------------------------------------------------------------------
# 22 Built-In Adversarial Negative Controls (incl. X01c/X02d/X04 tube exploits)
# ---------------------------------------------------------------------------
function run_builtin_negative_controls(valid_cert::Dict{String, Any})
    function expect_reject_json(name::String, bad_text::String)
        rejected = false
        try
            obj = parse_strict_json(bad_text)
            verify_cert_dict(obj)
        catch e
            if e isa CertRejectError
                rejected = true
            else
                rethrow(e)
            end
        end
        req(rejected, "NC " * name * " FAILED: hostile input accepted")
    end

    function expect_reject_dict(name::String, mutator::Function)
        bad = deepcopy(valid_cert)
        mutator(bad)
        rejected = false
        try
            verify_cert_dict(bad)
        catch e
            if e isa CertRejectError
                rejected = true
            else
                rethrow(e)
            end
        end
        req(rejected, "NC " * name * " FAILED: mutated certificate accepted")
    end

    expect_reject_json("NC01_dup_key_top", "{\"constant_id\":\"84a\",\"constant_id\":\"84a\"}")
    expect_reject_json("NC02_dup_key_nested", "{\"a\":{\"M_cut\":1,\"M_cut\":2}}")
    expect_reject_json("NC03_json_float", "{\"x\": 1.048}")
    expect_reject_json("NC04_json_sci", "{\"x\": 1e8}")
    expect_reject_json("NC05_json_nan", "{\"x\": NaN}")
    expect_reject_json("NC06_lone_surrogate", "{\"x\": \"\\uD800\"}")

    expect_reject_dict("NC07_non_ascii_digit", c -> (c["base_tower"]["D_base"] = "\u066123"))
    expect_reject_dict("NC08_raw_int_str_field", c -> (c["claimed_exponent_lb"] = BigInt(2)))
    expect_reject_dict("NC09_bigint_overflow", c -> (c["base_tower"]["D_base"] = string(BigInt(1) << 520)))
    expect_reject_dict("NC10_tower_pin_tamper", c -> (c["base_tower"]["D_base"] = "874216632400287968"))
    expect_reject_dict("NC11_bernstein_not_sym", c -> (c["pair_profile"]["bernstein_int"][1][2] = "260630"))
    expect_reject_dict("NC12_bernstein_not_mono", c -> begin
        c["pair_profile"]["bernstein_int"][2][1] = "99999"
        c["pair_profile"]["bernstein_int"][1][2] = "99999"
    end)
    expect_reject_dict("NC13_exp_inc_mismatch", c -> (c["claimed_exponent_lb"] = "262012010/250000000"))
    expect_reject_dict("NC14_bad_M_cut_tail", c -> (c["direct_debit"]["M_cut"] = BigInt(130000)))
    expect_reject_dict("NC15_shell_knots_gap", c -> (c["direct_debit"]["shell_knots_sqrt_q"][end] = BigInt(6999)))
    expect_reject_dict("NC16_margin_fail_overclaim", c -> begin
        c["target_increment"] = "48048040/1000000000"
        c["claimed_exponent_lb"] = "1048048040/1000000000"
    end)
    expect_reject_dict("NC17_live_sota_equal", c -> begin
        c["target_increment"] = "48048/1000000"
        c["claimed_exponent_lb"] = "1048048/1000000"
    end)
    expect_reject_dict("NC18_x04_w_tube_1over7", c -> (c["fourier_tube"]["w_tube"] = "1/7"))
    expect_reject_dict("NC19_x01c_ainv10650_fourier_fail", c -> begin
        c["pair_profile"]["a_inv"] = BigInt(10650)
        c["fourier_tube"]["w_tube"] = "1/7"
    end)
    expect_reject_dict("NC20_x02d_tube_relloss_gt_third", c -> begin
        c["pair_profile"]["bernstein_int"][1][3] = "354762"
        c["pair_profile"]["bernstein_int"][3][1] = "354762"
        c["pair_profile"]["bernstein_int"][1][4] = "875423"
        c["pair_profile"]["bernstein_int"][4][1] = "875423"
    end)
    expect_reject_dict("NC21_tube_disc_neg", c -> (c["fourier_tube"]["w_tube"] = "1/5"))
    expect_reject_dict("NC22_tube_const_gt_4", c -> begin
        c["pair_profile"]["bernstein_int"] = Any[Any["100000", "100000", "100000", "100000"] for _ in 1:4]
        c["fourier_tube"]["w_tube"] = "2/5"
        c["fourier_tube"]["omega"] = "3/5"
        c["fourier_tube"]["fourier_tube_loss"] = "1/2"
    end)
    return 22
end

function main(args::Vector{String})::Int
    skip_nc = false
    paths = String[]
    for a in args
        if a == "--skip-nc"
            skip_nc = true
        else
            push!(paths, a)
        end
    end
    cert_path = ""
    if length(paths) == 0
        cert_path = joinpath(@__DIR__, "c84a_lb_cert.json")
    elseif length(paths) == 1
        cert_path = paths[1]
    else
        println("REJECTED: Usage: verify_c84a_lb_engine2.jl [--skip-nc] [cert.json]")
        return 1
    end

    local cert_sha::String
    local res
    local nc_count::Int
    try
        raw_bytes = read(cert_path)
        cert_sha = sha256_hex_bytes(raw_bytes)
        req(isvalid(String, raw_bytes), "Invalid UTF-8 in JSON input")
        raw_text = String(raw_bytes)
        cert = parse_strict_json(raw_text)
        res = verify_cert_dict(cert)
        nc_count = skip_nc ? 0 : run_builtin_negative_controls(cert)
    catch e
        if e isa CertRejectError
            println("REJECTED: ", e.msg)
            return 1
        else
            println("REJECTED: ", typeof(e), ": ", sprint(showerror, e))
            return 1
        end
    end

    println("CONSTANT=C_84a_LB")
    println("CERT_SHA256=", cert_sha)
    println("BASE_TOWER_PIN_SHA256=", PIN_TOWER_SHA256)
    println("TUBE_DISCRIMINANT=", numerator(res.tube_disc), "/", denominator(res.tube_disc))
    println("TUBE_MAX_REL_LOSS=", frac_to_dec_floor(res.max_rel_ratio, 10))
    println("FOURIER_TUBE_CONST_HI=", fiv_to_dec_ceil(res.ftc_hi_sc, 9))
    println("STUDENT_FOURIER_SIGMA_LO=", fiv_to_dec_floor(res.sigma_student_lo_sc, 9))
    println("COMPACT_FOURIER_RATE_LO=", fiv_to_dec_floor(res.compact_rate_lo_sc, 9))
    println("FOURIER_GAP_LO=", fiv_to_dec_floor(res.fg_gap_lo_sc, 9))
    println("O_LO=", fiv_to_dec_floor(res.O_lo_sc, 9))
    println("M_HI=", fiv_to_dec_floor(res.M_hi_sc, 9))
    println("J_LO=", fiv_to_dec_floor(res.J_lo_sc, 9))
    println("CONS_TAIL_HI=", fiv_to_dec_floor(res.cons_tail_hi_sc, 10))
    println("SHELL_ZERO_MIN_GAP=", fiv_to_dec_floor(res.shell_gap_sc, 9))
    println("MARGIN_LO=", fiv_to_dec_floor(res.margin_lo_sc, 12))
    println("CLAIMED_LB=", numerator(res.exp_Q), "/", denominator(res.exp_Q))
    println("CLAIMED_LB_DEC=", frac_to_dec_floor(res.exp_Q, 9))
    println("LIVE_SOTA=", numerator(LIVE_SOTA), "/", denominator(LIVE_SOTA))
    println("GAIN_DEC=", frac_to_dec_floor(res.gain_Q, 9))
    println("BUILTIN_NCS_REJECTED=", nc_count, "/22")
    println("VERIFIED: C_84a_LB PASS")
    return 0
end

exit(main(ARGS))
