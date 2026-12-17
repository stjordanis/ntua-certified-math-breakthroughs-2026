#!/usr/bin/env julia
#=
Engine 2 Independent Zero-Float Pure-Base Verifier for C_7b Upper Bound
(Irrationality measure mu(Gamma(1/4))).

Zero external packages, zero using/import, zero Float16/Float32/Float64,
zero BigFloat/setrounding, zero @assert, zero hardcoded OS paths.
Uses ONLY Julia Core/Base BigInt and Rational{BigInt}.

Verifies unconditionally:
    mu(Gamma(1/4)) <= 391008035231152448001
strictly beating live teorth/optimizationproblems SOTA [Du2026-7b]
    676192086804691384797
by -285184051573538936796 (-42.18%).
=#

const MAX_INT_BITS = 512
const PREC = 128
const SCALE = BigInt(1) << PREC
const LIVE_SOTA = BigInt(676192086804691384797)
const PIN_Z2_RCUT8_SHA256 = "8c36347abd269b90d5de710e108cf8ce18d0736b8b7f40155297b353ecd2f3d4"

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
function bit_length_bi(v::BigInt)::Int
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
    return r * r == n ? r : r + 1
end

@inline function floor_div_pos(num::BigInt, den::BigInt)::BigInt
    req(den > 0, "floor_div_pos requires den > 0")
    return fld(num, den)
end

@inline function ceil_div_pos(num::BigInt, den::BigInt)::BigInt
    req(den > 0, "ceil_div_pos requires den > 0")
    return cld(num, den)
end

@inline floor_shr(x::BigInt, k::Int)::BigInt = fld(x, BigInt(1) << k)
@inline ceil_shr(x::BigInt, k::Int)::BigInt = cld(x, BigInt(1) << k)

@inline function fiv_int(n::Integer)::FIv
    v = BigInt(n) << PREC
    return (v, v)
end

@inline function fiv_frac(q::Rational{BigInt})::FIv
    lo = floor_div_pos(numerator(q) << PREC, denominator(q))
    hi = ceil_div_pos(numerator(q) << PREC, denominator(q))
    return (lo, hi)
end

@inline function fiv_range(q_lo::Rational{BigInt}, q_hi::Rational{BigInt})::FIv
    req(q_lo <= q_hi, "Empty rational range")
    lo = floor_div_pos(numerator(q_lo) << PREC, denominator(q_lo))
    hi = ceil_div_pos(numerator(q_hi) << PREC, denominator(q_hi))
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

function fiv_sq(a::FIv)::FIv
    if a[1] >= 0
        return (fld(a[1] * a[1], SCALE), cld(a[2] * a[2], SCALE))
    end
    if a[2] <= 0
        return (fld(a[2] * a[2], SCALE), cld(a[1] * a[1], SCALE))
    end
    m = -a[1] > a[2] ? -a[1] : a[2]
    return (BigInt(0), cld(m * m, SCALE))
end

@inline fiv_pow4(a::FIv)::FIv = fiv_sq(fiv_sq(a))
@inline fiv_max(a::FIv, b::FIv)::FIv = (a[1] >= b[1] ? a[1] : b[1], a[2] >= b[2] ? a[2] : b[2])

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

function fiv_log(x_iv::FIv)::FIv
    req(x_iv[1] > 0, "log of interval not strictly positive")
    return (fiv_log_pt_scaled(x_iv[1])[1], fiv_log_pt_scaled(x_iv[2])[2])
end

function fiv_sin_pt(x_sc::BigInt)::FIv
    bound8 = BigInt(8) * SCALE
    req(x_sc >= -bound8 && x_sc <= bound8, "sin argument out of [-8, 8]")
    x_iv = (x_sc, x_sc)
    x2_iv = fiv_mul(x_iv, x_iv)
    acc = (BigInt(0), BigInt(0))
    term = x_iv
    N = 26
    for k in 0:(N - 1)
        acc = (k % 2 == 0) ? fiv_add(acc, term) : fiv_sub(acc, term)
        term = fiv_div_int_pos(fiv_mul(term, x2_iv), (2 * k + 2) * (2 * k + 3))
    end
    a0 = term[1] < 0 ? -term[1] : term[1]
    a1 = term[2] < 0 ? -term[2] : term[2]
    rem_hi = a0 >= a1 ? a0 : a1
    lo = acc[1] - rem_hi
    hi = acc[2] + rem_hi
    if lo < -SCALE; lo = -SCALE; end
    if hi > SCALE; hi = SCALE; end
    return (lo, hi)
end

function fiv_sin(x_iv::FIv)::FIv
    bound8 = BigInt(8) * SCALE
    req(x_iv[1] >= -bound8 && x_iv[2] <= bound8, "sin interval out of [-8, 8]")
    mid = fld(x_iv[1] + x_iv[2], BigInt(2))
    rad = fld(x_iv[2] - x_iv[1] + BigInt(1), BigInt(2))
    sm = fiv_sin_pt(mid)
    lo = sm[1] - rad
    hi = sm[2] + rad
    if lo < -SCALE; lo = -SCALE; end
    if hi > SCALE; hi = SCALE; end
    return (lo, hi)
end

function fiv_arcsin(y_iv::FIv)::FIv
    req(y_iv[1] > 0 && y_iv[2] < SCALE, "arcsin argument must lie strictly in (0, 1)")
    pi_half_lo = fld(PI_IV[1], BigInt(2))
    pi_half_hi = cld(PI_IV[2], BigInt(2))

    function bisect_asin(target::BigInt, is_upper::Bool)::BigInt
        lo = BigInt(0)
        hi = pi_half_hi
        for _ in 1:132
            if hi - lo <= 1
                break
            end
            mid = fld(lo + hi, BigInt(2))
            sm = fiv_sin_pt(mid)
            if is_upper
                if sm[1] >= target
                    hi = mid
                else
                    lo = mid
                end
            else
                if sm[2] <= target
                    lo = mid
                else
                    hi = mid
                end
            end
        end
        if is_upper
            req(fiv_sin_pt(hi)[1] >= target && hi < pi_half_lo, "arcsin upper cert failed")
            return hi
        end
        req(fiv_sin_pt(lo)[2] <= target && lo >= 0, "arcsin lower cert failed")
        return lo
    end

    return (bisect_asin(y_iv[1], false), bisect_asin(y_iv[2], true))
end

function fiv_to_dec_floor(x_sc::BigInt, digits::Int)::String
    scale10 = BigInt(10)^digits
    v = fld(x_sc * scale10, SCALE)
    neg = v < 0
    if neg
        v = -v
    end
    whole, frac = divrem(v, scale10)
    fstr = string(frac)
    if length(fstr) < digits
        fstr = repeat("0", digits - length(fstr)) * fstr
    end
    return (neg ? "-" : "") * string(whole) * "." * fstr
end

# ---------------------------------------------------------------------------
# Lattice Base Sums & Voronoi Integral Remainders (R_cut = 8, cover = 9/10)
# ---------------------------------------------------------------------------
function compute_lattice_base(r2_list::Vector{BigInt})
    counts = Dict{BigInt, Int}()
    for r2 in r2_list
        counts[r2] = get(counts, r2, 0) + 1
    end
    L0 = (BigInt(0), BigInt(0))
    S1_0 = (BigInt(0), BigInt(0))
    S2_0 = (BigInt(0), BigInt(0))
    half = fiv_frac(BigInt(1) // BigInt(2))
    for r2 in sort(collect(keys(counts)))
        cnt = counts[r2]
        c_iv = fiv_int(cnt)
        r2_iv = fiv_int(r2)
        r_iv = fiv_sqrt(r2_iv)
        L0 = fiv_add(L0, fiv_mul(c_iv, fiv_mul(fiv_log(r2_iv), half)))
        S1_0 = fiv_add(S1_0, fiv_div(c_iv, r_iv))
        S2_0 = fiv_add(S2_0, fiv_div(c_iv, r2_iv))
    end
    return BigInt(length(r2_list)), L0, S1_0, S2_0
end

function lattice_norm_remainders(
    n_min::BigInt, cut_cnt::BigInt, L0_iv::FIv, S1_0_iv::FIv, S2_0_iv::FIv, cover_q::Rational{BigInt}
)
    req(n_min >= 10000, "n_min too small for lattice integral remainder")
    c_iv = fiv_frac(cover_q)
    c2_iv = fiv_sq(c_iv)
    r8 = fiv_int(8)
    log8 = fiv_log(r8)
    cross = fiv_sub(fiv_mul(PI_IV, fiv_sq(fiv_add(r8, c_iv))), fiv_int(1))
    bridge = fiv_sub(cross, fiv_int(cut_cnt))
    req(bridge[1] > 0, "Lattice bridge count non-positive")
    half = fiv_frac(BigInt(1) // BigInt(2))
    quarter = fiv_frac(BigInt(1) // BigInt(4))
    FL8 = fiv_add(
        fiv_mul_int(fiv_sub(fiv_mul(log8, half), quarter), 64),
        fiv_mul(fiv_mul(c_iv, r8), fiv_sub(log8, fiv_int(1))),
    )
    C_const = fiv_add(
        fiv_sub(fiv_sub(fiv_mul(fiv_mul_int(PI_IV, 2), FL8), L0_iv), fiv_mul(bridge, log8)),
        fiv_mul(fiv_sub(fiv_int(1), fiv_mul(fiv_mul_int(PI_IV, 3), c2_iv)), half),
    )
    n_iv = fiv_int(n_min)
    np1 = fiv_int(n_min + 1)
    u_iv = fiv_sqrt(fiv_div(np1, PI_IV))
    v_iv = fiv_sub(u_iv, c_iv)
    req(v_iv[1] > (BigInt(8) << PREC), "Lattice outer radius v(n) <= 8")

    z0 = (BigInt(0), BigInt(0))
    t1 = fiv_div(
        fiv_mul(fiv_mul(fiv_sub(fiv_mul(PI_IV, c2_iv), fiv_int(1)), half), fiv_log(fiv_div(n_iv, PI_IV))),
        n_iv,
    )
    t2 = fiv_div(fiv_mul(c_iv, fiv_add(fiv_int(1), fiv_div(fiv_int(1), n_iv))), v_iv)
    t3 = fiv_div(fiv_mul(fiv_mul(c_iv, fiv_sqrt(PI_IV)), fiv_sqrt(np1)), n_iv)
    t4 = fiv_div(fiv_max(z0, C_const), n_iv)
    DL_norm = fiv_add(fiv_add(fiv_add(t1, t2), t3), t4)

    C1 = fiv_sub(fiv_add(S1_0_iv, fiv_div_int_pos(bridge, 8)), fiv_mul_int(PI_IV, 16))
    S1_norm = fiv_add(
        fiv_add(
            fiv_div(fiv_max(z0, C1), n_iv),
            fiv_div(fiv_mul(fiv_mul_int(fiv_sqrt(PI_IV), 2), fiv_sqrt(np1)), n_iv),
        ),
        fiv_div(fiv_mul(fiv_mul(fiv_mul_int(PI_IV, 2), c_iv), fiv_log(fiv_div(u_iv, r8))), n_iv),
    )

    C2 = fiv_add(
        fiv_add(S2_0_iv, fiv_div_int_pos(bridge, 64)),
        fiv_div_int_pos(fiv_mul(fiv_mul_int(PI_IV, 2), c_iv), 8),
    )
    S2_norm = fiv_add(
        fiv_div(fiv_max(z0, C2), n_iv),
        fiv_div(fiv_mul(fiv_mul_int(PI_IV, 2), fiv_log(fiv_div(u_iv, r8))), n_iv),
    )
    return DL_norm[2], S1_norm[2], S2_norm[2]
end

function verify_regime(
    reg::Any, idx::Int, H0_int::BigInt, rs_const::Rational{BigInt}, cover_q::Rational{BigInt},
    cut_cnt::BigInt, L0_iv::FIv, S1_0_iv::FIv, S2_0_iv::FIv
)
    req(reg isa Dict{String, Any}, "regime must be object")
    rd = reg::Dict{String, Any}
    pfx = "regimes[" * string(idx - 1) * "]"
    M_c = parse_exact_int(get(rd, "M_c", nothing), pfx * ".M_c")
    W_c = parse_exact_int(get(rd, "W_c", nothing), pfx * ".W_c")
    B_c = parse_exact_int(get(rd, "B_c", nothing), pfx * ".B_c")
    r10 = parse_exact_int(get(rd, "r10", nothing), pfx * ".r10")
    l10 = parse_exact_int(get(rd, "l10", nothing), pfx * ".l10")
    T_c = parse_exact_int(get(rd, "T_c", nothing), pfx * ".T_c")
    t_lo = parse_exact_int(get(rd, "t_lo", nothing), pfx * ".t_lo")
    t_hi = parse_exact_int(get(rd, "t_hi", nothing), pfx * ".t_hi")
    sf = parse_exact_int(get(rd, "slope_factor", nothing), pfx * ".slope_factor")
    use_exact = parse_exact_bool(get(rd, "use_exact_sums", nothing), pfx * ".use_exact_sums")

    req(M_c > 0 && mod(M_c, 2) == 0, pfx * ".M_c must be positive even")
    req(W_c > M_c && mod(W_c, 2) == 0, pfx * ".W_c must be even and > M_c")
    req(B_c >= 1 && r10 > 10 && l10 > 10 && T_c >= 1 && sf >= 1, pfx * " invalid positive params")
    req(t_lo >= 48 && t_lo <= t_hi, pfx * " invalid t range")
    req(W_c * t_hi + 1 <= BigInt(200000000), pfx * " exceeds Basu lattice limit 2e8")

    half = fiv_frac(BigInt(1) // BigInt(2))
    H0 = fiv_int(H0_int)
    t_iv = fiv_range(t_lo // BigInt(1), t_hi // BigInt(1))
    e_hi = fiv_frac(BigInt(1) // t_lo)
    e_iv = fiv_range(BigInt(1) // t_hi, BigInt(1) // t_lo)
    e2_iv = fiv_sq(e_iv)

    pad = fiv_mul(fiv_sqrt(fiv_int(2)), half)
    R_half = fiv_frac(W_c // BigInt(2))
    H_half = fiv_frac(M_c // BigInt(2))
    ri = fiv_add(R_half, fiv_mul(fiv_sub(half, pad), e_hi))
    ro = fiv_add(R_half, fiv_mul(fiv_add(fiv_frac(BigInt(51) // BigInt(100)), pad), e_hi))
    hi_h = H_half
    ho_h = fiv_add(H_half, fiv_mul(half, e_hi))
    req(ri[1] > hi_h[2] && ro[1] > ho_h[2], pfx * " clipped disk ratio >= 1")

    function area_moment(rad_iv::FIv, hh_iv::FIv)
        u = fiv_arcsin(fiv_div(hh_iv, rad_iv))
        s2 = fiv_sin(fiv_mul_int(u, 2))
        s4 = fiv_sin(fiv_mul_int(u, 4))
        area = fiv_mul(fiv_sq(rad_iv), fiv_add(fiv_mul_int(u, 2), s2))
        mom = fiv_mul(
            fiv_pow4(rad_iv),
            fiv_sub(fiv_add(u, fiv_div_int_pos(s2, 3)), fiv_div_int_pos(s4, 12)),
        )
        return area, mom
    end

    a_in, _ = area_moment(ri, hi_h)
    a_out, mom_out = area_moment(ro, ho_h)
    req(a_in[1] > 0 && a_out[2] >= a_in[1], pfx * " invalid clipped disk area")
    N_iv = (a_in[1], a_out[2])
    m2_hi = fiv_div(mom_out, a_in)[2]
    req(m2_hi > 0, pfx * " non-positive second moment")
    m2_iv = (BigInt(0), m2_hi)
    d_iv = (BigInt(0), SCALE)
    w_iv = (BigInt(2) << PREC, BigInt(6) << PREC)

    x_iv = fiv_mul(fiv_mul_int(H0, T_c), t_iv)
    bs_iv = fiv_mul_int(fiv_add(fiv_int(M_c), e_iv), B_c)
    b_iv = fiv_mul(bs_iv, t_iv)
    K_iv = fiv_add(fiv_mul(fiv_add(fiv_int(M_c), e_iv), t_iv), fiv_int(4))
    A_iv = fiv_add(
        fiv_div(
            fiv_frac(r10 // BigInt(10)),
            fiv_add(fiv_int(B_c), fiv_div(fiv_int(1), fiv_mul(fiv_add(fiv_int(M_c), e_iv), t_iv))),
        ),
        fiv_div(fiv_int(1), x_iv),
    )
    Z_iv = fiv_add(
        fiv_add(fiv_mul_int(A_iv, BigInt(4) * B_c), fiv_div(fiv_int(BigInt(3) * B_c), x_iv)),
        fiv_div(fiv_int(1), x_iv),
    )
    lx = fiv_log(fiv_frac(BigInt(5) // BigInt(4)))
    TcH0 = fiv_int(T_c * H0_int)
    rho = fiv_add(
        fiv_add(fiv_log(fiv_int(4)), fiv_mul(A_iv, lx)),
        fiv_div(fiv_mul(bs_iv, fiv_log(fiv_mul_int(K_iv, 4))), TcH0),
    )
    col = fiv_add(
        fiv_add(fiv_mul(A_iv, lx), fiv_div_int_pos(bs_iv, T_c)),
        fiv_div(fiv_mul(bs_iv, fiv_log(fiv_mul_int(K_iv, 3))), TcH0),
    )
    ell = fiv_add(
        fiv_log(fiv_int(4)),
        fiv_mul(fiv_frac(rs_const), fiv_add(fiv_int(1), fiv_log(b_iv))),
    )
    q_iv = fiv_frac(BigInt(10) // (r10 - BigInt(10)))
    cost = fiv_add(
        fiv_add(
            fiv_add(
                fiv_mul(
                    d_iv,
                    fiv_add(
                        fiv_mul(fiv_add(fiv_int(1), q_iv), col),
                        fiv_mul(fiv_add(Z_iv, q_iv), ell),
                    ),
                ),
                fiv_mul(fiv_mul(q_iv, rho), e2_iv),
            ),
            fiv_div(
                fiv_mul(
                    fiv_mul(fiv_add(fiv_int(1), q_iv), fiv_add(d_iv, e2_iv)),
                    fiv_log(fiv_mul(fiv_add(fiv_mul(A_iv, x_iv), fiv_int(1)), fiv_add(b_iv, fiv_int(1)))),
                ),
                fiv_mul_int(x_iv, 2),
            ),
        ),
        fiv_div(fiv_mul(fiv_log(fiv_int(3)), e2_iv), x_iv),
    )

    rad = fiv_add(R_half, fiv_mul(e_iv, half))
    r_in = fiv_add(R_half, fiv_mul(e_iv, fiv_frac(BigInt(3) // BigInt(2))))
    lam_iv = fiv_frac(l10 // BigInt(10))
    out = fiv_mul(lam_iv, r_in)

    sigma(w_arg::FIv)::FIv = fiv_add(
        fiv_mul(fiv_log(fiv_int(8)), e2_iv),
        fiv_mul(fiv_mul(PI_IV, fiv_sq(fiv_add(w_arg, fiv_div(e_iv, w_iv)))), half),
    )

    cf = fiv_add(fiv_mul_int(A_iv, 2), fiv_div(bs_iv, TcH0))
    growth = fiv_add(
        fiv_add(fiv_mul(cf, sigma(out)), fiv_mul(fiv_mul(A_iv, fiv_log(fiv_int(3))), e2_iv)),
        fiv_mul(
            fiv_mul(
                fiv_div(bs_iv, TcH0),
                fiv_log(fiv_add(fiv_int(1), fiv_mul_int(fiv_mul(fiv_mul(w_iv, t_iv), out), 2))),
            ),
            e2_iv,
        ),
    )
    common = fiv_add(
        fiv_add(
            fiv_add(fiv_mul(cf, sigma(r_in)), fiv_mul(fiv_mul(A_iv, lx), e2_iv)),
            fiv_div(fiv_mul(fiv_add(fiv_log(fiv_frac(BigInt(8) // BigInt(7))), fiv_log(b_iv)), e2_iv), x_iv),
        ),
        fiv_mul(fiv_div(fiv_mul(bs_iv, fiv_log(fiv_mul_int(K_iv, 4))), TcH0), e2_iv),
    )

    V_fn(w_arg::FIv)::FIv = fiv_add(fiv_sq(w_arg), m2_iv)

    vs = fiv_div(fiv_int(1), fiv_mul(fiv_sq(lam_iv), r_in))
    one_m_vs_rad = fiv_sub(fiv_int(1), fiv_mul(vs, rad))
    req(one_m_vs_rad[1] > 0, pfx * " 1 - vs*rad <= 0")
    gain = fiv_mul(
        N_iv,
        fiv_sub(
            fiv_log(fiv_div(out, fiv_sqrt(V_fn(r_in)))),
            fiv_div(fiv_mul(fiv_sq(vs), m2_iv), fiv_mul_int(one_m_vs_rad, 2)),
        ),
    )

    n_iv = fiv_sub(N_iv, e2_iv)
    req(n_iv[1] > 0, pfx * " n_iv <= 0")

    local X_r_in::FIv
    local X_out::FIv
    local invs::FIv
    if use_exact
        n_min_int = fld(a_in[1] * t_lo * t_lo, SCALE) - BigInt(1)
        DL_hi, S1_hi, S2_hi = lattice_norm_remainders(n_min_int, cut_cnt, L0_iv, S1_0_iv, S2_0_iv, cover_q)
        N_hi_iv = (BigInt(0), a_out[2])
        DL_term = fiv_mul(N_hi_iv, (BigInt(0), DL_hi))
        z0 = (BigInt(0), BigInt(0))
        function X_exact(w_arg::FIv)::FIv
            per = fiv_add(
                fiv_mul(
                    fiv_log(
                        fiv_div(
                            fiv_mul(fiv_mul(fiv_add(fiv_int(1), fiv_div(e2_iv, n_iv)), PI_IV), V_fn(w_arg)),
                            n_iv,
                        )
                    ),
                    half,
                ),
                half,
            )
            return fiv_add(
                fiv_add(fiv_mul(n_iv, fiv_max(per, z0)), DL_term),
                fiv_mul(e2_iv, fiv_log(fiv_mul(fiv_mul(w_iv, fiv_add(w_arg, rad)), t_iv))),
            )
        end
        X_r_in = X_exact(r_in)
        X_out = X_exact(out)
        invs_fac = fiv_add(fiv_div_int_pos((BigInt(0), S1_hi), 2), fiv_div_int_pos((BigInt(0), S2_hi), 4))
        invs = fiv_mul(N_hi_iv, invs_fac)
    else
        log_cov = fiv_log(fiv_frac(cover_q))
        function X_basu(w_arg::FIv)::FIv
            per = fiv_sub(
                fiv_add(
                    fiv_mul(
                        fiv_log(
                            fiv_div(
                                fiv_mul(fiv_mul(fiv_add(fiv_int(1), fiv_div(e2_iv, n_iv)), PI_IV), V_fn(w_arg)),
                                n_iv,
                            )
                        ),
                        half,
                    ),
                    half,
                ),
                log_cov,
            )
            return fiv_add(
                fiv_mul(n_iv, per),
                fiv_mul(
                    e2_iv,
                    fiv_add(fiv_int(900), fiv_log(fiv_mul(fiv_mul(w_iv, fiv_add(w_arg, rad)), t_iv))),
                ),
            )
        end
        X_r_in = X_basu(r_in)
        X_out = X_basu(out)
        invs = fiv_add(
            fiv_div_int_pos(fiv_add(fiv_div_int_pos(n_iv, 8), fiv_mul_int(e2_iv, 400)), 2),
            fiv_div_int_pos(fiv_add(fiv_div_int_pos(n_iv, 64), fiv_mul_int(e2_iv, 400)), 4),
        )
    end

    hermite = fiv_add(
        fiv_add(fiv_max(X_r_in, fiv_sub(X_out, gain)), invs),
        fiv_div(
            fiv_mul(
                fiv_log(fiv_mul(fiv_mul(fiv_mul_int(N_iv, 2), fiv_sq(t_iv)), fiv_sq(x_iv))),
                e2_iv,
            ),
            x_iv,
        ),
    )
    log64_e2 = fiv_mul(fiv_log(fiv_int(64)), e2_iv)
    err = fiv_add(fiv_max(fiv_add(hermite, log64_e2), fiv_mul(Z_iv, log64_e2)), common)

    contraction = fiv_sub(fiv_sub(gain, cost), growth)
    separation = fiv_sub(fiv_int(sf), fiv_mul(fiv_add(fiv_int(T_c), fiv_div(e_iv, H0)), fiv_add(cost, err)))
    req(contraction[1] > 0, pfx * " contraction failed")
    req(separation[1] > 0, pfx * " separation failed")
    return contraction[1], separation[1], t_lo, t_hi, sf
end

function verify_cert_dict(cert::Dict{String, Any})
    req(get(cert, "schema_version", nothing) == "c7b_gamma_quarter_ub_v1", "Unexpected schema_version")
    req(get(cert, "constant_id", nothing) == "7b", "Unexpected constant_id")
    req(get(cert, "side", nothing) == "upper_bound", "Unexpected side")

    # 1. Verify lattice R_cut = 8 table against BOTH hardcoded SHA-256 pin AND fresh Z^2 enumeration
    lat_raw = get(cert, "lattice_r2_rcut8", nothing)
    req(lat_raw isa Vector && length(lat_raw) == 196, "lattice_r2_rcut8 must have length 196")
    lat_r2 = BigInt[parse_exact_int(lat_raw[i], "lattice_r2_rcut8[" * string(i - 1) * "]") for i in 1:196]
    expected_r2 = BigInt[]
    for i in -8:8, j in -8:8
        r2 = i * i + j * j
        if 1 <= r2 <= 64
            push!(expected_r2, BigInt(r2))
        end
    end
    sort!(expected_r2)
    req(lat_r2 == expected_r2, "lattice_r2_rcut8 does not match Z^2 ball of radius 8")
    lat_canon = "Z2_RCUT8_V1:" * join([string(x) for x in lat_r2], ",") * "\n"
    lat_sha = sha256_hex_str(lat_canon)
    req(lat_sha == PIN_Z2_RCUT8_SHA256, "lattice SHA-256 pin mismatch: " * lat_sha)

    prov = get(cert, "provenance", nothing)
    req(prov isa Dict{String, Any}, "provenance must be object")
    prov_d = prov::Dict{String, Any}
    req(get(prov_d, "lattice_rcut8_pin_sha256", nothing) == PIN_Z2_RCUT8_SHA256, "provenance lattice pin mismatch")
    req(parse_exact_bool(get(prov_d, "unconditional", nothing), "provenance.unconditional") === true, "unconditional must be true")

    # 2. Verify Basu constants
    consts = get(cert, "constants", nothing)
    req(consts isa Dict{String, Any}, "constants must be object")
    cd = consts::Dict{String, Any}
    H0_int = parse_exact_int(get(cd, "H0", nothing), "constants.H0")
    rs_const = parse_exact_rat(get(cd, "rosser_schoenfeld_const", nothing), "constants.rosser_schoenfeld_const")
    beta_q = parse_exact_rat(get(cd, "dirichlet_beta", nothing), "constants.dirichlet_beta")
    diaz_f = parse_exact_rat(get(cd, "diaz_f", nothing), "constants.diaz_f")
    chart_c = parse_exact_int(get(cd, "chart_c", nothing), "constants.chart_c")
    r_cut = parse_exact_int(get(cd, "lattice_R_cut", nothing), "constants.lattice_R_cut")
    cover_q = parse_exact_rat(get(cd, "lattice_cover", nothing), "constants.lattice_cover")

    req(H0_int == BigInt(1000000), "constants.H0 must equal 1000000")
    req(rs_const == BigInt(103883) // BigInt(100000), "rosser_schoenfeld_const mismatch")
    req(beta_q == BigInt(999) // BigInt(1000), "dirichlet_beta mismatch")
    req(diaz_f == BigInt(208) // BigInt(625), "diaz_f mismatch")
    req(chart_c == BigInt(4), "chart_c mismatch")
    req(r_cut == BigInt(8), "lattice_R_cut mismatch")
    req(cover_q == BigInt(9) // BigInt(10), "lattice_cover mismatch")
    req(cover_q * cover_q > BigInt(1) // BigInt(2), "lattice_cover must exceed sqrt(2)/2")

    # 3. Parse conversion block
    conv = get(cert, "conversion", nothing)
    req(conv isa Dict{String, Any}, "conversion must be object")
    cv = conv::Dict{String, Any}
    D = parse_int_str(get(cv, "D", nothing), "conversion.D")
    K = parse_int_str(get(cv, "K", nothing), "conversion.K")
    U = parse_int_str(get(cv, "U", nothing), "conversion.U")
    m = parse_int_str(get(cv, "m", nothing), "conversion.m")
    claimed_J = parse_int_str(get(cv, "claimed_mu_ub", nothing), "conversion.claimed_mu_ub")
    req(D > 0 && K > 0 && U > 0 && m > 0 && claimed_J > 0, "conversion params must be positive")

    # 4. Precompute exact lattice prefix sums
    cut_cnt, L0_iv, S1_0_iv, S2_0_iv = compute_lattice_base(lat_r2)

    # 5. Verify contiguous regimes covering ALL 1 <= d <= D
    regimes = get(cert, "regimes", nothing)
    req(regimes isa Vector && 1 <= length(regimes) <= 32, "regimes must be list of length 1..32")
    expected_d_lo = BigInt(1)
    regime_summaries = Tuple{Int, BigInt, BigInt, BigInt, BigInt}[]
    for idx in 1:length(regimes)
        reg = regimes[idx]
        req(reg isa Dict{String, Any}, "regime must be object")
        rd = reg::Dict{String, Any}
        d_lo = parse_int_str(get(rd, "d_lo", nothing), "regimes[" * string(idx - 1) * "].d_lo")
        d_hi = parse_int_str(get(rd, "d_hi", nothing), "regimes[" * string(idx - 1) * "].d_hi")
        req(d_lo == expected_d_lo, "regime degree gap/overlap")
        req(d_lo <= d_hi, "regime d_lo > d_hi")
        con_lo, sep_lo, t_lo, t_hi, sf = verify_regime(
            rd, idx, H0_int, rs_const, cover_q, cut_cnt, L0_iv, S1_0_iv, S2_0_iv
        )
        t_req_lo = isqrt_ceil(d_lo)
        if t_req_lo < 48; t_req_lo = BigInt(48); end
        t_req_hi = isqrt_ceil(d_hi)
        if t_req_hi < 48; t_req_hi = BigInt(48); end
        req(t_lo <= t_req_lo, "regime t_lo does not cover scale(d_lo)")
        req(t_hi >= t_req_hi, "regime t_hi does not cover scale(d_hi)")

        if d_lo <= BigInt(48 * 48)
            req(sf * (BigInt(48)^3) <= K, "regime small-d budget exceeds K")
        end
        if d_hi > BigInt(48 * 48)
            req(sf * (t_hi + BigInt(3)) <= K, "regime large-d budget exceeds K")
        end
        push!(regime_summaries, (idx, d_lo, d_hi, con_lo, sep_lo))
        expected_d_lo = d_hi + BigInt(1)
    end

    req(expected_d_lo == D + BigInt(1), "regimes do not terminate at D")

    # 6. Verify Basu concrete_conversion (hm: m >= 10^9, hd: D + 1 <= 2^40)
    req(m >= BigInt(1000000000), "conversion m violates Basu concrete_conversion bound m >= 10^9")
    req(D + BigInt(1) <= (BigInt(1) << 40), "conversion D violates Basu concrete_conversion bound D + 1 <= 2^40")
    req(H0_int * (U - K) >= BigInt(10) * K + BigInt(100), "conversion U violates Basu beta=999/1000 bound")
    J_exact = U * D + chart_c * K * m + BigInt(1)
    req(numerator(diaz_f) * D * m > denominator(diaz_f) * J_exact, "conversion m violates Diaz threshold")
    req(claimed_J >= J_exact, "claimed_mu_ub < certified J")
    req(claimed_J < LIVE_SOTA, "claimed_mu_ub does not strictly beat live SOTA")

    return (
        D = D, K = K, U = U, m = m,
        J_exact = J_exact, claimed_J = claimed_J,
        margin_vs_sota = LIVE_SOTA - claimed_J,
        regimes = regime_summaries,
    )
end

# ---------------------------------------------------------------------------
# 17 Built-In Adversarial Negative Controls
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

    expect_reject_json("NC01_dup_key_top", "{\"constant_id\":\"7b\",\"constant_id\":\"7b\"}")
    expect_reject_json("NC02_dup_key_nested", "{\"a\":{\"K\":\"1\",\"K\":\"2\"}}")
    expect_reject_json("NC03_json_float", "{\"x\": 1.5}")
    expect_reject_json("NC04_json_sci", "{\"x\": 1e5}")
    expect_reject_json("NC05_json_nan", "{\"x\": NaN}")
    expect_reject_json("NC06_lone_surrogate", "{\"x\": \"\\uD800\"}")

    expect_reject_dict("NC07_non_ascii_digit", c -> (c["conversion"]["claimed_mu_ub"] = "\u066123"))
    expect_reject_dict("NC08_raw_int_str_field", c -> (c["conversion"]["D"] = BigInt(39550000000)))
    expect_reject_dict("NC09_bigint_overflow", c -> (c["conversion"]["D"] = string(BigInt(1) << 520)))
    expect_reject_dict("NC10_lattice_pin_tamper", c -> (c["lattice_r2_rcut8"][1] = BigInt(2)))
    expect_reject_dict("NC11_regime_gap", c -> (c["regimes"][2]["d_lo"] = "4000002"))
    expect_reject_dict("NC12_regime_t_hi_short", c -> (c["regimes"][3]["t_hi"] = BigInt(198871)))
    expect_reject_dict("NC13_slope_too_tight", c -> (c["regimes"][3]["slope_factor"] = BigInt(12400)))
    expect_reject_dict("NC14_contraction_fail", c -> (c["regimes"][3]["l10"] = BigInt(15)))
    expect_reject_dict("NC15_bad_K_budget", c -> (c["conversion"]["K"] = string(parse(BigInt, c["conversion"]["K"]) - BigInt(1))))
    expect_reject_dict("NC16_bad_diaz_m", c -> (c["conversion"]["m"] = string(parse(BigInt, c["conversion"]["m"]) - BigInt(1))))
    expect_reject_dict("NC17_live_sota_equal", c -> (c["conversion"]["claimed_mu_ub"] = string(LIVE_SOTA)))
    return 17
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
        cert_path = joinpath(@__DIR__, "c7b_ub_cert.json")
    elseif length(paths) == 1
        cert_path = paths[1]
    else
        println("REJECTED: Usage: verify_c7b_ub_engine2.jl [--skip-nc] [cert.json]")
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

    println("CONSTANT=C_7b_UB")
    println("CERT_SHA256=", cert_sha)
    println("LATTICE_PIN_SHA256=", PIN_Z2_RCUT8_SHA256)
    println("D=", res.D)
    println("K=", res.K)
    println("U=", res.U)
    println("M=", res.m)
    for (r_id, d_lo, d_hi, con_lo, sep_lo) in res.regimes
        println(
            "REGIME_", r_id, "=[", d_lo, ",", d_hi, "] CON_LO=",
            fiv_to_dec_floor(con_lo, 6), " SEP_LO=", fiv_to_dec_floor(sep_lo, 6)
        )
    end
    println("CLAIMED_UB=", res.claimed_J)
    println("LIVE_SOTA=", LIVE_SOTA)
    println("REDUCTION=", res.margin_vs_sota)
    println("BUILTIN_NCS_REJECTED=", nc_count, "/17")
    println("VERIFIED: C_7b_UB PASS")
    return 0
end

exit(main(ARGS))
