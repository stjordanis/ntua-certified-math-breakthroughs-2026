#!/usr/bin/env julia
# Independent zero-float verifier (Engine 2: pure Base Julia, 0 using/import) for WR #75 (C_1d LB).
# Certifies C_1d >= 1000000000093 / 750000000000 = 4/3 + 1.240e-10 (+14.81% above
# [Kir2026b] SOTA 1000000000081 / 750000000000 = 4/3 + 1.080e-10, MIT), conditional on
# [Tom2026] Proposition 6.12 (Apache-2.0 v13 GitHub / CC-BY-4.0 Zenodo doi:10.5281/zenodo.23715661).
# Zero floats, zero BigFloat, zero setrounding, zero @assert, zero using/import.

const MAX_JSON_DEPTH = 64
const MAX_INT_DIGITS = 2000
const MAX_RAT_LEN = 4096

const PINNED_TOMAR_UPSTREAM_SHA256 = "9f46ece8e416624e22b89214557aeb4631dd6add24a8731322ac329ba1105ca7"
const PINNED_PART_000_SHA256 = "fcab49afcbbfce900a814dd97828755bf3546645740d0d251f37f5171f79e30b"
const PINNED_HEADER_LF_SHA256 = "731167e8c8e8236e8fd611fb93341dce31c44076e3c89527c69e9c47940c6987"
const PINNED_KIR2026B_SOTA = Rational{BigInt}(BigInt(1000000000081), BigInt(750000000000))

const S_BITS = 64
const S = BigInt(1) << S_BITS
const T_R = BigInt(1000000)
const T_R2 = T_R * T_R
const T_R3 = T_R2 * T_R

struct VerificationError <: Exception
    msg::String
end

fail(msg::String) = throw(VerificationError(msg))

# ---------------------------------------------------------------------------
# Pure-Base FIPS 180-4 SHA-256 (NIST self-tested)
# ---------------------------------------------------------------------------
const SHA256_K = UInt32[
    0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
    0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
    0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
    0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
    0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
    0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
    0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
    0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2
]

mutable struct Sha256Ctx
    h::Vector{UInt32}
    buf::Vector{UInt8}
    buflen::Int
    total_bits::UInt64
end

Sha256Ctx() = Sha256Ctx(
    UInt32[0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a,
           0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19],
    zeros(UInt8, 64), 0, UInt64(0)
)

@inline rotr32(x::UInt32, n::Int) = (x >>> n) | (x << (32 - n))

function sha256_compress!(ctx::Sha256Ctx, block::Vector{UInt8}, offset::Int)
    w = Vector{UInt32}(undef, 64)
    for t in 1:16
        idx = offset + 4 * (t - 1)
        w[t] = (UInt32(block[idx + 1]) << 24) | (UInt32(block[idx + 2]) << 16) |
               (UInt32(block[idx + 3]) << 8)  |  UInt32(block[idx + 4])
    end
    for t in 17:64
        s0 = xor(rotr32(w[t - 15], 7), rotr32(w[t - 15], 18), w[t - 15] >>> 3)
        s1 = xor(rotr32(w[t - 2], 17), rotr32(w[t - 2], 19), w[t - 2] >>> 10)
        w[t] = w[t - 16] + s0 + w[t - 7] + s1
    end
    a, b, c, d, e, f, g, h = ctx.h[1], ctx.h[2], ctx.h[3], ctx.h[4], ctx.h[5], ctx.h[6], ctx.h[7], ctx.h[8]
    for t in 1:64
        S1 = xor(rotr32(e, 6), rotr32(e, 11), rotr32(e, 25))
        ch = xor(e & f, (~e) & g)
        temp1 = h + S1 + ch + SHA256_K[t] + w[t]
        S0 = xor(rotr32(a, 2), rotr32(a, 13), rotr32(a, 22))
        maj = xor(a & b, a & c, b & c)
        temp2 = S0 + maj
        h = g; g = f; f = e; e = d + temp1
        d = c; c = b; b = a; a = temp1 + temp2
    end
    ctx.h[1] += a; ctx.h[2] += b; ctx.h[3] += c; ctx.h[4] += d
    ctx.h[5] += e; ctx.h[6] += f; ctx.h[7] += g; ctx.h[8] += h
end

function sha256_update!(ctx::Sha256Ctx, data::Vector{UInt8})
    n = length(data)
    ctx.total_bits += UInt64(n) * UInt64(8)
    pos = 1
    if ctx.buflen > 0
        need = 64 - ctx.buflen
        take = n < need ? n : need
        for k in 1:take; ctx.buf[ctx.buflen + k] = data[pos + k - 1]; end
        ctx.buflen += take; pos += take
        if ctx.buflen == 64; sha256_compress!(ctx, ctx.buf, 0); ctx.buflen = 0; end
    end
    while pos + 63 <= n; sha256_compress!(ctx, data, pos - 1); pos += 64; end
    while pos <= n; ctx.buflen += 1; ctx.buf[ctx.buflen] = data[pos]; pos += 1; end
end

function sha256_hex(data::Vector{UInt8})::String
    ctx = Sha256Ctx(); sha256_update!(ctx, data)
    bitlen = ctx.total_bits
    ctx.buflen += 1; ctx.buf[ctx.buflen] = 0x80
    if ctx.buflen > 56
        while ctx.buflen < 64; ctx.buflen += 1; ctx.buf[ctx.buflen] = 0x00; end
        sha256_compress!(ctx, ctx.buf, 0); ctx.buflen = 0
    end
    while ctx.buflen < 56; ctx.buflen += 1; ctx.buf[ctx.buflen] = 0x00; end
    for k in 1:8
        ctx.buf[56 + k] = UInt8((bitlen >>> (64 - 8 * k)) & UInt64(0xff))
    end
    sha256_compress!(ctx, ctx.buf, 0)
    hexchars = "0123456789abcdef"
    out = Vector{UInt8}(undef, 64); idx = 1
    for word in ctx.h
        for s in 28:-4:0
            out[idx] = codeunit(hexchars, Int((word >>> s) & UInt32(0x0f)) + 1)
            idx += 1
        end
    end
    return String(out)
end

sha256_str(s::String)::String = sha256_hex(Vector{UInt8}(codeunits(s)))

function sha256_self_test()
    if sha256_str("") != "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
        fail("SHA-256 NIST vector 1 failed")
    end
    if sha256_str("abc") != "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
        fail("SHA-256 NIST vector 2 failed")
    end
    if sha256_str("abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq") !=
       "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1"
        fail("SHA-256 NIST vector 3 failed")
    end
end

# ---------------------------------------------------------------------------
# Strict Zero-Float RFC-8259 JSON Parser
# ---------------------------------------------------------------------------
mutable struct StrictJsonParser
    bytes::Vector{UInt8}
    n::Int
    i::Int
end

function skip_ws!(p::StrictJsonParser)
    while p.i <= p.n
        b = p.bytes[p.i]
        if b == 0x20 || b == 0x09 || b == 0x0d || b == 0x0a; p.i += 1; else break; end
    end
end

function parse_hex4!(p::StrictJsonParser)::UInt32
    if p.i + 3 > p.n; fail("JSON truncated unicode escape"); end
    val = UInt32(0)
    for k in 0:3
        b = p.bytes[p.i + k]
        if 0x30 <= b <= 0x39; d = UInt32(b - 0x30)
        elseif 0x61 <= b <= 0x66; d = UInt32(b - 0x57)
        elseif 0x41 <= b <= 0x46; d = UInt32(b - 0x37)
        else fail("JSON invalid hex digit")
        end
        val = (val << 4) | d
    end
    p.i += 4
    return val
end

function push_utf8_cp!(out::Vector{UInt8}, cp::UInt32)
    if cp <= 0x7f; push!(out, UInt8(cp))
    elseif cp <= 0x7ff
        push!(out, UInt8(0xc0 | (cp >>> 6))); push!(out, UInt8(0x80 | (cp & 0x3f)))
    elseif cp <= 0xffff
        push!(out, UInt8(0xe0 | (cp >>> 12))); push!(out, UInt8(0x80 | ((cp >>> 6) & 0x3f))); push!(out, UInt8(0x80 | (cp & 0x3f)))
    elseif cp <= 0x10ffff
        push!(out, UInt8(0xf0 | (cp >>> 18))); push!(out, UInt8(0x80 | ((cp >>> 12) & 0x3f)))
        push!(out, UInt8(0x80 | ((cp >>> 6) & 0x3f))); push!(out, UInt8(0x80 | (cp & 0x3f)))
    else fail("JSON invalid unicode codepoint")
    end
end

function parse_string!(p::StrictJsonParser)::String
    if p.i > p.n || p.bytes[p.i] != 0x22; fail("JSON expected quote"); end
    p.i += 1; out = UInt8[]
    while p.i <= p.n
        b = p.bytes[p.i]; p.i += 1
        if b == 0x22
            s = String(out); if !isvalid(s); fail("JSON invalid UTF-8"); end; return s
        elseif b < 0x20; fail("JSON control character")
        elseif b == 0x5c
            if p.i > p.n; fail("JSON truncated escape"); end
            esc = p.bytes[p.i]; p.i += 1
            if esc == 0x22; push!(out, 0x22)
            elseif esc == 0x5c; push!(out, 0x5c)
            elseif esc == 0x2f; push!(out, 0x2f)
            elseif esc == 0x62; push!(out, 0x08)
            elseif esc == 0x66; push!(out, 0x0c)
            elseif esc == 0x6e; push!(out, 0x0a)
            elseif esc == 0x72; push!(out, 0x0d)
            elseif esc == 0x74; push!(out, 0x09)
            elseif esc == 0x75
                code = parse_hex4!(p)
                if 0xd800 <= code <= 0xdbff
                    if p.i + 1 > p.n || p.bytes[p.i] != 0x5c || p.bytes[p.i + 1] != 0x75
                        fail("JSON lone high surrogate")
                    end
                    p.i += 2; low = parse_hex4!(p)
                    if !(0xdc00 <= low <= 0xdfff); fail("JSON invalid low surrogate"); end
                    push_utf8_cp!(out, UInt32(0x10000) + ((code - UInt32(0xd800)) << 10) + (low - UInt32(0xdc00)))
                elseif 0xdc00 <= code <= 0xdfff; fail("JSON lone low surrogate")
                else push_utf8_cp!(out, code)
                end
            else fail("JSON invalid escape")
            end
        else push!(out, b)
        end
    end
    fail("JSON unterminated string")
end

function parse_integer!(p::StrictJsonParser)::BigInt
    start = p.i
    if p.bytes[p.i] == 0x2d
        p.i += 1; if p.i > p.n; fail("JSON trailing minus"); end
    end
    if p.bytes[p.i] == 0x30
        p.i += 1
        if p.i <= p.n && (0x30 <= p.bytes[p.i] <= 0x39); fail("JSON leading zero"); end
    elseif 0x31 <= p.bytes[p.i] <= 0x39
        while p.i <= p.n && (0x30 <= p.bytes[p.i] <= 0x39); p.i += 1; end
    else fail("JSON invalid integer")
    end
    if p.i <= p.n
        nxt = p.bytes[p.i]
        if nxt == 0x2e || nxt == 0x65 || nxt == 0x45
            fail("JSON floats and scientific notation are strictly forbidden")
        end
    end
    tok = String(p.bytes[start:(p.i - 1)])
    dig_len = (tok[1] == '-') ? (length(tok) - 1) : length(tok)
    if dig_len > MAX_INT_DIGITS; fail("JSON integer exceeds digit cap"); end
    return parse(BigInt, tok)
end

function parse_array!(p::StrictJsonParser, depth::Int)::Vector{Any}
    p.i += 1; skip_ws!(p); arr = Any[]
    if p.i <= p.n && p.bytes[p.i] == 0x5d; p.i += 1; return arr; end
    while true
        push!(arr, parse_value!(p, depth)); skip_ws!(p)
        if p.i > p.n; fail("JSON unterminated array"); end
        b = p.bytes[p.i]
        if b == 0x5d; p.i += 1; return arr
        elseif b == 0x2c; p.i += 1
        else fail("JSON expected ',' or ']'")
        end
    end
end

function parse_object!(p::StrictJsonParser, depth::Int)::Dict{String, Any}
    p.i += 1; skip_ws!(p); obj = Dict{String, Any}()
    if p.i <= p.n && p.bytes[p.i] == 0x7d; p.i += 1; return obj; end
    while true
        skip_ws!(p)
        if p.i > p.n || p.bytes[p.i] != 0x22; fail("JSON expected object key"); end
        key = parse_string!(p)
        if haskey(obj, key); fail("JSON duplicate key: " * key); end
        skip_ws!(p)
        if p.i > p.n || p.bytes[p.i] != 0x3a; fail("JSON expected ':'"); end
        p.i += 1
        obj[key] = parse_value!(p, depth); skip_ws!(p)
        if p.i > p.n; fail("JSON unterminated object"); end
        b = p.bytes[p.i]
        if b == 0x7d; p.i += 1; return obj
        elseif b == 0x2c; p.i += 1
        else fail("JSON expected ',' or '}'")
        end
    end
end

function parse_value!(p::StrictJsonParser, depth::Int)
    if depth > MAX_JSON_DEPTH; fail("JSON nesting depth exceeded"); end
    skip_ws!(p)
    if p.i > p.n; fail("JSON unexpected EOF"); end
    b = p.bytes[p.i]
    if b == 0x7b; return parse_object!(p, depth + 1)
    elseif b == 0x5b; return parse_array!(p, depth + 1)
    elseif b == 0x22; return parse_string!(p)
    elseif b == 0x74
        if p.i + 3 <= p.n && p.bytes[p.i:(p.i + 3)] == UInt8['t', 'r', 'u', 'e']; p.i += 4; return true; end
        fail("JSON invalid literal")
    elseif b == 0x66
        if p.i + 4 <= p.n && p.bytes[p.i:(p.i + 4)] == UInt8['f', 'a', 'l', 's', 'e']; p.i += 5; return false; end
        fail("JSON invalid literal")
    elseif b == 0x6e
        if p.i + 3 <= p.n && p.bytes[p.i:(p.i + 3)] == UInt8['n', 'u', 'l', 'l']; p.i += 4; return nothing; end
        fail("JSON invalid literal")
    elseif b == 0x2d || (0x30 <= b <= 0x39); return parse_integer!(p)
    else fail("JSON unexpected byte")
    end
end

function strict_json_loads(bytes::Vector{UInt8})
    if !isvalid(String(copy(bytes))); fail("JSON invalid UTF-8 input"); end
    p = StrictJsonParser(bytes, length(bytes), 1)
    val = parse_value!(p, 0)
    skip_ws!(p)
    if p.i <= p.n; fail("JSON trailing tokens"); end
    return val
end

strict_json_loads_str(s::String) = strict_json_loads(Vector{UInt8}(codeunits(s)))

function canonical_json_str(val)::String
    if val isa Bool; return val ? "true" : "false"
    elseif val === nothing; return "null"
    elseif val isa Integer; return string(val)
    elseif val isa String
        io = IOBuffer(); write(io, '"')
        for ch in val
            cp = UInt32(ch)
            if ch == '"'; write(io, "\\\"")
            elseif ch == '\\'; write(io, "\\\\")
            elseif ch == '\b'; write(io, "\\b")
            elseif ch == '\f'; write(io, "\\f")
            elseif ch == '\n'; write(io, "\\n")
            elseif ch == '\r'; write(io, "\\r")
            elseif ch == '\t'; write(io, "\\t")
            elseif cp < 0x20
                hex = "0123456789abcdef"
                write(io, "\\u00")
                write(io, hex[Int((cp >>> 4) & UInt32(0x0f)) + 1])
                write(io, hex[Int(cp & UInt32(0x0f)) + 1])
            else write(io, ch)
            end
        end
        write(io, '"'); return String(take!(io))
    elseif val isa Vector
        return "[" * join([canonical_json_str(x) for x in val], ",") * "]"
    elseif val isa Dict
        ks = sort!(collect(keys(val)))
        return "{" * join([canonical_json_str(k) * ":" * canonical_json_str(val[k]) for k in ks], ",") * "}"
    else fail("canonical_json_str unsupported type")
    end
end

# ---------------------------------------------------------------------------
# Strict Type & Rational Parsers (ASCII-only digits, bounded ints)
# ---------------------------------------------------------------------------
function require_dict(v, name::String)::Dict{String, Any}
    if !(v isa Dict{String, Any}); fail("$name must be object"); end
    return v
end

function require_list(v, name::String)::Vector{Any}
    if !(v isa Vector{Any}); fail("$name must be array"); end
    return v
end

function require_str(v, name::String)::String
    if !(v isa String); fail("$name must be string"); end
    return v
end

function require_bool(v, name::String)::Bool
    if !(v isa Bool); fail("$name must be bool"); end
    return v
end

function parse_bounded_int(v, lo::Int, hi::Int, name::String)::Int
    if !(v isa BigInt); fail("$name must be exact integer"); end
    if v < BigInt(lo) || v > BigInt(hi); fail("$name out of bounds [$lo, $hi]"); end
    return Int(v)
end

function parse_ascii_uint(s::String, name::String)::BigInt
    cu = codeunits(s)
    if isempty(cu) || length(cu) > MAX_INT_DIGITS; fail("$name invalid uint length"); end
    for b in cu
        if !(0x30 <= b <= 0x39); fail("$name must contain ASCII digits only"); end
    end
    return parse(BigInt, s)
end

function parse_rat(v, name::String)::Rational{BigInt}
    s = require_str(v, name)
    if isempty(s) || ncodeunits(s) > MAX_RAT_LEN; fail("$name invalid rational string"); end
    cu = codeunits(s)
    neg = (cu[1] == 0x2d)
    body = neg ? String(cu[2:end]) : s
    if isempty(body); fail("$name empty rational body"); end
    if occursin('/', body)
        parts = split(body, '/')
        if length(parts) != 2; fail("$name malformed fraction"); end
        num = parse_ascii_uint(String(parts[1]), name * ".num")
        den = parse_ascii_uint(String(parts[2]), name * ".den")
        if den <= 0; fail("$name non-positive denominator"); end
        return Rational{BigInt}(neg ? -num : num, den)
    end
    if occursin('.', body)
        parts = split(body, '.')
        if length(parts) != 2; fail("$name malformed decimal string"); end
        ip = parse_ascii_uint(String(parts[1]), name * ".int")
        fps = String(parts[2])
        fp = parse_ascii_uint(fps, name * ".frac")
        scale = BigInt(10) ^ length(codeunits(fps))
        num = ip * scale + fp
        return Rational{BigInt}(neg ? -num : num, scale)
    end
    num = parse_ascii_uint(body, name * ".int")
    return Rational{BigInt}(neg ? -num : num, BigInt(1))
end

function format_decimal_trunc(q::Rational{BigInt}, digits::Int)::String
    sign = q < 0 ? "-" : ""
    aq = q < 0 ? -q : q
    scale = BigInt(10) ^ digits
    scaled = fld(numerator(aq) * scale, denominator(aq))
    ip = fld(scaled, scale)
    fp = scaled - ip * scale
    fps = string(fp)
    pad = repeat("0", digits - length(fps))
    return sign * string(ip) * "." * pad * fps
end

# ---------------------------------------------------------------------------
# Exact Integer & Outward-Rounded Binary Fixed-Point Arithmetic (Scale S=2^64)
# ---------------------------------------------------------------------------
@inline function floor_div(a::BigInt, b::BigInt)::BigInt
    if b <= 0; fail("floor_div requires positive denominator"); end
    return fld(a, b)
end

@inline function ceil_div(a::BigInt, b::BigInt)::BigInt
    if b <= 0; fail("ceil_div requires positive denominator"); end
    return fld(a + b - 1, b)
end

function isqrt_ceil(n::BigInt)::BigInt
    if n < 0; fail("isqrt_ceil negative input"); end
    r = isqrt(n)
    if r * r > n || (r + 1) * (r + 1) <= n; fail("isqrt verification failed"); end
    return (r * r == n) ? r : (r + 1)
end

function compute_pi_iv()::Tuple{BigInt, BigInt}
    G_SHIFT = 32
    G = BigInt(1) << (S_BITS + G_SHIFT)
    function atan_inv_iv(q::Int, pairs::Int)::Tuple{BigInt, BigInt}
        bq = BigInt(q)
        q2 = bq * bq
        qpow = bq
        lo = BigInt(0)
        hi = BigInt(0)
        for k in 0:(2 * pairs - 1)
            d = BigInt(2 * k + 1) * qpow
            t_lo = floor_div(G, d)
            t_hi = ceil_div(G, d)
            if (k & 1) == 0
                lo += t_lo; hi += t_hi
            else
                lo -= t_hi; hi -= t_lo
            end
            qpow *= q2
        end
        d_next = BigInt(4 * pairs + 1) * qpow
        hi += ceil_div(G, d_next)
        return (lo, hi)
    end
    a5_lo, a5_hi = atan_inv_iv(5, 24)
    a239_lo, a239_hi = atan_inv_iv(239, 9)
    pi_lo_g = BigInt(16) * a5_lo - BigInt(4) * a239_hi
    pi_hi_g = BigInt(16) * a5_hi - BigInt(4) * a239_lo
    pi_lo = pi_lo_g >> G_SHIFT
    pi_hi = (pi_hi_g + (BigInt(1) << G_SHIFT) - 1) >> G_SHIFT
    if !(BigInt(3) * S < pi_lo && pi_lo < pi_hi && pi_hi < BigInt(4) * S && pi_hi - pi_lo <= BigInt(2))
        fail("Machin pi enclosure self-test failed")
    end
    return (pi_lo, pi_hi)
end

const PI_IV = compute_pi_iv()
const PI_LO = PI_IV[1]
const PI_HI = PI_IV[2]

function rat_to_iv(q::Rational{BigInt})::Tuple{BigInt, BigInt}
    num = numerator(q) * S
    den = denominator(q)
    return (floor_div(num, den), ceil_div(num, den))
end

@inline iv_add(a::Tuple{BigInt, BigInt}, b::Tuple{BigInt, BigInt}) = (a[1] + b[1], a[2] + b[2])
@inline iv_sub(a::Tuple{BigInt, BigInt}, b::Tuple{BigInt, BigInt}) = (a[1] - b[2], a[2] - b[1])

function iv_mul(a::Tuple{BigInt, BigInt}, b::Tuple{BigInt, BigInt})::Tuple{BigInt, BigInt}
    p1 = a[1] * b[1]; p2 = a[1] * b[2]; p3 = a[2] * b[1]; p4 = a[2] * b[2]
    lo = min(p1, p2, p3, p4)
    hi = max(p1, p2, p3, p4)
    return (floor_div(lo, S), ceil_div(hi, S))
end

@inline function iv_mul_int(a::Tuple{BigInt, BigInt}, k::Int)::Tuple{BigInt, BigInt}
    bk = BigInt(k)
    return k >= 0 ? (a[1] * bk, a[2] * bk) : (a[2] * bk, a[1] * bk)
end

function iv_div_pos(a::Tuple{BigInt, BigInt}, b::Tuple{BigInt, BigInt})::Tuple{BigInt, BigInt}
    if b[1] <= 0; fail("iv_div_pos non-positive divisor interval"); end
    lo_num = a[1] * S
    hi_num = a[2] * S
    lo = a[1] >= 0 ? floor_div(lo_num, b[2]) : floor_div(lo_num, b[1])
    hi = a[2] >= 0 ? ceil_div(hi_num, b[1]) : ceil_div(hi_num, b[2])
    return (lo, hi)
end

function exp_pos_pt_iv(x::BigInt)::Tuple{BigInt, BigInt}
    if x < 0 || x > BigInt(32) * S; fail("exp_pos_pt_iv argument out of bounds"); end
    u_lo = x >> 6
    u_hi = (x + BigInt(63)) >> 6
    if u_hi > S; fail("exp_pos_pt_iv reduced arg > 1"); end
    sum_lo = S; sum_hi = S; term_lo = S; term_hi = S
    for k in 1:24
        ks = BigInt(k) * S
        term_lo = floor_div(term_lo * u_lo, ks)
        term_hi = ceil_div(term_hi * u_hi, ks)
        sum_lo += term_lo
        sum_hi += term_hi
    end
    t25_hi = ceil_div(term_hi * u_hi, BigInt(25) * S)
    sum_hi += BigInt(2) * t25_hi + BigInt(1)
    lo = sum_lo; hi = sum_hi
    for _ in 1:6
        lo = floor_div(lo * lo, S)
        hi = ceil_div(hi * hi, S)
    end
    return (lo, hi)
end

function exp_pt_iv(x::BigInt)::Tuple{BigInt, BigInt}
    if x >= 0; return exp_pos_pt_iv(x); end
    pos_lo, pos_hi = exp_pos_pt_iv(-x)
    s2 = S * S
    return (floor_div(s2, pos_hi), ceil_div(s2, pos_lo))
end

function exp_iv(x_iv::Tuple{BigInt, BigInt})::Tuple{BigInt, BigInt}
    lo, _ = exp_pt_iv(x_iv[1])
    _, hi = exp_pt_iv(x_iv[2])
    return (lo, hi)
end

function cos_sin_pt_iv(x::BigInt)::Tuple{Tuple{BigInt, BigInt}, Tuple{BigInt, BigInt}}
    neg = x < 0
    a = neg ? -x : x
    if a > BigInt(32) * S; fail("cos_sin_pt_iv argument out of bounds"); end
    u_lo = a >> 5
    u_hi = (a + BigInt(31)) >> 5
    if u_hi > S; fail("cos_sin_pt_iv reduced arg > 1"); end
    c_lo = S; c_hi = S; s_lo = BigInt(0); s_hi = BigInt(0)
    p_lo = S; p_hi = S
    for m in 1:25
        ms = BigInt(m) * S
        p_lo = floor_div(p_lo * u_lo, ms)
        p_hi = ceil_div(p_hi * u_hi, ms)
        if (m & 1) == 1
            k = (m - 1) >> 1
            if (k & 1) == 0; s_lo += p_lo; s_hi += p_hi
            else s_lo -= p_hi; s_hi -= p_lo
            end
        else
            k = m >> 1
            if (k & 1) == 0; c_lo += p_lo; c_hi += p_hi
            else c_lo -= p_hi; c_hi -= p_lo
            end
        end
    end
    p26_hi = ceil_div(p_hi * u_hi, BigInt(26) * S)
    p27_hi = ceil_div(p26_hi * u_hi, BigInt(27) * S)
    c_lo -= p26_hi + BigInt(1)
    s_lo -= p27_hi + BigInt(1)
    c_iv = (max(-S, c_lo), min(S, c_hi))
    s_iv = (max(-S, s_lo), min(S, s_hi))
    for _ in 1:5
        c2 = iv_mul(c_iv, c_iv)
        s2 = iv_mul(s_iv, s_iv)
        cs = iv_mul(c_iv, s_iv)
        nc = iv_sub(c2, s2)
        ns = (BigInt(2) * cs[1], BigInt(2) * cs[2])
        c_iv = (max(-S, nc[1]), min(S, nc[2]))
        s_iv = (max(-S, ns[1]), min(S, ns[2]))
    end
    if neg; s_iv = (-s_iv[2], -s_iv[1]); end
    return (c_iv, s_iv)
end

function cos_sin_iv(x_iv::Tuple{BigInt, BigInt})::Tuple{Tuple{BigInt, BigInt}, Tuple{BigInt, BigInt}}
    mid = (x_iv[1] + x_iv[2]) >> 1
    rad = (x_iv[2] - x_iv[1] + BigInt(1)) >> 1
    c_iv, s_iv = cos_sin_pt_iv(mid)
    c_out = (max(-S, c_iv[1] - rad), min(S, c_iv[2] + rad))
    s_out = (max(-S, s_iv[1] - rad), min(S, s_iv[2] + rad))
    return (c_out, s_out)
end

function eval_sinc_complex_iv(x_iv::Tuple{BigInt, BigInt}, y_iv::Tuple{BigInt, BigInt})
    px = iv_mul(PI_IV, x_iv)
    py = iv_mul(PI_IV, y_iv)
    c_px, s_px = cos_sin_iv(px)
    ep = exp_iv(py)
    em = exp_iv((-py[2], -py[1]))
    cosh_py = (floor_div(ep[1] + em[1], BigInt(2)), ceil_div(ep[2] + em[2], BigInt(2)))
    sinh_py = (floor_div(ep[1] - em[2], BigInt(2)), ceil_div(ep[2] - em[1], BigInt(2)))
    num_re = iv_mul(s_px, cosh_py)
    num_im = iv_mul(c_px, sinh_py)
    tot_re = iv_add(iv_mul(num_re, px), iv_mul(num_im, py))
    tot_im = iv_sub(iv_mul(num_im, px), iv_mul(num_re, py))
    denom = iv_add(iv_mul(px, px), iv_mul(py, py))
    return (iv_div_pos(tot_re, denom), iv_div_pos(tot_im, denom))
end

function angle_turn_iv(num::Int, den::Int)::Tuple{BigInt, BigInt}
    bn = BigInt(num); bd = BigInt(den)
    return (floor_div(BigInt(2) * PI_LO * bn, bd), ceil_div(BigInt(2) * PI_HI * bn, bd))
end

function check_ellipse_coverage(cx_q::Rational{BigInt}, cy_q::Rational{BigInt},
                                rx_q::Rational{BigInt}, ry_q::Rational{BigInt},
                                boxes::Vector{NTuple{4, Int}}, box_scale::Int, label::String)
    if rx_q <= 0 || ry_q <= 0; fail("$label: non-positive ellipse radii"); end
    N = length(boxes)
    if N <= 0 || (N % 4) != 0; fail("$label: box count must be positive multiple of 4"); end
    cx_iv = rat_to_iv(cx_q); cy_iv = rat_to_iv(cy_q)
    rx_iv = rat_to_iv(rx_q); ry_iv = rat_to_iv(ry_q)
    xs = Vector{Tuple{BigInt, BigInt}}(undef, N + 1)
    ys = Vector{Tuple{BigInt, BigInt}}(undef, N + 1)
    for k in 0:N
        c_iv, s_iv = cos_sin_iv(angle_turn_iv(k, N))
        xs[k + 1] = iv_add(cx_iv, iv_mul(rx_iv, c_iv))
        ys[k + 1] = iv_add(cy_iv, iv_mul(ry_iv, s_iv))
    end
    bscale = BigInt(box_scale)
    for k in 1:N
        x, X, y, Y = boxes[k]
        if x <= 0 || x > X || y > Y; fail("$label[$k]: invalid box coordinates"); end
        x_lo_req = min(xs[k][1], xs[k + 1][1])
        x_hi_req = max(xs[k][2], xs[k + 1][2])
        y_lo_req = min(ys[k][1], ys[k + 1][1])
        y_hi_req = max(ys[k][2], ys[k + 1][2])
        if BigInt(x) * S > x_lo_req * bscale; fail("$label[$k]: x lower bound misses ellipse arc"); end
        if x_hi_req * bscale > BigInt(X) * S; fail("$label[$k]: X upper bound misses ellipse arc"); end
        if BigInt(y) * S > y_lo_req * bscale; fail("$label[$k]: y lower bound misses ellipse arc"); end
        if y_hi_req * bscale > BigInt(Y) * S; fail("$label[$k]: Y upper bound misses ellipse arc"); end
    end
end

function compute_ratio_int(box_s::NTuple{4, Int}, box_o::NTuple{4, Int})::BigInt
    a = BigInt(box_s[1]); b = BigInt(box_s[2]); c = BigInt(box_s[3]); e = BigInt(box_s[4])
    x = BigInt(box_o[1]); X = BigInt(box_o[2]); y = BigInt(box_o[3]); Y = BigInt(box_o[4])
    ymin_s = max(BigInt(0), c, -e)
    s_min = a * a + ymin_s * ymin_s
    if s_min <= 0; fail("compute_ratio_int non-positive s_min"); end
    dy = max(abs(Y - c), abs(y - e))
    h = dy * dy
    dx = max(abs(X - a), abs(b - x))
    rad = (dx * dx + h) * ((X + b) * (X + b) + h)
    root = isqrt_ceil(T_R2 * rad)
    return ceil_div(root, s_min)
end

function compute_band_c5_C(gp_num::BigInt, gc_num::BigInt, den2::BigInt,
                           Xp::BigInt, Xc::BigInt, gyp_num::BigInt, gyc_num::BigInt, den::BigInt,
                           h_num::BigInt, h_den::BigInt, K::Int, q_cheb::Int)::Tuple{BigInt, BigInt, BigInt}
    if BigInt(2) * h_num * Xp >= h_den * den
        fail("Dual attainment condition 2*h*X_p < 1 violated")
    end
    rho_arg_hi = ceil_div(BigInt(4) * PI_HI * (gyp_num + gyc_num) * h_num, den * h_den)
    _, rho_hi = exp_pos_pt_iv(rho_arg_hi)
    theta_hi = ceil_div(BigInt(2) * PI_HI * (Xp + Xc) * h_num, den * h_den)
    half_pi_lo = floor_div(PI_LO, BigInt(2))
    if theta_hi < half_pi_lo
        c_iv, _ = cos_sin_pt_iv(theta_hi)
        cc_lo = max(BigInt(0), c_iv[1])
    else
        cc_lo = BigInt(0)
    end
    pi2_hi = ceil_div(PI_HI * PI_HI, S)
    vv_hi = ceil_div(BigInt(8) * pi2_hi * (Xp * Xp + Xc * Xc) * h_num * h_num, den2 * h_den * h_den)
    rv_hi = ceil_div(rho_hi * vv_hi, S)
    a4_lo = S - ceil_div(rv_hi, BigInt(30))
    a5_lo = S - ceil_div(BigInt(5) * rv_hi, BigInt(192))
    if !(a4_lo > 0 || cc_lo > 0); fail("Order-4 exponential determinant positivity failed"); end
    c5_lo = a5_lo > cc_lo ? a5_lo : cc_lo
    if c5_lo <= 0; fail("Order-5 exponential determinant positivity failed"); end
    twopi_lo = BigInt(2) * PI_LO
    tp2_lo = floor_div(twopi_lo * twopi_lo, S)
    tp4_lo = floor_div(tp2_lo * tp2_lo, S)
    C_num = tp4_lo * gp_num * gc_num * c5_lo
    C_den = S * den2 * den2 * BigInt(24) * rho_hi * BigInt(q_cheb) * (BigInt(K) ^ 4)
    return (c5_lo, C_num, C_den)
end

const I128_CAP_R = BigInt(10) ^ 12
const I128_CAP_U = BigInt(10) ^ 24
const I128_CAP_PROD = BigInt(10) ^ 36

function to_bounded_i128(v::BigInt, lo::BigInt, hi::BigInt)::Int128
    if v < lo || v > hi; fail("Int128 bound exceeded"); end
    return Int128(v)
end

function verify_pair_witness(code::Int, p_idx::Int, c_idx::Int,
                             pbox::NTuple{4, Int}, cbox::NTuple{4, Int}, den::BigInt, den2::BigInt,
                             gp_num::BigInt, gyp_num::BigInt, gc_num::BigInt, gyc_num::BigInt,
                             delta_num::BigInt, delta_den::BigInt, eps_den::BigInt,
                             a_trim_q::Rational{BigInt}, Ma_q::Rational{BigInt}, q_cheb::Int,
                             U_tile_half::Vector{BigInt}, U_tile_trim::Vector{BigInt}, V_tile_c::Vector{BigInt},
                             tile_ranges::Vector{Tuple{Int, Int}},
                             Rp_row::Vector{BigInt}, Rc_row::Vector{BigInt},
                             E_half::Vector{BigInt}, E_trim::Vector{BigInt},
                             fast_i128::Bool,
                             U_tile_half_i::Vector{Int128}, U_tile_trim_i::Vector{Int128}, V_tile_c_i::Vector{Int128},
                             Rp_row_i::Vector{Int128}, Rc_row_i::Vector{Int128},
                             E_half_i::Vector{Int128}, E_trim_i::Vector{Int128})::Int
    Xp = BigInt(pbox[2])
    Xc = BigInt(cbox[2])
    if code > 0
        K = code
        if K < 1 || K > 200; fail("Mode 1 K out of bounds"); end
        c5_lo, C_num, C_den = compute_band_c5_C(
            gp_num, gc_num, den2, Xp, Xc, gyp_num, gyc_num, den,
            BigInt(1), BigInt(K), K, q_cheb
        )
        if C_num * delta_den <= delta_num * BigInt(1024) * C_den
            fail("Mode 1 capacity check failed")
        end
        rhs = T_R3 * delta_den * c5_lo
        lhs_mult = delta_num * eps_den * S
        if rhs <= 0; fail("Mode 1 non-positive budget"); end
        B_req = floor_div(rhs - BigInt(1), lhs_mult)
        if fast_i128 && B_req >= BigInt(0) && B_req <= I128_CAP_PROD
            B_i = to_bounded_i128(B_req, BigInt(0), I128_CAP_PROD)
            for m in 1:length(tile_ranges)
                if U_tile_half_i[m] * V_tile_c_i[m] <= B_i; continue; end
                lo_o, hi_o = tile_ranges[m]
                for o in lo_o:hi_o
                    if (Rp_row_i[o] * E_half_i[o]) * Rc_row_i[o] > B_i
                        fail("Mode 1 error check failed")
                    end
                end
            end
        elseif fast_i128 && B_req > I128_CAP_PROD
            # Every product <= I128_CAP_PROD < B_req
        else
            for m in 1:length(tile_ranges)
                if U_tile_half[m] * V_tile_c[m] <= B_req; continue; end
                lo_o, hi_o = tile_ranges[m]
                for o in lo_o:hi_o
                    if Rp_row[o] * E_half[o] * Rc_row[o] > B_req
                        fail("Mode 1 error check failed")
                    end
                end
            end
        end
        return 1
    elseif code < 0
        K = -code
        if K < 1 || K > 200; fail("Mode 2 K out of bounds"); end
        h_q = (BigInt(2) * a_trim_q) // BigInt(K)
        c5_lo, C_num, C_den = compute_band_c5_C(
            gp_num, gc_num, den2, Xp, Xc, gyp_num, gyc_num, den,
            numerator(h_q), denominator(h_q), K, q_cheb
        )
        Ma5_num = numerator(Ma_q) ^ 5
        Ma5_den = denominator(Ma_q) ^ 5
        if C_num * Ma5_num * delta_den <= delta_num * C_den * Ma5_den
            fail("Mode 2 capacity check failed")
        end
        rhs = T_R3 * delta_den * c5_lo
        lhs_mult = delta_num * eps_den * S
        if rhs <= 0; fail("Mode 2 non-positive budget"); end
        B_req = floor_div(rhs - BigInt(1), lhs_mult)
        if fast_i128 && B_req >= BigInt(0) && B_req <= I128_CAP_PROD
            B_i = to_bounded_i128(B_req, BigInt(0), I128_CAP_PROD)
            for m in 1:length(tile_ranges)
                if U_tile_trim_i[m] * V_tile_c_i[m] <= B_i; continue; end
                lo_o, hi_o = tile_ranges[m]
                for o in lo_o:hi_o
                    if (Rp_row_i[o] * E_trim_i[o]) * Rc_row_i[o] > B_i
                        fail("Mode 2 error check failed")
                    end
                end
            end
        elseif fast_i128 && B_req > I128_CAP_PROD
            # Every product <= I128_CAP_PROD < B_req
        else
            for m in 1:length(tile_ranges)
                if U_tile_trim[m] * V_tile_c[m] <= B_req; continue; end
                lo_o, hi_o = tile_ranges[m]
                for o in lo_o:hi_o
                    if Rp_row[o] * E_trim[o] * Rc_row[o] > B_req
                        fail("Mode 2 error check failed")
                    end
                end
            end
        end
        return 2
    else
        fail("Zero pair witness code")
    end
end

function verify_typeE_arc(entry::Dict{String, Any}, t1_cx::Rational{BigInt}, t1_r::Rational{BigInt},
                          base_arcs::Int, beta_q::Rational{BigInt})::Int
    j = parse_bounded_int(get(entry, "j", nothing), 0, base_arcs - 1, "excl.j")
    n_sub = parse_bounded_int(get(entry, "n_sub", nothing), 1, 64, "excl.n_sub")
    n_t = parse_bounded_int(get(entry, "n_t", nothing), 8, 512, "excl.n_t")
    normals = require_list(get(entry, "normals", nothing), "excl.normals")
    thresholds = require_list(get(entry, "thresholds", nothing), "excl.thresholds")
    if length(normals) != n_sub || length(thresholds) != n_sub
        fail("Type-E normals/thresholds length mismatch")
    end

    cx_iv = rat_to_iv(t1_cx)
    r_iv = rat_to_iv(t1_r)
    r2_iv = rat_to_iv(t1_r * t1_r)
    cx2_r2_iv = rat_to_iv(t1_cx * t1_cx + t1_r * t1_r)
    two_cx_r_iv = rat_to_iv(BigInt(2) * t1_cx * t1_r)
    pi2_hi = ceil_div(PI_HI * PI_HI, S)

    tot_den = base_arcs * n_sub
    dth_hi = ceil_div(BigInt(2) * PI_HI, BigInt(tot_den))
    dth2_8_hi = ceil_div(ceil_div(dth_hi * dth_hi, S), BigInt(8))
    c_th_hi = ceil_div(pi2_hi * r2_iv[2], S) + ceil_div(PI_HI * r_iv[2], S)
    c_S_hi = ceil_div(pi2_hi * r2_iv[2], BigInt(3) * S) + ceil_div(PI_HI * r_iv[2], BigInt(2) * S)

    ep_z = Vector{Tuple{Tuple{BigInt, BigInt}, Tuple{BigInt, BigInt}}}(undef, n_sub + 1)
    ep_S = Vector{Tuple{Tuple{BigInt, BigInt}, Tuple{BigInt, BigInt}}}(undef, n_sub + 1)
    ep_cos_th = Vector{Tuple{BigInt, BigInt}}(undef, n_sub + 1)
    for k in 0:n_sub
        c_th, s_th = cos_sin_iv(angle_turn_iv(j * n_sub + k, tot_den))
        zx = iv_add(cx_iv, iv_mul(r_iv, c_th))
        zy = iv_mul(r_iv, s_th)
        if zx[1] <= 0; fail("Type-E non-positive Re(z)"); end
        Sx, Sy = eval_sinc_complex_iv(zx, zy)
        ep_z[k + 1] = (zx, zy)
        ep_S[k + 1] = (Sx, Sy)
        ep_cos_th[k + 1] = c_th
    end

    ep_K = Vector{Vector{Tuple{Tuple{BigInt, BigInt}, Tuple{BigInt, BigInt}}}}(undef, n_sub + 1)
    two_pi_iv = (BigInt(2) * PI_LO, BigInt(2) * PI_HI)
    t_den = BigInt(2 * n_t)
    for k in 1:(n_sub + 1)
        zx, zy = ep_z[k]
        two_pi_x = iv_mul(two_pi_iv, zx)
        two_pi_y = iv_mul(two_pi_iv, zy)
        k_row = Vector{Tuple{Tuple{BigInt, BigInt}, Tuple{BigInt, BigInt}}}(undef, n_t + 1)
        for m in 0:n_t
            t_num = BigInt(-n_t + 2 * m)
            if t_num >= 0
                ax = (floor_div(two_pi_x[1] * t_num, t_den), ceil_div(two_pi_x[2] * t_num, t_den))
                ay = (floor_div(two_pi_y[1] * t_num, t_den), ceil_div(two_pi_y[2] * t_num, t_den))
            else
                ax = (floor_div(two_pi_x[2] * t_num, t_den), ceil_div(two_pi_x[1] * t_num, t_den))
                ay = (floor_div(two_pi_y[2] * t_num, t_den), ceil_div(two_pi_y[1] * t_num, t_den))
            end
            e_iv = exp_iv(ay)
            c_iv, s_iv = cos_sin_iv(ax)
            k_row[m + 1] = (iv_mul(e_iv, c_iv), iv_mul(e_iv, s_iv))
        end
        ep_K[k] = k_row
    end

    beta_num = numerator(beta_q)
    beta_den = denominator(beta_q)
    two_nt = BigInt(2 * n_t)
    two_nt2_s = BigInt(2 * n_t * n_t) * S

    for s_idx in 1:n_sub
        nv = require_list(normals[s_idx], "excl.normal")
        if length(nv) != 2; fail("Type-E normal must have length 2"); end
        vx = parse_bounded_int(nv[1], -10000000, 10000000, "vx")
        vy = parse_bounded_int(nv[2], -10000000, 10000000, "vy")
        v2 = BigInt(vx) * BigInt(vx) + BigInt(vy) * BigInt(vy)
        if v2 <= 0; fail("Type-E zero normal"); end
        vnorm_hi = isqrt_ceil(v2 * S * S)
        l_int = parse_bounded_int(thresholds[s_idx], -1000000000, 1000000000, "threshold")
        L_scaled = BigInt(l_int) * S

        zx0, zy0 = ep_z[s_idx]
        zx1, zy1 = ep_z[s_idx + 1]
        Y_max_hi = max(abs(zy0[1]), abs(zy0[2]), abs(zy1[1]), abs(zy1[2]))
        cos_max_hi = max(ep_cos_th[s_idx][2], ep_cos_th[s_idx + 1][2])
        two_cx_r_fac = cos_max_hi >= 0 ? two_cx_r_iv[2] : two_cx_r_iv[1]
        Z2_max_hi = cx2_r2_iv[2] + ceil_div(two_cx_r_fac * cos_max_hi, S)
        if Z2_max_hi <= 0; fail("Type-E non-positive Z2_max"); end
        _, e_py_hi = exp_pos_pt_iv(ceil_div(PI_HI * Y_max_hi, S))

        E_th_hi = ceil_div(ceil_div(dth2_8_hi * c_th_hi, S) * e_py_hi, S)
        E_S_hi = ceil_div(ceil_div(dth2_8_hi * c_S_hi, S) * e_py_hi, S)
        E_t_hi = ceil_div(ceil_div(pi2_hi * Z2_max_hi, S) * e_py_hi, two_nt2_s)

        v_E_t_hi = ceil_div(vnorm_hi * E_t_hi, S)
        v_E_S_hi = ceil_div(vnorm_hi * E_S_hi, S)
        v_E_th_hi = ceil_div(vnorm_hi * E_th_hi, S)
        ang_err_hi = ceil_div(beta_num * v_E_th_hi, beta_den) + v_E_S_hi

        for r in 0:1
            Sx, Sy = ep_S[s_idx + r]
            t1 = iv_mul_int(Sx, vx)
            t2 = iv_mul_int(Sy, vy)
            R_lo = t1[1] - t2[2]
            if R_lo - v_E_S_hi <= 0; fail("Type-E Re(v*S) not strictly positive on arc"); end
            k_row = ep_K[s_idx + r]
            w_hi = Vector{BigInt}(undef, n_t + 1)
            for m in 1:(n_t + 1)
                ec, es = k_row[m]
                p1 = iv_mul_int(ec, vx)
                p2 = iv_mul_int(es, vy)
                w_hi[m] = p1[2] + p2[2] + v_E_t_hi
            end
            sum_integ_hi = BigInt(0)
            for m in 1:n_t
                a_v = w_hi[m]; b_v = w_hi[m + 1]
                lo_v = a_v < b_v ? a_v : b_v
                hi_v = a_v < b_v ? b_v : a_v
                if hi_v <= L_scaled
                    continue
                elseif lo_v >= L_scaled
                    sum_integ_hi += ceil_div(a_v + b_v - BigInt(2) * L_scaled, two_nt)
                else
                    h_pos = hi_v - L_scaled
                    span = hi_v - lo_v
                    sum_integ_hi += ceil_div(h_pos * h_pos, two_nt * span)
                end
            end
            B_hi = ceil_div(beta_num * L_scaled, beta_den) + BigInt(2) * sum_integ_hi
            if B_hi - R_lo + ang_err_hi >= 0; fail("Type-E bathtub check failed"); end
        end
    end
    return n_sub
end

function verify_cert_obj(root_any, check_typeE::Bool=true, check_pairs::Bool=true)
    root = require_dict(root_any, "root")
    if require_str(get(root, "schema_version", nothing), "schema_version") != "c1d_lb_cert_v1"
        fail("Invalid schema_version")
    end
    if require_str(get(root, "constant_id", nothing), "constant_id") != "1d"
        fail("Invalid constant_id")
    end
    if require_str(get(root, "bound_type", nothing), "bound_type") != "lower"
        fail("Invalid bound_type")
    end
    if require_bool(get(root, "unconditional", nothing), "unconditional") != false
        fail("C_1d transfer certificate MUST set unconditional=false")
    end
    if isempty(require_str(get(root, "conditional_dependency", nothing), "conditional_dependency"))
        fail("conditional_dependency must be non-empty")
    end

    # 1. Verify hardcoded canonical SHA-256 pin on tomar_upstream
    tu = require_dict(get(root, "tomar_upstream", nothing), "tomar_upstream")
    tu_sha_claimed = require_str(get(root, "tomar_upstream_sha256", nothing), "tomar_upstream_sha256")
    tu_sha_actual = sha256_str(canonical_json_str(tu))
    if tu_sha_actual != tu_sha_claimed || tu_sha_actual != PINNED_TOMAR_UPSTREAM_SHA256
        fail("tomar_upstream SHA-256 pin mismatch")
    end
    if require_str(get(tu, "variant", nothing), "tu.variant") != "Cp"
        fail("tomar_upstream.variant must be Cp")
    end
    if require_str(get(tu, "part_000_sha256", nothing), "tu.part_000_sha256") != PINNED_PART_000_SHA256
        fail("tomar_upstream.part_000_sha256 mismatch")
    end
    if require_str(get(tu, "tomar_header_lf_sha256", nothing), "tu.header_sha") != PINNED_HEADER_LF_SHA256
        fail("tomar_upstream.tomar_header_lf_sha256 mismatch")
    end

    tau_q = parse_rat(get(tu, "tau", nothing), "tu.tau")
    iv_eps_q = parse_rat(get(tu, "iv_eps", nothing), "tu.iv_eps")
    sota_tu_q = parse_rat(get(tu, "kir2026b_sota_lb", nothing), "tu.kir2026b_sota_lb")
    if tau_q != Rational{BigInt}(1, 4); fail("tomar_upstream.tau must be 1/4"); end
    if iv_eps_q != Rational{BigInt}(1, 1000000); fail("tomar_upstream.iv_eps must be 1/1000000"); end
    if sota_tu_q != PINNED_KIR2026B_SOTA; fail("tomar_upstream.kir2026b_sota_lb mismatch"); end

    t1_raw = require_list(get(tu, "T1", nothing), "tu.T1")
    if length(t1_raw) != 3; fail("tu.T1 must have 3 entries"); end
    t1_cx = parse_rat(t1_raw[1], "T1.cx")
    t1_rx = parse_rat(t1_raw[2], "T1.rx")
    t1_ry = parse_rat(t1_raw[3], "T1.ry")
    if t1_rx != t1_ry || t1_rx <= 0 || t1_cx <= t1_rx; fail("T1 must be positive-real-part circle"); end

    tiles_raw = require_list(get(tu, "tiles", nothing), "tu.tiles")
    if length(tiles_raw) != 25; fail("tomar_upstream.tiles must have 25 auxiliary ellipses"); end
    tiles = Vector{NTuple{4, Rational{BigInt}}}(undef, 25)
    for ti in 1:25
        r = require_list(tiles_raw[ti], "tile")
        if length(r) != 4; fail("tile must have 4 parameters"); end
        tiles[ti] = (parse_rat(r[1], "tcx"), parse_rat(r[2], "tcy"),
                     parse_rat(r[3], "trx"), parse_rat(r[4], "try"))
    end

    # 2. Parameters & mathematical preconditions
    params = require_dict(get(root, "parameters", nothing), "parameters")
    claimed_lb = parse_rat(get(params, "claimed_lb", nothing), "params.claimed_lb")
    sota_lb = parse_rat(get(params, "sota_lb", nothing), "params.sota_lb")
    if sota_lb != PINNED_KIR2026B_SOTA; fail("parameters.sota_lb mismatch"); end
    if claimed_lb <= sota_lb; fail("claimed_lb does not strictly improve [Kir2026b] SOTA"); end
    if !(Rational{BigInt}(4, 3) < claimed_lb && claimed_lb < Rational{BigInt}(3, 2))
        fail("claimed_lb outside valid transfer regime (4/3, 3/2)")
    end

    box_scale = parse_bounded_int(get(params, "box_scale", nothing), 1000, 100000000, "params.box_scale")
    base_arcs = parse_bounded_int(get(params, "base_primary_arcs", nothing), 4, 4096, "params.base_primary_arcs")
    if (base_arcs % 4) != 0; fail("base_primary_arcs must be divisible by 4"); end
    a_trim_q = parse_rat(get(params, "a_trim", nothing), "params.a_trim")
    _norm_scale = parse_bounded_int(get(params, "normal_scale", nothing), 1, 10000000, "params.normal_scale")
    q_cheb = parse_bounded_int(get(params, "quartic_chebyshev_denom", nothing), 1, 1000000, "params.q_cheb")
    if q_cheb != 5120; fail("quartic_chebyshev_denom must equal 5120"); end

    beta_q = Rational{BigInt}(1, 1) - Rational{BigInt}(1, 1) // claimed_lb
    delta_q = beta_q - tau_q
    if delta_q <= 0; fail("delta must be strictly positive"); end
    if !(Rational{BigInt}(7, 16) < a_trim_q && a_trim_q < Rational{BigInt}(1, 2))
        fail("Invalid symmetric interior trim parameter a_trim")
    end
    Ma_q = tau_q - BigInt(2) * (Rational{BigInt}(1, 1) - BigInt(2) * a_trim_q)
    if Ma_q <= 0; fail("Non-positive trimmed interior mass bound M_a"); end

    # 3. Complete partition of T1 primary circle
    excl_raw = require_list(get(root, "excluded_primary_arcs", nothing), "excluded_primary_arcs")
    act_raw = require_list(get(root, "active_primary_arcs", nothing), "active_primary_arcs")
    covered = zeros(Int, base_arcs)

    excl_entries = Dict{String, Any}[]
    for entry in excl_raw
        e = require_dict(entry, "excl_entry")
        j = parse_bounded_int(get(e, "j", nothing), 0, base_arcs - 1, "excl.j")
        if covered[j + 1] != 0; fail("Duplicate coverage on primary arc"); end
        covered[j + 1] = 1
        push!(excl_entries, e)
    end

    active_by_j = Dict{Int, Tuple{Int, Set{Int}}}()
    active_pri_boxes = NTuple{4, Int}[]
    cx_iv = rat_to_iv(t1_cx)
    r_iv = rat_to_iv(t1_rx)
    bscale = BigInt(box_scale)
    for entry in act_raw
        e = require_dict(entry, "active_entry")
        j = parse_bounded_int(get(e, "j", nothing), 0, base_arcs - 1, "active.j")
        n_sub = parse_bounded_int(get(e, "n_sub", nothing), 1, 64, "active.n_sub")
        sub = parse_bounded_int(get(e, "sub", nothing), 0, n_sub - 1, "active.sub")
        b_raw = require_list(get(e, "box", nothing), "active.box")
        if length(b_raw) != 4; fail("active.box must have length 4"); end
        x = parse_bounded_int(b_raw[1], -1000000000, 1000000000, "ax")
        X = parse_bounded_int(b_raw[2], -1000000000, 1000000000, "aX")
        y = parse_bounded_int(b_raw[3], -1000000000, 1000000000, "ay")
        Y = parse_bounded_int(b_raw[4], -1000000000, 1000000000, "aY")
        if x <= 0 || x > X || y > Y; fail("active.box invalid coordinates"); end
        tot_den = base_arcs * n_sub
        c0, s0 = cos_sin_iv(angle_turn_iv(j * n_sub + sub, tot_den))
        c1, s1 = cos_sin_iv(angle_turn_iv(j * n_sub + sub + 1, tot_den))
        x0_iv = iv_add(cx_iv, iv_mul(r_iv, c0))
        x1_iv = iv_add(cx_iv, iv_mul(r_iv, c1))
        y0_iv = iv_mul(r_iv, s0)
        y1_iv = iv_mul(r_iv, s1)
        if BigInt(x) * S > min(x0_iv[1], x1_iv[1]) * bscale; fail("active x misses T1 sub-arc"); end
        if max(x0_iv[2], x1_iv[2]) * bscale > BigInt(X) * S; fail("active X misses T1 sub-arc"); end
        if BigInt(y) * S > min(y0_iv[1], y1_iv[1]) * bscale; fail("active y misses T1 sub-arc"); end
        if max(y0_iv[2], y1_iv[2]) * bscale > BigInt(Y) * S; fail("active Y misses T1 sub-arc"); end
        if !haskey(active_by_j, j); active_by_j[j] = (n_sub, Set{Int}()); end
        ns_prev, sset = active_by_j[j]
        if ns_prev != n_sub; fail("Inconsistent n_sub on active arc"); end
        if sub in sset; fail("Duplicate active sub-arc"); end
        push!(sset, sub)
        push!(active_pri_boxes, (x, X, y, Y))
    end

    for (j, (n_sub, sset)) in active_by_j
        if length(sset) != n_sub; fail("Incomplete active sub-arcs"); end
        if covered[j + 1] != 0; fail("Overlap between excluded and active primary arcs"); end
        covered[j + 1] = 2
    end
    for j in 1:base_arcs
        if covered[j] == 0; fail("Missing coverage of primary arc"); end
    end

    # 4. Exact ellipse coverage for all 25 auxiliary tiles (current & older)
    cur_by_tile_raw = require_list(get(root, "current_boxes_by_tile", nothing), "current_boxes_by_tile")
    old_by_tile_raw = require_list(get(root, "older_boxes_by_tile", nothing), "older_boxes_by_tile")
    if length(cur_by_tile_raw) != 25 || length(old_by_tile_raw) != 25
        fail("Auxiliary tile count mismatch")
    end

    cur_boxes = NTuple{4, Int}[]
    for ti in 1:25
        tlist = require_list(cur_by_tile_raw[ti], "cur_tile")
        parsed = NTuple{4, Int}[]
        for braw in tlist
            bl = require_list(braw, "cur_box")
            if length(bl) != 4; fail("cur_box must have 4 coords"); end
            push!(parsed, (
                parse_bounded_int(bl[1], -1000000000, 1000000000, "cx"),
                parse_bounded_int(bl[2], -1000000000, 1000000000, "cX"),
                parse_bounded_int(bl[3], -1000000000, 1000000000, "cy"),
                parse_bounded_int(bl[4], -1000000000, 1000000000, "cY"),
            ))
        end
        cx_q, cy_q, rx_q, ry_q = tiles[ti]
        check_ellipse_coverage(cx_q, cy_q, rx_q, ry_q, parsed, box_scale, "cur_tile[$ti]")
        append!(cur_boxes, parsed)
    end

    old_boxes = NTuple{4, Int}[]
    tile_ranges = Tuple{Int, Int}[]
    for ti in 1:25
        tlist = require_list(old_by_tile_raw[ti], "old_tile")
        parsed = NTuple{4, Int}[]
        for braw in tlist
            bl = require_list(braw, "old_box")
            if length(bl) != 4; fail("old_box must have 4 coords"); end
            push!(parsed, (
                parse_bounded_int(bl[1], -1000000000, 1000000000, "ox"),
                parse_bounded_int(bl[2], -1000000000, 1000000000, "oX"),
                parse_bounded_int(bl[3], -1000000000, 1000000000, "oy"),
                parse_bounded_int(bl[4], -1000000000, 1000000000, "oY"),
            ))
        end
        cx_q, cy_q, rx_q, ry_q = tiles[ti]
        check_ellipse_coverage(cx_q, cy_q, rx_q, ry_q, parsed, box_scale, "old_tile[$ti]")
        start_o = length(old_boxes) + 1
        append!(old_boxes, parsed)
        push!(tile_ranges, (start_o, length(old_boxes)))
    end

    # Strict real-part separation (no negative sentinels)
    has_max_pri = false; max_pri_X = 0
    for b in active_pri_boxes
        if !has_max_pri || b[2] > max_pri_X; max_pri_X = b[2]; has_max_pri = true; end
    end
    has_min_cur = false; min_cur_x = 0
    for b in cur_boxes
        if !has_min_cur || b[1] < min_cur_x; min_cur_x = b[1]; has_min_cur = true; end
    end
    if !(has_max_pri && has_min_cur) || max_pri_X >= min_cur_x
        fail("Active primary and current frequency boxes are not strictly real-part disjoint")
    end

    # 5. Structural validation of pair_witness_codes
    pw_raw = require_list(get(root, "pair_witness_codes", nothing), "pair_witness_codes")
    if length(pw_raw) != length(active_pri_boxes); fail("pair_witness_codes row count mismatch"); end
    n_pri = length(active_pri_boxes)
    n_cur = length(cur_boxes)
    pair_codes = Vector{Vector{Int}}(undef, n_pri)
    n_m1 = 0; n_m2 = 0
    for p_idx in 1:n_pri
        row = require_list(pw_raw[p_idx], "pw_row")
        if length(row) != n_cur; fail("pw_row column count mismatch"); end
        prow = Vector{Int}(undef, n_cur)
        for c_idx in 1:n_cur
            code = parse_bounded_int(row[c_idx], -200, 200, "pw_code")
            if code > 0
                n_m1 += 1
            elseif code < 0
                n_m2 += 1
            else
                fail("Zero witness code")
            end
            prow[c_idx] = code
        end
        pair_codes[p_idx] = prow
    end

    # Cross-check derived_witness
    dw = require_dict(get(root, "derived_witness", nothing), "derived_witness")
    if parse_rat(get(dw, "delta_exact", nothing), "dw.delta_exact") != delta_q; fail("dw.delta_exact mismatch"); end
    if parse_rat(get(dw, "strict_improvement_vs_sota", nothing), "dw.gain") != claimed_lb - sota_lb
        fail("dw.strict_improvement_vs_sota mismatch")
    end
    if parse_rat(get(dw, "trimmed_mass_lb", nothing), "dw.trimmed_mass_lb") != Ma_q
        fail("dw.trimmed_mass_lb mismatch")
    end
    if parse_bounded_int(get(dw, "excluded_primary_count", nothing), 0, 4096, "dw.excl") != length(excl_entries)
        fail("dw.excluded_primary_count mismatch")
    end
    if parse_bounded_int(get(dw, "active_primary_count", nothing), 1, 16384, "dw.act") != n_pri
        fail("dw.active_primary_count mismatch")
    end
    if parse_bounded_int(get(dw, "current_box_count", nothing), 1, 65536, "dw.cur") != n_cur
        fail("dw.current_box_count mismatch")
    end
    if parse_bounded_int(get(dw, "older_box_count", nothing), 1, 65536, "dw.old") != length(old_boxes)
        fail("dw.older_box_count mismatch")
    end
    if parse_bounded_int(get(dw, "mode1_pair_count", nothing), 0, 10000000, "dw.m1") != n_m1
        fail("dw.mode1_pair_count mismatch")
    end
    if parse_bounded_int(get(dw, "mode2_pair_count", nothing), 0, 10000000, "dw.m2") != n_m2
        fail("dw.mode2_pair_count mismatch")
    end

    # 6. Full exact Type-E bathtub proof
    total_typeE_subarcs = 0
    if check_typeE
        for (idx_e, e) in enumerate(excl_entries)
            total_typeE_subarcs += verify_typeE_arc(e, t1_cx, t1_rx, base_arcs, beta_q)
            if (idx_e & 15) == 0; GC.gc(false); end
        end
        GC.gc(true)
    end

    # 7. Full exact 2-level hierarchical active-pair certification
    pair_cache = nothing
    if check_pairs
        den = BigInt(box_scale)
        den2 = den * den
        eps_den = denominator(iv_eps_q)
        delta_num = numerator(delta_q)
        delta_den = denominator(delta_q)
        n_old = length(old_boxes)

        E_half = Vector{BigInt}(undef, n_old)
        E_trim = Vector{BigInt}(undef, n_old)
        atn = numerator(a_trim_q); atd = denominator(a_trim_q)
        e_fits = true
        for o in 1:n_old
            obox = old_boxes[o]
            oy_max_num = BigInt(max(-obox[3], obox[4]))
            _, eh = exp_pos_pt_iv(ceil_div(PI_HI * oy_max_num, den))
            _, et = exp_pos_pt_iv(ceil_div(BigInt(2) * PI_HI * atn * oy_max_num, atd * den))
            E_half[o] = ceil_div(eh * T_R, S)
            E_trim[o] = ceil_div(et * T_R, S)
            if E_half[o] > I128_CAP_R || E_trim[o] > I128_CAP_R
                e_fits = false
            end
        end
        E_half_i = e_fits ? Int128[to_bounded_i128(v, BigInt(0), I128_CAP_R) for v in E_half] : Int128[]
        E_trim_i = e_fits ? Int128[to_bounded_i128(v, BigInt(0), I128_CAP_R) for v in E_trim] : Int128[]

        n_tiles = length(tile_ranges)
        cur_fits = e_fits
        R_cur = Vector{Vector{BigInt}}(undef, n_cur)
        R_cur_i = Vector{Vector{Int128}}(undef, n_cur)
        V_tile = Vector{Vector{BigInt}}(undef, n_cur)
        V_tile_i = Vector{Vector{Int128}}(undef, n_cur)
        gc_nums = Vector{BigInt}(undef, n_cur)
        gyc_nums = Vector{BigInt}(undef, n_cur)
        for c_idx in 1:n_cur
            cbox = cur_boxes[c_idx]
            a = BigInt(cbox[1]); c = BigInt(cbox[3]); e = BigInt(cbox[4])
            ymin = max(BigInt(0), c, -e)
            gc_nums[c_idx] = a * a + ymin * ymin
            gyc_nums[c_idx] = max(-c, e)
            row = Vector{BigInt}(undef, n_old)
            row_fits = cur_fits
            for o in 1:n_old
                rv = compute_ratio_int(cbox, old_boxes[o])
                row[o] = rv
                if rv > I128_CAP_R; row_fits = false; end
            end
            if !row_fits; cur_fits = false; end
            if cur_fits
                row_i = Int128[to_bounded_i128(v, BigInt(0), I128_CAP_R) for v in row]
                R_cur_i[c_idx] = row_i
                R_cur[c_idx] = BigInt[]
                vt_i = Vector{Int128}(undef, n_tiles)
                for m in 1:n_tiles
                    lo_o, hi_o = tile_ranges[m]
                    has_v = false; mv = Int128(0)
                    for o in lo_o:hi_o
                        if !has_v || row_i[o] > mv; mv = row_i[o]; has_v = true; end
                    end
                    vt_i[m] = mv
                end
                V_tile_i[c_idx] = vt_i
                V_tile[c_idx] = BigInt[]
            else
                R_cur[c_idx] = row
                R_cur_i[c_idx] = Int128[]
                vt = Vector{BigInt}(undef, n_tiles)
                for m in 1:n_tiles
                    lo_o, hi_o = tile_ranges[m]
                    has_v = false; mv = BigInt(0)
                    for o in lo_o:hi_o
                        if !has_v || row[o] > mv; mv = row[o]; has_v = true; end
                    end
                    vt[m] = mv
                end
                V_tile[c_idx] = vt
                V_tile_i[c_idx] = Int128[]
            end
            if (c_idx & 63) == 0; GC.gc(false); end
        end
        if !cur_fits
            for c_idx in 1:n_cur
                if isempty(R_cur[c_idx])
                    R_cur[c_idx] = BigInt[BigInt(v) for v in R_cur_i[c_idx]]
                    V_tile[c_idx] = BigInt[BigInt(v) for v in V_tile_i[c_idx]]
                end
            end
        end
        GC.gc(true)

        for p_idx in 1:n_pri
            pbox = active_pri_boxes[p_idx]
            a = BigInt(pbox[1]); c = BigInt(pbox[3]); e = BigInt(pbox[4])
            ymin = max(BigInt(0), c, -e)
            gp_num = a * a + ymin * ymin
            gyp_num = max(-c, e)
            Rp_row = Vector{BigInt}(undef, n_old)
            p_fits = cur_fits
            for o in 1:n_old
                rv = compute_ratio_int(pbox, old_boxes[o])
                Rp_row[o] = rv
                if rv > I128_CAP_R; p_fits = false; end
            end
            Rp_row_i = p_fits ? Int128[to_bounded_i128(v, BigInt(0), I128_CAP_R) for v in Rp_row] : Int128[]
            U_tile_half = Vector{BigInt}(undef, n_tiles)
            U_tile_trim = Vector{BigInt}(undef, n_tiles)
            U_tile_half_i = p_fits ? Vector{Int128}(undef, n_tiles) : Int128[]
            U_tile_trim_i = p_fits ? Vector{Int128}(undef, n_tiles) : Int128[]
            for m in 1:n_tiles
                lo_o, hi_o = tile_ranges[m]
                if p_fits
                    has_u = false; muh = Int128(0); mut = Int128(0)
                    for o in lo_o:hi_o
                        uh = Rp_row_i[o] * E_half_i[o]
                        ut = Rp_row_i[o] * E_trim_i[o]
                        if !has_u
                            muh = uh; mut = ut; has_u = true
                        else
                            if uh > muh; muh = uh; end
                            if ut > mut; mut = ut; end
                        end
                    end
                    U_tile_half_i[m] = muh; U_tile_trim_i[m] = mut
                    U_tile_half[m] = BigInt(muh); U_tile_trim[m] = BigInt(mut)
                else
                    has_u = false; muh = BigInt(0); mut = BigInt(0)
                    for o in lo_o:hi_o
                        uh = Rp_row[o] * E_half[o]
                        ut = Rp_row[o] * E_trim[o]
                        if !has_u
                            muh = uh; mut = ut; has_u = true
                        else
                            if uh > muh; muh = uh; end
                            if ut > mut; mut = ut; end
                        end
                    end
                    U_tile_half[m] = muh; U_tile_trim[m] = mut
                end
            end
            prow = pair_codes[p_idx]
            for c_idx in 1:n_cur
                verify_pair_witness(
                    prow[c_idx], p_idx, c_idx,
                    pbox, cur_boxes[c_idx], den, den2,
                    gp_num, gyp_num, gc_nums[c_idx], gyc_nums[c_idx],
                    delta_num, delta_den, eps_den,
                    a_trim_q, Ma_q, q_cheb,
                    U_tile_half, U_tile_trim, V_tile[c_idx], tile_ranges,
                    Rp_row, R_cur[c_idx], E_half, E_trim,
                    p_fits, U_tile_half_i, U_tile_trim_i, V_tile_i[c_idx],
                    Rp_row_i, R_cur_i[c_idx], E_half_i, E_trim_i
                )
            end
            if p_idx == 1
                pair_cache = (
                    pbox, cur_boxes[1], den, den2,
                    gp_num, gyp_num, gc_nums[1], gyc_nums[1],
                    eps_den, a_trim_q, Ma_q, q_cheb,
                    U_tile_half, U_tile_trim, V_tile[1], tile_ranges,
                    Rp_row, R_cur[1], E_half, E_trim,
                    p_fits, U_tile_half_i, U_tile_trim_i, V_tile_i[1],
                    Rp_row_i, R_cur_i[1], E_half_i, E_trim_i, prow[1]
                )
            end
            if (p_idx % 4) == 0; GC.gc(true); end
        end
    end

    return (
        tu_sha = tu_sha_actual,
        claimed_lb = claimed_lb,
        sota_lb = sota_lb,
        gain = claimed_lb - sota_lb,
        delta_q = delta_q,
        excl_count = length(excl_entries),
        typeE_subarcs = total_typeE_subarcs,
        act_count = n_pri,
        cur_count = n_cur,
        old_count = length(old_boxes),
        n_m1 = n_m1,
        n_m2 = n_m2,
        pair_cache = pair_cache,
    )
end

function expect_reject(name::String, fn::Function)
    try
        fn()
    catch e
        if e isa VerificationError; return; end
        rethrow(e)
    end
    fail("Negative control $name FAILED TO REJECT")
end

function run_negative_controls(base_cert::Dict{String, Any}, pair_cache)::Int
    expect_reject("NC-01_float_literal", () -> strict_json_loads_str("{\"x\": 1.333333333465}"))
    expect_reject("NC-02_sci_notation", () -> strict_json_loads_str("{\"x\": 1E-6}"))
    expect_reject("NC-03_nan_token", () -> strict_json_loads_str("{\"x\": NaN}"))
    expect_reject("NC-04_nested_dup_key", () -> strict_json_loads_str("{\"a\": {\"k\": 1, \"k\": 2}}"))
    expect_reject("NC-05_invalid_unicode", () -> strict_json_loads_str("{\"s\": \"\\uZZZZ\"}"))
    expect_reject("NC-06_lone_surrogate", () -> strict_json_loads_str("{\"s\": \"\\uD800\"}"))
    expect_reject("NC-07_non_ascii_digit", () -> parse_rat("\u0661/2", "nc07"))
    expect_reject("NC-08_superscript_digit", () -> parse_rat("\u00b2/3", "nc08"))

    c = copy(base_cert); c["unconditional"] = true
    expect_reject("NC-09_unconditional_true", () -> verify_cert_obj(c, false, false))

    c = copy(base_cert); c["tomar_upstream"] = copy(base_cert["tomar_upstream"]); c["tomar_upstream"]["tau"] = "1/5"
    expect_reject("NC-10_forged_tomar_pin", () -> verify_cert_obj(c, false, false))

    c = copy(base_cert); c["parameters"] = copy(base_cert["parameters"]); c["parameters"]["quartic_chebyshev_denom"] = BigInt(2560)
    expect_reject("NC-11_forged_quartic_denom", () -> verify_cert_obj(c, false, false))

    c = copy(base_cert); c["parameters"] = copy(base_cert["parameters"]); c["parameters"]["claimed_lb"] = "1000000000081/750000000000"
    expect_reject("NC-12_no_sota_gain", () -> verify_cert_obj(c, false, false))

    c = copy(base_cert); c["excluded_primary_arcs"] = base_cert["excluded_primary_arcs"][2:end]
    expect_reject("NC-13_missing_primary_arc", () -> verify_cert_obj(c, false, false))

    c = copy(base_cert)
    cbt = copy(base_cert["current_boxes_by_tile"])
    t1 = copy(cbt[1]); b1 = copy(t1[1]); b1[2] = b1[2] - BigInt(100); t1[1] = b1; cbt[1] = t1
    c["current_boxes_by_tile"] = cbt
    expect_reject("NC-14_shrunk_ellipse_box", () -> verify_cert_obj(c, false, false))

    c = copy(base_cert)
    ea = copy(base_cert["excluded_primary_arcs"])
    e1 = copy(ea[1]); ns = copy(e1["normals"]); n1 = copy(ns[1])
    n1[1] = -n1[1]; n1[2] = -n1[2]; ns[1] = n1; e1["normals"] = ns; ea[1] = e1
    c["excluded_primary_arcs"] = ea
    expect_reject("NC-15_forged_typeE_normal", () -> verify_cert_obj(c, true, false))

    c = copy(base_cert)
    pw = copy(base_cert["pair_witness_codes"])
    pw1 = copy(pw[1]); pw1[1] = BigInt(0); pw[1] = pw1
    c["pair_witness_codes"] = pw
    expect_reject("NC-16_forged_zero_pair_code", () -> verify_cert_obj(c, false, false))

    (pbox, cbox, den, den2,
     gp_num, gyp_num, gc_num, gyc_num,
     eps_den, a_trim_q, Ma_q, q_cheb,
     U_tile_half, U_tile_trim, V_tile_c, tile_ranges,
     Rp_row, Rc_row, E_half, E_trim,
     p_fits, U_tile_half_i, U_tile_trim_i, V_tile_c_i,
     Rp_row_i, Rc_row_i, E_half_i, E_trim_i, code0) = pair_cache
    inflated_M = Rational{BigInt}(4, 3) + Rational{BigInt}(1, 1000000)
    inflated_delta = (Rational{BigInt}(1, 1) - Rational{BigInt}(1, 1) // inflated_M) - Rational{BigInt}(1, 4)
    expect_reject("NC-17_inflated_delta_pair_fail", () -> verify_pair_witness(
        code0, 1, 1, pbox, cbox, den, den2,
        gp_num, gyp_num, gc_num, gyc_num,
        numerator(inflated_delta), denominator(inflated_delta), eps_den,
        a_trim_q, Ma_q, q_cheb,
        U_tile_half, U_tile_trim, V_tile_c, tile_ranges, Rp_row, Rc_row, E_half, E_trim,
        p_fits, U_tile_half_i, U_tile_trim_i, V_tile_c_i, Rp_row_i, Rc_row_i, E_half_i, E_trim_i
    ))

    c = copy(base_cert); c["parameters"] = copy(base_cert["parameters"]); c["parameters"]["box_scale"] = BigInt(10) ^ 40
    expect_reject("NC-18_huge_int_bounds", () -> verify_cert_obj(c, false, false))

    return 18
end

function main()::Int
    cert_path = length(ARGS) >= 1 ? ARGS[1] : joinpath(@__DIR__, "c1d_lb_cert.json")
    local cert_sha::String
    local res
    local nc_passed::Int
    try
        sha256_self_test()
        raw_bytes = read(cert_path)
        cert_sha = sha256_hex(raw_bytes)
        cert = strict_json_loads(raw_bytes)
        res = verify_cert_obj(cert, true, true)
        nc_passed = run_negative_controls(cert, res.pair_cache)
    catch e
        if e isa VerificationError || e isa SystemError
            msg = e isa VerificationError ? e.msg : string(e)
            println("REJECTED: ", msg)
            return 1
        end
        rethrow(e)
    end

    println("C_1d LB INDEPENDENT VERIFICATION")
    println("CERT_SHA256: ", cert_sha)
    println("TOMAR_PIN_SHA256: ", res.tu_sha)
    println("UNCONDITIONAL: false")
    println("TYPEE_EXCLUDED_ARCS: ", res.excl_count, " (subarcs=", res.typeE_subarcs, ")")
    println("ACTIVE_PAIRS: ", res.act_count, "x", res.cur_count, "=", res.act_count * res.cur_count,
            " (mode1=", res.n_m1, " mode2=", res.n_m2, " old=", res.old_count, ")")
    println("CLAIMED_LB_EXACT: ", numerator(res.claimed_lb), "/", denominator(res.claimed_lb))
    println("CLAIMED_LB_DEC20: ", format_decimal_trunc(res.claimed_lb, 20))
    println("SOTA_LB_EXACT: ", numerator(res.sota_lb), "/", denominator(res.sota_lb))
    println("STRICT_GAIN_EXACT: ", numerator(res.gain), "/", denominator(res.gain))
    println("DELTA_EXACT: ", numerator(res.delta_q), "/", denominator(res.delta_q))
    println("NEGATIVE_CONTROLS: ", nc_passed, "/", nc_passed, " REJECTED")
    println("VERDICT: PASS")
    return 0
end

exit(main())
