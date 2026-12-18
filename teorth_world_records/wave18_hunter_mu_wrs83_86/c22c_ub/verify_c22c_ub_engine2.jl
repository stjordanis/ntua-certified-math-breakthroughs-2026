#!/usr/bin/env julia
# Independent zero-float verifier (Engine 2: pure Base Julia, 0 using/import) for WR #84 (C_22c UB).
# Certifies C_22c <= Rop(3_1) <= 32742935101/1000000000 = 32.742935101
#   < 163714675593/5000000000 = 32.7429351186 (PR #1107)
#   < 163714675631/5000000000 = 32.7429351262 (PR #1087)
#   < 327429351547/10000000000 = 32.7429351547 ([V2026e], live main).
# 100% UNCONDITIONAL self-contained Int64/Int128 SCALE_BITS=52 geometric & topological certification.
# Zero floats, zero BigFloat, zero @assert, zero using/import.

const MAX_JSON_DEPTH = 128
const MAX_INT_DIGITS = 2000
const MAX_RAT_LEN = 4096
const PINNED_SOTA_SHA256 = "4f88b34eebce7a8a2515fdf0e3430431a50b24638f41680daf8c440ac9cdb862"

const SCALE_BITS = 52
const ONE = Int64(1) << 52
const MASK52 = UInt128(ONE - Int64(1))
const LIM = Int64(1) << 62
const LIM128 = Int128(LIM)

struct VerificationError <: Exception
    msg::String
end

fail(msg::String) = throw(VerificationError(msg))
require(cond::Bool, msg::String) = cond ? nothing : fail(msg)

# ---------------------------------------------------------------------------
# Pure-Base FIPS 180-4 SHA-256 (zero external libraries, NIST self-tested)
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

function Sha256Ctx()
    return Sha256Ctx(
        UInt32[0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a,
               0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19],
        zeros(UInt8, 64), 0, UInt64(0)
    )
end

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
        for k in 1:take
            ctx.buf[ctx.buflen + k] = data[pos + k - 1]
        end
        ctx.buflen += take
        pos += take
        if ctx.buflen == 64
            sha256_compress!(ctx, ctx.buf, 0)
            ctx.buflen = 0
        end
    end
    while pos + 63 <= n
        sha256_compress!(ctx, data, pos - 1)
        pos += 64
    end
    while pos <= n
        ctx.buflen += 1
        ctx.buf[ctx.buflen] = data[pos]
        pos += 1
    end
end

function sha256_hex(data::Vector{UInt8})::String
    ctx = Sha256Ctx()
    sha256_update!(ctx, data)
    bitlen = ctx.total_bits
    ctx.buflen += 1
    ctx.buf[ctx.buflen] = 0x80
    if ctx.buflen > 56
        while ctx.buflen < 64
            ctx.buflen += 1
            ctx.buf[ctx.buflen] = 0x00
        end
        sha256_compress!(ctx, ctx.buf, 0)
        ctx.buflen = 0
    end
    while ctx.buflen < 56
        ctx.buflen += 1
        ctx.buf[ctx.buflen] = 0x00
    end
    for k in 1:8
        shift = 64 - 8 * k
        ctx.buf[56 + k] = UInt8((bitlen >>> shift) & UInt64(0xff))
    end
    sha256_compress!(ctx, ctx.buf, 0)
    hexchars = "0123456789abcdef"
    out = Vector{UInt8}(undef, 64)
    idx = 1
    for word in ctx.h
        for s in 28:-4:0
            nib = Int((word >>> s) & UInt32(0x0f)) + 1
            out[idx] = codeunit(hexchars, nib)
            idx += 1
        end
    end
    return String(out)
end

sha256_str(s::String)::String = sha256_hex(Vector{UInt8}(codeunits(s)))

function sha256_self_test()
    require(sha256_str("") == "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855", "SHA-256 NIST vector 1 failed")
    require(sha256_str("abc") == "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad", "SHA-256 NIST vector 2 failed")
    require(sha256_str("abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq") ==
            "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1", "SHA-256 NIST vector 3 failed")
end

# ---------------------------------------------------------------------------
# Strict Zero-Float RFC-8259 JSON Parser (pure Base Julia)
# ---------------------------------------------------------------------------
mutable struct StrictJsonParser
    bytes::Vector{UInt8}
    n::Int
    i::Int
end

function skip_ws!(p::StrictJsonParser)
    while p.i <= p.n
        b = p.bytes[p.i]
        if b == 0x20 || b == 0x09 || b == 0x0d || b == 0x0a
            p.i += 1
        else
            break
        end
    end
end

function parse_hex4!(p::StrictJsonParser)::UInt32
    if p.i + 3 > p.n
        fail("JSON truncated unicode escape")
    end
    val = UInt32(0)
    for k in 0:3
        b = p.bytes[p.i + k]
        if 0x30 <= b <= 0x39
            d = UInt32(b - 0x30)
        elseif 0x61 <= b <= 0x66
            d = UInt32(b - 0x57)
        elseif 0x41 <= b <= 0x46
            d = UInt32(b - 0x37)
        else
            fail("JSON invalid hex digit in unicode escape")
        end
        val = (val << 4) | d
    end
    p.i += 4
    return val
end

function push_utf8_cp!(out::Vector{UInt8}, cp::UInt32)
    if cp <= 0x7f
        push!(out, UInt8(cp))
    elseif cp <= 0x7ff
        push!(out, UInt8(0xc0 | (cp >>> 6)))
        push!(out, UInt8(0x80 | (cp & 0x3f)))
    elseif cp <= 0xffff
        push!(out, UInt8(0xe0 | (cp >>> 12)))
        push!(out, UInt8(0x80 | ((cp >>> 6) & 0x3f)))
        push!(out, UInt8(0x80 | (cp & 0x3f)))
    elseif cp <= 0x10ffff
        push!(out, UInt8(0xf0 | (cp >>> 18)))
        push!(out, UInt8(0x80 | ((cp >>> 12) & 0x3f)))
        push!(out, UInt8(0x80 | ((cp >>> 6) & 0x3f)))
        push!(out, UInt8(0x80 | (cp & 0x3f)))
    else
        fail("JSON invalid unicode codepoint")
    end
end

function parse_string!(p::StrictJsonParser)::String
    if p.i > p.n || p.bytes[p.i] != 0x22
        fail("JSON expected opening quote")
    end
    p.i += 1
    out = UInt8[]
    while p.i <= p.n
        b = p.bytes[p.i]
        p.i += 1
        if b == 0x22
            s = String(out)
            if !isvalid(s)
                fail("JSON invalid UTF-8 sequence in string")
            end
            return s
        elseif b < 0x20
            fail("JSON unescaped control character in string")
        elseif b == 0x5c
            if p.i > p.n
                fail("JSON truncated escape")
            end
            esc = p.bytes[p.i]
            p.i += 1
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
                    p.i += 2
                    low = parse_hex4!(p)
                    if !(0xdc00 <= low <= 0xdfff)
                        fail("JSON invalid low surrogate")
                    end
                    cp = UInt32(0x10000) + ((code - UInt32(0xd800)) << 10) + (low - UInt32(0xdc00))
                    push_utf8_cp!(out, cp)
                elseif 0xdc00 <= code <= 0xdfff
                    fail("JSON lone low surrogate")
                else
                    push_utf8_cp!(out, code)
                end
            else
                fail("JSON invalid escape sequence")
            end
        else
            push!(out, b)
        end
    end
    fail("JSON unterminated string")
end

function parse_integer!(p::StrictJsonParser)::BigInt
    start = p.i
    if p.bytes[p.i] == 0x2d
        p.i += 1
        if p.i > p.n
            fail("JSON trailing minus sign")
        end
    end
    if p.bytes[p.i] == 0x30
        p.i += 1
        if p.i <= p.n && (0x30 <= p.bytes[p.i] <= 0x39)
            fail("JSON leading zero in integer")
        end
    elseif 0x31 <= p.bytes[p.i] <= 0x39
        while p.i <= p.n && (0x30 <= p.bytes[p.i] <= 0x39)
            p.i += 1
        end
    else
        fail("JSON invalid integer")
    end
    if p.i <= p.n
        nxt = p.bytes[p.i]
        if nxt == 0x2e || nxt == 0x65 || nxt == 0x45
            fail("JSON floats and scientific notation are strictly forbidden")
        end
    end
    tok = String(p.bytes[start:(p.i - 1)])
    dig_len = (tok[1] == '-') ? (length(tok) - 1) : length(tok)
    if dig_len > MAX_INT_DIGITS
        fail("JSON integer exceeds maximum digit cap")
    end
    return parse(BigInt, tok)
end

function parse_array!(p::StrictJsonParser, depth::Int)::Vector{Any}
    p.i += 1
    skip_ws!(p)
    arr = Any[]
    if p.i <= p.n && p.bytes[p.i] == 0x5d
        p.i += 1
        return arr
    end
    while true
        push!(arr, parse_value!(p, depth))
        skip_ws!(p)
        if p.i > p.n
            fail("JSON unterminated array")
        end
        b = p.bytes[p.i]
        if b == 0x5d
            p.i += 1
            return arr
        elseif b == 0x2c
            p.i += 1
        else
            fail("JSON expected ',' or ']'")
        end
    end
end

function parse_object!(p::StrictJsonParser, depth::Int)::Dict{String, Any}
    p.i += 1
    skip_ws!(p)
    obj = Dict{String, Any}()
    if p.i <= p.n && p.bytes[p.i] == 0x7d
        p.i += 1
        return obj
    end
    while true
        skip_ws!(p)
        if p.i > p.n || p.bytes[p.i] != 0x22
            fail("JSON expected object key string")
        end
        key = parse_string!(p)
        if haskey(obj, key)
            fail("JSON duplicate key: " * key)
        end
        skip_ws!(p)
        if p.i > p.n || p.bytes[p.i] != 0x3a
            fail("JSON expected ':' after key")
        end
        p.i += 1
        obj[key] = parse_value!(p, depth)
        skip_ws!(p)
        if p.i > p.n
            fail("JSON unterminated object")
        end
        b = p.bytes[p.i]
        if b == 0x7d
            p.i += 1
            return obj
        elseif b == 0x2c
            p.i += 1
        else
            fail("JSON expected ',' or '}'")
        end
    end
end

function parse_value!(p::StrictJsonParser, depth::Int)::Any
    if depth > MAX_JSON_DEPTH
        fail("JSON nesting depth exceeded")
    end
    skip_ws!(p)
    if p.i > p.n
        fail("JSON unexpected EOF")
    end
    b = p.bytes[p.i]
    if b == 0x7b
        return parse_object!(p, depth + 1)
    elseif b == 0x5b
        return parse_array!(p, depth + 1)
    elseif b == 0x22
        return parse_string!(p)
    elseif b == 0x74
        if p.i + 3 <= p.n && p.bytes[p.i+1] == 0x72 && p.bytes[p.i+2] == 0x75 && p.bytes[p.i+3] == 0x65
            p.i += 4
            return true
        end
        fail("JSON invalid literal")
    elseif b == 0x66
        if p.i + 4 <= p.n && p.bytes[p.i+1] == 0x61 && p.bytes[p.i+2] == 0x6c && p.bytes[p.i+3] == 0x73 && p.bytes[p.i+4] == 0x65
            p.i += 5
            return false
        end
        fail("JSON invalid literal")
    elseif b == 0x6e
        if p.i + 3 <= p.n && p.bytes[p.i+1] == 0x75 && p.bytes[p.i+2] == 0x6c && p.bytes[p.i+3] == 0x6c
            p.i += 4
            return nothing
        end
        fail("JSON invalid literal")
    elseif b == 0x2d || (0x30 <= b <= 0x39)
        return parse_integer!(p)
    else
        fail("JSON unexpected character")
    end
end

function strict_json_loads(bytes::Vector{UInt8})::Any
    s_chk = String(copy(bytes))
    if !isvalid(s_chk)
        fail("invalid UTF-8 input")
    end
    p = StrictJsonParser(bytes, length(bytes), 1)
    skip_ws!(p)
    val = parse_value!(p, 0)
    skip_ws!(p)
    if p.i <= p.n
        fail("JSON trailing data")
    end
    return val
end

strict_json_loads_str(s::String)::Any = strict_json_loads(Vector{UInt8}(codeunits(s)))

function canonical_json_str(obj)::String
    if obj isa Dict
        ks = sort(collect(keys(obj)))
        io = IOBuffer()
        write(io, '{')
        for (idx, k) in enumerate(ks)
            if idx > 1; write(io, ','); end
            write(io, canonical_json_str(k)); write(io, ':'); write(io, canonical_json_str(obj[k]))
        end
        write(io, '}')
        return String(take!(io))
    elseif obj isa Vector
        io = IOBuffer()
        write(io, '[')
        for (idx, x) in enumerate(obj)
            if idx > 1; write(io, ','); end
            write(io, canonical_json_str(x))
        end
        write(io, ']')
        return String(take!(io))
    elseif obj isa String
        io = IOBuffer()
        write(io, '"')
        for ch in obj
            o = UInt32(ch)
            if ch == '"'; write(io, "\\\"")
            elseif ch == '\\'; write(io, "\\\\")
            elseif ch == '\b'; write(io, "\\b")
            elseif ch == '\f'; write(io, "\\f")
            elseif ch == '\n'; write(io, "\\n")
            elseif ch == '\r'; write(io, "\\r")
            elseif ch == '\t'; write(io, "\\t")
            elseif o < 0x20; write(io, "\\u"); write(io, lpad(string(o, base=16), 4, '0'))
            else; write(io, ch)
            end
        end
        write(io, '"')
        return String(take!(io))
    elseif obj isa Bool
        return obj ? "true" : "false"
    elseif obj === nothing
        return "null"
    elseif obj isa Integer
        return string(obj)
    else
        fail("Unsupported type in canonical JSON")
    end
end

function get_req(obj, key::String, ctx::String)
    if !(obj isa Dict); fail(ctx * ": expected JSON object"); end
    if !haskey(obj, key); fail(ctx * ": missing required key " * key); end
    return obj[key]
end

function parse_bounded_int(val, lo::Int, hi::Int, label::String)::Int
    if (val isa Bool) || !(val isa Integer)
        fail(label * ": expected raw JSON integer")
    end
    bv = BigInt(val)
    if bv < BigInt(lo) || bv > BigInt(hi)
        fail(label * ": integer out of bounds")
    end
    return Int(bv)
end

function parse_strict_uint_str(s, label::String, allow_zero::Bool)::BigInt
    if !(s isa String); fail(label * ": expected unsigned integer string"); end
    cu = codeunits(s); n = length(cu)
    if n == 0 || n > MAX_INT_DIGITS; fail(label * ": invalid digit length"); end
    for i in 1:n
        b = cu[i]
        if !(0x30 <= b <= 0x39); fail(label * ": non-ASCII or non-digit characters"); end
    end
    if n > 1 && cu[1] == 0x30; fail(label * ": leading zero forbidden"); end
    v = parse(BigInt, s)
    if !allow_zero && v == 0; fail(label * ": zero forbidden"); end
    return v
end

function parse_rat(val, label::String)::Rational{BigInt}
    if !(val isa String); fail(label * ": expected exact rational string 'p/q'"); end
    if ncodeunits(val) == 0 || ncodeunits(val) > MAX_RAT_LEN; fail(label * ": rational string length out of bounds"); end
    parts = split(val, "/")
    if length(parts) != 2; fail(label * ": malformed rational string"); end
    num_s = String(parts[1]); den_s = String(parts[2])
    neg = false
    if startswith(num_s, "-")
        neg = true
        num_s = num_s[2:end]
    end
    num = parse_strict_uint_str(num_s, label * ".num", !neg)
    den = parse_strict_uint_str(den_s, label * ".den", false)
    return (neg ? -num : num) // den
end

# ---------------------------------------------------------------------------
# Pure-Integer Fixed-Point Interval Arithmetic (Int64 / Int128, SCALE_BITS=52)
# ---------------------------------------------------------------------------
const Iv = Tuple{Int64, Int64}
const Vec3 = Tuple{Iv, Iv, Iv}
const Mat3 = NTuple{3, NTuple{3, Iv}}

@inline function check_i64(x::Int128)::Int64
    if x < -LIM128 || x > LIM128
        fail("fixed-point overflow")
    end
    return Int64(x)
end

@inline fl52(x::Int128)::Int64 = check_i64(x >> 52)
@inline ce52(x::Int128)::Int64 = check_i64(-((-x) >> 52))

@inline function div_fl(a::Int64, b::Int64)::Int64
    require(b != 0, "division by zero")
    num = Int128(a) << 52
    den = Int128(b)
    if den < 0; num = -num; den = -den; end
    return check_i64(fld(num, den))
end

@inline function div_ce(a::Int64, b::Int64)::Int64
    require(b != 0, "division by zero")
    num = Int128(a) << 52
    den = Int128(b)
    if den < 0; num = -num; den = -den; end
    return check_i64(cld(num, den))
end

@inline function sqrt_fl(a::Int64)::Int64
    require(a >= 0, "sqrt of negative")
    x = UInt128(UInt64(a)) << 52
    r = UInt128(isqrt(x))
    require(r * r <= x && (r + UInt128(1)) * (r + UInt128(1)) > x, "isqrt postcondition failed")
    return check_i64(Int128(r))
end

@inline function sqrt_ce(a::Int64)::Int64
    require(a >= 0, "sqrt of negative")
    x = UInt128(UInt64(a)) << 52
    r = UInt128(isqrt(x))
    if r * r < x; r += UInt128(1); end
    require(r * r >= x, "isqrt ceil postcondition failed")
    return check_i64(Int128(r))
end

function iv_from_rat(r::Rational{BigInt})::Iv
    num = numerator(r) << 52
    den = denominator(r)
    lo = fld(num, den)
    hi = cld(num, den)
    require(lo >= -BigInt(LIM) && hi <= BigInt(LIM), "rational out of fixed-point range")
    return (Int64(lo), Int64(hi))
end

@inline iv_add(a::Iv, b::Iv)::Iv = (check_i64(Int128(a[1]) + Int128(b[1])), check_i64(Int128(a[2]) + Int128(b[2])))
@inline iv_sub(a::Iv, b::Iv)::Iv = (check_i64(Int128(a[1]) - Int128(b[2])), check_i64(Int128(a[2]) - Int128(b[1])))
@inline iv_neg(a::Iv)::Iv = (check_i64(-Int128(a[2])), check_i64(-Int128(a[1])))
@inline iv_sc(a::Iv, k::Int64)::Iv = k >= 0 ? (check_i64(Int128(a[1]) * Int128(k)), check_i64(Int128(a[2]) * Int128(k))) :
                                              (check_i64(Int128(a[2]) * Int128(k)), check_i64(Int128(a[1]) * Int128(k)))
@inline function iv_shl(a::Iv, sh::Int)::Iv
    require(0 <= sh <= 30, "invalid shift")
    return (check_i64(Int128(a[1]) << sh), check_i64(Int128(a[2]) << sh))
end

@inline function iv_mul(a::Iv, b::Iv)::Iv
    al = Int128(a[1]); ah = Int128(a[2]); bl = Int128(b[1]); bh = Int128(b[2])
    p1 = al * bl; p2 = al * bh; p3 = ah * bl; p4 = ah * bh
    mn = min(min(p1, p2), min(p3, p4))
    mx = max(max(p1, p2), max(p3, p4))
    return (fl52(mn), ce52(mx))
end

@inline function iv_sqr(a::Iv)::Iv
    al = Int128(a[1]); ah = Int128(a[2])
    if al <= 0 && ah >= 0
        p1 = al * al; p2 = ah * ah
        return (Int64(0), ce52(p1 >= p2 ? p1 : p2))
    end
    p1 = al * al; p2 = ah * ah
    if p1 <= p2
        l = fl52(p1)
        return (l < 0 ? Int64(0) : l, ce52(p2))
    end
    l = fl52(p2)
    return (l < 0 ? Int64(0) : l, ce52(p1))
end

@inline function iv_div(a::Iv, b::Iv)::Iv
    require(b[1] > 0 || b[2] < 0, "interval division by zero")
    l1 = div_fl(a[1], b[1]); l2 = div_fl(a[1], b[2]); l3 = div_fl(a[2], b[1]); l4 = div_fl(a[2], b[2])
    h1 = div_ce(a[1], b[1]); h2 = div_ce(a[1], b[2]); h3 = div_ce(a[2], b[1]); h4 = div_ce(a[2], b[2])
    return (min(min(l1, l2), min(l3, l4)), max(max(h1, h2), max(h3, h4)))
end

@inline function iv_sqrt(a::Iv)::Iv
    require(a[1] >= 0, "iv_sqrt of negative")
    return (sqrt_fl(a[1]), sqrt_ce(a[2]))
end

@inline v_add(a::Vec3, b::Vec3)::Vec3 = (iv_add(a[1], b[1]), iv_add(a[2], b[2]), iv_add(a[3], b[3]))
@inline v_sub(a::Vec3, b::Vec3)::Vec3 = (iv_sub(a[1], b[1]), iv_sub(a[2], b[2]), iv_sub(a[3], b[3]))
@inline v_sc(a::Vec3, k::Int64)::Vec3 = (iv_sc(a[1], k), iv_sc(a[2], k), iv_sc(a[3], k))
@inline v_smul(s::Iv, a::Vec3)::Vec3 = (iv_mul(s, a[1]), iv_mul(s, a[2]), iv_mul(s, a[3]))
@inline v_dot(a::Vec3, b::Vec3)::Iv = iv_add(iv_add(iv_mul(a[1], b[1]), iv_mul(a[2], b[2])), iv_mul(a[3], b[3]))
@inline v_n2(a::Vec3)::Iv = iv_add(iv_add(iv_sqr(a[1]), iv_sqr(a[2])), iv_sqr(a[3]))
@inline v_cross(a::Vec3, b::Vec3)::Vec3 = (
    iv_sub(iv_mul(a[2], b[3]), iv_mul(a[3], b[2])),
    iv_sub(iv_mul(a[3], b[1]), iv_mul(a[1], b[3])),
    iv_sub(iv_mul(a[1], b[2]), iv_mul(a[2], b[1]))
)

function mat_apply(M::Mat3, v::Vec3)::Vec3
    return (
        iv_add(iv_add(iv_mul(M[1][1], v[1]), iv_mul(M[1][2], v[2])), iv_mul(M[1][3], v[3])),
        iv_add(iv_add(iv_mul(M[2][1], v[1]), iv_mul(M[2][2], v[2])), iv_mul(M[2][3], v[3])),
        iv_add(iv_add(iv_mul(M[3][1], v[1]), iv_mul(M[3][2], v[2])), iv_mul(M[3][3], v[3]))
    )
end

function mat_mul(A::Mat3, B::Mat3)::Mat3
    return ntuple(i -> ntuple(j -> iv_add(iv_add(iv_mul(A[i][1], B[1][j]), iv_mul(A[i][2], B[2][j])), iv_mul(A[i][3], B[3][j])), 3), 3)
end

function fmt_fixed(raw::Int64, dec::Int, round_up::Bool)::String
    neg = raw < 0
    ax = neg ? BigInt(-Int128(raw)) : BigInt(raw)
    p10 = BigInt(10)^dec
    sc = ax * p10
    up_mag = neg ? !round_up : round_up
    q = up_mag ? ((sc + BigInt(ONE - Int64(1))) >> 52) : (sc >> 52)
    ip = fld(q, p10)
    fp = q - ip * p10
    return ((neg && q > 0) ? "-" : "") * string(ip) * "." * lpad(string(fp), dec, '0')
end

function format_decimal_trunc(r::Rational{BigInt}, digits::Int)::String
    neg = r < 0
    ar = neg ? -r : r
    scale = BigInt(10)^digits
    scaled = fld(numerator(ar) * scale, denominator(ar))
    ip = fld(scaled, scale)
    fp = scaled - ip * scale
    return (neg ? "-" : "") * string(ip) * "." * lpad(string(fp), digits, '0')
end

# ---------------------------------------------------------------------------
# First-Principles Machin Exact Certification of Pi Enclosure
# ---------------------------------------------------------------------------
function atan_recip_bounds(m::Int, terms::Int)::Tuple{Rational{BigInt}, Rational{BigInt}}
    s = BigInt(0) // BigInt(1)
    p = BigInt(m)
    m2 = BigInt(m) * BigInt(m)
    for k in 0:(terms - 1)
        term = BigInt(1) // (BigInt(2 * k + 1) * p)
        if (k & 1) == 0
            s += term
        else
            s -= term
        end
        p *= m2
    end
    ub = s + BigInt(1) // (BigInt(2 * terms + 1) * p)
    return (s, ub)
end

function certify_pi_enclosure(pi_lo_b::BigInt, pi_hi_b::BigInt)::Iv
    a5_lo, a5_hi = atan_recip_bounds(5, 24)
    a239_lo, a239_hi = atan_recip_bounds(239, 10)
    pi_lo_rat = BigInt(16) * a5_lo - BigInt(4) * a239_hi
    pi_hi_rat = BigInt(16) * a5_hi - BigInt(4) * a239_lo
    require((pi_lo_b // BigInt(ONE)) <= pi_lo_rat, "pi_enclosure lower bound exceeds true pi")
    require((pi_hi_b // BigInt(ONE)) >= pi_hi_rat, "pi_enclosure upper bound below true pi")
    require(pi_lo_b < pi_hi_b && (pi_hi_b - pi_lo_b) <= BigInt(2), "pi_enclosure too wide")
    require(pi_hi_b <= BigInt(LIM), "pi_enclosure overflow")
    return (Int64(pi_lo_b), Int64(pi_hi_b))
end

# ---------------------------------------------------------------------------
# Fast Exact SCALE_BITS=52 Cubic Centered Evaluation
# ---------------------------------------------------------------------------
struct SegFlat
    e::Int
    tmax::Int64
    c::NTuple{24, Int64}
end

struct CoordEval
    pl::Int64; ph::Int64
    b0l::Int64; b0h::Int64
    b1l::Int64; b1h::Int64
    b2l::Int64; b2h::Int64
    b3l::Int64; b3h::Int64
end

function flatten_cs(cs::NTuple{4, Vec3})::NTuple{24, Int64}
    arr = Vector{Int64}(undef, 24)
    idx = 1
    for d in 1:3
        for k in 1:4
            arr[idx] = cs[k][d][1]; idx += 1
            arr[idx] = cs[k][d][2]; idx += 1
        end
    end
    return NTuple{24, Int64}(arr)
end

@inline function eval_coord_fast(c::NTuple{24, Int64}, off::Int, tc::Int128, r::Int128, r2::Int128, r3::Int128)::CoordEval
    @inbounds begin
        c0l = Int128(c[off + 1]); c0h = Int128(c[off + 2])
        c1l = Int128(c[off + 3]); c1h = Int128(c[off + 4])
        c2l = Int128(c[off + 5]); c2h = Int128(c[off + 6])
        c3l = Int128(c[off + 7]); c3h = Int128(c[off + 8])
    end
    t3l = (tc * c3l) >> 52
    t3h = -((-(tc * c3h)) >> 52)
    b2l = c2l + Int128(3) * t3l
    b2h = c2h + Int128(3) * t3h
    u1l = Int128(2) * c2l + Int128(3) * t3l
    u1h = Int128(2) * c2h + Int128(3) * t3h
    b1l = c1l + ((tc * u1l) >> 52)
    b1h = c1h + (-((-(tc * u1h)) >> 52))
    w2l = c2l + t3l
    w2h = c2h + t3h
    w1l = c1l + ((tc * w2l) >> 52)
    w1h = c1h + (-((-(tc * w2h)) >> 52))
    b0l = c0l + ((tc * w1l) >> 52)
    b0h = c0h + (-((-(tc * w1h)) >> 52))
    m1 = (-b1l > b1h) ? -b1l : b1h
    if m1 < 0; m1 = Int128(0); end
    hb1 = -((-(r * m1)) >> 52)
    m3 = (-c3l > c3h) ? -c3l : c3h
    if m3 < 0; m3 = Int128(0); end
    hb3 = -((-(r3 * m3)) >> 52)
    h2l = (b2l < 0) ? ((r2 * b2l) >> 52) : Int128(0)
    h2h = (b2h > 0) ? (-((-(r2 * b2h)) >> 52)) : Int128(0)
    pl = b0l - hb1 + h2l - hb3
    ph = b0h + hb1 + h2h + hb3
    if pl < -LIM128 || ph > LIM128
        fail("eval_p_fast overflow")
    end
    return CoordEval(Int64(pl), Int64(ph), Int64(b0l), Int64(b0h), Int64(b1l), Int64(b1h), Int64(b2l), Int64(b2h), Int64(c3l), Int64(c3h))
end

@inline function eval_p_fast(c::NTuple{24, Int64}, t0::Int64, t1::Int64)
    tc = (Int128(t0) + Int128(t1)) >> 1
    r1 = Int128(t1) - tc
    r2_alt = tc - Int128(t0)
    r = r1 >= r2_alt ? r1 : r2_alt
    r2 = -((-(r * r)) >> 52)
    r3 = -((-(r * r2)) >> 52)
    cx = eval_coord_fast(c, 0, tc, r, r2, r3)
    cy = eval_coord_fast(c, 8, tc, r, r2, r3)
    cz = eval_coord_fast(c, 16, tc, r, r2, r3)
    return (cx, cy, cz), Int64(r), Int64(r2)
end

@inline function eval_va_coord(ce::CoordEval, r::Int128, r2::Int128)::Tuple{Iv, Iv}
    b1l = Int128(ce.b1l); b1h = Int128(ce.b1h)
    b2l = Int128(ce.b2l); b2h = Int128(ce.b2h)
    b3l = Int128(ce.b3l); b3h = Int128(ce.b3h)
    m2 = (-b2l > b2h) ? -b2l : b2h
    if m2 < 0; m2 = Int128(0); end
    hb2 = -((-(r * m2)) >> 52)
    h2l = (b3l < 0) ? ((r2 * b3l) >> 52) : Int128(0)
    h2h = (b3h > 0) ? (-((-(r2 * b3h)) >> 52)) : Int128(0)
    vl = b1l - Int128(2) * hb2 + Int128(3) * h2l
    vh = b1h + Int128(2) * hb2 + Int128(3) * h2h
    m3 = (-b3l > b3h) ? -b3l : b3h
    if m3 < 0; m3 = Int128(0); end
    hb3 = -((-(r * m3)) >> 52)
    al = Int128(2) * b2l - Int128(6) * hb3
    ah = Int128(2) * b2h + Int128(6) * hb3
    if vl < -LIM128 || vh > LIM128 || al < -LIM128 || ah > LIM128
        fail("eval_va overflow")
    end
    return ((Int64(vl), Int64(vh)), (Int64(al), Int64(ah)))
end

@inline function eval_va_from_b(bo::NTuple{3, CoordEval}, r::Int64, r2::Int64)::Tuple{Vec3, Vec3}
    r128 = Int128(r); r2128 = Int128(r2)
    vx, ax = eval_va_coord(bo[1], r128, r2128)
    vy, ay = eval_va_coord(bo[2], r128, r2128)
    vz, az = eval_va_coord(bo[3], r128, r2128)
    return ((vx, vy, vz), (ax, ay, az))
end

# ---------------------------------------------------------------------------
# Curve Construction + Stages 1..4 Certification
# ---------------------------------------------------------------------------
function build_curve(params, curve_rats)
    deg = parse_bounded_int(get_req(params, "degree", "parameters"), 3, 3, "parameters.degree")
    K = parse_bounded_int(get_req(params, "segments_per_sixth", "parameters"), 1, 2000, "parameters.segments_per_sixth")
    tot_segs = parse_bounded_int(get_req(params, "total_segments", "parameters"), 6, 12000, "parameters.total_segments")
    require(tot_segs == 6 * K, "total_segments != 6 * K")
    require(get_req(params, "symmetry_group", "parameters") == "D3_SO3_6fold", "invalid symmetry_group")
    sb = parse_bounded_int(get_req(params, "scale_bits", "parameters"), 52, 52, "parameters.scale_bits")
    require(sb == SCALE_BITS, "scale_bits must be 52")

    raw_pi = get_req(params, "pi_enclosure_raw", "parameters")
    require((raw_pi isa Vector) && length(raw_pi) == 2, "pi_enclosure_raw must be 2-list")
    pi_lo = parse_strict_uint_str(raw_pi[1], "pi_enclosure_raw[0]", false)
    pi_hi = parse_strict_uint_str(raw_pi[2], "pi_enclosure_raw[1]", false)
    pi_iv = certify_pi_enclosure(pi_lo, pi_hi)

    require((curve_rats isa Vector) && length(curve_rats) == 8 * K, "curve_params_rat length mismatch")
    x_iv = [iv_from_rat(parse_rat(curve_rats[i], "curve")) for i in 1:(8 * K)]

    Z0 = (Int64(0), Int64(0))
    P1 = (ONE, ONE)
    M1 = (-ONE, -ONE)
    MH = (-(ONE >> 1), -(ONE >> 1))
    S3 = iv_div(iv_sqrt((Int64(3) * ONE, Int64(3) * ONE)), (Int64(2) * ONE, Int64(2) * ONE))
    chk3 = iv_sc(iv_sqr(S3), Int64(4))
    require(chk3[1] <= Int64(3) * ONE && Int64(3) * ONE <= chk3[2], "sqrt(3)/2 enclosure failed")

    I_m = ((P1, Z0, Z0), (Z0, P1, Z0), (Z0, Z0, P1))
    R_m = ((MH, S3, Z0), (iv_neg(S3), MH, Z0), (Z0, Z0, P1))
    F_m = ((P1, Z0, Z0), (Z0, M1, Z0), (Z0, Z0, M1))
    R2_m = mat_mul(R_m, R_m)
    Q = (I_m, mat_mul(R_m, F_m), R_m, mat_mul(R2_m, F_m), R2_m, F_m)

    for g in 1:6
        M = Q[g]
        Mt = ((M[1][1], M[2][1], M[3][1]), (M[1][2], M[2][2], M[3][2]), (M[1][3], M[2][3], M[3][3]))
        P = mat_mul(Mt, M)
        for i in 1:3, j in 1:3
            tgt = (i == j) ? ONE : Int64(0)
            require(P[i][j][1] <= tgt && tgt <= P[i][j][2], "Q[g] not orthogonal")
        end
        det_g = iv_sub(
            iv_add(
                iv_mul(M[1][1], iv_sub(iv_mul(M[2][2], M[3][3]), iv_mul(M[2][3], M[3][2]))),
                iv_mul(M[1][3], iv_sub(iv_mul(M[2][1], M[3][2]), iv_mul(M[2][2], M[3][1])))
            ),
            iv_mul(M[1][2], iv_sub(iv_mul(M[2][1], M[3][3]), iv_mul(M[2][3], M[3][1])))
        )
        require(det_g[1] <= ONE && ONE <= det_g[2], "Q[g] det != +1")
    end

    e_r = (MH, S3, Z0)
    e_phi = (iv_neg(S3), MH, Z0)
    e_z = (Z0, Z0, P1)

    Pk = Vector{Vec3}(undef, K + 1)
    Tk = Vector{Vec3}(undef, K + 1)
    Pk[1] = (x_iv[1], Z0, Z0)
    Tk[1] = (Z0, x_iv[2], x_iv[3])
    for m in 1:(K - 1)
        off = 3 + 6 * (m - 1)
        Pk[m + 1] = (x_iv[off + 1], x_iv[off + 2], x_iv[off + 3])
        Tk[m + 1] = (x_iv[off + 4], x_iv[off + 5], x_iv[off + 6])
    end
    offK = 6 * K - 3
    Pk[K + 1] = v_smul(x_iv[offK + 1], e_r)
    Tk[K + 1] = v_add(v_smul(x_iv[offK + 2], e_phi), v_smul(x_iv[offK + 3], e_z))

    Tu = Vector{Vec3}(undef, K + 1)
    for m in 1:(K + 1)
        n2 = v_n2(Tk[m])
        require(n2[1] > 0, "zero tangent norm at knot")
        Tu[m] = v_smul(iv_div(P1, iv_sqrt(n2)), Tk[m])
    end

    q5_p0 = mat_apply(Q[6], Pk[1])
    q5_t0 = mat_apply(Q[6], Tu[1])
    q1_pk = mat_apply(Q[2], Pk[K + 1])
    q1_tk = mat_apply(Q[2], Tu[K + 1])
    for d in 1:3
        dp0 = iv_sub(q5_p0[d], Pk[1][d]); dt0 = iv_add(q5_t0[d], Tu[1][d])
        dpk = iv_sub(q1_pk[d], Pk[K + 1][d]); dtk = iv_add(q1_tk[d], Tu[K + 1][d])
        require(dp0[1] <= 0 && 0 <= dp0[2], "Q[5] boundary pos mismatch")
        require(dt0[1] <= 0 && 0 <= dt0[2], "Q[5] boundary tan mismatch")
        require(dpk[1] <= 0 && 0 <= dpk[2], "Q[1] boundary pos mismatch")
        require(dtk[1] <= 0 && 0 <= dtk[2], "Q[1] boundary tan mismatch")
    end

    offS = 6 * K
    segs_cs = Vector{NTuple{4, Vec3}}(undef, K)
    segs_e = Vector{Int}(undef, K)
    for m in 0:(K - 1)
        c0i = x_iv[offS + 2 * m + 1]
        c1i = x_iv[offS + 2 * m + 2]
        require(c0i[1] > 0 && c1i[1] > 0, "non-positive Bezier handle")
        P0 = Pk[m + 1]
        P1b = v_add(P0, v_smul(c0i, Tu[m + 1]))
        P2b = v_sub(Pk[m + 2], v_smul(c1i, Tu[m + 2]))
        P3 = Pk[m + 2]
        m0 = P0
        m1 = v_sc(v_sub(P1b, P0), Int64(3))
        m2 = v_sc(v_add(v_sub(P0, v_sc(P1b, Int64(2))), P2b), Int64(3))
        m3 = v_add(v_sub(P3, P0), v_sc(v_sub(P1b, P2b), Int64(3)))
        mono = (m0, m1, m2, m3)
        v_est = iv_sqrt(v_n2(m1))[2]
        ep = 0
        while ep < 6 && (Int128(v_est) << ep) < Int128(ONE >> 1)
            ep += 1
        end
        while ep > 0
            ok_e = true
            for k in 2:4
                for d in 1:3
                    am = abs(Int128(mono[k][d][1]))
                    bm = abs(Int128(mono[k][d][2]))
                    if ((am > bm ? am : bm) << ((k - 1) * ep)) > Int128(64) * Int128(ONE)
                        ok_e = false
                        break
                    end
                end
                if !ok_e; break; end
            end
            if ok_e; break; end
            ep -= 1
        end
        cs = ntuple(k -> ntuple(d -> iv_shl(mono[k][d], (k - 1) * ep), 3), 4)
        segs_cs[m + 1] = cs
        segs_e[m + 1] = ep
    end

    all_flat = Vector{Vector{SegFlat}}(undef, 6)
    for g in 1:6
        v = Vector{SegFlat}(undef, K)
        for m in 1:K
            cs_g = ntuple(k -> mat_apply(Q[g], segs_cs[m][k]), 4)
            v[m] = SegFlat(segs_e[m], ONE >> segs_e[m], flatten_cs(cs_g))
        end
        all_flat[g] = v
    end
    return K, pi_iv, segs_e, segs_cs, all_flat
end

function certify_arclength(K::Int, segs_cs, all_flat, n_tab::Int, sub_per::Int)
    total_sub = n_tab * sub_per
    require(n_tab > 0 && (n_tab & (n_tab - 1)) == 0, "n_tab must be power of 2")
    require(sub_per > 0 && (sub_per & (sub_per - 1)) == 0, "sub_per must be power of 2")
    ntab_bits = trailing_zeros(n_tab)
    sub_bits = trailing_zeros(total_sub)
    inv3 = iv_div((ONE, ONE), (Int64(3) * ONE, Int64(3) * ONE))
    s_tab = Vector{Iv}(undef, K * n_tab + 1)
    acc = (Int64(0), Int64(0))
    s_tab[1] = acc
    s_idx = 1
    for m in 1:K
        sf = all_flat[1][m]
        step_shift = sf.e + sub_bits
        require(step_shift + 1 <= SCALE_BITS, "arclength step underflow")
        step_raw = ONE >> step_shift
        half_raw = ONE >> (step_shift + 1)
        d3_div3 = iv_mul(inv3, iv_mul((half_raw, half_raw), iv_sqr((half_raw, half_raw))))
        jc = v_sc(segs_cs[m][4], Int64(6))
        for r_i in 0:(n_tab - 1)
            for s_i in 0:(sub_per - 1)
                ta = Int64(r_i * sub_per + s_i) * step_raw
                tb = ta + step_raw
                bo, rr, rr2 = eval_p_fast(sf.c, ta, tb)
                ve, ae = eval_va_from_b(bo, rr, rr2)
                vc = ((bo[1].b1l, bo[1].b1h), (bo[2].b1l, bo[2].b1h), (bo[3].b1l, bo[3].b1h))
                v2c = v_n2(vc); v2e = v_n2(ve)
                require(v2c[1] > 0 && v2e[1] > 0, "zero speed during arclength")
                fc = iv_sqrt(v2c); fe = iv_sqrt(v2e)
                fpe = iv_div(v_dot(ve, ae), fe)
                fppe = iv_div(iv_sub(iv_add(v_dot(ve, jc), v_n2(ae)), iv_sqr(fpe)), fe)
                ds = iv_add(iv_mul((step_raw, step_raw), fc), iv_mul(d3_div3, fppe))
                require(ds[1] > 0, "non-positive arclength element")
                acc = iv_add(acc, ds)
            end
            s_idx += 1
            s_tab[s_idx] = acc
        end
    end
    L_fund = acc
    L_tot = iv_sc(L_fund, Int64(6))
    return L_fund, L_tot, s_tab, ntab_bits
end

@inline function arclen_pos(g0::Int, m1::Int, t0::Int64, t1::Int64, segs_e::Vector{Int}, s_tab::Vector{Iv}, L_fund::Iv, n_tab::Int, ntab_bits::Int)::Iv
    @inbounds sh = SCALE_BITS - segs_e[m1] - ntab_bits
    i0 = Int(t0 >> sh)
    i1 = Int((t1 + ((Int64(1) << sh) - Int64(1))) >> sh)
    if i0 < 0; i0 = 0; end
    if i0 >= n_tab; i0 = n_tab - 1; end
    if i1 < 0; i1 = 0; end
    if i1 > n_tab; i1 = n_tab; end
    base = (m1 - 1) * n_tab + 1
    @inbounds sf0 = s_tab[base + i0][1]
    @inbounds sf1 = s_tab[base + i1][2]
    if (g0 & 1) == 0
        return (L_fund[1] * Int64(g0) + sf0, L_fund[2] * Int64(g0) + sf1)
    end
    return (L_fund[1] * Int64(g0 + 1) - sf1, L_fund[2] * Int64(g0 + 1) - sf0)
end

function certify_curvature(K::Int, segs_cs, all_flat, r_cert::Iv)::Tuple{Int, Int64}
    inv_r2_lo = iv_div((ONE, ONE), iv_sqr(r_cert))[1]
    k_boxes = 0
    max_k2_hi = Int64(0)
    stk = Tuple{Int64, Int64, Int}[]
    for m in 1:K
        sf = all_flat[1][m]
        jc = v_sc(segs_cs[m][4], Int64(6))
        empty!(stk)
        push!(stk, (Int64(0), sf.tmax, 0))
        while !isempty(stk)
            a, b, dep = pop!(stk)
            k_boxes += 1
            bo, rad, rad2 = eval_p_fast(sf.c, a, b)
            ve, ae = eval_va_from_b(bo, rad, rad2)
            v2e = v_n2(ve)
            require(v2e[1] > 0, "curvature: zero speed")
            we = v_cross(ve, ae)
            v6e = iv_mul(v2e, iv_sqr(v2e))
            k_dir = iv_div(v_n2(we), v6e)
            vc = ((bo[1].b1l, bo[1].b1h), (bo[2].b1l, bo[2].b1h), (bo[3].b1l, bo[3].b1h))
            ac = ((Int64(2) * bo[1].b2l, Int64(2) * bo[1].b2h),
                  (Int64(2) * bo[2].b2l, Int64(2) * bo[2].b2h),
                  (Int64(2) * bo[3].b2l, Int64(2) * bo[3].b2h))
            v2c = v_n2(vc); wc = v_cross(vc, ac)
            kc = iv_div(v_n2(wc), iv_mul(v2c, iv_sqr(v2c)))
            vxj = v_cross(ve, jc)
            kpe = iv_sub(
                iv_div(iv_sc(v_dot(we, vxj), Int64(2)), v6e),
                iv_div(iv_sc(iv_mul(k_dir, v_dot(ve, ae)), Int64(6)), v2e)
            )
            kmv = iv_add(kc, iv_mul(kpe, (-rad, rad)))
            khi = k_dir[2] < kmv[2] ? k_dir[2] : kmv[2]
            if khi <= inv_r2_lo
                if khi > max_k2_hi; max_k2_hi = khi; end
                continue
            end
            require(dep < 24, "curvature certification failed")
            mid = Int64((Int128(a) + Int128(b)) >> 1)
            push!(stk, (a, mid, dep + 1))
            push!(stk, (mid, b, dep + 1))
        end
    end
    return k_boxes, max_k2_hi
end

function certify_doubly_critical(K::Int, segs_e::Vector{Int}, all_flat, aabb, pi_iv::Iv, r_cert::Iv, L_fund::Iv, L_tot::Iv, s_tab::Vector{Iv}, n_tab::Int, ntab_bits::Int)::Int
    pi_r_lo = iv_mul(pi_iv, r_cert)[1]
    four_r2_hi = iv_sc(iv_sqr(r_cert), Int64(4))[2]
    dc_boxes = 0
    stk = NTuple{5, Int64}[]
    sizehint!(stk, 128)
    for g0 in (0, 1, 2, 3, 5)
        g1 = g0 + 1
        sym_tri = (g0 != 2)
        for mi in 1:K
            @inbounds bi = aabb[1][mi]
            @inbounds sfi = all_flat[1][mi]
            ei = sfi.e; tmaxi = sfi.tmax; cfi = sfi.c
            mj_start = sym_tri ? mi : 1
            for mj in mj_start:K
                @inbounds bj = aabb[g1][mj]
                dx = bj[1][1] > bi[1][2] ? Int128(bj[1][1]) - Int128(bi[1][2]) : (bi[1][1] > bj[1][2] ? Int128(bi[1][1]) - Int128(bj[1][2]) : Int128(0))
                dy = bj[2][1] > bi[2][2] ? Int128(bj[2][1]) - Int128(bi[2][2]) : (bi[2][1] > bj[2][2] ? Int128(bi[2][1]) - Int128(bj[2][2]) : Int128(0))
                dz = bj[3][1] > bi[3][2] ? Int128(bj[3][1]) - Int128(bi[3][2]) : (bi[3][1] > bj[3][2] ? Int128(bi[3][1]) - Int128(bj[3][2]) : Int128(0))
                if ((dx * dx + dy * dy + dz * dz) >> 52) > Int128(four_r2_hi)
                    continue
                end
                @inbounds sfj = all_flat[g1][mj]
                ej = sfj.e; tmaxj = sfj.tmax; cfj = sfj.c
                pi_s = arclen_pos(0, mi, Int64(0), tmaxi, segs_e, s_tab, L_fund, n_tab, ntab_bits)
                pj_s = arclen_pos(g0, mj, Int64(0), tmaxj, segs_e, s_tab, L_fund, n_tab, ntab_bits)
                dsl = pj_s[1] - pi_s[2]; dsh = pj_s[2] - pi_s[1]
                alo = dsl < 0 ? -dsl : dsl; ahi = dsh < 0 ? -dsh : dsh
                max_a = alo > ahi ? alo : ahi
                min_a = (dsl <= 0 && dsh >= 0) ? Int64(0) : (alo < ahi ? alo : ahi)
                if max_a < pi_r_lo || (L_tot[2] - min_a) < pi_r_lo
                    continue
                end

                empty!(stk)
                push!(stk, (Int64(0), tmaxi, Int64(0), tmaxj, Int64(0)))
                while !isempty(stk)
                    u0, u1, v0, v1, dep = pop!(stk)
                    dc_boxes += 1
                    pi_s = arclen_pos(0, mi, u0, u1, segs_e, s_tab, L_fund, n_tab, ntab_bits)
                    pj_s = arclen_pos(g0, mj, v0, v1, segs_e, s_tab, L_fund, n_tab, ntab_bits)
                    dsl = pj_s[1] - pi_s[2]; dsh = pj_s[2] - pi_s[1]
                    alo = dsl < 0 ? -dsl : dsl; ahi = dsh < 0 ? -dsh : dsh
                    max_a = alo > ahi ? alo : ahi
                    min_a = (dsl <= 0 && dsh >= 0) ? Int64(0) : (alo < ahi ? alo : ahi)
                    if max_a < pi_r_lo || (L_tot[2] - min_a) < pi_r_lo
                        continue
                    end

                    boi, ru, ru2 = eval_p_fast(cfi, u0, u1)
                    boj, rv, rv2 = eval_p_fast(cfj, v0, v1)
                    dxl = boj[1].pl - boi[1].ph; dxh = boj[1].ph - boi[1].pl
                    dyl = boj[2].pl - boi[2].ph; dyh = boj[2].ph - boi[2].pl
                    dzl = boj[3].pl - boi[3].ph; dzh = boj[3].ph - boi[3].pl
                    mx0 = (dxl <= 0 && dxh >= 0) ? Int128(0) : Int128(dxh < 0 ? -dxh : dxl)
                    my0 = (dyl <= 0 && dyh >= 0) ? Int128(0) : Int128(dyh < 0 ? -dyh : dyl)
                    mz0 = (dzl <= 0 && dzh >= 0) ? Int128(0) : Int128(dzh < 0 ? -dzh : dzl)
                    if ((mx0 * mx0 + my0 * my0 + mz0 * mz0) >> 52) > Int128(four_r2_hi)
                        continue
                    end

                    ve_i, ae_i = eval_va_from_b(boi, ru, ru2)
                    ve_j, ae_j = eval_va_from_b(boj, rv, rv2)
                    d_e = ((dxl, dxh), (dyl, dyh), (dzl, dzh))
                    dc = ((boj[1].b0l - boi[1].b0h, boj[1].b0h - boi[1].b0l),
                          (boj[2].b0l - boi[2].b0h, boj[2].b0h - boi[2].b0l),
                          (boj[3].b0l - boi[3].b0h, boj[3].b0h - boi[3].b0l))
                    dist2_c = v_n2(dc)
                    d_dot_vi = v_dot(d_e, ve_i)
                    d_dot_vj = v_dot(d_e, ve_j)
                    mvi = (-Int128(d_dot_vi[1]) > Int128(d_dot_vi[2])) ? -Int128(d_dot_vi[1]) : Int128(d_dot_vi[2])
                    mvj = (-Int128(d_dot_vj[1]) > Int128(d_dot_vj[2])) ? -Int128(d_dot_vj[1]) : Int128(d_dot_vj[2])
                    dist2_mv_lo = Int128(dist2_c[1]) - Int128(2) * (-((-(mvi * Int128(ru))) >> 52)) - Int128(2) * (-((-(mvj * Int128(rv))) >> 52))
                    if dist2_mv_lo > Int128(four_r2_hi)
                        continue
                    end
                    if !(d_dot_vi[1] <= 0 && d_dot_vi[2] >= 0) || !(d_dot_vj[1] <= 0 && d_dot_vj[2] >= 0)
                        continue
                    end
                    vic = ((boi[1].b1l, boi[1].b1h), (boi[2].b1l, boi[2].b1h), (boi[3].b1l, boi[3].b1h))
                    vjc = ((boj[1].b1l, boj[1].b1h), (boj[2].b1l, boj[2].b1h), (boj[3].b1l, boj[3].b1h))
                    f1c = v_dot(dc, vic)
                    df1_du = iv_sub(v_dot(d_e, ae_i), v_n2(ve_i))
                    df1_dv = v_dot(ve_j, ve_i)
                    m1u = (-Int128(df1_du[1]) > Int128(df1_du[2])) ? -Int128(df1_du[1]) : Int128(df1_du[2])
                    m1v = (-Int128(df1_dv[1]) > Int128(df1_dv[2])) ? -Int128(df1_dv[1]) : Int128(df1_dv[2])
                    r1_w = (-((-(m1u * Int128(ru))) >> 52)) + (-((-(m1v * Int128(rv))) >> 52))
                    if Int128(f1c[1]) - r1_w > 0 || Int128(f1c[2]) + r1_w < 0
                        continue
                    end
                    f2c = v_dot(dc, vjc)
                    df2_dv = iv_add(v_n2(ve_j), v_dot(d_e, ae_j))
                    m2v = (-Int128(df2_dv[1]) > Int128(df2_dv[2])) ? -Int128(df2_dv[1]) : Int128(df2_dv[2])
                    r2_w = (-((-(m1v * Int128(ru))) >> 52)) + (-((-(m2v * Int128(rv))) >> 52))
                    if Int128(f2c[1]) - r2_w > 0 || Int128(f2c[2]) + r2_w < 0
                        continue
                    end

                    q_uu = df1_du[1] < 0 ? -Int128(df1_du[1]) : Int128(0)
                    q_vv = df2_dv[2] > 0 ? Int128(df2_dv[2]) : Int128(0)
                    rurv_hi = -((-(Int128(ru) * Int128(rv))) >> 52)
                    sub_hi = (-((-(q_uu * Int128(ru2))) >> 52)) +
                             (-((-(q_vv * Int128(rv2))) >> 52)) +
                             Int128(2) * (-((-(m1v * rurv_hi)) >> 52))
                    if Int128(dist2_c[1]) - sub_hi > Int128(four_r2_hi)
                        continue
                    end

                    require(dep < 24, "doubly-critical certification failed")
                    if ((Int128(u1 - u0)) << ei) >= ((Int128(v1 - v0)) << ej)
                        um = Int64((Int128(u0) + Int128(u1)) >> 1)
                        push!(stk, (u0, um, v0, v1, dep + Int64(1)))
                        push!(stk, (um, u1, v0, v1, dep + Int64(1)))
                    else
                        vm = Int64((Int128(v0) + Int128(v1)) >> 1)
                        push!(stk, (u0, u1, v0, vm, dep + Int64(1)))
                        push!(stk, (u0, u1, vm, v1, dep + Int64(1)))
                    end
                end
            end
        end
    end
    return dc_boxes
end

function certify_trefoil_topology(K::Int, segs_e::Vector{Int}, all_flat, aabb, pi_iv::Iv, L_fund::Iv, L_tot::Iv, s_tab::Vector{Iv}, n_tab::Int, ntab_bits::Int, cbox)
    cross_mi = parse_bounded_int(get_req(cbox, "mi", "crossing_box"), 0, K - 1, "crossing_box.mi")
    cross_g = parse_bounded_int(get_req(cbox, "g", "crossing_box"), 3, 3, "crossing_box.g")
    cross_mj = parse_bounded_int(get_req(cbox, "mj", "crossing_box"), 0, K - 1, "crossing_box.mj")
    require(cross_mi == cross_mj, "Q[3]-axis crossing must have mi == mj")
    ua_r = parse_rat(get_req(cbox, "ua", "crossing_box"), "crossing_box.ua")
    ub_r = parse_rat(get_req(cbox, "ub", "crossing_box"), "crossing_box.ub")
    va_r = parse_rat(get_req(cbox, "va", "crossing_box"), "crossing_box.va")
    vb_r = parse_rat(get_req(cbox, "vb", "crossing_box"), "crossing_box.vb")
    zero_r = BigInt(0) // BigInt(1); one_r = BigInt(1) // BigInt(1)
    require(zero_r <= ua_r && ua_r < ub_r && ub_r <= one_r && zero_r <= va_r && va_r < vb_r && vb_r <= one_r, "crossing box out of [0,1]")
    require(ua_r == va_r && ub_r == vb_r, "Q[3]-axis crossing box must be symmetric [ua,ub]^2")

    max_k2d_sq = Int64(0)
    for m in 1:K
        sf = all_flat[1][m]
        step = sf.tmax >> 5
        require(step > 0, "topo step underflow")
        for r_i in 0:31
            bo, rr, rr2 = eval_p_fast(sf.c, Int64(r_i) * step, Int64(r_i + 1) * step)
            ve, ae = eval_va_from_b(bo, rr, rr2)
            v2d = iv_add(iv_sqr(ve[1]), iv_sqr(ve[2]))
            require(v2d[1] > 0, "planar immersion failed")
            cross2d = iv_sub(iv_mul(ve[1], ae[2]), iv_mul(ve[2], ae[1]))
            k2d_sq = iv_div(iv_sqr(cross2d), iv_mul(v2d, iv_sqr(v2d)))
            if k2d_sq[2] > max_k2d_sq; max_k2d_sq = k2d_sq[2]; end
        end
    end
    k2d_max = sqrt_ce(max_k2d_sq)
    require(k2d_max > 0, "invalid planar curvature")
    safe_3d_arc = iv_div(pi_iv, (k2d_max, k2d_max))[1]

    sf1 = all_flat[1][cross_mi + 1]
    sf2 = all_flat[cross_g + 1][cross_mj + 1]
    ua_iv = iv_from_rat(ua_r); ub_iv = iv_from_rat(ub_r)
    va_iv = iv_from_rat(va_r); vb_iv = iv_from_rat(vb_r)
    t_ua = ua_iv[1] >> sf1.e
    t_ub = (ub_iv[2] + ((Int64(1) << sf1.e) - Int64(1))) >> sf1.e
    t_va = va_iv[1] >> sf2.e
    t_vb = (vb_iv[2] + ((Int64(1) << sf2.e) - Int64(1))) >> sf2.e
    require(0 <= t_ua && t_ua < t_ub && t_ub <= sf1.tmax && 0 <= t_va && t_va < t_vb && t_vb <= sf2.tmax, "scaled crossing box invalid")

    bo1, r1, r1_2 = eval_p_fast(sf1.c, t_ua, t_ub)
    ve1, _ = eval_va_from_b(bo1, r1, r1_2)
    bo2, r2, r2_2 = eval_p_fast(sf2.c, t_va, t_vb)
    ve2, _ = eval_va_from_b(bo2, r2, r2_2)
    dz = iv_sub((bo1[3].pl, bo1[3].ph), (bo2[3].pl, bo2[3].ph))
    require(dz[1] > 0, "crossing box does not certify strict over-crossing dz > 0")

    detJ = iv_neg(iv_sub(iv_mul(ve1[1], ve2[2]), iv_mul(ve1[2], ve2[1])))
    require(detJ[1] > 0 || detJ[2] < 0, "crossing box Jacobian may be singular")

    j11 = Int64((Int128(bo1[1].b1l) + Int128(bo1[1].b1h)) >> 1)
    j12 = -Int64((Int128(bo2[1].b1l) + Int128(bo2[1].b1h)) >> 1)
    j21 = Int64((Int128(bo1[2].b1l) + Int128(bo1[2].b1h)) >> 1)
    j22 = -Int64((Int128(bo2[2].b1l) + Int128(bo2[2].b1h)) >> 1)
    detc = fl52(Int128(j11) * Int128(j22) - Int128(j12) * Int128(j21))
    require(detc != 0, "preconditioner singular")
    M11 = (div_fl(j22, detc), div_fl(j22, detc))
    M12 = (div_fl(-j12, detc), div_fl(-j12, detc))
    M21 = (div_fl(-j21, detc), div_fl(-j21, detc))
    M22 = (div_fl(j11, detc), div_fl(j11, detc))
    detM = iv_sub(iv_mul(M11, M22), iv_mul(M12, M21))
    require(detM[1] > 0 || detM[2] < 0, "preconditioner M not invertible")

    J11 = ve1[1]; J12 = iv_neg(ve2[1]); J21 = ve1[2]; J22 = iv_neg(ve2[2])
    A11 = iv_add(iv_mul(M11, J11), iv_mul(M12, J21))
    A12 = iv_add(iv_mul(M11, J12), iv_mul(M12, J22))
    A21 = iv_add(iv_mul(M21, J11), iv_mul(M22, J21))
    A22 = iv_add(iv_mul(M21, J12), iv_mul(M22, J22))
    E11 = iv_sub((ONE, ONE), A11); E22 = iv_sub((ONE, ONE), A22)
    row1 = check_i64(Int128(max(abs(E11[1]), abs(E11[2]))) + Int128(max(abs(A12[1]), abs(A12[2]))))
    row2 = check_i64(Int128(max(abs(A21[1]), abs(A21[2]))) + Int128(max(abs(E22[1]), abs(E22[2]))))
    require(row1 < ONE && row2 < ONE, "Banach uniqueness ||I - M*J(B*)||_inf < 1 failed")

    uc_m = Int64((Int128(t_ua) + Int128(t_ub)) >> 1)
    vc_m = Int64((Int128(t_va) + Int128(t_vb)) >> 1)
    ru_b = (t_ub - uc_m >= uc_m - t_ua) ? (t_ub - uc_m) : (uc_m - t_ua)
    rv_b = (t_vb - vc_m >= vc_m - t_va) ? (t_vb - vc_m) : (vc_m - t_va)

    function eval_F_pt(u_pt::Int64, v_pt::Int64)
        b1, _, _ = eval_p_fast(sf1.c, u_pt, u_pt)
        b2, _, _ = eval_p_fast(sf2.c, v_pt, v_pt)
        fx = iv_sub((b1[1].pl, b1[1].ph), (b2[1].pl, b2[1].ph))
        fy = iv_sub((b1[2].pl, b1[2].ph), (b2[2].pl, b2[2].ph))
        return iv_add(iv_mul(M11, fx), iv_mul(M12, fy)), iv_add(iv_mul(M21, fx), iv_mul(M22, fy))
    end
    F1_Lc, _ = eval_F_pt(t_ua, vc_m)
    F1_Rc, _ = eval_F_pt(t_ub, vc_m)
    _, F2_Bc = eval_F_pt(uc_m, t_va)
    _, F2_Tc = eval_F_pt(uc_m, t_vb)
    F1_L = iv_add(F1_Lc, iv_mul(A12, (-rv_b, rv_b)))
    F1_R = iv_add(F1_Rc, iv_mul(A12, (-rv_b, rv_b)))
    F2_B = iv_add(F2_Bc, iv_mul(A21, (-ru_b, ru_b)))
    F2_T = iv_add(F2_Tc, iv_mul(A21, (-ru_b, ru_b)))
    require(F1_L[2] < 0 && F1_R[1] > 0 && F2_B[2] < 0 && F2_T[1] > 0, "Poincare-Miranda failed on B*")

    topo_boxes = 0
    stk = NTuple{5, Int64}[]
    for g0 in (0, 1, 2, 3, 5)
        g1 = g0 + 1
        sym_tri = (g0 != 2)
        for mi in 1:K
            @inbounds bi = aabb[1][mi]
            @inbounds sfi = all_flat[1][mi]
            ei = sfi.e; tmaxi = sfi.tmax; cfi = sfi.c
            mj_start = sym_tri ? mi : 1
            for mj in mj_start:K
                @inbounds bj = aabb[g1][mj]
                if bj[1][1] > bi[1][2] || bi[1][1] > bj[1][2] || bj[2][1] > bi[2][2] || bi[2][1] > bj[2][2]
                    continue
                end
                @inbounds sfj = all_flat[g1][mj]
                ej = sfj.e; tmaxj = sfj.tmax; cfj = sfj.c
                is_cross = ((mi - 1) == cross_mi && g0 == cross_g && (mj - 1) == cross_mj)
                empty!(stk)
                push!(stk, (Int64(0), tmaxi, Int64(0), tmaxj, Int64(0)))
                while !isempty(stk)
                    u0, u1, v0, v1, dep = pop!(stk)
                    topo_boxes += 1
                    if is_cross && u0 >= t_ua && u1 <= t_ub && v0 >= t_va && v1 <= t_vb
                        continue
                    end
                    pi_s = arclen_pos(0, mi, u0, u1, segs_e, s_tab, L_fund, n_tab, ntab_bits)
                    pj_s = arclen_pos(g0, mj, v0, v1, segs_e, s_tab, L_fund, n_tab, ntab_bits)
                    dsl = pj_s[1] - pi_s[2]; dsh = pj_s[2] - pi_s[1]
                    alo = dsl < 0 ? -dsl : dsl; ahi = dsh < 0 ? -dsh : dsh
                    max_a = alo > ahi ? alo : ahi
                    min_a = (dsl <= 0 && dsh >= 0) ? Int64(0) : (alo < ahi ? alo : ahi)
                    if max_a < safe_3d_arc || (L_tot[2] - min_a) < safe_3d_arc
                        continue
                    end
                    boi, _, _ = eval_p_fast(cfi, u0, u1)
                    boj, _, _ = eval_p_fast(cfj, v0, v1)
                    if boj[1].pl > boi[1].ph || boi[1].pl > boj[1].ph || boj[2].pl > boi[2].ph || boi[2].pl > boj[2].ph
                        continue
                    end
                    require(dep < 24, "uncertified xy-crossing")
                    if ((Int128(u1 - u0)) << ei) >= ((Int128(v1 - v0)) << ej)
                        um = Int64((Int128(u0) + Int128(u1)) >> 1)
                        push!(stk, (u0, um, v0, v1, dep + Int64(1)))
                        push!(stk, (um, u1, v0, v1, dep + Int64(1)))
                    else
                        vm = Int64((Int128(v0) + Int128(v1)) >> 1)
                        push!(stk, (u0, u1, v0, vm, dep + Int64(1)))
                        push!(stk, (u0, u1, vm, v1, dep + Int64(1)))
                    end
                end
            end
        end
    end
    return topo_boxes, dz[1], (row1 > row2 ? row1 : row2)
end

function verify_cert_obj(cert; run_dc::Bool = true, run_topo::Bool = true)
    require(cert isa Dict, "root must be JSON object")
    require(get_req(cert, "schema_version", "root") == "c22c_ub_cert_v1", "invalid schema_version")
    require(get_req(cert, "world_record_id", "root") == "WR_84", "invalid world_record_id")
    require(get_req(cert, "constant", "root") == "C_22c", "invalid constant")
    require(get_req(cert, "direction", "root") == "UB", "invalid direction")
    require(get_req(cert, "unconditional", "root") === true, "WR #84 C_22c UB must have unconditional == true")

    sota = get_req(cert, "sota_reference", "root")
    sota_sha = sha256_str(canonical_json_str(sota))
    require(sota_sha == PINNED_SOTA_SHA256, "sota_reference SHA-256 mismatch")

    sota_main = parse_rat(get_req(sota, "live_main_sota_ub", "sota"), "sota.main")
    sota_pr1087 = parse_rat(get_req(sota, "live_pr1087_sota_ub", "sota"), "sota.pr1087")
    sota_pr1107 = parse_rat(get_req(sota, "live_pr1107_sota_ub", "sota"), "sota.pr1107")

    params = get_req(cert, "parameters", "root")
    r_cert_rat = parse_rat(get_req(params, "r_cert", "parameters"), "parameters.r_cert")
    zero_r = BigInt(0) // BigInt(1); one_r = BigInt(1) // BigInt(1)
    require(zero_r < r_cert_rat && r_cert_rat <= one_r, "r_cert out of (0, 1]")
    claimed_ub = parse_rat(get_req(params, "claimed_ub", "parameters"), "parameters.claimed_ub")
    require(claimed_ub < sota_pr1107 && sota_pr1107 < sota_pr1087 && sota_pr1087 < sota_main,
            "claimed_ub does not strictly beat live main and open PRs")

    n_tab = parse_bounded_int(get_req(params, "arclength_n_tab", "parameters"), 8, 256, "parameters.arclength_n_tab")
    sub_per = parse_bounded_int(get_req(params, "arclength_sub_per_tab", "parameters"), 1, 64, "parameters.arclength_sub_per_tab")

    K, pi_iv, segs_e, segs_cs, all_flat = build_curve(params, get_req(cert, "curve_params_rat", "root"))
    r_cert_iv = iv_from_rat(r_cert_rat)

    L_fund, L_tot, s_tab, ntab_bits = certify_arclength(K, segs_cs, all_flat, n_tab, sub_per)
    rop_iv = iv_div(L_tot, r_cert_iv)
    require((BigInt(L_tot[2]) // BigInt(ONE)) / r_cert_rat <= claimed_ub, "certified L_hi / r_cert exceeds claimed_ub")
    require((BigInt(rop_iv[2]) // BigInt(ONE)) <= claimed_ub, "certified interval ropelength exceeds claimed_ub")

    k_boxes, max_k2_hi = certify_curvature(K, segs_cs, all_flat, r_cert_iv)

    aabb = Vector{Vector{Vec3}}(undef, 6)
    for g in 1:6
        vb = Vector{Vec3}(undef, K)
        for m in 1:K
            bo, _, _ = eval_p_fast(all_flat[g][m].c, Int64(0), all_flat[g][m].tmax)
            vb[m] = ((bo[1].pl, bo[1].ph), (bo[2].pl, bo[2].ph), (bo[3].pl, bo[3].ph))
        end
        aabb[g] = vb
    end

    dc_boxes = 0
    if run_dc
        dc_boxes = certify_doubly_critical(K, segs_e, all_flat, aabb, pi_iv, r_cert_iv, L_fund, L_tot, s_tab, n_tab, ntab_bits)
    end

    topo_boxes = 0; dz_lo = Int64(0); banach_hi = Int64(0)
    if run_topo
        cbox = get_req(params, "crossing_box", "parameters")
        topo_boxes, dz_lo, banach_hi = certify_trefoil_topology(K, segs_e, all_flat, aabb, pi_iv, L_fund, L_tot, s_tab, n_tab, ntab_bits, cbox)
    end

    return (
        sota_sha = sota_sha,
        K = K,
        L_lo = L_tot[1],
        L_hi = L_tot[2],
        rop_hi = rop_iv[2],
        r_cert = r_cert_rat,
        claimed_ub = claimed_ub,
        sota_main = sota_main,
        sota_pr1107 = sota_pr1107,
        gain_main = sota_main - claimed_ub,
        gain_pr1107 = sota_pr1107 - claimed_ub,
        k_boxes = k_boxes,
        max_k_hi = sqrt_ce(max_k2_hi),
        dc_boxes = dc_boxes,
        topo_boxes = topo_boxes,
        dz_lo = dz_lo,
        banach_hi = banach_hi
    )
end

function expect_reject(name::String, fn::Function)
    rejected = false
    try
        fn()
    catch e
        if e isa VerificationError
            rejected = true
        else
            rethrow(e)
        end
    end
    if !rejected
        fail("Negative control " * name * " FAILED TO REJECT")
    end
end

function run_negative_controls(base_cert)::Int
    expect_reject("NC-01_float_literal", () -> strict_json_loads_str("{\"x\": 32.7429}"))
    expect_reject("NC-02_sci_notation", () -> strict_json_loads_str("{\"x\": 1e-8}"))
    expect_reject("NC-03_nan_token", () -> strict_json_loads_str("{\"x\": NaN}"))
    expect_reject("NC-04_nested_dup_key", () -> strict_json_loads_str("{\"a\": {\"k\": 1, \"k\": 2}}"))
    expect_reject("NC-05_invalid_unicode", () -> strict_json_loads_str("{\"s\": \"\\uZZZZ\"}"))
    expect_reject("NC-06_lone_surrogate", () -> strict_json_loads_str("{\"s\": \"\\uD800\"}"))
    expect_reject("NC-07_non_ascii_digit", () -> parse_rat("\u0661/2", "nc07"))
    expect_reject("NC-08_superscript_digit", () -> parse_rat("\u00b2/3", "nc08"))

    c = deepcopy(base_cert); c["unconditional"] = false
    expect_reject("NC-09_forged_unconditional_false", () -> verify_cert_obj(c))

    c = deepcopy(base_cert); c["sota_reference"]["live_pr1107_sota_ub"] = "40/1"
    expect_reject("NC-10_forged_sota_pin", () -> verify_cert_obj(c))

    c = deepcopy(base_cert); c["parameters"]["claimed_ub"] = "33/1"
    expect_reject("NC-11_claimed_ub_not_beating_pr1107", () -> verify_cert_obj(c))

    c = deepcopy(base_cert); c["parameters"]["pi_enclosure_raw"] = Any["14148475504056882", "14148475504056883"]
    expect_reject("NC-12_forged_pi_enclosure", () -> verify_cert_obj(c))

    c = deepcopy(base_cert); c["curve_params_rat"][6 * 232 + 1] = "-1/100"
    expect_reject("NC-13_negative_bezier_handle", () -> verify_cert_obj(c))

    c = deepcopy(base_cert); c["parameters"]["claimed_ub"] = "32742935090/1000000000"
    expect_reject("NC-14_overclaimed_ropelength_ub", () -> verify_cert_obj(c))

    c = deepcopy(base_cert); c["parameters"]["r_cert"] = "1/1"
    expect_reject("NC-15_inflated_r_cert_breaks_curvature", () -> verify_cert_obj(c))

    c = deepcopy(base_cert); c["curve_params_rat"][1] = "1/10"
    expect_reject("NC-16_perturbed_knot_breaks_curvature", () -> verify_cert_obj(c))

    c = deepcopy(base_cert)
    c["parameters"]["claimed_ub"] = "32742935110/1000000000"
    c["parameters"]["r_cert"] = "999/1000"
    c["curve_params_rat"][3 + 6 * (117 - 1) + 2 + 1] = "9/10"
    expect_reject("NC-17_dc_or_curv_violation", () -> verify_cert_obj(c))

    c = deepcopy(base_cert); c["parameters"]["crossing_box"]["g"] = BigInt(2)
    expect_reject("NC-18_wrong_crossing_symmetry_g", () -> verify_cert_obj(c; run_dc=false))

    c = deepcopy(base_cert)
    c["parameters"]["crossing_box"]["ua"] = "0/256"; c["parameters"]["crossing_box"]["ub"] = "1/256"
    c["parameters"]["crossing_box"]["va"] = "0/256"; c["parameters"]["crossing_box"]["vb"] = "1/256"
    expect_reject("NC-19_shifted_crossing_box_fails_pm", () -> verify_cert_obj(c; run_dc=false))

    c = deepcopy(base_cert); c["parameters"]["segments_per_sixth"] = BigInt(10)^40
    expect_reject("NC-20_huge_int_bounds", () -> verify_cert_obj(c))

    return 20
end

function main()::Int
    cert_path = length(ARGS) >= 1 ? ARGS[1] : joinpath(@__DIR__, "c22c_ub_cert.json")
    try
        sha256_self_test()
        raw_bytes = read(cert_path)
        cert_sha = sha256_hex(raw_bytes)
        cert = strict_json_loads(raw_bytes)
        res = verify_cert_obj(cert)
        nc_passed = run_negative_controls(cert)

        println("C_22c UB INDEPENDENT VERIFICATION")
        println("CERT_SHA256: ", cert_sha)
        println("SOTA_PIN_SHA256: ", res.sota_sha)
        println("UNCONDITIONAL: true")
        println("CURVE: deg=3 K=", res.K, " total_segs=", 6 * res.K, " scale_bits=52")
        println("ARCLENGTH_ENCLOSURE: [", fmt_fixed(res.L_lo, 12, false), ", ", fmt_fixed(res.L_hi, 12, true), "]")
        println("CERTIFIED_BOXES: curv=", res.k_boxes, " dc=", res.dc_boxes, " topo=", res.topo_boxes)
        println("MAX_CURVATURE_HI: ", fmt_fixed(res.max_k_hi, 12, true))
        println("TOPO_CROSSING: dz_lo=", fmt_fixed(res.dz_lo, 6, false), " banach_inf_hi=", fmt_fixed(res.banach_hi, 6, true))
        println("R_CERT: ", numerator(res.r_cert), "/", denominator(res.r_cert))
        println("CERTIFIED_ROP_HI: ", fmt_fixed(res.rop_hi, 12, true))
        println("CLAIMED_UB: ", numerator(res.claimed_ub), "/", denominator(res.claimed_ub))
        println("CLAIMED_UB_DEC10: ", format_decimal_trunc(res.claimed_ub, 10))
        println("SOTA_MAIN_UB: ", numerator(res.sota_main), "/", denominator(res.sota_main))
        println("SOTA_PR1107_UB: ", numerator(res.sota_pr1107), "/", denominator(res.sota_pr1107))
        println("GAIN_VS_MAIN: ", numerator(res.gain_main), "/", denominator(res.gain_main))
        println("GAIN_VS_PR1107: ", numerator(res.gain_pr1107), "/", denominator(res.gain_pr1107))
        println("NEGATIVE_CONTROLS: ", nc_passed, "/", nc_passed, " REJECTED")
        println("VERDICT: PASS")
        return 0
    catch e
        if e isa VerificationError
            println("REJECTED: ", e.msg)
            return 1
        elseif e isa SystemError
            println("REJECTED: file read error")
            return 1
        else
            println("REJECTED: unexpected error: ", typeof(e))
            return 1
        end
    end
end

exit(main())
